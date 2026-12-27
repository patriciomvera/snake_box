import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s2733371 : Store4 := (node (node (node (node (node (lf 57349) (lf 4228177943) (lf 1013430876934635680) (lf 3260783)) (node (lf 14161240211) (lf 140200686117039) (lf 16980484325) (lf 14161240211)) (node (lf 55528088969221) (lf 14832738501) (lf 2039929) (lf 55528088969221)) (node (lf 12684992677) (lf 6241869851) (lf 3293461) (lf 12684992677))) (node (node (lf 13221666949) (lf 8254890043) (lf 9003074083391570215076) (lf 123158187999296)) (node (lf 14429642899) (lf 869299194305118368) (lf 16040911023) (lf 14429642899)) (node (lf 1368103) (lf 8781650092566125265038) (lf 16980599003) (lf 1368103)) (node (lf 12819226791) (lf 16980353243) (lf 3309867) (lf 12819226791))) (node (node (lf 2751537159) (lf 68723570810925) (lf 8781695141208057757862) (lf 138553498501216)) (node (lf 846764701211852940) (lf 56630687883271) (lf 1007667) (lf 846764701211852940)) (node (lf 26940786663461) (lf 5839151123) (lf 9335178535360133824700) (lf 26940786663461)) (node (lf 11879686313) (lf 12913288357382577635406) (lf 3227975) (lf 11879686313))) (node (node (lf 1216014783430647814) (lf 12685058221) (lf 136904835916005) (lf 1216014783430647814)) (node (lf 6510092321) (lf 745549) (lf 2056371) (lf 6510092321)) (node (lf 483375) (lf 119311441649815) (lf 3195139) (lf 483375)) (node (lf 1482805) (lf 17114587343) (lf 3293533) (lf 1482805)))) (node (node (node (lf 9798992004) (lf 4161060886) (lf 1876069) (lf 3252619)) (node (lf 3556941829) (lf 1581121) (lf 16980484269) (lf 3556941829)) (node (lf 10773132750418941878276) (lf 5436465223) (lf 1121531563521802424) (lf 10773132750418941878276)) (node (lf 1433647) (lf 4501428942933745877018) (lf 3178789) (lf 1433647))) (node (node (lf 1543626759) (lf 16845873339) (lf 61029808365639) (lf 138551351017536)) (node (lf 2214780937) (lf 1613893) (lf 140203773452495) (lf 2214780937)) (node (lf 6912548903) (lf 6510223437) (lf 16846119099) (lf 6912548903)) (node (lf 1450033) (lf 16980353229) (lf 3244337) (lf 1450033))) (node (node (lf 73733) (lf 106115557187765) (lf 1908841) (lf 139654889193596)) (node (lf 990895282853150860) (lf 127007486173319) (lf 67076786634802) (lf 990895282853150860)) (node (lf 468400752277372964) (lf 14430134419) (lf 69827176546398) (lf 468400752277372964)) (node (lf 12953460905) (lf 123710025162959) (lf 3195211) (lf 12953460905))) (node (node (lf 13892706439) (lf 1564735) (lf 136904835915945) (lf 13892706439)) (node (lf 1843361) (lf 14631420108) (lf 16980582645) (lf 1843361)) (node (lf 1532079) (lf 9076798002144061571222) (lf 3293443) (lf 1532079)) (node (lf 29140413874196) (lf 53332689952801) (lf 3293535) (lf 29140413874196)))) (node (node (node (lf 1409392645) (lf 136902151184553) (lf 486445941139456068) (lf 1179664)) (node (lf 1237015) (lf 35738289143840) (lf 1135037413527748780) (lf 1237015)) (node (lf 125905692598437) (lf 7449731143) (lf 2056315) (lf 125905692598437)) (node (lf 4228243495) (lf 9224371956933029675162) (lf 3211559) (lf 4228243495))) (node (node (lf 11208302727) (lf 9224227824150620029082) (lf 495453140528414758) (lf 1867876)) (node (lf 2147663880) (lf 125907840311429) (lf 130857723298000) (lf 2147663880)) (node (lf 10847144907794660253702) (lf 12396644407632502292496) (lf 68727664902236) (lf 10847144907794660253702)) (node (lf 35737416572945) (lf 69825498701915) (lf 3244349) (lf 35737416572945))) (node (node (lf 92918464454791) (lf 139100906021045) (lf 8121032807) (lf 92918464454791)) (node (lf 999887088542466190) (lf 5436399685) (lf 2007251) (lf 999887088542466190)) (node (lf 101716168335525) (lf 52232641372183) (lf 1148555360443678942) (lf 101716168335525)) (node (lf 434227) (lf 15101321423) (lf 3342667) (lf 434227))) (node (node (lf 7674638256168252850312) (lf 8523358271) (lf 16712016041) (lf 7674638256168252850312)) (node (lf 12953329809) (lf 7315529805) (lf 16980549813) (lf 12953329809)) (node (lf 4094042157) (lf 136904298930391) (lf 3195149) (lf 4094042157)) (node (lf 6936804533563976614036) (lf 53332622835744) (lf 3342691) (lf 6936804533563976614036)))) (node (node (node (lf 2508919334607006007301) (lf 136352328261800) (lf 9003074085041039229124) (lf 105565196386356)) (node (lf 5838659591) (lf 106115557171377) (lf 1648378493358686254) (lf 5838659591)) (node (lf 125906229502117) (lf 14027448463) (lf 8523833435) (lf 125906229502117)) (node (lf 7449600047) (lf 1567305453124927564) (lf 3162411) (lf 7449600047))) (node (node (lf 13356032135) (lf 68723570860085) (lf 127008828350631) (lf 2080894)) (node (lf 1269907) (lf 6912860231) (lf 130857454665904) (lf 1269907)) (node (lf 127005338427527) (lf 14027432081) (lf 1139548161054703836) (lf 127005338427527)) (node (lf 11879702697) (lf 69825364451415) (lf 3227973) (lf 11879702697))) (node (node (lf 9731940485) (lf 139101174472885) (lf 66527500738601) (lf 9731940485)) (node (lf 999903581216882830) (lf 43985163288584) (lf 2023635) (lf 999903581216882830)) (node (lf 8560118009301034123428) (lf 51682885550102) (lf 1148553160883421374) (lf 8560118009301034123428)) (node (lf 12550840499) (lf 17114587355) (lf 3277139) (lf 12550840499))) (node (node (lf 5570207763) (lf 11732696719620923932718) (lf 68726792429613) (lf 5570207763)) (node (lf 29140078370853) (lf 6241755149) (lf 16712130775) (lf 29140078370853)) (node (lf 7315365933) (lf 1794139) (lf 3178773) (lf 7315365933)) (node (lf 9002857884217955877012) (lf 1013431976714764496) (lf 3342701) (lf 9002857884217955877012))))) (node (node (node (node (lf 155655) (lf 4161159206) (lf 6913040483) (lf 3285391)) (node (lf 7748434236364146507923) (lf 17114341567) (lf 15906676941) (lf 7748434236364146507923)) (node (lf 55528894341157) (lf 15906480325) (lf 136904835801273) (lf 55528894341157)) (node (lf 15906218149) (lf 6376087635) (lf 3195163) (lf 15906218149))) (node (node (lf 13221798021) (lf 4228341811) (lf 9003074085041038983332) (lf 125357211287616)) (node (lf 14429642887) (lf 869299194305052832) (lf 17114718415) (lf 14429642887)) (node (lf 3154452519) (lf 1712209) (lf 16980598971) (lf 3154452519)) (node (lf 11745419407) (lf 139103322218701) (lf 3326251) (lf 11745419407))) (node (node (lf 73735) (lf 11658630518499585720364) (lf 9076843046387410583718) (lf 136354877866086)) (node (lf 990895282853200020) (lf 12027736550504854511622) (lf 811091) (lf 990895282853200020)) (node (lf 22542605918217) (lf 6107586579) (lf 1139544861982818492) (lf 22542605918217)) (node (lf 106114751766673) (lf 123710025195735) (lf 3293511) (lf 106114751766673))) (node (node (lf 9731956871) (lf 139100905971885) (lf 128108608659625) (lf 9731956871)) (node (lf 1297089473536073744) (lf 745551) (lf 1859795) (lf 1297089473536073744)) (node (lf 163831125229612) (lf 118211661586583) (lf 3227907) (lf 163831125229612)) (node (lf 33538661720085) (lf 1843297) (lf 3342685) (lf 33538661720085)))) (node (node (node (lf 1409359877) (lf 106115288703145) (lf 59930162520133) (lf 3187075)) (node (lf 1243022085866012676) (lf 35738356260913) (lf 15906480301) (lf 1243022085866012676)) (node (lf 10773348923201055662084) (lf 6376005711) (lf 9187586568371679461560) (lf 10773348923201055662084)) (node (lf 3288719399) (lf 14832853147) (lf 3195173) (lf 3288719399))) (node (node (lf 2617434119) (lf 12819325083) (lf 56631493189671) (lf 139650862661696)) (node (lf 2214764553) (lf 6778626117) (lf 140203773452463) (lf 2214764553)) (node (lf 56627600613383) (lf 5436448785) (lf 1144052860663316666) (lf 56627600613383)) (node (lf 35737416622121) (lf 1135030266232520908) (lf 3260721) (lf 35737416622121))) (node (node (lf 2751602697) (lf 12953559227) (lf 66527500755045) (lf 2751602697)) (node (lf 10403111055) (lf 127008023044231) (lf 2023669) (lf 10403111055)) (node (lf 468396903785332744) (lf 119861130453138) (lf 69827176546366) (lf 468396903785332744)) (node (lf 11879653521) (lf 140202833862871) (lf 3244363) (lf 11879653521))) (node (node (lf 44533509529617) (lf 4362592315) (lf 16712016101) (lf 44533509529617)) (node (lf 12953329809) (lf 1679437) (lf 16712114405) (lf 12953329809)) (node (lf 12483674284) (lf 9076770979996205891734) (lf 3326211) (lf 12483674284)) (node (lf 32988905898004) (lf 53332555735073) (lf 3318163) (lf 32988905898004)))) (node (node (node (lf 2483200005) (lf 105565532881064) (lf 486445941139456036) (lf 98967321215016)) (node (lf 188435) (lf 35738289045536) (lf 1957999) (lf 188435)) (node (lf 125906229469349) (lf 7449862223) (lf 8523849851) (lf 125906229469349)) (node (lf 3154436111) (lf 1810525) (lf 3227943) (lf 3154436111))) (node (node (lf 13355835527) (lf 1548349) (lf 468430992672604198) (lf 1884262)) (node (lf 2147647496) (lf 13691822212) (lf 130857723297968) (lf 2147647496)) (node (lf 96218610196615) (lf 15101206735) (lf 68727664902204) (lf 96218610196615)) (node (lf 11215841098488869093392) (lf 53332690001999) (lf 3277117) (lf 11215841098488869093392))) (node (node (lf 92918464454789) (lf 16980091067) (lf 66527500754985) (lf 92918464454789)) (node (lf 999903581619568790) (lf 5436399625) (lf 2007219) (lf 999903581619568790)) (node (lf 101716705222823) (lf 51682885648454) (lf 1148555360443678910) (lf 101716705222823)) (node (lf 3959857203) (lf 17114603743) (lf 3178833) (lf 3959857203))) (node (node (lf 7674638256168252833928) (lf 69823350956079) (lf 1117020816129425576) (lf 7674638256168252833928)) (node (lf 15101075617) (lf 6241755205) (lf 16443547829) (lf 15101075617)) (node (lf 7315267629) (lf 15034163414) (lf 3260685) (lf 7315267629)) (node (lf 9002857885867424759972) (lf 53332488618016) (lf 3178861) (lf 9002857885867424759972)))) (node (node (node (lf 13221568645) (lf 1531963) (lf 9003074085041039229092) (lf 1474612)) (node (lf 712727) (lf 106115557171361) (lf 1648386740299874350) (lf 712727)) (node (lf 125906229436549) (lf 14966972615) (lf 8523833403) (lf 125906229436549)) (node (lf 4058562945784431820814) (lf 1567320846287716428) (lf 3195179) (lf 4058562945784431820814))) (node (node (lf 7305658333200028598407) (lf 35738221977645) (lf 131407143297191) (lf 123159664394326)) (node (lf 1532059) (lf 6912925767) (lf 129757943038128) (lf 1532059)) (node (lf 95668787273862) (lf 15101206673) (lf 1139548161054703804) (lf 95668787273862)) (node (lf 12953460911) (lf 69825364418639) (lf 3293509) (lf 12953460911))) (node (node (lf 11611021453) (lf 12953559213) (lf 7047258153) (lf 11611021453)) (node (lf 1318945) (lf 57179302821896) (lf 2023603) (lf 1318945)) (node (lf 8560081976655523119240) (lf 122610110882003) (lf 9408965512754617893054) (lf 8560081976655523119240)) (node (lf 12148170899) (lf 140202699579599) (lf 3342675) (lf 12148170899))) (node (node (lf 5570224147) (lf 12953575611) (lf 59930162339885) (lf 5570224147)) (node (lf 55528357437477) (lf 14027432133) (lf 17114783975) (lf 55528357437477)) (node (lf 11879686309) (lf 6376104027) (lf 3195157) (lf 11879686309)) (node (lf 9002857885867424645268) (lf 1013431976714764448) (lf 3162479) (lf 9002857885867424645268))))) (node (node (node (node (lf 141838207991812) (lf 4161159190) (lf 194620404039779) (lf 3309935)) (node (lf 1220629) (lf 17114325179) (lf 15906676909) (lf 1220629)) (node (lf 55528357404677) (lf 13758931085) (lf 1121531563521933528) (lf 55528357404677)) (node (lf 15906218125) (lf 8255168603) (lf 3244315) (lf 15906218125))) (node (node (lf 2617319431) (lf 8254906427) (lf 1892455) (lf 126456722931776)) (node (lf 2214780949) (lf 869299194036617376) (lf 17114718383) (lf 2214780949)) (node (lf 56628003282983) (lf 6510223439) (lf 17114816731) (lf 56628003282983)) (node (lf 16040452263) (lf 15101305037) (lf 3178801) (lf 16040452263))) (node (node (lf 1140924421) (lf 11658900736126696767532) (lf 9076870068535266164902) (lf 139653412798566)) (node (lf 990895282853200012) (lf 127008023109831) (lf 811059) (lf 990895282853200012)) (node (lf 26940786663433) (lf 1522266157846519826) (lf 2089087) (lf 26940786663433)) (node (lf 12953460909) (lf 140202833862875) (lf 3342663) (lf 12953460909))) (node (node (lf 11745239183) (lf 16980091061) (lf 16712016103) (lf 11745239183)) (node (lf 1319057) (lf 181425459019852) (lf 1859763) (lf 1319057)) (node (lf 1433773) (lf 9076798002144061571270) (lf 3252619) (lf 1433773)) (node (lf 32988906012708) (lf 53332690051153) (lf 3211615) (lf 32988906012708)))) (node (node (node (lf 2483101701) (lf 136902151184565) (lf 59930162520101) (lf 3219847)) (node (lf 12147925139) (lf 35738356260897) (lf 139104127590573) (lf 12147925139)) (node (lf 10773348927599370608644) (lf 7449747535) (lf 1121531562716496056) (lf 10773348927599370608644)) (node (lf 4228259887) (lf 14698569883) (lf 3227941) (lf 4228259887))) (node (node (lf 4764917767) (lf 12550824091) (lf 61029808136231) (lf 1753174)) (node (lf 2147663892) (lf 6778560517) (lf 1144045712428351662) (lf 2147663892)) (node (lf 6912598055) (lf 53331750395921) (lf 2072701) (lf 6912598055)) (node (lf 35737416605737) (lf 1826911) (lf 3326257) (lf 35737416605737))) (node (node (lf 139273) (lf 139101174472891) (lf 7047274597) (lf 139273)) (node (lf 12819062927) (lf 117661570228358) (lf 2056437) (lf 12819062927)) (node (lf 468400752277372936) (lf 1761367) (lf 69827176415294) (lf 468400752277372936)) (node (lf 12953460881) (lf 15101321431) (lf 3260747) (lf 12953460881))) (node (node (lf 2951623176328392572936) (lf 69823350956091) (lf 15638241449) (lf 2951623176328392572936)) (node (lf 15100813457) (lf 5436448837) (lf 16712114357) (lf 15100813457)) (node (lf 1417261) (lf 9076798002144061472918) (lf 3350935) (lf 1417261)) (node (lf 103916265447589) (lf 53332622934096) (lf 3342687) (lf 103916265447589)))) (node (node (node (lf 4630683653) (lf 136352328261812) (lf 468429893160960036) (lf 1376296)) (node (lf 5838659603) (lf 35738154827808) (lf 69826438291535) (lf 5838659603)) (node (lf 125905424130181) (lf 14027448519) (lf 8389615707) (lf 125905424130181)) (node (lf 7449468967) (lf 68725987057755) (lf 3309863) (lf 7449468967))) (node (node (lf 11208417415) (lf 35738222026805) (lf 495453140528185382) (lf 2031736)) (node (lf 155037179535378) (lf 1630279) (lf 1071986469257216176) (lf 155037179535378)) (node (lf 127005338443943) (lf 14027448465) (lf 68727664771132) (lf 127005338443943)) (node (lf 11215908654132681342992) (lf 69825498701911) (lf 3277119) (lf 11215908654132681342992))) (node (node (lf 1207006484530069517) (lf 106115557138605) (lf 7047274537) (lf 1207006484530069517)) (node (lf 999903581619568782) (lf 7047012361) (lf 2056439) (lf 999903581619568782)) (node (lf 101716168319113) (lf 51682885648406) (lf 1148555360443547838) (lf 101716168319113)) (node (lf 483379) (lf 140202699612375) (lf 3293521) (lf 483379))) (node (node (lf 1543675923) (lf 8523341883) (lf 1941613) (lf 1543675923)) (node (lf 123708011454609) (lf 7315497029) (lf 17114800375) (lf 123708011454609)) (node (lf 4094009381) (lf 16644776150) (lf 3211535) (lf 4094009381)) (node (lf 9002857885867424759956) (lf 123709890961617) (lf 3195245) (lf 9002857885867424759956)))) (node (node (node (lf 13221601413) (lf 4228358203) (lf 8707908163813707907236) (lf 125356405981236)) (node (lf 5838659603) (lf 7121298999747529801888) (lf 17114718439) (lf 5838659603)) (node (lf 810742502202318980) (lf 16040714439) (lf 8255135803) (lf 810742502202318980)) (node (lf 11879702695) (lf 139103322218715) (lf 3244331) (lf 11879702695))) (node (node (lf 1122313) (lf 68723839311925) (lf 9076870068535266394310) (lf 139652339056726)) (node (lf 1794203) (lf 5839052807) (lf 1007715) (lf 1794203)) (node (lf 126455515504774) (lf 1728595) (lf 1139548161054572732) (lf 126455515504774)) (node (lf 11879702673) (lf 12913153249393756520526) (lf 3162439) (lf 11879702673))) (node (node (lf 13758505101) (lf 139101174472877) (lf 8121032745) (lf 13758505101)) (node (lf 4362346513) (lf 57179973926920) (lf 2056419) (lf 4362346513)) (node (lf 8560118009301034107016) (lf 119311441748167) (lf 3162371) (lf 8560118009301034107016)) (node (lf 12550824083) (lf 14967038159) (lf 3178845) (lf 12550824083))) (node (node (lf 3025491222364862709779) (lf 140200686117051) (lf 1639370194458083372) (lf 3025491222364862709779)) (node (lf 29139809902597) (lf 14832771277) (lf 17114783959) (lf 29139809902597)) (node (lf 12685025453) (lf 6241869907) (lf 3227925) (lf 12685025453)) (node (lf 4228276247) (lf 1013431976714698912) (lf 3211631) (lf 4228276247))))) (node (node (node (node (lf 1106053) (lf 3355754518) (lf 15504023779) (lf 3342703)) (node (lf 3556941843) (lf 17114325167) (lf 16980484301) (lf 3556941843)) (node (lf 55528894275589) (lf 15906480269) (lf 1121531563521933496) (lf 55528894275589)) (node (lf 8707709976289488437388) (lf 6376087579) (lf 3293473) (lf 8707709976289488437388))) (node (node (lf 4764803079) (lf 4501284810151336230938) (lf 57731273252903) (lf 136352327729216)) (node (lf 1543675913) (lf 869298094524989600) (lf 16040714415) (lf 1543675913)) (node (lf 2751782919) (lf 53331750412305) (lf 17114816699) (lf 2751782919)) (node (lf 8781505959783715618958) (lf 16980386013) (lf 3211569) (lf 8781505959783715618958))) (node (node (lf 2751537157) (lf 11658900734477227950124) (lf 9076870067985174806694) (lf 139654620758136)) (node (lf 990895282450497676) (lf 118211393151111) (lf 679987) (lf 990895282450497676)) (node (lf 26940786647049) (lf 14698602707) (lf 69826438225983) (lf 26940786647049)) (node (lf 106114751733905) (lf 15101321435) (lf 3162443) (lf 106114751733905))) (node (node (lf 13892722831) (lf 16980091053) (lf 15638257833) (lf 13892722831)) (node (lf 1581217) (lf 1794255) (lf 9224480056518695862450) (lf 1581217)) (node (lf 1532077) (lf 8191327264458147414166) (lf 3260675) (lf 1532077)) (node (lf 32988906012692) (lf 53332690051105) (lf 3277151) (lf 32988906012692)))) (node (node (node (lf 4630585349) (lf 136901614280873) (lf 59930162274341) (lf 92368640737296)) (node (lf 12147925125) (lf 35738289143856) (lf 139104127393965) (lf 12147925125)) (node (lf 99517413531813) (lf 6375989319) (lf 1121530463204868280) (lf 99517413531813)) (node (lf 7449485359) (lf 16846119067) (lf 3309861) (lf 7449485359))) (node (node (lf 4765048839) (lf 16845856923) (lf 495453140528414790) (lf 1835104)) (node (lf 1476558856) (lf 1459221259950268420) (lf 16040960177) (lf 1476558856)) (node (lf 6912532487) (lf 6510223377) (lf 68726792364093) (lf 6912532487)) (node (lf 35737416605713) (lf 53332690034775) (lf 3178813) (lf 35737416605713))) (node (node (lf 335881) (lf 12685107381) (lf 57731273498665) (lf 335881)) (node (lf 855771900466610318) (lf 126457663250566) (lf 2007267) (lf 855771900466610318)) (node (lf 468400752277356552) (lf 52232641470535) (lf 69826371108926) (lf 468400752277356552)) (node (lf 1466419) (lf 140202833862863) (lf 3293515) (lf 1466419))) (node (node (lf 7674638256168252850316) (lf 4362592303) (lf 136904835899561) (lf 7674638256168252850316)) (node (lf 15101075617) (lf 6241787981) (lf 16980549861) (lf 15101075617)) (node (lf 3288703013) (lf 9076798001593970114710) (lf 3178765) (lf 3288703013)) (node (lf 101716973625493) (lf 53332622934048) (lf 3195235) (lf 101716973625493)))) (node (node (node (lf 4630814725) (lf 136351858458792) (lf 486445941139210276) (lf 117659019165736)) (node (lf 188423) (lf 106115691389105) (lf 69826438291503) (lf 188423)) (node (lf 99517413499013) (lf 16040730831) (lf 8389615675) (lf 99517413499013)) (node (lf 4228243471) (lf 68725987057741) (lf 3326247) (lf 4228243471))) (node (node (lf 13355901063) (lf 68723839311931) (lf 128108608413863) (lf 2064508)) (node (lf 155037179789339) (lf 5839118407) (lf 130857723101360) (lf 155037179789339)) (node (lf 127004935774343) (lf 15101206733) (lf 68726725247036) (lf 127004935774343)) (node (lf 106114751783081) (lf 69825498701903) (lf 3350935) (lf 106114751783081))) (node (node (lf 1207006484530044932) (lf 12953559221) (lf 8121032805) (lf 1207006484530044932)) (node (lf 999903581619536014) (lf 57179973926980) (lf 2023651) (lf 999903581619536014)) (node (lf 128105521160329) (lf 47834259308566) (lf 1148555359906676926) (lf 128105521160329)) (node (lf 417811) (lf 14967070935) (lf 3162451) (lf 417811))) (node (node (lf 1812111379) (lf 8523341871) (lf 68726792429645) (lf 1812111379)) (node (lf 1351717) (lf 7315628109) (lf 16712130791) (lf 1351717)) (node (lf 7315234853) (lf 16644833497) (lf 3326223) (lf 7315234853)) (node (lf 9002839869819446395028) (lf 123709622460577) (lf 3309933) (lf 9002839869819446395028)))) (node (node (node (lf 11074183301) (lf 4094124083) (lf 9003056068993060733092) (lf 1572928)) (node (lf 5838659591) (lf 869299194305118384) (lf 16040911055) (lf 5838659591)) (node (lf 1026915284316102788) (lf 14966972559) (lf 17114833147) (lf 1026915284316102788)) (node (lf 12819243183) (lf 15101305051) (lf 3260715) (lf 12819243183))) (node (node (lf 1140924423) (lf 68723839311917) (lf 9076870068535266394278) (lf 136354475212896)) (node (lf 12550627475) (lf 56630687948871) (lf 1007699) (lf 12550627475)) (node (lf 1384489) (lf 6107619411) (lf 1139548160517701820) (lf 1384489)) (node (lf 106114751766697) (lf 12913288357932669026382) (lf 3211591) (lf 106114751766697))) (node (node (lf 11610988677) (lf 16980123837) (lf 15638257893) (lf 11610988677)) (node (lf 6509830161) (lf 57179973910536) (lf 2056403) (lf 6509830161)) (node (lf 483373) (lf 122610110881991) (lf 3187075) (lf 483373)) (node (lf 102266662445202) (lf 17114587351) (lf 3277149) (lf 102266662445202))) (node (node (lf 10403111059) (lf 12953575599) (lf 1639378441399271468) (lf 10403111059)) (node (lf 55528894308389) (lf 15906513101) (lf 16577781975) (lf 55528894308389)) (node (lf 15906250925) (lf 8255152219) (lf 3277077) (lf 15906250925)) (node (lf 3422871575) (lf 1013431976446263456) (lf 3244399) (lf 3422871575))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x7ea325c2bb06a5 0x9840f8c1f109a6 0x15320fdc08f022e 0xa040b5464d8a26) (w 0x12fc2a6427d84fa 0x150c266853e8503 0x10cc26282068a7f 0x193e15d83588a87)) (q (w 0x31e1828301018d 0x107620e84cf0845 0x58c13b81230405 0x15942c4859d0216) (w 0x142ae85630abe 0x194604d80ac8847 0x194e26c84df0aa1 0x81232ac04d0161))) (q (q (w 0x19662a686578982 0x81232dc4c706a9 0x147c29c465d83a2 0xd9c26c836c8cbf) (w 0xdb6274865e86cf 0x136631b84810c61 0x18a232fc4d50a71 0x5aa330c64101de)) (q (w 0x10ba13dc27b04fe 0x147c29e46638806 0x18fc07786268ccb 0x143c265850c8c7f) (w 0x143e30685c88a1b 0x5aa332c4f10cc9 0x13a42844667850e 0x12fe25f85488cd3)))) (q (q (q (w 0x1532335c51f0a75 0x4dc01d466d84e2 0x4de30685828077 0x80a2c1c1bf02d5) (w 0xa9a0c9c1970326 0x7440f441978392 0x13d427c863c8cdf 0x19c6240853e8c7b)) (q (w 0x173a339c4e90c69 0x58c17285a10bd6 0x19de27c85088ceb 0x168e0b1856d0b45) (w 0x14f233cc4c50829 0x14fa33dc26509e2 0x19fe1d4867d890e 0x141a340c4f50a0d))) (q (q (w 0x11d429f4683841e 0x1a1e28c854c8d0b 0x58a344c5210721 0xe9c33d45a18b42) (w 0x1a3614083548d17 0x83409d816903bd 0x7440f341df8422 0x1a4628985348d1f)) (q (w 0x80a349c2710525 0x8f4348469584e2 0x14a629484e68d2f 0x17f234cc2690405) (w 0x126434dc2e50a1e 0x1a7e260866c8d3b 0x12e2350c51f0aa1 0x18242b146a3833a))))) (q (q (q (q (w 0x1a9e002859d0d4b 0x1aa6128826302d5 0xb9400286a50b95 0x1aae23a85328d4b) (w 0x104a356c1d103c9 0xe841c846af897a 0x74410146b1817a 0x94c133816a8d67)) (q (w 0x15ae2b6856a84a7 0x14aa2b6c4750a61 0x142c0ef84e7071e 0x35c03f836106c6) (w 0x52203fc03901aa 0x9c435940d581fe 0xd8e29084e683bf 0x1fa295c4c10405))) (q (q (w 0xf7c2a8407f81ce 0x1ade24184188d6b 0x12cc18a848b05d1 0x1aee0a986b98972) (w 0x5fc25846bd82d6 0xd7c2a846bf8972 0x141c28684cd0d83 0xd7c26685048d87)) (q (w 0x1c2362c5590aa6 0x1afc24846c781ca 0x1aec28344b18962 0x4ec266852502d6) (w 0xc6c16646bb8072 0xa1435d85510d93 0x1aee1a680390342 0x674365c1530275)))) (q (q (q (w 0x1aec36485588d9b 0x143235dc34d0072 0x13dc35d450d86e6 0x18b235dc43b086e) (w 0xf7c31646c38d86 0x1af2364c4cd0aa2 0x154409d85250a4e 0xe4362835f0342)) (q (w 0x1b16293816a8d7b 0x12e435f8551033a 0x1af416683150636 0x1aec36186c90a0a) (w 0x10ec21b803909ee 0x1af611e82948d77 0xc5435186cb0971 0x10dc21d8039059a))) (q (q (w 0x1b0e04d83588d47 0xc5425c46c9876a 0x187a367c2cd0d97 0x84430d86d183be) (w 0x1a52369c121041e 0xe3c27386d5839e 0x12cc17f82e901b2 0x68c0d0819d0972)) (q (w 0x12ca1c7c1210276 0x38435e81a90d56 0x13dc1c746ab847a 0x10e421d84370072) (w 0x68403f438f8da6 0x187c09d81690346 0xd8431c86d3071e 0x1a8c162835d06be)))))) (q (q (q (q (q (w 0x10dc01c84f70a0a 0x79203fc52d0872 0x74407382a30466 0x3fc09d81a1033a) (w 0x18c436982130c2a 0x13b4275861b0c72 0x1fe35d803900fe 0x144c21d84370d55)) (q (w 0xe3e12d827a82d3 0x1a8e07382a7054a 0x5ac13d824b0541 0x4d407386a3037e) (w 0x1b4e22d814a8d57 0x185436bc0ff009e 0x5a430f81210d56 0x13b430d84eb0c62))) (q (q (w 0x18e421b84f70a0e 0xfca03fc6bb00fe 0x144c29841698646 0x1a0e27686828d57) (w 0x1236cc0e70541 0x10622b1c5650ac6 0x674151456589d6 0xbfc24846db8342)) (q (w 0xb6a36ec4b30972 0x34a36fc04f08b6 0x24410446e18176 0x14a61a385288dc7) (w 0x14c2372c5a30c0d 0x4d40b546e785ea 0x1a9e35381628dd3 0x58a375c4c103cd)))) (q (q (q (w 0x1314101459d8b3a 0x1bbe25e84108ddb 0x5aa2e5c5cb05c9 0x93c0b542498492) (w 0x1b0428246f184c2 0x106a360c4e90a3e 0x84428346f38902 0x3841f846f589d2)) (q (w 0x1be60e781f88def 0x183e027804d0c1d 0x141a37dc48d0835 0x13042a646fd89ee) (w 0x12380c6950dff 0xd5a2aec55f0aba 0x25c058455f8136 0x1c1628f85528e07))) (q (q (w 0x121c17486d506c5 0xb341ae86390966 0x10ec01c81210d96 0x13dc27485050872) (w 0x674382861f086e 0xd8e27b843b0342 0x66424c826d0dc9 0x4ea21cc5490a9a)) (q (w 0x77c31c46cb8072 0x1b3c360861f0c36 0xe4090820f02a6 0x10dc27b85070876) (w 0xe41b1813b09d2 0xd8e0e8820682a7 0x1364360c0ff0da5 0x185430d804f0966))))) (q (q (q (q (w 0x54c37a820d0d9a 0xe409084f70a0e 0x13a4296843b086e 0xd5c263820682a7) (w 0x10ee02780b0886f 0x2ca03fc07f0c6d 0x54c03f46cf8112 0x54e02d806e80ff)) (q (w 0xfc2369c09b086d 0x13c05946d5865e 0x1c1e142855a8deb 0x8b6117822d09cd) (w 0x8be172850f0bc9 0x149c38343c18782 0x92612a824889cf 0x104a287c6bb0c71))) (q (q (w 0x12ca293c1e9098a 0xdca35dc4b905fe 0x130c2174707858a 0x11ac283470986ae) (w 0x19de1b886768e17 0x14ec270817b03e5 0x6ec152417f82fe 0x13dc23285068e1b)) (q (w 0x118420384428e1f 0x13b433b471189ee 0x1c4e1e483648cef 0x1c561a383c306c9) (w 0x92e125825b02d5 0x7ca38bc1c5054d 0x47e0b381d9023e 0x59e24a84970ce9)))) (q (q (q (w 0x1c5a38cc4c30865 0x71413d471784aa 0xffa38dc2a1054e 0x100238ec3330792) (w 0xad4223471f874a 0x142e275850a8e43 0x30a391c0bb0461 0x120429d47258176)) (q (w 0x1ca615d83568e4f 0x1c32395c4dd0aa5 0x13940f9470d84fa 0x12742a8472d899e) (w 0x133c27281f68e5f 0x15ae2b580048e63 0x101c22f84ff0885 0x1cd620184308e67))) (q (q (w 0xaec39bc4030865 0x1cee36285528e73 0x1cf6077827b0549 0x1cfe12e824d02d5) (w 0x152a3a0c4070879 0x129436247438a26 0x199c3a2c5590aaa 0x1d1e27d849d09ce)) (q (w 0x15523a4c4dd0841 0x1d2e362816b050a 0x155e2ab84d50ab1 0x1ce22acc4ef0df5) (w 0x98c0bf46fb889a 0x15a62b4800482ff 0x122b0c5610009 0x16640b140058ace))))))) (q (q (q (q (q (q (w 0x16662cd81628acf 0xb920b1c59f02c5 0x1724172459b8b8e 0x171e2e682e48b3f) (w 0xb922e4c5cf05c9 0x17641a242e58ba2 0x173e2ed83448b9b 0x10121a2c5d70689)) (q (w 0x17bc20245d18be2 0x16f630585bc880b 0x159a2ebc60b0bf5 0x182c2cd45678c16) (w 0xd1630583448b37 0x15ea2b8c60d0ae1 0x18342c5457b8c1a 0x176630685f48b17))) (q (q (w 0x16622b0c60d0ac1 0x18342cf45998c1a 0x101630684048b3f 0x16322bec6090af9) (w 0x18242c9458d8c12 0x16e630485b88b27 0x18022e0c6090b81 0x180c2b945db8c06)) (q (w 0x16ae30185aa8ae7 0x58a002c6030009 0x180c2e341638c06 0x16062f585808b8f) (w 0x16ea2c3c5eb0b0d 0x17ac2e145bb8bd6 0x17562f585d48b87 0x17a22f0c5eb0bc1)))) (q (q (q (w 0x17ac2b445e98bd6 0x17262f585c88ad3 0x165a2bbc5b70aed 0x16dc2d645978b6e) (w 0x5fe278817e8b5b 0x19d2293c0ff0a4d 0x104c20a817305ea 0xd0415e85628b6f)) (q (w 0x18c22f5c35506b2 0xccc1fc45ef88ae 0x17c6249854a87f3 0x47c0ec801f03e5) (w 0x104c25e8530803f 0x17d628f8554823f 0x7e0ec801f03e9 0xa720fac0930ac5))) (q (q (w 0xec434345fb84d2 0x180e04680088c03 0x1a92304c1290e69 0x754353460b8126) (w 0x18360a582030202 0x14841eb83470d61 0xd24050808287af 0x23405c81db0d0f)) (q (w 0x11c020856a83b7 0x75404982048d63 0x49c09185a30ad6 0x53c0a6810101f6) (w 0x1d360eb82048e73 0x1ac439c474f8126 0x13f42fa46b18e9e 0x1d4626382048e73))))) (q (q (q (q (w 0x16ca3a9c5230a79 0x91e123875582c6 0x22c04b80050afd 0xeb404886588eaf) (w 0x1ca32cc36506d6 0x49c103475980b2 0x1d7614182a28eb7 0x81c0fac09703e9)) (q (w 0x75c04580ae8ebf 0x52c080875f03fa 0x16bc12141fd8afa 0x16be110857d8ace) (w 0x5042ce81fd0405 0x12f428b8413028e 0x58c2da47618982 0x14c213cc21d04f2))) (q (q (w 0xf022d7c5370b5e 0x16d634885350a2a 0x14d23b1c1d50991 0x48c0a647658a2e) (w 0x28405180088ecf 0x6340c7854a8143 0x6340c7854e8ed3 0x152c24984b68ed7)) (q (w 0x1dbe04280b28edb 0x52a3b8c21903e1 0x1dce02080b10056 0x169a3bac0e70eb9) (w 0x17660da847f0bb2 0x11fa3bbc17305e2 0xbc43bcc59b0be6 0xb1c174477b82e6)))) (q (q (q (w 0xea408b86590012 0x14fc0c384d509be 0x18e4244805b0a76 0xddc134828304f6) (w 0x76c1eb82a30c22 0xf8c32cc25909e2 0x187c06f80db0352 0x5cc3bc477d81c2)) (q (w 0x62c29587688ef3 0xbc161452b831a 0x5bc2db814b0806 0x16fc29581b502be) (w 0xc3c1d8859f0b4e 0xb7c16e82ab0eff 0x12642a4478187d2 0x16dc25e84030f07))) (q (q (w 0x17f40da815f02de 0x16922dbc59f0b4e 0x105a3c2c1b50ace 0x17f403b8561002a) (w 0x130c24c80af0712 0x104c09481270402 0x9d43c2816f0296 0x16dc28c86010a92)) (q (w 0xfb419483250eee 0x1d74324852b0f02 0x1df4314804f04ae 0x6a406d80e101be) (w 0xe2613a820280ef 0x105c26281410405 0x5cc23f45b78822 0xe260ea83888efb)))))) (q (q (q (q (q (w 0x1e062ae85790115 0x1e1e0588145040d 0x1b7a3c4c0150165 0xb943bf856b055a) (w 0x2cc0588075012e 0x1dfe1d8830b009e 0x1e2e19782890652 0x17e40a581010ad5)) (q (w 0x5cc3bb847f0316 0x3dc37c478d8512 0x1e0237cc4130992 0x15ac2e2478f855a) (w 0x105c36f81010586 0xe1437c84030f1e 0x25c3c683c10706 0x2cc058808500ea))) (q (q (w 0x13c418581e1009e 0x1e2c197832904b2 0x1a921c2c3ef07e6 0x1dfc13885b7055a) (w 0x2c43bd8075012e 0xc2c02783290166 0x1bc433545b78762 0x13c43bb862b0312)) (q (w 0xab42ae46f988ea 0x126c30482c30dbe 0x16f42eb86f90356 0xc2c0b9847f0be6) (w 0x2c404b80b300ea 0x1824312447f809e 0x13f43508493093a 0xab42b046258c56)))) (q (q (q (w 0x1d43c784168c57 0x15a413585a08df3 0x1be40a081010c1a 0x11fc31281ab035a) (w 0x2cc0588075012e 0xcbc2db804f0652 0xfbc1d681e1070a 0x152a03bc07707e6)) (q (w 0x131421943858932 0x1de03b863688ff 0x11dc0da85ad05c9 0xedc298876902e2) (w 0x16b628986910762 0x16de0c6818b0411 0x29404b80190ac5 0x154205840d0152))) (q (q (w 0x87c2b884c9040a 0x1e143a785a70b52 0x18360b98279036a 0x25c00281010295) (w 0x1d3c10485b30152 0x5840c6818b0486 0x16d428a83830c1a 0x16d60b984770782)) (q (w 0x1d840a0818d0405 0x14c408f81710982 0x1d3c1a2411f8a6e 0x145c29a860d04f2) (w 0x5cc0da87850b4a 0x158c2d8462588ee 0x52c29a81010486 0x80c05480970982))))) (q (q (q (q (w 0x6340c5874f0412 0xb8c31285b182c2 0x16b408f81730b6a 0x47e0f080e101be) (w 0x144c0d4828b0ed9 0x16d419785ac8b6b 0x144c348853108ea 0x14da2d6c3f30646)) (q (w 0x189623c85b582e2 0xb0a37cc2370ec9 0x415686df0c12 0x2cc05880750116) (w 0x175c000c49b009e 0x169c2d2857b0b7a 0xfcc1858625036a 0x1b7e16186de8af7))) (q (q (w 0x25c304856b0b8a 0x52c0498101081e 0x1454298804f0162 0x1d721e0c30b0782) (w 0xf041f9476181d6 0xbb437785308783 0x62c1e046ef88ee 0x1bbc0f0857b031e)) (q (w 0x21e0c11f07e6 0x168c2c085c30c0e 0x1be41f9830b0b42 0x18940f083c10356) (w 0x1dd431c4001823e 0x16b419780008783 0x603b811f07e6 0x19343b5821d0f09)))) (q (q (q (w 0x18942d8411f8d22 0x49c31584148af7 0x130c1a182030282 0x14d4306859f04f2) (w 0x169c28b81d5064a 0x15ec0da85af0f0a 0x1bbc06f80e10c4a 0xfb407080df023e)) (q (w 0x1dc312800107de 0xb4219400183c2 0x63c0c5873480ef 0x15ee2018412823f) (w 0x16061878313085d 0x1bd22d6c2c305b9 0x11c3c445b18f02 0x2c403a856a8c1b))) (q (q (w 0x18960a381010166 0xf0203bc02b00ed 0x104a315c61f04ae 0x16dc0a384c50eee) (w 0x12e2377c0b10f0e 0x100c208476b893a 0xbcc17b84168ef7 0x171c2ef839a8eff)) (q (w 0xdf403c83448bbf 0x17660b985d88f13 0x1e2e04b80930ac1 0x4040da80b10b4e) (w 0x1e1a3c6c16f028e 0x105c262860d0c16 0x1dcc3bf87790826 0x1b417c80568c17)))))))) (q (q (q (q (q (q (q (w 0x15742ba856f00c2 0x2c404b80930ac2 0x5bc0a381010f1a 0xf941bd83b70c16) (w 0x7f410442f987ce 0x6d42d48141028e 0x6d42d3878b02de 0x16b20fec16f0202)) (q (w 0x15be24c86050b86 0x49c2b7831105b9 0x52a2bac207028a 0x15242ba80a90402) (w 0x104c26284bd0a9a 0x7f43bf85d90af6 0x7f629580df07d6 0x15242ff830d0931))) (q (q (w 0x24c25e860d0ac6 0x15ec20984170ee6 0x14ac3bb878d0dde 0x7f22bac3f1065e) (w 0x7f600083e703c2 0xbe22d4c48904f5 0x7f400085750a56 0xbe617b877883fb)) (q (w 0x167c13685fd0709 0x104c2bd84bd0cea 0x168c2fc45758efe 0x22a2e1c77d0b5b) (w 0xa4413681630afe 0x21403a87710466 0x51c08080b10166 0xa2409f81e101ee)))) (q (q (q (w 0x176607081ad0356 0x170c17c826d0c01 0x15ec25e84388c0b 0x104a21cc6050826) (w 0x152413684bd0b86 0xbbc21c830d0a9e 0xb7a21cc3f10bb2 0x15d40a385df05e6)) (q (w 0xf941bd83b705f2 0x421c81ad0356 0x7f40d681ab01c2 0x169c3c5820683fb) (w 0xbe63c281b503aa 0x5161038145015d 0x7f60fe81a90c55 0x1d5a21cc2f70821))) (q (q (w 0x176605880b30126 0x1da302c49d0aad 0x8cc148460b8806 0xa44135859c8c57) (w 0x2142b181f10466 0x2c40598093012e 0x6ac07b81470202 0xb8c36f46ef835a)) (q (w 0x17dc2de85e10736 0x105c094877d0be6 0x16c4023860d0296 0x1dcc3bf843b0126) (w 0x4fc0f082190dde 0x7f407082890002 0x1e2403d80ae83fb 0x14cc20684c9068a))))) (q (q (q (q (w 0x16943c28223043a 0x37c1f381b50c9a 0x5bc2898769072a 0xf94193878280f7) (w 0x16ac02b81b500da 0x15e42bf85d70ae6 0x1e0404580290c16 0x1ec05880b300ea)) (q (w 0xe5c0b781470202 0x1522014c5130ed2 0x15e1db83f1061a 0x1ee23c81710a65) (w 0xf9c3c282750c99 0x88e289876901be 0x2c409482010709 0x17f40da804b0296))) (q (q (w 0x15c2cd859f0b4a 0xe5c0f080290446 0x144c03d8769072a 0x51c08085d88053) (w 0x14bc13682908447 0x15c11185750cea 0xe5c0f0802901c2 0x144c03d8769072a)) (q (w 0x14cc20782de8053 0x1426085b30486 0x16dc3a78203012e 0xfac17c8161031a) (w 0x51c0b781e101be 0x7842ec81010282 0x166a002c101028e 0x15e401682dd064a)))) (q (q (q (w 0x2cc03a808b0f02 0x40400280e10162 0xe541cb81e1028e 0xb603a8780800b) (w 0xa42045c0930b61 0x52c20b82010a5e 0x10ec04580470c1a 0x140f080e10ee6)) (q (w 0x2d20a3c00103fa 0x6d411385a7026e 0x12f40b9852f0f0a 0x105c0c581ff0402) (w 0x11c306814b082a 0xb7a045c0930116 0x2cc016860d065e 0x1dcc21d808b0096))) (q (q (w 0x1ea045c39503c2 0x6203dc4790d5e 0x15c42b08055055a 0x52c0c581b50b4e) (w 0x2a40528093012e 0x14cc20582de8033 0x1e2405582790992 0x7542d28145040a)) (q (w 0x16dc3c281b50a2e 0x37c1f5807b0032 0xa400281470116 0x600081fd072e) (w 0x18c2002c1290295 0x10438140018002 0xa6009814a8033 0x156a02ac1730b69)))))) (q (q (q (q (q (w 0x11c0a7407b893a 0x50c103408b8202 0x2cc015802c8287 0x18da016c14d0162) (w 0x1274222414589e2 0x13c016414789fa 0xb600081e10116 0xedc045c32507e1)) (q (w 0x6d6070861e82c3 0x144c2a483110add 0x4a432c83c10c6e 0x95c30881cd0246) (w 0xf9c1f182dd005e 0xfac0da804f029a 0xb400080db01be 0x147413c853483fb))) (q (q (w 0x17142cf85990d62 0xb7c19282c30b7e 0x16bc207847705b6 0x3840948123024e) (w 0x13c0a780fb029a 0x874372422383c2 0x15340cc842d0932 0xb7c1f483250a92)) (q (w 0x144c298840f05b6 0x3ec0a682230d22 0x1262111c04f029e 0xedc2a642438bfe) (w 0xb0e10e820484f3 0x19aa171c51b0a95 0x13c413182f98912 0xe160da802c864f)))) (q (q (q (w 0xf06033833500dd 0x184431b81cd0cb1 0x36c06f83850446 0x41f181fd005a) (w 0x1d140e282a28003 0x11f2016c28301ce 0x12620fec5c90bee 0x12240c342238c0e)) (q (w 0x4318438580b6 0x1682000c62d08ba 0xa4a205c1ab035a 0x9dc2be427384e6) (w 0x12c0a6440d84ea 0x105e02782de881f 0xa42000c0010c69 0x156a28ec23704d6))) (q (q (w 0xe84174452f89ba 0x148c2a0456f8752 0x15ce34f82048ae3 0x1cea2bac27d0e89) (w 0x15e60e281bb04fa 0x10522bfc2ad05b5 0xbc429845ab8806 0x16c613a85a08b5f)) (q (w 0x3ae0e680eb0545 0x113c30483110865 0xd9a2d9c1290806 0x6940b545b5856a) (w 0x13742918443087a 0x16f629f853d0912 0x19322dfc5230a75 0x137421f45c584e2))))) (q (q (q (q (w 0x175e232849d0aa2 0x17662a884dd0879 0x11942eb849d00fe 0x154424987348baf) (w 0x17de14387448bc3 0x7e4305c2610de2 0x116c3b7814b01ee 0x4a422d85e109c2)) (q (w 0x18c427685d70c66 0x18940a545e189f2 0x172a306c6b10032 0x172a312c3b70762) (w 0x189437b83250c02 0x82415682ab03ea 0x1834172465984e2 0x1a7e19482de8c1b))) (q (q (w 0xec4306865908b6 0x1c04138845b076e 0x7d4058460d84e2 0x180404585ca8cb3) (w 0xab415586590c4a 0x170436f465984e2 0x116c34f83b70c4a 0x183409386590252)) (q (w 0x12e4249854e8b83 0xfc419182930352 0x18cc23285c10cb3 0x18e4138860d0252) (w 0x187c00086310bc2 0xf7c31c45c1809e 0x1782306c2710bc3 0x1a7e1d6860d0e02)))) (q (q (q (w 0x11940a3835f0a09 0x13b427c86390c66 0x18cc2328658828f 0x4a43068121028e) (w 0x187c1d680010d3e 0x99433f41478b82 0x7140dd816a8b83 0x183407382a68c1b)) (q (w 0x13b409f801f041a 0x40a38257041a 0x51e12b871a803f 0x7c0da820d01b6) (w 0x9c42b940018002 0x10f40d2813a803f 0xeb41f841a58886 0x110e3718366836b))) (q (q (w 0x15221a4c3490011 0x19403745738a26 0xa1c2a941bd837a 0x43164659894a) (w 0x1a7e27a85048003 0xa4a357c23f0529 0x104208fc26f023e 0xfc2358c2ab08ee)) (q (w 0x4b410146df8b02 0x4bc10346e384de 0x16842ce856903ea 0xc34184842e8ddf) (w 0x17f424d43098dbe 0x6be0d782948dbf 0x42237bc3d506c9 0x124c218410982ee))))))) (q (q (q (q (q (q (w 0x14d428884bd0ab6 0x143e287843e8e03 0x1cd627a8545087a 0x1b5239dc23d0a65) (w 0x120429c46d581be 0x10723b7c4ef0eaf 0x122429f47718906 0x1c5c13e82a08ee7)) (q (w 0x1c6638c864a84fb 0x1dde24281190835 0x1de621e807f087d 0x1c2a3bec4070835) (w 0x101c3bc477f89d6 0x141a3c1c4f708c2 0x1c2a3c3c4f708c2 0x197e27584810cbe))) (q (q (w 0xe54385c3af07dd 0x8fc02a82948f13 0x1e2e105819680ab 0x2b23c6c129040d) (w 0xc8c16c478f81c2 0x1e4e25285568f23 0x1ea3cac33b07f9 0x13ec397407b89f6)) (q (w 0x1d8e11087628e5f 0x1e5e25183cf0aad 0x35e1ff831901ad 0xb6a18cc4ef0e4d) (w 0x13fc1b5472788ba 0x60e0c1811c86d7 0x7c23ccc25f0a7d 0x155a3cdc1130416)))) (q (q (q (w 0xf842ab479d87a6 0x147c32c479f8946 0x1e8602680b28cb3 0xa423d1c4f70a09) (w 0x6c414947a584e2 0x13dc23285048f4f 0x1e8e23087a28f53 0xffa3d5c0f307f9)) (q (w 0xdc1b447ad81da 0x13e4282403786ca 0xdc428247af89d2 0xcdc200450589f2) (w 0x175e27b85d68f63 0x1cd23d9c0e907f5 0x7b420d4735893a 0x1ede04d82048f6b))) (q (q (w 0xdba3dcc09b0161 0x9643c542c7858e 0x1eee02580b28f17 0x12da2dfc4810b7d) (w 0xf0c344419f833e 0x1ef613882048d13 0xda3d6c3d30f59 0xe7c1c847bf868e)) (q (w 0xce402e80728723 0x13b410685068f83 0x1f1613286708f87 0x11ca32cc4fd0cb1) (w 0x147c3ab47c7827e 0x65424d475789de 0x119427485068f93 0x1f3611e82908f97))))) (q (q (q (q (w 0xd223e7c65b040d 0x13fc1b383690596 0xb2c031803a8693 0xd9e0db85828077) (w 0x94c25081b90965 0x13ec21e43698a7e 0x110427f82cc8b07 0x13ec22247d1887e)) (q (w 0x9dc33a47d3893a 0x8c08e47d584ea 0x106c2b281810faf 0x1204338853909ba) (w 0x1f66077875c8303 0x15c60b582530ae1 0x1a261ce83470d11 0x26c32dc65b0409))) (q (q (w 0x13f41a386f68fb7 0x9c41da868c8def 0x1f7623287c28d1b 0x19aa25fc4bf06a9) (w 0xf2c2fa466b890e 0x13ec38247df89fa 0x14401d47e1893a 0xbd617a82d68077)) (q (w 0x1f8e24983ad0aad 0xdba3f2c3030565 0x1fa62ad87e789be 0x1fae28983b50a91) (w 0xdba3f6c4830565 0xc543e847ef8122 0x1c3412447d18882 0xb3213ec27d0e2e)))) (q (q (q (w 0x8cc342470d863a 0x1c5e07082948d0b 0x12b239ac4650e69 0xc5e25984bb062e) (w 0x12ea256c0230565 0x19fa3f8c487066e 0x112c39b47f384be 0x7360e687608e6f)) (q (w 0x16fa3b0c4f70ef1 0x28c01d45bf89de 0x15ee225857a8077 0x1e9a0c0c4eb0301) (w 0x113c304477981ba 0xda623383688c13 0x110622084d70889 0x19ba0c0c46b0301))) (q (q (w 0xc14062444581fe 0xe9c3e247a78602 0x1d403b86a68f8b 0x7a40f2818d043a) (w 0x74435982070292 0x5c40f240778252 0x4a40e880770292 0x1dc00581e880ef)) (q (w 0x4a4227814b03a2 0x7a203bc0ff0806 0x1040a547f5820e 0xe8433d40418256) (w 0x4a437d412b8a42 0x26c02780ae8743 0x19ee18084ac8a43 0x120432f84190836)))))) (q (q (q (q (q (w 0xd0404a83568fef 0xfea3fdc2bb0ff3 0x87c10147fd86ea 0x1bb421847ff843a) (w 0x20060c7818d0ddb 0x100c401c2bb085d 0x201e04d80ae900b 0x98e24482630a7d)) (q (w 0xefa04ac09506a9 0x81a1dfc59f0bca 0x4322f2c09d03ae 0x1624086480982de) (w 0x202e04d87ce821b 0xdba2adc4ab0ab5 0xff2406c4fd0796 0x1732407c337074a))) (q (q (w 0x3740d743838706 0x173632b854a835f 0x195e1f882ef07dd 0x16562b485950261) (w 0x1912334c3710cd1 0x10c2408c4f509ee 0x1aca409c207098a 0xe6240ac12d04ee)) (q (w 0xe041ccc59b0bba 0x166e0c784988703 0x8c626e84e50461 0x1f722eec1210e41) (w 0x7443db472189ee 0x10fa3eec2690f6f 0xe421e481788be 0x4a41014819887e)))) (q (q (q (w 0x2076094814c9037 0x202a40dc1d11035 0x4a406a481f8252 0x208611c868e81ab) (w 0x1102411c4fb0aa5 0x168c1114825856a 0x209e01082b28447 0x1f5e20d87d70831)) (q (w 0x20a61da809b003d 0x80a415c0e10525 0x1d442af46ff8dfe 0x822417c09b105b) (w 0x5e4209435186a2 0x113c06a483182ea 0x4a423f869481ab 0x1c6615d87189067))) (q (q (w 0x1e722c6c58d0b39 0x11fc101483584d2 0x13c0a7447f8252 0x20cc1a886fe906f) (w 0xa521a8c12904e2 0x144c29941e383c6 0x20e61ca81668dff 0x1ab241dc0ff03c9)) (q (w 0x130c401483d847a 0xab420a464b8c96 0x21c37748038202 0x7d42ce483f8112) (w 0x105408484109083 0x10460e981e48213 0x15221c4c3890f09 0x53a20ac3b7092a))))) (q (q (q (q (w 0xfca421c0fb035a 0x211619482df05e6 0xca4155843907e5 0x10e613682e28557) (w 0x158a423c1950b45 0x14c2424c59d024e 0x14ca425c51506f6 0x1f32426c5170472)) (q (w 0x9421b484f81c2 0x1642013c09b004e 0x822428c1310b32 0x12f421848538242) (w 0xa3c0a086b290ab 0x6440cc843090af 0x1acc0a081e48863 0x13220a0c1d1051e))) (q (q (w 0xc442b9437f86fe 0x20e046808290b3 0xba2046c3d30f29 0x1ff21d2c39f074a) (w 0x14ca42dc0f3074e 0x9c42a545178a2e 0x52c404814c90bb 0x9163aa82449013)) (q (w 0x97c151475582e2 0xb412d874490bf 0x218607083f2805b 0x13ec25582870e09) (w 0x145e11b85168957 0xa2153c259054d 0x5cc0a740298016 0x74407c84228e0b)))) (q (q (q (w 0x101c2c1442381fe 0x1042431c45f093a 0x89426444118472 0x219614187e0844b) (w 0x205a03ec09d00f9 0x205e27d8407093a 0x163a433c1290869 0x117c20c458f8b76)) (q (w 0x27604e874c8b77 0x124c26286990aad 0x10ce09488670866 0x1a662f28121102d) (w 0x16822ddc4070b75 0x1f541df474d84de 0x1e560768794877f 0x51e077820b028d))) (q (q (w 0x92a433c4670fa5 0x7242ab8775094a 0xa1c3c947758506 0x792434c6a90f27) (w 0x8ec2d044c18982 0x1f2439b486b846a 0xaf41ab47c98cc6 0x13ec143855a86af)) (q (w 0x155e2498556850f 0x19921abc09f06ad 0x8dc148455b90d2 0xfe01f80b08ccb) (w 0x1542434c4d30e45 0xf4c2ad431d863a 0x21b61e9872e8ab7 0x274437c1910261))))))))) (q (q (q (q (q (q (q (q (w 0xd9c39e409d8bca 0xa52126c25d049a 0x66424c473d82de 0x21ce17782de90e3) (w 0x21d62a5859b051d 0x1a8a43bc33307f9 0xbbc16b48798392 0x21ee30682a285df)) (q (w 0x15f60cc81790af9 0x1bf243ec16d0ce9 0x4442ac46fd88d2 0x21fe06e80b08ab3) (w 0xba2440c4a1087d 0x22161998883873e 0x221e1ff83fb101e 0xff2444c3d110ed))) (q (q (w 0x9c42f8488b85fe 0x106c01087e48be3 0x136c0fb8021883e 0x37432a41f789ae) (w 0x17de2fb874a89b7 0x1d2e3cd872d0041 0x148c0b586e91101 0xe8c17446e989ba)) (q (w 0x7443de479b873a 0x223602180ae8fcb 0x81a447c4930881 0x11bc28548918242) (w 0x17ee11985fa8a17 0x1ec22d6c5ad08f9 0xf1c1e882e9074a 0x1f923d8c0ef110e)))) (q (q (q (w 0xf4c3d948938136 0xb0415f86a4912b 0xb0609786a6857f 0x42a352c2b5111d) (w 0x9bc353458d8b1a 0x12240b5488f84d6 0x1d36135874c912f 0xb72122c1750489)) (q (w 0x9340cb4899865e 0x1c159419781de 0x108e07e8422849b 0xc6e18d831507f9) (w 0x226e20180ff0825 0xa9c150817f04f5 0xa9e38681a482ff 0x2202386c0df0f75))) (q (q (w 0x1a1429347bb8db6 0x1c8c0b5452783d6 0x14ec2d4829e8d0b 0x16a627487f68a77) (w 0x35a379c4ef0de5 0x16fc30640d787a2 0x82c089874a8fef 0x2276142816a8e97)) (q (w 0x206a44dc44f1135 0x5ec20d489f84e2 0x48435247d78fae 0x199e14286668d4b) (w 0x21aa3bec45f0ef9 0x123c29f48a18ad2 0x792247c25302d6 0xe341a548a381f2))))) (q (q (q (q (w 0x13e433440818102 0xe3627587a28697 0x170a046c0ed0119 0x114c40e45c382e6) (w 0x1f60eb807c8cd3 0x16a20fbc4cb03ed 0x13cc3a545a988d6 0x1e8e09688008e97)) (q (w 0x272016c2830059 0x9d417140038006 0xb8e2268804813b 0x1f2a03ec34100f9) (w 0xeb43ed47cb89ee 0x20063f0872f04d2 0x16a63bf84d70b51 0x14f429f8523112d))) (q (q (w 0x1072402c2530a47 0x3743d0481d8566 0x229607e81e8912f 0xff243fc04b10fd) (w 0x13a434f43fd81d2 0xa3614686ea914f 0x12ea375c2fb0565 0x5a614a81a902d2)) (q (w 0x13c4354875302d5 0x1374267853c8ea7 0x149e07f85268a7b 0x102a3ddc53d0f75) (w 0x6ac13948a9846a 0x9ce10886fc8357 0x41c3fa82ad0cf1 0xe1c09b80b6820f)))) (q (q (q (w 0x124c412882e816f 0x26c429809b0b9a 0xe1e1388467026f 0x1f42c880b706a9) (w 0x8742ca81310682 0x1a3c0c880430092 0x7443db8207100e 0xd042ca407d8136)) (q (w 0x109403e861a816f 0x1a9425f4679827e 0x1bf636487cf0d4b 0x744337814300f9) (w 0x148430941438136 0x109433c88070286 0xd5413b80b68287 0x2de04d87db0f9e))) (q (q (w 0x7ae11d873d03d5 0x19e61da809b0df9 0xbc1ac46fd88ca 0x201e04f82070e7b) (w 0x90a412c0e10521 0xd6425f85eb0622 0x16405c80088487 0xb6a02cc0c30192)) (q (w 0x66414040b985da 0x32612184bf06aa 0x26c121c7e50c3d 0x17f442185988503) (w 0x48c30e8499009e 0xeec224845f03aa 0x4dc10282090b9a 0x9c41c38613003e)))))) (q (q (q (q (q (w 0x26c21282810c32 0xeb442d862e803f 0x165401786c906b2 0x26c103834d027e) (w 0xa063db827703a2 0x1edc134825f0db1 0x2242128281042e 0x7e00f8143010e)) (q (w 0x26c3e7873d016d 0x7e00f861a816f 0x1eea0a1c1e3029d 0x2014121825f01e6) (w 0x119433c862f074e 0x26c00f84f709d2 0x9b4205401f8c36 0x20020f1c2950522))) (q (q (w 0x9b631c82438a3e 0x9b2140c1910b29 0xcfc1aa401f803e 0x252176c3b904db) (w 0x48c35940958682 0x27c3ad434184ee 0xe1e277877c813f 0x1e32205c1d11075)) (q (w 0x116c0a745eb83a2 0x82c14f414f81fe 0x43c0f946138392 0x14ec13d84e10416) (w 0x9640e4820b0c26 0x184e1e2872e8a77 0x200a30cc3e10f25 0x1cfc291461d88b6)))) (q (q (q (w 0x4a415d86d28a47 0x1c2413485568da7 0x1ed22abc09b105e 0x197c338818109ba) (w 0x60623584810ede 0x12da32fc3ad06b1 0x98c3a946d98912 0x26c32f855684c7)) (q (w 0x5460a887108aaf 0x18663cf86191139 0x126a32fc2690fc5 0x16ce2fe86090b66) (w 0x204a388c4030611 0x26c1aa473d8252 0x11c3674753867e 0x1ed643885488eb7))) (q (q (w 0x1bec2cf81950dbd 0x8cc0b442e385c6 0x147c3ab83190726 0x3c15741698902) (w 0x15aa007c2dd05ae 0x1e0236fc089010e 0xd3c2174095812a 0xbec20c434f8986)) (q (w 0x109c1ac42ff85fe 0x1d4439444278f9e 0x15fe024857e885f 0x20bc384854706b1) (w 0x9c409b45478136 0x1d4609087ce8df7 0x7a181c3030a81 0x3843dc454183c2))))) (q (q (q (q (w 0x9d42a647b9809e 0xe2c1d547bb8a36 0xeae1b8869e8717 0xd9234fc49f0e81) (w 0x48c424436589a2 0x21c044875f0e83 0x1334434475f83a2 0x10fc365843c9003)) (q (w 0x200e226877a8d97 0xb3a409c39d0f65 0xf5c3fe483b806e 0xe761ce850101d2) (w 0x184212ec25d0ee5 0xf1c1ce4773809a 0xa6e14d853e873b 0xba23fec4fd0d41))) (q (q (w 0xf0c4094843866e 0xd9626583649027 0x12a625482c50b05 0x2e058800b0159) (w 0x1aba082c1050825 0x118421e4583835a 0x205a357c4f7080e 0x228a424c8630072)) (q (w 0x119c37448538482 0x16de2db82928dd3 0x2c40ea80250d4d 0x16dc10282090016) (w 0x118420f40258e9e 0x3cc12582a08d4f 0x185e000861690b7 0x13ac20f81830ac9)))) (q (q (q (w 0x12041c3418388d6 0xcfc1bd8352870f 0xbbe17982ee86a7 0xef2431c2f70731) (w 0xf2c3fe422f845e 0x21c613885cc90d3 0x19d244ec2010c9d 0xc5416748a3861e)) (q (w 0xc6e18d82cc862b 0xc0a01bc3c3006d 0xc0e26784dd0602 0x20421e1c0870ac1) (w 0xfca267c63d0da6 0x1a7a31ec329072e 0x11ac35b48ab858a 0x22b61d983588d6f))) (q (q (w 0x1243cc21110f1 0xac0584005809e 0x74444848af8086 0x13fc16287129123) (w 0x5e40b982948e27 0x1c0e02187029163 0x1d023e8c7d10971 0x1fec00148b38472)) (q (w 0x26401f81b28007 0x16842cc85690b4e 0xfe14a8291031a 0x26627584070d4d) (w 0x101c408850f0d5d 0x1a9e19a82e88a1f 0x210a050c0a10691 0x220c1fd43498666))))))) (q (q (q (q (q (q (w 0xf34074871d101e 0x1cac3b0481186e2 0x92c151472b89ea 0x206040822c8ec3) (w 0xb2441c1d50e81 0xad4221402d87be 0x96c25086dc8887 0x6ec125425b8496)) (q (w 0x1b7635180e70e36 0xc6a3c3c4eb0f0d 0x101c357843f0072 0x1b3218dc4f708c2) (w 0xe621e843f0072 0x1fda3f7c7ef0411 0x22aa39fc1bb0e7e 0x120c2dd47f789fe))) (q (q (w 0x1bdc3df82ce9157 0x12402185628def 0x1036138840c8f7f 0x11403680110165) (w 0x134c13d86848023 0x1e642918489099a 0xf6c3fe404584a6 0x117c3fb406d8946)) (q (w 0x148e3da854c89a7 0xc942a4831105ad 0xc941f642d7876e 0x15f42b94685876e) (w 0x1934348821d0a62 0x14c3ac421d8a26 0x15f627e857480a7 0x1e92165c2cb06d5)))) (q (q (q (w 0x38410e436b81c2 0xb2e05182ca843b 0xfba05fc0bf0d0d 0x5c4149421d843a) (w 0x384138802506d6 0x195606f86548d0f 0xb2037c06300dd 0x5c4012402d89fa)) (q (w 0x101c23185588eb3 0x7418282b288c7 0xc1604483c2803b 0x1b3c044800d0cdd) (w 0x7be0f78020801b 0x1c9a1e1c4f30eed 0xdec34e4559809e 0x15342a5818f0626))) (q (q (w 0x144c39d82f7051e 0x19d2393c23d0d22 0xa4429b818d05e2 0x14de02a86f9052a) (w 0x3a4444867f05d1 0x7c1ce83a704ca 0x3bc12c817e8eef 0x16ec33d838682ff)) (q (w 0xbdc34d467b8902 0x144c348853310ea 0xc4c289853506f6 0x143a34dc7430c9a) (w 0x131c1ab450f88c2 0x131e052829086af 0x1e66102886f040d 0x1b962cd852b0dc9))))) (q (q (q (q (w 0x8fc14781730a65 0x1aac17882f4851f 0x6642b942ef85de 0x13a413942f58c9a) (w 0x1fde27487a88f6b 0x19da287c4250a1d 0x77405f4677841a 0x77622f869e817f)) (q (w 0x1ada01bc347006d 0xea4247469f89d6 0x60627581808753 0x22b2247c4d50dd1) (w 0x115400242b7856e 0x1660728058800b 0xff226ac26f0b6d 0x1b2a1fec39f078e))) (q (q (w 0x16de25a843f033a 0x10fa309c5250c25 0x13ec26e86c5033a 0xc861998320833b) (w 0x90437f81770d59 0x14541bd85348d6f 0x1b1619982e88a2b 0xb0a374c16f0825)) (q (w 0x1d2418c421f843e 0x21be27784810587 0x1a7c17482c903b9 0x3120eec4f7080e) (w 0x9fc13d824b00b6 0x44c37585b680b7 0x1df420384ff0236 0x316279845f0b76)))) (q (q (q (w 0xfe2282c46b0a09 0x21dc17443c98792 0x16de187885887f3 0xc2e186830b0ae5) (w 0xc360c881990869 0xfee1fd82fd07fd 0x150a34fc83b06c9 0x1d3a2a1c4530252)) (q (w 0x15740ea8079044a 0x5dc08485890ace 0x100c2d5877b0026 0x42605e839080f3) (w 0xed40bbc42d097d 0x92112c09b0a8e 0x1caa012c15f04d6 0xf642aa4391893a))) (q (q (w 0xcc0d345ab8a4a 0xce22f81390882 0x166a09cc00d1141 0x9e409885970c0e) (w 0x91c11087ff0872 0x8dc13c86e48263 0x5c413885130e86 0x25c09c81710262)) (q (w 0x1d3c349852b0d0e 0x4c6070836b04e2 0x124209cc44b0ef5 0x1bfa0c2c185060e) (w 0xbd2110c4791062 0xa0c3024279876a 0xc1e423860685eb 0x167c3df80b905b9)))))) (q (q (q (q (q (w 0x2e624d85fd0bfe 0x1c7a21cc51310b9 0x13342a8449181d2 0x141627585048b2f) (w 0x1e022cdc4d10d3d 0xecc04546878ff2 0x1a4e00e81868117 0x10d229bc53707e5)) (q (w 0xc34149818b031e 0xe5c2d783ec886b 0x1a7e12f871a8b5f 0x1f3a372c26f0acd) (w 0x1c62112c427044a 0x119c33c4427913a 0x88c0c486ca8dd7 0x114c22188328313))) (q (q (w 0x2232221c2710252 0xf3c43b4719812e 0x926124861a879f 0x1b9a12cc2590c35) (w 0x24c37746e785e6 0x17962f287808e37 0xf0a38fc5190a45 0x89a395c40708be)) (q (w 0x20c628d81d504ea 0x18aa1abc357013d 0x75c441462b81c2 0x12e02587849067) (w 0x12a3c2c78d0c65 0x52c0b983410ffe 0x113c44d80d50816 0xc5a025c12901fe)))) (q (q (q (w 0xa5c13d827f090a 0x96e14c825a81ab 0x143a14cc4af0fad 0x26c3c24317893a) (w 0x185431681d1003e 0x29c0a544af83c2 0x24c04b84230cde 0x4a435985eb04ea)) (q (w 0x4261e381088a1f 0x1adc32685af0fa9 0x1e8c0cd43c78a26 0x9dc0c98497025a) (w 0x66e00681f48327 0xb023b2c2390ec9 0x74432e82070322 0x34c18f80ce8323))) (q (q (w 0x3ae12f80ea819f 0x6ec306824b0e49 0x17ec34841bb81ce 0xe5c41c42c18c9a) (w 0x123c33d876e863f 0x19ec0c0446388c6 0xe601c84b88303 0xbec25d43f787ee)) (q (w 0x15943eb80230566 0x13ac0c0448f89d6 0x6ac43581e28303 0xdc440941ab8ad2) (w 0xac615882e883c7 0x186a2b2c23f0b45 0x137441145fb8002 0x1e1639a8725893a))))) (q (q (q (q (w 0x1e3624f82c50881 0x1a0a301c08f0c05 0x11a6234868389ee 0x3023d1c4ed0f51) (w 0xacc0c140c18716 0x11843414183800e 0x1a0e11e868e8717 0x282136c3af04d9)) (q (w 0x83c38740a187be 0xe41fa831a875f 0x1e1c230840709ee 0x20cc104431b871a) (w 0x124c0c4438d840a 0x8f40a04189884a 0x1f5e12088b287eb 0x1fc44041e583ca))) (q (q (w 0x97c2de88050a7a 0x1fe23284f709d2 0x223a29ec27107e9 0x27e0e88141013e) (w 0x18ea2dec7a30c35 0xac404c46178c2e 0xc4c11747a38236 0x3a41d280c28fff)) (q (w 0x127c250816b0102 0x1c3c0f7872b09ee 0x101c23085bd06e6 0xc6a040c61b09da) (w 0x118420384f707ee 0x106c3f6809883df 0xa9c040800703da 0x13dc387820f03de)))) (q (q (q (w 0x1184203861b09da 0xba2040c5bd06e6 0x3640628483017a 0xd841af81a10346) (w 0x1abc21f86cb0e0e 0xe2c230840709ee 0x3662de83710c36 0x124c39a84390c71)) (q (w 0x604203863701b2 0x2041b8838b0c42 0x1fba040c5bd0c36 0x110421e812109c6) (w 0x68e1b8862e81b3 0x4843e941ed8b7a 0xd7e234861a83df 0x9a413887850c71))) (q (q (w 0xe2c26282048717 0xe2c23c838c87ef 0x104c07d838c8873 0x116c1fb861d0872) (w 0xe3604d838b0c62 0x127c250879b04c5 0xe426e868a84c7 0xcec1c6863704c6)) (q (w 0x1194387887f0c22 0x26c30d84ed09ee 0x185201cc62f0c5a 0x7b430f8039075e) (w 0x1c8430d84ed0102 0x1c8430d40398c36 0x186c276870e8103 0xe4433c863883db)))))))) (q (q (q (q (q (q (q (w 0xe42de81ed0a06 0x39430780b283db 0x1e9c06380db010a 0xba40ee86f1045a) (w 0x13b40ec852909a6 0x128430d872b02d6 0xf8c2de83730f06 0x31e20384f70072)) (q (w 0x1bc406384df0e45 0x186c395816b03b2 0x31e01c87830942 0xd84004822d0105) (w 0x1e8c06381a506ba 0x13dc0b581d90a52 0x1cac203846509da 0x16f41b984d30c36))) (q (q (w 0xe43c184a107c6 0x600086148107 0x7b401c861b0106 0xf7c30b408386be) (w 0x9a41f1861b0fb6 0x151418b835f0106 0x31e01c85d7075a 0x144c2f880810c3d)) (q (w 0x2040c0c70c72 0xd7c30d80810f06 0x362000c6370072 0xba4383849f07ba) (w 0x42e0812b06e6 0xf8c2de861b09ee 0x20c23282690072 0x41da87da8003)))) (q (q (q (w 0x20c13480c70c72 0x7c31640018072 0x60201cc00103c2 0x1b42040c4e908c6) (w 0x18c436b86150f6a 0xba2040c0010102 0xda4041c48707ae 0x40f082130ade)) (q (w 0x204090878d0f96 0x1fa063c03908ca 0x4843c680c70ade 0xdc431784650102) (w 0x17842eb407f8072 0xdc4317807f0c72 0x1dcc05840398072 0xe601c87f680ff))) (q (q (w 0x2060e881e5040d 0x1df2063c0390c6d 0xa8c13d8485091e 0x9cc125829901ce) (w 0x13ac00081e10942 0x3663c18461080e 0x8f4070838b0521 0x4ae063861f0002)) (q (w 0x1b0202cc08500b1 0x21c044840b0fae 0x18c430a804f088a 0x60600080c710f2) (w 0x40f0848f0835 0x696230840709d6 0x36609580d90301 0xf3438983a50f65))))) (q (q (q (q (w 0x18bc1b887a909a2 0x60a06cc62d01b2 0xc6c0d282a70906 0x38411e87a48257) (w 0x16743af85208303 0x74404d82070246 0x69637e80d88307 0xb343c381510131)) (q (w 0x127c00e818500c6 0x12e425d807300e2 0x18543b981cb0676 0xf406c834d0072) (w 0x148405780ad01b6 0x18c201cc0d90136 0x101c09540738816 0x3641a6800103c2))) (q (q (w 0x1f5c36b409989ee 0x185404c863100e6 0x3a43f2861f10f2 0x401c80870112) (w 0x36406386390136 0x74442981828073 0x1a3c3af859c80e7 0x18ba04cc1d110a6)) (q (w 0x119431c81a50072 0x43ee87848073 0x166a000c0d90072 0xf2c2668365063a) (w 0x31e107861a8073 0x1c5206cc26b0dc9 0x95c30d412b89f2 0xdc401c83aa82a3)))) (q (q (q (w 0x186a0c1c4f50002 0x14442b64185841a 0x2ba0d2c551096e 0x154a0eec0490112) (w 0x17da0cfc4a5033e 0xf5437b41e587be 0xe541f741ed85ce 0x83e2668748841b)) (q (w 0x18c212bc7770c5d 0x109422f80c90c3a 0x124c090844104e7 0x12fc3e784c3056a) (w 0xed414cc35506b2 0x219431c82570136 0x7c0a2853a84af 0x51629682570c2a))) (q (q (w 0x151a12bc27b10bd 0x15ea153c2bb08a2 0x18bc08180e11162 0x15bc3ab808d0c62) (w 0x8ec0d786110f3e 0x199c0f0801f0c66 0x5bc260401f82da 0x8ec45882950e76)) (q (w 0x1e5c40782e8811b 0x199c1e9833b07fa 0x23406d80e10c5e 0x8ec0d7861102da) (w 0x7c31b41038c72 0x94a00fc6390206 0xba433f805d037a 0x3b419d888907fa)))))) (q (q (q (q (q (w 0x33402d405d874e 0x16e13d81c302a6 0x186a066c2610c35 0x43c30d4103822e) (w 0x45e0f9861a821f 0x186a0a9c1fb0c35 0x7e430d41af84aa 0x70e0f8861a837b)) (q (w 0x186a047c08f0c35 0x13c430d41f189da 0x7e6279861a83e7 0x186a0fdc20b0c35) (w 0x93c30d41d983b2 0x8ee128861a8417 0x186a089c1130c35 0x46c30d41198232))) (q (q (w 0x85e0f082168237 0x852109c1e10425 0x78408e421583c2 0x786132861a823b) (w 0x186a127c6a90c35 0x1cc430d42518e5a 0x76e0ed861a84ab 0x186a130c3270c35)) (q (w 0x9f430d42658c16 0xb363e2861a84fb 0x186a18bc78b0c35 0x7dc30d4147828e) (w 0xc6e2ad861a83ef 0x186a18ec74b0c35 0x19dc30d43278a76 0x5fe0bf861a86bb)))) (q (q (q (w 0x186a1afc3c30c35 0x1f0c30d40c5818a 0xd96301861a86c3 0x186a1b4c72b0c35) (w 0x4319426384c6 0x85a1c6c6350717 0x9243ec4391827e 0x15d40e281650722)) (q (w 0x187a124c3cb09fa 0x92410c43ab8506 0x1ffc3264249827e 0xb721d7c5130a96) (w 0x2ba185c30b0b6e 0xd0442040af83ea 0x108a1e1c1d1040e 0xbec20e43dd84ea))) (q (q (w 0x229217dc4830976 0x9d41e143f78112 0xf0e07e80f90d66 0xff60ec820b0379) (w 0x159212ac255083d 0xe7c3ca4413846e 0x51c30f439f878a 0x15fc23e414784e2)) (q (w 0x212c2f983c58ad2 0xbbc0b385670b42 0x814216812f03aa 0x1d3c3a184970412) (w 0xf12097c4510c9a 0x8dc20985a10bf2 0xbbc11785151096 0x1e444b8330845f))))) (q (q (q (q (w 0x212c23e82ad05be 0x15a43df83bd05c2 0x16742e985f30bce 0x7542b381630b42) (w 0x25c117842d0d2a 0x12541538451025e 0x144c1478743092e 0xf8c0b1c64d0e9e)) (q (w 0x218a117c147027e 0xab634886ff0a2a 0x58c097861d03e9 0xb84425847d0806) (w 0x16742f685f9077a 0xab411e82370826 0x193424a8497051e 0xd341f185130e86))) (q (q (w 0x3a4407412f84e2 0x219c09085e482c7 0x1fec05c834e85df 0x1ca421784270576) (w 0x1a1a1a7c09b04da 0xd3c31982ef056a 0x1854346863909aa 0x9c15b800b0ca2)) (q (w 0x18e2177c09b0162 0x195c1d683b50eea 0x1efa1e2c2b70b96 0x2c41e285930006) (w 0x18b404d826d0c2a 0x11441a740038c3e 0x21c00f803e84db 0xb543fc401f847a)))) (q (q (q (w 0x18dc00f82ef0f02 0x135413686330486 0x1a340138639004a 0xc32880b10016) (w 0xe316809b056e 0x12940328751034d 0x1dd4141824b075a 0x18ca00fc1c90eba)) (q (w 0x7c31c82a70dd6 0x38406f861f0c22 0x18b404d800301b6 0x9cc33c40038c2a) (w 0xd5409484c30c66 0x18b41da809b0f9e 0x1a941ac40038006 0x22141ff401f8f9e))) (q (q (w 0xa641d68886804b 0xdd431980b101b6 0x18b404d86d3009e 0xfe001862f0a02) (w 0x1efc37382bd0f21 0x16741df885107fe 0x1adc04380ef040e 0xee430f81d100fa)) (q (w 0x9dc13a83ad0776 0x4dc00f86fb028e 0xdd4153863308ce 0xc01f862f0c2a) (w 0x144c280862d0136 0x18cc3bb838c8007 0x5cc374401f8c5a 0x1960f98326807f))))))) (q (q (q (q (q (q (w 0x15f209bc7d50e85 0x15420a3c6390bc2 0x5ce27e852507aa 0x10541cb839503f9) (w 0x69e28985350a66 0xc0427088270379 0x964338831910de 0xa3c0d3424383f2)) (q (w 0x9c4289822f0c5e 0x8fc18f862e834f 0x14cc117885d0a2e 0x2182136c6ab0a26) (w 0xec40b3831f05e2 0x8fc11b826d0c5e 0x8bc0d385c510ba 0x11b4204831d0c3e))) (q (q (w 0xddc22141a78a26 0x1404097864d075a 0x622117c2710006 0x1a6c189823f046e) (w 0x117c203864d0e86 0x1d9a0c4c63309fe 0x8dc111804f0a56 0x1d0c34d8313047e)) (q (w 0x62431884590c9a 0x9c40018615045e 0xec02980088313 0x374308833b0396) (w 0x18cc111852b0526 0x18bc0748513051e 0x8dc393800303b6 0x4c43a18313055a)))) (q (q (q (w 0x624138864d027e 0xa4411981a68077 0x18bc30a80e1109e 0x9c4001812f045e) (w 0x11dc13640538076 0xec411f823d02ce 0x1d0c32682910cca 0x624317863101c2)) (q (w 0x9c401d812f00a6 0x3e4382403b8006 0x184196801080a7 0xbdc23e40118366) (w 0x8f429a873b00c3 0x6540cc86b281f3 0x213407f8060825f 0x1072030c15f0822))) (q (q (w 0x2da0afc4850232 0x26c40586c902ee 0x14ba05bc089076a 0x21c2b1417789ae) (w 0x69e3a9869c8313 0x33606681030379 0xb3a081c12f0a95 0x13e41b8812b006e)) (q (w 0x1da40c58854806f 0x417380368257 0x1acc015865c806f 0x7418080c08057) (w 0x79412982f88183 0x14fa0c5c4fd0cb2 0x46416141e183c2 0x96413d81f3091a))))) (q (q (q (q (w 0x8be12c873f0546 0x217a11bc3a30cf9 0x9a406b423f8392 0x17ac40d83710122) (w 0x65a06bc615095e 0x3bc06b81978422 0xd9a06bc635071a 0x3bc42f80d30176)) (q (w 0xe9c02240d387a2 0x11604880d304fe 0x11432e8269047d 0x6a4351404581de) (w 0x185410b804f029e 0x11606b8501008a 0x1cfc25d846d042d 0x14b426c83330d3e))) (q (q (w 0x140402280ef0c62 0x1b4c1c6404581ae 0x35e316861501a7 0x35e06b81970c69) (w 0x1143cd825d04ad 0x1a7c0e48216832f 0xa241f1863f032e 0x85e02282e8832f)) (q (w 0xe8c243829b0801 0xd2c0f18349042e 0x35e06b819706e2 0x1143f9839d05d1) (w 0x222c29f404581ae 0x19430a40d78746 0x114316801f0da6 0x112418e85ee803f)))) (q (q (q (w 0xba2032c45d0c2a 0xe7412c80d71112 0x2c406d83cd074e 0xd7431a8615009e) (w 0x36c07a807e832f 0x11400f8197062e 0x8bc08d82b280ff 0x1b6413d40f58486)) (q (w 0x6a431982a304c6 0x18540328837000a 0x35c1748333062e 0xe7412c80ef079a) (w 0x11400f835d0c6a 0x12dc13184728237 0x9ec14b84890976 0x5fe077831702fe))) (q (q (w 0x6a410d87410299 0x3ec0bf82a310f6 0x3d4318811b0202 0xba404980650666) (w 0xc5c30a804f073a 0x3bc12c83cd01ae 0x7c1ae863500fe 0x34c316401f808a)) (q (w 0x17602e8610808b 0x7c30f809b09b6 0x35e27e81e480ff 0x6aa07ac2770205) (w 0xe4c0d240fb8eb6 0x40e13887268203 0x46e04980970ab9 0x5fe13b86b70b61)))))) (q (q (q (q (q (w 0x65e17482b10ee1 0x18aa0d2c3470211 0x10407d41ab84e2 0x3ee0ae86148083) (w 0x18520aec1c90c29 0x142c30a41138226 0x78e23886148393 0xf6c25484dd0e5d)) (q (w 0xad4090843683cb 0x85e04d843d087e 0x20bc10482b503dd 0x26c10b817704d2) (w 0x1ad20bbc4fb093a 0x61a0f7c51f09fa 0xb841de4187838a 0x11dc3738138845f))) (q (q (w 0x83628a820c8273 0x19ea0f6c4fd03d9 0x99c1c2423f89de 0xce250803284af) (w 0xe212ac1f904a9 0x63c095403989fa 0x63e22587c88257 0x18520dfc1bf0c29)) (q (w 0x43c30a41c18382 0x6de0db8614821f 0x18520e3c1c70c29 0x11b430a425d88de) (w 0x99e233861484c7 0x1852108c2110c29 0x72c30a41fb83f6 0x6e60dc86148397)))) (q (q (q (w 0x1852028c0510c29 0x4cc30a415782ae 0x4d609a86148267 0x1852088c1110c29) (w 0x55430a4115822a 0x31e063861482ab 0x18520acc1590c29 0x4fc09d415b82b6)) (q (w 0x47609f811c8277 0x84a10cc13f0431 0x1d64148413f827e 0x14c37f42138526) (w 0x68409d40538482 0x9b632f82088343 0x1b242d78311034d 0x144c1da82790fd6))) (q (q (w 0x184419d87ac834f 0x9ce1ba86390c5e 0x18ca13cc0030c6d 0x16520a2c61f028a) (w 0xa3e01782bb03ba 0x56e0e0811102b5 0x10f4223813b04cd 0xa66397849d09ba)) (q (w 0x1384266808f0199 0x7040dc816a819b 0x1c7401b82e88537 0xf22156c37107f6) (w 0xf3431642b186e2 0x157c2158362856f 0x18ca15ec4c30136 0xe541e342c38a82))))) (q (q (q (q (w 0x79c009810a859f 0x166411c81d30822 0x227c025410b8b16 0x5c00a866e83a7) (w 0xb5625e8532802b 0x228a170c1e30d01 0x152c33185730862 0x59e289840302ce)) (q (w 0x36c00580190ac1 0x15e424d82a30bfa 0xc440cc81d704d2 0x1cf410382090926) (w 0x67a0ccc1290a86 0x19ac29c824f05fa 0x67e0f9851f090e 0x18ca0ebc4a504a5))) (q (q (w 0x43c07d41f38e7a 0x4ce099803102d6 0xaec21983ad103d 0x99c09a8880849f) (w 0xb9e09486ec84a7 0x106437987f10959 0x1dbc11484dd0536 0x98c27784810ce2)) (q (w 0x7e00f861e8453 0x1072011c0230239 0x165a08ec2630226 0xc1c0c742ef8996) (w 0x6720c7c7370cc6 0x67624e876b0d7e 0x203217cc0f3101d 0xad424980910ca6)))) (q (q (q (w 0x4a421982e70412 0x3cc3b042fd8796 0x4ce09981588603 0x5743b586bb0d89) (w 0xc1e24e861304ce 0xa6422380351019 0x137424e865309f6 0x12da01ac3cb0e5e)) (q (w 0xb1417483370916 0xcc3e84035806a 0x101c13384a1026a 0x106a019c15d0602) (w 0x4d6277848d0222 0xba20b4c26302d1 0x13f403681ed033e 0x7ae0f5871a833f))) (q (q (w 0x57e131815f01ad 0x177c14cc37d06fd 0x170c3bd430183a2 0xa4414982d1046a) (w 0x17d424982690cc6 0xfcc1f783ad0ffa 0x100c18482ab0602 0x14b427e81690c62)) (q (w 0xc0622881d10dc6 0xa54148803f0e99 0xfe17285c90826 0xaac17183530e15) (w 0x5a404586310806 0x5a622882bb0a8a 0x3843198301033d 0x2442da8898833f)))))))))) (q (q (q (q (q (w 0x1b5432a804d075a 0x167c388810a809b 0x8340c681b30b4e 0x8f442786bd011a) (w 0x1bc004410b81c2 0xf0417481970672 0x98c089815f003a 0x1e4059406f8396)) (q (w 0x1540c782d305a2 0xfc1ca86f907e6 0x18c4201811f0612 0x1c0c0ed80e500de) (w 0x18f402686110216 0x15140f6819f0c6e 0x1144070850106ee 0xf94007403f8c66))) (q (q (w 0x104c2dc864b0a6e 0xb8c17285cb0172 0x18dc21a863d0f12 0xaec3fd81690116) (w 0x1144070803f0c5a 0x18bc30f85450c66 0x12243cd853e801f 0x8ac344403f80da)) (q (w 0xfc25282e902d6 0x1f7c434806d046e 0x13603382e8807f 0xf3a02ac5250349) (w 0xba419984a30202 0xf2c074816300aa 0x15606b81c109fa 0x3a40b180251129)))) (q (q (q (w 0x70a012c37507a6 0x75c01f406f86ca 0x15431b403f90d2 0x1404012800f007e) (w 0x121440e400f801e 0x3e016800e804b 0x18b415d84510aad 0x2b2007c00f0c66)) (q (w 0x6dc42d403f8336 0x163202ac0f3054a 0x1a3c33788210482 0x674254884280f3) (w 0x184c1e5872f09ba 0x5cc0f282e88117 0x76408b4101893a 0x47e27d85d88217))) (q (q (w 0x13ec12984dd050d 0x99c35d810082d3 0x2242080c15d093a 0x6a42ce815903ea) (w 0x1c5c046826f04d6 0x4c10a80e1109e 0x8f441e868301ee 0x40430f81ef0c6e)) (q (w 0x99c24e862f0a02 0x201c140408d801e 0xeb4044808706c6 0x5dc03e809b0f6e) (w 0x1094046862d03a2 0x1ae2046c00f04ce 0x139c3a3811f0536 0x99c24e84fb07a6))))) (q (q (w 0x3c04681018c26 0x5ac066872e811b 0x178427380a102d2 0x22c2a2850106ee) (w 0x13ec046849d04ce 0xeb404a408b801e 0x2c40058177004e 0x18bc070809b0ca2)) (q (w 0x234045862d04ce 0x2e0078101001e 0xc8c31781b502ed 0x9f43b5830701b6) (w 0x2c30f81fb02ba 0x234045862d04ce 0xb801e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2040039),(1,117656268021881),(2,6912548900),(5,17113751592),(6,3557031941),(8,3390080791251400998552736499807782449195302917),(10,4630945797),(12,2751725575),(14,1613965),(15,16980385856),(16,9003056068993060470933),(17,887303695665373225),(18,8560320686677697003652),(20,468396903785209861),(21,4161183751),(22,17114521793),(25,8523427210076492382248),(26,5172603778213643898598333277913261),(27,136904298946775),(28,9408942985959515554007),(29,69827377963073),(31,218256615145492),(32,2576123542324171673458086076743698),(34,14362279977),(37,4685936921013477875753),(38,119860458823823),(40,79723788034088),(41,38388006927186405009727496),(42,1013416031782633512),(43,572024229395554336),(44,990895281846403093),(45,8117504247270386958481),(46,16980385808),(48,13429792686745225437225),(50,869298090296549428),(54,140204712845519),(55,846777896022360116),(57,562997786069868585),(59,56631627259945),(60,37782621450487975322484740),(61,1148555359436914878),(62,459414994304696340),(63,16980385879),(64,37780887402496352330072068),(65,139104127475918),(71,10000310324),(76,4611956266294424485929),(78,8523726907),(79,215421214094072909373940842500),(87,218254400356356),(91,4685909891718393954325),(92,311994441428738269417878962194),(95,118210050556051),(96,76170591772470492047605908),(98,8781713155606768705588),(99,136901613223976),(100,4685932413567103057924),(103,932349587209011350),(105,8053776425),(106,76775349870732975155962041),(107,17114521772),(108,213859374194732),(117,139101174481041),(122,69827176079407),(124,110016861820443816769265708),(125,8560118009300698333224),(129,572025878998425653),(130,3984965149814423920645),(131,468429890140667909),(132,137454054760658),(133,9002857887516893413428),(134,14315123789751604518916),(135,95118829191208),(136,125905692565544),(137,125905154768936),(138,125905155432488),(139,9002857885867223318580),(140,125905692565556),(141,26105536516),(142,1062975419294580776),(149,572014334193311791),(151,7449518127),(152,572013234279161896),(153,574460400068223070638363279400),(154,9335097462319832473640),(155,38388006954228345953943596),(156,4612235524109293625421),(157,95668719894569),(159,105565531840553),(160,292768064666509353),(161,257511175171498902040569094152),(162,1139477233024032832),(163,118210453405822),(167,454892702644117512),(168,12953559092),(169,101166680678452),(170,101715899654184),(171,128105520898088),(172,8560118009300832780328),(173,8560320669634796781608),(174,12953460776),(175,9408870920117192917032),(176,69825498570784),(177,15101313229),(179,2576175536109455283082613892792364),(191,1819524076835168309),(192,572025878662881333),(193,1148554809748234455),(194,136902151184436),(195,8707732500884695056524),(196,1787958190533558276),(197,140204713083095),(200,31131979916104222539661316),(201,572014334193319983),(204,42374132316308371086536314063761514518),(208,105014568730665),(209,136903762042976),(211,572025878998687831),(213,103912372445249),(215,106115557072948),(220,11879702568),(221,120959232516244),(222,9002857882567748780084),(223,106114751766568),(224,11879686184),(225,846777896022474804),(227,106114751537192),(228,9187586560124268249128),(229,11879456808),(230,140200686092433),(233,572013784303312937),(236,12550823988),(237,14429610036),(238,3556950021),(239,69823350874150),(240,139104060407860),(241,16712015912),(245,17115128945972093891309668744850210820),(248,16712114228),(249,1035888394414399510),(250,26642407428),(251,9113736533432499208244),(252,16443547700),(253,106115287646248),(254,4021840617514677665836),(261,12685107252),(262,563003285842657312),(263,1130533264211607716),(264,136902151184424),(265,35738288914454),(267,9076870068535266394199),(268,136352328261673),(270,4686035998008270356532),(271,4094124054),(272,4686036001857030864941),(273,4095636594410358423596),(274,4685936918816468164630),(276,1139536614907412520),(278,9076897086833086128283),(279,12913153249393488019533),(280,1022421581635739802),(285,139100906020916),(287,139103724937437),(289,1139536612759470132),(290,4575080794195117850661),(291,4575067281746565644332),(292,9408956494008947253289),(293,12953559214),(294,13691822215),(295,1148475086497046569),(296,1022420481855488052),(297,1108012517094187048),(298,70126147029240944149037108),(299,1139507474359156881),(300,139101174472756),(301,76170886965428710440149177),(302,136904835899432),(304,140204712501300),(305,15638241320),(306,1148553159809409076),(307,15638257704),(310,1148478934250471446),(313,1117010363788558352),(316,138552827437177),(317,12953575596),(326,4538191810746502094868),(327,215423027224516386889220145170),(332,53882311630898),(333,12483698728),(339,69827109380183),(342,1121520017173307552),(344,1121520017039089871),(347,15101321302),(350,56631493320757),(351,31133160660864922755940356),(352,477900472245833618766617624668),(353,139095066730549),(355,74357129229057803783684231),(357,1040450275608510599),(358,139103590686772),(359,38388006895683750828032053),(362,68726725304380),(363,4686022491057880162372),(368,1148554810553204776),(371,495453140528119849),(374,69825095983126),(375,140204176163038),(378,140203236507841),(380,123709957972161),(381,1044961021390094500),(382,77077323003596880587767849),(383,9003056068993060839629),(385,1139535514053419196),(386,216057591799814),(388,3837386691975785865248),(389,572025879132758024),(390,468430990793498671),(394,126457864577158),(397,1148557008301686836),(399,314474553005990655443782287404),(400,8781663611061588770958),(416,69822545518633),(418,1751949738842415122),(424,4685941425714160476201),(427,5838807047),(430,1121520016703365172),(431,1044961022799355956),(432,1121531562716307508),(433,3557081110),(436,127008962355252),(437,69825498456124),(438,1148557009912430812),(448,432396696753373211),(449,1801492083522560018),(451,139103724937380),(452,38385756176707584581222416),(453,2039910),(454,983142),(455,12953575613),(456,136351857418281),(460,432396697558696012),(463,140202833830033),(464,56631627538473),(466,15101305038),(468,139101979754670),(469,17114325056),(471,38388006891177951707627582),(479,29017724957491957525372972),(481,571986292485963813),(483,38388006895683750626705461),(491,16980336855),(494,38385719301231086422605830),(506,562985691710398505),(507,29140413915141),(508,8302034753247484936352),(510,1098981124422664244),(514,216060880781411),(517,55529364168745),(518,571991791386394668),(519,468400752277372945),(523,57179973910569),(526,1062977070777794724),(537,9408839333890665005097),(541,2751725590),(546,55528894308372),(575,468430990793490473),(584,123709555343565),(597,140204712976559),(600,9298230997419579539660),(611,292768064666263573),(615,136905774579753),(617,127008962699471),(620,15905816676),(642,136904567431383),(646,1121523865598214328),(647,572014334193344553),(654,68723839295520),(656,5838807060),(657,13503588686185123004494),(659,76472675126447617643716628),(660,74357940935341591244529842),(661,8523227183),(670,572025876515299369),(684,66525151658025),(687,5839142982),(688,216055242866692),(689,218254266122244),(692,222652312633348),(693,224851335888900),(695,16980353230),(696,9335151509363248971948),(697,69827377872990),(699,3350799),(704,468430992672809039),(705,562985690569449504),(707,3318049),(711,2662693),(716,216057927548972),(718,217707194990636),(720,222105241501740),(721,224854020571180),(724,139104932896952),(725,140204243116222),(726,4021840609816753848364),(729,14462814863972964352041),(733,1099008066954502340),(735,139103590383803),(739,220458121805900),(740,222657145061452),(742,69826370846742),(743,1837518131762454546),(744,224307217989731),(746,3318097),(749,3285359),(750,9076870067985173766183),(751,558497487125069900),(752,14967038078),(756,3318111),(757,56628405936150),(759,15301812329),(765,1026874047126208553),(768,69825498669118),(770,140203236507838),(772,60480052568105),(774,12953534641),(777,140203236532443),(780,17114456236),(786,1783495277937418316),(798,68725986926624),(799,1116981226327769152),(806,69827377741886),(807,56631157776406),(811,53332622811168),(813,51682885484566),(814,4161183766),(816,1134995625105686592),(819,17114325164),(820,544992182982221832),(822,69827176415297),(823,3557064724),(824,139103590645948),(825,16980549752),(826,3320765255823988736044),(833,68723839246356),(834,69825498677327),(839,4026966036),(841,8707750515283405938852),(843,572025878327337013),(844,1148544913941127187),(846,4095636601008770613294),(847,139101174431904),(848,1148557009711120606),(849,12953518256),(851,119860794851473),(853,69827377856604),(854,4026966052),(856,563007134804754509),(859,69827377405997),(865,6308945990),(866,123709689569484),(867,936845489248256136),(870,101716705206406),(871,29139205685253),(873,6912925737),(874,6510329873),(877,869298093920936096),(878,1581240),(879,224853684822022),(880,999903583431557270),(881,56629211316271),(883,68727664648261),(887,31131979902594524645572612),(889,1139538264443338916),(890,2751725588),(893,1044962115666501697),(896,42374132388109497791028127430919815206),(897,262151),(900,4058752127208035762198),(902,53329065574417),(908,163847),(911,13503588675189469831246),(914,140203236548798),(919,140204511650014),(921,1040457422433992870),(924,1148557008100319422),(926,495453140527947798),(927,139103590424753),(929,69827377872958),(930,1148553159809417388),(931,140203236507820),(934,222105711403052),(935,507923),(938,4575080794195117875246),(939,140204712960220),(945,53881573187643),(946,68725651234869),(950,8707800048278948495422),(951,139105000005852),(953,1179657),(956,35738288988177),(958,1099008066954502308),(959,136905708314808),(964,563003285842878496),(967,53330676203540),(969,17114579119),(971,140202833731774),(972,10847144909993683369990),(973,139103322218702),(974,140203706294462),(975,17114456254),(976,2147647505),(979,923346238124064922),(981,1013431976714698945),(983,1139547610493419735),(984,15101264065),(987,5838979125),(988,53332152950825),(989,8523595835),(990,69823350849558),(991,26642366473),(992,923334691372802184),(995,1117020816129425449),(998,562985691710398496),(1008,140204712976574),(1009,140200484135007),(1010,69823350874134),(1011,9261373532570748764310),(1012,631423777755100336306609701014),(1017,16980222145),(1018,454892702778163205),(1021,6912925715),(1022,1148557009174118615),(1024,134702926627003),(1025,59380540940356),(1026,139104597278894),(1028,722988418703555085364703068164),(1029,6308945958),(1032,16711950551),(1034,69825901010991),(1035,140203236565158),(1036,9076870068535266394247),(1037,56629010014249),(1040,68723436593172),(1041,1148555359906750654),(1042,53330676531260),(1043,13691822229),(1044,69825498636353),(1045,53330676531248),(1046,47833453936662),(1047,5839044670),(1048,69823015378970),(1050,140203706294335),(1054,68723839246372),(1055,31131979916107522685370389),(1058,468427692728123400),(1060,140203236565127),(1061,68726725271643),(1062,68726724976693),(1063,563003284097843253),(1064,30829748429675369062522886),(1065,562979093835259945),(1067,2398355985748044619813),(1077,1819489987679658030),(1078,140204511650017),(1080,69826370871318),(1081,468425493705162760),(1085,869299194305134752),(1086,6382978816356022435886),(1087,35736879546385),(1097,69824827367477),(1099,4362240017),(1104,19647295310230786880356356),(1107,1148557009912398040),(1108,14905261979071758606377),(1109,1099005318041018564),(1111,2617507847)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733371,get4 s2733371 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733371 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x3e14988a90521 0x24415a87e70aa9 0x206c2f5843304d2 0x764294402789fa) (w 0x29c2c488088117 0x432014c0290236 0x9ac2cc85b301b2 0x58c174408d84de)) (q (w 0x13f41e585550a4a 0x46408b40958f2e 0xad404887e88143 0xb9c23f82090926) (w 0x682053c4fd0252 0x214a066c8171092 0x5e4298410183a2 0xf5403d410d8a6a))) (q (q (w 0x31424182e90a4a 0x31624e84d3019a 0xd2057c0af0b39 0xd60b2849d0c26) (w 0x19d42d682d50611 0x124c13482e6819b 0x26208dc7fd0e72 0x266137826b047a)) (q (w 0x19a40a480470119 0xe5c38040478252 0x11c145820d019a 0x9bc04c85fb0812) (w 0x4a42a2826904d6 0x11e00580e10b06 0x8cc0e781f90141 0x209410185fb0cce)))) (q (q (q (w 0x864023884f014e 0xa24280811b0c6e 0x2c09484fd069a 0x18cc31785450bc2) (w 0x2c1278632808f 0x1a82023c0470c5a 0x127427d85450bc2 0x17cc28880f8811b)) (q (w 0x215c13480d900f6 0x20f411e810101fe 0x11c046863707be 0xea4174407b8016) (w 0x12ac14283d907c2 0x127427d87e10d42 0x18c434c809e811b 0x8f408080ff01fa))) (q (q (w 0x18b40468637107a 0x1ee005804700f6 0x11c31680c50bf5 0x1ee4005862f00f6) (w 0x1d5a023c62f0016 0x9a431887970f36 0x1de005881b00ee 0x98418d86190f35)) (q (w 0x18ca03bc63700ee 0x18dc28f807710da 0x9a404a4077808e 0x1ee005804705fa) (w 0x1cf410484931069 0x4a403d862d0136 0x45a03dc00b008e 0xd410c817d02f6))))) (q (q (q (q (w 0x1cbc270849d05de 0x21fc139403587a6 0xfd401a862d0136 0xf4c3ce874704d2) (w 0x1dc03d8633093a 0x2c14485450a02 0x2c22e804707c6 0x15142f08026806b)) (q (w 0x1c340e68610804f 0x6bc20481990052 0x13f40a380270bf6 0x187c2298545069a) (w 0x11e0058129006a 0x202c39e82830fc5 0x4a4023862d0136 0xd430f863308a6))) (q (q (w 0x187a023c62f0016 0x11c1ef803505ea 0x1ee01a83aa80ef 0x137440585dd06b1) (w 0x1ec3028823075a 0x11c24e84fb0136 0xa7a023c0770c5a 0x9240d78269038a)) (q (w 0x140401382fd028e 0x114c01a861f0a8a 0x7ca013c00b0c66 0x18b404d880b04da) (w 0x18cc2298129004e 0x1e72005c0470016 0x11c005849d0506 0x1e3a005c0350c3e)))) (q (q (q (w 0x3840e886e303d6 0xd605182c6804f 0x343478235004d 0x7d41b1402781c2) (w 0x1de04c83f4808f 0x1ee02781430de9 0x24c2b4874d001d 0x1ec21d8019035a)) (q (w 0x7441fb845d01c2 0x661bc82e8801f 0x1ee33782450d1d 0x1b1a026c04d00e1) (w 0x1dcc03383350396 0xbac42282e9007a 0x19e31b85df07ae 0x1c0c0068189007d))) (q (q (w 0x2c31c863d0c4a 0x3943e0804c80e3 0x2c436781f4809b 0x18940e5804d007a) (w 0xc8c19783290c22 0x18dc03383d707e6 0x18e41db83b100e2 0x146433640678016)) (q (w 0x2c31c81810bbe 0x18da038c3ef0cae 0x3c402d80eb059e 0x18441c980710c3e) (w 0x1b541f78323064a 0x2c31c806707e2 0x1f04353804c80b7 0x4bc2a7404d8396)))))) (q (q (q (q (q (w 0x97c02c406784ee 0x16630f863700f6 0x1641eb80510099 0x10c3cc40598c6e) (w 0x164400a82dd03ea 0x16642ce82d70622 0x1adc2b9831f078e 0x19c02c8513072a)) (q (w 0xe4c1f583e70f76 0x18440e8800b0c72 0x16606d80e101be 0x1340aa825704f5) (w 0x71c1eb869f01d6 0x124055807880cf 0x19d4373847705be 0x1aac3b286b701ea))) (q (q (w 0xec403386370a26 0x187c06f861107d2 0x16434280db01c2 0x132024c00b0c72) (w 0x124c1bc84b502ae 0xb042b983c708ea 0xc8c03386370d56 0x164342804907da)) (q (w 0x37c30f8611038e 0x36c005863901c2 0xa342a7404980b6 0x7420e40598a92) (w 0x16e2428111030e 0x8fc27781350ae1 0x19e203863709b2 0x19bc0048085017d)))) (q (q (q (w 0x30a038c0f7022a 0x1c420f80210182 0x1744264833d0596 0x200405d85a306ee) (w 0x39c0b5827b0436 0x3d430f824b00b6 0x14b428986b70206 0x2c31c850100ce)) (q (w 0x18cc27f840704a6 0x17bc228845703a2 0x1261f180490892 0x9c40a0802b1141) (w 0x2ec067405b8682 0xf5c3f9887b05d2 0xdb2033c0e704be 0x132036c06d0106))) (q (q (w 0xf601e804d81ca 0x1362038c1610bbd 0xba425384b31006 0xbac17982f707ae) (w 0x384138860100e2 0x6e4036838d0c72 0x14b41c981e3100a 0x1eba038c6350ce6)) (q (w 0x974283407b83c6 0x1dcc16e408389d6 0xae424584bb0672 0x16ac33a82e9064a) (w 0x9a4137826b0f3e 0xbfc318408d82da 0x122c04684bb089a 0x155417484cd09ba))))) (q (q (q (q (w 0x1f34134879f0b56 0x13e42f080d70382 0x3841ca839703c6 0x60431a838d0c72) (w 0x444349841c811b 0x18da04ac1c1090a 0x102038c071011a 0x1dc0384041810e)) (q (w 0x18dc036863880ef 0x1154070804080db 0x1061c9806d01fe 0x137437980230831) (w 0x18c426c846b0ede 0x13a440281650082 0x18da011c3930c6e 0x18d401183930a4e))) (q (q (w 0xe34038844f00ee 0x4fc2d486308047 0x1c403b86350c6e 0x1242011c0230512) (w 0xac401b82e9066e 0x8c1c9862f06e2 0x58c1fc40238c6a 0x1e8201bc3cd01d2)) (q (w 0x206c1c6404181be 0x7441e181e880db 0xf0c35640718252 0x2140dd82a30466) (w 0x4a407380d500e2 0x1514000846b0efe 0x1c4025863080e3 0x12e30f8393071a)))) (q (q (q (w 0x8c038c6dd0c3d 0x8c30f804b0422 0xb431c404b89f2 0x8e02580230c3e) (w 0x12e073827f0545 0x1672011c0230c69 0x189203bc2390482 0x158c1f783f30652)) (q (w 0x7d403b408d8e06 0x2661d3822880ef 0x39c0df827b0541 0x4ac0a6409f8d46) (w 0xfdc03b40a1824a 0x74434788150bd6 0x18d4108861e80ef 0x2ae0ae86a2814f))) (q (q (w 0x18e2053c0a70c3e 0x2ee1c5863103a6 0x2fe31a846b014e 0x431b80d500cd) (w 0x81c04884f90efe 0x19e1c5812903a2 0xe2c03380770c71 0x23405285ea80cf)) (q (w 0x19c04480870c72 0x8c05f80bb0716 0x18ba033c635014e 0x18d403380bb0a0a) (w 0x187c016861f014e 0x19e34b8636805b 0x77a03bc36b0c71 0x2362b4886b025a))))))) (q (q (q (q (q (q (w 0x225c059803d0c21 0x21c046403d81c2 0x1c0c00683d7007a 0x4319807701c2) (w 0x19c31c403d8c72 0x1ea01ec03d00cf 0xf6033803d0346 0x8c01e827100d9)) (q (w 0x8e31c8635005a 0x21c2b4874d109d 0x1c0c31b800d0d06 0x5b406b403d81c2) (w 0x62c011403d807a 0x8c01e863509d2 0x60c317403d805a 0x4fc284406783c6))) (q (q (w 0x19c31783710072 0xa2427c8001007a 0x8e31a8023005a 0xb604f838f00a9) (w 0x121409e824d0839 0xe6131815b0222 0x1b82012c2fb0049 0x18b201ec60d052e)) (q (w 0xed411240558046 0x15444980a680cf 0x18e41b988a680db 0x1b40f180230c6e) (w 0x1d343db40238c6a 0xecc43e874480ef 0xbac15f86c3075a 0x9bc3cf85ab05d2)))) (q (q (q (w 0x1e24044808704d2 0x1e3c27a87cd0a3a 0x18cc317863901c2 0x1b404d80a70046) (w 0x8e31a800100aa 0x20b413483d30e89 0x21c2b4807702da 0x26c38180ad0112)) (q (w 0x128c174406d8576 0xcec0e5839f0972 0x37430883d302c6 0x224c31c84f500da) (w 0x405381e30c66 0x34c02a80230c6a 0x2dc03e402380aa 0x1674428804680ab))) (q (q (w 0x79a036c703008f 0x7d42c24077898e 0x89c1d8865d016a 0x4c28d87bb04ea) (w 0x7440f380870d5a 0xe6c192871e8027 0x181c31283ef07e2 0x211436f81f50bc6)) (q (w 0x117437a843b0e06 0x8c0e883f7009e 0x1f94049805a80f7 0x1c64120804680b7) (w 0x208405740478d1e 0x20409383dc811b 0x21c0528363040a 0x2060e883f7011a))))) (q (q (q (q (w 0x20200fc01f0c6d 0xcac16c40818682 0x182046c6e701c6 0x1cc36f87650bf2) (w 0x18b2030c52106ae 0x126011862f0092 0x18dc1d383d7006d 0x1ce024862d006f)) (q (w 0x18e2049c00b0c89 0x2b601180a78016 0xca057c00b0c91 0x224c3db862904d2) (w 0x2d602a86410c66 0x2ac05bc25b0545 0x18a4330826902ba 0x99c02a88930f6e))) (q (q (w 0x1cc16180b50c66 0x85c13487248157 0x127427d82670f6e 0xb0c05586490c66) (w 0xad4399407380e6 0xaa40a585590242 0x12041c385bb01ee 0x2ae027845d09de)) (q (w 0x53c052821f0ea9 0x1a7c31184450816 0x13c03d800f01b6 0xe4431780230682) (w 0x2ac03980230a02 0x18b4319802300e6 0xfdc02d801e80f7 0x18dc039807b03a2)))) (q (q (q (w 0x774064405b815a 0x29636e862880f7 0x8c28083911126 0x2ae02d82c300e6) (w 0x14041c8800f0149 0x16c16180730046 0x127441a87b6801f 0x2ac324800f0c82)) (q (w 0x3e02d82c30c66 0x148c24c83b1026d 0x16e289863d00ae 0x17f42ff8305007d) (w 0x3d435b805b0e06 0xdec1d7405b8a26 0x1d9413a87bb08ee 0x340364073909a))) (q (q (w 0x115c0838046801b 0x20402d40478046 0x8c22e804f00a6 0x14e3178049001e) (w 0xcc1c7809504f5 0x18cc30f82670c62 0xce00780530206 0x5740168269016d)) (q (w 0x7d406d861f0cba 0x11c2ce800d0112 0x14b4019840900e6 0x144c07a86b707c6) (w 0x14c081863304ce 0xe44038400d801e 0x14f400680230a02 0x232006c00f001a)))))) (q (q (q (q (q (w 0xeec1df85870086 0x5fc2b488af051e 0x21c176836300f6 0x26c3db80f50112) (w 0x144c02a807d0d6e 0x3c030800d001e 0x2b40068893001a 0x3e00f8048801b)) (q (w 0x20fa009c2390025 0xd0c0b3402d83a2 0x1e420186b10992 0x144c01681dd0322) (w 0x74422881930d6e 0x16b435540338046 0x1fd416f832907d6 0xcc0fa80a9002a))) (q (q (w 0x64c2ce802d007e 0x4c35b81d108a2 0x10a414c40138046 0x16b442586ab0ae6) (w 0xb7c15c832b0b92 0x38c00a87f505b6 0x161c01f81f50152 0x20842d0859d0066)) (q (w 0x1adc0e884510326 0x12541c040338046 0x1d9404e883105ee 0xcc0168239109a) (w 0x7440c986b70026 0x3c006802308a2 0x8bc02c400f815a 0xb6c15c842d0662)))) (q (q (q (w 0xfc3df801505be 0x167437785d50bd2 0x5d411a886b004e 0x19bc34781df0e9e) (w 0x11440e8819304e2 0x340078023112e 0xac45080768027 0x7440c982710f7a)) (q (w 0x8c22880870112 0x2b4006800f0026 0x4e1538022801f 0xc3419f85810171) (w 0xaf42af864f0e12 0xaec228809b0f6e 0x3c00980230ff6 0x1144287400f801a))) (q (q (w 0x3c00680ad0046 0x3e1c184c8801b 0x22a009c01f0c5d 0xa421d4015801a) (w 0x8e006845d0dea 0x9e00680c70391 0xae006823b0b7d 0xb600680c70105)) (q (w 0xce04d8067034d 0x17f42ed8405001d 0xc2c3a1864d0932 0x48c049800f8a26) (w 0xa410081ff0252 0x117437a80b100ea 0xe2201fc00d009e 0x1433480a102de))))) (q (q (q (q (w 0x10e027845d0252 0x1b9c404858f055d 0x10c0358417002e 0x117409480050cd2) (w 0x5e0068513009e 0x7fc007403f807e 0x1d401481230402 0x13c22e86f50162)) (q (w 0x1b9c439400f801a 0x1b9c20b40438732 0x1aac08681fd05e2 0x2ca023c45d0a26) (w 0x4a422a82090052 0x3413880e1009e 0x8741d880468053 0x3422e804f0616))) (q (q (w 0x13c02180468093 0x6ac31c40478a26 0xc0c41340538016 0x4742728053037a) (w 0xec31b84d90de6 0x2c0fc84090c72 0x14e00682630226 0x15600588290c71)) (q (w 0x136431b800d03c1 0x2c31c84090076 0x18cc094802280b3 0x14c316840909a6) (w 0x1642b780e100aa 0x2c31c803b0c6e 0x340a8806e80a7 0x5740ac80fb0062)))) (q (q (q (w 0x34089826303f6 0x8c094800e8063 0x2c31c80310812 0x5c185869c801f) (w 0x15cc13b8065009e 0x54400783e70c9a 0x102431b8397072a 0x187c018800b0c72)) (q (w 0x964338400f801a 0x3430f8393001e 0x18e42048048801f 0x5aa00bc0310016) (w 0x1cfc01581190096 0x8e00682590486 0x18dc019800f002d 0x2c31c861f0046))) (q (q (w 0x42a007c63500a6 0x95200bc00d0416 0x3ec004808f0036 0x76c00b829b0266) (w 0xdcc006811303f2 0x44c06381f7004e 0x5e006846b07c6 0x12ec1b780070629)) (q (w 0x8240d48091004a 0x138c2aa82691056 0x464242835f09ba 0x18e426785e101ae) (w 0x1b4c09480290c5a 0x4204838d002e 0x6006846b0a02 0x6141b084f90a19)))))))) (q (q (q (q (q (q (w 0x430f4007801a 0xf8c007846b000e 0x1e00681528003 0x70a007c00d0309) (w 0x340f84017801a 0x9e00681f88047 0x962014c00d0231 0x34128402b801a)) (q (w 0x12600681da8063 0x992025c00d048d 0x340a84053801a 0x16600685fa80ab) (w 0x7da02dc00d0599 0x342064061801a 0x19e006835c80cb 0xff2035c00d06d1))) (q (q (w 0x34063406d801a 0x1c6006811280df 0x43a039c00d03f5 0x340af4075801a) (w 0x3e00786dc801b 0x127c03482c90641 0x1b6c09d406987a2 0x18ba03bc43f1032)) (q (w 0x26431b40798002 0x54174407b80f2 0x94c3be816b0906 0x101c03584d309fe) (w 0x1ec01d863480fb 0xe2040c0790a0a 0x70401282fb0036 0x1c406b800d0f26)))) (q (q (q (w 0x29c32383cb04c6 0x1e428284250102 0x9c03e8642801b 0x1b40b5401b80e2) (w 0x1ac27f82530042 0x6c01d8093080e 0x1c4131807b001a 0x3603c8505004e)) (q (w 0x9c43bc805d0c6d 0x18d402d80ae8037 0x3401d85050036 0x1e4282863500f2) (w 0x1082010c0a70037 0x121400382b30062 0x35c02981630052 0x191c1e584fd004e))) (q (q (w 0x3410c801b0042 0x3614480790a0a 0x18e413c807f0c59 0x2e00680790016) (w 0x1c403780610059 0x6e005863504c6 0x6a010c6d30c59 0x2e006800b008a)) (q (w 0x187c006c0730db9 0x4a012c00b0037 0xfa009c0010016 0xd3400584250812) (w 0x62014c013004a 0x4204804705f2 0xc2c03c800b0c3e 0x134c15b845d009e))))) (q (q (q (q (w 0x941a680790c66 0x4e05380290026 0x138c084803505d1 0x1084107800909ae) (w 0x12140c3801d00be 0x3dc0d482a304f6 0x13c0138005029a 0x12402a84550252)) (q (w 0x431f83cd02c6 0x4c012800b0c4e 0x8b2000c0790a0a 0xbe420087a706b6) (w 0x5417483371156 0xe9403b84a102d6 0x101c013805501e6 0x13fc269845f00d6))) (q (q (w 0x9400085050c86 0x1414009800b0c4e 0xdd43d8400180f2 0x2c000861f001e) (w 0x19c31a400180f2 0x29c31a40058c3e 0x34405e804c8017 0x394051806300a2)) (q (w 0x15ac00885c68027 0x173c1c185a50aee 0x40708059068a 0x1d8c20181308023) (w 0x146c3dd80570022 0x180404b81710096 0x84c148874f0a56 0x18d4138803b1056)))) (q (q (q (w 0x407080590c62 0xa72008c62f0c3e 0x5602a80e704f6 0x18dc0158073013d) (w 0x10430840198022 0x153404283ad0026 0x1c13480170012 0x12400a829d00ea)) (q (w 0x574039805501ce 0x18bc00880190a26 0x1e317800100b2 0x1c31d80590019) (w 0x141a003c0010022 0x1bc0f1802309f2 0x402c862d000e 0x260d8840e800f))) (q (q (w 0x187a003c0070c5d 0x512006c0071052 0x18dc144809b0c9e 0x1c00683b50c6a) (w 0x3400780070066 0x360008630800f 0xd42003c0070c5d 0xdc003400f88a6)) (q (w 0x7c00340118076 0x59a00ac0110027 0x1c1f183af04ea 0x100c11085130272) (w 0xde436284b0802f 0x182400b87c70926 0x14b42808007084a 0xde436240178002)))))) (q (q (q (q (w 0xf8c1c980430f56 0x32c11884468033 0x183401e86cd052e 0x1a4162876d0642) (w 0xde424982e90666 0x144c1f183af0e86 0x15436e80ef002a 0x13fc00383cd05f2)) (q (w 0x740868064803b 0x1aac29a847508ee 0xbe400b86330032 0x13c18585130c3e) (w 0x4400a801b079a 0x3422b8007001a 0x2430840118c5a 0xe34156812901da))) (q (q (w 0x18d2004c3cd0c6a 0x18b400388110022 0x18cc13386fa800f 0x1734104882f085a) (w 0x6c003809b04e2 0x11ec08285608023 0x1a7424c82230bfa 0xbc0ca84c503aa)) (q (w 0x1ef41768209061e 0x1d3c41788710cb6 0x116404d800f04e2 0x4c0088007001a) (w 0x18d4003834d0006 0x1c1d0838c8007 0xc0088501001a 0x18e2003c00b0007)))) (q (q (w 0x1bc01182e10006 0x1b4c02c4007800e 0x29c1c68001000e 0x22005c62f0006) (w 0xe343188021089a 0x4003800b014e 0x1401040018006 0x400580a7071a)) (w 0x3000e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h27 h28 h36 h42 h44 h58 h59 h64 h76 h78 h79 h91 h100 h106 h120 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2733371 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u27 Z1358 27),(R Z2487 u128 128),Z3822⟩,⟨(R u65 Z450 65),Z1588,(R u120 Z2790 120),(R u65 Z450 65)⟩,⟨Z899,(R u101 Z1936 101),Z3052,Z899⟩,⟨(R u85 Z1107 85),(R u37 Z2285 37),Z3418,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1456 21),Z2592,Z4070⟩,⟨(R u79 Z551 79),(R Z1655 u128 128),(R u120 Z2839 120),(R u79 Z551 79)⟩,⟨Z936,Z2009,(R u121 Z3137 121),Z936⟩,⟨(R u85 Z1166 85),(R u78 Z2365 78),Z3524,(R u85 Z1166 85)⟩⟩,⟨⟨(R u12 Z149 12),Z1518,Z2643,Z4139⟩,⟨(R u78 Z718 78),Z1785,(R u57 Z2925 57),(R u78 Z718 78)⟩,⟨Z990,(R u57 Z2080 57),Z3209,Z990⟩,⟨(R u120 Z1221 120),(R Z2408 u15 15),Z3645,(R u120 Z1221 120)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u78 Z1543 78),Z2675,(R (R Z326 u5 5) u15 15)⟩,⟨(R u12 Z796 12),(R u37 Z1875 37),(R u121 Z2941 121),(R u12 Z796 12)⟩,⟨(R u21 Z1050 21),Z2205,Z3319,(R u21 Z1050 21)⟩,⟨Z1288,(R u79 Z2428 79),Z3747,Z1288⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2541,Z3854⟩,⟨(R u12 Z473 12),Z1606,(R u120 Z2794 120),(R u12 Z473 12)⟩,⟨(R Z904 u17 17),(R u37 Z1959 37),(R Z3101 u128 128),(R Z904 u17 17)⟩,⟨Z1129,(R Z2299 u173 173),Z3488,Z1129⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1482 85),Z2606,Z4077⟩,⟨(R u12 Z570 12),Z1712,Z2849,(R u12 Z570 12)⟩,⟨(R u27 Z945 27),(R u36 Z2022 36),(R u121 Z3150 121),(R u27 Z945 27)⟩,⟨Z1182,(R u78 Z2375 78),Z3547,Z1182⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1527,Z2647,Z4167⟩,⟨(R u78 Z723 78),Z1810,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u78 Z723 78)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u121 Z2106 121),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R Z1011 u28 28) u148 148)⟩,⟨(R u120 Z1226 120),Z2413,Z3663,(R u120 Z1226 120)⟩⟩,⟨⟨(R u79 Z344 79),Z1553,Z2682,(R u79 Z344 79)⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2973 121),(R u79 (R u78 Z807 78) 79)⟩,⟨(R u85 Z1066 85),Z2219,Z3325,(R u85 Z1066 85)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2444,Z3755,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1438,(R (R Z2562 u58 58) u178 178),(R (R Z3907 u42 42) u106 106)⟩,⟨Z512,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2804 u117 117),Z512⟩,⟨Z922,(R u37 Z1970 37),Z3105,Z922⟩,⟨(R u21 Z1140 21),Z2325,Z3500,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1496,(R (R Z2616 u59 59) u179 179),(R (R Z4116 u42 42) u106 106)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1757,(R (R u120 Z2906 120) u128 128),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R Z959 u17 17),(R Z2035 u56 56),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z959 u17 17)⟩,⟨Z1199,Z2385,Z3601,Z1199⟩⟩,⟨⟨Z173,Z1533,(R u36 Z2655 36),Z173⟩,⟨(R u79 Z772 79),(R u36 Z1819 36),(R u121 Z2933 121),(R u79 Z772 79)⟩,⟨Z1017,Z2188,(R Z3258 u128 128),Z1017⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u79 Z2417 79),Z3670,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z404,(R u27 Z1560 27),(R u120 Z2691 120),Z404⟩,⟨(R u78 Z817 78),(R u37 Z1908 37),(R u121 Z2979 121),(R u78 Z817 78)⟩,⟨(R u21 Z1078 21),Z2255,Z3373,(R u21 Z1078 21)⟩,⟨Z1335,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3774,Z1335⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R (R Z1445 u76 76) u91 91),Z2588,Z4035⟩,⟨(R u12 Z521 12),Z1643,(R (R Z2829 u53 53) u56 56),(R u12 Z521 12)⟩,⟨Z927,(R u101 Z1988 101),(R u57 Z3117 57),Z927⟩,⟨(R u21 Z1144 21),(R (R Z2351 u14 14) u42 42),Z3517,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1507,Z2636,(R (R Z4123 u42 42) u106 106)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u36 Z1771 36),(R (R u120 Z2910 120) u128 128),(R u79 (R u78 Z645 78) 79)⟩,⟨Z981,(R u120 Z2053 120),(R Z3205 u128 128),Z981⟩,⟨(R u120 Z1215 120),Z2394,Z3635,(R u120 Z1215 120)⟩⟩,⟨⟨(R u78 Z284 78),Z1539,Z2662,(R u78 Z284 78)⟩,⟨(R u79 Z776 79),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u121 Z2937 121),(R u79 Z776 79)⟩,⟨Z1037,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3262 u128 128),Z1037⟩,⟨(R u121 Z1268 121),(R u79 Z2424 79),Z3703,(R u121 Z1268 121)⟩⟩,⟨⟨(R u1 Z415 1),(R Z1577 u15 15),Z2771,(R u1 Z415 1)⟩,⟨Z894,(R u37 Z1914 37),(R u121 Z3028 121),Z894⟩,⟨(R u21 Z1085 21),Z2276,Z3412,(R u21 Z1085 21)⟩,⟨Z1339,(R Z2482 u128 128),Z3817,Z1339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u57 Z2490 57),Z3823⟩,⟨Z455,(R u79 Z1589 79),(R u120 Z2791 120),Z455⟩,⟨Z901,(R u101 Z1937 101),Z3098,Z901⟩,⟨(R u85 Z1109 85),(R u37 Z2287 37),Z3443,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1458 21),Z2593,Z4071⟩,⟨(R u79 Z556 79),(R Z1656 u128 128),(R u120 Z2840 120),(R u79 Z556 79)⟩,⟨(R u27 Z941 27),Z2011,(R u121 Z3138 121),(R u27 Z941 27)⟩,⟨(R u85 Z1167 85),Z2369,Z3525,(R u85 Z1167 85)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R Z1521 u14 14),Z2644,Z4151⟩,⟨(R u78 Z720 78),(R Z1791 u33 33),(R u57 Z2926 57),(R u78 Z720 78)⟩,⟨Z992,(R u57 Z2083 57),(R Z3210 u128 128),Z992⟩,⟨Z1222,Z2409,Z3649,Z1222⟩⟩,⟨⟨(R u79 Z331 79),Z1544,Z2677,(R u79 Z331 79)⟩,⟨(R (R Z801 u14 14) u15 15),(R u37 Z1879 37),(R u121 Z2942 121),(R (R Z801 u14 14) u15 15)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2211,Z3321,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1305,Z2435,Z3749,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1431,Z2547,Z3866⟩,⟨(R (R Z484 u14 14) u42 42),Z1608,(R u120 Z2795 120),(R (R Z484 u14 14) u42 42)⟩,⟨(R Z906 u17 17),(R u37 Z1960 37),Z3102,(R Z906 u17 17)⟩,⟨(R u21 Z1130 21),(R u101 Z2311 101),Z3489,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1487 85),Z2610,Z4078⟩,⟨(R u12 Z576 12),(R u36 Z1724 36),Z2850,(R u12 Z576 12)⟩,⟨Z946,(R u36 Z2024 36),(R Z3155 u117 117),Z946⟩,⟨Z1187,(R Z2376 u106 106),Z3548,Z1187⟩⟩,⟨⟨(R u12 Z158 12),(R u78 Z1529 78),Z2649,(R u12 Z158 12)⟩,⟨(R u79 Z761 79),Z1811,(R u121 Z2930 121),(R u79 Z761 79)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R Z2112 u97 97) u106 106),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R Z1013 u28 28) u148 148)⟩,⟨(R u120 Z1227 120),Z2414,Z3665,(R u120 Z1227 120)⟩⟩,⟨⟨Z373,(R u27 Z1554 27),(R u120 Z2684 120),Z373⟩,⟨(R u79 Z811 79),Z1905,(R u121 Z2974 121),(R u79 Z811 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2220,Z3327,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2450,Z3756,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1441 u76 76) u91 91),(R (R Z2563 u58 58) u178 178),Z4017⟩,⟨(R u27 (R u12 Z515 12) 27),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2806,(R u27 (R u12 Z515 12) 27)⟩,⟨Z924,(R u37 Z1972 37),(R u57 Z3106 57),Z924⟩,⟨(R u21 Z1141 21),Z2329,Z3501,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1500,(R (R Z2618 u59 59) u179 179),(R (R Z4117 u42 42) u106 106)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R Z1760 u97 97) u100 100) u106 106),(R (R u120 Z2907 120) u128 128),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨Z968,(R u120 Z2045 120),(R (R (R Z3180 u58 58) u64 64) u190 190),Z968⟩,⟨(R Z1205 u56 56),Z2387,Z3602,(R Z1205 u56 56)⟩⟩,⟨⟨Z179,(R u78 Z1536 78),Z2656,Z179⟩,⟨(R u79 Z773 79),(R u36 Z1825 36),(R u121 Z2934 121),(R u79 Z773 79)⟩,⟨Z1020,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3259 u128 128),Z1020⟩,⟨(R u57 Z1242 57),(R u79 Z2418 79),Z3689,(R u57 Z1242 57)⟩⟩,⟨⟨Z405,Z1562,(R Z2697 u100 100),Z405⟩,⟨(R u78 Z819 78),(R u37 Z1910 37),(R u121 Z2981 121),(R u78 Z819 78)⟩,⟨(R u21 Z1080 21),(R (R (R Z2271 u76 76) u100 100) u106 106),Z3376,(R u21 Z1080 21)⟩,⟨Z1336,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3810,Z1336⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1447,Z2589,(R (R Z4039 u42 42) u106 106)⟩,⟨(R u27 (R u12 Z522 12) 27),Z1644,(R (R Z2830 u53 53) u56 56),(R u27 (R u12 Z522 12) 27)⟩,⟨Z929,(R u101 Z1995 101),(R u57 Z3118 57),Z929⟩,⟨(R Z1154 u151 151),(R (R Z2354 u14 14) u42 42),Z3519,(R Z1154 u151 151)⟩⟩,⟨⟨Z139,Z1511,Z2639,Z4124⟩,⟨(R u79 (R u78 Z647 78) 79),(R u36 Z1773 36),(R (R u120 Z2911 120) u128 128),(R u79 (R u78 Z647 78) 79)⟩,⟨(R (R Z983 u81 81) u91 91),(R u120 Z2057 120),(R Z3206 u128 128),(R (R Z983 u81 81) u91 91)⟩,⟨(R u120 Z1217 120),Z2399,Z3639,(R u120 Z1217 120)⟩⟩,⟨⟨(R u78 Z287 78),(R u78 Z1540 78),(R u36 Z2663 36),(R u78 Z287 78)⟩,⟨Z777,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u121 Z2938 121),Z777⟩,⟨Z1038,Z2197,Z3263,Z1038⟩,⟨(R u121 Z1271 121),Z2425,Z3706,(R u121 Z1271 121)⟩⟩,⟨⟨(R u1 Z421 1),(R u79 Z1582 79),Z2772,(R u1 Z421 1)⟩,⟨Z896,(R u101 Z1932 101),(R u121 Z3036 121),Z896⟩,⟨(R u85 Z1103 85),(R u37 Z2278 37),Z3413,(R u85 Z1103 85)⟩,⟨Z1340,(R Z2484 u128 128),Z3818,Z1340⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3824⟩,⟨Z459,(R u79 Z1595 79),(R u120 Z2792 120),Z459⟩,⟨Z902,(R u101 Z1938 101),(R Z3099 u128 128),Z902⟩,⟨(R u85 Z1112 85),(R u37 Z2290 37),Z3445,(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1462 21),Z2594,Z4072⟩,⟨(R u12 Z566 12),(R Z1657 u128 128),(R u120 Z2841 120),(R u12 Z566 12)⟩,⟨Z943,(R u36 Z2016 36),(R u121 Z3143 121),Z943⟩,⟨(R u85 Z1168 85),(R u78 Z2370 78),Z3545,(R u85 Z1168 85)⟩⟩,⟨⟨(R u12 Z152 12),(R Z1524 u14 14),Z2645,Z4153⟩,⟨(R u78 Z721 78),Z1808,(R u57 Z2927 57),(R u78 Z721 78)⟩,⟨Z995,(R (R Z2086 u33 33) u42 42),Z3211,Z995⟩,⟨(R u120 Z1223 120),Z2411,Z3651,(R u120 Z1223 120)⟩⟩,⟨⟨(R u79 Z334 79),(R u78 Z1545 78),(R u120 Z2678 120),(R u79 Z334 79)⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2943 121),(R u79 (R u78 Z805 78) 79)⟩,⟨(R u85 Z1060 85),Z2217,Z3322,(R u85 Z1060 85)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2437,Z3752,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1433,Z2548,Z3868⟩,⟨(R u78 Z491 78),Z1609,Z2797,(R u78 Z491 78)⟩,⟨(R Z908 u17 17),(R u37 Z1961 37),(R Z3103 u128 128),(R Z908 u17 17)⟩,⟨(R u21 Z1131 21),(R u101 Z2320 101),Z3491,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1490 85),Z2613,(R (R Z4114 u42 42) u106 106)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u36 Z1728 36),(R Z2858 u117 117),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R u27 Z954 27),Z2026,Z3158,(R u27 Z954 27)⟩,⟨Z1193,Z2382,Z3551,Z1193⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1530,(R u36 Z2650 36),(R u36 (R u12 Z159 12) 36)⟩,⟨(R u79 Z764 79),(R (R Z1813 u97 97) u100 100),(R u121 Z2931 121),(R u79 Z764 79)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2170,(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R Z1014 u28 28) u148 148)⟩,⟨(R u120 Z1228 120),(R u79 Z2415 79),Z3666,(R u120 Z1228 120)⟩⟩,⟨⟨(R Z375 u136 136),Z1557,(R u120 Z2686 120),(R Z375 u136 136)⟩,⟨(R u79 Z812 79),(R u37 Z1906 37),(R u121 Z2976 121),(R u79 Z812 79)⟩,⟨Z1076,Z2221,Z3328,Z1076⟩,⟨Z1325,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3757,Z1325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1443 u76 76) u91 91),(R (R Z2565 u58 58) u178 178),(R (R Z4023 u42 42) u106 106)⟩,⟨(R u12 Z516 12),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2823,(R u12 Z516 12)⟩,⟨Z925,(R u101 Z1985 101),(R u57 Z3111 57),Z925⟩,⟨(R u21 Z1142 21),Z2332,Z3505,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1501,(R (R Z2619 u59 59) u179 179),(R (R Z4121 u42 42) u106 106)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1765,(R u120 Z2908 120),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z969,(R u120 Z2047 120),(R (R (R Z3181 u58 58) u64 64) u190 190),Z969⟩,⟨(R Z1206 u56 56),Z2388,Z3610,(R Z1206 u56 56)⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z1537,(R u36 Z2657 36),(R (R Z271 u5 5) u14 14)⟩,⟨(R u79 Z774 79),(R u36 Z1828 36),(R u121 Z2935 121),(R u79 Z774 79)⟩,⟨Z1029,(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3260 u128 128),Z1029⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2420,Z3694,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u1 Z408 1),(R u27 Z1566 27),Z2753,(R u1 Z408 1)⟩,⟨Z823,(R u37 Z1911 37),(R u121 Z3026 121),Z823⟩,⟨(R u21 Z1081 21),(R (R (R Z2273 u76 76) u100 100) u106 106),Z3384,(R u21 Z1081 21)⟩,⟨Z1337,Z2472,Z3811,Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u21 Z1449 21),Z2590,Z4042⟩,⟨(R u27 Z528 27),Z1653,(R u120 Z2837 120),(R u27 Z528 27)⟩,⟨(R Z930 u81 81),(R u101 Z1996 101),(R u57 Z3124 57),(R Z930 u81 81)⟩,⟨(R u85 Z1156 85),Z2358,Z3521,(R u85 Z1156 85)⟩⟩,⟨⟨Z141,Z1513,Z2641,Z4132⟩,⟨(R u79 (R u78 Z648 78) 79),(R u36 Z1774 36),(R u57 Z2923 57),(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R Z988 u81 81) u91 91),Z2064,(R Z3207 u128 128),(R (R Z988 u81 81) u91 91)⟩,⟨(R u120 Z1218 120),(R Z2404 u15 15),Z3642,(R u120 Z1218 120)⟩⟩,⟨⟨(R u78 Z288 78),Z1541,(R u36 Z2667 36),(R u78 Z288 78)⟩,⟨(R u12 Z794 12),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u121 Z2939 121),(R u12 Z794 12)⟩,⟨Z1041,Z2198,Z3317,Z1041⟩,⟨(R u121 Z1280 121),(R u79 Z2426 79),Z3742,(R u121 Z1280 121)⟩⟩,⟨⟨(R Z429 u137 137),Z1583,(R (R Z2776 u53 53) u56 56),(R Z429 u137 137)⟩,⟨Z897,(R u101 Z1933 101),(R u121 Z3037 121),Z897⟩,⟨(R u85 Z1104 85),(R u37 Z2281 37),Z3415,(R u85 Z1104 85)⟩,⟨(R u27 Z1353 27),(R Z2485 u128 128),Z3820,(R u27 Z1353 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u121 Z2516 121),Z3825⟩,⟨(R u12 Z462 12),(R u79 Z1599 79),(R u120 Z2793 120),(R u12 Z462 12)⟩,⟨Z903,(R u101 Z1941 101),(R Z3100 u128 128),Z903⟩,⟨Z1128,(R u37 Z2291 37),Z3473,Z1128⟩⟩,⟨⟨(R u1 Z92 1),(R Z1470 u157 157),Z2604,Z4076⟩,⟨(R u12 Z567 12),(R Z1658 u128 128),(R u120 Z2842 120),(R u12 Z567 12)⟩,⟨(R u27 Z944 27),Z2020,(R u121 Z3144 121),(R u27 Z944 27)⟩,⟨Z1180,(R u78 Z2371 78),Z3546,Z1180⟩⟩,⟨⟨(R u12 Z155 12),(R Z1525 u14 14),Z2646,Z4166⟩,⟨(R u78 Z722 78),Z1809,(R u57 Z2928 57),(R u78 Z722 78)⟩,⟨Z1001,(R u121 Z2102 121),Z3231,Z1001⟩,⟨Z1225,(R u79 Z2412 79),Z3661,Z1225⟩⟩,⟨⟨(R u79 Z335 79),(R u78 Z1546 78),(R u120 Z2680 120),(R u79 Z335 79)⟩,⟨(R u79 (R u78 Z806 78) 79),(R u101 Z1895 101),(R u121 Z2945 121),(R u79 (R u78 Z806 78) 79)⟩,⟨(R u85 Z1062 85),Z2218,Z3323,(R u85 Z1062 85)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2439,Z3754,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1435,Z2560,Z3900⟩,⟨(R u78 Z502 78),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2799,(R u78 Z502 78)⟩,⟨Z920,(R u37 Z1969 37),(R Z3104 u128 128),Z920⟩,⟨(R u21 Z1133 21),(R u101 Z2322 101),Z3495,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1493 85),(R (R Z2615 u59 59) u179 179),(R (R Z4115 u42 42) u106 106)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R Z1737 u33 33) u42 42),(R u120 Z2889 120),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u27 Z956 27),(R u36 Z2029 36),Z3178,(R u27 Z956 27)⟩,⟨Z1196,Z2383,Z3598,Z1196⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u78 Z1532 78),Z2651,(R u36 (R u12 Z161 12) 36)⟩,⟨(R u79 Z771 79),(R (R Z1814 u97 97) u100 100),(R u121 Z2932 121),(R u79 Z771 79)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2181,(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R Z1015 u28 28) u148 148)⟩,⟨Z1235,Z2416,Z3668,Z1235⟩⟩,⟨⟨Z403,(R u27 Z1558 27),Z2688,Z403⟩,⟨(R u79 Z813 79),(R u37 Z1907 37),(R u121 Z2977 121),(R u79 Z813 79)⟩,⟨(R u21 Z1077 21),Z2222,Z3372,(R u21 Z1077 21)⟩,⟨Z1328,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3767,Z1328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1444 u76 76) u91 91),(R (R Z2567 u58 58) u178 178),Z4024⟩,⟨(R u27 (R u12 Z520 12) 27),Z1637,Z2824,(R u27 (R u12 Z520 12) 27)⟩,⟨Z926,(R u101 Z1987 101),(R u57 Z3112 57),Z926⟩,⟨(R u21 Z1143 21),Z2343,Z3506,(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1504,Z2630,(R (R Z4122 u42 42) u106 106)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u36 Z1770 36),(R (R u120 Z2909 120) u128 128),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨Z972,(R u120 Z2051 120),(R (R (R Z3184 u58 58) u64 64) u190 190),Z972⟩,⟨Z1213,Z2390,Z3613,Z1213⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u78 Z1538 78),(R u36 Z2661 36),(R (R Z272 u5 5) u14 14)⟩,⟨(R u79 Z775 79),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u121 Z2936 121),(R u79 Z775 79)⟩,⟨Z1035,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3261 u128 128),Z1035⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u79 Z2421 79),Z3697,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u1 Z411 1),(R u27 Z1571 27),Z2770,(R u1 Z411 1)⟩,⟨Z883,(R u37 Z1913 37),(R u121 Z3027 121),Z883⟩,⟨(R u21 Z1083 21),(R (R (R Z2275 u76 76) u100 100) u106 106),Z3390,(R u21 Z1083 21)⟩,⟨Z1338,Z2479,Z3816,Z1338⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u21 Z1452 21),Z2591,(R (R Z4068 u42 42) u106 106)⟩,⟨(R u27 Z532 27),(R Z1654 u128 128),(R u120 Z2838 120),(R u27 Z532 27)⟩,⟨(R Z932 u81 81),(R u101 Z1999 101),(R u121 Z3132 121),(R Z932 u81 81)⟩,⟨(R u85 Z1157 85),(R u78 Z2359 78),Z3522,(R u85 Z1157 85)⟩⟩,⟨⟨(R u12 Z146 12),Z1515,Z2642,Z4138⟩,⟨(R u79 Z656 79),Z1782,(R u57 Z2924 57),(R u79 Z656 79)⟩,⟨Z989,(R u57 Z2076 57),(R Z3208 u128 128),Z989⟩,⟨Z1219,(R Z2406 u15 15),Z3644,Z1219⟩⟩,⟨⟨(R u78 Z290 78),(R u78 Z1542 78),(R u120 Z2674 120),(R u78 Z290 78)⟩,⟨(R u12 Z795 12),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u121 Z2940 121),(R u12 Z795 12)⟩,⟨(R u21 Z1046 21),Z2201,Z3318,(R u21 Z1046 21)⟩,⟨(R (R Z1282 u81 81) u91 91),(R u79 Z2427 79),Z3746,(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z443 65),(R u79 Z1587 79),(R (R Z2777 u53 53) u56 56),(R u65 Z443 65)⟩,⟨Z898,(R u101 Z1934 101),(R u121 Z3039 121),Z898⟩,⟨(R u85 Z1106 85),(R u37 Z2284 37),Z3417,(R u85 Z1106 85)⟩,⟨(R u27 Z1355 27),(R Z2486 u128 128),Z3821,(R u27 Z1355 27)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
