import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s2508842 : Store4 := (node (node (node (node (node (lf 57349) (lf 29140413874196) (lf 486445941139210276) (lf 15033204832)) (node (lf 13892722831) (lf 680003) (lf 811059) (lf 13892722831)) (node (lf 999903581619568790) (lf 7449747535) (lf 3244351) (lf 999903581619568790)) (node (lf 483373) (lf 14967087323) (lf 1925283) (lf 483373))) (node (node (lf 2483200005) (lf 4501284810151336230938) (lf 1908841) (lf 15436054630)) (node (lf 1220629) (lf 6912794631) (lf 69826438225983) (lf 1220629)) (node (lf 15100813457) (lf 5436465169) (lf 3277139) (lf 15100813457)) (node (lf 12684992677) (lf 69825498701915) (lf 11275305000) (lf 12684992677))) (node (node (lf 4765048839) (lf 1564735) (lf 1007723) (lf 4765048839)) (node (lf 117657878806662) (lf 57179973910536) (lf 3293443) (lf 117657878806662)) (node (lf 88255274378863047984037892) (lf 6107586579) (lf 3285391) (lf 88255274378863047984037892)) (node (lf 8781505959783715618958) (lf 15101321423) (lf 117660629778496) (lf 8781505959783715618958))) (node (node (lf 335881) (lf 1581121) (lf 13503584176538449985582) (lf 335881)) (node (lf 846764701211852940) (lf 6241787981) (lf 3227943) (lf 846764701211852940)) (node (lf 127005338443943) (lf 119311441649815) (lf 9664692240) (lf 127005338443943)) (node (lf 106114751766673) (lf 53332622835744) (lf 1925187) (lf 106114751766673)))) (node (node (node (lf 1106053) (lf 4228177943) (lf 61029808136231) (lf 15033368672)) (node (lf 6493974569610265067656) (lf 1613893) (lf 8389615707) (lf 6493974569610265067656)) (node (lf 4362346513) (lf 14027448519) (lf 3227973) (lf 4362346513)) (node (lf 10994736881380318609442) (lf 68725987057741) (lf 17046683683) (lf 10994736881380318609442))) (node (node (lf 13221568645) (lf 68723839311931) (lf 8121032807) (lf 1015915)) (node (lf 1220755) (lf 118211393151111) (lf 69826371108926) (lf 1220755)) (node (lf 319523) (lf 6510223377) (lf 3211615) (lf 319523)) (node (lf 8707709976289488437388) (lf 69825364451415) (lf 1597492) (lf 8707709976289488437388))) (node (node (lf 13355901063) (lf 8523358271) (lf 68726792429645) (lf 13355901063)) (node (lf 2214764553) (lf 745551) (lf 3178773) (lf 2214764553)) (node (lf 92370051022980) (lf 1777861) (lf 3219847) (lf 92370051022980)) (node (lf 35737416605713) (lf 17114587355) (lf 12885778496) (lf 35737416605713))) (node (node (lf 92368641532038) (lf 35738289143840) (lf 17114718415) (lf 92368641532038)) (node (lf 990895282450497676) (lf 7315628109) (lf 3195179) (lf 990895282450497676)) (node (lf 468400752277372964) (lf 118761685827734) (lf 426019) (lf 468400752277372964)) (node (lf 12953460905) (lf 1013431976714764448) (lf 1015875) (lf 12953460905)))) (node (node (node (lf 1597575) (lf 4161060886) (lf 495453140528185382) (lf 876644)) (node (lf 7674638256168252850312) (lf 11953940561512599404548) (lf 68727732019293) (lf 7674638256168252850312)) (node (lf 1297089473536073744) (lf 14966972615) (lf 3244363) (lf 1297089473536073744)) (node (lf 1417261) (lf 15101305051) (lf 11274838056) (lf 1417261))) (node (node (lf 13221798021) (lf 68723839311917) (lf 7047258153) (lf 1015928)) (node (lf 5838659603) (lf 5436399685) (lf 140203706269886) (lf 5838659603)) (node (lf 1368227) (lf 14027448465) (lf 3162467) (lf 1368227)) (node (lf 7449485359) (lf 12913288357382577635406) (lf 15435874356) (lf 7449485359))) (node (node (lf 1140924423) (lf 11732696719620923932718) (lf 13429788191944845393964) (lf 1140924423)) (node (lf 2147647496) (lf 1794253) (lf 3244315) (lf 2147647496)) (node (lf 56628003282983) (lf 120960776175764) (lf 105562780467216) (lf 56628003282983)) (node (lf 11215908654132547092496) (lf 17114587343) (lf 139650862661696) (lf 11215908654132547092496))) (node (node (lf 11611021453) (lf 7121298999747529801888) (lf 1071986469257216176) (lf 11611021453)) (node (lf 12819112087) (lf 14832738501) (lf 3326251) (lf 12819112087)) (node (lf 92919941079177) (lf 1794139) (lf 1335363) (lf 92919941079177)) (node (lf 3959857203) (lf 6913040483) (lf 123159664394326) (lf 3959857203)))) (node (node (node (lf 1089541) (lf 4228358203) (lf 1071984270166769830) (lf 17046683748)) (node (lf 3422724115) (lf 5839118407) (lf 68727664902204) (lf 3422724115)) (node (lf 12953329809) (lf 16040714383) (lf 3178833) (lf 12953329809)) (node (lf 4094009381) (lf 15101305037) (lf 11275108392) (lf 4094009381))) (node (node (lf 2617319431) (lf 11658900734477227950124) (lf 1925227) (lf 2617319431)) (node (lf 5838659603) (lf 57179973926980) (lf 3195139) (lf 5838659603)) (node (lf 55528894308389) (lf 15101206673) (lf 3309933) (lf 55528894308389)) (node (lf 4228243471) (lf 123710025162959) (lf 1015860) (lf 4228243471))) (node (node (lf 73733) (lf 140200686117039) (lf 69826438291535) (lf 73733)) (node (lf 1532059) (lf 1925339) (lf 3195173) (lf 1532059)) (node (lf 6912598055) (lf 51682885648406) (lf 123154966773776) (lf 6912598055)) (node (lf 12953460911) (lf 53332689952801) (lf 15033983072) (lf 12953460911))) (node (node (lf 918828891648401540) (lf 869298094524989600) (lf 1007715) (lf 918828891648401540)) (node (lf 14966546575) (lf 8707854109071898083468) (lf 3178813) (lf 14966546575)) (node (lf 6789194545579406164104) (lf 6241869851) (lf 15033720928) (lf 6789194545579406164104)) (node (lf 33538661834789) (lf 59930162274341) (lf 15772336214) (lf 33538661834789))))) (node (node (node (node (lf 155653) (lf 32988905898004) (lf 1892455) (lf 126458870415456)) (node (lf 11745222791) (lf 811075) (lf 679987) (lf 11745222791)) (node (lf 999903581619568782) (lf 6375989319) (lf 3277119) (lf 999903581619568782)) (node (lf 483375) (lf 122060556427418) (lf 983075) (lf 483375))) (node (node (lf 4630683653) (lf 12685107355) (lf 66527500755045) (lf 139653412798566)) (node (lf 3556941843) (lf 56630687948871) (lf 69827176546398) (lf 3556941843)) (node (lf 15101075617) (lf 53331750412305) (lf 3342675) (lf 15101075617)) (node (lf 11611185293) (lf 53332690001999) (lf 139649252048936) (lf 11611185293))) (node (node (lf 13355786375) (lf 4362592315) (lf 1941739) (lf 13355786375)) (node (lf 2214780949) (lf 647245) (lf 3326211) (lf 2214780949)) (node (lf 95119098552453) (lf 12470404365078690807826) (lf 3342703) (lf 95119098552453)) (node (lf 1450033) (lf 17114603743) (lf 123158187999296) (lf 1450033))) (node (node (lf 92918464454791) (lf 35738356260897) (lf 17114718439) (lf 92918464454791)) (node (lf 990879889287708812) (lf 7315529805) (lf 3309863) (lf 990879889287708812)) (node (lf 127004935774343) (lf 122060287959238) (lf 139647641436176) (lf 127004935774343)) (node (lf 12953460909) (lf 53332488618016) (lf 1597547) (lf 12953460909)))) (node (node (node (lf 1335429) (lf 4161159206) (lf 495453140528414790) (lf 15033401440)) (node (lf 7674566190327676371080) (lf 6778626117) (lf 8389615675) (lf 7674566190327676371080)) (node (lf 6509830161) (lf 14966989007) (lf 3342661) (lf 6509830161)) (node (lf 1532077) (lf 1567305453124927564) (lf 17046986878) (lf 1532077))) (node (node (lf 11074117765) (lf 68723570860085) (lf 66527500754985) (lf 1925244)) (node (lf 1220741) (lf 127008023044231) (lf 17114710238) (lf 1220741)) (node (lf 417827) (lf 12396644407632502292496) (lf 3244383) (lf 417827)) (node (lf 1433647) (lf 69825364418639) (lf 14362001460) (lf 1433647))) (node (node (lf 13356032135) (lf 69823350956079) (lf 68726792429613) (lf 13356032135)) (node (lf 2147663892) (lf 876635) (lf 3227925) (lf 2147663892)) (node (lf 94569074278532) (lf 14564237461) (lf 10939924496) (lf 94569074278532)) (node (lf 35737416572945) (lf 140202699579599) (lf 15772155968) (lf 35737416572945))) (node (node (lf 92368641532036) (lf 35738289045536) (lf 17114718383) (lf 92368641532036)) (node (lf 990895282853150860) (lf 14027432133) (lf 3244331) (lf 990895282853150860)) (node (lf 468396903785332744) (lf 122060220711062) (lf 1335348) (lf 468396903785332744)) (node (lf 11879653521) (lf 1013431976714698912) (lf 1597564) (lf 11879653521)))) (node (node (node (lf 1335443) (lf 1573049) (lf 131407143297191) (lf 1925220)) (node (lf 7674638256168252833928) (lf 13758931077) (lf 68727731888189) (lf 7674638256168252833928)) (node (lf 1319057) (lf 16040714439) (lf 3260747) (lf 1319057)) (node (lf 3288703013) (lf 1810651) (lf 13087604776) (lf 3288703013))) (node (node (lf 7231862348606289805445) (lf 68723570810925) (lf 8121032745) (lf 17046683768)) (node (lf 188423) (lf 4765294601) (lf 140203706269886) (lf 188423)) (node (lf 1351717) (lf 15101206733) (lf 3228003) (lf 1351717)) (node (lf 4228243495) (lf 123710025195735) (lf 876596) (lf 4228243495))) (node (node (lf 2751537159) (lf 12953575611) (lf 15906480301) (lf 2751537159)) (node (lf 155037179535378) (lf 1925325) (lf 3211553) (lf 155037179535378)) (node (lf 2751782919) (lf 1761367) (lf 9664225296) (lf 2751782919)) (node (lf 97318524493969) (lf 1843297) (lf 14362001475) (lf 97318524493969))) (node (node (lf 13758505101) (lf 869299194305118368) (lf 130857723101360) (lf 13758505101)) (node (lf 14966595727) (lf 15906480325) (lf 3178801) (lf 14966595727)) (node (lf 101716168319113) (lf 6376104027) (lf 1597603) (lf 101716168319113)) (node (lf 3557187603) (lf 106993846205060452603936802) (lf 14362116182) (lf 3557187603)))) (node (node (node (lf 1409359877) (lf 4094124083) (lf 127558852591782) (lf 15435915366)) (node (lf 5570224147) (lf 6912860231) (lf 68727664771132) (lf 5570224147)) (node (lf 15100813457) (lf 8781650092566125265038) (lf 3293521) (lf 15100813457)) (node (lf 7315234853) (lf 1810637) (lf 11275165736) (lf 7315234853))) (node (node (lf 4764803079) (lf 12953559227) (lf 893035) (lf 4764803079)) (node (lf 5838659591) (lf 43985163288584) (lf 3227907) (lf 5838659591)) (node (lf 55528088969221) (lf 1008921229322190992) (lf 3342701) (lf 55528088969221)) (node (lf 7449600047) (lf 140202833862871) (lf 17046683700) (lf 7449600047))) (node (node (lf 2751602697) (lf 17114341567) (lf 69826438291503) (lf 2751602697)) (node (lf 1794203) (lf 1053962173398220994) (lf 3227941) (lf 1794203)) (node (lf 6912532487) (lf 47834259308566) (lf 9664552976) (lf 6912532487)) (node (lf 11879702673) (lf 53332555735073) (lf 1597540) (lf 11879702673))) (node (node (lf 1216014781417381894) (lf 1597507) (lf 1007699) (lf 1216014781417381894)) (node (lf 14966513807) (lf 1695823) (lf 3277117) (lf 14966513807)) (node (lf 8560118009301034123428) (lf 6376087635) (lf 1335396) (lf 8560118009301034123428)) (node (lf 33538661720085) (lf 486445941139456068) (lf 14362280022) (lf 33538661720085))))) (node (node (node (node (lf 155655) (lf 4228276247) (lf 61029808365639) (lf 15033262176)) (node (lf 927837190414786694) (lf 1614019) (lf 67076786634802) (lf 927837190414786694)) (node (lf 999903581619536014) (lf 7449731143) (lf 3350935) (lf 999903581619536014)) (node (lf 876591) (lf 1810525) (lf 1335416) (lf 876591))) (node (node (lf 4630814725) (lf 1548349) (lf 7047274597) (lf 983147)) (node (lf 3556941829) (lf 56630687883271) (lf 69827176546366) (lf 3556941829)) (node (lf 123708011454609) (lf 6510223437) (lf 3178845) (lf 123708011454609)) (node (lf 15906218149) (lf 69825498701911) (lf 12885426228) (lf 15906218149))) (node (node (lf 10134610055) (lf 69823350956091) (lf 1958123) (lf 10134610055)) (node (lf 1543675913) (lf 745549) (lf 3350935) (lf 1543675913)) (node (lf 94569275629730) (lf 1810649) (lf 3252619) (lf 94569275629730)) (node (lf 35737416622121) (lf 140202699612375) (lf 12885721152) (lf 35737416622121))) (node (node (lf 92918464454789) (lf 35738356162593) (lf 16040911055) (lf 92918464454789)) (node (lf 990895282853200020) (lf 6241755205) (lf 3326247) (lf 990895282853200020)) (node (lf 1384489) (lf 999917878962077846) (lf 11274616867) (lf 1384489)) (node (lf 11879686289) (lf 1013431976714764496) (lf 983107) (lf 11879686289)))) (node (node (node (lf 1597573) (lf 4161159190) (lf 495453140528414758) (lf 139653010145376)) (node (lf 7674638247921714299016) (lf 5167947781) (lf 8523833435) (lf 7674638247921714299016)) (node (lf 6510092321) (lf 16040730831) (lf 3162443) (lf 6510092321)) (node (lf 1433763) (lf 1567320846287716428) (lf 11274715176) (lf 1433763))) (node (node (lf 13221601413) (lf 35738221977645) (lf 8121032805) (lf 17046683755)) (node (lf 1237015) (lf 963883583311200390) (lf 17114710206) (lf 1237015)) (node (lf 811043) (lf 15101206735) (lf 3293535) (lf 811043)) (node (lf 3288719399) (lf 12913153249393756520526) (lf 15033172020) (lf 3288719399))) (node (node (lf 7305658333200028598407) (lf 8523341883) (lf 68726792233005) (lf 7305658333200028598407)) (node (lf 1476558856) (lf 12175328519692063703106) (lf 3293461) (lf 1476558856)) (node (lf 1368103) (lf 1777813) (lf 92368640737296) (lf 1368103)) (node (lf 11215841098488869093392) (lf 14967038159) (lf 12885884992) (lf 11215841098488869093392))) (node (node (lf 9731940485) (lf 35738154827808) (lf 140203773452495) (lf 9731940485)) (node (lf 10805797007) (lf 14832771277) (lf 3260715) (lf 10805797007)) (node (lf 468400752277372936) (lf 15101272279) (lf 12885426211) (lf 468400752277372936)) (node (lf 12953460881) (lf 1013431976446263456) (lf 17046683715) (lf 12953460881)))) (node (node (node (lf 1597587) (lf 1515688) (lf 130857454854342) (lf 983140)) (node (lf 1204243) (lf 112163408068740) (lf 68726792364093) (lf 1204243)) (node (lf 1581217) (lf 13893165199) (lf 3293515) (lf 1581217)) (node (lf 4094042157) (lf 15101305037) (lf 117659019165736) (lf 4094042157))) (node (node (lf 1105927) (lf 11658630518499585720364) (lf 15638257833) (lf 17046683772)) (node (lf 5838659591) (lf 5436399625) (lf 3162371) (lf 5838659591)) (node (lf 29140078370853) (lf 123709085556881) (lf 3178861) (lf 29140078370853)) (node (lf 3154436111) (lf 140202833862875) (lf 1925172) (lf 3154436111))) (node (node (lf 73735) (lf 140200686117051) (lf 130307833036972) (lf 73735)) (node (lf 155037179789339) (lf 1794255) (lf 3293473) (lf 155037179789339)) (node (lf 6912548903) (lf 52232641470535) (lf 13087408144) (lf 6912548903)) (node (lf 11879702697) (lf 53332690051153) (lf 14362894422) (lf 11879702697))) (node (node (lf 11610988677) (lf 869299194305052832) (lf 130857454665904) (lf 11610988677)) (node (lf 10403111055) (lf 13758931085) (lf 3211569) (lf 10403111055)) (node (lf 128104447385737) (lf 6241869907) (lf 14362001443) (lf 128104447385737)) (node (lf 483379) (lf 59930162520133) (lf 126458199326806) (lf 483379)))) (node (node (node (lf 2483101701) (lf 8254890043) (lf 1071984270166769830) (lf 15772467302)) (node (lf 3025491222364862709779) (lf 6912925767) (lf 68726725247036) (lf 3025491222364862709779)) (node (lf 15101075617) (lf 1712209) (lf 3162451) (lf 15101075617)) (node (lf 7315365933) (lf 1826911) (lf 15771959336) (lf 7315365933))) (node (node (lf 2617434119) (lf 12953559213) (lf 909419) (lf 2617434119)) (node (lf 14429642899) (lf 57179302821896) (lf 3252619) (lf 14429642899)) (node (lf 55528894341157) (lf 6107619411) (lf 3211631) (lf 55528894341157)) (node (lf 4058562945784431820814) (lf 15101321431) (lf 12885450816) (lf 4058562945784431820814))) (node (node (lf 139273) (lf 17114325179) (lf 13503584176538450182222) (lf 139273)) (node (lf 12684845197) (lf 1679437) (lf 3309861) (lf 12684845197)) (node (lf 88859811084653856798556166) (lf 51682885550102) (lf 15771762704) (lf 88859811084653856798556166)) (node (lf 97318390276241) (lf 53332622934096) (lf 15435874371) (lf 97318390276241))) (node (node (lf 9731956871) (lf 565315) (lf 1007667) (lf 9731956871)) (node (lf 855771900466610318) (lf 5436465223) (lf 3326269) (lf 855771900466610318)) (node (lf 8560081976655523119240) (lf 8255168603) (lf 15436374118) (lf 8560081976655523119240)) (node (lf 32988906012708) (lf 486445941139456036) (lf 14362312790) (lf 32988906012708))))) (node (node (node (node (lf 9518817198302440767492) (lf 3422871575) (lf 56631493189671) (lf 15772418144)) (node (lf 1187857) (lf 1630403) (lf 8523849851) (lf 1187857)) (node (lf 1318945) (lf 7449862223) (lf 3178821) (lf 1318945)) (node (lf 876603) (lf 68725987057755) (lf 1335420) (lf 876603))) (node (node (lf 11074084997) (lf 35738222026805) (lf 57731273498665) (lf 1925240)) (node (lf 1243022085866012676) (lf 127008023109831) (lf 69827176415294) (lf 1243022085866012676)) (node (lf 303139) (lf 5436448785) (lf 3342685) (lf 303139)) (node (lf 15906218125) (lf 69825498701903) (lf 548916) (lf 15906218125))) (node (node (lf 13355835527) (lf 4362592303) (lf 1941613) (lf 13355835527)) (node (lf 2214780937) (lf 876621) (lf 3244303) (lf 2214780937)) (node (lf 774711505958748292) (lf 14832836757) (lf 3187075) (lf 774711505958748292)) (node (lf 35737416605737) (lf 14967070935) (lf 126456722931776) (lf 35737416605737))) (node (node (lf 92368171745412) (lf 35738289143856) (lf 16040911023) (lf 92368171745412)) (node (lf 990895282853200012) (lf 7315497029) (lf 3162411) (lf 990895282853200012)) (node (lf 26940786663461) (lf 122060287959190) (lf 11275624488) (lf 26940786663461)) (node (lf 106114751733905) (lf 8302034753247350751392) (lf 1597560) (lf 106114751733905)))) (node (node (node (lf 1335431) (lf 3355754518) (lf 468430992672604198) (lf 15435874404)) (node (lf 7674638256168252850316) (lf 6778560517) (lf 8523833403) (lf 7674638256168252850316)) (node (lf 53330676293649) (lf 14027448463) (lf 3195211) (lf 53330676293649)) (node (lf 1053944579064430754) (lf 15101305051) (lf 105564391079976) (lf 1053944579064430754))) (node (node (lf 11074183301) (lf 68723839311925) (lf 66527500738601) (lf 17047576702)) (node (lf 188435) (lf 1035941177349128326) (lf 17114579134) (lf 188435)) (node (lf 1351843) (lf 123709085573265) (lf 3318163) (lf 1351843)) (node (lf 4228259887) (lf 12913288357932669026382) (lf 819252) (lf 4228259887))) (node (node (lf 1122313) (lf 8523341871) (lf 13429720636300764741676) (lf 1122313)) (node (lf 2147663880) (lf 1695949) (lf 3195163) (lf 2147663880)) (node (lf 3154452519) (lf 1810629) (lf 9664102416) (lf 3154452519)) (node (lf 11215908654132681342992) (lf 17114587351) (lf 12885917760) (lf 11215908654132681342992))) (node (node (lf 112709673787525) (lf 106115557171377) (lf 130857723297968) (lf 112709673787525)) (node (lf 14966595739) (lf 15906513101) (lf 3309867) (lf 14966595739)) (node (lf 468400752277356552) (lf 15034163414) (lf 12886237248) (lf 468400752277356552)) (node (lf 434227) (lf 1013430876934635680) (lf 17047249022) (lf 434227)))) (node (node (node (lf 873787397950718084) (lf 1531963) (lf 130857454854310) (lf 1015908)) (node (lf 1543675923) (lf 1630279) (lf 68727664902236) (lf 1543675923)) (node (lf 1843361) (lf 14966972559) (lf 3342667) (lf 1843361)) (node (lf 7315267629) (lf 1843421) (lf 123156577386536) (lf 7315267629))) (node (node (lf 1543577607) (lf 11658900736126696767532) (lf 15638249640) (lf 1543577607)) (node (lf 712727) (lf 5436383241) (lf 3187075) (lf 712727)) (node (lf 29139809902597) (lf 14027432081) (lf 3244397) (lf 29139809902597)) (node (lf 7449468967) (lf 15101321435) (lf 983092) (lf 7449468967))) (node (node (lf 2751537157) (lf 12953575599) (lf 1957999) (lf 2751537157)) (node (lf 1269907) (lf 1925327) (lf 3178789) (lf 1269907)) (node (lf 56627600613383) (lf 51682885648454) (lf 117657408552976) (lf 56627600613383)) (node (lf 106114751783057) (lf 53332690051105) (lf 15033172035) (lf 106114751783057))) (node (node (lf 13758472325) (lf 869299194036617376) (lf 129757943038128) (lf 13758472325)) (node (lf 12819062927) (lf 15906480269) (lf 3244337) (lf 12819062927)) (node (lf 128105521160329) (lf 8255152219) (lf 14362632278) (lf 128105521160329)) (node (lf 417811) (lf 59930162520101) (lf 14362173526) (lf 417811)))) (node (node (node (lf 4630585349) (lf 4228341787) (lf 130857387475110) (lf 15436021862)) (node (lf 84672462880915) (lf 5839052807) (lf 2089087) (lf 84672462880915)) (node (lf 12953329809) (lf 6510223439) (lf 3227987) (lf 12953329809)) (node (lf 11879686309) (lf 53332690034775) (lf 11275272232) (lf 11879686309))) (node (node (lf 4764917767) (lf 105565801365676) (lf 876643) (lf 4764917767)) (node (lf 14429642887) (lf 57179973926920) (lf 3260675) (lf 14429642887)) (node (lf 55528894275589) (lf 5839151123) (lf 3244399) (lf 55528894275589)) (node (lf 11879702671) (lf 140202833862863) (lf 13087801408) (lf 11879702671))) (node (node (lf 2751602697) (lf 17114325167) (lf 13503516619794991923246) (lf 2751602697)) (node (lf 14832328845) (lf 5436448837) (lf 3211559) (lf 14832328845)) (node (lf 96218610196615) (lf 122610110881943) (lf 9664659472) (lf 96218610196615)) (node (lf 11879686313) (lf 53332622934048) (lf 15436636262) (lf 11879686313))) (node (node (lf 11745239183) (lf 581699) (lf 811091) (lf 11745239183)) (node (lf 999887088542466190) (lf 6376005711) (lf 3211583) (lf 999887088542466190)) (node (lf 8560118009301034123400) (lf 6376087579) (lf 1335403) (lf 8560118009301034123400)) (node (lf 32988906012692) (lf 468429893160960036) (lf 139652339056726) (lf 32988906012692))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x129a31bc29d06ad 0x9640c74639890e 0x11ec253425584aa 0x18ee14e835c84b3) (w 0x624127814f0415 0x12f426b84eb0282 0x1c25a84bb096e 0x18fe05b80ca8c7b)) (q (w 0x832320c05d019d 0xedc16d464388fa 0x120c1ac46458782 0x19260f7820c8c8f) (w 0x192e305811d0b9d 0x19361298257031d 0x1732327c3f10815 0x143a328c609023a))) (q (q (w 0x96c25746538a92 0x195e23d84a28cab 0x133a32cc249094d 0x6d410544cf8a92) (w 0x7bc10041b58372 0x13bc29785148373 0x13c232dc189059a 0xffa278c189098a)) (q (w 0x179c00b465d8902 0x123425345e78b0a 0x13be27781888cbf 0x7fa330c0db01fd) (w 0x121c24d466383de 0x199e124826a8ccb 0x1992334c2490415 0x11f424d466b845e)))) (q (q (q (w 0xb34329853c8cdb 0x1962338c45f0cdf 0x12ea339c66908fa 0x19d600384eb0a8a) (w 0xff233bc1ef03f9 0x7bc105467988f2 0x19f609c83fe8cf7 0x5a2261c4c50985)) (q (w 0x92433d44c58272 0x1a0623e820a8cff 0xd72341c22504e9 0x1a1e1d28685816e) (w 0x9e413b823d0c99 0x2b40674689822a 0x1a36218816a8d17 0x125a347c13900c2))) (q (q (w 0x12ec0034691890e 0xbbc22a44bb897a 0xaf225ec46f08ea 0x33a349c0610862) (w 0x13c42a1469580b6 0x1a6617384968d2f 0x39a34dc06102d9 0x19d40c440e781b2)) (q (w 0x1a7619483e28ceb 0x62234fc47d03fd 0x120410544eb89d6 0x1a8e23c83fa8d43) (w 0xe0a288c5110599 0x1a9e1e486a581b6 0x1532354c1130125 0x129a355c06100ba))))) (q (q (q (q (w 0x12d400346ad88fa 0x2dc1ad44b5896e 0x1abe02d8556896f 0xab2358c0b3019d) (w 0x91434b42ad850e 0x128c25381bb08be 0x1ace0f7820e8d2f 0x83a346c1390d19)) (q (w 0x33a35ac35b0906 0x29406846b780c2 0x1aee06b80e48d73 0x7fa35ec071011d) (w 0x2dc35a46bf8cda 0x1d603a80ea8d83 0x342361c32907c1 0x97425946c580c2))) (q (q (w 0x1b2606d80e48d8f 0x9b2365c04f057d 0x194c29446cd8396 0x1b3e1d88653859a) (w 0xd42111c223047d 0xbbc237423f8512 0x11fc20542ef88ea 0x1fc04846d186b6)) (q (w 0x1b561dc83628da7 0xd8a36bc12304ed 0x8f40c746d98766 0xf0c257423b8476) (w 0x116422d865a8db7 0x1b7e23f840e8dbb 0x19162d485b50c89 0x9cc13c81e30c99)))) (q (q (q (w 0x1b8e1de83ec8dc3 0x1b9619683b907d9 0x1932373c39107d1 0x9ce139827903c2) (w 0xd6a0e0c07f0381 0xdb41b346e98dbe 0x39606c80e48dd7 0x12aa376c29d06b5)) (q (w 0x130c00346ef88c6 0x1bc622384728987 0xd9a379c3f10819 0xfc420746f58776) (w 0x129237cc29d0def 0x68c0a346fb890e 0xaba0a3c12f0056 0xa1414a42af850e))) (q (q (w 0x11562218454852b 0x52a0a4c12f0291 0x4bc0a2414b825e 0x114621d8450828b) (w 0x572227c43b089d 0xa041a1415d8252 0xa4613e82908687 0x1172230c43d08c1)) (q (w 0x10f422f445d887a 0xfce21f83f288bf 0x1be20a0c1270281 0x46413946f9884a) (w 0x1b7621e86dc84e7 0x1a31ec1270c79 0x12e400344c18982 0x1e25f80068973)))))) (q (q (q (q (q (w 0x62225fc4e70311 0x13b40c444e789d2 0x13a628682cc8313 0xb32276c50f0599) (w 0x1454166450d8a26 0xb3628b82cc8a1f 0xd0a289c51f0685 0x148c1a145158a42)) (q (w 0xd0e28e83428a2f 0xfca28ec53307e5 0x151c25f43f38a62 0x13a62a384e8897f) (w 0xfca1a1c5470685 0x152426c43f38a8e 0x12e62a484b889b3 0x13b2273c54909cd))) (q (q (w 0x151426544ed8a92 0x136e2a284da8997 0x1422270c54509c1 0x151428945098a8a) (w 0x14762a2851c8a27 0x622003c541000d 0x150428641898a82 0x133629784cc8a1b)) (q (w 0x146a26ac52f09a9 0x14bc296451b8a5e 0x130629784c08a3f 0x1392287c52f0a1d) (w 0x141427e44e58a0a 0xa16142801689fb 0x5a282c5e3002d 0xa1c00b427b84f6)))) (q (q (q (w 0x14862c98016850f 0x5a291c5db002d 0x17ac00b452d8b7e 0x14c62f780168a5f) (w 0x5a299c5d5002d 0x176400b45418bbe 0x151e2d480168a8b 0xb6a00bc555002d)) (q (w 0x15cc16d4015802a 0x3600682da8a93 0x1522008c01105b5 0x15fc28242db8b02) (w 0x9ee2b8827a8a0b 0x14721f9c12d07e5 0x159c290412d825a 0x14862bd85228a3b))) (q (q (w 0x14ba291c56f0a59 0x162c298452d8b0e 0x14c62bb85328a5f 0x1512299c57d0a81) (w 0x15ac2a345418af2 0x5e2a580168a8b 0x151e09c865d03f9 0x15260f981f10ce9)) (q (w 0x3400880150bcd 0xefc008454b8c4e 0xa742d84555876a 0xcfc14f84ba8ae7) (w 0x18622bcc35906ba 0xcb41f24581885a 0x10b42d74593877e 0x16fe21686168b53))))) (q (q (q (q (w 0x17561fe8479092d 0x5460a881570ce9 0x7860f081d7031d 0x197a2ecc0af0975) (w 0x7842af45db8742 0x8322efc5850c4e 0x17ae05785e383ee 0x8322f7c3f50909)) (q (w 0x62427d465f8906 0x44c2a842398472 0x1bfe0aa840e8dfb 0x1c061e683c70a95) (w 0x3400880150a45 0x1c1603680928e07 0x14ba383c153041d 0x1c26317800d0022))) (q (q (w 0x222385c25b04e9 0x1c3e03e870d80e2 0x18a22ecc0b30bb1 0x1c4621d84410932) (w 0x382389c4f90469 0x140a38ac08901ea 0x140e10c82510312 0x121238bc441092d)) (q (w 0x122c24d471983ea 0x2f405f85e68e37 0x6bc0d884a48e3b 0x1c8622b84728e3f) (w 0x1c7a391c1150e15 0x1a060d781ad0d02 0x1c960e784bf09e5 0x29a28cc4e90a31)))) (q (q (q (w 0xff2264c4b50992 0x12042074727887e 0x6bc0d682108e53 0x1c5e21d87168e57) (w 0x1cb6094812702d5 0x1cb2397c1950939 0x8a438d472d80c2 0xb7c35184968e63)) (q (w 0xfdc24247338892 0x1cd601f840e87ef 0x1cde0d881ad0de5 0x102a39cc3f107f9) (w 0x1cd239dc303060e 0x118c23a4735807a 0x1cfe1f883fa8e7b 0x1d06220843d0945))) (q (q (w 0x1d0e094812b0cd1 0x129a3a2c2e50581 0xfea3a3c245091e 0x118c258474985d2) (w 0x1d361f887348e97 0x128a3a7c061057d 0x1d461d383e10602 0x1262393c43b0e4d)) (q (w 0x9a23a9c44b032a 0xfe41604755848a 0xfde24883f68eaf 0x1322248c6a30931) (w 0xc414246a3812e 0x1d6e19482c08eb3 0x19e622586790ea5 0x1ac23aec15502d5))))))) (q (q (q (q (q (q (w 0xc94166475f80a6 0x5400885208ec3 0x65c3974763801a 0x4ec02b816e8e5f) (w 0x1d9e18f83e08ecb 0xd923acc12f0eb1 0x172c3814769873a 0x1da614b87688e07)) (q (w 0x129a3b5c53f08bd 0x864106476d874e 0x1dc624784a48edf 0x1dce0408331011d) (w 0xcc423282a70635 0x113a3bac3cd0102 0x117a3bbc50f0a72 0x8a43aa47798a86))) (q (q (w 0x7140e384ee8eab 0x1df6125826a8ef7 0x5400680110a61 0x47c048477f8bf2) (w 0x1e0e03082c08f03 0x12b23c2c7470cb5 0xaf23c3c1e304aa 0xfc41ff4789851e)) (q (w 0x1c8622387208f17 0x9d23c6c2e3092d 0x23a3c7c1ed0232 0x92431c479180da) (w 0xe9c1d0850e8f27 0xe9c1d085108f2b 0x1e662ed85108f2f 0x1c2631780150e11)))) (q (q (q (w 0x63a3cdc3cf0bd9 0x18ba3cec1e303b2 0xdaa3cfc4450956 0x1e8e05687a1852e) (w 0xf823d2c489092d 0x121c25147a7873a 0x1eae03980ea8f53 0x1eb60ed807f011d)) (q (w 0x1d6a3d7c07d0111 0xc0c1f0475b80ba 0x1ece18f82b90f63 0x1cde123873704d5) (w 0xfee145844907f5 0xae2179c2f30529 0x1ede18f87b58536 0x82a3dcc73b07c1))) (q (q (w 0x83a3ddc24702b2 0x13042ec87bd82b6 0x102a3dfc4ef09d6 0x1ee417ec30105fa) (w 0x1f0629e84608f73 0xd8a0e4c1c904d9 0x8bc24c47c3878a 0x1f1e08586c28f8b)) (q (w 0x3f23c3c4630f0d 0xc4415740fd80fe 0x18da3e4c36906ce 0xe7c1ef46378dbe) (w 0x1cbc13646df870e 0x4ac105472f8462 0x1742a947cb8252 0x9fc18e83390576))))) (q (q (q (q (w 0x9fc25b455384fa 0x55410747cd8502 0x1f4608680ca8f9f 0x12c23e9c7cd0ba5) (w 0xdb43e947d588d6 0x1f5e19c83ea8fa7 0x1c623ecc33705f1 0x7bc24247db843a)) (q (w 0x12c2140c2830502 0xaf23eec469077e 0x9f413f87df8866 0xf0c258427d80c2) (w 0x12c23f1c46b0fc3 0x3423f2c46907a2 0x92413447e780ba 0x1fae09183ea8fd3))) (q (q (w 0xd9a3f6c0bf0de9 0x1e6a3f7c3630092 0x5f23f8c39d0f26 0xdaa3f9c04f03d6) (w 0xccc1f747f5817e 0x1fe605b820c8fef 0x1e4a3fdc0b7019d 0xaa41b547fd874a)) (q (w 0x17b412084ae8fff 0xf0c1f5480184d2 0x201602d80d09007 0x1f4c08b855307dd) (w 0x154e1dd83e487df 0x12c21f7c39707dd 0x832186c30b061a 0xe441c147d38492)))) (q (q (q (w 0x202611781fc900f 0xcdc405c0730125 0x16f43cd8654901b 0x1e6e3e685d30bda) (w 0x1e6c24382810b4d 0x1fc4400479b8bd2 0x4342f4822f090e 0x175c3e685d30502)) (q (w 0xfbe2d3879b07de 0xd8a2ebc0a10cc5 0x6dc230479b855e 0x20061dd84aa8fe3) (w 0x83a407c22f04d1 0xdcc16648118c8e 0x118c20e481385d2 0x934127865a883b))) (q (q (w 0x2dc323820c902b 0x8426188128c8f 0x7f424d81ff0932 0x15262a481fe902f) (w 0x8cc0fe819b0939 0x83c020835a9033 0x2dc107481b8176 0x195e32b8358903b)) (q (w 0x4a609581291039 0xae240ec2410f95 0x143428a42e785ce 0x121c1d284a28a1b) (w 0x15d41e784ae903f 0x16243e582410252 0x10cc39641298e86 0x89439145758b06)))))) (q (q (q (q (q (w 0x8fe050823e8b07 0x1b2a2c4c10d04d9 0x207413a46cb852e 0x454094856d03d2) (w 0x4a42b685750aca 0x15a409381fd044a 0xa0c09641278256 0x4ae14183f28253)) (q (w 0x1d32096c4230ded 0x10ec40942838846 0x1596211873887e7 0x1aa2b4c1930cf1) (w 0x1cca004c0690012 0xfc433e406985c2 0x8ac119872480d7 0x1cd433a456d824e))) (q (q (w 0x7f40d78219012e 0x19ec10781690402 0x15d6093815503de 0x15d40b4819503f9) (w 0x8020b4c15503de 0xfbc0f781690036 0xfc40aa842702d6 0x4fc10041698272)) (q (w 0x19d618e82be8aeb 0x33233cc1550df1 0xd6a33ec0b700c2 0xa7437bc33f0162) (w 0x86410d820a8e5b 0x6bc350840c8e67 0xa7420546a18362 0x2dc066473987e2)))) (q (q (q (w 0x1d3630987628e87 0x168a3b1c0b106b1 0x14a41d7442f885e 0x7dc10747cb89da) (w 0x2dc40848138172 0x3400a8016903b 0xdaa410c55d0022 0xe641f548238776)) (q (w 0xdec1ee48258666 0x96c36d482786ea 0xdee1bd85148db7 0x128a0e4c1090391) (w 0x1292414c48d0752 0xeac32d46438c86 0xf7a415c1270752 0x1a5a416c3e105c2))) (q (q (w 0x49c36e4697824e 0x54609381508dbb 0x1a25ac1270969 0x49c25c4007824e) (w 0x130e09384c28973 0x130225dc1270975 0x49c27744c1824e 0x13c609384f089df)) (q (w 0x12fa275c12709d5 0x49c27344bf824e 0x626093818889cf 0x1e122bcc1270af1) (w 0x49c32d4785824e 0x1dee093877a8cb7 0x8e2392c1270e49 0x49c2644239824e))))) (q (q (q (q (w 0x1a8e09386a28993 0x1762281c1270a05 0x49c3df45d9824e 0x205609388148f7f) (w 0x205a2a4c1270a91 0x138c0ae4127824e 0x130427744e38982 0x20be25d853e902f)) (q (w 0x11c2418c3290ac1 0x1372419c1a5033e 0xb3226ec1410982 0x120420648358986) (w 0x93c33d4837841e 0x3bc075483982b2 0x4e410040e981d2 0x13a4292838a81df))) (q (q (w 0x13721bcc37909d3 0x13760fe81ff0042 0x1442292c13d03f9 0x117a41dc3a3073e) (w 0x7bc3fc483d8362 0x20fe0f4859c8ff3 0x20fa20fc14d083d 0x9043fc483f8866)) (q (w 0x210e09c816e9083 0x7b4410805f0e9a 0x70c41f81e90b3a 0x189c16c82d705a6) (w 0xaac3fa405f8b6a 0x1d360aa820a85b3 0x1d320b6c15502d9 0x42c1f1474d83de)))) (q (q (q (w 0x20fe0aa881c9043 0x198a262c1550989 0xa5c20c48458456 0x1de62788778908f) (w 0xfaa424c22f0c55 0x434135484b872e 0x1ab6356820a909b 0x197e05b865f096d)) (q (w 0x172a424c84904cd 0x18ba427c05f0492 0x1114120884f095a 0x17c2e581c31092) (w 0x6741fe405f8b6a 0x111440048498332 0x131621384c4909f 0x19a60aa87290cd1))) (q (q (w 0x1ba231bc29d0c6d 0x13aa374c2a50176 0x9043f044db89b6 0x210a428c4450e53) (w 0x1840b7484380c2 0x2156278854290a7 0x7ec136485788c2 0x216e243849890b3)) (q (w 0x19da42ec13903f9 0x17c36b485f845e 0x12b612d84ac8daf 0xa742fc4861888a) (w 0xcec02e884f057e 0xc7416b82d30aba 0x53c2b6862a909f 0x7bc34681fd02de)))))))) (q (q (q (q (q (q (q (w 0x18421c85b50272 0x184c21a859d0842 0x11cc16b833b010e 0x111402f846f05a6) (w 0xdb41b2456d8886 0x2b405b85f9077a 0x1b5c42085f890c7 0xd441b685b5042a)) (q (w 0x218c06680a1072e 0xb04144874f052e 0x10842ce8061063a 0x110c222847308de) (w 0x172c21a856d00be 0x17c221844508de 0xafc02c85d88adb 0x96410684090f2e))) (q (q (w 0x178421c867b0df6 0x28c3df45f983de 0x7fc29286d7814a 0x9041268275044a) (w 0x20e424281190bf2 0x7bc315848707f6 0x10e430983f10b6a 0x108419d831d0bc2)) (q (w 0x187430388610c5e 0x111423982d708de 0x172c169805f0886 0x1c1bd84a285a7) (w 0x121c0518409090a 0x218c31580cd041e 0xa5c2f083f1051e 0x184c0f7829d0542)))) (q (q (q (w 0x18bc15f82c10b6a 0xc74237842110c2 0xce42ae805d0c3a 0x17c221844508e6) (w 0xb4e2e5856d05a6 0x7cc066809b0909 0xb0414784bb0146 0xb5e26185168137)) (q (w 0x20d219dc2410bd5 0x7c40fe45258146 0xe9c22c84a28adb 0x17e601186a28b97) (w 0x17406782830135 0x13ac27384f5039a 0x10e43aa826d0e3e 0x126422583f10bc2))) (q (q (w 0x26e2438627045e 0x1a8e1de836d07cd 0x218a430c2830981 0x218e06782bf052e) (w 0x116c432c569102d 0x92437d826b0bd6 0x1543aa85e10872 0x1a8a431c86300b2)) (q (w 0x25c40b46a3872e 0x8c4020824b0042 0x5bc3aa80cf01a2 0x424136869b04d6) (w 0xce43a7855d0396 0x10cc2f08439063a 0x14d2313c0610c4e 0x14641954535897e))))) (q (q (q (q (w 0x55c152812c8a33 0x181c19c855c82af 0x9aa433c10d0212 0x157431781cb10a2) (w 0x11cc43383390c4e 0x72e02f8443088a 0xe1c1c483030a21 0x72c30383e307c2)) (q (w 0xfc04b80230976 0x18416080cf01a2 0x10842f084390e9e 0x11cc433831d08de) (w 0x72e02f8443088a 0xce442788630c5d 0x18742108867063a 0x72c2ce8613086a))) (q (q (w 0x111402f846f08e6 0x26c2da44398886 0x181c1f0839d0f3e 0x10d430e86130872) (w 0xc7443381cb0b3a 0x111423784730842 0x17e169805f0886 0xc9416082e507c5)) (q (w 0xa2c3a483e28137 0x12e427a41cb864a 0xb4e0e6805900aa 0x1dc202fc05f0c55) (w 0x54c25d4439848a 0xdcc24b444389d6 0x2d426144458912 0x8ac24c446f8162)))) (q (q (q (w 0x434407455d8916 0xec01c86b48b3b 0x139c26f45b5816e 0x53410845e182ba) (w 0x184e23c840c8c0f 0x103230ec15b0dd1 0x7f2313c1b30376 0x7bc133867b02ce)) (q (w 0x18ae0a6867a82cf 0x14e02980b50199 0x1ea21bbc3770909 0xf0c3eb462f860a) (w 0x1d2622584988dd3 0xe661c883990e05 0x1bea381c05b02dd 0x13fc128479f8482))) (q (q (w 0x213e12484a489ff 0x12ea428c4090421 0x1f142e44863853e 0x13ea433c43b0882) (w 0x65427dc2370312 0x21ae08683e290d3 0x21b6116813d0405 0x12123a4c2310e91)) (q (w 0xb32437c441087e 0x65c0b74871891a 0x7bc09a863c90e7 0x1f4026463d8272) (w 0xccc008808490eb 0xfac082832d0672 0x8ac2b6408580be 0x81c0de84ea8adb)))))) (q (q (q (q (q (w 0x272102c1f5040a 0x2e42f1409d8172 0x95602f82548173 0x19320c7c05f031d) (w 0x17c34445e380be 0x12f602f84bc8c9b 0x1b8211dc05f0475 0x17c139468980be)) (q (w 0x3602f800c84e7 0x420f0c05f03c1 0x17c00a401180be 0x155602f8554802b) (w 0x1e1a370c05f0f39 0x122c38c405f80be 0x1e1e00685448e33 0x1c4a3cec24709dd))) (q (q (w 0x17bc3484713897e 0x21de40a87ca8bdf 0x1f5a43cc47d0931 0x45437e47d78236) (w 0x107621a841c8dfb 0x8ea40dc1ef1035 0x7a4258872308d6 0x443c3487b84b6)) (q (w 0xdc15f487d802a 0x3400a851c806f 0x1f5612f87d48a3b 0x7f212fc25f031d) (w 0xfe426e487f88fa 0x89c11684ee89bb 0x220e43f849a9103 0x4b632787f10259)))) (q (q (q (w 0x12c2442c29f06b5 0x2ec442488788ae 0x95612a8276910b 0x33a444c07f0111) (w 0x3640c7405180a2 0x223626b81409117 0x1542447c1e904e9 0xc4c25548918216)) (q (w 0x57c041804c9127 0x57e2448484809b 0x57228ec0110a39 0x204c05c88958366) (w 0x218e4318510912f 0x117a44cc19304d9 0x68c0a5489b8376 0x22760cd81fc8347))) (q (q (w 0x227e252883d04cd 0x99a450c32d07d5 0xb8415c48a38e3e 0x21be0f7886e914b) (w 0x6ec389c19d0e25 0x22a62338416914f 0x152a087c10f0d39 0x42c2af43c18782)) (q (w 0x1c3e031870e8d3b 0x1c3a376c0b70dd9 0x424320470f83ba 0x22b602e854e9157) (w 0x228a457c1ef0fa5 0x154066424b8496 0x1062458c0b51147 0x4242af48b388ae))))) (q (q (q (q (w 0x140e0d98502916b 0x14d422748b7841e 0x22e605b88ae8a6b 0x140a45dc0db01c5) (w 0x138441d48bd8466 0xa941518834917f 0xa960ad88168547 0x63a459c2971165)) (q (w 0x5020e9c1dd03a6 0x90c3ce41dd89b6 0x13ee0cc84fa89b7 0xca415f479d8432) (w 0x18f609b863c9183 0x230e1f8813907f9 0x1a52402c10b1009 0xa5c15e46958216))) (q (q (w 0x20e041818e918b 0x1b4a217c42f0c31 0x109c46141db83b6 0x230e124874c8da7) (w 0x22ca0f9c1f30401 0x97412f48b3829a 0x231e260888084bf 0x7f2464c10d0d89)) (q (w 0x109c03548cb826a 0x1ba608d86e880d7 0x5b2351c1170d45 0x7dc04e416d8856) (w 0x7de13f82a2813b 0x225a13fc1590d41 0x9343b842a3800a 0x1a5e3a086968d43)))) (q (q (q (w 0x27239cc4250e71 0x44c387409d867e 0x1dc608487e68e1f 0x8021e0c3b70781) (w 0xf041f54137826e 0x543c34897822e 0x15561df83b50aaa 0x1666219842d0b31)) (q (w 0x188a131c2630d3d 0x183a34fc6190846 0x10a42d8460f8852 0x233621686008f0f) (w 0x233e2bd84230af9 0x105a307c42d0c1d 0x2346098858b08c6 0x21b4101813f0a91))) (q (q (w 0x21b601783508a93 0x1df2469c2270ef5 0x2ac07541c5838a 0xa3c32e477d80da) (w 0xa5232ec13f0aea 0x7c1ff48d585d6 0xdfc26780d491af 0xdfe031887481ab)) (q (w 0x197a267c1f103fd 0x2dc3218457108e 0xd62303c0b70c0e 0xcfc04e84df01aa) (w 0x16410c84e302ba 0x1d0c33181b300aa 0xfbc0f787f9041e 0xcfc27140d5816e))))))) (q (q (q (q (q (q (w 0x1d0e45986568c87 0x1512423c6871022 0x2a435d48b38152 0xd6412786428d77) (w 0x2dc1f786471022 0x8b444c82028c87 0xe9405b88469133 0x23664458102908f)) (q (w 0x9a246dc04106b9 0xa2c43148dd821a 0x1daa431c2c1057e 0xd7432b8579060a) (w 0x1dae08380ce8af3 0x96216fc2df0579 0x15e432b83590376 0x237e0a984c88af3))) (q (q (w 0x2dc40888db0c85 0x216642c816e8c87 0x138a46dc2db050d 0x22a40dc81b0366) (w 0x238614a802d0052 0xea4471c33d06b1 0x1d8e19f876291cb 0x239e127814f0cf5)) (q (w 0x1c1a474c07d0115 0x2841a847078176 0x151c11f820291d7 0x7bc42e423f8272) (w 0x1f3e0f787ce91db 0x23be09c843102dd 0x1c92478c05d0abd 0x17446048f3835a)))) (q (q (q (w 0x23d61da86ee9183 0x1b023f2c25b0fc9 0x221a360c155053a 0x2dc32f86d10482) (w 0x221c1ce835c910f 0x9342774887816e 0x23e60db865a91ef 0x128a02bc0570d71)) (q (w 0x11ec12c889b9136 0x10f439c861a84b3 0x13b40db87c091f7 0x1f0647d87390df2) (w 0xafc15c801f0521 0x23ee14e8886803f 0x23f605280a30985 0xd5623f83550815))) (q (q (w 0x235e35c813f11ad 0xd561aa87f1081d 0x221a3f8c42d0b89 0x1643c448878ae6) (w 0x1b44250835c8f13 0xaf2250c0b70cbe 0x14a425c828d00b2 0x10f418383af0f96)) (q (w 0xfbc368835d067a 0xa7405b861d096e 0x924303428d8e5a 0x14a6216857a875f) (w 0x168a2bdc325057d 0x934253461d8492 0xdb41b147cb891e 0x10f4215840c91ff))))) (q (q (q (q (w 0x53c2214901887e 0x240e0f2818e8887 0x29422185d9041d 0xaba482c1ef0146) (w 0x1e8c15f49078fde 0x5ba485c0cf1213 0x4e4030868d035a 0x5e402780cc835b)) (q (w 0x21f2097c131025e 0xe4c353490d8666 0x11b415384148d4f 0x33c00d80ca921f) (w 0x232e11988ca9223 0x33c01c803b081d 0x1cac135403b8506 0x7d401c88168507))) (q (q (w 0x8341088911019e 0xd8a141c5eb0506 0x424366472b850e 0xf2c1e2887c8d9b) (w 0x229617288a48797 0x1e12489c2e909d1 0x194c1d64915832a 0x245e104863a8ca7)) (q (w 0x19a217ec2fd0f69 0x1da435646698856 0x19a60aa82490cd2 0x12ca356c3030cb5) (w 0x104218cc1050632 0x23fa3b4c15b0542 0xa641ae47b5855e 0x11f424981fe9233)))) (q (q (q (w 0x29405188168927 0x3bc46581530456 0x15c40d6868d0cee 0x7bc03081390afe) (w 0x15c61dd86ea81df 0x1ed22bfc2ed07d1 0xd6a346c2d50766 0x17e4068435b88f6)) (q (w 0x28c25c45f9819e 0x19b6336885c8f6b 0xa8e15188bf0ec5 0x205e192838907c5) (w 0xe1431a822f1105 0x21b6018886c90bb 0x47c049830f0111 0x22fe1d1835c861f))) (q (q (w 0x79c13b81a10bc5 0x14ba139c11904e6 0x14ba48dc0bd017e 0x6e42dd491d8152) (w 0x248609980a1123f 0x168a3aec0610eb9 0x248e0e181eb10a6 0x249602a803d019d)) (q (w 0x32493c0611215 0x1c92494c39b0726 0x1a5442981ad0456 0xe1431a885d1106) (w 0x4cc316836110da 0x16ec056842f0c32 0x168c0a281910292 0x158c083808886c3)))))) (q (q (q (q (q (w 0x3ec1c2869507be 0x2b41b1886d073a 0x41c38a40fb804e 0x2176194890a8e2b) (w 0x33a495c0610216 0x18449585630e2a 0x6841b080fb06be 0x514013802f033e)) (q (w 0x51c2d18149005f 0x1b5207dc0ad085e 0xe3c006435f854e 0x246c1b0c86d072a) (w 0x3ec306836d06be 0xc4c21b883281f7 0xee41b181450612 0x3ec1b6891b06c2))) (q (q (w 0x10bc0a3802e81f7 0x3ec30685a3015a 0xe6c384402f8292 0xda41b383810622) (w 0x1f6438440fb90da 0xc5c185808c8623 0x1f1c2b183c70622 0x3b41c1430b873a)) (q (w 0x23404983150e12 0xc7419482f90ac6 0xc2c1b582970e9e 0x67c0d280fb068a) (w 0x5240138031028a 0xbc21781470b46 0xee41b340278c66 0x18340a4836d06c2)))) (q (q (q (w 0x9e319802f004e 0xbe311869f0f15 0xd9c0a581a101d1 0xc414a834f05ea) (w 0x5fa076c0311236 0x24c20981190426 0x13c21a892308e2 0x1d6c2b18297057a)) (q (w 0x234079809281f7 0x5d40b8841a81e7 0x3ec1b581eb01e6 0x1d6c1f885630c46) (w 0x1834144813307fe 0xbcc17a82eb1236 0x3b41b68581052a 0x1862076c0310c32))) (q (q (w 0xaac48e402f805e 0xa24099802f06d2 0x9c076834b0062 0xc6018891b0c66) (w 0x103c32781b710ad 0xa5c153862307e2 0xd8a076c2fb0c5a 0xe4c38480ed079a)) (q (w 0x112c441822b0736 0xd441c285d50b76 0xc42c081331242 0x1fda018c6330c32) (w 0xc431a40ed872a 0x7f411786348063 0x51e1c3845081f7 0xacc15887a71215))))) (q (q (q (q (w 0x16ec0f780fa8293 0x6740cb826c81f7 0x3ee09980fa8297 0x5c61bd837507bd) (w 0x103a0a3c14707bd 0xadc15880cf040e 0xfcc1be83e3090a 0x130c2888171028e)) (q (w 0x51e3dc84bb000e 0x2bc06580a30b75 0xbc0e5828f028e 0x100c1f885650076) (w 0xd4c09985ed0c5a 0x1864018836d0c1a 0xbe29c86330b02 0x1ac20a3c17102bd))) (q (q (w 0x125433b415f80aa 0xadc1f185bb0c6a 0x68a0b8c3fd07fe 0x223a015c0930056) (w 0x16ec33b8225022a 0x3ec09982410ba2 0x8140a34175804e 0x1ec0e8845d08a2)) (q (w 0x131c18f83290a22 0x1ee29f853709ee 0x52403d8171057d 0x4cc31683fd07fe) (w 0xdb4306816506a6 0xbc00385d901f6 0x57c0ba85eb0982 0x186401385810062)))) (q (q (q (w 0x247a03dc5ed0c66 0x5cc0154147818a 0xca42b1811904e6 0xa5c0a382bf063a) (w 0x53421a81e90836 0x162c03d84810416 0x17441b6860d0266 0x1304017862301f6)) (q (w 0xc40af81750bd6 0x17b431980270b02 0xb141d8882c804f 0x176429580270586) (w 0xdb430683530bda 0x1ae42dd40278062 0x5c2013c02700b2 0x9c10680cf0902))) (q (q (w 0xdb4306813302ea 0x18cc2c086190062 0x19dc1198634804f 0x9c015c1330b76) (w 0x83c0158502804f 0x7bc33b80c3041a 0x3ec01385bb0372 0x19da013c1330c5a)) (q (w 0x18b43fc820f117a 0x18d40f780b704c2 0x9c2ff85bb0266 0xae1158442804f) (w 0x19dc46580a3014a 0xbe0f7820f0372 0x16ea018c1190125 0x18d401385d110be))))))))) (q (q (q (q (q (q (q (q (w 0x1440e640278266 0x139c26084f5016a 0x9b413481af09de 0x1ee219885280a3) (w 0x2d6071822301d5 0x80a07dc8b70419 0x13ba0a3c1950326 0x21f20a4c1c50f2a)) (q (w 0x1eb20b8c335065e 0x19042a74173866e 0x2fc05e872a82eb 0xcb4486417f86ce) (w 0x68608c8276833f 0x19520d1c23b04e9 0x119c25e41a5879e 0x40a0e2c23b047a))) (q (q (w 0x36c43e41d181b6 0x81e19b887c840b 0x88e34481d90475 0x16ea139c64d022a) (w 0xf3c2dd42b3834a 0xbce1c9887c8587 0x1f0a185c10b01a1 0x2f42a24311920e)) (q (w 0x16402a84ba862b 0xcbe1c7819e862f 0x153a19ac86b0b49 0xe1418e83311042) (w 0xbb4179832f0b5a 0xbce39a87bc85db 0x21f2197c3cb0ddd 0x129a1a2c3c7079a)))) (q (q (q (w 0xc1415c434f9136 0xc161d3831f0946 0x1ea21b0c19f07c9 0x199410c8497114e) (w 0x1c121bec4870c72 0xbb41f4438180ca 0x17e43ad438387da 0xec602e80350b4e)) (q (w 0x116023804506d5 0x1fbc1ce86390b71 0xf2e15583688773 0xdf21e6c10d0fd1) (w 0x1a0439243f3821a 0x1d74334816d0326 0x1f2c3e383cb0b62 0x16cc05f8365073a))) (q (q (w 0x2421e5c0610b52 0x16940f38119066e 0x18c1bf814d0ce6 0xd143e3854f00fa) (w 0x163405f8365073a 0xd14330437f8796 0x464048833710fa 0x178a1e5c7c70a9e)) (q (w 0x464044810500e2 0x23042a743ff8ad6 0x11c14b839d07fe 0x7a41e580490086) (w 0x10c02382a90b52 0x1e02024c5a50092 0xc74194854f03da 0x1242c68061057e))))) (q (q (q (q (w 0x11c14b85a90b4a 0x23141b440498086 0x16ba1b4c3510512 0x2ac45943cb8896) (w 0x103e1cd834487ff 0xc52209c39510f9 0x7ac2c64315817e 0x13c03080f3085f)) (q (w 0x1d6c2a7831506d2 0xa2417582f50526 0xd142d485ad06a2 0x3ce2db840f077a) (w 0x85c086814907bd 0x7ac0c785a50b1a 0x24c0df81e503da 0xa4016811311c2))) (q (q (w 0x169c3ad82950a9e 0x1124144856b0b66 0x16bc3328691033a 0x24c3c986fc8293) (w 0x16340a481eb07aa 0xae4349854f063a 0xc54014802d0eb6 0xd9c2dc85af052e)) (q (w 0x16b42d4828906c6 0xdf2014c5b701e6 0x7d447c402d8f26 0x205437d820d0422) (w 0xb41d3802d0742 0x1a44056819d0892 0xd9c2dc85af0cca 0x16b40148351070a)))) (q (q (q (w 0xa607985b30b4e 0xa2016c6270949 0x46c1f34149872e 0xae402e831d0a9e) (w 0xd8c1448297057a 0x16a4014814906a2 0xc52014c0f30b6e 0x3cc1b383510526)) (q (w 0xa6014839b0052 0xdfc1dc82490091 0x1262db802907fe 0x16b2079c3f307bd) (w 0x5c435140498092 0x12405087710a9e 0x3b208dc02905a2 0x12408d85a50246))) (q (q (w 0x46e1c986a48093 0xd94154814990fa 0xa41ff8345017e 0x176428840298092) (w 0x13444580fe8093 0x44c05f807d0e1e 0x79c07a8088809b 0x1f4403685a501c6)) (q (w 0x16b41b580ad062a 0xffc089802906da 0xca026c56b009a 0xe4c45d41718286) (w 0xbb4184804c837f 0x6fc43e80810116 0x1742a78113009e 0x1514154804c842f)))))) (q (q (q (q (q (w 0x20407f80d701be 0x1b418a8113009e 0x85c0a4805d0a9e 0xaa410280fe81bf) (w 0xffc02680bf00fa 0x153c08980df068e 0x37e014804f00ba 0x16a406f89090199)) (q (w 0x1e8c06640df8b6e 0x37c2c680610e9e 0x22a06fc5b70b52 0xc54066806d009e) (w 0x240a045c113015a 0x1b43c882178f5a 0x35c06c82a90a8a 0x20404580ff06d6))) (q (q (w 0xc740a481130ad6 0x16b406f83290a9e 0x21f2045c02906da 0x46403681bf061e) (w 0xc5403280a103ce 0x65413540df8116 0x4341248283079a 0xc2608586408293)) (q (w 0xd1e10885eb11bd 0x40c06c81e10ee5 0x21f404083470482 0x4642c6806d037e) (w 0x1694184854f01be 0x2b418a80190292 0x2842b585b30b4e 0xa41b685ad0116)))) (q (q (q (w 0x404040820481bf 0xbb40474103820a 0x8f407080eb01ee 0x94c2f181e100e2) (w 0x41c08685a50206 0xcec08140e18ad6 0x33c02a85a70992 0xc242a780e11222)) (q (w 0xdb42d680a101be 0x153c089808b0052 0xa41b685ad0612 0xafc01f85f881c3) (w 0x1e6207bc3290eb6 0x44c081831f0482 0xfc05382bf0996 0x3142d985a70002))) (q (q (w 0x1e8415e403f812e 0x153c01f81038bf2 0x314061809b01ee 0x169c04580df01c2) (w 0x16dc1b685ad0b52 0x169c081403f8052 0x31405685b70b52 0x13ba045c0b30186)) (q (w 0x18e424c824d0796 0x8ec2dc81ab090e 0x1e5c07585a5044a 0x13342658107021a) (w 0x402a80a7019e 0x15ac2d985a7000a 0xdb42d680a105ba 0xfc039839b0052))))) (q (q (q (q (w 0xcdc04740018116 0x36411d81e100fe 0x43407180eb0b4a 0x1cc2b580cf020e) (w 0x15140b8818e800b 0x224175807d00fe 0x38c06c81d30126 0x254039856b0226)) (q (w 0x6c03084c90b1a 0x22c0008005009e 0x28401f85a70736 0x6014836d0b5a) (w 0x121c24c84470fb1 0x8942a282930b72 0x44c07180eb01ae 0xaac1ff80730736))) (q (q (w 0xcdc474401b807e 0x6c15780430226 0x6e01f8073059e 0x36419b8217011d) (w 0x15ac05f807d01fe 0x163203fc11300e6 0x140278061009a 0x1fc1ff836b015a)) (q (w 0x4014836d0b5a 0x600d803f0736 0x153c085805d10b9 0xdb42d685a90002) (w 0x8ea000c0290b6e 0xffc03980e90f5a 0x23a002c1190ad6 0x16002801b80fa)))) (q (q (q (w 0xe140f6811900e6 0x12a40db8914807f 0xf34339884d0bb6 0x169c01f85a50492) (w 0xc7416e839d0b66 0xd1418f87c70a9e 0xdb42d68001073a 0x3cc2dc404d8052)) (q (w 0xdb42d685b3009a 0x136000839d0052 0x1cc19b81ed0009 0x78411d80e6800b) (w 0x142d2407f83ae 0xf74083810d070a 0x153c1a2804d07c2 0x16b4000839d0f8e))) (q (q (w 0xacc000c02906da 0x21340ca8282800b 0x4342d985a711ba 0x13600082c28053) (w 0x1341c2836d06c1 0x1a4c217808c8113 0x1fd414b8043008e 0x16dc2d4875b0a9e)) (q (w 0x1bbc1574047809a 0xb3c00085bb06d6 0x7ac354408b809a 0x153c2c6804f00e6) (w 0x2b418486b7019e 0x2242d6810d0116 0x22e00285a505a2 0xc7419b88ad1215))))))) (q (q (q (q (q (q (w 0x2242d6810d0116 0x16a400285a505a2 0x232045c04d0b6e 0x1842c681eb008a) (w 0xcdc02385f9009e 0x4341d8854f00e6 0xd43f7836d0b5a 0x16942d385af0116)) (q (w 0x1402685b70b52 0xaa4353887c806b 0x1fd401a80010b76 0x44c05a4045809a) (w 0x151403680330286 0x13c02a84c9012a 0x2444067854f0b1a 0x2b406583090d6e))) (q (q (w 0x16942d6810d0b4e 0x9042ec8028808f 0xbec18985110966 0xa5c3c486a710fa) (w 0xd341a4804706d6 0x42dd85b30b4e 0x16a400285a5006a 0xe241c2804d0b6e)) (q (w 0xa62d68045070e 0xc740f581130701 0xa5c34982b90b1a 0xa2414a875b0a9e) (w 0xffc014835106c6 0x16a42d68035008a 0x16bc1c2804d0b6e 0xcbc34640298b72)))) (q (q (q (w 0xa41b680890fde 0x13401a80010b76 0xd61c784128053 0x6e2022c0a50f69) (w 0x7635c80a5003a 0x1f02023c6ab0199 0x1bc17c404d8806 0xf5c067406f8526)) (q (w 0x1f7a044c0b10ec6 0xdcc338408b80c2 0x129c25281b1060e 0x1f14174871104ce) (w 0x2361178665090e 0x2561c783950a39 0x12740d782e30cb5 0x1cbc398826d04d2))) (q (q (w 0x126c10c87128163 0xd640d9847b092e 0x2d605b8647103a 0x1404128821f0139) (w 0xf8c270810d0192 0x6cc39682b5112a 0x1d8c1d288130172 0x227c174866e813b)) (q (w 0xdcc24386650932 0x18e418384870936 0x120c44240b98df6 0x3862ce856a81bf) (w 0x9a2073c22f0ad5 0x1a0442a40f38186 0x2dc10840f7907a 0x8a41188779036e))))) (q (q (q (q (w 0x9242d385b30172 0x16ac2438659060e 0xa3c15c40b98b72 0x10f42878301089e) (w 0x1a4417182e681ff 0xdc25d4103914a 0xcfc32d80ff0602 0x1ea41ae8357067a)) (q (w 0x13c4275882b0a76 0x6ec3d4403789de 0xf4418c40ff8c72 0x5c614c88be8287) (w 0x7ca03fc11f00fd 0x108c01d41b18146 0x2c638b80b08077 0x1bba0e4c2310391))) (q (q (w 0xea41a741d38786 0x75e4388543059a 0x8cc42d819b0ced 0x12241b9849a83c3) (w 0x81610d876e83e7 0x85e1de857f0dc5 0x1ea210cc3030c5d 0x236210dc30105fe)) (q (w 0x23c3d681e504be 0x6cc0dd841083cb 0x8c61db86e6843f 0x1582128c90706c5) (w 0x36c403425380ba 0x99e085856081b7 0x231a141c4090cad 0x20f2154c3ef003a)))) (q (q (q (w 0x1db40ae84e50a86 0x8e410e87330872 0x8a43b680f6843b 0x65412484870df6) (w 0x2cc1548195043a 0x199c34083ef0292 0x4341e682490bd6 0x526211873e81ef)) (q (w 0x13043bd84430d35 0x1b1401180970166 0xe741b582970116 0x16a4397873107be) (w 0x4342d385b30b6e 0x115204bc029015a 0x216a0d3c1a705ee 0xdf210ec44b1092))) (q (q (w 0x3fa114c3a5070e 0x96c3a54239874a 0xb0e23f83548553 0x14fc27683170af5) (w 0xe7c37682c30a7a 0x169c2d983a50746 0x1a14396829d0852 0xb7c15f42c3853a)) (q (w 0x14f429f84ed062e 0x15541c142df88c2 0x2b43b540ed81da 0xdb42dd86f501da) (w 0x1ce42d840ed8002 0x212a171c45708c6 0xf0c05b80cf020e 0x3b42d588f5033e)))))) (q (q (q (q (q (w 0x1e2441742e780c2 0x15cc3968157025a 0x169c2dd82e70b62 0x18407685ab0862) (w 0x1e2410e815082af 0x15cc1f8872d0df2 0x10c42d385b30b62 0xb14034886282a3)) (q (w 0xb0210ec4c303ae 0x17ba034c28b00d2 0x3341d4809909d2 0x8742378763067e) (w 0x1d3c3c1829f051e 0x18403481d7090e 0x112c11a40998862 0x146434886650212))) (q (q (w 0x33c2bc83a909d2 0x1a40eb84fd08de 0x13c210ec5a70b66 0x8743b2871f0ea6) (w 0x54420181d70132 0x169c2d98157090e 0x3b42d5806907a6 0x1a621880610b6e)) (q (w 0x86c2a786e90b75 0xa6401a82bf0642 0x3b42d5806905f6 0x1d8a034c0610862) (w 0x169426482a9073a 0x169c35b80cd021a 0x107c0b5409980c2 0x26209dc4310276)))) (q (q (q (w 0xa5c14f813b016e 0xb0c2d8846300c2 0x1ba2034c0690b5a 0x16b42a785bb006a) (w 0xbec18f83210436 0x16cc1ab833d0a22 0x55a04cc5b90b4e 0x20ec28885ad0752)) (q (w 0x169c2d9809905fe 0x1a4c1458061057e 0x29c02940998862 0x1e2404c84cb0976) (w 0x14e21885a70dee 0x15ca04cc29306a1 0xc5c06740a78806 0x55e219874e82a3))) (q (q (w 0x14620ebc33907cd 0x1324362421d8436 0xb9c2d6810d0112 0x1a414f813b0e62) (w 0x169c0308053052e 0x16ac2db85b908c6 0x43404b86b680a7 0x3b42d680050b4a)) (q (w 0x1f42a2406980c2 0x25e05883e28113 0xa5c2b988ff0b55 0xe243c683dc8163) (w 0x4ee12384be81db 0x16ac2d782e30959 0x16c211ac5bb000a 0x16ac2dd867900a6))))) (q (q (q (q (w 0x163411a85a500d2 0x86433840538b5e 0xe94343883f00d3 0x169c2d9881f0472) (w 0x42d583a501da 0x16ac3fe8229090e 0x14c2c685b30002 0x81a029c5b90b5a)) (q (w 0x245c31b40ed8662 0x16c421a8846840f 0x16e431c820700a6 0x16b400085ab074a) (w 0x10844238786840f 0x16b400085ab040e 0x2dc48c42078b6e 0x1bda10cc5ad0746))) (q (q (w 0x16d448884c3013a 0x169204ec0b7019e 0x2743b0422990f6 0x14c0b285a70b66) (w 0x16e42d686df0432 0xf6408680b4813b 0x16e42d685b3013a 0xe740868228813b)) (q (w 0x15ac04e83dd07c6 0x16b410385bb00a6 0x3b401f887c813b 0x16942a787e510f6) (w 0x16b42b5810d0216 0x81c2dd86a700a6 0xa8c05386f6807f 0x32c48885b50992)))) (q (q (q (w 0x2741c4803f019e 0x5942d385b3016e 0xfe2d685b900a6 0x1601f80050b55) (w 0x1694086802907bd 0xfc2d585ad000a 0xdc41cd887c813b 0x79435d8088814f)) (q (w 0x29c43e807300de 0xe7410385bb0ad6 0x894222844706e2 0x1be04e81f30226) (w 0x111c037846908e5 0x153c0f586cf088a 0x169c2d983250652 0xc7410385bb00a6))) (q (q (w 0x16e404e833505fe 0x16b401f85ab0052 0x10d439e4005800a 0x55405c402983d2) (w 0x2dc2dc86fb0422 0x169412480010b56 0x191c2d5403f8b1a 0x14e002839d0776)) (q (w 0x1be01f85bb0dde 0x1bc044c7290009 0x1be01f85bb08c6 0x2762d582971045) (w 0x120405680b70dfe 0x10ac044820b0422 0x22600281550b6e 0x104405680b70139)))))))) (q (q (q (q (q (q (q (w 0x140448457106e 0x16c42db842b02aa 0x163401f85bb00de 0xeec058864e807f) (w 0x16c42db8787000a 0xa32037c4570b5e 0x16c400283d30f0e 0x1bc044c5b70b56)) (q (w 0x127c044406f893e 0x1be002806f1002 0x1bec044c8510cbd 0x42d580b70b72) (w 0x16c403785bb0492 0x42d5406f8b4a 0x10d42d282490c0e 0x16ea000c03f00de))) (q (q (w 0x14037800103a6 0x16dc3c388868003 0x1f9401a403f8b62 0x5d201ac0050002) (w 0xefc1f58107024a 0x1be0028001065a 0x225204ec6ef007d 0xb7426f81f700c2)) (q (w 0xd6443e84b9067a 0x14c3b1881106ba 0x16d404e839d076a 0x169c2d980cf1222) (w 0x2dc01a806f000a 0x16ec00082b30b56 0x114c10a825480a7 0x67c43e84730052)))) (q (q (q (w 0xfc02f88f508c6 0x142b58053020e 0x16ac05b803500de 0xa62dd80010566) (w 0xef400287eb0001 0xcf40344035800a 0x1ea431d80ff05ba 0xe74322835906ba)) (q (w 0x2dc2dc811d07d6 0x169c2d980350b56 0xd601480050002 0x67c06d86450009) (w 0xd600280350666 0x1e7a01fc0b31145 0x7a4239827508ae 0x1a243488215088e))) (q (q (w 0x16e4243849b044a 0x14000856b023a 0xd417683850052 0x161df88a08003) (w 0x70c0f686af02d9 0xd617286988053 0x1efa029c5770475 0x12341a74069815e)) (q (w 0x27623381c080df 0x123c0fa824d0441 0x2c606f8706814f 0x2d611d807f1111) (w 0x8ea05cc3930d91 0x37608980dd01fa 0x193206fc2570475 0x16c39240ed8446))))) (q (q (q (q (w 0x10ec0cb88e70e66 0x1b4c26288ed02d6 0x3f60aa8139084e 0x5aa07fc26f0389) (w 0x2cc31e81b9018a 0x19ec3e7824d015e 0xedc06d40c582aa 0x56413f81bc81b7)) (q (w 0x49612781b508b6 0x1c6a0bac01d0bb1 0x4e4017419f8456 0x48c1cb83e8805f) (w 0x8140d984fa836b 0xa920dec20f041a 0x7bc324820f0366 0x1b8411d80e48383))) (q (q (w 0x1492072c11503b2 0x11f43e241c5814a 0x796458854883b3 0x19b20ecc1d903fd) (w 0x7d6218823f070a 0xda0fbc4310a8d 0x1062103c6970532 0x7da108c465054e)) (q (w 0x8bc33141f7845e 0x88e1cf88e28433 0x26600689290131 0x2ee05d829f06b9) (w 0xaa114c22f02cd 0xae0fe83ef0466 0x1f2a11ac3070ca5 0xac10742398f2e)))) (q (q (q (w 0x17437e402b83de 0x8fe130810701a2 0x43412ac22f0fd1 0x13ac482867c8517) (w 0x2dc107814f07de 0x227424c414f83de 0x232c0a7428d8466 0x2414275414f83de)) (q (w 0x7bc1f788cb0cc6 0xd8c4498250851f 0x2fc29142a38776 0x90c09d42a5817a) (w 0x47c0f6880a8277 0x159c10a80ec8567 0x29406640ed822a 0x85413b42c380b2))) (q (q (w 0xb8e23184ac85bb 0x2e40df823d00f1 0x24a03cc2d1022a 0x203428e41bf866e) (w 0xb9e11786be85cb 0xbae16a83c50621 0x1282176c38707bd 0x21fa17bc29d0852)) (q (w 0x52c13687c50326 0x59410a422d845a 0x129411a863885f3 0x8541394235890e) (w 0x176406642ff8aee 0x17c01485f48607 0x9bc378885a8053 0x95c029405f844a)))))) (q (q (q (q (q (w 0x7a408e827704f2 0xdc428f83ac84af 0xcb4115877f09de 0xc1c412884b024e) (w 0x1bec31c81b7073a 0x178c2fe8191090e 0x192410585ff0166 0xf4c120825b0bd6)) (q (w 0x7bc2e985770bee 0x1164093426f8002 0x49e24386fb0c72 0x49c2ff83c310f5) (w 0x192410580b309c6 0x7bc2e985770bee 0x198c05186770042 0x17f402981ab044a))) (q (q (w 0x7a413782750002 0x10d407f41278b2a 0x78412687bf0bea 0x6ac09387e30bfe) (w 0x17f401080a300a6 0x9d411286770cc6 0x174c2bb85f704de 0x95c00081ef03d2)) (q (w 0xbfa093c11d0b2a 0x18f2105c12702ca 0x29409b4257849a 0xed41c887d6826f) (w 0x216c0f9891284df 0x45c41242798cca 0x20443a1835c85ff 0xc2640a86fa860f)))) (q (q (q (w 0x1442188c3c50955 0x29406184bb105a 0x1a8c02a8674862b 0x1acc127824d0bc2) (w 0x17140f0842d0c92 0x59420185c90b9e 0x23fc14b86eb015a 0xc6637785d10b9a)) (q (w 0x55a190c7f10b99 0x33c08383e7063a 0x418c858f00c2 0x23fc05682970732) (w 0xdb41af83bd0dd6 0x177c38643198b9a 0x21ca0c5c18b0abe 0xba4227432f826a))) (q (q (w 0xcee3a8865a866b 0x19ea09dc13b1119 0xcd20dbc1b70376 0x6042b6855d0272) (w 0x45402982748377 0x17040f4833584b6 0x11ac19a433f88d6 0xc341e4877e866b)) (q (w 0x12c423a82ef061b 0xc3619b830c868b 0x9d40bb81db00a5 0x14e0f4810704ee) (w 0x4b406785d90a7d 0x943dc82b1056e 0x10b41f881490aca 0x11cc223849f0ba6))))) (q (q (q (q (w 0xf843e38557061a 0x14c2f984b1073a 0xd1421a85f5061a 0x12c41ce87c70aae) (w 0xcfc09385f104b6 0x14e2e0816503d2 0xc52096c2150341 0xc8c2fe80a3070e)) (q (w 0x4b42ab88050d2a 0x42ca85d30bee 0x12c41ce83e107be 0xb72096c5950ebe) (w 0x4b612d812d020e 0x96c09687e10be1 0x16542bb8028825b 0xa419a812d0053))) (q (q (w 0xa62fd85c100a6 0x207434382830c85 0x14e05283a5016e 0x762096c30b002d) (w 0x28c25d41a1845e 0x924044884e83b3 0x2262d08487016e 0x16840edc22f0001)) (q (w 0x16842c8859b04f2 0x9d210ac3a50756 0x75a02fc27700be 0x11e0658047020e) (w 0xaf415c805d0439 0x11c05083510512 0x168c14b85a10206 0xdc447a83b30db2)))) (q (q (q (w 0x16641e985910b36 0x11e1b6835f012a 0x75e199836d07c9 0x254023851d077a) (w 0x11e056836d06be 0x147210ec32d0d45 0xef410e809503ae 0x75e1d98250812b)) (q (w 0xdb4023809505aa 0xb92023c3bd0dd6 0x13c355826f0242 0x81a04ac7dd0ff6) (w 0x91410a82e90296 0x121c044866510b6 0x9940d780950b46 0x16842c8859b0386))) (q (q (w 0x9042c780470b2a 0x25624382068113 0x4242a686e90c39 0xe5c2c7808904da) (w 0x168c10a86388113 0x9a4084854d0dd2 0x11c2ca85a10112 0x76c2cc83970b1e)) (q (w 0x11e07685a10b1e 0x740e685d91155 0x12fc27984eb021a 0x9b42c8859b035e) (w 0x434116859d045e 0x226076858f0b2e 0x167404482430b1d 0x11c2cb80ed0b1e))))))) (q (q (q (q (q (q (w 0x65c3aa833a808f 0x92c1368389070e 0x8bc33287c5021a 0xe841764089890e) (w 0x4860db84a481db 0x20a5c39b0f55 0x11e2cf85a1008e 0x19220edc227099d)) (q (w 0x1442103c67b007a 0x18ec2fd4215860a 0x4861278120843b 0x12d2046c2490119) (w 0x23da122c0af0166 0x17fa127c24f03c2 0x7a402340298052 0x9961e782a884a3))) (q (q (w 0x105c14b814d0d69 0x6a2137c0b7082a 0x4342ac41a983c6 0x9e616283ac83c7) (w 0x52622480350291 0x2035c06b0001 0x179c219852101de 0x1a8a077c285008e)) (q (w 0x474042428391aa 0xc1c2918241073a 0x15f421a83af0c0e 0x63405b82f70182) (w 0xb442f380ef0a62 0xa14141852d05e2 0xdc14e8094810b 0x109447d40378e8e)))) (q (q (q (w 0x4c4077841d0a66 0x14c429682cf055a 0x2142c585210506 0x4744014085850a) (w 0x2160428294812b 0xaf2060c5870509 0x5c04580470fe6 0xa2420d875b052e)) (q (w 0x150414281310eb2 0x67439240ef810a 0x10042b681ad03ee 0x1d6c09c854700f6) (w 0x3bc21a80470002 0x30429082890a0a 0xa1429480850a82 0x4bc05687c880f7))) (q (q (w 0xdaa077c0a10696 0x3bc07180f901ea 0xacc08f8177011e 0xabc17a82f1050a) (w 0xbb2047c1eb059e 0x13d427680ef83e6 0x1cdc073826d039a 0x23c29140f5821a)) (q (w 0xa1413d850501ea 0x1cfc224878b0336 0xa541f882fd11aa 0x14cc144875b002e) (w 0x11c04285410a42 0x1d6c00b81eb08ee 0x1cfc223804711aa 0x14cc14480850a82))))) (q (q (q (q (w 0x1ec299806b0a42 0xa1414480c10a52 0xa142c285310a42 0x1d44076878480d7) (w 0x203dc487074a 0xc2047c56f03ee 0x1d6c00b808f03da 0x235403382f50a5a)) (q (w 0xa141448165052a 0xc629080850a82 0x107421a88470a5d 0x13c15e829d0afa) (w 0xa1409881190126 0x2354018804703d2 0xa243ad801705ea 0xb3c15680850a82))) (q (q (w 0x19e0358353052a 0x14cc1f882fd0099 0x33c027817d086a 0x112403d80b70446) (w 0x12440e18197035e 0x43407380e10b12 0x141429680670ade 0x4c43ac828904f6)) (q (w 0x2142a08521050a 0xc6018804700d6 0x148446884250a65 0x211c467404d8842) (w 0xc4210804d0bce 0x2142a0828500d6 0x13608481e28063 0xaca033c0ab0131)))) (q (q (q (w 0x10c40d6406b866e 0x21621d853480f7 0x372047c43b0eed 0x121c125409381be) (w 0x2d608c80b48133 0x11a01dc3f10075 0x79c02340c183be 0x38621a804681bb)) (q (w 0x11a073c1eb008d 0x19402340ed83aa 0x18e031804680cb 0x11a07ac161008d) (w 0x5ec02340f982c6 0x11e0bc8046823f 0x22097c1650289 0x10f416f400982ca))) (q (q (w 0x51617c82728263 0x586119832f10b5 0xb20b1c3cf06d5 0xd043df402d88b6) (w 0x199411581f9090a 0x121c016850f070e 0x5962168520805b 0x118c46882870829)) (q (w 0xf443241778a5e 0x1a3c03d88ef0ada 0x148401ec0610272 0x9ec36286b70146) (w 0x14b421980570a0a 0x9ec02441798bce 0x1ec415f40498a0a 0x7ec0778049063e)))))) (q (q (q (q (q (w 0x10b406880cf0136 0x5ee09f85e70a5a 0xe9c0bec6550a5d 0x144418f83e1073a) (w 0x28c0fd831701de 0x636296850504f6 0xe9c24c85830a5d 0xf8c1f083f90926)) (q (w 0x5e4128831f0f66 0x65e2f3852d085a 0x1e5c0cec7230a5d 0x141413d80af062e) (w 0xe1c02441ad84a2 0x32c11281ad07be 0x3bc02441ad8a5a 0x6340658197035a))) (q (q (w 0x5ec09f852d02f2 0x120424a83fc82f7 0x5f20c6c2010406 0x28c48583170f2e) (w 0xf8c1f0839d031a 0x205c0bd850504f6 0x5f629685e7085a 0x28c18b8049019d)) (q (w 0x634024c511014a 0x5ec282827b070e 0x14b42f3842d102e 0x6720c6c17d063e) (w 0x9ec02441978742 0x19740d640498a0a 0x8940cb804901a2 0xc7c0c683df1106)))) (q (q (q (w 0x10b440b817b02fa 0x5e412885e70a5a 0x15a447940498a42 0x15b4030816f02d6) (w 0x14b428284330272 0x1484024810b0bce 0x172c016416b8a46 0x121c2f0814907e2)) (q (w 0x140c01c822b09de 0x192435986630366 0x4fc282827b018e 0x59429681b9027a) (w 0x1484024816b0bce 0x93c37d402d8a46 0x13ac39181b70a5e 0x176426082250456))) (q (q (w 0x9ec05980af0cc6 0x42c00b81ed0a0a 0x1240dc813d027e 0x148c290802d019a) (w 0xf5c3d4402d8a5a 0x5dc20b866508ae 0x145201cc52d01c2 0x1c64003849b06ea)) (q (w 0xfc40e0815b0916 0x19dc09e80390a66 0x2941a9850504f6 0x30c359814d0146) (w 0x14840b58049005a 0x106a003c52d0a46 0x14cc070821111b6 0x8ac05c814b0382))))) (q (q (q (q (w 0x53400382250466 0x29405180c30d66 0x5c0b5802d0142 0x148c02481070216) (w 0x1e296850504f6 0x20d2016c0e102ed 0x152404b80a30712 0xfc401d87b911ae)) (q (w 0x6bc077802d0a66 0x14840b2826d11ba 0x43411781790112 0x14b4282827b000e) (w 0xdb415140078bce 0xe142eb83508073 0xc401c852f0cca 0x8bc003854106da))) (q (q (w 0x23401640398a5a 0xe4201852103ea 0xdb4296827b045e 0x6d2016c0070a82) (w 0xb42918039877a 0x1e003854106da 0x14bc04c81e50109 0xba400b81f10dd2)) (q (w 0x1dc40ff82030336 0x9ec11782e70342 0x1c298852d0a0a 0x1c4208530805b) (w 0x70c42182508077 0x10b4331822504ea 0x47429080498076 0xb62f3802d0a46)))) (w 0x89442d87210f51 0x1f5c3c7852f073a 0x14b419c81ed0dd2 0x12f)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,52),(2,1148541614803247264),(3,968354193227153461),(4,9664798761),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(13,7674638256168252833927),(14,3557031941),(15,11953958589105986699334),(19,17047003262),(20,117656200593472),(21,309517048311104395588531273732),(22,68010194578314545013891092),(23,37782843027600637939752982),(24,108311694327940),(26,68727664648261),(27,1416267479403036674226656781192016094703239212),(28,123709555400897),(29,860267802170261557),(30,20771337627079353574700221342639341572),(31,163847),(34,1769950940997263366),(35,6789194543930004275240),(36,3914901238448080451397184299376660),(38,123154966519841),(40,144294180267732053650733324581469654499332),(41,4685909891718393954325),(43,29139809861637),(47,589322329963759964717916872829),(49,79723788034088),(50,79723788017704),(51,119861264629893),(52,2150190453584585924434242635489284),(53,112712895045768),(55,13503588675189469831246),(58,8117414164280642797701),(60,986394431199510660),(61,55528894357545),(63,8117436684477937098892),(65,837764099563708551),(66,4021840609816753848364),(68,38388006936217794929762357),(69,66525151658025),(70,4686036000755170156597),(71,32946918338680239438708780),(73,7121294481851969314957),(74,1148541614803255489),(75,557139515719798904964382769284),(76,572025876515356719),(77,468427692728123400),(78,8523251542751781896337),(83,69823015378970),(88,5838807047),(90,66498041373286456242569352),(92,120409141018772),(93,6308945927),(96,11879686184),(98,38387305950939093246844969),(106,459414994304696340),(109,1843419),(110,106114751537192),(111,106115691421858),(112,15638257704),(114,990898032773185684),(115,11879456808),(116,1004423675800354956),(118,11879702568),(119,563003285842657312),(121,292768064666263573),(122,127005338427432),(123,4685950432364330491944),(124,127004801294376),(125,38085074315868360040349718),(126,4685936921013477875753),(127,8560329687830711705762),(129,572025879132741702),(135,53332488495121),(141,1818843),(143,8560118009300832780328),(144,69827176079407),(146,572014334193319983),(147,1013427576855248936),(148,218259904036963),(149,213861857525859),(150,44131105681782117572444168),(151,11544076329),(152,2555858464184223903071265800699922),(155,29140413915141),(157,262473513872351464558688509956),(160,10773348923201055662084),(161,1148531717184946326),(162,12953337897),(163,29140346839060),(167,4612163447820537733161),(168,1787965338097467410),(171,66525822763049),(174,10847144907794660253702),(175,262151),(176,38388006927186405009727496),(177,140202162569366),(179,292768064666509353),(180,477438192128532521),(182,544992182982221832),(184,53332153065494),(185,923334141616988300),(186,1787965339506835479),(191,999917878961782916),(196,1806001728584532012),(197,58337054090509376017072144),(199,102266259734690),(207,68725651234869),(209,7121298993149788831904),(210,17114521793),(211,1941645),(212,8707732500884695056524),(216,3557064723),(219,7449518127),(220,3557064724),(221,13429792686745225437225),(222,37480611406061045452939286),(223,7563957791725995524232),(224,2150190453584585937943940529537028),(226,262470492037476332792856092678),(228,68723839180817),(229,3837377684776531107872),(232,999919526551486606),(233,17114652897),(235,8486515704233572622542),(236,14647012061239257907204),(237,35738087759892),(238,262473513614020486333089488900),(240,69827377405997),(258,4094124054),(259,4161183751),(261,123709421002838),(266,65799361959462409428094531511872159810),(267,1013428677844246688),(268,68723839246356),(269,69827377635407),(270,963836297867935766),(271,468430990793498671),(276,562985691710398505),(278,562985691106353184),(280,123709756735648),(282,2576175536713659888931101622157374),(284,119688342092277902438055995),(285,106115557081250),(287,12953329684),(290,213859440975876),(295,14905541237436584550453),(296,12953460776),(297,9664692233),(298,572025876515299360),(299,2576128482901691196567571035996166),(300,13503588675189469765710),(303,140200551743650),(305,4538191810746502094868),(306,140203236450497),(307,79173159493665),(311,130857454854231),(313,12953518242),(316,12913153249393488019533),(317,80273342496835),(318,8120721449),(319,57181517258799),(320,8187830325),(325,572025878662881333),(326,563017027187785773),(327,37782842842948655171092521),(328,1459221259950268420),(338,968379483135443008),(343,126457663250566),(353,3556950021),(358,15053020595190753755202),(361,163422896224259110650398244873),(363,27204004155144888637243396),(364,127008492937351),(365,119860593524899),(369,17114652865),(371,563000535318700052),(373,1148544363515281623),(375,130857454641328),(377,468430992672440327),(379,69827109380183),(380,1515561),(383,15101313229),(385,1787965337292046340),(387,8560329651540451844118),(388,2576175537922954643422806941384748),(391,7637821338010592051336),(392,140203706245335),(395,218257487446025),(396,1040455223410688064),(400,12885762112),(407,4021858611570007154696),(417,1751949738842415122),(423,13503588686185123004494),(429,67625804152854),(431,1040455223477985487),(443,441403896880578610),(444,32040076413527476763377691),(445,1801492083522560018),(480,123710025072760),(503,67),(507,37782953708079925550268453),(509,563007134804754509),(546,68726725271643),(551,1639370194458083372),(559,1648378493358686254),(603,5839142982),(604,1769950938648330244),(605,1787965337157812228),(608,1823994134176776196),(609,1842008532686258180),(618,3318049),(620,3219749),(621,1819512527936544812),(622,148374577907780417635271600271236178001926),(625,252559716987521837668862312452),(627,1769972931565568044),(629,1783483730447679532),(631,1819512527466643500),(632,1842030525603495980),(637,37480611406061045989883941),(639,14462814842529937571886),(642,80273342496875),(644,3252549),(646,262470492332655769768214151186),(647,14942340130748496445506),(648,14610298737421724516418),(649,1787978535861379090),(651,1837518131762454546),(653,3318097),(655,3318111),(656,80273342496868),(657,864771401797632064),(662,80273342496892),(663,1143994578694602878),(664,963850593599782998),(672,1008886589873487968),(677,119860593524856),(681,9408852908468806017232),(686,68726724976693),(694,68723436593188),(696,140202833797270),(698,454892702778163205),(700,38387158331941711203450884),(704,139646433435753),(708,53330676514864),(713,1148541614803321039),(718,563003284097843253),(735,8322490473),(748,218257487486980),(749,69825498669118),(752,262474118076930293647676858374),(753,106115691282594),(755,80273342496888),(757,507923),(775,15436030057),(777,554003234286264358),(787,468430992672546863),(789,11207688245),(797,56631157776406),(799,5838733332),(804,4161183766),(805,88519008321600),(806,106115221553314),(807,495453140528439366),(808,88518739886144),(813,262470492037476332793191841836),(814,468429890140667909),(817,4026966036),(818,69827377725500),(821,572025878327337013),(822,4612140932571314167849),(827,4026966052),(830,5838807060),(831,69823350874150),(833,869299193499615293),(837,10133700616),(839,55528894308390),(840,69827377856604),(846,79172891058209),(848,8523726907),(849,15101255888),(851,2089179),(854,2150170653798176453410861072367660),(857,3557081110),(859,2751725590),(861,120958896832659),(862,7674638263316085088398),(863,563000534983155732),(864,6912925737),(865,53332622442513),(866,2751725588),(867,140203706269883),(869,109410601730128),(870,35738154770449),(871,311992929939422362203222278210),(872,4058752127208035762198),(875,2150190453584585937947240675246101),(877,17114603713),(878,314470321470415540720478142508),(879,563003285842878496),(882,1013428677844263072),(885,123709958054038),(887,17114652894),(889,495453140528439334),(893,69827377872958),(894,10805051408),(896,122609976574072),(897,468400752277356561),(901,1148524020469465248),(904,876604),(907,8389484636),(910,118207634505848),(913,140200686092464),(915,58830852235300),(916,140203706294335),(918,6912925715),(921,4094124070),(925,468430992672809039),(928,8523702366),(930,468425493906563080),(932,563017030409134125),(933,140203236507838),(934,56629010014249),(936,572024229395554336),(939,4021858637960634998792),(941,57181114761233),(943,2751725575),(947,53332622827552),(948,60480119693319),(952,4362240017),(953,932341890627543180),(954,127008023109777),(958,990895282853126277),(967,106115624304785),(968,7674638256168252850309),(970,122408425186410819356295234),(971,119688342092277903713206338),(973,8486502191785355886726),(974,37480611406062145702838309),(978,68726725247067),(980,69827377872990),(983,6493974569610130817159),(987,468430992605569092),(988,3837386691975785865248),(989,56629211316271),(991,2150190453584585924434242635448324),(995,6510329873),(997,8523595835),(998,712771),(999,56628405936150),(1000,53330676203540),(1001,69823350849558),(1002,17114579119),(1003,123709958094993),(1005,53881573187643),(1008,140203706294462),(1010,17114456257),(1011,2147647505),(1013,1013431976714698945),(1014,1148541614534877319),(1020,5838979125),(1023,999917328668999815),(1028,562985691106394148),(1030,923334691372802184),(1031,562985691710398496),(1035,68725986926624),(1036,563000534513369133),(1037,16949421718935311118204895954779389956),(1039,572025879535558743),(1042,123709957972128),(1043,53332421533776),(1044,69826371084375),(1048,79173159493713),(1052,69825901010991),(1058,68723436593172),(1060,468429893160902701),(1061,123709957996704),(1063,69827176546369),(1065,57177826205732),(1068,257511175171498902040569094152),(1069,69827377856572),(1071,68723839246372),(1072,1002768005627685544232784904196),(1073,144297005587169337887797071298041693143044),(1075,105561505751093),(1076,37480611406061045989908526),(1079,7181320245),(1082,7305658333200229924999),(1083,2150173131189928839054456693186604),(1084,68726724984883),(1088,14905446628856040955950),(1089,563000534983155748),(1096,864770299802419233),(1099,1013430876397731960),(1100,292763115857379348),(1108,127558852403366),(1109,4362256401),(1111,69823350874134),(1114,79172890796065),(1116,69824827367477),(1120,57181114777617),(1121,572013781887393833),(1123,2150098845719558045365482201071620),(1124,53330676359188),(1126,123153423343712),(1129,122105418783588687511167017),(1134,53330676531260),(1138,69825095983126),(1139,69822545518633),(1141,120960776175637),(1142,55529364168745),(1143,454892702644117512),(1144,9664659465),(1146,140203236532443),(1150,1842008535035191302),(1151,123709958054086),(1152,544994385696464934),(1157,8191322699826899189768),(1159,1148545463832207567),(1170,2617507847),(1171,8191322699826899263520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2508842,get4 s2508842 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2508842 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x2ce0e188ef04a1 0xe743d4845700bd 0x14b404a83eb0a5e 0x14bc22f882880bf) (w 0x11436d81ab0a7a 0xa6414f823b10c6 0xccc15f82db053a 0x9d402f831d065a)) (q (w 0x5c03c805d0166 0x1484216803b012e 0x1c298850504f6 0x48c05080a3014a) (w 0xda02fc5e7005a 0x26442d874905d2 0xf0c29784870cca 0xfac1ce8521085a))) (q (q (w 0x148c117850504f6 0x14c42f3852d00be 0x1d5c2b64037800e 0x1484028842d0aba) (w 0x17408481c90d9a 0x9ec18e8339002e 0xb405180a50a0a 0x14b402f8523045e)) (q (w 0xdc00385310bce 0x4b2016c397022e 0x1e3c128801700b6 0x45435f822504ea) (w 0x1c0a01bc52d0076 0x70c12880170866 0x8940fd82750f1e 0x150401b803b022a)))) (q (q (q (w 0x206c3594017805a 0x19b405b87f90382 0x11ec245819b0a42 0x5c441849b093a) (w 0x9ec01b80a50146 0x1c298852d0a0a 0x12200bc02d0a82 0x1c018836f11d6)) (q (w 0xe14290802d022a 0x5e2f38523002e 0x136c1c4844d0939 0x5c426184c1059a) (w 0xc605280a302be 0x2dc134863f0dbe 0x434282827b006f 0xb42a08017045e))) (q (q (w 0x1e00385310a5a 0xb0c27140178002 0x6fa016c041053a 0x3b40c7403b81ce) (w 0x1fc00d40498182 0x12dc20386b28037 0x502028c47f016e 0x7c42b681ff0042)) (q (w 0x16e26c84e70456 0x3f202fc3190b8d 0x20c2f3407f9186 0x40408280d701b2) (w 0x9401181b88107 0x9627384fe8047 0x1eba04ac5090521 0x189c356409780c6))))) (q (q (q (q (w 0x1b74252864f0f52 0x180a04cc48707e2 0x2ce30685c304ca 0x11a060c2af06d5) (w 0x3d445440478266 0x42448540d981c2 0xc7419c856100ba 0xeec3f6879a81db)) (q (w 0xdb447f84b10626 0x48c41241098776 0x48e09181a2825b 0x54008800d002d) (w 0x85c11886e5001b 0x561b680388023 0x18a2008c36d0021 0x2264034403990ce))) (q (q (w 0x5261ba8376827f 0x136c09d88610381 0x8bc11682690486 0x204006413b90be) (w 0x5960ba80ca8297 0x8cc0ee416b87de 0x5be33181b9108a 0x320b8c3bb0ddd)) (q (w 0xbbc2318311121e 0x5d6128846301c2 0x3e403180bf10e9 0x234c13440f98556) (w 0xbfc006417784d6 0x5ee03881a882f3 0xa3a0bec30309d5 0x6361238243045e)))) (q (q (q (w 0x7bc3dd813f0fa1 0x2fc3ff413f821a 0xad4345836a832f 0x174169419b852e) (w 0x38c06b8006833b 0xe6c039806300ca 0x4fa003c0e7101a 0x43400e8663044e)) (q (w 0x19dc0c984da827f 0x130444088dd04da 0x743dd813f0146 0xfbc310815f03de) (w 0x57c26041a1821a 0x86400e84db0146 0x4340d0859d045a 0x12ca0d0c03907de))) (q (q (w 0x1924006824108d2 0x41c02680c3000e 0x28c05286a70276 0x180c30582190142) (w 0x1361f780390342 0x20d0c2410965 0x3c00b404d809a 0x1922005c0130016)) (q (w 0x1922007c80f0186 0xa9c1b580ad0342 0x1342e1401388da 0x1bf4039803a8343) (w 0x10c46081a38aa2 0x2fc006836b052e 0x3205fc6a7032e 0x17436781a305f6)))))) (q (q (q (q (q (w 0x242c1f08387009e 0x65e40b835307c6 0x3415280650345 0x50a0d1c5510182) (w 0x1e4435e82a504be 0x1bf407381a30102 0x2c18e83290aa2 0xc6c36580908287)) (q (w 0x39c19884690102 0x41c08585510346 0x1a9c05f8143032e 0xfbc24f804d0b9e) (w 0x1360d281a10072 0xc7419b82531215 0x1a9c006845308e2 0x118c2e78013021a))) (q (q (w 0x242c123819c817f 0x4342ce85890146 0x65a0a1c22f0432 0xc7419b81431122) (w 0x127c006845308e2 0xe40c886c70092 0x9043a540398016 0x4c35380388287)) (q (w 0x5d407083ef017e 0x118c363818f0092 0x4e005804d01b2 0x13ac01cc5d90d65) (w 0x47c1238243029a 0x198c0998021001e 0x182c059822f10be 0x63c0c880130c0a)))) (q (q (q (w 0x36436382130092 0x100c23180e102ea 0x2c1f7849f009a 0x13630780138002) (w 0x5d419081430b39 0x233402680130b7e 0x1572009c0010026 0x422026c181011e)) (q (w 0x15c4008817101e2 0x63411440138026 0x18442c86c4811f 0x130426d81768167) (w 0x1adc3af81c7015e 0x4dc219810d0166 0x6942e740b383de 0xfbc00986290166))) (q (q (w 0x144401e8094817f 0x3bc051831f0116 0x15c493819b102e 0x8bc08686b70d8a) (w 0xf2045c0130866 0x171409c802f0362 0x219c04581ef026e 0x6941f780130866)) (q (w 0x1814047402f817e 0x182c00981a50b86 0xfb2017c001005e 0x33c0ab8107063a) (w 0x2b41b6801300c2 0xbc47f82970ae2 0x13ec3314013879e 0x52c048402f8372))))) (q (q (q (q (w 0x740ec816a8117 0x2563cb809182be 0x22e089880d0115 0x203404583310019) (w 0x10f442740bf81ce 0x98c25440ef8882 0x81c46340f18946 0x426473824902ce)) (q (w 0x50e0ff879d0401 0x1b4038825f0105 0x1b0c2af40838016 0x23c4089803a8297) (w 0xee03b82bf009e 0x9744048049008d 0x12c02184af0016 0xec38e81630182))) (q (q (w 0xbec18f829b0a96 0x109400e84bb0a22 0x84c2f286250c2a 0x28c1e7815f04c2) (w 0x7bc30f86a70432 0x18c41c38389021a 0x18ac08f403b8c66 0x10e0f788090266)) (q (w 0x90c27585d902a1 0x740518043048e 0x189413082130432 0x38408686310bca) (w 0x364024818f0322 0xec23183cf0d8e 0x18c4145800b0c66 0x10e312808e8077)))) (q (q (q (w 0x152a01dc6310076 0x1a8c199832d03ae 0xec304836d0806 0x5fc08d8066808f) (w 0x11c30f835f077a 0x2c01d860906da 0x45c00281788077 0x23d4175400581b6)) (q (w 0x154c2c98333001a 0x12608587e6808f 0x196a025c00b04e5 0x19e33188450466) (w 0x30614d82a10389 0x40206cc10b0295 0x2f406b86bb01be 0x178a06dc00b022a))) (q (q (w 0x9cc07f827500ea 0x25203ac00b022a 0xe242f2862507ae 0x1d9c0488510812b) (w 0x1b403280b48123 0x2d600581150efa 0x35c35d809301c5 0x24e00581150152)) (q (w 0x2fc2f1870103a1 0x1f4031818b00d6 0x2d438e8093002e 0x454048810b0abe) (w 0x182400585e50c4a 0xec2e68385012a 0x182431883870712 0xcdc039801a80c7))))))) (q (q (q (q (q (q (w 0x157a00dc00b022a 0x272039c01b01b2 0x5343be823b01be 0x244085868f0abe) (w 0x1794312807f0c3e 0x2ac0728615022a 0x3f430f407f8016 0x185403f801705b2)) (q (w 0x17341c48387012a 0x2203fc3850076 0x8f4097803302e6 0x1dc14980e90476) (w 0x2600581150156 0x1c040048073002d 0x18c4031809500fe 0xe14304803b0b9a))) (q (q (w 0x2f406b809e8013 0x23c2004c0090152 0x18ca019c04f00d6 0xec2e68009034a) (w 0x2601d85cd002a 0xc3a01dc00b0289 0x41438e806d00ca 0x13e06e81150102)) (q (w 0x2d438e8093002d 0xe6c1c9800c80c7 0x25c036c06300d7 0x42c2af80710ee6) (w 0x94430485e502ca 0x94413a85e3022a 0x8cc2758225022a 0x198c115861f1072)))) (q (q (q (w 0x189431881a50c66 0x23c406840738016 0xe4c03e806280ef 0x1c04027800d03a2) (w 0x6c031404f822a 0x13e027801b8736 0x18e3ba80f900d9 0x157a036c07300ee)) (q (w 0x1824036810b00c6 0x8cc275406380e6 0xc943cb406d8456 0x57c25d83df07c6) (w 0x1ce2f286250012 0x152a03bc1a50c66 0x178c05c80710ee6 0x157c00d804f01be))) (q (q (w 0x29405180770216 0x94430480630142 0x18c200dc00b022a 0x1dca027c0090cd6) (w 0x194006871d0106 0x1a9c089808b000e 0x157c1ce831d01ce 0x2408783df07c6)) (q (w 0x18c417380a1021a 0x1734004804f0c66 0x126a00dc01b0c12 0x69431984870012) (w 0x178c099817a809f 0xbe40f782710402 0x111c00581ed022a 0x18cc2438009092e))))) (q (q (q (q (w 0x157c0278225034a 0x6c31886c50216 0x182446485cd0c12 0x294039404f8036) (w 0x17340d286330146 0x185409c802a80c7 0x18c06186310c4a 0x18e30480a3014a)) (q (w 0x13c03180430c61 0x2c326401b8036 0x13e005823a8087 0x48a031c00b01fd) (w 0x5400d400b8016 0x199431940658b9a 0x241b68397008e 0x18c4032822f0036))) (q (q (w 0x6e0cf80248013 0x158a021c2510085 0xe9410e40479156 0x19600485fb0c3e) (w 0x1c6167832d112d 0x243f5839d0439 0xf0408d854a80e7 0xe5c03880730666)) (q (w 0x173403286090c3e 0xf043eb40658c66 0x1a72039c8f10066 0x28430480cf000e) (w 0xcc23580cd0fc2 0x1a9c391854b009e 0x17ec3608251022a 0x19412d87e50012)))) (q (q (q (w 0xc1a019c5cd0c3e 0x1961d2867d01c2 0xe9403280a50af1 0xb8c31940658806) (w 0x242fd85e500ca 0x332032c0330b9a 0x1d2039c39700e6 0x152a03ac0e104a2)) (q (w 0x1c409687d700f2 0x69c0754071872e 0xf04199806308ee 0x12c1cb807500e2) (w 0x1cc07082510142 0x19430486510076 0x17ec05b85cd0066 0xc440740338012))) (q (q (w 0x1b7c1178219016e 0x189400485fb021a 0x182431880330bca 0x161cb80048063) (w 0x18c401882550c66 0x22e42fd40658066 0x212a004c0330012 0x192038c339022e)) (q (w 0x18cc1e18071116a 0x2601880330012 0xfdc1fc85130429 0x216c2438389070e) (w 0x19dc1f781ef0cca 0xce02980d48063 0x137c0c1815d0e65 0x2bc27c84b9046e)))))) (q (q (q (q (q (w 0x6641f781bd048a 0xe62f0803880a7 0x121c115812100da 0x8042ba819900a6) (w 0x1961f781ef007e 0xe61f7803909d5 0x3cc0ff407182be 0x34c2ec84d080e7)) (q (w 0x93411083a10c92 0x841f7848f0f96 0x7bc0ff80a30cee 0x121441383428043) (w 0x1d60a084d70256 0x1de3e3839d1215 0x1e61508055057d 0xf841c6831f00dd))) (q (q (w 0x149c2a1879707be 0x57c04d88fd0bb2 0x18421986c50d6e 0x240f7813704fa) (w 0x434146801a80df 0x2ec492835b07ae 0x28c0d984e3005a 0x2dc3fc820f014a)) (q (w 0x42200dc1ef01aa 0xe203ec8af015e 0x1fe331803f0466 0x95a040c84502f9) (w 0x1acc106802b02a6 0x4dc04080a30186 0xe2c38b402b83de 0xaa040c2c70596)))) (q (q (q (w 0xc9c15d402b91ce 0x135401ac0350222 0x67c29d81ba8107 0x19f4058814f11fa) (w 0x344085860a8117 0x1aec00b409180ba 0x464029806b0032 0x15842fe877501f2)) (q (w 0x6e401f82250122 0x6613081ef0cc6 0xfe085832900ed 0x17f4418826700ed) (w 0x14e02e80870c16 0x3400b83c701b5 0x4640358007016a 0x15842fe877501f2))) (q (q (w 0x188400c80a100a6 0x173c07b860a800f 0x540934007800e 0x1a8c1de80ec801b) (w 0x1c2fe800d00be 0x66073811e800f 0x14e31180130be9 0x2403bc0130c69)) (q (w 0x1dc2fe40878bfa 0x18a4003808680ef 0x1c2df8008800f 0x2460318274800f) (w 0x192c12082510086 0xcc45c87f90b9e 0x10e003862101c2 0x24e23180e104dd))))) (q (q (q (q (w 0x1c02186350c42 0x30c1028868800f 0x6e403780b311da 0x1ec09c862904fa) (w 0x1c030800911de 0x173a021c60b0c2e 0x7bc09b807d002a 0x9f42fe80430c52)) (q (w 0x2403b8009000e 0x1be16185788087 0x22e4025c04b0b9d 0x1ee021800705f2) (w 0x9f417c80b30095 0x1e00380090c52 0x182c23187290ff1 0x188403d8635000e))) (q (q (w 0xe8418440078086 0x205c3a8834f08be 0xf6c03a4043890e 0x19dc33280a50146) (w 0x7840f784870cc6 0xdec16482588097 0x28c03f40758a26 0x4a424280750006)) (q (w 0x12c115806d0312 0x7bc02d853d0086 0xe243812103c2 0x14f429f804502d5) (w 0x4840f0804302be 0x1940184043890e 0x2421680af0186 0x1e5410d834e8063)))) (q (q (q (w 0x3240208103057e 0x13c403f80390a86 0x1924359824d049e 0xc602180310586) (w 0x7840908003085a 0x121c30d86030112 0xa025c3ef0012 0x2d42ad40038c22)) (q (w 0xb6406d80490a0a 0x1c9c1c2839d03f6 0x219c38b87110e82 0xc4004842d0bee) (w 0x2340f08003085a 0xfbc24380090242 0xdcc11a40038096 0x67c12687cb0892))) (q (q (w 0x7403840318aba 0x10b432e807e8093 0xdcc1a7404b8012 0xfd410d8691059a) (w 0x121408182bf057a 0xe403a86b30082 0x12c05280a30186 0x134c024811100ba)) (q (w 0x139c0c484eb0a86 0x1804216803109e2 0xfbc04681e103de 0xc30284870242) (w 0xfda001c0070012 0x2d400b40318a1a 0x9f40158042802f 0x24219806102c2)))))))) (q (q (q (q (q (q (w 0xf5c1ea89268073 0x17dc38b8741073a 0x1c00484330072 0xf430040398006) (w 0x1b1402b80cf0146 0x9f401c86050056 0x10cc003806102c2 0x17a001c0090006)) (q (w 0x82c2e0402b802a 0x1c046802b0073 0xd2001c3ef0006 0xeac43b84d500aa) (w 0x93c2608925005a 0x28c47286b300de 0x1fe40908605014a 0xcc06a81e1016e))) (q (q (w 0xfbc0018007090e 0x93c04188768057 0x1a0a019c1e1090e 0xcc433871104a2) (w 0xeac02a8925020e 0x1bc12084e3005a 0x29405188e50d66 0x35405b87f90242)) (q (w 0xfbc01583d3090e 0x1812015c003000e 0x9f4045843d103e 0x149c040402d8012) (w 0x2c4045867d11fa 0xb41e9800904fa 0x22e400180070056 0x1aec00b40038006)))) (q (q (q (w 0x158c07c877500d6 0x5e128870b0bfe 0xae2e880130b81 0x47a016c05d007d) (w 0x5c027806301ea 0x9c08a8581005a 0xa412880e10026 0x183200bc0090056)) (q (w 0x4c0158017002a 0xac01d80090052 0x5e004800300a6 0x219c12182470091) (w 0x217c2c481930b3a 0xb6086822f04c2 0xb42f880130c19 0xce402340338012))) (q (q (w 0xef437586a3015a 0x14c01981d30bfe 0x219c04740338012 0x1c00b803304c2) (w 0x17b400d40178006 0x24413b40338c5a 0x183408e87f90482 0x174407082510066)) (q (w 0x6c30140338c46 0x1c049861b0bba 0x2a00dc0170006 0x171c3ea825104b6) (w 0xcc00d81d30786 0x2e00b8003000e 0x1774301810d006d 0x6e1308867045e))))) (q (q (q (q (w 0x6c049802d0c19 0x2c00b8003000e 0x188c1e180048037 0x53400c8562800b) (w 0x2dc35982131156 0x2c13080170006 0x6c00280e1004e 0x6c00281d30006)) (q (w 0x61427f40058006 0x19f43fc8045030e 0x2413e80b10116 0x1c0028003002e) (w 0x984433808a8007 0x5c002827d0006 0x8e2001c009000e 0x161f7802f02d6))) (q (q (w 0xb343cb814907bd 0x1405188fd0976 0x49400e87b90396 0x7bc1f882f307de) (w 0x1f6a002c0090852 0x19742f585db05ae 0x7bc017814303fe 0x212433b400787de)) (q (w 0x192412687bf027a 0x1c05280a30186 0x4941f8800505e6 0xfbc00481ef0852) (w 0x18a430580030c2e 0x2403b85cf001a 0x1e1158020800b 0x262005c1ef0dad)))) (q (q (q (w 0xfc41fd84850682 0x2c16181c102de 0x4940f084870502 0x3600481ef0852) (w 0xc941ed80850d21 0x31c01185750582 0x2c0b5800d0bb2 0x7bc214812509d6)) (q (w 0x1c243828103c2 0x23f428b40078012 0xf5c10480cb0146 0x21bc37d8769081a) (w 0x10f421f87170e82 0xa0421480070596 0x522003c009090e 0x111434887a9080a))) (q (q (w 0xa6c193850f010a 0x8c2ba82bd0582 0x5ac2ec80c70222 0x13bc275800d09aa) (w 0x7bc2148125108a 0x24243828103c2 0xba422c8378801b 0x15740cf86a1014e)) (q (w 0x36006800b0456 0x78414080070c0a 0x2421481ef024a 0xc40264017890e) (w 0x15b42ae819f070e 0x5c001401983e2 0x5401c4017800a 0x1c0064017802e)))))) (q (q (q (q (q (w 0x10a40f7812503c2 0x5c2e485bd0012 0x1e92003c0050006 0xc941ed8067089e) (w 0x15d429d87b70582 0x13c400e802300b2 0x7bc42284290f7e 0x2433181b90332)) (q (w 0x6dc3798618801b 0x3ec057800d02b2 0x7bc31685ed0852 0x6e40cc80290026) (w 0x1832006c0090cc6 0xac11f800d0022 0x3600480290026 0x3042278387092d))) (q (q (w 0x104437988170a6e 0x6dc06185d90c26 0x10a43df81c102b2 0x7bc05180a50012) (w 0x1edc03c84dc8023 0x67c1748019063e 0x44115856d0aba 0x7bc05180090852)) (q (w 0xb34180801e8023 0x30447e840b0a16 0x12241c4813d05e6 0xa3440c867708f2) (w 0x2421480110466 0x54306801183de 0x4c2f6862d001a 0x14003802b0052)))) (q (q (q (w 0x3c2002c0090006 0xa6c204832b04f2 0xc5c01182c1057a 0x1efc28d851f02d6) (w 0x89c440813f09d6 0x19fc1f785eb0332 0x49412481b90cc6 0x1dc4077842903de)) (q (w 0x1e00180050012 0x1f4c10388c700e5 0x2940f781250492 0x2407784290146) (w 0x1e0018005000e 0xa04003400d8bd2 0x1a2003c00d090e 0x21a006c1ef0f76))) (q (q (w 0x4c3164017800e 0x86400b40198bee 0x4c2f64017800a 0x64008401b8ba6) (w 0x1d12008c0090036 0x23f4293838b05c2 0xa3440c815b0912 0x30c064800b0d66)) (q (w 0x1eec007813b0486 0x294004842903de 0x5c04380110146 0x1400380190036) (w 0x22002c0090006 0x1cec098400785ee 0x18ec368821f067a 0x2dc3fc8051096e))))) (q (q (q (w 0x24396829d0852 0xc00287cd000e 0x55448080c4800b 0x51c42940078012) (w 0x9f4003400b826a 0x92003c0090852 0x243a6816d04fe 0x211400c800b00c2)) (q (w 0x24003842900ee 0x7bc09b800c801f 0x1c00c800f03b6 0xc21480cd0016) (w 0x14030800904fa 0x73c148875a8017 0x9fc27985070136 0x5a40b682450186))) (q (q (w 0x2413e84290f9e 0x5430680a500c2 0x64014802b0026 0x21a006c009000e) (w 0x340048019011e 0x21e40fe400d800e 0xcbc4298195010e 0x2c003800d026a)) (q (w 0x18400480030852 0xc00286c1000a 0x2 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  intro h12 h15 h27 h28 h36 h44 h58 h59 h64 h76 h78 h79 h91 h100 h106 h120 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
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
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2508842 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2567 u58 58) u178 178),(R Z4133 u114 114)⟩,⟨(R u79 Z335 79),(R u37 (R u1 Z1677 1) 37),(R u57 Z2927 57),(R u79 Z335 79)⟩,⟨(R u79 Z773 79),(R u37 Z1961 37),Z3609,(R u79 Z773 79)⟩,⟨(R u21 Z1046 21),(R u101 Z2304 101),Z4008,(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z43 1),(R Z1470 u157 157),Z2647,(R Z4152 u126 126)⟩,⟨Z459,(R u36 Z1775 36),Z3231,Z459⟩,⟨(R u78 Z818 78),(R u36 Z2018 36),Z3703,(R u78 Z818 78)⟩,⟨(R u85 Z1107 85),Z2385,(R Z4032 u126 126),(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1553,(R u37 (R u21 Z2720 21) 37),(R u1 Z104 1)⟩,⟨(R (R Z562 u76 76) u91 91),(R (R (R u36 Z1844 36) u44 44) u164 164),Z3325,(R (R Z562 u76 76) u91 91)⟩,⟨Z906,(R u57 Z2083 57),Z3823,Z906⟩,⟨Z1180,(R u79 Z2417 79),Z4069,Z1180⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1606,(R Z2830 u56 56),(R u36 (R u12 Z161 12) 36)⟩,⟨(R u78 Z718 78),(R u37 Z1907 37),Z3501,(R u78 Z718 78)⟩,⟨Z969,Z2205,(R Z3916 u126 126),Z969⟩,⟨Z1222,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4092,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u27 Z1358 27),Z2613,(R Z4138 u124 124)⟩,⟨Z400,Z1712,(R u57 Z3111 57),Z400⟩,⟨(R u12 Z794 12),(R u101 Z1985 101),Z3635,(R u12 Z794 12)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2343,Z4015,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z65 65),Z1504,(R u36 Z2655 36),(R Z4158 u126 126)⟩,⟨(R u106 (R u78 Z492 78) 106),Z1809,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u106 (R u78 Z492 78) 106)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z2029 36),Z3752,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1128,Z2394,(R Z4037 u90 90),Z1128⟩⟩,⟨⟨(R u65 Z129 65),(R u27 Z1560 27),Z2770,(R u65 Z129 65)⟩,⟨(R u12 Z576 12),(R u37 Z1879 37),Z3412,(R u12 Z576 12)⟩,⟨(R (R Z933 u90 90) u114 114),(R u122 (R u106 Z2157 106) 122),Z3868,(R (R Z933 u90 90) u114 114)⟩,⟨Z1196,(R u79 Z2424 79),Z4073,Z1196⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2840 120),(R (R Z192 u76 76) u100 100)⟩,⟨(R u78 Z722 78),(R u37 Z1913 37),Z3519,(R u78 Z722 78)⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R Z2220 u105 105) u123 123),(R Z3983 u90 90),(R (R Z1011 u28 28) u148 148)⟩,⟨(R u120 Z1226 120),(R Z2484 u128 128),(R Z4099 u126 126),(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R Z2619 u59 59) u179 179),(R Z4142 u114 114)⟩,⟨Z404,(R Z1737 u42 42),Z3166,Z404⟩,⟨(R (R Z801 u14 14) u15 15),(R u101 Z1995 101),Z3665,(R (R Z801 u14 14) u15 15)⟩,⟨Z1076,(R u78 Z2359 78),Z4020,Z1076⟩⟩,⟨⟨(R u65 Z71 65),Z1515,(R u36 Z2663 36),(R (R Z4165 u124 124) u126 126)⟩,⟨(R u12 Z516 12),(R u36 Z1819 36),(R (R Z3261 u125 125) u128 128),(R u12 Z516 12)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u120 Z2047 120),Z3765,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1133 21),(R Z2408 u15 15),(R Z4043 u90 90),(R u21 Z1133 21)⟩⟩,⟨⟨(R u12 Z146 12),(R Z1577 u15 15),(R Z2777 u56 56),(R u12 Z146 12)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u101 Z1891 101),Z3445,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨Z943,(R u106 (R Z2165 u105 105) 106),Z3903,Z943⟩,⟨(R Z1208 u56 56),(R u79 Z2428 79),Z4078,(R Z1208 u56 56)⟩⟩,⟨⟨(R u78 Z287 78),Z1653,(R u120 Z2908 120),(R u78 Z287 78)⟩,⟨(R u79 Z756 79),(R u101 Z1936 101),Z3525,(R u79 Z756 79)⟩,⟨Z1018,Z2276,Z3991,Z1018⟩,⟨(R u57 Z1242 57),(R u57 Z2490 57),Z4124,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1449 21),(R Z2643 u113 113),(R Z4147 u114 114)⟩,⟨(R u1 Z414 1),(R u36 Z1770 36),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u1 Z414 1)⟩,⟨(R u79 Z811 79),(R u101 Z2000 101),Z3689,(R u79 Z811 79)⟩,⟨(R u21 Z1081 21),(R u78 Z2370 78),(R Z4026 u114 114),(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1525 u14 14),Z2700,(R u1 Z91 1)⟩,⟨(R u27 Z528 27),(R (R (R u36 Z1839 36) u44 44) u164 164),Z3319,(R u27 Z528 27)⟩,⟨Z898,(R u120 Z2057 120),Z3816,Z898⟩,⟨(R u21 Z1143 21),Z2413,(R (R Z4048 u90 90) u126 126),(R u21 Z1143 21)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1588,Z2823,(R u36 (R u12 Z156 12) 36)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1901 101),Z3489,(R u79 (R u78 Z647 78) 79)⟩,⟨(R u27 Z954 27),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3909,(R u27 Z954 27)⟩,⟨(R u120 Z1217 120),Z2444,Z4086,(R u120 Z1217 120)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1658 u128 128),(R u57 Z2923 57),(R Z296 u69 69)⟩,⟨(R u79 Z765 79),Z1957,Z3598,(R u79 Z765 79)⟩,⟨Z1036,(R u37 Z2285 37),Z4000,Z1036⟩,⟨Z1293,Z2560,Z4128,Z1293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2594,Z4134⟩,⟨(R u79 Z343 79),(R u37 (R u1 Z1678 1) 37),(R u57 Z2928 57),(R u79 Z343 79)⟩,⟨(R u79 Z774 79),(R u37 Z1969 37),Z3610,(R u79 Z774 79)⟩,⟨(R u21 Z1050 21),(R (R Z2325 u105 105) u125 125),(R Z4011 u124 124),(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1481 85),Z2649,Z4153⟩,⟨(R u12 Z462 12),Z1782,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u12 Z462 12)⟩,⟨(R u78 Z819 78),Z2020,Z3706,(R u78 Z819 78)⟩,⟨(R u85 Z1108 85),Z2387,Z4033,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u27 Z1554 27),(R u101 (R u85 Z2736 85) 101),(R u65 Z118 65)⟩,⟨(R u12 Z566 12),(R u37 Z1873 37),Z3327,(R u12 Z566 12)⟩,⟨Z921,(R Z2086 u42 42),Z3825,Z921⟩,⟨Z1182,(R u79 Z2418 79),Z4070,Z1182⟩⟩,⟨⟨Z173,Z1609,(R u120 Z2837 120),Z173⟩,⟨(R u78 Z719 78),(R u37 Z1908 37),Z3505,(R u78 Z719 78)⟩,⟨Z972,(R (R Z2217 u105 105) u123 123),Z3917,Z972⟩,⟨(R u120 Z1223 120),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4093,(R u120 Z1223 120)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R Z2615 u59 59) u179 179),(R Z4139 u126 126)⟩,⟨Z401,(R u36 Z1724 36),(R u57 Z3112 57),Z401⟩,⟨(R u12 Z795 12),(R u101 Z1986 101),Z3641,(R u12 Z795 12)⟩,⟨(R u85 Z1062 85),(R (R Z2351 u14 14) u42 42),Z4016,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z67 65),Z1507,Z2656,(R Z4159 u126 126)⟩,⟨(R u106 (R u78 Z503 78) 106),Z1811,(R (R (R Z3258 u123 123) u125 125) u128 128),(R u106 (R u78 Z503 78) 106)⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z2035 u56 56),Z3753,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1129,Z2399,(R Z4040 u90 90),Z1129⟩⟩,⟨⟨(R u65 Z130 65),Z1562,Z2771,(R u65 Z130 65)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u37 Z1885 37),Z3415,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R (R Z934 u90 90) u114 114),(R u106 Z2158 106),Z3899,(R (R Z934 u90 90) u114 114)⟩,⟨Z1199,Z2425,Z4074,Z1199⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2841 120),(R (R Z193 u76 76) u100 100)⟩,⟨(R u78 Z723 78),(R u101 Z1932 101),Z3521,(R u78 Z723 78)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R Z2222 u105 105) u123 123),(R Z3984 u90 90),(R (R Z1013 u28 28) u148 148)⟩,⟨(R u120 Z1227 120),(R Z2485 u128 128),(R Z4100 u126 126),(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z1443 u76 76) u90 90) u91 91) u124 124),Z2639,(R Z4143 u114 114)⟩,⟨Z405,(R u106 Z1756 106),Z3168,Z405⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1996 101),Z3666,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u21 Z1077 21),(R u106 (R u78 Z2362 78) 106),Z4021,(R u21 Z1077 21)⟩⟩,⟨⟨Z87,Z1518,(R u36 Z2667 36),(R Z4166 u124 124)⟩,⟨(R u27 (R u12 Z520 12) 27),(R u36 Z1822 36),(R (R Z3263 u123 123) u125 125),(R u27 (R u12 Z520 12) 27)⟩,⟨Z883,(R u120 Z2051 120),Z3769,Z883⟩,⟨(R u21 Z1140 21),Z2409,(R Z4044 u90 90),(R u21 Z1140 21)⟩⟩,⟨⟨(R u12 Z149 12),(R u79 Z1582 79),(R u120 Z2795 120),(R u12 Z149 12)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 Z1892 101),Z3470,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u27 Z944 27),Z2170,Z3904,(R u27 Z944 27)⟩,⟨Z1214,Z2435,Z4083,Z1214⟩⟩,⟨⟨(R u78 Z288 78),(R Z1655 u128 128),(R (R u120 Z2909 120) u128 128),(R u78 Z288 78)⟩,⟨(R u79 Z759 79),(R u101 Z1937 101),Z3545,(R u79 Z759 79)⟩,⟨Z1029,(R u37 Z2278 37),Z3992,Z1029⟩,⟨(R u57 Z1245 57),Z2511,(R Z4125 u114 114),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1452 21),(R (R Z2644 u113 113) u123 123),Z4148⟩,⟨(R u1 Z421 1),(R u36 Z1771 36),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u1 Z421 1)⟩,⟨(R u79 Z812 79),Z2009,Z3694,(R u79 Z812 79)⟩,⟨(R u21 Z1083 21),(R u106 (R u78 Z2373 78) 106),Z4028,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u78 Z1529 78),(R u37 (R u21 Z2710 21) 37),(R u1 Z92 1)⟩,⟨(R u27 Z532 27),(R (R (R u36 Z1840 36) u44 44) u164 164),Z3321,(R u27 Z532 27)⟩,⟨Z899,(R Z2059 u100 100),Z3817,Z899⟩,⟨(R u21 Z1144 21),Z2414,(R Z4049 u90 90),(R u21 Z1144 21)⟩⟩,⟨⟨(R u12 Z158 12),(R u79 Z1589 79),Z2824,(R u12 Z158 12)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 (R Z1904 u69 69) 101),Z3491,(R u79 (R u78 Z648 78) 79)⟩,⟨(R u27 Z956 27),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3912,(R u27 Z956 27)⟩,⟨(R u120 Z1218 120),Z2450,(R Z4088 u114 114),(R u120 Z1218 120)⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z1659,(R u57 Z2924 57),(R (R Z322 u5 5) u15 15)⟩,⟨(R u79 Z768 79),Z1958,Z3602,(R u79 Z768 79)⟩,⟨Z1037,(R u37 Z2287 37),(R Z4002 u114 114),Z1037⟩,⟨Z1305,(R (R Z2562 u58 58) u178 178),(R Z4130 u124 124),Z1305⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u27 Z1353 27),Z2606,Z4135⟩,⟨(R Z349 u69 69),(R u101 (R u65 Z1692 65) 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z349 u69 69)⟩,⟨(R u79 Z775 79),(R u37 Z1970 37),Z3613,(R u79 Z775 79)⟩,⟨(R u21 Z1052 21),Z2329,(R Z4012 u124 124),(R u21 Z1052 21)⟩⟩,⟨⟨(R u1 Z45 1),Z1500,(R u36 Z2650 36),(R Z4156 u124 124)⟩,⟨(R u12 Z473 12),Z1785,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u12 Z473 12)⟩,⟨Z823,(R u36 Z2022 36),Z3742,Z823⟩,⟨(R u85 Z1109 85),Z2388,(R Z4035 u90 90),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z125 65),Z1557,(R u101 (R u85 Z2742 85) 101),(R u65 Z125 65)⟩,⟨(R u12 Z567 12),(R u37 Z1875 37),Z3328,(R u12 Z567 12)⟩,⟨(R (R Z931 u90 90) u114 114),(R u122 (R u106 Z2155 106) 122),Z3854,(R (R Z931 u90 90) u114 114)⟩,⟨Z1187,Z2420,(R Z4071 u114 114),Z1187⟩⟩,⟨⟨Z179,Z1614,(R u120 Z2838 120),Z179⟩,⟨(R u78 Z720 78),(R u37 Z1910 37),Z3506,(R u78 Z720 78)⟩,⟨Z989,(R Z2218 u105 105),Z3981,Z989⟩,⟨(R u120 Z1224 120),(R Z2482 u128 128),(R Z4097 u124 124),(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R Z2616 u59 59) u179 179),Z4140⟩,⟨Z402,(R u36 Z1725 36),(R u57 Z3117 57),Z402⟩,⟨(R u12 Z796 12),(R u101 Z1987 101),Z3661,(R u12 Z796 12)⟩,⟨(R u85 Z1065 85),(R (R Z2354 u14 14) u42 42),(R Z4017 u90 90),(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z68 65),Z1511,(R u36 Z2661 36),Z4160⟩,⟨Z512,(R Z1813 u100 100),(R (R (R Z3259 u123 123) u125 125) u128 128),Z512⟩,⟨(R u21 (R u1 Z849 1) 21),(R u120 Z2045 120),Z3755,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1130 21),(R Z2404 u15 15),(R Z4041 u90 90),(R u21 Z1130 21)⟩⟩,⟨⟨Z139,(R u27 Z1566 27),Z2773,Z139⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u37 (R Z1888 u5 5) 37),Z3418,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z936,(R u122 (R u106 Z2159 106) 122),Z3900,Z936⟩,⟨(R Z1205 u56 56),(R u79 Z2426 79),(R Z4076 u124 124),(R Z1205 u56 56)⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2849,(R u78 Z284 78)⟩,⟨(R u79 Z752 79),(R u101 Z1933 101),Z3522,(R u79 Z752 79)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u106 Z2250 106),Z3987,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u120 Z1228 120),(R Z2486 u128 128),Z4101,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z1444 u76 76) u90 90) u91 91) u124 124),(R (R Z2641 u113 113) u123 123),(R (R Z4145 u114 114) u124 124)⟩,⟨Z406,(R (R Z1761 u100 100) u114 114),Z3178,Z406⟩,⟨(R u79 (R u78 Z806 78) 79),(R u101 Z1997 101),Z3668,(R u79 (R u78 Z806 78) 79)⟩,⟨(R u21 Z1078 21),(R u106 Z2366 106),Z4024,(R u21 Z1078 21)⟩⟩,⟨⟨Z88,(R Z1521 u14 14),(R u120 Z2680 120),(R Z4167 u126 126)⟩,⟨(R u12 Z521 12),(R u36 Z1825 36),Z3317,(R u12 Z521 12)⟩,⟨Z894,Z2052,Z3810,Z894⟩,⟨(R u21 Z1141 21),Z2411,(R Z4045 u90 90),(R u21 Z1141 21)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1583,(R (R Z2804 u114 114) u126 126),(R u36 (R u12 Z150 12) 36)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 Z1895 101),Z3473,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R u27 Z945 27),Z2181,Z3905,(R u27 Z945 27)⟩,⟨(R u120 Z1215 120),Z2437,Z4084,(R u120 Z1215 120)⟩⟩,⟨⟨(R u78 Z290 78),(R Z1656 u128 128),(R (R u120 Z2910 120) u128 128),(R u78 Z290 78)⟩,⟨(R u79 Z761 79),(R u101 Z1938 101),Z3546,(R u79 Z761 79)⟩,⟨Z1031,(R u37 Z2281 37),Z3997,Z1031⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2547,Z4126,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1456 21),(R Z2645 u123 123),Z4149⟩,⟨(R Z429 u137 137),(R u36 Z1773 36),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z429 u137 137)⟩,⟨(R u79 Z813 79),Z2011,Z3697,(R u79 Z813 79)⟩,⟨(R u21 Z1085 21),Z2382,Z4029,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u78 Z1540 78),(R u37 (R u21 Z2716 21) 37),(R u1 Z102 1)⟩,⟨(R u79 Z551 79),(R (R (R u36 Z1842 36) u44 44) u164 164),Z3322,(R u79 Z551 79)⟩,⟨Z901,(R u57 Z2076 57),Z3820,Z901⟩,⟨(R Z1154 u151 151),(R u79 Z2415 79),Z4065,(R Z1154 u151 151)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u79 Z1595 79),(R Z2827 u56 56),(R u36 (R u12 Z159 12) 36)⟩,⟨(R u78 Z705 78),Z1905,Z3495,(R u78 Z705 78)⟩,⟨Z959,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3913,Z959⟩,⟨Z1220,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4089,Z1220⟩⟩,⟨⟨(R u79 Z331 79),(R u37 (R u1 Z1666 1) 37),(R u57 Z2925 57),(R u79 Z331 79)⟩,⟨(R u79 Z771 79),(R u37 Z1959 37),Z3604,(R u79 Z771 79)⟩,⟨Z1038,(R u37 Z2290 37),Z4004,Z1038⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2563 u58 58) u178 178),(R Z4131 u126 126),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u27 Z1355 27),Z2610,Z4136⟩,⟨Z353,(R u101 (R u65 Z1698 65) 101),(R u57 Z3106 57),Z353⟩,⟨Z777,(R u37 Z1972 37),Z3632,Z777⟩,⟨(R u21 Z1057 21),Z2332,(R Z4014 u126 126),(R u21 Z1057 21)⟩⟩,⟨⟨(R u65 Z64 65),Z1501,Z2651,(R Z4157 u124 124)⟩,⟨(R (R Z484 u14 14) u42 42),Z1808,(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R Z484 u14 14) u42 42)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z2024 36),Z3749,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1112 85),Z2390,(R Z4036 u90 90),(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u27 Z1558 27),Z2753,(R u65 Z127 65)⟩,⟨(R u12 Z570 12),(R u37 Z1876 37),Z3385,(R u12 Z570 12)⟩,⟨(R Z932 u114 114),(R u106 Z2156 106),Z3866,(R Z932 u114 114)⟩,⟨Z1193,(R u79 Z2421 79),Z4072,Z1193⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2839 120),(R (R Z191 u76 76) u100 100)⟩,⟨(R u78 Z721 78),(R u37 Z1911 37),Z3517,(R u78 Z721 78)⟩,⟨Z990,(R (R Z2219 u105 105) u123 123),Z3982,Z990⟩,⟨Z1225,Z2483,(R Z4098 u124 124),Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R Z2618 u59 59) u179 179),(R Z4141 u114 114)⟩,⟨Z403,(R u36 Z1728 36),(R u57 Z3118 57),Z403⟩,⟨Z797,(R u101 Z1988 101),Z3663,Z797⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u106 Z2356 106),Z4019,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1513,Z2662,Z4161⟩,⟨(R u27 (R u12 Z515 12) 27),(R Z1814 u100 100),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u27 (R u12 Z515 12) 27)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2046,Z3756,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1131 21),(R Z2406 u15 15),(R (R Z4042 u90 90) u114 114),(R u21 Z1131 21)⟩⟩,⟨⟨Z141,(R u27 Z1571 27),(R Z2776 u56 56),Z141⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u101 Z1889 101),Z3443,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R u27 Z941 27),(R u122 (R u106 Z2160 106) 122),(R Z3901 u90 90),(R u27 Z941 27)⟩,⟨(R Z1206 u56 56),(R u79 Z2427 79),(R Z4077 u126 126),(R Z1206 u56 56)⟩⟩,⟨⟨Z286,Z1643,(R (R u120 Z2907 120) u128 128),Z286⟩,⟨(R u79 Z754 79),(R u101 Z1934 101),Z3524,(R u79 Z754 79)⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R (R Z2274 u76 76) u100 100) u124 124),Z3988,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z2487 u128 128),Z4102,(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1447,(R (R Z2642 u113 113) u123 123),(R (R Z4146 u114 114) u126 126)⟩,⟨(R u1 Z408 1),Z1765,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u1 Z408 1)⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 Z1999 101),Z3670,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u21 Z1080 21),(R u106 (R u78 Z2368 78) 106),Z4025,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1524 u14 14),(R (R (R Z2697 u100 100) u114 114) u124 124),(R u1 Z90 1)⟩,⟨(R u27 (R u12 Z522 12) 27),(R u36 Z1831 36),Z3318,(R u27 (R u12 Z522 12) 27)⟩,⟨Z897,(R u120 Z2053 120),Z3813,Z897⟩,⟨(R u21 Z1142 21),(R u79 Z2412 79),(R (R Z4047 u90 90) u124 124),(R u21 Z1142 21)⟩⟩,⟨⟨(R u12 Z155 12),(R u79 Z1587 79),Z2806,(R u12 Z155 12)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 Z1896 101),Z3488,(R u79 (R u78 Z645 78) 79)⟩,⟨Z946,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3908,Z946⟩,⟨Z1216,Z2439,Z4085,Z1216⟩⟩,⟨⟨(R u78 Z291 78),(R Z1657 u128 128),(R (R u120 Z2911 120) u128 128),(R u78 Z291 78)⟩,⟨(R u79 Z764 79),(R u101 Z1941 101),Z3547,(R u79 Z764 79)⟩,⟨Z1035,(R u37 Z2284 37),Z3998,Z1035⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2548,Z4127,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1461 21),(R (R Z2646 u113 113) u123 123),(R Z4151 u124 124)⟩,⟨(R (R Z455 u89 89) u105 105),(R u36 Z1774 36),Z3211,(R (R Z455 u89 89) u105 105)⟩,⟨(R u78 Z817 78),(R u36 Z2016 36),Z3701,(R u78 Z817 78)⟩,⟨(R u85 Z1103 85),Z2383,(R Z4031 u124 124),(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1548 u90 90) u126 126),(R u37 (R u21 Z2719 21) 37),(R u1 Z103 1)⟩,⟨(R u79 Z556 79),(R (R (R u36 Z1843 36) u44 44) u164 164),Z3323,(R u79 Z556 79)⟩,⟨Z903,(R u57 Z2080 57),Z3821,Z903⟩,⟨(R u85 Z1158 85),Z2416,Z4066,(R u85 Z1158 85)⟩⟩,⟨⟨(R u36 Z160 36),(R u79 Z1599 79),(R Z2829 u56 56),(R u36 Z160 36)⟩,⟨(R u78 Z706 78),(R u37 Z1906 37),Z3500,(R u78 Z706 78)⟩,⟨Z968,Z2203,(R Z3915 u124 124),Z968⟩,⟨(R u120 Z1221 120),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4090,(R u120 Z1221 120)⟩⟩,⟨⟨(R u79 Z334 79),(R u37 (R u1 Z1672 1) 37),(R u57 Z2926 57),(R u79 Z334 79)⟩,⟨(R u79 Z772 79),(R u37 Z1960 37),Z3608,(R u79 Z772 79)⟩,⟨Z1040,(R u37 Z2291 37),Z4007,Z1040⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2565 u58 58) u178 178),Z4132,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
