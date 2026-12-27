import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2695591 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 401449) (lf 6376054863) (lf 14227767363)) (node (lf 7674638256168252850316) (lf 851282596235411612) (lf 1958123) (lf 7674638256168252850316)) (node (lf 1677901832) (lf 15906480269) (lf 1153060609606910140) (lf 1677901832)) (node (lf 8412490009117514285188) (lf 999917328870719638) (lf 126454038577176) (lf 8412490009117514285188))) (node (node (lf 11074084997) (lf 3557179412) (lf 141302345490593) (lf 117661971955796)) (node (lf 46732801122323) (lf 97926681115943859833552900) (lf 909415) (lf 46732801122323)) (node (lf 10404369013426366930962) (lf 16040845519) (lf 3260675) (lf 10404369013426366930962)) (node (lf 26391030824968) (lf 14967087323) (lf 15771861020) (lf 26391030824968))) (node (node (lf 13355901063) (lf 12819161239) (lf 55531914428452) (lf 15033262176)) (node (lf 117110136283283) (lf 963883583311200390) (lf 67076786634802) (lf 117110136283283)) (node (lf 6308446230) (lf 6107619411) (lf 3342663) (lf 6308446230)) (node (lf 1925293) (lf 68725987057693) (lf 15302156388) (lf 1925293))) (node (node (lf 92919001325701) (lf 67074169126938) (lf 128108608413863) (lf 16913358972)) (node (lf 1677910023) (lf 1925327) (lf 1007707) (lf 1677910023)) (node (lf 1466531) (lf 990910679573217476) (lf 116557896908816) (lf 1466531)) (node (lf 15906218125) (lf 123709890863261) (lf 125355600674856) (lf 15906218125)))) (node (node (node (lf 1597573) (lf 97318457409704) (lf 123710025195735) (lf 15033172035)) (node (lf 1543675923) (lf 581699) (lf 8389501029) (lf 1543675923)) (node (lf 88520954929289) (lf 7449747535) (lf 8188182622) (lf 88520954929289)) (node (lf 56627600613383) (lf 136904298930391) (lf 138548666662936) (lf 56627600613383))) (node (node (lf 11074183301) (lf 101716973625493) (lf 9445746397716005191888) (lf 15772319828)) (node (lf 46730922074117) (lf 954875284410613892) (lf 131407143362735) (lf 46730922074117)) (node (lf 119859250954395) (lf 663629) (lf 3178773) (lf 119859250954395)) (node (lf 101716705222793) (lf 16846151899) (lf 11275624488) (lf 101716705222793))) (node (node (lf 2751537159) (lf 104465954029718) (lf 128108474179749) (lf 126459138850916)) (node (lf 99516071190661) (lf 4698177544) (lf 1859795) (lf 99516071190661)) (node (lf 123705863938193) (lf 14295916691) (lf 3293515) (lf 123705863938193)) (node (lf 1532067) (lf 68725718491165) (lf 1335403) (lf 1532067))) (node (node (lf 756688309476966532) (lf 12819325083) (lf 1071984270166769830) (lf 756688309476966532)) (node (lf 10268893331) (lf 1679437) (lf 16846119099) (lf 10268893331)) (node (lf 29139809902597) (lf 990910679573102740) (lf 138548129792016) (lf 29139809902597)) (node (lf 12819243183) (lf 139103053717661) (lf 16644374568) (lf 12819243183)))) (node (node (node (lf 1335443) (lf 3557187603) (lf 1843297) (lf 15435874371)) (node (lf 14161191059) (lf 1630403) (lf 8389500973) (lf 14161191059)) (node (lf 88520954912905) (lf 4058707078566841466894) (lf 141304224751841) (lf 88520954912905)) (node (lf 11342766215) (lf 123709622493337) (lf 98966515908636) (lf 11342766215))) (node (node (lf 2617434119) (lf 828761849185206420) (lf 9445746396616225063072) (lf 125358687682646)) (node (lf 46732801122309) (lf 6912925767) (lf 7382630448) (lf 46732801122309)) (node (lf 88521223397525) (lf 123709085573265) (lf 3309861) (lf 88521223397525)) (node (lf 8560118005452542083208) (lf 1810525) (lf 1597603) (lf 8560118005452542083208))) (node (node (lf 1677860873) (lf 16711622837) (lf 1044961022799544484) (lf 138553766936676)) (node (lf 117108525670533) (lf 745551) (lf 141303956185305) (lf 117108525670533)) (node (lf 123156108116112) (lf 8043744303020015894674) (lf 3318163) (lf 123156108116112)) (node (lf 7315267629) (lf 123709890978005) (lf 16912449571) (lf 7315267629))) (node (node (lf 918828892453707908) (lf 9224227824150620029082) (lf 136904835915945) (lf 918828892453707908)) (node (lf 14429659287) (lf 14027432133) (lf 8389607532) (lf 14429659287)) (node (lf 88255274414894044026257412) (lf 47834259308566) (lf 92369177608216) (lf 88255274414894044026257412)) (node (lf 16040452263) (lf 1826911) (lf 116560312827956) (lf 16040452263)))) (node (node (node (lf 2483200005) (lf 1532083) (lf 123710025212121) (lf 2031683)) (node (lf 7748434236364146507923) (lf 5704884293) (lf 130307497500845) (lf 7748434236364146507923)) (node (lf 7969822190145161576596) (lf 14027448463) (lf 3162371) (lf 7969822190145161576596)) (node (lf 8486285992611741450374) (lf 1117015867454554264) (lf 117658213859356) (lf 8486285992611741450374))) (node (node (lf 11208302727) (lf 12416606359) (lf 1876069) (lf 16644751446)) (node (lf 99516071190675) (lf 127008023109831) (lf 1007667) (lf 99516071190675)) (node (lf 121508719730829) (lf 1728595) (lf 3260715) (lf 121508719730829)) (node (lf 10994736881380318609442) (lf 68725718605853) (lf 14362632278) (lf 10994736881380318609442))) (node (node (lf 92918464454791) (lf 101716973658265) (lf 60480052543526) (lf 138553901154406)) (node (lf 7822122132367603810436) (lf 1794253) (lf 140754200232120) (lf 7822122132367603810436)) (node (lf 417827) (lf 50583239802900) (lf 3187075) (lf 417827)) (node (lf 12684992677) (lf 123709890928845) (lf 13087604776) (lf 12684992677))) (node (node (lf 97317584773257) (lf 103915996946589) (lf 893035) (lf 97317584773257)) (node (lf 1253401) (lf 14832738501) (lf 139105067180253) (lf 1253401)) (node (lf 125905424130181) (lf 999917878962176198) (lf 116558433779736) (lf 125905424130181)) (node (lf 1450033) (lf 6510338135) (lf 126455917625396) (lf 1450033))))) (node (node (node (node (lf 1106053) (lf 401425) (lf 6376054863) (lf 14228676692)) (node (lf 7674638256168252850312) (lf 1135011022429847708) (lf 1925347) (lf 7674638256168252850312)) (node (lf 1677885448) (lf 1695823) (lf 1153060609606779068) (lf 1677885448)) (node (lf 8412526040113556504708) (lf 123709622509781) (lf 10201423896) (lf 8412526040113556504708))) (node (node (lf 13221568645) (lf 3557064724) (lf 123709890961569) (lf 123159530176596)) (node (lf 15944596496389) (lf 125908377247941) (lf 7449927727) (lf 15944596496389)) (node (lf 102814874558611) (lf 16040714383) (lf 3293443) (lf 102814874558611)) (node (lf 101716168335497) (lf 14832853203) (lf 16644276252) (lf 101716168335497))) (node (node (lf 13356032135) (lf 104465954128038) (lf 59380406452260) (lf 15772418144)) (node (lf 86321931657349) (lf 1035941177349128326) (lf 2056419) (lf 86321931657349)) (node (lf 6308446222) (lf 5839151123) (lf 3162443) (lf 6308446222)) (node (lf 1433763) (lf 68725718556749) (lf 15435874339) (lf 1433763))) (node (node (lf 92919001391241) (lf 12819341499) (lf 1071984270166999238) (lf 16913465468)) (node (lf 5838675991) (lf 1794243) (lf 1007675) (lf 5838675991)) (node (lf 1859747) (lf 990910679573217428) (lf 123154966773776) (lf 1859747)) (node (lf 1433647) (lf 139103322218653) (lf 126455112319016) (lf 1433647)))) (node (node (node (lf 1204359) (lf 97318457409680) (lf 123710025162959) (lf 15033983072)) (node (lf 10134659219) (lf 680003) (lf 7315693645) (lf 10134659219)) (node (lf 101715631349911) (lf 5302181903) (lf 999534) (lf 101715631349911)) (node (lf 10846892702916925472774) (lf 123709622509721) (lf 10469269532) (lf 10846892702916925472774))) (node (node (lf 13221666949) (lf 103915996881045) (lf 8302034753247350751392) (lf 16644735060)) (node (lf 46732801155093) (lf 1026932878448541828) (lf 131407344681134) (lf 46732801155093)) (node (lf 119859250946194) (lf 794705) (lf 3277077) (lf 119859250946194)) (node (lf 6789194545579406164104) (lf 14698569883) (lf 12080021539) (lf 6789194545579406164104))) (node (node (lf 22541666164741) (lf 104465551376534) (lf 130307497435301) (lf 15301697636)) (node (lf 117108257235077) (lf 5369282568) (lf 1859763) (lf 117108257235077)) (node (lf 123705863905425) (lf 14698602707) (lf 3342667) (lf 123705863905425)) (node (lf 1925307) (lf 105180088500219139439820828) (lf 1925283) (lf 1925307))) (node (node (lf 86321394720901) (lf 16845889723) (lf 1071983720075411622) (lf 86321394720901)) (node (lf 118207768879251) (lf 6241787981) (lf 1135045110511911098) (lf 118207768879251)) (node (lf 55528894308389) (lf 1761367) (lf 85772107743256) (lf 55528894308389)) (node (lf 11879702671) (lf 139103053652125) (lf 138549740404776) (lf 11879702671)))) (node (node (node (lf 1597587) (lf 1482931) (lf 6510329948) (lf 15436636262)) (node (lf 10403111059) (lf 1728707) (lf 110016824868412175078228012) (lf 10403111059)) (node (lf 101715631349909) (lf 14027448519) (lf 17249042680) (lf 101715631349909)) (node (lf 15503532199) (lf 136903762026649) (lf 10469531676) (lf 15503532199))) (node (node (lf 4765048839) (lf 846776247694688404) (lf 6913040483) (lf 126458199326806)) (node (lf 83418980732527781374738436) (lf 5839052807) (lf 7248412720) (lf 83418980732527781374738436)) (node (lf 103914654638235) (lf 123709085556881) (lf 3227943) (lf 103914654638235)) (node (lf 8560118009301034123400) (lf 53332555817045) (lf 14227767331) (lf 8560118009301034123400))) (node (node (lf 2751602697) (lf 12416524441) (lf 1062975421309026468) (lf 15435915366)) (node (lf 117110136348821) (lf 12175328519692063703106) (lf 141303956185273) (lf 117110136348821)) (node (lf 1335331) (lf 1744981) (lf 3309933) (lf 1335331)) (node (lf 7315234853) (lf 139103322218715) (lf 16912769148) (lf 7315234853))) (node (node (lf 113809185431687) (lf 103916399665309) (lf 136904835899561) (lf 113809185431687)) (node (lf 14429642899) (lf 14832771277) (lf 8389607516) (lf 14429642899)) (node (lf 99517413531813) (lf 51682885550102) (lf 98966247473176) (lf 99517413531813)) (node (lf 12819226767) (lf 53332690034775) (lf 117659824472116) (lf 12819226767)))) (node (node (node (lf 4630814725) (lf 1466515) (lf 141302345490653) (lf 2031811)) (node (lf 1220629) (lf 6778626117) (lf 1067481769849749676) (lf 1220629)) (node (lf 7969822186296669536392) (lf 14966972615) (lf 3187075) (lf 7969822186296669536392)) (node (lf 1384489) (lf 1794139) (lf 123155772080156) (lf 1384489))) (node (node (lf 13355786375) (lf 12819308711) (lf 59930162274341) (lf 138552827412566)) (node (lf 117108257235091) (lf 118211393151111) (lf 811091) (lf 117108257235091)) (node (lf 6936696433977169445004) (lf 5839167571) (lf 3309867) (lf 6936696433977169445004)) (node (lf 1433773) (lf 53332555767885) (lf 15033172003) (lf 1433773))) (node (node (lf 92919001325703) (lf 136901614280873) (lf 56631426072614) (lf 2031723)) (node (lf 7822230218758660702340) (lf 1925325) (lf 136904768684216) (lf 7822230218758660702340)) (node (lf 811043) (lf 46734747664404) (lf 83572547584016) (lf 811043)) (node (lf 11611185293) (lf 139103322218709) (lf 116559507521576) (lf 11611185293))) (node (node (lf 6493974569610265067656) (lf 139100905971885) (lf 909419) (lf 6493974569610265067656)) (node (lf 13745371906056) (lf 15906480325) (lf 139105067180221) (lf 13745371906056)) (node (lf 125906229502117) (lf 999917878962176150) (lf 117657945423896) (lf 125906229502117)) (node (lf 401455) (lf 794719) (lf 15772057652) (lf 401455))))) (node (node (node (node (lf 1204357) (lf 97318524493969) (lf 778327) (lf 14362001475)) (node (lf 7674638256168252833928) (lf 12819316910) (lf 2056427) (lf 7674638256168252833928)) (node (lf 88520954929301) (lf 5436465223) (lf 1139548160517701820) (lf 88520954929301)) (node (lf 1368103) (lf 136903762043093) (lf 15771828248) (lf 1368103))) (node (node (lf 11074117765) (lf 103916265447589) (lf 141302345474209) (lf 125358553464916)) (node (lf 29139004497941) (lf 125907840311429) (lf 909391) (lf 29139004497941)) (node (lf 120407060603027) (lf 1712209) (lf 3326211) (lf 120407060603027)) (node (lf 128104447402121) (lf 16846135515) (lf 138548935098396) (lf 128104447402121))) (node (node (lf 1122313) (lf 104465954128022) (lf 130307766132933) (lf 16644833376)) (node (lf 99516339658901) (lf 5436399685) (lf 2056403) (lf 99516339658901)) (node (lf 88521223381137) (lf 14430150867) (lf 3244363) (lf 88521223381137)) (node (lf 1532079) (lf 51132995575837) (lf 15436374118) (lf 1532079))) (node (node (lf 684626317392527492) (lf 12685107355) (lf 1071984270166999206) (lf 684626317392527492)) (node (lf 47830433718279) (lf 1925339) (lf 16980599003) (lf 47830433718279)) (node (lf 1351717) (lf 972894631594852500) (lf 126453501706256) (lf 1351717)) (node (lf 3288719399) (lf 139103053717709) (lf 11275165736) (lf 3288719399)))) (node (node (node (lf 1335431) (lf 1466419) (lf 123160269373646) (lf 15301640259)) (node (lf 10403094675) (lf 811075) (lf 7315693613) (lf 10403094675)) (node (lf 119307817394327) (lf 7449862223) (lf 999518) (lf 119307817394327)) (node (lf 10847144907794593103878) (lf 136903762043033) (lf 10940022812) (lf 10847144907794593103878))) (node (node (lf 13221798021) (lf 846777897163571364) (lf 9445746397716005191840) (lf 138552693194836)) (node (lf 29139004465157) (lf 1630279) (lf 7382859856) (lf 29139004465157)) (node (lf 1286173) (lf 6510223377) (lf 3326235) (lf 1286173)) (node (lf 8560118009301034123428) (lf 16846119067) (lf 12080930868) (lf 8560118009301034123428))) (node (node (lf 1677795333) (lf 12416622761) (lf 1062977070778040516) (lf 15772450916)) (node (lf 117110136316053) (lf 5369266184) (lf 1728691) (lf 117110136316053)) (node (lf 88521156264080) (lf 14430134419) (lf 3178845) (lf 88521156264080)) (node (lf 1053944579064430754) (lf 105181121531399715726917660) (lf 2031651) (lf 1053944579064430754))) (node (node (lf 112710479126669) (lf 12550824091) (lf 136904835916005) (lf 112710479126669)) (node (lf 10268893319) (lf 7315529805) (lf 2072701) (lf 10268893319)) (node (lf 55528894341157) (lf 51682885648454) (lf 10200834072) (lf 55528894341157)) (node (lf 16040468655) (lf 8265136760400524181660) (lf 12080144436) (lf 16040468655)))) (node (node (node (lf 873787397950718084) (lf 12550840499) (lf 6510329936) (lf 1597547)) (node (lf 14161207443) (lf 1859779) (lf 139104127590605) (lf 14161207443)) (node (lf 6789122479188201341064) (lf 14966989007) (lf 17249042656) (lf 6789122479188201341064)) (node (lf 15503581351) (lf 136904298930329) (lf 13087506460) (lf 15503581351))) (node (node (lf 9597689991) (lf 846777897163456660) (lf 15504023779) (lf 14362173526)) (node (lf 83418980840616371454885892) (lf 6912794631) (lf 1007715) (lf 83418980840616371454885892)) (node (lf 103914654638229) (lf 123159329751244) (lf 3309863) (lf 103914654638229)) (node (lf 8560118009301034107016) (lf 68725718605909) (lf 14228414548) (lf 8560118009301034107016))) (node (node (lf 2751668233) (lf 16711622825) (lf 1892455) (lf 15772467302)) (node (lf 117110136283269) (lf 1695949) (lf 140754200363224) (lf 117110136283269)) (node (lf 303139) (lf 51132995510293) (lf 3285391) (lf 303139)) (node (lf 11879686309) (lf 123709890977949) (lf 98967321215016) (lf 11879686309))) (node (node (lf 113261375774854) (lf 139100906021045) (lf 128108541542568) (lf 113261375774854)) (node (lf 14429642887) (lf 15906513101) (lf 8389492828) (lf 14429642887)) (node (lf 99517145063557) (lf 119311441649815) (lf 10201096216) (lf 99517145063557)) (node (lf 16040583343) (lf 6510338139) (lf 123157382692916) (lf 16040583343)))) (node (node (node (lf 9463472261) (lf 1482805) (lf 123710025212065) (lf 16912449603)) (node (lf 46730922074131) (lf 6778691653) (lf 1135037413930401964) (lf 46730922074131)) (node (lf 7969822190145161576584) (lf 16040714439) (lf 3227907) (lf 7969822190145161576584)) (node (lf 26391030841380) (lf 6376104027) (lf 125354795368476) (lf 26391030841380))) (node (node (lf 11208351879) (lf 12819308695) (lf 59380406698052) (lf 125359358771296)) (node (lf 99516339626131) (lf 127007486173319) (lf 811059) (lf 99516339626131)) (node (lf 8117288054694580748428) (lf 6107603027) (lf 3350935) (lf 8117288054694580748428)) (node (lf 1417379) (lf 68725987057749) (lf 15033720928) (lf 1417379))) (node (node (lf 84122371432581) (lf 136901614280857) (lf 60480052314150) (lf 2031851)) (node (lf 1237015) (lf 1695939) (lf 2056315) (lf 1237015)) (node (lf 1351843) (lf 50583239688212) (lf 92368640737296) (lf 1351843)) (node (lf 15906218149) (lf 123709890928797) (lf 117659019165736) (lf 15906218149))) (node (node (lf 7674566190327676371080) (lf 139100905971869) (lf 1007723) (lf 7674566190327676371080)) (node (lf 1677901844) (lf 13758931085) (lf 141304224522429) (lf 1677901844)) (node (lf 125906229436549) (lf 972895731106496662) (lf 123155503644696) (lf 125906229436549)) (node (lf 401453) (lf 6376087639) (lf 16644472884) (lf 401453))))) (node (node (node (node (lf 1335429) (lf 97318390276241) (lf 778319) (lf 14362894422)) (node (lf 1204243) (lf 565315) (lf 1941613) (lf 1204243)) (node (lf 119307280507029) (lf 6376005711) (lf 1153060608667254972) (lf 119307280507029)) (node (lf 56628003282983) (lf 119311441764505) (lf 16644243480) (lf 56628003282983))) (node (node (lf 13221601413) (lf 103916265447573) (lf 141302345441441) (lf 126458065109076)) (node (lf 46731190542357) (lf 125908377182341) (lf 909359) (lf 46731190542357)) (node (lf 102265051635858) (lf 663631) (lf 3350935) (lf 102265051635858)) (node (lf 128104447385737) (lf 14967070931) (lf 11274616867) (lf 128104447385737))) (node (node (lf 1677795335) (lf 101167016493206) (lf 130307766132901) (lf 138553498501216)) (node (lf 117108525703317) (lf 5369282628) (lf 2056371) (lf 117108525703317)) (node (lf 123705863938201) (lf 14698586323) (lf 3260747) (lf 123705863938201)) (node (lf 1925295) (lf 68725718556701) (lf 1925155) (lf 1925295))) (node (node (lf 756683911430455428) (lf 16845873339) (lf 1044962122311188646) (lf 756683911430455428)) (node (lf 5838659591) (lf 1053962173398220994) (lf 16980598971) (lf 5838659591)) (node (lf 29140078370853) (lf 990909030104334484) (lf 16644177936) (lf 29140078370853)) (node (lf 7449468967) (lf 121510330736797) (lf 15771959336) (lf 7449468967)))) (node (node (node (lf 1597575) (lf 3959857203) (lf 122610177982670) (lf 15302418532)) (node (lf 12013707411) (lf 1614019) (lf 8389501005) (lf 12013707411)) (node (lf 119307280507017) (lf 7449731087) (lf 901214) (lf 119307280507017)) (node (lf 11745435815) (lf 136904298930389) (lf 92369446043676) (lf 11745435815))) (node (node (lf 1543626759) (lf 846777897163571348) (lf 9445746397715736690848) (lf 123159664394326)) (node (lf 46732801187861) (lf 5839118407) (lf 7382859824) (lf 46732801187861)) (node (lf 51129237069845) (lf 663569) (lf 3178789) (lf 51129237069845)) (node (lf 8560081976655523119240) (lf 9224371956933029675162) (lf 1597475) (lf 8560081976655523119240))) (node (node (lf 22541666230281) (lf 12416622745) (lf 1062977070778040484) (lf 16644866148)) (node (lf 99516339626117) (lf 647245) (lf 137454121795762) (lf 99516339626117)) (node (lf 123156108116120) (lf 14698569875) (lf 3277149) (lf 123156108116120)) (node (lf 1417261) (lf 105181121517887267174711324) (lf 2031779) (lf 1417261))) (node (node (lf 112710479093893) (lf 16845856923) (lf 128108608659625) (lf 112710479093893)) (node (lf 118207768879239) (lf 7315628109) (lf 68727664902236) (lf 118207768879239)) (node (lf 55528894275589) (lf 51682885648406) (lf 10939990040) (lf 55528894275589)) (node (lf 12819226791) (lf 9298167940976811278492) (lf 13087703092) (lf 12819226791)))) (node (node (node (lf 1409359877) (lf 12148170899) (lf 6510313552) (lf 1925315)) (node (lf 14161240211) (lf 1613893) (lf 139104127590573) (lf 14161240211)) (node (lf 7969714099905612644488) (lf 16040730831) (lf 17249009888) (lf 7969714099905612644488)) (node (lf 15503515783) (lf 1008925627905638552) (lf 116558702215196) (lf 15503515783))) (node (node (lf 10134560903) (lf 12416606375) (lf 8634112179769926238370) (lf 15772336214)) (node (lf 86321931657363) (lf 98531217821735768159698950) (lf 1007699) (lf 86321931657363)) (node (lf 121508719763613) (lf 114912791199888) (lf 3244331) (lf 121508719763613)) (node (lf 385069) (lf 51133398294557) (lf 14362001443) (lf 385069))) (node (node (lf 84122371432583) (lf 16711622809) (lf 60480052543558) (lf 16644882534)) (node (lf 6641530511650192507012) (lf 1679555) (lf 140754200363192) (lf 6641530511650192507012)) (node (lf 319523) (lf 50583239802948) (lf 3252619) (lf 319523)) (node (lf 12685025453) (lf 139103053766869) (lf 11274838056) (lf 12685025453))) (node (node (lf 97316510998665) (lf 139100906021021) (lf 136355080077480) (lf 97316510998665)) (node (lf 963853893275631750) (lf 14027432077) (lf 141304224768221) (lf 963853893275631750)) (node (lf 125906229469349) (lf 118211661586583) (lf 13087473688) (lf 125906229469349)) (node (lf 16040452239) (lf 53332690001999) (lf 125356405981236) (lf 16040452239)))) (node (node (node (lf 10000343173) (lf 3557179428) (lf 123710025113761) (lf 16913031292)) (node (lf 29139004465171) (lf 5704818693) (lf 1957999) (lf 29139004465171)) (node (lf 7969822190145161560200) (lf 13893165199) (lf 3252619) (lf 7969822190145161560200)) (node (lf 26391030841352) (lf 6241869851) (lf 126454307012636) (lf 26391030841352))) (node (node (lf 11208417415) (lf 12416508055) (lf 59380406698020) (lf 126458870415456)) (node (lf 117108525670547) (lf 127008023044231) (lf 679987) (lf 117108525670547)) (node (lf 8117414157133615890572) (lf 5704933395) (lf 3342661) (lf 8117414157133615890572)) (node (lf 1532077) (lf 53332555767837) (lf 15301640227) (lf 1532077))) (node (node (lf 92918464454789) (lf 136901614182553) (lf 131407277777095) (lf 16912449643)) (node (lf 47830433718291) (lf 1794255) (lf 1024123) (lf 47830433718291)) (node (lf 1368227) (lf 121510599237781) (lf 98965710602256) (lf 1368227)) (node (lf 15906349229) (lf 139103322218701) (lf 123156577386536) (lf 15906349229))) (node (node (lf 7674638247921714299016) (lf 139100905906333) (lf 1941739) (lf 7674638247921714299016)) (node (lf 13745371906056) (lf 15906611405) (lf 1153060609606910172) (lf 13745371906056)) (node (lf 6641602578041397330052) (lf 999917878962077846) (lf 125354526933016) (lf 6641602578041397330052)) (node (lf 3288670225) (lf 778331) (lf 138550545711156) (lf 3288670225))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x912332c2b106d9 0x137c28646678426 0x19ae19d836e8cd3 0x19b6244829d0885) (w 0x882337c4b70a19 0x132c23246718156 0x19d6250850a8ce7 0xb9c038807300fd)) (q (w 0x4c404681268cef 0x4fc132812a811b 0x13141b14131827a 0xcec1ac467989fe) (w 0x19f626f84f28cf7 0x115a33fc0a701f5 0x3341b146818866 0x1a1625d84408d07))) (q (q (w 0x1a1e1b684b70a11 0x1a2631680cd0bfd 0xb4c29d85510a91 0x644123468b8372) (w 0xc2c18786868d1b 0x1a1e0c882488617 0x140a347c4bd0881 0xfa41b1469184fa)) (q (w 0x173c30d80148d27 0x11a60c984688c37 0x135a34ac27d045d 0x1084281469784b6) (w 0x1a6e270850c8d33 0xeba34ec4cd048d 0x12fc1ad469f89ca 0x14ee29d81b88d43)))) (q (q (q (w 0xb9a351c3e30d21 0x10c418d83a105f2 0x4941d746a5885e 0x5841234125869e) (w 0x84c34a434f82be 0x1a9e0b582228d2b 0x15e2354c48909e9 0x13a426746ab84ae)) (q (w 0x1ab612884da89d3 0xdb225fc4bf0441 0xcac20a46af87f2 0x13ca359c3f90d63) (w 0xfe420946b58782 0x156e029855a8d6f 0x429b85570a39 0x11440ee849c8d73))) (q (q (w 0x9ec0e646bb889a 0x1afe0b5819c8d7b 0x8bc35ec2750d79 0x1b0e15386ba8d83) (w 0x113a362c2130461 0x9fc0e646c7892a 0xfec20a427784ee 0x149629385248d93)) (q (w 0x10f2293c2170131 0x86426746cb8976 0x1b3e19584168d9b 0x2f434a46d1877a) (w 0x1b5610c81cc8da7 0x133a36bc0cf0d29 0xe1426a46d989ca 0x154100819e8db7))))) (q (q (q (q (w 0x15419582ca8dbb 0x1b2619586c88dbf 0x13c2370c0e30201 0x15416546e38912) (w 0x1b9e06e81008dcb 0x1642374c29d06ad 0x14740004591814e 0x154081451d8a3e)) (q (w 0x1bae244843c8a3f 0xb22274c34b09d1 0xa742fb46ed80aa 0x65436a82448ddf) (w 0x84c11646d582be 0x1bce13584ce8de3 0x1b1235cc6b90371 0x12e411046f584a2))) (q (q (w 0x175437bc4f30156 0x1bee19582c68df3 0x10f229bc5370371 0x151416946fd896a) (w 0x9e413981cc8a8b 0xb1e14e82c68dff 0xd72380c4c70465 0xec43674703877e)) (q (w 0x1afe10086be8e0b 0x8ba383c029045d 0x2ac2c8470983b2 0x1c2e1df86ce8b23) (w 0x1572386c2510de1 0x199a387c05500a2 0x125c227471184a2 0x1c5625c850c8e27)))) (q (q (q (w 0x146628d85190001 0xb021dfc3bf0825 0xd141bd42c18522 0x57c10986c08a37) (w 0x1c5e1fc84148d83 0xa0a38cc2a708a1 0x13ca38dc1df04ce 0x88238ec2210972)) (q (w 0xa9c1b4420d841a 0x1c8602a86e08e3f 0x1c8e1a4821b099d 0x136a392c05d00f9) (w 0x9b426747278726 0x95c393426d84de 0x1ca612b84da84df 0x97426d472b871a))) (q (q (w 0x19be33783568e5b 0xd42397c1d90505 0x94426b4731812a 0x114417d844e8e67) (w 0x1cde1ca872c8e6b 0x143239cc34506c9 0xf1c33d473b880a 0xe1426d473d815e)) (q (w 0x1d0602a819e8e7f 0x120c30b8731099d 0x115a30bc48505ca 0x362398c3710976) (w 0xe2426c47438116 0x1d1e25085088e8b 0x13623a4c3c706b1 0x6fc142474b871e)))))) (q (q (q (q (q (w 0x10d4233474d8376 0xc07b474f88da 0x98c1414751800a 0x1d5620583788ea7) (w 0x1c1e10987070e19 0x1d5e1a5840906f1 0x1d66079834d06f9 0x11623adc0f30c35)) (q (w 0xf1c279475d8866 0x8b23afc4df09e7 0x1d860df82150302 0x1d8e0208043048d) (w 0x4fa3b2c31d0955 0x10d4232476783b6 0x9140f781988ed3 0x4723b5c4cd0d3a))) (q (q (w 0x12843ae476d8072 0x47c01082308edf 0x12d422b47718192 0x1dd626f85088ee7) (w 0x1dde20483d50859 0x18ea221c4890885 0x11841234779880a 0x7c08c477b86fa)) (q (w 0x11b426d477d823a 0x8bc131872e8eff 0xcbc166472f8462 0x90a3c1c0530f03) (w 0xe0c28d4785832a 0x1e2625086268f0f 0xd923c5c03b08cd 0x12843ba478d819a)))) (q (q (q (w 0x1e4601184508f1f 0x23c9c2f50861 0x65c12345258a4a 0x1e5e158845c8f2b) (w 0xa0a3ccc2630509 0x5f4118479b838a 0x1e7e0f882428f3b 0x84c33381ef048d)) (q (w 0x1e8e250850e8f43 0x1e9627387a10399 0xcbc3d3c4a10961 0x199c3d087988f53) (w 0x1c2638482308f57 0x12ba3d6c4050f45 0x108408e47af8942 0x1ece212811e8f63))) (q (q (w 0x1ed6158843308b5 0x8223dbc4df0e75 0x1eac11747b983aa 0x12843cb47bb8426) (w 0x1ef604884ce8f2f 0xd8a3dfc03f0485 0x8c1b247c187b6 0x1f1622284fe8f87)) (q (w 0x114a3e3c4df0a15 0xa7432847c98986 0x940ed81808f97 0x121427547cd82ba) (w 0xb0e14882c289d7 0xd4221bc295086d 0xa3c15443518526 0xaae14782aa8553))))) (q (q (q (q (w 0x12aa0ccc15f0331 0x11fc24d44ab8902 0x127623f849c8937 0x5fa0c0c15d0301) (w 0x5740c1417f82ba 0x1c6e27d871a8307 0x124a3b2c4810ec9 0x55c0c5449388f2)) (q (w 0x6360ab818c8317 0xada150c2870541 0x5540b842b78512 0x1c1e128870682e3) (w 0x1d82352c28f0d49 0x100418547618392 0x19de00786768617 0x2291c5230001))) (q (q (w 0x14e40dc40018a42 0x14862a182d28373 0xb4a29cc54705a5 0x152c16945438a92) (w 0x14862ac852085a7 0x2299c5570a65 0x15540dc40018aaa 0x14e62aa85388373)) (q (w 0x150a291c5510a45 0x14f429645438aa2 0xb7616e80148a5b 0x52149c2930029) (w 0x16bc00a428f851e 0x151e30a80148a7b 0x52148c2910029 0xb5c00a4295852a)))) (q (q (q (w 0xb8e171801485af 0x522a4c5d90029 0x180c00a454b8c1e 0x155630f80148aa3) (w 0x522abc6070029 0x15dc00a45598c26 0x16be30580148aef 0x522ecc5ef0029)) (q (w 0x4c17340158b2a 0x16562d882e68027 0xb9a004c00905cd 0x172c2ca400f801e) (w 0x10de0b1843685cf 0x151a29ec1530a79 0x58c14a45478b92 0x15262d48548852b))) (q (q (w 0x15422a5c5c10a95 0x174c2aa45518b6a 0x155e2dc85568aab 0x15da2acc5c50ab1) (w 0x16f42d745778ade 0x16be2d685d88b2b 0x92200ac58d0029 0xc33b45b18daa)) (q (w 0x5ac347821e8b83 0x84410786b88b93 0x1c2401081808b97 0x4c30d45d98462) (w 0x17be32e8009001e 0x122437184b5087d 0x3a4147443f82d6 0xf1c38e460381da))))))) (q (q (q (q (q (q (w 0x3a430d4607815e 0x64c233460b81da 0x126c0ef85028c1f 0x185617d84c50c27) (w 0xf6c33c836306d2 0x82e0f4820a8c3f 0x19de0bb82170461 0x1a3e05d80cb0a91)) (q (w 0x147236ac2b10bf1 0xdbc1b983430566 0x1f4625085f88f9f 0x1f4e10981750461) (w 0x1f5634e81910525 0x1ea309c61309fd 0x8b23ebc1e903e6 0x1d8410a87d98052))) (q (q (w 0x122419584b28ec3 0x1f76053835c8fb7 0x8823efc1dd0935 0xe1426c46a18d42) (w 0x61c0c486b88fc3 0xa40ee81808d73 0x140c263822d045e 0x1d8411747e38a0e)) (q (w 0xfd434d47e5842a 0x1f9e262837c8d37 0x1fa623c847b095d 0x1fae0ab81550339) (w 0x124e2a185530925 0xfd61d983f50825 0xaaa000c0010a55 0x128422b452b805a)))) (q (q (q (w 0x12ca3f6c4330aa7 0xcac16681a10876 0x12b221dc64f00aa 0x4023f7c47908f6) (w 0x80421d47f180aa 0x1834375861c8877 0x1b8a306c287051a 0x3d43ad461d89be)) (q (w 0x1fce10982328eb7 0x40a000c0010169 0x10f2025c04b0152 0x131c28140b58866) (w 0x11ec28447f58466 0xd141b347f788fa 0x1bf637e84f08ff3 0xa3a000c0890001))) (q (q (w 0x3c2a54089805a 0x15523fdc0090026 0x57404447fd81aa 0x1ffe271850a8113) (w 0x4c004800f0aad 0x1d6c1bd48018c6e 0x201627385049007 0x1f92403c2ad06fd)) (q (w 0x202e275880984ce 0xd8c1b282f90555 0x203e00280c1101b 0x1eac3b0c7610509) (w 0x1eae38887a10f76 0x94437887070301 0x204e14b82c89023 0x20561a2838506c5))))) (q (q (q (q (w 0x67a35ac4df0d69 0x1b9c1234817830a 0x84c128819f030a 0x206e02a82011033) (w 0x35437a443b8876 0x5840ae822c903b 0x20860608290903f 0xa440b086d905cd)) (q (w 0x120c21b4823852a 0xddc1a7876a886f 0xdde3ec822e869f 0xdfa3b5c4df0ce9) (w 0xd3414947d981ea 0x209e28a84d8904b 0x1284414c3fb0a1d 0xc5e18b84aa9057))) (q (q (w 0xde215bc541056d 0xbec1554541855a 0x20be0b28230905b 0x117e22f831d0585) (w 0xd42418c26b09d5 0xe3426c4833812a 0x20c00e8070906b 0x1284256401d8102)) (q (w 0x20e628884d8906f 0x1a6241dc489095d 0x1014335441d883a 0x20f61ca88388d33) (w 0x184a41fc3db06d1 0x176408f4841888a 0x1bf624486fc9087 0x46a3c5c0390f15)))) (q (q (q (w 0xdba422c2470072 0x3c41bd4847896e 0x3c434e837c9093 0x213618d82c29097) (w 0xd341be884f86f6 0x214e14e835c90a3 0x60242ac0ef0239 0x60242bc02d0892)) (q (w 0x216e11888598e12 0x217623684350899 0xdf23cfc1f50f3d 0x3042a4485f868a) (w 0x65c3a7486181aa 0x84c3df871090c7 0x1f7614e87dc8f7f 0x135a432c03f0331))) (q (q (w 0xc2c188486788da 0x1102157c4a5055e 0x1e02185c433053a 0xf6c283431180a2) (w 0x1e06067879c8883 0xd6a434c0f510bd 0x10d426746cb8d96 0xd84015836290d7)) (q (w 0xa1c14486fa90db 0xefe1fc83be8df7 0xd9a037c06f0261 0x1444351444b8896) (w 0x21be198842e8d47 0xc6e1bd831b06f9 0x8ba438c38506f5 0xf9440a487384ba)))))) (q (q (q (q (q (w 0x21de1c787c090eb 0x21e61b182f906c9 0xdea43dc46d09a9 0x126a43ec3790082) (w 0xe1443e487f85f6 0xaa42284881868a 0x221601f837c9107 0xd6a443c1470859)) (q (w 0x2226143828b0156 0x1352445c3f10851 0x223633c883f088a 0xd141c380c70d25) (w 0x2246262887c911f 0xd8a3c9c7930a0d 0xd3404c489387ba 0x225607580b9042e))) (q (q (w 0x1a7a44bc34906c5 0x21f4148469f8812 0x226e26284fe9133 0x227617882f506c2) (w 0x227e101832f0961 0x136a450c1df0939 0x80425848a388e2 0xa2c144836c914b)) (q (w 0x31c40a428b87f2 0x22a61a5837a914f 0x6c2455c2570c31 0x3b442248ad8326) (w 0x22be0a38118908b 0x1842458c3f10f45 0xa34144877f0aa6 0x1812146c8ab0c32)))) (q (q (q (w 0xe541c686090516 0x1362146c619051a 0x10c16145538726 0x20f4146860c9157) (w 0x186412b86fb0c12 0x18361ed8360851b 0x8c237dc193048d 0xac08d48b3819a)) (q (w 0xec42540238046 0xb6420648b58072 0x76e0ed817e916f 0x1b1245cc24d045d) (w 0x8ca45dc24d02ee 0x4c2a848bd84fa 0x22fe314800f0012 0x230605c80c90aa1))) (q (q (w 0xdfc1bd82bf1049 0xf84036813c904b 0x23161c784d49187 0x183a463c02d02fd) (w 0x34c11848c9886a 0x2012465c21304a2 0x1492402c1cd04ee 0x15da466c0a10162)) (q (w 0x1614004800f0026 0xd2406085268aef 0xf4c1a5869e919f 0xa400f81aa8d3f) (w 0x172e2e5822091a3 0x234e078838b06fd 0x232224cc49908a5 0x56410f48c988de))))) (q (q (q (q (w 0xcec26048d582aa 0xe341c985b70b66 0x56626f815b02b2 0x130623887970b85) (w 0x1fae2d382010fd5 0x235e28886c90b75 0x14f43ce876f0b7d 0x55c2db80f501e6)) (q (w 0x1cea46cc2510426 0x14f246dc36f096e 0x1af4383822f0116 0x1c443df8243031e) (w 0x94410985c702a6 0x236e1fc88da91bb 0x170a468c8d10fa5 0x13042db48df8f6a))) (q (q (w 0x55c01b80f50366 0x55c23888de8983 0x144446d85ba91bf 0x16ee12888df09ae) (w 0x22c33b85b70b7e 0x2344260853d01e6 0x1e72260c0dd04a2 0x3b4074853d0192)) (q (w 0x13043f546778426 0x9443d081ef03d2 0xa142dd87e48983 0x3d42db80dd0b7e) (w 0x84c117808b0a7a 0x130435e870704a2 0x1ef22ddc1530b8e 0x73429e843704d6)))) (q (q (q (w 0x54c0b981910326 0x1d843dec2130b8e 0x1c1c11685bb048e 0x171c26086bd045e) (w 0x16ee128821302a6 0x8b42dd81770fd5 0x171c0a984c10d7a 0x3f2260c2510426)) (q (w 0x15b42ddc0dd0136 0x94426087110cee 0x170c3d688d88cef 0x171c33b86c1032a) (w 0x130438882130486 0x206c2d3467784a2 0x16da3b0c4c111ba 0x16de0ab80f10f6a))) (q (q (w 0x16dc3b0c7610ad9 0x1c4436081950b86 0x19dc2df82130486 0x16de12884c10b8e) (w 0x13642db81070ec1 0x944260871111ae 0x130614e835a820f 0x16fa2dbc0dd01f9)) (q (w 0x5560aa84730cda 0x55c45d86dd0b4d 0x19dc37185be8cef 0x16ec08385d109be) (w 0x3043af85b28b7f 0x1bfc397858b0ba2 0x54c3d085c70e22 0x94410985bf020e)))))))) (q (q (q (q (q (q (q (w 0x16cc0aa81b48b17 0x162c29e80d5003e 0x1cbc12385d10322 0x75c08382130dfe) (w 0x1c4413181cd03b2 0x9442df87a102a6 0x147c2d341558b8e 0x1bfc397809b02aa)) (q (w 0x1e8408385c702a6 0x16fc38882510426 0x1fac0bb87bc82a7 0x8bc383822d048e) (w 0x9443d0821302a6 0x11620a9c5bf0e22 0x11c43f541558942 0x6d40aa85c2836b))) (q (q (w 0x15b40ad81570e6e 0x564413415582a6 0x17440a9856d02aa 0xdf2083c251020e) (w 0x3d4346415381e2 0x93406487d282ab 0x41e08385cc82af 0x5660ba801f0361)) (q (w 0x8c20adc1950ed1 0xbec15441b5899a 0x119418e82c08a7b 0x3b402d81148adb) (w 0x41c46a85aa8b17 0x169e12a84da820f 0xc0618081e10935 0x140a2d5c2571079)))) (q (q (q (w 0x144446245b387c6 0x170e18a84308b7f 0x135a1e7c2eb079d 0xb415445c784aa) (w 0x17461ef87928b9b 0x19de1a283830f81 0x1efa146c28d0ae9 0xd14438457584a2)) (q (w 0x1b06444828c8d1b 0x1f4a39bc0cd1181 0xbcc44e4761849a 0x1e4e0a488c28ed3) (w 0x21422c5c2530b15 0x11e424947b58016 0xabe20082ae8927 0x203a3d5c2510f55))) (q (q (w 0xfe433247bd8692 0xabe19382ae8f7f 0x1f4e1d983bb05a5 0x141c3fa84c50895) (w 0x34c13e83e90a06 0x77443f83668897 0x1a443fa8507098a 0x1a461f480d304fa)) (q (w 0x4fa2adc0550ab5 0x10dc26743018602 0x1fae17d85068fcb 0x8ba3fac25109b1) (w 0x1f4a407c7e306be 0x41c374835b119a 0xd0c06f83708fa7 0x112415543438562))))) (q (q (q (q (w 0xac422b4449805a 0x19343fd44578866 0x16c0c881b08ff7 0x209e15883709037) (w 0x12ec14d848b0879 0x12ee06a88208537 0x208606688591165 0x14122e1c5c30859)) (q (w 0x79c258485187c6 0xe0c30641e583ca 0x216610988b883cf 0x21c601f804306fd) (w 0x21fe01b803b06fd 0x142627083fd0a11 0x22444c20f0ce1 0x104a44ec3330662))) (q (q (w 0x1ae245cc41505d6 0x41c28c46b9820e 0x149608385248a33 0x148a28ec1070a39) (w 0x41c29d4523820e 0x14de08385368a77 0x1f3a0dcc1070371 0x41c34547cf820e)) (q (w 0x608380008d17 0x23322e5c1070b95 0x2fc2a44107820e 0x230e23985a69183) (w 0x23362c383870c71 0x23341c283930af5 0x18841c68578919b 0x235638a822091a3)))) (q (q (q (w 0xbc29248d787f6 0x4bc04f81410286 0xbc0a148d9815a 0x41c090802f8282) (w 0x153446c83cf0142 0xc2416985210a5a 0x11ec20984151172 0x19a428786190243)) (q (w 0xfec28684e30d36 0xad422d414191ae 0xc26073836e856b 0x20521e7c8cd11a1) (w 0x104c30286010762 0x504090828b0d82 0x143427188d70136 0xfec28786690d36))) (q (q (w 0x50623885a68243 0x1192145c673048d 0x104e21a819308de 0x62a196c32d0ad1) (w 0x20e20c5c5370a66 0xcac258445b8712 0x2400785948a5b 0xb4a299c6430026)) (q (w 0x3cc1bd45958a4a 0xbe43f54601869a 0x6cc01081ac85f3 0x1b0626384fe8d37) (w 0x4fa3f5c0a50b2d 0x1e820f0c1e103be 0x3c428d48cd849e 0x14842a683ca8a37)))))) (q (q (q (q (q (w 0x148607180fc8797 0x15360dd81c50501 0x1e72468c24d0de1 0x165246bc0c9049e) (w 0x121428042998532 0x1734227459588fe 0x120c23f82db089a 0x23660b581a08b9b)) (q (w 0x1204232804308c5 0x201c22e48db8906 0x2376248868a900f 0x219612188650489) (w 0x231e22788c70899 0x237e241847f0382 0x1db208ac0c30229 0x3c408e403f807e))) (q (q (w 0x84c12788208edb 0x23861c482c09043 0x21b20f3c34503cd 0xdea471c3db068a) (w 0x2ac29048e58d3a 0x84c30b824691cf 0x23a619d87be8c2f 0x682475c19b0411)) (q (w 0x10c44248ed80aa 0x17ec055835c910b 0x23c610088ec91df 0x1ccc2fd88f382d6) (w 0x9542f382570b0a 0x23d446f864c91eb 0x23d626b873304aa 0x23de28886c90c85)))) (q (q (q (w 0x104428a88f991ea 0xe3c28a48fb91ea 0x118a47ac8f911ea 0xb8424088db11c2) (w 0x128422b44818906 0x18dc240865508af 0x136c47d86430712 0x193447a85cc8903)) (q (w 0x944240c4db0902 0x10fc12a85e68b9b 0x23e433085cd0bf6 0x95446f48db8902) (w 0x120446d864d0b9a 0x16143ee86288903 0x1c143218395071e 0xd422d0c5a10762))) (q (q (w 0x185c26781990016 0xb940e384850426 0x120423684730906 0x120e45588e4838f) (w 0x161414e827d11dd 0x1d1441a862907da 0xec422b86370fc2 0xb6c242859509fe)) (q (w 0x11c432a847f05ca 0xb6e24084730c9a 0xb6c172c76b0cc1 0x23dc24084710caa) (w 0x11c432a82e50bce 0x1a2a16dc4810bce 0x1982245c48d0916 0x190c41c85cd8c3a))))) (q (q (q (q (w 0x168230bc64d0d92 0x11fc24284ff07c6 0x120426886c90c86 0x134632686170b9a) (w 0x190c41c878f0cc1 0xb922d0c6550d92 0x195436486431072 0xb9624084d108da)) (q (w 0x17ec2e6c0ab0205 0xe3c1c48629038e 0x190c268805505ca 0x13fa0e3c2db0d92) (w 0xb6e23f848507c6 0x137c32a84050e8d 0x120423685a085cb 0x71c2c2839509a2))) (q (q (w 0x234a2d0c6c90c86 0x16841f880f10906 0x1204268846d05c2 0x190c0e38585072a) (w 0xb9431b42e18d92 0xe5441c866105c2 0x1b2432181c70b0a 0x71e24084d108da)) (q (w 0x190c16d82510501 0xb8612a81c685b7 0x193421f82510bf5 0x120e0b5821e85cb) (w 0x121423f870509fd 0xb6c24081c709a6 0x134c2ca81cb0382 0xb920e0c481038e)))) (q (q (q (w 0x198424081c708da 0x71e17085e70382 0x19840e3876b0ca9 0x59422941c18382) (w 0x149429f82a0838f 0x2ac14e86a08397 0xb6e25284b08543 0x12ca170c0550599)) (q (w 0x39429242e58402 0x70432e447f81be 0xbae17584b28383 0x1c7a240c7730ce9) (w 0x12d422c448581a2 0x45603081148967 0x1472268c29d0d09 0xc1c25844d38162))) (q (q (w 0x153c1e64307861a 0xb441e645398a72 0xf3619d84c085a3 0x13c20c6c1b70319) (w 0x88a23ec47908fa 0x93c34a416d82da 0x93c123453f818a 0x16560e087a48b0b)) (q (w 0x6822d0c19708cd 0x162200bc0170032 0x59c11145e7849e 0x185e271850c8bf7) (w 0x18a61e183b50a89 0xbaa167c2cf05a1 0x76a168c53905de 0xe7416841db804a))))))) (q (q (q (q (q (q (w 0x57c12142d1860e 0x12416442eb82c2 0x3b42aa40498566 0x125c0bf430781d2) (w 0x7360e081cc8c6f 0x1a922e0c1c10b81 0x70436146438382 0x16c60e085b08c9b)) (q (w 0x1bfa13bc1c104ed 0x70435d46558382 0x19860e086bc8cbb 0x3a004c1c10011) (w 0x704009400f8382 0x1a160e088048027 0x5c20e0c1c11139 0x242d746a183a6))) (q (q (w 0x1aee25088a48d4b 0x156235ec0130aa9 0x1b0e0048013001e 0x1a96009800f0d49) (w 0x1bfe00480130a91 0x1af6004800f0d79 0x1c7e2be80ab0be9 0x15ca1b8c2b306e1)) (q (w 0x1dce2c8856b015e 0x1e962fb80ab0afd 0x1a1a2c2c1910b09 0x39c1b8468781da) (w 0xdc60bb88d081cf 0x1622402c1d90a0d 0x38c2b9483581c6 0x16161098584913b)))) (q (q (q (w 0x1bfa455c21b0df5 0x84c37d46ff801e 0x11fc18282d291b7 0x2a420a83f51172) (w 0x16ba182c28907f2 0xa7c14c43f58116 0x27405485248533 0x11fe253850a853f)) (q (w 0x22e633081e90355 0x237e46487650825 0x1172470c4a7095d 0x15b423348ef8fa2) (w 0x1d94232456d88e2 0x161a47bc46711eb 0x17fa47cc5a3014e 0xe5408c48fb8b56))) (q (q (w 0x1edc33148fd828e 0x182a480c69511ff 0x16ac2aa415782ae 0x15f2481c0ed01d2) (w 0x19aa482c59b014e 0x7d43b2490781ba 0x19ac182836c9213 0x101433243058676)) (q (w 0x1014071866a9217 0x314487c587121b 0x20bc18549019202 0x195c45d864f0426) (w 0x20be487815711b6 0xc2a115c22b1171 0xdc4468864f02ca 0x6443af86630456))))) (q (q (q (q (w 0x186c32b805b0d0e 0x55c06480b911b6 0x168c417890f0b9e 0x1de433541579202) (w 0xc2e19d88268457 0x1a62343c511072d 0xa54379482f81ba 0x2f406782850faa)) (q (w 0x91c0af81910f76 0x84c41787110f42 0xa1417546f382ae 0x14cc2d586bc850b) (w 0xb5c16e83bf0ebe 0x32405c801505c6 0xbae3b5859e802b 0x1e5c32c47d58ebe))) (q (q (w 0x165426747d58faa 0x3640b984370122 0x1984383870d06e2 0x6443dd80150faa) (w 0x1e84123818502be 0x84c1a9882f11b6 0x36200ac6f302ae 0x55e045800301da)) (q (w 0x16ca335c3f90cd5 0x242430745b38a22 0x132c12484710ce6 0x16ac44e46f3848e) (w 0x17fa386c8e90bea 0x17e434c870d0f6e 0x20bc00a85fd0de6 0x61436a88ee8d33)))) (q (q (q (w 0x5434c81930bf2 0x1a6623884d6802b 0x1c3612a824d0bf9 0x1442b34015802a) (w 0xcc419985ee8fab 0x22e624b81cc913b 0x114422782fb0939 0xbd420784289177)) (q (w 0x184c27f82d505b2 0x1b1e36382a891a3 0x236e31f83bd0dd1 0x1144227802b0a79) (w 0x8540b981cc8a7b 0x237210ac22f046a 0xaa432e448f891e 0x1a5e239869691bb))) (q (q (w 0x1962470c1fb11c1 0x23a61ca88a308ae 0x52477c2ad06d9 0x23a42c4890191ce) (w 0x1bca474c5130c3a 0x239c2c446f38326 0x144c12a88e891cf 0x23a43db865091d3)) (q (w 0x24260c9856c91d3 0xe544734911886a 0x1edc00a84730b4e 0x239e28a88e90a26) (w 0xa42474c7bf0c91 0xac416349138ec6 0x39a163c6590656 0x100c1b640e78676)))))) (q (q (q (q (q (w 0xed4073852505a6 0x284158833b0786 0x86c30d40e78162 0x100e028810286db) (w 0x1aa2292c4730b8d 0x3a412340e781ce 0x97c1ca84d8922b 0x23fc47387b70b12)) (q (w 0x246612a8698922f 0x14943e5c7cb06b5 0x245c05587b70676 0x245e47f88e7002a) (w 0xa7419d80e706b5 0xcec46d828d002a 0x39e47f88e71232 0x39c31e891911d1))) (q (q (w 0x239c47f85250676 0xe5c26c40e7922e 0x23fc12a836b06a6 0x245c07380f911ce) (w 0x2464163865081cf 0x23fc48b86470a4a 0x39e07382c791ce 0x20bc08a836d0df5)) (q (w 0x2bc2d181470b16 0x115c32b835b0136 0xa7400a833b0c8a 0xdb6022811a822b) (w 0x4562c386b30229 0x104c46f81f50491 0x241c33286570326 0x454327833b080a)))) (q (q (q (w 0x141424a85ee822b 0x161c12981148827 0xcec14c835a822b 0x2ac1e6458b81be) (w 0x240408a48db802a 0x18fc41786f2822b 0x144412a833b0cca 0x237e202811501ce)) (q (w 0x237a379c2550de5 0x18fa46fc0150242 0xca429c48e78b56 0x97c34c88e691d3) (w 0x1a6448c85808d33 0x246446d86488d33 0x1a6446f81150a4a 0x39c19d84050cca))) (q (q (w 0x39e35988df022a 0x167234cc25509b1 0x15da46dc59f10ce 0xacc3e948df8952) (w 0xa7419d82af0d5e 0xa1e14382988567 0x192a14cc7cd0e01 0x65c30d46af8982)) (q (w 0x113431b84508e03 0x7b60f6815a8c6f 0x15fa3e9c49b0a09 0x95c1cb49018a42) (w 0x160226bc4d709aa 0x95c26c490791ce 0x245e2d5857e89b3 0x22e248dc04f0205))))) (q (q (q (q (w 0xfac27f48b989ce 0x130c463491d892a 0xbb4249491f89fe 0x248e23684d69243) (w 0x135a309c2f50c25 0x135e236836b06a6 0x24961ca81470861 0x9dc28188b90a0d)) (q (w 0x184e30984fe84ef 0x229245cc4d70c79 0x242c31f49219242 0x130409088b9124f) (w 0x130448048b98676 0x1b1c31b49018676 0x18da363c00702ba 0xb0400186378552))) (q (q (w 0x247c3a784a9092a 0x9dc0dd819502b6 0x11b421a86c704ef 0xf8c1b583531202) (w 0x240645c85ab1172 0x19ea48bc51f122d 0x6143a0467b8762 0x118c0cb82c09253)) (q (w 0x18da495c4ab08ca 0x24ac16f8351000a 0x12542a682810d9a 0x10d427f8503092e) (w 0x125c40287128c6f 0x125446f815a8e27 0x139c389891f039a 0x19ec28f863709ca)))) (q (q (q (w 0x11b421a83950d8e 0xd4c480891710f6 0x22e419d84c106d6 0x396072858a8c6f) (w 0xcec485851f0b01 0x162e45c86370b56 0xabc1698049020d 0x1adc1aa83bb0766)) (q (w 0x41e14e85c88093 0x135c09082d38c7a 0x2ac14680488767 0x249c024c2010fd2) (w 0xece2c5833b0766 0x9da1ddc1070f49 0xf8c1dd846d086a 0xdac1a987730ade))) (q (q (w 0x16ac1d9858b0156 0x242c2c042778766 0x9dc2d580ab0676 0x15c213bc58b0766) (w 0x17821d9c2770a42 0xd4c1e683bb9246 0x9dc1d985ab06d6 0x15c4072830a8767)) (q (w 0x177c20083fd0b56 0xecc2f187bf0cca 0x9dc2eb85e50676 0x177c15983ba81cb) (w 0x175c2f2836b06a6 0xace05585710b56 0xfc41ca83e3110d 0x178c3df86650bbe))))))))) (q (q (q (q (q (q (q (q (w 0x2bc2b8858f0566 0xcec13b80e50156 0x11440b2822281cb 0xd6c21a846d052e) (w 0x1304090863d0676 0x48449385110676 0x231a13bc5110676 0xca42438493039e)) (q (w 0x13b410088a5095e 0x73e15780ab051a 0xace24f88ef08c5 0x73e21a833b039e) (w 0x10d40e782b30a11 0xcec332863f08da 0x41c20280490c7a 0x41e072851104ee))) (q (q (w 0x144408381210bbd 0x16ac2b940e581ca 0x175435985f50e42 0xeac1a840e581ca) (w 0x23542fe4097812e 0x25c138410781ca 0x41a04bc2190d9a 0x59c29d4107880a)) (q (w 0x1c5429184a7043e 0x101418486170a1e 0x18642f480b10142 0x17f4083833b0cb6) (w 0xe1c28d40b181ca 0x86610988d6839f 0x206a138c38311c5 0x207c10a427784a6)))) (q (q (q (w 0xc2623c848e842b 0xb42185c4790915 0x14443a542d18fd2 0xeae225869086b7) (w 0xece13e83e30fc5 0xeee1e686b30c79 0x10d420282b30a1d 0xace1dd833b08da)) (q (w 0x1acc1ddc90b120d 0xace290833b0566 0x1ccc236882f0f55 0xcec1dd82b30a22) (w 0xace15984110a42 0xfe419584150bbd 0xcc437f43bb8bbe 0xace15980e487fb))) (q (q (w 0x39a200c58301cd 0x3b4488444b8d5e 0x1a1c2d3448b8de6 0x3e41b583530b8e) (w 0xcec239844a891f 0x1efc329444b891e 0x16ac32586410916 0xdac07385830982)) (q (w 0xace159844b0676 0x112e27283d311a1 0x122e15985210b0d 0x41e1598115020d) (w 0x91c1bb80b90e01 0x195c46686610f76 0x173c1b7866501ba 0xcec247c24f0426))))) (q (q (q (q (w 0x101415981070916 0x3743358904820f 0x26c12887bb0d2a 0x13e02781008567) (w 0xace08382b301c9 0x26c072882f0f75 0xace1598257020e 0x196c08383050b0d)) (q (w 0x1242fe430587f2 0x168a024c5e9020e 0xc14024853f077e 0x1632024c2b30c8a) (w 0x602159c56f014e 0x1bd43dd87090ea2 0x26c1b582510426 0x163a182c0e5020e))) (q (q (w 0xc121dfc571014e 0x8ba182c0490b56 0x1a8c13e84c704a2 0xac425087308917) (w 0x146e05388db09af 0x37428d84d7120d 0x94439987bb08da 0x1444208809b0916)) (q (w 0x39402481070872 0xa6442840e5860a 0x9f41f18301027e 0x159c071804e8533) (w 0xa640a381490b0e 0x17a402481070136 0x123a024c0b101ca 0x23e4058833b080a)))) (q (q (q (w 0x12607281070092 0x19d2027c0e5121d 0x182c3dd42998966 0x26c027824f0432) (w 0x2c40728049020e 0x52027c4010093 0x124083804f0156 0x19041fc87f6809f)) (q (w 0x97c41e804901ce 0x1a12027c049009e 0x198410a40b18936 0x13c08a804881cb) (w 0x88c0b785ca8093 0x12e423f404f82da 0x176c2df85de820f 0x41c11041158bd2))) (q (q (w 0x17942eb8047009e 0x13e28f81030bc2 0x13e027851f0ba9 0x15c4083c6a70afd) (w 0x204a027c04f0ae6 0x1b2408a416f855a 0x12428f85e908da 0x1b242be4301809e)) (q (w 0x161c2bc846d0b7e 0x13e024804f0602 0xc0605f83490d25 0x1c64182c02906d1) (w 0x6540e643f9854e 0x125415184528803 0x1cec20288468917 0x2424020860e891f)))))) (q (q (q (q (q (w 0xf942f744b388e2 0x7a40e644d787ae 0x146e288891883d3 0x160e1ed83e30b2d) (w 0x162e14a82910c1d 0x15122c6c0410581 0xdbc3e783410536 0xd06359857c8537)) (q (w 0x13c29085870a36 0xda430a8678809f 0xa3a1b7c3e90d26 0xa8c173800f0026) (w 0x38c2474521854e 0xe3c43d861e8c2b 0x5ac31e46178a22 0x14da31bc46d0342))) (q (q (w 0x14a4059464b82ce 0x161a059c28d0a32 0x185c1a045298c2a 0x14a404d80490af2) (w 0x2352027c615009e 0x10aa1a0c09b080a 0x11ac19285210642 0x1e2c01d82cd08ee)) (q (w 0x3b40cb8117008a 0xb361c88369052e 0x91c23bc0dd091d 0x159a247c19304a6) (w 0x186c3c182cd0296 0x17a41c88369052e 0xa9c2e4864e859b 0xa5c24785e9059a)))) (q (q (q (w 0x13342648349068e 0xf6c1c8836306d2 0x94c07488aa859b 0x13c1668644891f) (w 0x82a166c5fd0682 0xaac306420b8e9a 0x23443b484c50683 0x32c089846d0862)) (q (w 0xd6c2df83db0a22 0x228a30ac3930c2e 0xdb431b465384be 0x18f4353809b08ee) (w 0x804137825708da 0x17d41c986530bbe 0x13c1b582cd0c2a 0xdb6024862b059b))) (q (q (w 0xdb41ca86ab1071 0x3e402482cd0c46 0xd1c1b0436d809e 0x35c1b3447787ae) (w 0x4c004800f0526 0x18de24a852105ce 0x8d426387df0a01 0x19ae2628360898f)) (q (w 0x208441f802d1165 0x3341c88213049e 0xf6c43683408cf7 0x1a1604580d68683) (w 0xd02343c39309b1 0x13143064691898a 0x1104281882d0d27 0x1abe11380d50d47))))) (q (q (q (q (w 0x156e100855b0341 0x1a42357c3db0d5d 0x1ade1ed86130ed2 0x1b1e1c783db1119) (w 0x11de27287c508ed 0x110428184450d25 0x226c306444187b6 0x11161ed85210c6e)) (q (w 0x247400782e70525 0x18341808485098a 0x11161ed8521088a 0x12161c784410b7d) (w 0x199231bc833099d 0x140a332c747096e 0x207c2d6466b8cd6 0xc2c10784828d27))) (q (q (w 0x79617286bf03ca 0x1422172c24f0f75 0xcac3f744838942 0xbd4178844c8a13) (w 0xac43764335866a 0x1afe1f88664889b 0x1c0606683910c3d 0xca40c4801b0395)) (q (w 0x6e37287410342 0x72e0be82a708a5 0x1ac41fb83f303c9 0x17a407c828d0656) (w 0x9bc32285fd0c9e 0x1c842be41e588ea 0x7960f286b30bbe 0x13141a082d5081d)))) (q (q (q (w 0x1adc22588d10852 0x193a1f9c39107b6 0xfcc1fbc51108ae 0x16fc2c343f386d6) (w 0xfce0f2847507e6 0x68208ac4110229 0x154327816b0402 0xfdc0248115118a)) (q (w 0x4560f283f308ea 0x195c1f9c4750b7d 0x17f208ac1e5022a 0x4560f2811507e6) (w 0x18f20f2c7210b0d 0x18fa1f9c6b308ae 0x7921f9c3f30d66 0x4541f985e90e02))) (q (q (w 0x103e357861e87ef 0x4541fb838f06b6 0x115c32b411587e6 0xfcc08a85110c9e) (w 0xfce3598644822b 0x13c1c980c706dd 0xd7c263436f8756 0xf963f1880f07ca)) (q (w 0x28c06e84050535 0xf94330851f0f42 0x15f415782510fea 0x18241b7859b009e) (w 0x177c31e85bd0c82 0x4541f986b30d0e 0x1e3443c852a8147 0xe4c11a8873099a))))))) (q (q (q (q (q (q (w 0x215c459429b819a 0x13f43418369099a 0xe4c066829b04f6 0x28c08a8727059a) (w 0x28e1f9825707e6 0x13c2be80551031 0x4542ef82010146 0x13a051c6b307e6)) (q (w 0xd6c30b86af0c2a 0x4541b58511071e 0x7942f4429b8146 0x28c33d829b03cb) (w 0x4540518411059a 0x45606a879c8147 0xabe1a2838306f1 0x2394166c3f10a1d))) (q (q (w 0xf96284864086df 0x1a642f28201095d 0x11ec23c83890a22 0x197a1f9c6350cb6) (w 0xd621f9c3f308fa 0xfcc1f243f7897e 0x18a41dc80b287cb 0x2ce146851d0a8a)) (q (w 0x24c1328133024d 0x8fc23241278a06 0x139409388a88267 0x49e34f83d3085a) (w 0x126c43d88370c65 0x140c27f848703be 0x139416c81270c72 0x1241e98429064a)))) (q (q (q (w 0xebc132808c87e7 0xf4c27283470f82 0x21ec3d68626811b 0x188431584290c26) (w 0x13940938503011a 0x2361f983d3085a 0x49e0b08163099d 0x9962f880490be5)) (q (w 0xe0c13880d70f81 0x180444c43af868a 0x9c4222840b055e 0x6ca1f9c3450706) (w 0x2d2032c69b00ca 0x57c20040b5853a 0x16d2200c43508d6 0x115e2dc844b8092))) (q (q (w 0x11ee4008049117d 0x11f6189800f0585 0x4c173828f03cd 0xccc0e088bf001e) (w 0x126e205886e8383 0xa3a25fc4090119 0x141a263c0f501e6 0xe8c1f744fd8a2e)) (q (w 0xd821d1c36906ca 0x14ae290850987b2 0xd3410d80f30131 0x184e26683788133) (w 0x18562d587b70c59 0x1cdc4388421007d 0x188407887bb048e 0x95c1ca87f50c2a))))) (q (q (q (q (w 0x8242e046158426 0x1d340a882d5062a 0x64401f834b081a 0x1cdc4388885116a) (w 0x91c3d08711018a 0x1eec12b821301e2 0x3e431083cf01e2 0x188a18ac61504ae)) (q (w 0xc5430a85c18d66 0x185635983ce862b 0x228c31286a70bb5 0xc542f882570efe) (w 0x18a623684508c2f 0x185c1ca85c1079d 0x6821e7c09b01f2 0x3e430a811b008a))) (q (q (w 0x8040b583cf04ae 0x10fc31685ab0c46 0x11c42ed846d0c4a 0x18821e7c3150be2) (w 0xcac1e780f10e2e 0x10fc31685ab0c46 0x11c423685db0c4a 0xa2a1e7c3150be2)) (q (w 0x6ec0ca85b103ea 0x1acc39586208b63 0x5042ed43cf879e 0x18b43bf8625087e) (w 0xf3c31185ab072a 0xf3e18a85f104ae 0x17060ff80530341 0xc5618a81210be1)))) (q (q (q (w 0xf3c26f87890a15 0xc5431185ab0c5a 0xdce1588372862b 0xf3e18a87210af1) (w 0x1994316851b0c4d 0x1acc31184050f6e 0x22b21e7c3cf0bb6 0x162a28dc25508e2)) (q (w 0x64c0d8827700c2 0x88a13bc48f04a6 0xb842ea41c7838e 0x119a170c5f10dde) (w 0x115a30ac15f02c6 0xa1222bc35b08b6 0x173c0e481c304ae 0x23d43a742858ade))) (q (q (w 0x70c3b2456f88da 0x57c0b1846508ce 0x197e12788b28c2f 0x3c40e7884d06f9) (w 0x114a1c3c387068a 0xd2c173467b892a 0x28605084d285cf 0xe02269c3f10a81)) (q (w 0x57439a45418586 0xb9c411468382c6 0x1c008846b0572 0xb9e0b1815f001a) (w 0x16b214dc29b0895 0x26c05582b3117a 0xace07c815d02c2 0x1bb2225c76508cd)))))) (q (q (q (q (q (w 0x10c2343c285053a 0x35c34fc2f9026a 0x21d40f3840f0d6e 0xb9c1ef86870aa2) (w 0x18742e984570a22 0xa1407c82ad08be 0x152c30b84710a92 0x1b242de83890ade)) (q (w 0x440af81630386 0xd62173c00d000e 0x16d419c83b10566 0x102c15783790852) (w 0x14440e184ab062e 0x58c2358389050a 0x20ec2e942af82be 0xb9c235849f055e))) (q (q (w 0x185c23885490402 0x58c0af856f0a96 0x4436485bd0386 0x20ea157c00d000e) (w 0x152c24f85490402 0x57c0b181c30ade 0x15b400680070022 0x340af8163055e)) (q (w 0x174c2b6829a85cf 0x57c006856f05ce 0xabc2dc81c302c6 0xd4427581268387) (w 0x49e0e4801106a6 0x1a4c11880d30505 0x7240ae8161037a 0x49c2a882510b5a)))) (q (q (q (w 0xb7c2e9843f0b5a 0xb042a5829b0a92 0x1194235846d08e2 0x57c15785b90386) (w 0x34003801102c6 0x58e052851e824f 0x49c2ac876b0ba5 0x70e00680070022)) (q (w 0x111414081350b85 0x11d422084770d8e 0xe3c28882510b7e 0x89c242429b87b6) (w 0xe3c288840f0d8e 0x16e435f842c855f 0x11cc06b86db026a 0xa1407c86c7090a))) (q (q (w 0x1c00881270ab2 0xf6c1c78511001a 0x16f40e18457055e 0x4d435142e78d92) (w 0x187c35b80d70862 0xb9c14d440f87b6 0x440de82af081e 0xa1407c81c9000e)) (q (w 0x70c2888457024e 0x49e36485bd071e 0x70c14282b30445 0x16bc0b581270b6a) (w 0x3400380110a96 0x6f412a85a8837b 0x70c36485bd08ae 0x1541598102837b))))) (q (q (q (q (w 0xe2426a84730a92 0x49c2da80490aae 0x1b242de8511037a 0x4400680070386) (w 0x155c1c487f5050a 0x144409385b50092 0x3400380110386 0x1c30d86c90b7a)) (q (w 0x103a006c00d0022 0xe241bc41278706 0x70e2358558837b 0x70a0e4c38d09b1) (w 0x8fc287849f0942 0xe241be829508b6 0xa4414981bd07e2 0x24a423541c3801a))) (q (q (w 0x1dac2878559093e 0x3414882950402 0xabe238858a8537 0x152415787a30ab1) (w 0xfc40e185550536 0xb8c3648533037a 0xa4c16b82dd0522 0x186a0e1c61b001a)) (q (w 0xb5c0e18577071a 0xa6e00682e305ba 0x54e149829102a5 0xb7416b81c30aee) (w 0x70e14d800d05c6 0x27604e80a90a45 0x119c23181f10955 0x7c61c283648153)))) (q (q (q (w 0xaba14dc3dd06c1 0x1acc40042af801a 0xb5c16e82b38386 0x1dba173c00d05c6) (w 0x11cc121854b030a 0xd6c1c785a71062 0x84c26782e70a66 0x542a882af0ab2)) (q (w 0x2004149829504b6 0xb8c16b82dd0386 0x2192157c21d001a 0xb9e41884eb038a) (w 0x11541288213099e 0x202c2674441852a 0x156412882130efe 0xa541c7860d0882))) (q (q (w 0xb8c1478293055e 0x1acc2994441801a 0xb740e188010882 0x110600682e305ae) (w 0x110423d82af05cd 0xb7416b82e30386 0xa4c10984cf04a2 0x2022173c295001a)) (q (w 0xb9c05484eb08da 0xa541288213099e 0x11ec15782930522 0xb5c17181c30882) (w 0x1522157c00d05ba 0x7643b340e781ce 0x13620ecc1e108a6 0x1dac2aa41e1872a)))))))) (q (q (q (q (q (q (q (w 0xb740e188010092 0xb9e00682e305ae 0x39a220c4330dd5 0x1242aa8547087e) (w 0xb5c16e81c31002 0xabc2d7800d05c6 0x1fec236865c81cf 0xa54173855901ce)) (q (w 0x70c4008049051e 0x3417182d705ba 0xec433e855481cf 0xa3c1c783610c1a) (w 0x39c2a8800d0526 0x39c159853281cf 0x3417182d705ba 0x102443e40e78c36))) (q (q (w 0x133c1d68012852b 0x1fca157c4350572 0x10d40be81cb1142 0xb8e38d84528567) (w 0xd9c26283470825 0x18ac114822509ae 0x9b2173c049009e 0xb9a1a3c8cf0692)) (q (w 0x73420084a90a42 0xb9e2e784e709ca 0x141428083db0a2d 0x186c0cb8467088e) (w 0x5f421a82e70e46 0x23fa173c22502f6 0x93431c80f9009e 0x104c39085e88827)))) (q (q (q (w 0x6340b844138c72 0x1464291852f0a6a 0x404018801901be 0x1543a081a10206) (w 0x12dc37440198402 0x3b42c240df89de 0x3a4076855682e3 0x21e42248364831b)) (q (w 0xe3c363861e86cb 0xbec42084d48893 0xd8c1b48679098a 0xd5e268835688af) (w 0xe3439681a70235 0x11b43da41a784b2 0xc16016830484b3 0x1ee042831900f5))) (q (q (w 0x32c01087b30609 0x117e1a281f08633 0xd14016802903e1 0xc74190837e83e3) (w 0x11c018810089a3 0x135e15c87548063 0x4ee04580930275 0x1fc12581a300d1)) (q (w 0x75c3a6800b00ea 0xa041d7854d029a 0x1b0432184e7026a 0x1f041ed84ff0a0e) (w 0xbc416a8271105a 0xdf40f3834105fa 0xc9c4744069868a 0x68e20488a8829b))))) (q (q (q (q (w 0x1cb2140c4350c51 0xe4c08c42f1871a 0x29c28f434184ae 0xa4047829089df) (w 0x1742e085688053 0xa5c2e4408f8bd6 0x23c08f842506d2 0xc6437a85ff02d6)) (q (w 0x23e1ad85eb072a 0x13341a488450525 0x3e4142808f101a 0xd6c328839509b2) (w 0x26c46a8688811f 0xd6c329877f011e 0x1e8c32c408f872a 0x23e1ad8405011e))) (q (q (w 0xe5434688b50f61 0xc66047863a850b 0xe5426c8903050a 0x32c05d855506a6) (w 0x61434e451786b6 0x10940228363033e 0xe5426c83410236 0xd0407883188683)) (q (w 0x145c1a985eb0402 0xa141c3431986b6 0x228c047863b01e2 0xd4c1ca84d90632) (w 0x2bc46a408f86b6 0x1a140d142858b4a 0xf441c1836310da 0x1dcc08143198696)))) (q (q (q (w 0xb5416f83ee8683 0xccc19886a4870f 0x42c189837e87df 0x145e20585c30852) (w 0x784288876b0bfd 0xb641f0806e8a33 0x17e412b877e80df 0x13d228cc3950a32)) (q (w 0x542ea44f5878e 0x148e30e85f6802b 0x23f228cc8fb0a32 0x61c185452f816e) (w 0x101c3ae87ff095e 0xc2e100850f07fe 0xdd42d887650515 0x35e00180d68a6b))) (q (q (w 0xd022a3c6851019 0x11d426a434187c6 0x14441a982650712 0x66c21c84550bfe) (w 0x16ba2a6c6c90bea 0x1a413880f501e6 0x28c1c7835b0be6 0x14640cd854d0be2)) (q (w 0x17fc36485f50a22 0x2fc342454d8872 0x9c40348449024e 0x1a622d83890a22) (w 0x17fc28883890d31 0x15342ea86c90bea 0x1adc4458664824f 0x17cc132838f07b6)))))) (q (q (q (q (q (w 0x17fc2888439024e 0x1ea2093c6c90bea 0xfbc2af854d8406 0x19941f8808d0852) (w 0x17cc132838f07b6 0x1b242fa85ff0a22 0xfbe25f83f284cb 0x14c40d086a1095d)) (q (w 0x2761008103013a 0x13fc1f9c4dd0ce9 0x624025809c895f 0x11543e885ed0dba) (w 0x17c42b985d500aa 0xe2426a847307de 0x144409385f704ca 0x17fc36485f50a32))) (q (q (w 0x524218404b8b5a 0xb8418883250abe 0x1bbc1a081030ee6 0x15cc2ea80550be2) (w 0x21ec26a806908e2 0x17e402785f30712 0x17d428c85110096 0x13c2025c5ff0d92)) (q (w 0x148c025409d89be 0x21ec3b585f8824f 0x12a093c04b024e 0x21a2132c5f90ed6) (w 0x14ac35242e1857e 0xd8c43683f48623 0xc441e881a3052a 0xc461c1834509ae)))) (q (q (q (w 0x11e02680470a39 0x1361c2834506f1 0x22da1a0c4a10901 0xafc1be437985aa) (w 0x86c079824686fb 0xfbe06587c287a3 0x145402583110a45 0x99402584ed024e)) (q (w 0x1a340458290824f 0x17f2188c04d1102 0x2c06b4127824e 0x49c1c285fc81af) (w 0xfd615387f8824f 0xe1443683111029 0x7cc03a4455868a 0x20c0a2807083e7))) (q (q (w 0x7d4255407180fe 0x14061806e828b 0xbf4154406f828e 0x12243654027804e) (w 0xdc2a840c3853a 0x7a217ec08b003e 0x1bd20ebc26303ae 0x64c126847102b2)) (q (w 0xf3c310415982ea 0x93638780fe83d3 0x17cc2bd80a50b31 0x8ec0a28464879f) (w 0x12061098097045e 0x84c117823f0a4d 0x14760fa824a89af 0x1202291c19502b6))))) (q (q (q (q (w 0x119c125831d04c6 0xd242628213086a 0x120604a8091069a 0x84c131823b045d) (w 0x9d411288ba8477 0x6fc21a80970cce 0x2541a68349098a 0x8ec2408464812b)) (q (w 0x24621a8091012a 0x2560e2843511ed 0x22c33382291175 0x99c135809509ae) (w 0x244267826d09ce 0x2461098435037e 0x25631584f50b45 0x77c11980c10a79))) (q (q (w 0x6540e6817b089e 0x2440088213086a 0x22c0a2824a812f 0x1194233831d0426) (w 0x8ca112c435012e 0x77e0bd844f03be 0x73429180f30581 0x119418e822503be)) (q (w 0x44048809708ce 0x4610984350016 0x2460be853d0f39 0x119c054819705b9) (w 0x84c21a80911226 0x148c25540918022 0x119404bc041057a 0x10d4109819708ce)))) (q (q (q (w 0x15440248556844b 0x8ca112c011044a 0x1d4429e85230cc2 0x84c21a822502fa) (w 0x2460068091049e 0x8cc24e82750399 0x113c29e82a503be 0x65c148817d08a2)) (q (w 0x1194231815b02be 0x57e0088213086a 0x10d40bd853d03bd 0x65c22541df8426) (w 0x2a2112c15f086a 0x10d4112829105ba 0xa9424e42258022 0x8940be8451089e))) (q (q (w 0x2460ef8091086a 0x12a4291858d08cd 0x84c21a8091032a 0xa3a048c00d02be) (w 0x5f40afc4510e32 0x119423181970522 0x2440068011086a 0x57c0be80e6844b)) (q (w 0x65c04b846682bf 0x44109843502be 0x2461128091001a 0x3421a801102bd) (w 0x57e15f85a0812f 0x8cc22782750939 0xa3c0158089054a 0x5f40e14225886a))))))) (q (q (q (q (q (q (w 0x77c0e6822508a2 0x84c2338615032a 0x2440af80970022 0x13ec24e4225886a) (w 0x8cc004834b099e 0x1144227853d054a 0x84c0ef829102fa 0x10d40af80970022)) (q (w 0x4604882250572 0x1c0ae86831105 0x2440af80970022 0x8a404c4007886a) (w 0x2461a586d88023 0x5f400482a50cf5 0x161c37685e8812f 0x23c42f44099852e))) (q (q (w 0x114c0efc1650b0e 0x4c12784950132 0x24404b81c307a2 0x11bc2368213086a) (w 0xafc0038461055a 0xcbc16540978572 0x159c2c380998faa 0x1c156846d044b)) (q (w 0x133c09184ea8477 0x3cc1a680bd0a4e 0x1912091c213086a 0x1e4c2c385e90dbe) (w 0x8cc13982d90256 0x48c148817d019e 0x11bc23682130476 0xafc00382ad001a)))) (q (q (q (w 0x254331412385b2 0x114c095c487012b 0x3cc148817d054a 0x11b410984350496) (w 0xafc0038461001a 0x4aa11dc0970246 0x25c091800708da 0x5f415284528247)) (q (w 0xd3441884ce8257 0x10d4091812b0386 0x25c16c82bf0426 0x228422941238476) (w 0x5f43ce83770056 0x84c21a83d11226 0x4ae0038461001a 0x161c2f488f90a3d))) (q (q (w 0x4f40a482248477 0xdec1cc874d0506 0x1fc42f44225847a 0x89412580dd0b0e) (w 0x8cc1d683a50752 0xd2c013802b099e 0x5f4004845309d2 0x11bc2368213086a)) (q (w 0xae40038461055a 0x89604b81230256 0xd34157801108a5 0x10d411281c30552) (w 0x48c09582bf0426 0x2f404a4011812e 0xa4406780948257 0x111c45082330256))))) (q (q (q (q (w 0x84c0918011090e 0xafc003800d08da 0xf440e14011812e 0xafc0088219049e) (w 0x18aa008c00708c2 0x244a04ac00708da 0x84c10c824f122a 0x15ec05380fc812f)) (q (w 0x13ac34a80490b32 0xac171412384d6 0xa440be80cf06ee 0x20cc26781230116) (w 0x91c16080dd05be 0x84c21a82430ec6 0x1c0068461012e 0x79431c402b8022))) (q (q (w 0x4ae237846d0247 0x25c23684130b0d 0x2540158011001a 0x4aa008c00708c2) (w 0x1c0068461012e 0xf443ce89128057 0xbfc00440958426 0x25e1fa81cb074a)) (q (w 0xa8c1b383e70251 0xd1c15783ad03cb 0x25c14880f3119e 0xae41a284bb099e) (w 0x10d4008802b057e 0x792008c00d0426 0x13f2015c3ad068a 0x4a413f849707d2)))) (q (q (q (w 0x4c190840109d6 0xe041d683830056 0x3cc46783470eb2 0x133c008800708da) (w 0xae21a8213068a 0x8cc27c82ff1141 0x25e1fa817d0396 0x11ac12583210289)) (q (w 0x79607a81970702 0xaa04bc0d5012d 0x79404b81c30182 0x84c21a8345099e) (w 0x9ec119402b8022 0x65428e409782f6 0x3410981cd0802 0x9e409441e58022))) (q (q (w 0xeb40f2817b0466 0x30410988cf068e 0x1002094c4350e46 0x89613381cd0f3e) (w 0xac09480e90245 0x48e003846d08de 0x4a627582df0955 0x73424584a90bdd)) (q (w 0x139c04b82e70802 0x34109843509ca 0xac31c824f0022 0x18e204bc00708da) (w 0x11b4331802b0f6e 0x84c2678097000e 0x8941174097886a 0x10d426780970e12)))))) (q (q (q (q (q (w 0x25e008800d0426 0x7343cf824f0255 0x1c00682130802 0x1a112c02b0022) (w 0x1262095c02b0256 0x12ac235423d82f6 0x71416a8011032e 0x10d4151823d044a)) (q (w 0xa4c10c812a84cf 0x48c006809704ce 0x4ae0e284aa812f 0x122c133c8ff0c71) (w 0x4ac0e6879f0452 0x35416b819708d6 0x342368213012e 0x48c0158011000e))) (q (q (w 0x10d4151823d05aa 0x4ae04d8102812f 0x18e4114c4050a1d 0x4421a846b093e) (w 0x65c003846d0056 0xae07687948023 0x8cc24b82750449 0x3540be81cb0566)) (q (w 0x10d404b801101ce 0x39a008c1230426 0x84c10c824f0056 0x9cc13c81e4812f) (w 0x25e05c80968247 0x33e05e80cf01cd 0x93c30580970f75 0x25e003846d0432)))) (q (q (q (w 0x1c236846f03be 0x8cc091823a82fb 0x44315821302fa 0x1c236846f012e) (w 0x25c3f885868023 0x1c236846f0bd2 0x3fa008c01101ba 0x4ac00840ff81ba)) (q (w 0x17a404b858700aa 0x1e003846f08da 0x15ea008c09b0a3d 0x18e204bc5790092) (w 0x632091c62b0092 0x574014412b81e2 0x5f628886c68053 0xa520c6c5110909))) (q (q (w 0xe3c14d41cb8696 0x796288844883bf 0x702112c3d708ed 0xe2c28b41c18662) (w 0x8f621a856e8477 0x1d2135c29d06ad 0x7ae042807d03d6 0x9b62a1847f0a75)) (q (w 0x9ce2c480ab0bfd 0x1e6a13ac00901cd 0x3cc2a042798376 0xe3412c428f8016) (w 0x2fc44b425985e2 0xa4e19986c2817f 0xe243bb849b0862 0x89422242958292))))) (q (q (q (q (w 0x3442e188c5081e 0x189c1c780bf018e 0x144414a86330092 0x70214ac14907c6) (w 0x5241f184310eee 0xa6e28886568383 0x52402486330eee 0xa4e1988292855f)) (q (w 0xabc149829b0861 0x195a149c14907c6 0x12431982930712 0xeac14a84568527) (w 0x189c32b8511071e 0x2352149c3e30526 0xfc41d388770136 0xf8c2e1842d0d86))) (q (q (w 0x14441d585f9071e 0x18cc02486270cae 0x79409a818c852b 0x14443b482950d6e) (w 0x1243138657071e 0xbe415542958c66 0x34409a866b031a 0xf8c28882950862)) (q (w 0x1243138657071e 0x189c32b81e50c66 0x1a7a14ac6330092 0x205420586c30ed2) (w 0xf8c2e281e708aa 0xa541c48511097e 0x10a41f8850c8537 0x6f2157c51105ea)))) (q (q (q (w 0x1b0c205842908fa 0x141c26284dd055e 0xf8c09a82af8b66 0x144414a8389097e) (w 0x9f446a85f88567 0x10b436183f10ba2 0xf8c04d82b30b86 0xa541c48511097e)) (q (w 0x4f404987b48567 0x24e1c4841f0262 0x24c44882c30379 0xbd417b84ff098a) (w 0xe2428884bf07c6 0x2ac46a409385aa 0x10a42c0813d87e2 0x14441c483e3124a))) (q (q (w 0x189c13e85f9052a 0x144373429b8536 0x102c189858106fe 0xa6c04986c30476) (w 0x12fc149856507c6 0xa5422d83890a22 0xe2425f82af0566 0x195c14a83e30a22)) (q (w 0x6fc0e2820880a3 0x10b4179842e8127 0x826163862c838b 0x17aa149c7790cc9) (w 0x18ea104c63b0412 0x228c32c82938526 0x8262f58209071e 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555024665588318212),(3,15504023733),(4,119860593524869),(6,163),(7,119860593524871),(8,9999556633),(9,119860593524883),(10,810695767387177000),(11,26391030702085),(12,30831298140837240820277273),(13,140212952225269697563967479465603697360904),(14,515044718053547161499015979150),(17,7969880750134456926341),(19,14228693133),(20,896314743211597958),(21,1040432680938971271),(23,6308446215),(24,2617450503),(31,7969822193993922060423),(35,1787965337627672585),(36,16979255381),(37,136901278269492),(38,1121518367436087494),(39,1139537711398584407),(40,1139537164662710374),(50,574459795310133834047684739206),(52,626472923923402155504591863960),(55,1013422626637553797),(56,4219246330294658315468693994274948),(61,7637744768020833730696),(68,108312969494662),(70,9445872500154973249752),(71,9187491975733852708988),(72,1139534965237276850),(73,12550807720),(74,567041525098141355406720778388),(75,1139528367697231896),(76,1116971877122908177),(78,1024108),(80,14647097636781151133702),(81,1139536064345866327),(84,1044962122311254214),(88,626466576767606675387157069981),(89,20771337599837721755763337266649415684),(90,59380540940373),(95,990910679572783251),(97,68726255427604),(103,99516339626118),(107,810733705035423879),(111,563009333827960917),(114,76471347307691621823561876),(115,9798992004),(127,83014805782536),(131,8412399873894725648404),(138,8449568153646822473861),(144,794677),(145,139104865665236),(146,9224371956933029240979),(147,118211795648564),(148,1135045110847193262),(149,84122774044758),(152,66498963579883003948712076),(153,8781695141208057651351),(157,6936696433976968110220),(158,122601251184665),(160,136904701575337),(162,16040706239),(166,307041169819187842249151496220),(169,65289927088808932613865604),(170,968375086901174407),(171,954848893044170887),(172,1121523312956350597),(173,1071984270167023791),(175,1044962122311327879),(177,29139809837081),(182,55528894341140),(183,13356277768),(184,99517144965255),(190,9335174023513430990996),(191,810742502202318980),(192,1026915284316102788),(193,1026919682631049348),(197,32038674249289998237229062),(198,9335174023513430991036),(204,1035923583082487942),(209,1013430327178879126),(211,616559126005406216957765795988),(218,950360688592978068),(220,1806001728584532012),(222,9187491980683735875782),(224,633901772974213054940499288148),(225,118207298977924),(226,9445746397715736666272),(227,8707894651363543916564),(228,140754200223897),(229,1013430327178879111),(230,102266259734690),(231,122060220833945),(235,105016045478050),(236,567044850418962585529831628948),(237,98967322140813),(239,9187491975735597891741),(240,140754200305817),(242,1139547610023633044),(243,1139534415213011140),(244,136903560691796),(245,62871743399174749788635270),(246,1044962122512343215),(248,1121514519010779269),(249,113262516625542),(260,76171514127697921614774312),(261,12819243152),(262,12012920852),(266,6936804533563708219540),(268,125906229338245),(274,77380587557302186171629781),(276,901207),(277,9298122851645431390230),(285,77379554481079565893968025),(286,1121523316177617062),(294,756683903913345044),(300,75264081848169861055955091),(306,136904634171444),(307,16913465558),(309,55531511914532),(310,302089409440617830573041729580),(311,136904768659609),(312,1139534415213011077),(313,9297969744653746610197),(314,981897982155833478),(315,8560329674634894262425),(316,138551150108828),(320,1121523316177797284),(322,9297861642867513663541),(323,32039855016569794759639046),(325,8781695141205238923414),(326,548888),(327,8486502191235264528531),(328,896305396087570564),(329,138552827412583),(332,7382818854),(335,15089819494548301324294),(336,55531041890329),(340,116561924366468),(341,125358017388676),(346,56631425810439),(347,15053002578593220976646),(352,117661570228358),(353,126457663250566),(358,1826926),(359,12839492374438441771036),(360,37480242610808752970268700),(361,8412724156710349348905),(365,5369356336),(366,932334193106534532),(368,1040450275608535175),(370,99516071198868),(373,126454307201052),(376,1121523864993964185),(380,1153060606586691772),(382,954846144130785364),(384,1139529467276009619),(386,990910679572848773),(387,1134991228871409788),(388,37782953658532082238308398),(389,495452590638121001),(392,75263823593770421912248452),(394,136903425990740),(395,16040730798),(396,68010157995618205814718616),(397,972895731106570390),(406,1134986279256858705),(410,8560320698775747829966),(416,843846),(417,56630687506451),(423,69521167678161807784345734),(424,981902380739747986),(429,1139547610023633080),(434,8597155632980245651604),(438,1139537711398125655),(439,7969961814928622010478),(440,125906699329705),(441,56631157776406),(443,846777897163571333),(444,15034212557),(446,8523368657784918950023),(451,1135030266232430748),(465,623989487615682896509439017108),(471,626465669888815059372287918226),(473,633901773084934034738583503005),(477,123156577312808),(479,6198808653876867432469),(485,2150173130585465956269840052797468),(486,55531176370196),(487,7896017197252722999317),(488,118209849376915),(498,876630),(503,7969952822022145908869),(505,2056295),(506,8449599695888791535749),(507,50583239565332),(508,70126147164368727669645445),(510,68010121075103512023670824),(513,1677885457),(526,9335178524913900683425),(539,15436906723),(541,1026920227352682521),(543,68726255165481),(544,68726389776452),(545,68726255288356),(546,42540427881791579919349884147113296024),(550,463918594938707993),(554,9187478468785342161058),(557,1139547610023649464),(559,1121514519011033236),(564,1071984270166769833),(573,9335034403677772824780),(574,1035947775090065607),(575,999471),(577,6912958551),(583,127004935659667),(585,307042076661112988414421516332),(589,77379554463065167384281233),(590,138554371571884),(597,16040706222),(599,1153060608667254887),(601,9187519004480455909527),(607,9445872500154771898583),(608,55531042127892),(611,968382232652865668),(616,1076479072627450006),(617,972895731105652807),(620,140754200232089),(629,138555311210682),(631,46731995881497),(633,68727664713757),(644,8302007727800893153476),(652,1121520014354227252),(653,1121523312151003272),(655,2751668244),(656,1031444175731146949),(658,140754200338601),(660,16644243543),(662,7382769712),(663,75263934134592488791523475),(665,1008926177124515936),(666,70126220910809875941359782),(667,1783483730447679532),(668,2515281263158786803703400460992540),(669,1819512527466643500),(671,139100368904345),(673,14942340130748496445506),(674,14610298737421724516418),(675,4624924244112600478662396315099268),(676,756685010740740136),(677,1026900988382969956),(678,843793),(681,1153058408100200601),(682,1134987379439861884),(685,83572547723300),(698,136901949825159),(699,981897982155882520),(705,1139534415614607388),(709,70126220694607953212260484),(712,810733700538114069),(714,76473819184912146277613718),(723,136904768684201),(725,139104932864153),(731,10133643284),(733,10134659097),(735,1139547610493493461),(737,9445746396616225054880),(739,140754200363177),(740,55529901039657),(741,262463237560086321246666539012),(742,46732801155080),(748,68915560935102388437680265),(755,1135008823070654488),(759,136354073264332),(765,29140078370836),(768,122060287959187),(769,887298197302730884),(771,68725181423645),(775,1044962122311188649),(777,999917878962077875),(781,136349240836228),(782,1024101),(795,75566202636138020875944087),(805,119687567112829833253822501),(806,76170886956420413016080517),(810,851279847053607069),(814,9298203974172413624516),(815,959366238378950809),(816,1139514621721690274),(819,104465954152598),(820,1024094),(821,77380587498748243787415740),(822,68726255427620),(823,51683221217348),(824,46732801359897),(825,1071984270166614182),(826,999527),(827,1139534415213011092),(830,1024092),(831,382821912922996744),(832,60480052568134),(834,6641530511650326749316),(837,262470492037476332793191841836),(838,1121518367436087446),(839,7859069664260307075112),(840,76473819383094722090934476),(843,1153058409173917865),(845,8560118009301034123397),(851,55528894308372),(852,8389435484),(853,1121512867863625752),(854,136904768684213),(857,794711),(858,8389402653),(859,77380587534781988810170577),(860,2150190453584585897409895756611588),(861,6912868393),(862,1135026966690889852),(866,101167217803412),(868,97),(870,137454121795771),(871,794716),(872,8389402709),(873,1139511872942481555),(874,1035926876180766772),(875,1139511872942481541),(878,2751774745),(880,5838675976),(881,8389607525),(883,10133643272),(886,38487470710809),(887,1026919676791791668),(888,103366442524836),(889,136904701190294),(890,136901345706132),(891,563000536660877337),(892,54407860551667615931891737),(893,1040432680939102358),(894,8389435460),(895,981897982156013608),(897,436895897662758932),(898,1810529),(899,136901815607429),(900,828761849185280148),(901,6510256157),(902,12416524340),(903,92368640614409),(906,770099),(910,68725651185684),(911,8264952076524132671509),(912,5838807065),(913,137454121820307),(914,62870046267194771252543621),(916,136904768684185),(917,136904768675993),(919,76169374120719644240347284),(921,140754200363189),(924,972895731307806868),(926,562997787881807901),(927,1121523864994226360),(928,26391030841369),(929,7822122132367738052740),(930,1153058408905760952),(932,562996688168656916),(934,1564845),(935,1121523316177813670),(936,117657945956485),(937,1135012122142802076),(939,1013430327178879174),(940,118761685827731),(941,136353871487108),(943,8389304349),(944,99517144924293),(946,16040648878),(948,9445872495206566863053),(949,1024103),(950,7969961814928219381896),(952,65288783476258500376731781),(953,810733705034899477),(954,8389509214),(955,77379554476576516559077533),(956,138552827412575),(957,576949881743031782161312530582),(958,7969822190145161576581),(959,1121523316177961144),(960,8449437547608159789189),(962,1040435979876712623),(963,1013431976379195542),(964,126458065182804),(967,8389451870),(968,8560320698771720708229),(970,1040432680938946695),(971,6912925734),(972,12819341486),(974,8449437547608159715461),(976,101167217893526),(977,843870),(979,6912868400),(980,6912606225),(981,1121521663688900758),(982,843863),(983,7248601136),(986,1035946675980648595),(987,1024087),(988,97318457376933),(989,101167217688724),(990,1026939476591943827),(992,9335065929974743187604),(995,1024110),(996,1130533264211607716),(997,9298185902040080334868),(998,125355601207437),(1001,76473782489603825087250604),(1003,7047444454062500708488),(1004,999917878962077831),(1005,68726255525936),(1006,454914145603788825),(1008,1153058408234655928),(1010,1126026365982359730),(1011,1130522268155822230),(1013,7822122094977765023765),(1014,6913040454),(1016,2751668246),(1018,140754200232117),(1021,1026940575633997924),(1022,76170185763930494244798588),(1023,901179),(1024,981902380337037398),(1025,9150584978438899777668),(1027,67103352950408152362049574),(1030,8412688192243149996164),(1032,9187505472788638302376),(1034,1121517267924459668),(1035,91812442480648),(1038,1121513417351659653),(1042,69823657410009289765077124),(1043,56630687973398),(1044,901217),(1045,843873),(1050,1134990677303287831),(1052,1139547610023657656),(1057,4624924235346818366299457996398740),(1060,999917878962176153),(1061,7969961822626411495577),(1063,69521204589670402033369222),(1065,55531511914516),(1066,65289927187891973176492167),(1068,103366241099924),(1069,68915560935102388437680260),(1070,1121526065091354820),(1071,972895731307823254),(1072,7859128219301800099880),(1073,1121523316177813639),(1075,1153058409308528824),(1076,972895731307823239),(1077,1126026915805282482),(1078,990910679573217413),(1080,999917878961823879),(1083,9335174021313602404500),(1085,1153058409308528856),(1086,999917878962176135),(1087,999917878961578119),(1092,46733204037657),(1095,1139528917520195737),(1097,8302007727800892760212),(1098,968373436022988947),(1102,1117016417277452433),(1103,901137),(1105,1121523315305283753),(1106,7382630441),(1107,9187469458837173674137),(1108,999919528296767638),(1111,68010047175511386971357332),(1112,1826919),(1113,7859141737249454194841),(1114,7969961814927749488775),(1120,64381498707634834069553192),(1121,136904567357609),(1122,1153058409375604949),(1123,71335183677961894102401192),(1124,127008962560169),(1125,1121513417351659677),(1126,99517547618454),(1129,1013431976379072665),(1130,6308667412),(1132,454892702644117512),(1134,76170886956420412948971652),(1136,884783),(1138,8191327264456402321558),(1139,9335174024058354057312),(1141,97318457409577),(1142,26391030824985),(1145,55528894308377),(1147,1044962122310992038),(1154,8264843990133075779605),(1155,9335174024054931456024),(1158,5839167513),(1161,7342632901535245418628),(1165,22541666254865),(1168,2515291170608368254910175734235177),(1172,91812442480665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695591,get4 s2695591 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695591 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6f414ac2ad0681 0xd141c4886d0836 0x203445883108537 0x1d142e983450536) (w 0x136c23988a30cb2 0xa6e2f582090712 0xabe15688b10379 0x26c13981750de9)) (q (w 0xce40aa81c30982 0x3e41578759099a 0xa6c3168681055a 0x136c23986510942) (w 0x8241c488a30cb2 0x18c3b641558bd6 0x16242a685690296 0xe24451865902aa))) (q (q (w 0x17ac12a85eb0412 0x82615682c882ab 0x374078822b0c75 0x196443187ca8457) (w 0x15a431d833b0f52 0x47402b803b116a 0xa6e12b81190136 0x86c157c817048d)) (q (w 0x1df4022829b0aaa 0xa6e12b8201023a 0x15a44728053102d 0x51c0a582850ef2) (w 0xe5412b829b0842 0x8ac0aa81e10402 0x19644388292850b 0x155401f81970842)))) (q (q (q (w 0x1eec12380b90192 0x8ac0f083950426 0x786142804b04ba 0x7843168257011d) (w 0x148428486bc811f 0x8ae07b87ba83c3 0x26c42d80050006 0xf34025821304a2)) (q (w 0x23c0aa819b0ca2 0xe3c31683890c76 0x196441a8826850b 0x23c0258285000e) (w 0x18b41c4863b0676 0x147c0aa4285871e 0xa1404785890156 0x162214dc38f0c5a))) (q (q (w 0xace0aa808f0a3e 0x15437a81650341 0x6860aa808f0b12 0x8040d088d90bfd) (w 0x1944047858900aa 0x686159809b02aa 0x61402683110129 0x174c287819f07e2)) (q (w 0x804047858900aa 0x84c128811502aa 0x68400386590942 0x68400386590526) (w 0x23c3908588809b 0x102435e409582aa 0x77c22a82a30816 0x77e1a285d307ba))))) (q (q (q (q (w 0x3ec06e831b03c1 0x77c2d28319014a 0x17fc04a863b068a 0x23c2c48055009a) (w 0x1360aa829b0342 0x26c13982510f75 0x68616080a8812b 0x16240aa80950a3d)) (q (w 0x136026862d011e 0x23c2c487f102a9 0x198c026c04d01ba 0x32405c8554811f) (w 0x67a0aac171012b 0x1acc323417183fe 0x1d8418341df811e 0xfbc266877083c3))) (q (q (w 0x47e08c811f060e 0x15e02e80570aa9 0x7fe07780eb0aa9 0x191a08fc0cd023d) (w 0x179c08f408f811e 0x179c3dd411f81f2 0x1fa139c0cd01f2 0xe8c03a82f30126)) (q (w 0xe1c0a882790506 0x2243e68305026e 0x8641bb88b30e12 0xc1c10980e901da) (w 0x23c20880cd03c2 0x47c13981090216 0x1d41c9866280eb 0x32405c891280eb)))) (q (q (q (w 0x5d40ff40938426 0x4de37a8662823f 0x77c31d811f034d 0xdfa08fc1370cc6) (w 0x47a09bc3f1052a 0xcfc143411f82aa 0x5561ae8359067a 0x15520d3c213048d)) (q (w 0x22d404a41e18042 0xe3412e8119023a 0x3c40ef863b0cc6 0x6d204ac1df0c76) (w 0xdec43f834d03c2 0x191c1968414836b 0x4440da83f1009a 0x9741c680950212))) (q (q (w 0x216a0dac1df0c76 0x15c02e821704b2 0x18ec0848111036a 0x97404a811f03be) (w 0x1c2c32340578cc6 0x46c06285a5009a 0x77c31d838d04ba 0x15c07880750c5a)) (q (w 0x15e0ef863b0cc6 0x17c202ec29f056d 0x12c2fe4075824e 0x42610087db012b) (w 0x44628c87210ae5 0x49c2f981090bea 0x252084c5f10bfa 0x42421c86ef0dfa)))))) (q (q (q (q (q (w 0x128c0c38458812b 0x1d61de80748213 0x17e436a87ed0bed 0x47e2d3814108e6) (w 0x175404a876b0031 0xe3c02585ed023e 0x1d3c0b782808033 0x67c476818502ca)) (q (w 0x44400a409580aa 0x14642b980190be2 0x661008094802b 0x1754100809504c9) (w 0xe2446185190ae6 0x17da00ac0150be6 0x12c26f80150dc6 0x17d403a804a802b))) (q (q (w 0x1b3c2fa404b802a 0x17ca025c04b002a 0x542fa804b0d66 0x12e1e08416802b) (w 0x234a03ac0f30385 0x17f204ac2b90816 0xf7c4004015802a 0x3043fe411187a6)) (q (w 0x49e1558366823f 0x19a4285830d04d9 0x5be1be80e68283 0x1f0413880bb01cd) (w 0x84c32f4187868a 0x216c05c80e6833f 0x7860ef863a836b 0x1faa0ffc0f500e9)))) (q (q (q (w 0x92212cc0150b22 0x8aa12ec039006e 0x15c2c4422b8692 0x9ce02a85cc84cb) (w 0x217213cc3150af1 0xfe432682a705fe 0x1c8c073846d086a 0x14544334283886a)) (q (w 0xa4e25986f2850f 0x68214dc49d118d 0xa4a0d0c00305aa 0x64c46188c90a6a) (w 0xa7e236843504aa 0x21aa151c23f09a1 0x57c044821b069a 0x5fa044c46d086a))) (q (q (w 0xa0432e81dd0342 0x686236843510ba 0xaae1c4809d0c8d 0x21ec28a809d0099) (w 0xaae42e84870556 0xace2888389097d 0x2ac03f84030ac5 0xacc2be8623066a)) (q (w 0x7340f6815b03ee 0x24272834b0d9a 0x1cac0068435092a 0x840f881db002a) (w 0x1c42e81dd02fe 0xaac15c846d0502 0x158c055891a82b7 0xe242ef857d0c46))))) (q (q (q (q (w 0x7dc151877e83ef 0x2a418b832300fe 0x119c23181950f72 0x5fc0f8802102b6) (w 0x217414081db03ba 0x1cac0038015086a 0x6ec14d402188da 0xae400480910eca)) (q (w 0x1dfc11c823f0e9e 0x7fc003846d086a 0x119c100892880ff 0xe241ba85df0afa) (w 0x1dfc03f813282b7 0x10d40ff82a502b6 0x1fe010846d0e56 0x4ce04881a30a29))) (q (q (w 0x10320adc2a50011 0x231c0df84eb0a22 0x20941a682fb099e 0x14840ad80e70552) (w 0x21ec3bf82370266 0x84003815f001a 0x118c15c846500fe 0x15f2099c43508da)) (q (w 0x4cc1c485df0dba 0x1cac21a8465030a 0x24a4233413388da 0x80402a82c9055a) (w 0x10d41c485df0afa 0x1d943f3419588da 0x113c46380890376 0x226003846d086a)))) (q (q (q (w 0x76e29982cd1151 0xa6c05481bb0ec9 0x22417d81db0a22 0x127c0ca887b09a2) (w 0x8414b807f0266 0x1c23684350e56 0x1446e40218d92 0x1614184cf06a2)) (q (w 0x4a4431823705be 0x6fc3b2823d0956 0x10d4288829b0376 0x21ec003846d0efe) (w 0x18bc027851480ff 0x1fe17d807e8113 0x218c16a828311b9 0x6fc3b284ab0252))) (q (q (w 0x113c463802d0376 0x10d4044851100fe 0x1c236872910f6 0x1fe25c84f0805b) (w 0x18ba054c0070341 0x12094c04f0a22 0xb7c14d81bf09d6 0x65c11b82c105aa)) (q (w 0x2a4016846508c6 0x1ca443d877f0252 0x16003846d086a 0x1edc016c04d0c8d) (w 0x642bd40a98d92 0x6601080a90bba 0x6412b8395050d 0x663648021000a))))))) (q (q (q (q (q (q (w 0xc54054c0490c5d 0x1882094c39504de 0x15ec317838f04e6 0x64094804f0bba) (w 0x542368021000a 0x1614f86c9000e 0x132c30783750525 0x64c12a82430492)) (q (w 0x3f200cc4710b4e 0x20a42be86230e3e 0xe140de81ff02b2 0xc8424f85a70e56) (w 0x1bec06e84c9028a 0x7d43b2860f0996 0x8612a84710032 0x1f4a044c52d0111))) (q (q (w 0x394116835f03aa 0x341cb85150112 0x1edc318408983f2 0x144430e804c81cb) (w 0x13407284710b8e 0x4a623885c70a22 0x95400681d70112 0xb5424f85a70b8e)) (q (w 0x183c26584c3028a 0x1400c81f50eca 0x852010c02108e2 0x1d340e6818304c6) (w 0x6cc01b858b0116 0x34010869b035a 0x183c26586fb0326 0x1400c81f50eca)))) (q (q (q (w 0x1c92010c25508e2 0x6cc2c5820b004a 0x123c086810f01da 0x132c37d802104ee) (w 0x1d9418b83230c1e 0x95400681f5028a 0x6423885a70326 0x9403e820a8043)) (q (w 0x43408789130366 0x64c0068277091e 0x15ec1e780fc806f 0x171c0948515009e) (w 0x1e403b813b08e2 0x22c42c81830a36 0x1d4407b820b0e9a 0x6400681d701ba))) (q (q (w 0xb04189831f006e 0x169c00c804106ea 0x188203bc47104aa 0x49c3db86310cda) (w 0x1b4c09c8515050a 0x87412a801d0102 0x53c3698514803b 0x60c117801d084e)) (q (w 0xa440b2808b0e9a 0x1dc34d81ad00ca 0x64c12a800d006e 0xb5426480190b8e) (w 0xdd4160831f0626 0x19cc02084710b4e 0x8423484650516 0x11c400282550326))))) (q (q (q (q (w 0x7619984308033 0x54a010c43f0029 0xde1a2880d0176 0xdc01180cb08bd) (w 0xd141c9800506fa 0x47445a854a8047 0x16740a3852f00de 0x3c40d187fb0c0e)) (q (w 0xde0728257012a 0x95c006802301c9 0x3c40724041800a 0x210a020c0050082) (w 0x1672032c147018a 0x5410980650ebe 0x95c0208279006e 0x64002861d0afe))) (q (q (w 0x26c0b286f4806f 0x10614e80c30886 0x9e42bf85710042 0x1401b838f072a) (w 0x1fc11040378032 0x38c1be863080cb 0x39c04d80fb01ba 0xe3c05f886d06c6)) (q (w 0x18c203bc05507ba 0x15403b83450dc2 0x1e6139862480ef 0x1430e85e100ee) (w 0x216a03bc0370032 0x232c1ee80d3060a 0x1f61098251071e 0x1f42f080410bb5)))) (q (q (q (w 0x156c0a487d680fb 0x5943e686550f0a 0x84c37a822f0bb2 0x1e5203fc251001a) (w 0x1f403f80cf0b76 0x1dc00a82510426 0xdc07c8019000a 0x1f61e387dc80ef)) (q (w 0x15d43a687531021 0xd940f8822a80ff 0x6140ce40898dea 0x1bd439781650486) (w 0x804109825109da 0x4601b80770022 0x152203ec07d0bb5 0x136c03f88610112))) (q (q (w 0x163c03e838f0f7a 0x1412880110bc2 0xdc07c84ed0032 0x1224032401180ee) (w 0x1962f0858f014a 0x1940b1843f0b39 0x1dc01b8019000a 0x52008c011002a)) (q (w 0xde00a807911e6 0x1962f082a10bb5 0x15da01bc015006e 0x52424d84310666) (w 0xacc0b583e30ab6 0x15c42bf856b0712 0x1400a8037012e 0x13428885ab0032)))))) (q (q (q (q (q (w 0x1242cc40378022 0x116c1d980778b2e 0x64002803704a2 0xde008804d0a22) (w 0x8bc06c808b0f55 0x944109812d0e0e 0x1d0c42d40798b56 0x1e433087a10ea2)) (q (w 0x16ac128821308b6 0x147c0324079825a 0x19600a812d04b2 0x15fc13c87730d4d) (w 0x5409680650ae2 0x34002803700f2 0x4402685ab0032 0x1fd42d58068806f))) (q (q (w 0x18c2032c511071e 0x5403285dd0d4e 0x79405187f50136 0x1342888037071e) (w 0x4600c80050022 0x8a01bc1ff02dd 0xda011c00d01e2 0x1961f4830110da)) (q (w 0x7fc01b821b0ef5 0x1f61f4881480f3 0x1961a2838500c9 0x15420a84d30595) (w 0x5203fc3450656 0x7c440e40898876 0x30e10e86f8817f 0x6d2065c7b70c5d)))) (q (q (q (w 0x188a015c2130056 0x32c32380490146 0x2fc03c40cb8c5e 0x1e61c283450e7e) (w 0x3c42be890501f9 0x1b5c33087a101ba 0x1e4311800d0e0e 0x26c28f857c817f)) (q (w 0x177c05f885b0056 0xb2015c0cb0426 0x1e4311802b0082 0x84015c63d0196) (w 0x177a010c5df0c7a 0x106015801505a6 0x18bc051843f0059 0xac00a85df0046))) (q (q (w 0x6402086230c7a 0x8e3648011000a 0x4400280190041 0x29435340218d92) (w 0x13c31780650b36 0x8c2be80210c8e 0xac00a80410c46 0x1b242ef80050c7a)) (q (w 0x188a010c0190022 0x26c38f829708be 0x18bc00a86a70b92 0x5421f8647009e) (w 0x177c010825704a2 0x6400886c90c7a 0xe141b04005800a 0x3440734011868a))))) (q (q (q (q (w 0x39a00cc07d0602 0x2a4311402181de 0xf6c35b84308047 0x4c0e1847a8057) (w 0xf7c1ed8009001e 0x8601088248013 0xe540f281130055 0x8407588248083)) (q (w 0x13e1f581308043 0x9d2032c29d0bb5 0x72007c013001e 0x126c00740138292) (w 0x4e0a480130eee 0x5200ec4a50611 0x1444046407984b6 0x28e28884d4811b))) (q (q (w 0x2a600287ad0bc5 0x178c288882b0bbd 0xd8205fc5eb000a 0xddc00a40cb8a42) (w 0x39606888c081a7 0x23941bf8043069d 0x52021c0f11092 0xfec33440c5818a)) (q (w 0x84c00a40f78bd6 0x3f610b801481f7 0xfc4021c2570085 0x142f184a10eea) (w 0x43e3838014821b 0x52089c1730029 0x199c00a41278462 0x4c611780148253)))) (q (q (q (w 0x52099c2510029 0x8cc00a40cd819a 0x4ee11a80148273 0x5206dc21d01b5) (w 0x2e400a40bd817a 0x30606080148173 0x52064c0c90029 0x35400a4145844e)) (q (w 0x53e0ba801481ab 0x520a9c24f0029 0x5ec00a415982ee 0x5be10e817e82cb) (w 0x520b9c27d0029 0x1bc400a417584f6 0x5ee36b801482ef 0x520bfc6f50029))) (q (q (w 0x198400a41838e66 0x65e3dd8014832b 0x520cec7a10029 0x1ef400a41a18f3a) (w 0x6d643080148367 0x520ddc8950029 0x1b1400a41bd8f02 0x70e4668014837f)) (q (w 0x520eac2190029 0x14fc00a41db8b2a 0x7d610e871e83bb 0x520fbc21d0ee5) (w 0x1a5c00a421386e2 0x85e3698014842b 0x111210cc21d06d9 0x1fd400a4227843a)))))))) (q (q (q (q (q (q (q (w 0x8b610e86848457 0x52117c21d075d 0x8742a3423185e2 0x1a610e80688467) (w 0x35a067c0cf0029 0x45400a40d7843a 0x1e0038014822b 0x520d3c1a70029)) (q (w 0x24c00a405780ae 0x67e0cf80148127 0x5210ec6ad0029 0xb9400a423584ca) (w 0x5608f8014846f 0x47e31580050c4d 0x8e628084870169 0x91c01f81a50331))) (q (q (w 0x12431941a5823a 0xd14065423d823e 0x54c09440cb8706 0x12602481de8253) (w 0x79c18d81a30a41 0x49a0efc3450706 0x42e309837f0216 0x1c7211fc0f1046d)) (q (w 0x1dac31d424f8136 0x18e400286330b56 0x12241de80de84a3 0x14415863281bf) (w 0x944317863904b3 0x12f408485ca84a3 0x88c110816702d2 0x98e06080e684b7)))) (q (q (q (w 0xf2a132c0070cad 0x224a137c3ff080e 0x178a13ac345018e 0x9de2f480051056) (w 0x1a3c2a4822d0f69 0x21dc13880e5036a 0x17a41c28345000a 0x39413b85de81cb)) (q (w 0x143d185e281cb 0xe14072887d07e2 0x17aa072c5e9068a 0x11541d881b58cfa) (w 0x9de07285e90b52 0x9dc13dc3f10cd1 0xb2a072c0e50bd6 0x1bfc19882b10e1e))) (q (q (w 0x23421483250ed2 0xe3c00285e30a22 0x23607285dd0bd2 0x17a4002876b0bc5) (w 0x17aa046c08d0bd6 0x15c42d582778f6e 0x17a407285dd011a 0x9f63db85dc811b)) (q (w 0x2341ed85eb01ca 0x23607285dd0776 0x2341f880e306e5 0x17742f480050bc6) (w 0x16ac1dd40e381ca 0x17742f480e30ae2 0x1e3c2f140e381ca 0x17ac04683f1000a))))) (q (q (q (q (w 0x62a046c5e901c6 0x2ac20140338066 0x39600285e881c7 0x21220c5c7a30bc6) (w 0xe3402142818716 0x1d5c0e582c28087 0xff421441cb8712 0x17ac17485110566)) (q (w 0x7441ff83090d16 0x227c25884ad0aba 0xe241f885d70bca 0x1dac2f541d18bbe) (w 0x74419284290a22 0x177c2f48389080e 0x12840c583f107f6 0x1ffa0e8c0e50bc6))) (q (q (w 0x124a141c5e30942 0x10e42eb88e10ed6 0xca40db80e50bc6 0xa0c0e8840707fe) (w 0x12c20dbc18b01ca 0xa0c0e881b703f6 0x39607285e30942 0x62c07284050bb9)) (q (w 0x10e002804281cb 0x17740c5c75f0091 0x2342ed8043036f 0x1cf402440438b1e) (w 0x126c06e824c83a3 0x1423e86ff06fe 0x7161c481c5085e 0x72e00282df0395)))) (q (q (q (w 0x714288875f0bd5 0x2342ed858f0396 0x2342ed858f036e 0x176c0218571077e) (w 0x1cf41154043811a 0x2342ed85dd0092 0x240da41b78b1e 0x106420d81b70816)) (q (w 0x2607283b10742 0x176c05383f70455 0x13642b841b5811a 0x10941d8858f036a) (w 0x39400480430846 0x4342f440098bd2 0x3941f185eb0716 0x2a42f440438012))) (q (q (w 0x2a402185dc8153 0xd3407983808087 0xe2415d87d8821b 0xf5437f827d0816) (w 0x3941f185eb07c2 0x3941f18276836b 0x15220dbc0090bba 0x3ec0998601037a)) (q (w 0x6d40db840b0712 0x10c2b880c30bd2 0x17ac1d8808d0bb6 0xf841ea86ff07c6) (w 0x177a004c0e50012 0x2607280090e0a 0x141a021c32b0299 0x121c36783b1017e)))))) (q (q (q (q (q (w 0x3dc06f8173087a 0x17842f1843300ca 0x176c2f48009000a 0xe2410e40bf811a) (w 0x1423a80bf0bbe 0x15c205fc5e90012 0xa842b8838d0e52 0x242f0808d0bb6)) (q (w 0x17a40028475017e 0x2a42ee40bf8012 0x2bc11840bf817e 0x163c04685db077e) (w 0x30e05485dd017e 0xe2405184410bd5 0x11d406187030bbe 0x176c00485e100ca))) (q (q (w 0x177405f858f011a 0x17a400285e30152 0x19620485ee8013 0x3640b0815d0271) (w 0xbe4348408d85ba 0x2a61ed866b0a06 0xc141b48603046d 0x195a05fc19f019a)) (q (w 0x128414c40c38f5a 0x37e109800881b3 0x64c004805302e1 0x1ae415a4053830a) (w 0x83c108816904b6 0x3961108223097a 0x44404581570119 0x140428381db07c6)))) (q (q (q (w 0x60c1158447072e 0x3ec098810f0b72 0x22e099817702ca 0x22c28888290045) (w 0x8e002823d0942 0x1dc0ce80a70b6d 0x4cc0118173032a 0x8e2dc862101f2)) (q (w 0x22e16a82df07d9 0x181431a85fb01c9 0x15ec05580050c66 0x18ca046c00904a2) (w 0x2410080050f5e 0x29c24384ae814f 0x18cc046862107b6 0x9643178511000a))) (q (q (w 0xd6c0118474811b 0x15ec00281830266 0x964317851104a2 0x1b3c3174023811a) (w 0x8c03c835b011b 0xec404640a78762 0x67407d8636811b 0x18c421b8239032a)) (q (w 0x188404683d3042a 0x1431985b9014e 0x18c2046c02300f2 0x143198215016a) (w 0x12b2053c0230c42 0x29c1ad862f0656 0x128404684ff090e 0x8c03c80050c66))))) (q (q (q (q (w 0x1433a8632811b 0x18ba046c08d09ba 0x236046851104b2 0xa8431040a78242) (w 0x954292835b0c62 0x15ec053862f0a22 0x8e046802304a2 0x49a046c1590011)) (q (w 0x70a053c0b901fa 0x3bc30d40e581e2 0x16c00440eb81d6 0x3be0d8800880b7) (w 0x1da07bc0050c65 0x1f24282411186b6 0x13e16c804e8263 0x44209cc00511cd))) (q (q (w 0xd34147411188b6 0x24e0a98092829b 0x61a00cc3850031 0x3401041578722) (w 0x176144805c8043 0xd6a00ec4a70039 0x128418540418082 0x57612f800882b3)) (q (w 0x220b0c2070011 0x11cc00441138226 0x5a6237800882cb 0x220b8c2550011) (w 0x81400441738352 0x18e0318008830f 0x22030c0610011 0x164004405f80be)))) (q (q (q (w 0x53e0a7800880b3 0x220cfc2530011 0x63c00441a98e1a 0x64e0c98008831f) (w 0x220bcc1790011 0x1e400441918322 0x6b60d6800880f3 0x220d5c1ab0011)) (q (w 0x66c0cc4009835e 0x6060cd81808333 0x11d20b7c19b02dd 0x66c03341af8336) (w 0x50623c814080cf 0x6a032c40b00c9 0x113402a82b10686 0x26604c85668037))) (q (q (w 0x2020cdc1910485 0x5ba01ac085006a 0x2dc0734025804a 0x18e031811c816f) (w 0x47408c88b5016d 0x4663be80b781e2 0x3b607680e901cd 0x217a08ec17109b5)) (q (w 0xa9c39c41b1909e 0xfc40c28806836b 0x6de25087a306de 0x4ea09bc1370f45) (w 0x39a0e1c0c9029e 0x5fa0e2c91310d2 0x1fb20f8c0d503e2 0x6c2102c85f055a))))))) (q (q (q (q (q (q (w 0x7bc0cc41b1868a 0x86c07983d1048a 0x143d6863e8333 0x6fe04681be83df) (w 0x6b2103c1ef0c89 0x39a109c24303ae 0x5da030c05b00c2 0x2e40cb42158226)) (q (w 0x1640d540e981d2 0x3d40d342318322 0x85211cc1a90322 0x18ba0bac1a902ea) (w 0x1cc0074215840e 0xd601a808300da 0xd41998331001d 0x9040eb81aa806b))) (q (q (w 0x3c40cf88e480e7 0x3c409440838716 0x16402f80e68253 0x17e06883f480b3) (w 0x4c2068c32b0d75 0x130c01381d9004a 0x9aa012c505027e 0x67c2c3402782d6)) (q (w 0x83c110413182e2 0x5ae17784ac827f 0x7660b281710e7d 0x844107c0470205) (w 0x35c0d8423d8a8a 0x95c08c40d7845a 0x35a08cc0f1071a 0xd141c2881510da)))) (q (q (q (w 0x14431f40d7800a 0x6c445884548363 0x2292120c00d000a 0x7042b0832f0f12) (w 0x90431183890a22 0x1a431e41c1800a 0x9040ff82048483 0xd141c2886d03b2)) (q (w 0x116a0ecc0050362 0x764311824182e2 0x229c22d862283b3 0xec40e081d902ba) (w 0xfc446a41c18242 0x2054122c09b03b3 0x47a126c00d08aa 0xb412682538ed6))) (q (q (w 0x70609083b10382 0x235208ec1650239 0x5ac29c424d83ea 0xe7420380438086) (w 0x1824320812d049a 0x140d884ed0942 0x3c412b81b682d7 0x6c4126c38d036f)) (q (w 0x4840e0816b000a 0x10a419288a482d7 0x128412bc8b104ab 0x5c4288838904b3) (w 0xec40d8816b08b6 0x6620b5c0050242 0xb20ccc0050016 0x18fc0b581b18ed6))))) (q (q (q (q (w 0x50212dc0050242 0x2ac04e813f0922 0x143b586110b02 0xb41e183b509be) (w 0x5060e0812102d6 0x96c0a081470231 0x143c482568233 0x5c41c480d70a22)) (q (w 0x35c08f862308b6 0x35e06b8253005a 0x2354203823d0441 0x15f408fc3b7078a) (w 0x7dc32086090b36 0x5ae16682548283 0xe2428883b104b1 0x59c25c826c8383))) (q (q (w 0x88c09f8221080e 0x167c1db83c511aa 0x7dc00281c10c22 0x504016836b07ca) (w 0x8f600282ea8383 0xb20e0c1c1078e 0x5060e081410482 0x35c0a083c705d5)) (q (w 0x46400281210762 0x143d1863e81af 0x34311845507e2 0x4429080408283) (w 0x116c288823b0566 0x10607c845b0d56 0x102c20485210c91 0x189c22a8011087e)))) (q (q (q (w 0x14020802d0ed6 0x2152008c00d0282 0x2ec073842100c2 0x115440a886d0aa6) (w 0x340ae838d068a 0x460a08011062a 0x106002824d0c7d 0x10602085ab0361)) (q (w 0x167c1e381390059 0x35c00880050082 0x4609083b10232 0x27428682ef04dd) (w 0x10626f86190cb6 0xd141388301006d 0x44322862b0706 0x22c440140bb8242))) (q (q (w 0x35e1388383068a 0x18ac05d81198cae 0x2ee00881210c8a 0x198c090812d0081) (w 0x1e8a020c0110176 0x161a05dc20105a2 0x4e6008804104e6 0x7b40bc87910011)) (q (w 0x10d40af88f701ce 0x39a004c19302d2 0x52403d803500d6 0x1ae168850e806b) (w 0x83a01ac0590069 0x1b4007407b810e 0x52444e8035010a 0xe6c021408580b2)))))) (q (q (q (q (q (w 0x153c167807b010a 0x7f40fd81b90a6e 0x159c09f806b03f2 0x196c32b84a101c6) (w 0x161c055812d0c32 0x191409c804109da 0x2c2021c0110242 0xd4004818702c2)) (q (w 0x342f782b9021a 0x7ac00180da806b 0x1b416a8059009e 0x5cc0f980808007) (w 0x86c1e881eb0496 0x1b4001800b01e6 0x64c44e803505aa 0xa8432740038292))) (q (q (w 0x4f427281250012 0xec42c381390086 0x159a005c0110082 0x4f4005800301c6) (w 0x19141d881390086 0x161c02083530242 0x743e340038022 0x198c1da809d027e)) (q (w 0x10405586190006 0x822001c0110b0e 0x13c08b8759008a 0x51c46a809b06aa) (w 0x1b403780eb07e2 0x144c447862b00ca 0x19141c583b10026 0x2e00880030242)))) (q (q (q (w 0x87c13080a10c95 0x13841cf802f11aa 0x13b444785390c56 0xba409686190cb6) (w 0x143c25284a700ca 0x19141f880030e2a 0x19a009c0110242 0x45c21a846b0076)) (q (w 0x10fc04d864f00a6 0x195c009866311aa 0xe2c287849f0942 0x1bc07583f1028e) (w 0x484322800300ca 0x2e008800b0ace 0x4e07c8131016d 0xe2c032806f0016))) (q (q (w 0x4843228003028e 0xd2c140400b8022 0x25419b401d913a 0x2ec32b802100de) (w 0x186428984ed003a 0x2c216842b025a 0x1914001838b028e 0x2e1d881210022)) (q (w 0x4c4078877d0025 0xe2c0a3800b01f2 0x48400886450006 0x161c05281d88007) (w 0x3fc1bd400b8b46 0xd140058587014a 0xc2d183c70c56 0x58c2c340138022))))) (q (q (q (q (w 0x7600880030b46 0x195c0b680090c9d 0x12e423f86750d16 0x18ac1e286711112) (w 0xe742038601045e 0x29430c865b11aa 0xc00585a30b0e 0x4400e81210c8a)) (q (w 0x88410880468013 0x4c46a84070a8a 0x2433183b90792 0x161c05286190cb6) (w 0x2600880030b46 0x241c1811f0c55 0x161c05286190cb6 0x48432280030b46))) (q (q (w 0x52c03140098022 0x2bc33b862a8027 0x73c315401d8136 0xd62d1801d03b2) (w 0x195c0b381930105 0x11fc33a82230a76 0x4fc25c84070a86 0x186432d822111aa)) (q (w 0x76401a83b7078a 0x2400185a3003a 0x7609080110c8a 0xbc287830f0165) (w 0x27c056812f0286 0x3e432d83f111aa 0x7433183c90012 0x73c00880030b46)))) (q (q (q (w 0x198c1e3862b0012 0x4400185a3003a 0x102420580ca8007 0xe0c02f88028013) (w 0x1b3c3224011868a 0x340e6401d8006 0xd60068194805f 0x76a01dc00d1049)) (q (w 0x342634041801a 0x11e00683108087 0x1152027c00d03ad 0x344894053801a) (w 0x17e006809280b3 0x712031c00d017d 0x340394065801a 0x36006821280cf))) (q (q (w 0x19dc138822d03bd 0x1ac1fb862a80d7 0x161c052801d0006 0x1c74331406b8b46) (w 0x161c052800300d6 0x2c1bd406b8b46 0xd141c182710466 0xc1fb801d0c56)) (q (w 0x2e2d18587014a 0x193c00586a90cc5 0x42005c00300d6 0xf8c31580118012) (w 0xc1fb406b803a 0x2c03585870156 0xc0401b811880d7 0x741a2838304e2))))))))) (q (q (q (q (q (q (q (w 0x18ac055885280db 0x2c2c3800300da 0x18aa035c06b0c9e 0xf74008406d8dee) (w 0x1aa43274011803a 0x1ac331806d0022 0x2e2c380030016 0x1912008c6070cc5)) (q (w 0x1e9c32b406b8242 0x4c2b3832f0406 0x2c1c5819f01e2 0xa40d5406d80d6) (w 0x18410582bf0236 0xf4412482471096 0x3c40cf81930026 0x1ac005838b00da))) (q (q (w 0x9ec06b86628027 0xa632b800b039e 0x76432b829511a5 0x2c014862b015e) (w 0x198a014c5a300d6 0x73c170827b02ae 0x71a030c00b0716 0x1a9c327849502b6)) (q (w 0x76414080210992 0x3c40d18095001e 0x18ac057800b0716 0x184315801100c2) (w 0x1ac2d180130052 0x191441586568023 0xcac00184168043 0xe2c07881368053)))) (q (q (q (w 0x18632b80210016 0x441c582750c55 0xea035c00b003a 0x1b6078838b048a) (w 0x5bc22982970cdd 0xfc4036802504fe 0x17bc03784950076 0x10d407880950346)) (q (w 0x51c1c580030c9e 0x184009806b06a6 0x4400e800b07c6 0x4c0358003004e) (w 0x2c33e86628017 0x2ac1fb400b8006 0x15f41c483850c46 0x2c00181210712))) (q (q (w 0xb140c4845c8023 0x4e193835d02aa 0xca00ec16509a9 0x93c0da40258ffe) (w 0x294106402783fe 0x6427b859b099e 0x7fc07a87e110da 0x18f431f8171040a)) (q (w 0x1408e843700d2 0x5940344019868a 0x642be40338146 0x7d442940198066) (w 0x5c441c863d0c46 0xa40018019023a 0x192200cc00b0022 0x19f401640338c3a))))) (q (q (q (q (w 0xc01480190077 0x1f42cd40198016 0x1a32030c09b014a 0x1431f86e71162) (w 0xf6c004804680d7 0xd1403587c104e2 0x3a023c0550076 0x26205800907b2)) (q (w 0xa40088003008d 0x40a007c0190016 0x18f4354864700c2 0x28c01d404780aa) (w 0xc00781af008e 0x1400c80290022 0x9c016400f8016 0x24029868d07b6))) (q (q (w 0x1aa401640278afa 0x72c013857f00d2 0x44001800f0afa 0x2292007c00b0052) (w 0x7d432084a10026 0x4e002863f0c46 0x14431384ef0b3d 0x160c0b54027800a)) (q (w 0x147c05580a50a22 0x4c00580270942 0x440148019001e 0xc01d800b0006) (w 0x1602009c00b0052 0x9e00580051162 0x7dc11084b90a15 0x1444013825507c6)))) (q (q (q (w 0x4401484a10afa 0x2c00285810032 0x4c2c085790362 0x2c0028029001e) (w 0x46208803a801f 0xe3436781b70c7d 0x16ac0084013800a 0xc005800f0026)) (q (w 0x48410c80c28007 0x99a005c0030c72 0x1662005c00b0006 0xc359863b0d6a) (w 0xc3598022801f 0xc10a40118016 0xc10a800f0022 0x46128857a801f))) (q (q (w 0x4e002876b0c65 0xb400cc0030016 0x104400580030046 0xa61ad81e8804f) (w 0x24843d7403b82e2 0x11e10084a10906 0xb4024851f0075 0x2c05284110006)) (q (w 0x4740194051804e 0x1dac0028627071e 0x2c052851f03a2 0x9e0078051004e) (w 0x2c2088005120d 0xc0c2fd80468067 0x6bc1128439044e 0xe3c0f288c50136)))))) (q (q (q (q (q (w 0x16ac01982790076 0x1401680490a22 0xc008828d0822 0x1edc00840338016) (w 0x9c00780330006 0xce0c58626804f 0x104401681710221 0x6bc21c801a808f)) (q (w 0x8041c785930146 0x16ac2b580050b3e 0xb40248077008e 0x2c00185990822) (w 0x2a007c027001e 0x3e013800f047a 0x7ba013c0230c75 0xc023c0270d66))) (q (q (w 0xc5404b40518016 0x2a409a802a80a7 0x7941c78511003a 0x4d42e18226803b) (w 0x14441f1818d044a 0xec026402b871e 0x2c013804900a2 0x1c84013403b8006)) (q (w 0xec001800b00c3 0x16fc01581068077 0x79400e809b018e 0x13401d8053009a) (w 0xc013804900a2 0x62001c00f0016 0x77a001c0030f6e 0x2e0f382710086)))) (q (q (q (w 0x3e00180cd047d 0x18a00cc6b304a1 0x6410a839107b6 0xc02b800f0006) (w 0x6fc08a82628033 0xc07d81a90472 0x6403f8588803b 0x198c1c2811d005a)) (q (w 0xee0cc80648057 0x10e07d813303e2 0x992028c0d50369 0x14e00e800301a2) (w 0xac029800b0c89 0x2c1c280428017 0x30a005c003003a 0xc0058639000e))) (q (q (w 0x340c880148057 0x23407d80df037e 0xac001816500f2 0x16240058060802b) (w 0x5600a802b0032 0x5f41ad81450319 0x5401580470006 0x304093400b8016)) (q (w 0xc028401581fa 0x5600180148033 0xe0c3c381a30011 0x3bc027825c8013) (w 0xc0c881a9035a 0x2400c81fe8057 0x1edc00540098706 0x662c3800f0c72))))) (q (q (q (q (w 0x2640cd804f0461 0x45431c861b0562 0x6a400e80df002a 0x1c32b80fb011a) (w 0x200ec0030032 0x12c080800301c2 0x80428f832b002e 0x15430c800b06a6)) (q (w 0x18e40048645003a 0x80400d40018032 0x7430c83530872 0x6400080070cae) (w 0xac07340018006 0x45404680df002a 0xc000813301f6 0xea004c00102ca))) (q (q (w 0xc09980fb070a 0x54009800a802b 0x4cc07d81150012 0x2c3db80030002) (w 0x2602480268003 0x4ea005c003024d 0xc05c40138006 0x5e00180c0802b)) (q (w 0x35200cc0030191 0xc07d401b8006 0xee0018176803b 0x5fa021c00302f5) (w 0xc08740478006 0x14600181828097 0x67201ac0030069 0xc0d040538006)))) (q (q (q (w 0x18600181b280af 0x34a032c0030111 0xc0dd40698006 0x1b600181bc80d7) (w 0x102037c00303a9 0xc0ee40418006 0x1de001819680e7 0x8aa03cc003042d)) (q (w 0xc003407b8006 0x1f600181a6800f 0x87202fc00300bd 0xc11a407f8006) (w 0x20e00182368103 0x54a042c0030179 0xc09940878006 0x24e00180c48113))) (q (q (w 0x42a04ac003019d 0xc04640978006 0x266001814e811b 0x6a2031c00300c5) (w 0xc089409d8006 0x28600180e4813f 0x37a051c003014d 0xc0df40a58006)) (q (w 0x2a600181c2814f 0x5d2055c00301d1 0xc11c40ad8006 0xe0018128815f) (w 0xb6a058c3890239 0x2409140b3864e 0x3dc31c400983c2 0xd0401280d8816f))))))) (q (q (q (q (q (q (w 0x28c07340258942 0x28e04e808d00de 0x74036808501cd 0x19a036c09d014e) (w 0x14c121875b003e 0x743318035031e 0x27405380a5011a 0x191435a85a2803f)) (q (w 0x216057806d003e 0x2e63a484b709e5 0x340c780350a29 0x74042816500a2) (w 0x14604e80a5011a 0x14c12182fd00cd 0x23400e8001031e 0x21604e80a7014a))) (q (q (w 0x21401a876b0c59 0x29400380010c4e 0x2ee3af85a2810b 0x1440588085003e) (w 0x2200fc0af00da 0x146042801f0002 0x6440cd804f0355 0x23400e80a300b6)) (q (w 0x212027c0a5013a 0x161c00f8639121a 0x2e42cc404f809e 0xcc2cf405b8f2e) (w 0x1b40c2805b016e 0x13c0b2802b001a 0x400f808500a2 0x2940468007003a)))) (q (q (q (w 0x3604e80a70136 0x1bc095838b026d 0x7fc03b401f86d6 0x82015c01d00ae) (w 0x74c4764021800e 0x1ebc25882ed0d16 0x138427184070212 0x804285850f096a)) (q (w 0x7c2c380338942 0x1c30c86570042 0x7e006836b07ca 0x1bc043805911a5) (w 0x10840d24021803a 0x1bc07680a10042 0x1c2010c007003a 0x54419288eb06f2))) (q (q (w 0x1d341bf803d0072 0x39c03e81a50f4e 0xe3400180a100be 0x1bc39580ed00e6) (w 0x74364863f0afa 0x3401582010332 0xe600f8089000e 0x16042be83fb0f1d)) (q (w 0x7c00385150392 0x3428f80390102 0x7c044802b0136 0xf63b585808073) (w 0xac04d80070a3e 0x1fc010845b009a 0x66401c83890e8a 0x7e00f8089001a))))) (q (q (q (q (w 0x1edc11480490f11 0x7c00880070002 0x195c3b580088043 0x7c00380010c56) (w 0x80400e82ae8003 0x34000808900aa 0x8402a86e70042 0x2640054001801a)) (q (w 0x3cc03b40078036 0x2bc00380e7002e 0x161a003c01d013a 0x1c007864500ca) (w 0x2631c862b0002 0x2e07880930105 0x4c134809f005d 0x2a4073801500d6))) (q (q (w 0xec3a68180801b 0x28403b80350032 0x4e00080870006 0x10c07340158102) (w 0x1e64006401780f2 0xc04380af001b 0x161a00dc5870142 0x3c400a400b8016)) (q (w 0x6c00585a30d6a 0x1b44331400b8b0e 0x56057809d002e 0x19400a870b0b45) (w 0x400486450016 0x26403a40098c72 0x2bc04a804700ee 0x2d4311400b82e2)))) (q (q (q (w 0xb428a84890fc2 0x1b2431e862f0c7e 0x40048171000a 0x6e1f98504802b) (w 0x3600180a10019 0x7e01a81e30049 0x39c045840d0299 0x123400f804b0036)) (q (w 0x24405780b5090e 0x2c0038623003a 0x1b2431e86410c7e 0x1421b80150046) (w 0x1da00ac0010012 0x6bc395401b81e2 0x4c28a401f800a 0x20ac2c081c901e2))) (q (q (w 0x1940048015000a 0x7a009c001002a 0xcc2be401f8002 0x19043048015003e) (w 0x2400280130c7e 0x18bc032857a8013 0x400a800904a2 0x22009c6b30013)) (q (w 0xdfa004c013040e 0x22ba009c097020a 0x21c31580bb0126 0x241c5800f01e2) (w 0x1040c987e4801f 0x39c1a680f307a2 0x27405780ad00d2 0x3200ac001003a)))))) (q (q (q (q (w 0x107401f400d815e 0x17c07388d30fce 0x2ac03e80350032 0xe2c07880a10036) (w 0x161c00880870012 0x440078586803f 0x4a007c01f0102 0x343a684210302)) (q (w 0x6c0d2801900be 0x1407880030142 0x1fc03d8089003a 0xf400080090712) (w 0xe240448839009a 0x2400780050022 0x26402280668007 0x90c06e875b0cfe))) (q (q (w 0xd42d1818f00a6 0x1c00a80170c56 0x3600e809d015e 0xe0c0308271006d) (w 0x3e0008009068a 0xa74018805d0dd9 0x195c007862b0a3e 0x2cc0ac80010c9e)) (q (w 0x23c00682010e82 0x24208864f0c32 0x193a001c0010006 0xc000800d8c3a) (w 0x134288807a8007 0x1672007c0090712 0x1874000862509e6 0x3c26f80070016)))) (q (q (w 0xe240d7807e800f 0xc00280070012 0x9c31c40038002 0xc318861d0006) (w 0xe4403140038002 0x18ac1ed85290012 0x24208808f0092 0x6000800d0006)) (q (w 0x10440248029011d 0x224001836b0012 0x1edc00140018002 0x2) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  intro h15 h16 h27 h28 h30 h32 h36 h44 h52 h56 h58 h59 h63 h64 h79 h91 h122 h123 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u160 := (R (R u32 (R (R (R (R Z1629 u16 16) u28 28) u30 30) u31 31) 32) u64 64)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u167 := (R Z3688 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3864 u216 216)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u5 := Z3893
  have u69 := Z3894
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3510 u209 209)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s2695591 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u56 (R u32 Z1200 32) 56),(R u63 Z2399 63),Z4081⟩,⟨Z403,(R Z1547 u96 96),(R u101 (R u85 Z2742 85) 101),Z403⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R u101 Z1941 101),(R Z3206 u122 122),(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z932,(R Z2222 u123 123),Z3933,Z932⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2471,Z4114⟩,⟨Z469,Z1737,(R u63 (R u56 Z2811 56) 63),Z469⟩,⟨(R Z643 u5 5),(R u101 Z1998 101),Z3323,(R Z643 u5 5)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z2304 101),Z3956,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z129 65),(R u91 Z1384 91),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4135⟩,⟨Z495,(R Z1813 u100 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z495⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u143 143),(R u57 Z2076 57),Z3651,(R (R (R (R u15 Z747 15) u16 16) u31 31) u143 143)⟩,⟨(R u85 Z1064 85),Z2345,Z4002,(R u85 Z1064 85)⟩⟩,⟨⟨Z181,(R (R (R Z1470 u30 30) u31 31) u157 157),Z2630,Z4159⟩,⟨(R u15 Z517 15),(R u101 Z1896 101),(R u63 (R u57 Z3117 57) 63),(R u15 Z517 15)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z2164 u122 122),Z3907,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1112 85),Z2370,Z4026,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1230 u96 96) u120 120),Z2409,Z4085⟩,⟨(R u1 Z408 1),(R u37 (R u1 Z1672 1) 37),(R u56 Z2764 56),(R u1 Z408 1)⟩,⟨Z596,(R u37 Z1961 37),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z596⟩,⟨Z946,Z2255,Z3938,Z946⟩⟩,⟨⟨(R u65 Z69 65),Z1328,Z2482,Z4119⟩,⟨Z474,(R Z1760 u100 100),Z2851,Z474⟩,⟨(R (R Z668 u69 69) u79 79),(R u56 (R u36 Z2023 36) 56),Z3412,(R (R Z668 u69 69) u79 79)⟩,⟨Z1032,(R u101 Z2316 101),Z3982,Z1032⟩⟩,⟨⟨(R u36 Z151 36),(R (R u91 Z1392 91) u123 123),Z2583,Z4141⟩,⟨Z499,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u121 Z2942 121),Z499⟩,⟨Z818,(R u121 Z2100 121),Z3668,Z818⟩,⟨(R u85 Z1069 85),Z2349,Z4007,(R u85 Z1069 85)⟩⟩,⟨⟨(R Z191 u100 100),(R u85 Z1487 85),(R Z2645 u123 123),(R Z191 u100 100)⟩,⟨(R u91 Z541 91),Z1905,(R u121 Z3150 121),(R u91 Z541 91)⟩,⟨Z897,(R Z2169 u122 122),Z3916,Z897⟩,⟨(R u85 Z1157 85),Z2374,(R Z4031 u60 60),(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1245 57),Z2435,Z4089⟩,⟨(R u65 Z441 65),(R u101 (R u65 Z1698 65) 101),(R u56 Z2768 56),(R u65 Z441 65)⟩,⟨Z602,(R Z1983 u167 167),Z3302,Z602⟩,⟨(R u91 Z970 91),Z2262,Z3944,(R u91 Z970 91)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1338 u122 122),Z2487,Z4125⟩,⟨Z479,(R u36 Z1773 36),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z479⟩,⟨Z698,Z2046,Z3495,Z698⟩,⟨Z1039,Z2329,Z3992,Z1039⟩⟩,⟨⟨(R u36 Z159 36),(R u91 Z1424 91),(R Z2591 u122 122),Z4146⟩,⟨Z503,(R u37 Z1879 37),Z3095,Z503⟩,⟨(R (R Z827 u79 79) u96 96),Z2112,Z3756,(R (R Z827 u79 79) u96 96)⟩,⟨(R u21 Z1080 21),Z2356,Z4013,(R u21 Z1080 21)⟩⟩,⟨⟨(R Z298 u69 69),Z1496,Z2682,(R Z298 u69 69)⟩,⟨(R u91 Z548 91),(R u101 Z1932 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u91 Z548 91)⟩,⟨Z908,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3922,Z908⟩,⟨(R u85 Z1168 85),Z2382,Z4039,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 (R u91 Z1274 91) 121),Z2462,(R Z4097 u60 60)⟩,⟨Z455,(R u36 Z1723 36),Z2798,Z455⟩,⟨Z614,(R u101 Z1988 101),Z3317,Z614⟩,⟨Z985,(R Z2275 u100 100),Z3951,Z985⟩⟩,⟨⟨(R u65 Z117 65),(R u91 Z1370 91),Z2541,(R Z4130 u60 60)⟩,⟨Z488,Z1808,(R u57 Z2925 57),Z488⟩,⟨Z717,Z2064,Z3522,Z717⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2339,Z3998,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z173,Z1434,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4152⟩,⟨Z507,(R u101 Z1891 101),(R (R Z3101 u122 122) u123 123),Z507⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3866,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1107 85),Z2366,Z4021,(R u85 Z1107 85)⟩⟩,⟨⟨Z396,Z1543,(R u37 (R u21 Z2710 21) 37),Z396⟩,⟨Z565,(R u101 Z1936 101),Z3192,Z565⟩,⟨Z925,(R Z2217 u123 123),Z3929,Z925⟩,⟨Z1182,(R u63 Z2388 63),Z4043,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u56 (R u32 Z1202 32) 56),(R u15 Z2400 15),Z4082⟩,⟨Z404,(R Z1550 u96 96),(R u101 (R u85 Z2745 85) 101),Z404⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),Z1958,(R Z3207 u122 122),(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z934,Z2250,Z3934,Z934⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2474,Z4115⟩,⟨Z470,Z1755,(R u56 Z2813 56),Z470⟩,⟨Z650,(R u101 Z2000 101),Z3325,Z650⟩,⟨Z1023,(R u101 Z2307 101),(R Z3958 u60 60),Z1023⟩⟩,⟨⟨(R u65 Z130 65),(R (R u91 Z1389 91) u123 123),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4136⟩,⟨Z496,(R Z1814 u100 100),(R u121 Z2939 121),Z496⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u143 143),(R u57 Z2080 57),Z3661,(R (R (R (R u15 Z748 15) u16 16) u31 31) u143 143)⟩,⟨(R u85 Z1065 85),Z2346,Z4003,(R u85 Z1065 85)⟩⟩,⟨⟨Z184,(R u85 Z1475 85),(R Z2641 u123 123),(R Z4165 u60 60)⟩,⟨(R u15 Z519 15),(R u101 Z1898 101),(R u63 (R u57 Z3118 57) 63),(R u15 Z519 15)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z2166 u122 122),Z3909,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1129,Z2371,Z4027,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1232 u96 96) u120 120),Z2413,Z4086⟩,⟨(R u65 Z434 65),(R u37 (R u1 Z1677 1) 37),(R u56 Z2765 56),(R u65 Z434 65)⟩,⟨Z597,(R u37 Z1971 37),(R (R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64) u191 191),Z597⟩,⟨(R Z957 u27 27),Z2256,Z3941,(R Z957 u27 27)⟩⟩,⟨⟨(R u65 Z70 65),Z1331,Z2483,(R Z4121 u60 60)⟩,⟨Z475,(R Z1761 u100 100),(R (R Z2856 u120 120) u127 127),Z475⟩,⟨(R (R Z670 u69 69) u79 79),(R u56 (R u36 Z2028 36) 56),Z3417,(R (R Z670 u69 69) u79 79)⟩,⟨Z1036,(R u101 Z2320 101),Z3983,Z1036⟩⟩,⟨⟨Z155,(R (R u91 Z1393 91) u123 123),Z2586,Z4142⟩,⟨Z500,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u121 Z2943 121),Z500⟩,⟨Z821,(R u121 Z2102 121),Z3670,Z821⟩,⟨(R u85 Z1073 85),Z2351,Z4008,(R u85 Z1073 85)⟩⟩,⟨⟨Z284,(R u85 Z1488 85),(R Z2646 u123 123),Z284⟩,⟨Z542,(R u37 Z1907 37),(R Z3155 u127 127),Z542⟩,⟨Z898,Z2170,Z3918,Z898⟩,⟨(R u85 Z1158 85),Z2375,Z4032,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 (R u91 Z1265 91) 121),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z4090⟩,⟨(R u65 Z443 65),(R u101 (R u65 Z1703 65) 101),Z2778,(R u65 Z443 65)⟩,⟨Z603,(R u101 Z1985 101),(R (R (R Z3312 u96 96) u120 120) u127 127),Z603⟩,⟨(R u91 Z971 91),Z2265,Z3947,(R u91 Z971 91)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1339 u122 122),(R u57 Z2490 57),Z4126⟩,⟨Z481,(R u36 Z1774 36),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z481⟩,⟨Z700,Z2052,Z3501,Z700⟩,⟨Z1040,Z2330,Z3995,Z1040⟩⟩,⟨⟨(R u36 Z160 36),(R u91 Z1428 91),(R Z2592 u122 122),Z4148⟩,⟨Z504,(R u37 (R Z1888 u5 5) 37),Z3096,Z504⟩,⟨Z830,Z2117,Z3816,Z830⟩,⟨(R u21 Z1083 21),Z2358,Z4014,(R u21 Z1083 21)⟩⟩,⟨⟨Z333,Z1532,Z2688,Z333⟩,⟨(R u91 Z554 91),(R u101 Z1933 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u91 Z554 91)⟩,⟨Z920,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3923,Z920⟩,⟨(R u85 Z1169 85),Z2383,Z4040,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 (R u91 Z1277 91) 121),Z2464,(R Z4098 u60 60)⟩,⟨Z459,(R u36 Z1724 36),(R Z2802 u120 120),Z459⟩,⟨Z615,(R u101 Z1995 101),Z3318,Z615⟩,⟨Z989,Z2276,Z3952,Z989⟩⟩,⟨⟨(R u65 Z118 65),(R u91 Z1372 91),Z2560,Z4131⟩,⟨Z489,Z1809,(R u57 Z2926 57),Z489⟩,⟨Z718,(R u57 Z2067 57),Z3524,Z718⟩,⟨(R u85 Z1060 85),Z2340,Z3999,(R u85 Z1060 85)⟩⟩,⟨⟨Z175,Z1435,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z4156 u60 60)⟩,⟨Z509,(R u101 Z1892 101),(R (R Z3102 u122 122) u123 123),Z509⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3895,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1108 85),Z2367,Z4023,(R u85 Z1108 85)⟩⟩,⟨⟨Z400,Z1544,(R u37 (R u21 Z2716 21) 37),Z400⟩,⟨(R (R (R Z586 u16 16) u28 28) u140 140),(R u101 Z1937 101),Z3193,(R (R (R Z586 u16 16) u28 28) u140 140)⟩,⟨Z927,(R Z2219 u123 123),Z3930,Z927⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u63 (R u15 Z2392 15) 63),Z4045,(R u56 (R u32 Z1191 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1214,(R u63 (R u15 Z2401 15) 63),Z4083⟩,⟨Z405,(R (R (R Z1603 u79 79) u96 96) u127 127),(R u101 (R u85 Z2746 85) 101),Z405⟩,⟨Z592,(R u37 Z1959 37),(R Z3209 u122 122),Z592⟩,⟨Z936,Z2252,Z3935,Z936⟩⟩,⟨⟨(R u65 Z67 65),Z1325,Z2477,Z4116⟩,⟨Z471,Z1757,(R u63 (R u56 Z2814 56) 63),Z471⟩,⟨Z651,Z2011,Z3327,Z651⟩,⟨Z1025,(R u101 Z2310 101),Z3959,Z1025⟩⟩,⟨⟨Z141,(R (R u91 Z1390 91) u123 123),Z2579,(R Z4138 u60 60)⟩,⟨Z497,(R u36 Z1819 36),(R u121 Z2940 121),Z497⟩,⟨Z814,(R u121 Z2093 121),Z3665,Z814⟩,⟨(R u85 Z1066 85),Z2347,Z4004,(R u85 Z1066 85)⟩⟩,⟨⟨(R Z189 u100 100),(R u85 Z1481 85),(R Z2642 u123 123),(R Z189 u100 100)⟩,⟨Z521,(R u101 Z1901 101),(R u121 Z3137 121),Z521⟩,⟨Z883,(R Z2167 u122 122),Z3911,Z883⟩,⟨(R u21 Z1130 21),Z2372,Z4028,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1235,(R (R Z2432 u79 79) u127 127),Z4087⟩,⟨(R u65 Z437 65),(R u37 (R u1 Z1678 1) 37),(R u56 Z2766 56),(R u65 Z437 65)⟩,⟨Z598,(R u37 Z1972 37),(R (R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64) u191 191),Z598⟩,⟨(R Z962 u27 27),Z2259,Z3942,(R Z962 u27 27)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1336 u122 122),Z2484,Z4122⟩,⟨Z476,Z1765,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z476⟩,⟨Z671,(R u36 Z2029 36),Z3449,Z671⟩,⟨Z1037,(R u101 Z2322 101),Z3984,Z1037⟩⟩,⟨⟨(R u36 Z156 36),(R u91 Z1422 91),(R Z2588 u122 122),Z4143⟩,⟨Z501,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u121 Z2944 121),Z501⟩,⟨(R (R Z824 u79 79) u96 96),(R u121 Z2106 121),Z3742,(R (R Z824 u79 79) u96 96)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2353,(R Z4011 u60 60),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z288,(R u85 Z1490 85),Z2675,Z288⟩,⟨(R u91 Z546 91),(R u37 Z1908 37),Z3158,(R u91 Z546 91)⟩,⟨Z901,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3920,Z901⟩,⟨(R u85 Z1159 85),Z2377,Z4036,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1268 121),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z4093⟩,⟨(R u65 Z447 65),(R u101 (R u65 Z1704 65) 101),Z2796,(R u65 Z447 65)⟩,⟨Z612,(R u101 Z1986 101),(R (R (R Z3314 u96 96) u120 120) u127 127),Z612⟩,⟨(R u91 Z980 91),Z2268,Z3948,(R u91 Z980 91)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1340 u122 122),(R u121 Z2516 121),Z4127⟩,⟨Z484,(R u36 Z1775 36),(R u57 Z2923 57),Z484⟩,⟨Z709,(R (R Z2058 u100 100) u120 120),Z3505,Z709⟩,⟨Z1041,Z2335,Z3996,Z1041⟩⟩,⟨⟨(R u36 Z161 36),(R u91 Z1429 91),Z2594,Z4149⟩,⟨Z505,(R u101 Z1889 101),(R (R Z3099 u122 122) u123 123),Z505⟩,⟨(R u21 (R u1 Z836 1) 21),Z2135,Z3823,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1103 85),Z2359,Z4017,(R u85 Z1103 85)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1533,(R (R Z2696 u100 100) u120 120),(R (R Z352 u69 69) u79 79)⟩,⟨(R u91 Z558 91),(R u101 Z1934 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u91 Z558 91)⟩,⟨Z923,Z2205,Z3926,Z923⟩,⟨(R u85 Z1170 85),(R u63 Z2385 63),Z4041,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1288,Z2465,Z4099⟩,⟨Z463,(R u36 Z1726 36),(R Z2803 u120 120),Z463⟩,⟨Z616,(R u101 Z1996 101),Z3321,Z616⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z2278 37),Z3953,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z126 65),(R u91 Z1373 91),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4133⟩,⟨Z491,Z1810,(R u57 Z2927 57),Z491⟩,⟨Z719,(R u57 Z2070 57),Z3613,Z719⟩,⟨(R u85 Z1061 85),Z2341,Z4000,(R u85 Z1061 85)⟩⟩,⟨⟨Z178,Z1436,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z4157 u60 60)⟩,⟨Z512,(R u101 Z1894 101),Z3105,Z512⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3900,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1109 85),Z2368,Z4024,(R u85 Z1109 85)⟩⟩,⟨⟨Z401,Z1545,(R u37 (R u21 Z2720 21) 37),Z401⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R u101 Z1938 101),Z3200,(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z929,(R Z2220 u123 123),Z3931,Z929⟩,⟨(R u56 (R u32 Z1197 32) 56),(R u63 Z2394 63),(R Z4047 u60 60),(R u56 (R u32 Z1197 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1220,(R u63 (R u15 Z2402 15) 63),Z4084⟩,⟨Z406,(R u37 (R u1 Z1666 1) 37),Z2753,Z406⟩,⟨Z595,(R u37 Z1960 37),(R Z3210 u122 122),Z595⟩,⟨Z943,Z2253,(R Z3937 u60 60),Z943⟩⟩,⟨⟨(R u65 Z68 65),Z1326,Z2480,Z4117⟩,⟨Z472,Z1758,(R u63 (R u56 Z2815 56) 63),Z472⟩,⟨(R (R Z665 u69 69) u79 79),(R u56 (R u36 Z2017 36) 56),Z3328,(R (R Z665 u69 69) u79 79)⟩,⟨Z1031,(R u101 Z2313 101),Z3981,Z1031⟩⟩,⟨⟨(R u36 Z150 36),(R (R u91 Z1391 91) u123 123),Z2580,Z4139⟩,⟨Z498,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u121 Z2941 121),Z498⟩,⟨Z816,(R u121 Z2096 121),Z3666,Z816⟩,⟨(R u85 Z1068 85),Z2348,Z4006,(R u85 Z1068 85)⟩⟩,⟨⟨(R Z190 u100 100),(R u85 Z1482 85),(R Z2644 u123 123),(R Z190 u100 100)⟩,⟨(R u15 Z530 15),(R u101 (R Z1904 u69 69) 101),(R u121 Z3138 121),(R u15 Z530 15)⟩,⟨Z894,(R Z2168 u122 122),(R Z3915 u60 60),Z894⟩,⟨(R u21 Z1142 21),Z2373,Z4029,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z1242 57),(R (R Z2434 u79 79) u127 127),Z4088⟩,⟨(R u65 Z440 65),(R u101 (R u65 Z1692 65) 101),(R u56 Z2767 56),(R u65 Z440 65)⟩,⟨Z600,(R u37 Z1974 37),(R (R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64) u191 191),Z600⟩,⟨(R u91 Z967 91),Z2261,Z3943,(R u91 Z967 91)⟩⟩,⟨⟨(R u1 Z99 1),(R Z1337 u122 122),Z2486,Z4124⟩,⟨Z478,(R u36 Z1770 36),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z478⟩,⟨Z678,(R u56 (R u36 Z2030 36) 56),Z3488,Z678⟩,⟨Z1038,Z2325,Z3990,Z1038⟩⟩,⟨⟨Z158,(R u91 Z1423 91),(R Z2589 u122 122),(R Z4145 u60 60)⟩,⟨Z502,(R u37 Z1873 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z502⟩,⟨(R (R Z826 u79 79) u96 96),(R u121 Z2109 121),Z3746,(R (R Z826 u79 79) u96 96)⟩,⟨Z1076,Z2354,(R Z4012 u60 60),Z1076⟩⟩,⟨⟨Z291,(R u85 Z1493 85),Z2677,Z291⟩,⟨Z547,(R u37 Z1913 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z547⟩,⟨Z903,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3921,Z903⟩,⟨(R u85 Z1166 85),Z2379,Z4037,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1271 121),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z4094⟩,⟨(R u65 Z450 65),Z1712,Z2797,(R u65 Z450 65)⟩,⟨Z613,(R u101 Z1987 101),(R (R (R Z3315 u96 96) u120 120) u127 127),Z613⟩,⟨(R u91 Z982 91),(R Z2271 u100 100),Z3950,(R u91 Z982 91)⟩⟩,⟨⟨(R u65 Z116 65),(R u91 Z1369 91),Z2537,Z4128⟩,⟨Z486,Z1791,(R u57 Z2924 57),Z486⟩,⟨Z713,(R (R Z2060 u100 100) u120 120),Z3521,Z713⟩,⟨(R u21 Z1044 21),Z2336,Z3997,(R u21 Z1044 21)⟩⟩,⟨⟨Z172,(R u91 Z1430 91),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z4151 u60 60)⟩,⟨Z506,(R u101 Z1890 101),(R (R Z3100 u122 122) u123 123),Z506⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3854,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1104 85),Z2361,Z4020,(R u85 Z1104 85)⟩⟩,⟨⟨Z391,Z1536,(R (R Z2699 u100 100) u120 120),Z391⟩,⟨(R Z560 u79 79),(R u101 Z1935 101),Z3187,(R Z560 u79 79)⟩,⟨Z924,Z2211,Z3927,Z924⟩,⟨(R u85 Z1171 85),Z2387,Z4042,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2470,Z4100⟩,⟨Z465,(R u36 Z1727 36),Z2806,Z465⟩,⟨Z617,(R u101 Z1997 101),Z3322,Z617⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z2285 37),Z3954,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z128 65),(R u91 Z1375 91),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4134⟩,⟨Z492,Z1811,(R u57 Z2928 57),Z492⟩,⟨Z723,(R u57 Z2074 57),Z3641,Z723⟩,⟨(R u85 Z1062 85),Z2342,Z4001,(R u85 Z1062 85)⟩⟩,⟨⟨Z179,Z1440,Z2626,Z4158⟩,⟨Z516,(R u101 Z1895 101),(R u63 (R u57 Z3106 57) 63),Z516⟩,⟨(R u85 (R u65 Z868 65) 85),Z2156,Z3901,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1111 85),Z2369,Z4025,(R u85 Z1111 85)⟩⟩,⟨⟨Z402,Z1546,(R u101 (R u85 Z2736 85) 101),Z402⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 Z1939 101),(R Z3205 u122 122),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z930,(R Z2221 u123 123),Z3932,Z930⟩,⟨(R u32 Z1199 32),(R u63 (R u15 Z2398 15) 63),Z4048,(R u32 Z1199 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
