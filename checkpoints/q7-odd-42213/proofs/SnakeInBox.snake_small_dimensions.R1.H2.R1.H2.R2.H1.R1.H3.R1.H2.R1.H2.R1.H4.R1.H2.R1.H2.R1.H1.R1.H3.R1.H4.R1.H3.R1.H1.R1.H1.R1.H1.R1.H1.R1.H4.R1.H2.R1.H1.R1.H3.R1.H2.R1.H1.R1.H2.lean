import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2753178 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16912449643) (lf 57349) (lf 57349)) (lf 103366241173668) (lf 68725718605909) (lf 141304358887615)) (node (lf 11745222791) (lf 12819325111) (lf 141302345490641) (lf 3227955)) (node (lf 122058542629006) (lf 114362498449544) (lf 136904835916005) (lf 9664225296)) (node (lf 1925293) (lf 5436448785) (lf 1859795) (lf 125356540198966))) (node (node (lf 1089541) (lf 1107986675685277862) (lf 123709890928797) (lf 141304157634784)) (node (lf 5570207763) (lf 581699) (lf 8634112179769926238370) (lf 3342661)) (node (lf 1351843) (lf 1794253) (lf 7315693645) (lf 14228357204)) (node (lf 11611185293) (lf 5839151123) (lf 136905775456441) (lf 15436636262))) (node (node (lf 2617319431) (lf 12819325083) (lf 69825498701911) (lf 3178773)) (node (lf 1310856) (lf 14295801989) (lf 1062975421309026468) (lf 3244381)) (node (lf 810742502000967812) (lf 14832771277) (lf 7449927727) (lf 1597603)) (node (lf 16040452263) (lf 14295908548) (lf 16980598971) (lf 15772319828))) (node (node (lf 9731907719) (lf 103915996946589) (lf 14967070935) (lf 3178789)) (node (lf 846764701413228684) (lf 14430036103) (lf 9076870068535266394278) (lf 3309933)) (node (lf 127005875298439) (lf 7449862223) (lf 7382827088) (lf 13087703092)) (node (lf 12550856883) (lf 1794139) (lf 141304224522429) (lf 136354475212896)))) (node (node (node (node (lf 548883) (lf 138555109113976) (lf 548883) (lf 548883)) (lf 34638307680279) (lf 68725718556749) (lf 9445881521099734106302)) (node (lf 1187857) (lf 140200551833775) (lf 141302345474209) (lf 3195197)) (node (lf 1319069) (lf 127557309071496) (lf 136355080093924) (lf 125353990062096)) (node (lf 1532067) (lf 14027448465) (lf 17114800375) (lf 136351656640566))) (node (node (lf 2483200005) (lf 136901614297269) (lf 139103053717709) (lf 3227907)) (node (lf 14161240211) (lf 1630403) (lf 55531981545509) (lf 3260743)) (node (lf 1351717) (lf 1925327) (lf 68726792429645) (lf 15436316774)) (node (lf 15906218125) (lf 14295916691) (lf 140754200477880) (lf 1925315))) (node (node (lf 4765048839) (lf 1548349) (lf 12913153249393756520526) (lf 3326229)) (node (lf 12349341832) (lf 125908377182341) (lf 56631493189671) (lf 3244383)) (node (lf 1368103) (lf 15906480325) (lf 69826438291503) (lf 15302156388)) (node (lf 11879694508) (lf 52232641372183) (lf 2072701) (lf 123159664394326))) (node (node (lf 9731907717) (lf 851282596235411612) (lf 17114587351) (lf 3309861)) (node (lf 990895282853224588) (lf 127008023044231) (lf 9076870067985174806694) (lf 3309935)) (node (lf 6979633188) (lf 16040730831) (lf 1007667) (lf 125356405981236)) (node (lf 33538661834773) (lf 6376087635) (lf 1153060609606779068) (lf 15301697636)))) (node (node (node (lf 1335429) (lf 34088551858198) (lf 123709890978005) (lf 9408965512754617893054)) (node (lf 7674566190327676371080) (lf 4228358177) (lf 1153045214564941984) (lf 3211583)) (node (lf 1843361) (lf 647235) (lf 876643) (lf 138548129792016)) (node (lf 4094009381) (lf 123709085556881) (lf 17114783975) (lf 14228676692))) (node (node (lf 11074084997) (lf 4228358203) (lf 9298167940976811344076) (lf 3318163)) (node (lf 1243022085866012676) (lf 55531042086981) (lf 468429893160960036) (lf 3195211)) (node (lf 6778429477) (lf 1679437) (lf 139104127590573) (lf 16912711804)) (node (lf 7449600047) (lf 1744981) (lf 8523849851) (lf 16913031292))) (node (node (lf 11208351879) (lf 4094074925) (lf 15101321435) (lf 3293463)) (node (lf 14698127515) (lf 56630151012359) (lf 468430992672604198) (lf 3342687)) (node (lf 3691307015) (lf 15906480269) (lf 131407143362735) (lf 16643981347)) (node (lf 3557187603) (lf 51682885550102) (lf 68727664902236) (lf 15772336214))) (node (node (lf 95118293082253) (lf 4228341815) (lf 53332690051153) (lf 3309863)) (node (lf 14966841505) (lf 13356277897) (lf 7047274597) (lf 3195259)) (node (lf 385069) (lf 16040845519) (lf 67076786634802) (lf 136351522422836)) (node (lf 32988906012692) (lf 16846135515) (lf 69827243532351) (lf 139653278580836)))) (node (node (node (lf 1597575) (lf 105015777091751) (lf 121510733455517) (lf 141304224751841)) (node (lf 7674638256168252833928) (lf 507936) (lf 1859683) (lf 3178821)) (node (lf 303139) (lf 876635) (lf 1925347) (lf 12080873524)) (node (lf 12685025453) (lf 5839167571) (lf 16577781943) (lf 15033983072))) (node (node (lf 13221798021) (lf 8254906427) (lf 1826911) (lf 3211529)) (node (lf 1252030384766599174) (lf 14295867589) (lf 130307497435301) (lf 3342667)) (node (lf 88255274414894044026257412) (lf 6241755205) (lf 1135037413930401964) (lf 12214255651)) (node (lf 11879702671) (lf 46734747664404) (lf 8523833403) (lf 123159530176596))) (node (node (lf 1122313) (lf 11658900734477227950124) (lf 140202833862863) (lf 3211553)) (node (lf 103914386186381) (lf 14430101703) (lf 128108608413863) (lf 3309923)) (node (lf 56628540137479) (lf 6376005711) (lf 1144045712696787118) (lf 17046683683)) (node (lf 92484965266054652776169490) (lf 135254830145746) (lf 68726725247036) (lf 125359358771296))) (node (node (lf 918828892453707908) (lf 8523341871) (lf 53332622934096) (lf 3244331)) (node (lf 122056529363086) (lf 14027366537) (lf 8121032805) (lf 10470162448)) (node (lf 10994736881380318609442) (lf 6510223439) (lf 2023603) (lf 13087719478)) (node (lf 103916265447589) (lf 9224371956933029675162) (lf 69827176415294) (lf 138553901154406))))) (node (node (node (node (node (lf 155653) (lf 16913358972) (lf 155653) (lf 155653)) (lf 103366442524836) (lf 53332555767885) (lf 141304358756543)) (node (lf 13892706439) (lf 140200551866551) (lf 123710025113761) (lf 3277107)) (node (lf 1318945) (lf 1044949476048404616) (lf 15638257893) (lf 13087408144)) (node (lf 1433763) (lf 6510223377) (lf 1859763) (lf 126456051843126))) (node (node (lf 1409359877) (lf 1107989974287311014) (lf 139103322218701) (lf 3162371)) (node (lf 3422740499) (lf 680003) (lf 1876069) (lf 3162439)) (node (lf 1368227) (lf 1925325) (lf 7315693613) (lf 14362574934)) (node (lf 15906218149) (lf 102157552558725185994768402) (lf 141303956185273) (lf 876611))) (node (node (lf 4764803079) (lf 12550824091) (lf 69825498701903) (lf 3227925)) (node (lf 1507488) (lf 15369543813) (lf 1062977070777794724) (lf 3277149)) (node (lf 1026919682631049378) (lf 15906513101) (lf 8523735119) (lf 14228414548)) (node (lf 12819226767) (lf 120960574963908) (lf 17114816731) (lf 136353669906516))) (node (node (lf 9731907719) (lf 139100905971885) (lf 17114587355) (lf 3195173)) (node (lf 990879889489084556) (lf 15503777927) (lf 8781695141208057757862) (lf 3342701)) (node (lf 819750800901554310) (lf 6375989263) (lf 7248609360) (lf 116560312827956)) (node (lf 12282388627) (lf 6376104027) (lf 139104127525053) (lf 138553498501216)))) (node (node (node (node (lf 9518817198302440767492) (lf 139654620758136) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 30239992635415) (lf 12839366271999406669900) (lf 9445881521099733975230)) (node (lf 44532435656713) (lf 17114325175) (lf 141302345375905) (lf 3277117)) (node (lf 10805813393) (lf 647245) (lf 1925227) (lf 126453501706256)) (node (lf 1925307) (lf 123709085573265) (lf 16712130791) (lf 138550679928886))) (node (node (lf 4630683653) (lf 16711622839) (lf 121510330736797) (lf 3252619)) (node (lf 115460667555987) (lf 1728707) (lf 59930162274341) (lf 3293511)) (node (lf 3557138469) (lf 1794243) (lf 68726792429613) (lf 1278059)) (node (lf 1433647) (lf 14698602707) (lf 136905708339384) (lf 16643981379))) (node (node (lf 9597689991) (lf 4094124085) (lf 12913288357932669026382) (lf 3211543)) (node (lf 155037179789339) (lf 8412670172895966150788) (lf 61029808136231) (lf 3277151)) (node (lf 3691372583) (lf 13758931085) (lf 110621361574202983892762670) (lf 15436374118)) (node (lf 1466419) (lf 51682885648454) (lf 68727732019293) (lf 125358687682646))) (node (node (lf 1122437) (lf 1135011022429913260) (lf 17114587343) (lf 3326245)) (node (lf 12819112091) (lf 8486466157489704943750) (lf 1908841) (lf 3342703)) (node (lf 57177155076104) (lf 14966972615) (lf 811091) (lf 126455917625396)) (node (lf 29140480991253) (lf 8255168603) (lf 1139548160517701820) (lf 15772450916)))) (node (node (node (lf 1597573) (lf 30239925518358) (lf 139103322218715) (lf 141304359002361)) (node (lf 7674638247921714299016) (lf 507964) (lf 9445746397716005126304) (lf 3277119)) (node (lf 15100813457) (lf 745551) (lf 1007723) (lf 139647641436176)) (node (lf 7315234853) (lf 15101206673) (lf 17114783959) (lf 14362001475))) (node (node (lf 13221568645) (lf 4094124083) (lf 8265136760400524181660) (lf 3326211)) (node (lf 1243039678052057092) (lf 55531042021381) (lf 486445941139210276) (lf 3244363)) (node (lf 6778298373) (lf 5436448837) (lf 130307497500845) (lf 17046929534)) (node (lf 495430047025643534) (lf 51132995510293) (lf 8389615707) (lf 17046683715))) (node (node (lf 13355835527) (lf 8389107765) (lf 123710025162959) (lf 3326231)) (node (lf 14698111123) (lf 56630687883271) (lf 495453140528185382) (lf 3162467)) (node (lf 6912663591) (lf 8707854109071898083468) (lf 140203773255855) (lf 16644333688)) (node (lf 3959873587) (lf 122609976631495) (lf 68727664902204) (lf 136353804124246))) (node (node (lf 112710479126669) (lf 8523341883) (lf 53332690051105) (lf 3326247)) (node (lf 14966841499) (lf 15638077639) (lf 8121032807) (lf 3219847)) (node (lf 483373) (lf 16040714383) (lf 2056439) (lf 138550545711156)) (node (lf 29140413874196) (lf 14967070875) (lf 69826438225983) (lf 15435915366)))) (node (node (node (lf 1335443) (lf 855785096552530086) (lf 139103053766813) (lf 141304291885304)) (node (lf 1204243) (lf 491552) (lf 6913040483) (lf 3227973)) (node (lf 319523) (lf 12175328519692063703106) (lf 2056427) (lf 12215091254)) (node (lf 11879686285) (lf 6107603027) (lf 16577650871) (lf 15301640259))) (node (node (lf 882795696314450053) (lf 12819341499) (lf 53332690034775) (lf 3227913)) (node (lf 1252047976952643590) (lf 15369609413) (lf 1062977070778040516) (lf 3178833)) (node (lf 125906229502117) (lf 7315497029) (lf 1957999) (lf 12215148598)) (node (lf 16040468655) (lf 50583239688212) (lf 114248139091603012690067514) (lf 125358553464916))) (node (node (lf 1140924423) (lf 103916399665309) (lf 15101321423) (lf 3244321)) (node (lf 121506572230797) (lf 15503843527) (lf 127008828350631) (lf 3342691)) (node (lf 88859811120685952352403462) (lf 7449747535) (lf 7449976913) (lf 17046986878)) (node (lf 12282405043) (lf 135254360342726) (lf 141304224768221) (lf 126458870415456))) (node (node (lf 9731956871) (lf 69823216705591) (lf 53332622934048) (lf 3260715)) (node (lf 122058542678170) (lf 15637979273) (lf 860261) (lf 10939924496)) (node (lf 1433773) (lf 53331750412305) (lf 2056419) (lf 116560447045686)) (node (lf 846777897163571364) (lf 1810525) (lf 69826371108926) (lf 139653412798566))))) (node (node (node (node (node (lf 155655) (lf 17046683755) (lf 155655) (lf 155655)) (lf 1499191) (lf 68725987057749) (lf 140203773386943)) (node (lf 13892968591) (lf 17114325179) (lf 141302345490593) (lf 3309875)) (node (lf 6509830161) (lf 127556637982856) (lf 16712016103) (lf 116557896908816)) (node (lf 1532079) (lf 12396644407632502292496) (lf 1728691) (lf 12214689846))) (node (node (lf 2483101701) (lf 1107989974220161190) (lf 123709890863261) (lf 3187075)) (node (lf 3025491222364862709779) (lf 811075) (lf 59930162520133) (lf 3211591)) (node (lf 1466531) (lf 1695939) (lf 8389501005) (lf 15033663584)) (node (lf 12684992653) (lf 14430150867) (lf 140754200477928) (lf 1925187))) (node (node (lf 2617434119) (lf 16845856923) (lf 69825364451415) (lf 3277077)) (node (lf 1507464) (lf 125908377247941) (lf 1892455) (lf 3342685)) (node (lf 1026915284114751620) (lf 14027432077) (lf 8523735087) (lf 14362632278)) (node (lf 16040583343) (lf 14765695172) (lf 17114816699) (lf 138552693194836))) (node (node (lf 1122439) (lf 139100905971869) (lf 140202699579599) (lf 3227941)) (node (lf 990895282853224602) (lf 127008023109831) (lf 9076843046387410583718) (lf 3211631)) (node (lf 1035923583015338118) (lf 14027448519) (lf 1007715) (lf 117659824472116)) (node (lf 6863008549520194945170) (lf 6241869907) (lf 1153060609606910172) (lf 139653010145376)))) (node (node (node (node (lf 1106053) (lf 139654889193596) (lf 1106053) (lf 1106053)) (lf 34638307581975) (lf 12839492374438441861196) (lf 9445881521099197104318)) (node (lf 114908697059465) (lf 17114325167) (lf 1153045214564942032) (lf 3309885)) (node (lf 15100813469) (lf 630851) (lf 893035) (lf 15771762704)) (node (lf 1053944579064430754) (lf 15101206733) (lf 16712130775) (lf 139650191573046))) (node (node (lf 4630814725) (lf 16711622837) (lf 139103053717661) (lf 3260675)) (node (lf 46732801122323) (lf 1859779) (lf 486445941139456068) (lf 3342663)) (node (lf 6778363941) (lf 1925339) (lf 110016824868412175078228012) (lf 1925276)) (node (lf 4228243495) (lf 14430134419) (lf 140754200363192) (lf 16644595832))) (node (node (lf 11208302727) (lf 8389107771) (lf 123710025195735) (lf 3227927)) (node (lf 10537361555) (lf 1630279) (lf 495453140528414790) (lf 3293535)) (node (lf 3154436103) (lf 15906611405) (lf 140203773452495) (lf 1335403)) (node (lf 3691421747) (lf 51682885648406) (lf 68727732019261) (lf 126458199326806))) (node (node (lf 1187977) (lf 1135011022429847708) (lf 9371954918371161194702) (lf 3162407)) (node (lf 12819112079) (lf 14027382981) (lf 7047274597) (lf 3252619)) (node (lf 6979633160) (lf 16040714439) (lf 811059) (lf 12080472116)) (node (lf 33538661720085) (lf 14967087323) (lf 1153060608667254972) (lf 136354743648356)))) (node (node (node (lf 1204359) (lf 34088551759894) (lf 123709890977949) (lf 141304359002337)) (node (lf 7674638256168252850316) (lf 4161241120) (lf 1153045214564843680) (lf 3326271)) (node (lf 10805813393) (lf 876623) (lf 1941739) (lf 1277987)) (node (lf 7315365933) (lf 1008921229322190992) (lf 17114783927) (lf 14362894422))) (node (node (lf 11074117765) (lf 8254890043) (lf 9298167940976811278492) (lf 3350935)) (node (lf 47832446984211) (lf 11953868503918561476612) (lf 130307766132933) (lf 3260747)) (node (lf 55528894341157) (lf 6241787981) (lf 139104127393965) (lf 12080021539)) (node (lf 11879702695) (lf 50583239802948) (lf 8389615675) (lf 17047249022))) (node (node (lf 13356032135) (lf 8389107757) (lf 140202833862871) (lf 3162395)) (node (lf 14698373275) (lf 12027664488512300269574) (lf 495452590436827174) (lf 3195235)) (node (lf 6912532487) (lf 1695823) (lf 1144045712696983758) (lf 16912449571)) (node (lf 3691405331) (lf 1108007568553951430) (lf 68727664771132) (lf 138552827412566))) (node (node (lf 112711552966797) (lf 4228309039) (lf 53332689952801) (lf 3162411)) (node (lf 14966841487) (lf 15637995657) (lf 860263) (lf 3277179)) (node (lf 483375) (lf 8781650092566125265038) (lf 2023651) (lf 139650057355316)) (node (lf 32988905898004) (lf 14698569883) (lf 69827176546398) (lf 15772467302)))) (node (node (node (lf 1597587) (lf 9076653869361651925158) (lf 123709890928845) (lf 141304291885280)) (node (lf 1543675923) (lf 1597507) (lf 106993846205060452603936802) (lf 3260741)) (node (lf 417827) (lf 1695949) (lf 1941613) (lf 1278019)) (node (lf 15906250925) (lf 5704933395) (lf 2039929) (lf 15302418532))) (node (node (lf 1105927) (lf 12685107355) (lf 69825498701915) (lf 3293449)) (node (lf 12416458889) (lf 13758931077) (lf 1062977070778040484) (lf 3277139)) (node (lf 125905692565637) (lf 7315628109) (lf 8523735143) (lf 548899)) (node (lf 12819226791) (lf 120960574963908) (lf 17114833147) (lf 126458065109076))) (node (node (lf 1140924421) (lf 139100906021045) (lf 17114603743) (lf 3293473)) (node (lf 121508719763613) (lf 13893165191) (lf 131407143297191) (lf 3178861)) (node (lf 127005875364007) (lf 6375989319) (lf 60480388137040) (lf 100067638165556)) (node (lf 12550840499) (lf 135254830145734) (lf 141304224653533) (lf 15033262176))) (node (node (lf 11745239183) (lf 69823216672815) (lf 53332622835744) (lf 3309867)) (node (lf 999903581619568782) (lf 15638077577) (lf 8121032805) (lf 98965710602256)) (node (lf 1417379) (lf 6510223437) (lf 2056403) (lf 117659958689846)) (node (lf 103366442524850) (lf 53332555817045) (lf 141304358985967) (lf 16643981419))))) (node (node (node (node (node (lf 548871) (lf 17047576702) (lf 548871) (lf 548871)) (lf 34638307680295) (lf 68725987057741) (lf 9445881521099734106334)) (node (lf 927837190414786694) (lf 12819292335) (lf 141302345474257) (lf 3178813)) (node (lf 158336117121040) (lf 127557309087880) (lf 16712016101) (lf 117657408552976)) (node (lf 1925295) (lf 15101206735) (lf 1126035161941164210) (lf 15772074038))) (node (node (lf 4630585349) (lf 12416639157) (lf 139103322218653) (lf 3195139)) (node (lf 12013756563) (lf 1614019) (lf 59930162520101) (lf 3227975)) (node (lf 1859747) (lf 1794255) (lf 8389500973) (lf 15302099044)) (node (lf 15906349229) (lf 14698586323) (lf 1153058410315186360) (lf 1597547))) (node (node (lf 4764917767) (lf 9224227824150620029082) (lf 69825364418639) (lf 3293461)) (node (lf 12349341832) (lf 125907840311429) (lf 61029808365639) (lf 3211615)) (node (lf 1026919682161262724) (lf 14832738501) (lf 69826438291535) (lf 15033720928)) (node (lf 16040452239) (lf 1761367) (lf 9372081034554964132026) (lf 139652204838996))) (node (node (lf 9731907717) (lf 139100905906333) (lf 14967038159) (lf 3260709)) (node (lf 8117414157133615939724) (lf 127007486173319) (lf 9076870068535266164902) (lf 3285391)) (node (lf 2550431752) (lf 14966989007) (lf 1007699) (lf 123157382692916)) (node (lf 1482805) (lf 8255152219) (lf 1153060609606910140) (lf 126459138850916)))) (node (node (node (lf 1204357) (lf 34088551858214) (lf 12839492372788973043788) (lf 9445881518900173848766)) (node (lf 114909770817673) (lf 1144019321196298414) (lf 1013431976714698912) (lf 3162431)) (node (lf 1319057) (lf 745549) (lf 909419) (lf 136349106503696)) (node (lf 1417261) (lf 14027432081) (lf 16712130743) (lf 14227767363))) (node (node (lf 9463472261) (lf 136351858475188) (lf 139103053652125) (lf 3293443)) (node (lf 46732801122309) (lf 1613893) (lf 486445941139456036) (lf 3162443)) (node (lf 3557072901) (lf 1053962173398220994) (lf 139104127590605) (lf 16644276344)) (node (lf 7449468967) (lf 8043744303020015894674) (lf 2056315) (lf 16912449603))) (node (node (lf 13355786375) (lf 68723570860085) (lf 140202833862875) (lf 3277079)) (node (lf 12550643867) (lf 56630687948871) (lf 495453140528414758) (lf 3318163)) (node (lf 6912598055) (lf 14832738445) (lf 140203773452463) (lf 1925283)) (node (lf 3959857203) (lf 47834259308566) (lf 68727731888189) (lf 14362173526))) (node (node (lf 86321394720901) (lf 1564735) (lf 1843297) (lf 3227943)) (node (lf 14966595727) (lf 15637995717) (lf 66527500755045) (lf 3187075)) (node (lf 6979616776) (lf 13893165199) (lf 679987) (lf 15772057652)) (node (lf 32988906012708) (lf 14832853203) (lf 2089087) (lf 138553766936676)))) (node (node (node (lf 1335431) (lf 101717107957927) (lf 139103053766869) (lf 141304358969569)) (node (lf 7674638256168252850312) (lf 4161241120) (lf 1153045214430625952) (lf 3350935)) (node (lf 15100813469) (lf 745539) (lf 1958123) (lf 1335452)) (node (lf 11879686309) (lf 1728595) (lf 16577781975) (lf 15033172035))) (node (node (lf 13221601413) (lf 4228341811) (lf 9298154428528259072156) (lf 3178761)) (node (lf 47832446984199) (lf 11953940561512599404548) (lf 128108474179749) (lf 3293515)) (node (lf 55528894275589) (lf 7315529805) (lf 1067481769849749676) (lf 12080930868)) (node (lf 12819243183) (lf 50583239802900) (lf 8523833435) (lf 117661971955796))) (node (node (lf 891803995215036551) (lf 68723570810925) (lf 15101321431) (lf 3178785)) (node (lf 981886983818403986) (lf 12027736546106338197510) (lf 131407277777095) (lf 3228003)) (node (lf 56628540203047) (lf 5436465223) (lf 1076488969238724782) (lf 16912769148)) (node (lf 3959840787) (lf 122060220809414) (lf 563017030879117372) (lf 139652339056726))) (node (node (lf 918828891648401540) (lf 8523341879) (lf 53332555735073) (lf 3195179)) (node (lf 104464343318670) (lf 15638077637) (lf 8121032807) (lf 3309947)) (node (lf 876603) (lf 1712209) (lf 2023635) (lf 12214362166)) (node (lf 101716973740197) (lf 16846119067) (lf 69827176546366) (lf 136354877866086)))) (node (node (node (lf 873787397950718084) (lf 1107989974287311026) (lf 139103322218709) (lf 141304291852512)) (node (lf 3422724115) (lf 565315) (lf 15504023779) (lf 3293509)) (node (lf 811043) (lf 1679555) (lf 8389501029) (lf 1597596)) (node (lf 12684992677) (lf 6107619411) (lf 141303956300009) (lf 15435874371))) (node (node (lf 1543577607) (lf 16845873339) (lf 53332690001999) (lf 3326217)) (node (lf 12349341832) (lf 15369674949) (lf 1044961022799544484) (lf 3178845)) (node (lf 125906229436549) (lf 14027432133) (lf 7449927759) (lf 1335363)) (node (lf 11745419407) (lf 14765695186) (lf 16980599003) (lf 14227955796))) (node (node (lf 1188959098322862084) (lf 139100906021021) (lf 140202699612375) (lf 3326241)) (node (lf 121508719730829) (lf 15503909063) (lf 9076870068535266394310) (lf 3260781)) (node (lf 127005338427527) (lf 7449731143) (lf 7382859880) (lf 12080144436)) (node (lf 12148170899) (lf 1108007568553951430) (lf 141304224653501) (lf 15772418144))) (node (node (lf 13892722831) (lf 11732696719070832541742) (lf 53332488618016) (lf 3326251)) (node (lf 122058542678158) (lf 127557309087940) (lf 991337) (lf 100065222246416)) (node (lf 1532077) (lf 53331750395921) (lf 2056371) (lf 123157516910646)) (node (lf 101167217918116) (lf 68725987057755) (lf 141304358887647) (lf 16644923512))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf2a2ddc5130b75 0x1e0a407c2cf087e 0x10b4397481189e6 0x205612485eb1027) (w 0x86e10d85790445 0x17e2111c1db043d 0xe641e648178b62 0x67c0d080e09033)) (q (w 0x17442b383b49037 0x207e2b385f8903b 0x2086032806b003d 0xf52411c34b00ed) (w 0x83a412c59308ca 0x19e40bc827d0296 0x209e00586290c56 0xcba414c1c7010d))) (q (q (w 0x384072834f07da 0x15e42c184e09057 0x20be29e85f6905b 0x17e4418c5690421) (w 0x116c228832e9067 0x20de2b783cc906b 0x179441cc57d077d 0x20f60e682109077)) (q (w 0xeda41fc5bd0bc9 0x164c1ec48418732 0x211606680e09087 0xf5e1eb857707b9) (w 0xf021eec45305b2 0x44406348478582 0x212e24d84cc9093 0x1b7a426c6f30d61)))) (q (q (q (w 0x16f42f446df8dce 0x214608880c0909f 0x18542de82630bd1 0x2156279856090a7) (w 0x165442bc28b043d 0x216e16f84e490b3 0xf6242ec2df07b5 0x159c2fa485f88ae)) (q (w 0x218e15c83bc90c3 0xf5a432c5bd0bcd 0x9dc2fc486785c2 0x213e30a884e90d3) (w 0x3da435c64b0171 0x15e40fe486d8212 0x21c615c83c490df 0x7ca439c10901f1))) (q (q (w 0x14742f54875839a 0x9fa43cc3fb10ef 0x21ee2b481cf0bea 0x21f62c4858d0fad) (w 0x194243fc46907ad 0x14f442a46318c62 0x19f436786b68ca3 0x16a2440c1790636)) (q (w 0x163c2d448838b1a 0x5e431a867e910b 0x221e1d283be8cff 0x12c2444c595043d) (w 0x9942f4488b8ada 0x223e1378298911b 0x302448c4691085 0x10b41df48938212))))) (q (q (q (q (w 0xc1419f8306912b 0x193437686c8912f 0x194e31a86528c9b 0x1b263a987ad003d) (w 0x6323d6c26503f9 0x184c2d342838506 0x16141ed45a78b12 0x226e28e85ec9133)) (q (w 0x30244ec44d10cd 0x115c1eb489f822e 0x228e2db85f89143 0x22962bb85850441) (w 0x5e2453c56f0771 0x16242d4467d8cfa 0x22ae21384969153 0x22b6088845d0929))) (q (q (w 0x882457c4271119 0x49439d88b18b36 0x76c3d648b38246 0x22d609881f48f5b) (w 0xf1245bc42b10e1 0x208415c83090682 0x22e61d383a9065e 0x105c1f886110c39)) (q (w 0xefc15c832f07da 0xfc615488b90782 0x1c1c45cc06d0181 0xa6245dc103020a) (w 0x184c3eb88bd84ee 0x2306129829a917f 0x31a45fc8bf0faa 0x43c07f48c380da)))) (q (q (q (w 0x231e2d885d4918b 0x1d72464c22d0ec5 0x1dea465c22b045a 0x9dc10748cd8456) (w 0x234609881ee919f 0x11b2469c1cd03dd 0x3dc1b583f387e6 0x176c1df48d581fe)) (q (w 0xb6c1f848d78b0e 0xfc626e84d90246 0x12fa46cc585048d 0x15a443448db857e) (w 0x181a46ec441119e 0x1bb431448df8b7a 0x14e2470c00b0cf2 0x238e25d84bf0346))) (q (q (w 0x239612e82630319 0x1aca473c02d02d5 0x159425748e98dda 0x23b60ed81fe91d7) (w 0xfe2477c4410795 0x12ea478c0d10836 0x92414b48f38a5e 0x23de12481fc91eb)) (q (w 0x83a47cc56d041d 0x99c0c648fb839a 0x4c425848fd84be 0x3e4120828e91ff) (w 0x18d4319490181fe 0x18d60ef80aa8c67 0x12b2481c5c30b0d 0x632482c3b50ad6)))))) (q (q (q (q (q (w 0x7fc0fe8281033e 0x161a483c1db0446 0x4c40b4490983c2 0x632486c4fb1217) (w 0xe641e5490f83c2 0x244e2d885d09223 0x161a48ac27711f5 0x11a430349178b7e)) (q (w 0x246e28f87809233 0x182248ec2df0ec9 0x17140c6491f8516 0x248e29385d29243) (w 0x11841ec492584a6 0x24a61c1847c924f 0x2a495c51f0ba1 0x3ea314c62b0c52))) (q (q (w 0x1104488462b819e 0x24b601c81409223 0x87a497c33b0ba1 0x243e091815d121e) (w 0x5e20fdc1db03f5 0x8a447648e191c2 0x19e633c81789263 0xc6a499c5650959)) (q (w 0x96c0c646b38d66 0x159c2ea425b84c2 0x1fc249bc3b5126b 0xfe249cc7ef0c26) (w 0x170c231893b81a2 0x50a49fc3ab127b 0x7f20a1c1f9033e 0x29c0f24941833e)))) (q (q (q (w 0x250e03780e8814f 0x12f24a2c0cf048d 0x15a42fc49478a62 0xed24a5c8cf1293) (w 0x188c005494d8806 0x13ec3f746238c4a 0x253e14586108c4b 0x1842490c51b1241)) (q (w 0x18724a8c5c308c6 0xabc1da495388de 0x255e068832e92ab 0x256638d88dd0e65) (w 0x84a4adc5bd0c11 0xfec1df495d839a 0xf3c2b7821292bf 0x258e16484be92c3))) (q (q (w 0x23524b2c2530ba5 0x3924b3c20f04de 0x15a42ea4969819a 0x19524b6c1f112d7) (w 0xb241e246558dde 0x25c606680aa92df 0x25d61d4897383c6 0x24724bbc2850c21)) (q (w 0x1dcc309877511ba 0x16ac0a488cb045a 0x162c2d284d90b16 0x19c048491d89b2) (w 0x25ee084873092f3 0x13644bec22b0b55 0x7344b3497f8b16 0x2566084895892cf))))) (q (q (q (q (w 0x1e344ac846f12cd 0x24443bd49598fae 0x22ec45f496791ba 0x25fc16f891d0efa) (w 0x22ee2c584d90b4a 0x22ea45fc0d101c9 0xfc44ac82cd12ce 0x6fc0de846f030e)) (q (w 0x184c02a812302c6 0xb7c26c858b0b4a 0x22ee0a4891d12fe 0x30441080cd01ed) (w 0x6fc0de81230552 0x25fc02a812302c6 0x22ee45d87310212 0x1b448ec10f018d))) (q (q (w 0x259e08480c292b3 0x254e45d85c912a5 0xfc24c0c3a507b1 0x161a4c1c163037a) (w 0x30a122c2450486 0x213436349858456 0x1bc4bc484d8636 0x8f611e826a92f3)) (q (w 0x58a4bbc5c512ed 0x48c02a81bd0516 0x18442d785d4930f 0x21a4c3c253130e) (w 0x3344104989837e 0x614135882b0182 0x261c4c2816302f6 0x48c38686f905b6)))) (q (q (q (w 0x137402a82a90b16 0x40c0f388bb0b92 0x25441974821820a 0x6fc0de8097071e) (w 0x20ae0368187036a 0x48c064822b02c5 0x162c16d806d1056 0x254626e80550552)) (q (w 0x25e400f80cd01f1 0x262e1b5836506de 0x254c20289511041 0x262a410c1031176) (w 0x10e44c349518552 0x1374410840508f6 0x20862c588bb12a6 0x41439089510e09))) (q (q (w 0xaec19749518206 0x25440948987897e 0x234446088d30f76 0x61c0e682530552) (w 0x154091820502c6 0x6f430885c307e2 0x162c0918163030e 0x137426d84d900aa)) (q (w 0x22ec410895308de 0x162c2d54951840a 0x1e1c4c1498b89b2 0x25444c5822b119a) (w 0x11bc02a858b0246 0x118c4c348cd9042 0x234446987bb0252 0x61c1f8877b039a))))))) (q (q (q (q (q (q (w 0x162c091822b02c6 0x208423784db09b2 0x254c30188bb04a6 0x15415488cd06d6) (w 0x208626c858b0b56 0xfc2466c22d0b55 0x1c621f8c76f08de 0x41423f49518212)) (q (w 0x10144c1c38312a7 0x261c41586fc930f 0xfc43b182db12a2 0x58c0de88dd0eea) (w 0x8ac465822d0eca 0xaa42c581230292 0x208445d84dd00aa 0x162c26c85ab05be))) (q (q (w 0x20860cf826c87e3 0x1104415c5b110d1 0x13641f885a49177 0x13642d243f18b16) (w 0xdbc4ab49518b16 0xaa441a80ff01f6 0x262e22b848e92af 0x12fc01885330281)) (q (w 0xe3415d83090976 0x24b425e498d83ce 0x2634496c53911c6 0x58c0bd890d0fe2) (w 0x48c0a485ab0456 0x79c30c880700aa 0x1f9426d84d90b16 0xf124c6c95107e2)))) (q (q (q (w 0xd94247498f855e 0x264e28e855e9323 0x13644c688cd0ee9 0x1ac184498d8b16) (w 0x12fc25d81410686 0x24343ec892d0576 0x1f7c09181490ece 0x25fc0b1817b119a)) (q (w 0x136402a858b0246 0x185c1f8861309b6 0xf0226dc951131a 0x8ac10f492d874a) (w 0x25fe2b684ae92a3 0x14f42fa498d83e6 0x140424f84e4932b 0x1c407449978b16))) (q (q (w 0x266e2a7818c9333 0xf524cec1db03f9 0xf6a4cfc3ab089a 0x16aa4d0c59b075a) (w 0x4a410149a38a0e 0x269e1b68558934b 0x151e2a385491101 0x13824d4c56b09a1)) (q (w 0x14142d549ab893e 0x87c0de8164935b 0x31a4d7c585114a 0x14f426749b1809a) (w 0x159426649b38936 0x108c1c68496936b 0x26e628e85e6936f 0x20d63b0876f1069))))) (q (q (q (q (w 0x3224ddc4570929 0x147c2e949bd80d6 0x27061fd83c4937f 0x270e2c585010b55) (w 0x7fc0fe823b1041 0x27160ae821c9043 0x12c24d4c9a9079d 0x33c07249c7855e)) (q (w 0x272e2f388029393 0x13924e6c53d0f79 0x165c27449cf809e 0x274e1a1849693a3) (w 0xf5a319c6330015 0x1f407f49d588aa 0xa0e144828293af 0x7fa4ecc18504d9))) (q (q (w 0x14ec30449db827e 0x70410e49dd84de 0x16542de82890c12 0x88c0de822093bf) (w 0x126c26749e183b6 0x27962cc822293c7 0x7fa4f3c2e3060d 0x115442149419282)) (q (w 0x524137821a93d3 0x27b629e855e93d7 0x18424d2c2491349 0xa0c11149ef8a76) (w 0x27ce01a80e893e3 0x241a4fac49b09a1 0x16544f8490793c2 0x27de03f837493e3)))) (q (q (q (w 0x277e0ed89df11c9 0xefa459c2051165 0x23a434d49f9883e 0x1494474c2b70636) (w 0x76c42c49fb8a3e 0x634142860a90b3 0x15cc30749fd9242 0x6840a2460d8c1a)) (q (w 0xdcc414460f806a 0x208e01b88229053 0x183a4c4c0511311 0x4940f2460f8242) (w 0x171e28d85c683cb 0xbaa2aac5170aa9 0x145c2ab42eb8552 0x128615684a08aaf))) (q (q (w 0xb2a1d7c2ab075d 0x48c0b142cb854e 0x596091816482c7 0x14da2acc5170ab1) (w 0x145429c45378a2a 0x51609081448a73 0x51a0a0c1210281 0x4840a141478242)) (q (w 0x29e12180a68287 0x269a121c22710b1 0x143429648598a2e 0x56e08d815a8a5b) (w 0xe8a0ecc11d03b1 0xa7c15b43a38546 0xb5615082d4856f 0xad216bc2a105ad)))))) (q (q (q (q (q (w 0x143c2a542b5853e 0x1276288849c8a97 0x267209cc1190271 0x163c4a8499d8452) (w 0x25e608a897892a3 0x243a4d3c58b1359 0x4344ab490f8b32 0x26b627689b292af)) (q (w 0x27ea4d7c577135d 0x143c2a349fb8a1a 0x21ee0e6887a8a8f 0x2a413c119104d) (w 0x189c005462f8c5e 0x2e316800a8c4f 0x5e2316c67502f1 0x19ec0bc46758cee))) (q (q (w 0x19de34081d882f3 0x76233dc68303b1 0x1abc18d41d98d0a 0x1a0e358831a8d03) (w 0xc6a342c6b50635 0x1ae418d46af8d6e 0xe8e35e83a28637 0x1272358c6d70939)) (q (w 0x1b5424e46b58db6 0x1ae636c849c8d6f 0x16ea24ec6d30939 0x1bc42dd46bd8dea) (w 0x16ee37b85ba8da7 0x19b2347c6ef0d1d 0x1bbc351466d8dde 0x18b6377862c8d47)))) (q (q (q (w 0x1272340c6ef0d01 0x1bcc331449d8dde 0x1a2637986888cc7 0x19d2313c6f30c4d) (w 0x1bcc34146758de6 0x1ade37986b68d07 0x18ea369c6f30da5 0x1bb4321463b8dda)) (q (w 0x199637686648c87 0x1a6a337c6ed0cdd 0x1bb4353469b8dda 0x19de37686768d4f) (w 0x199a358c6ed0d61 0x1b9c34e46678dce 0x1aa637386a88d3b 0x5e2005c6e70015))) (q (q (w 0x1b9c34241798dce 0x18f6367863c8d0b 0x1972323c6cf0c8d 0x1b3c34f465d8d9e) (w 0x1aae36786aa8d3f 0x18ba366c6cf0d99 0x1b3c357462f8d9e 0x1a5634b86948d5f)) (q (w 0x19ca335c6970cd5 0x1a5c31f46738d2e 0x192634b86488c7f 0x7a32fc6970cbd) (w 0xc9400f46978f52 0xaae155801e864b 0x7a153c2a7003d 0xa7400f46cf8f4e))))) (q (q (q (q (w 0xaa6154801e853b 0x7a156c2ad003d 0xcac00f431f863e 0x1b563ce801e8657) (w 0x7a36bc791003d 0x1ed400f46d98f62 0x1b9e3ca801e8db7 0x7a376c779003d)) (q (w 0x1e6400f46ef8f42 0x1bce3b0801e8de3 0x7a37ac703003d 0x74197401f8e3e) (w 0x1bde3a0832e803b 0xcba009c013065d 0x1d3c37b40198032 0x1a5e3a78696865f))) (q (q (w 0x29a250c1270941 0x1d3436740a7824a 0xa7639f829c8d9f 0x1ad2156c1270559) (w 0x47c35c46b5823e 0x127608f849c8d73 0x1ac235bc11f0d6d 0x1d2436a411f823e)) (q (w 0x1b563a186d68d63 0x1b6a36bc7570db1 0x1d1437346d98eb6 0x1b9e39d86ec8db7) (w 0x1bc2376c74b0ddd 0x1cdc37946ef8e8e 0x1bce37d86f48de3 0x86a00fc717003d)))) (q (q (q (w 0xa7c4fd46f5921e 0x1bee098898c8def 0x16042ec851d0981 0x1c0e1e283c107f6) (w 0x7ba38fc1310965 0xaaa3a0c1311116 0xefc1e283a90582 0x94c3984761883e)) (q (w 0x7440e788e08ef3 0x7d40f8812f0f23 0x250401881448f2b 0x74364479983fe) (w 0x1e763ff80130032 0x17a23d0c59909c9 0x15f43d3c537034e 0xefc1e287a98692))) (q (q (w 0x7c23d8c41f1076 0x14f43b547b5839a 0x243e27c87689117 0x1c624c6c4f90f01) (w 0x1e9c2f249fb84a6 0xefc1d482a68f4f 0x10b42f649ff878a 0x280e15783c29403)) (q (w 0x28164df856911a1 0xad2503c5b910d1 0x183c0744a098d32 0x15942e8460f8406) (w 0x68c29b4a0b895e 0x283e45381f0941b 0x28460a7815511c1 0x157a509c5bd0c15)))))))) (q (q (q (q (q (q (q (w 0x285e28e8a158a76 0x2866094814902d1 0x133a50dc1dd03f9 0x287624d853d02a6) (w 0xc6a451c43d1145 0x278a50fc37906fa 0x21e42b14a2182a6 0x7744a2487988fe)) (q (w 0x1434287855e9447 0x46c08c8168944b 0x11841d588f0944f 0xeb405548f18b7e) (w 0x334515c1df1453 0x28be16f84e8945b 0x28c635786e10a59 0x1fb2519c1d50421))) (q (q (w 0x11ea51ac4ff09f6 0x5a251bc3fd087a 0x28ee2548a3982b6 0x28f62c984691425) (w 0x14da51fc3fb1135 0x12942b84a41869a 0x291623486109487 0x291e094805902dd)) (q (w 0x1a2e12c81790d15 0x17e2524c07b01fd 0x11a41ea4a4b8872 0x293e0a984d0949b) (w 0xd342f44a518936 0x209616c882494a7 0x133252ac42910c5 0x296624d8a578a7a)))) (q (q (q (w 0x150c2dc84031101 0x228c2fd85f908f2 0x29760a8821294b7 0x201c00980190db1) (w 0x1bc034809894bf 0x298e1fd83b694c3 0x11fa532c51d0ab9 0xb7c3944a6786fa)) (q (w 0x1ebc28f84ac94d3 0x29ae14f82a50f36 0x143428985d31001 0x29be2d889be94db) (w 0x15c2538c5130ba1 0x119c1eb4a7383a6 0x29de2da85d494eb 0xed253cc5930c21))) (q (q (w 0x17da53dc2a3053e 0x12ca53ec5130a1e 0xb7c1ea4a7f8056 0x18cc3504a818b2e) (w 0x2a0e14f802b056a 0x12ba542c28b1425 0x15b42684a878a22 0x29c62868a709513)) (q (w 0x2412545c49b0ae1 0x29da546c5290562 0x24cc2e84a77849a 0x1342547c5290666) (w 0x126c2574a91808e 0xd741b084cc9527 0x2a460228a90952b 0x12b254bc26f041d))))) (q (q (q (q (w 0x4cc53f4a998936 0xce419e84b294ff 0x8042bf85e89537 0x144c28785f4953b) (w 0x2a862dc85f8953f 0xcf42564aa384e6 0x2a9e16f84de954b 0x17d2554c51d0bc9)) (q (w 0x2aae221847d06b6 0xa52543c50d150d 0x129c2b84aad84e6 0x24cc2e944a78b96) (w 0x2abe01c82a69267 0x5aa558c15d0449 0x643584ab38052 0x17e255ac013003a))) (q (q (w 0x4845574ab784de 0x2ae6124829a955f 0xf6255dc43907ad 0xcdc4824abd8b0a) (w 0x16e42fb4abf8666 0xf041a384349583 0x1be421687109587 0x2b1e00e82a8958b)) (q (w 0x2b2619983371039 0x2ab2565c1330961 0x6436d4aad849a 0x2b363e8801d0026) (w 0xf6a349c69304fd 0xed2567c59b05c2 0x106c3ce4ad18736 0x17042f54ad3885e)))) (q (q (q (w 0x28841af84d095ab 0x2b5e0a9849b09e2 0xf5a540c3a51501 0x8fc50d4ad9859a) (w 0x286e00c8aae847f 0x2b6e221843d0d5d 0x297e403801d14bd 0x1f1a56ec5f71009)) (q (w 0x184c4324adf88d2 0x2b8e2a5855e95c3 0x11ea572c51f0ac5 0xdfc23f4ae7880a) (w 0x146c303880686ff 0x147c4824ae98a2e 0xb845634aeb880a 0xe944234ac785b2))) (q (q (w 0xe3c15e830895db 0x2bc62d985d095df 0xf5a579c2550535 0x119c1ea4af585be) (w 0x18c1834af785b2 0x49448b832e95f3 0x20ca48bc2ad0552 0x7040b1483384ee)) (q (w 0x2bba57dc4e509be 0x225c1ca4aef80d2 0xd9c1834afd860e 0x128628c84a095ff) (w 0x2c06183803305fd 0x5a2165c2cb05fd 0x2c160948b0382a6 0x2c1e1a183410bd5)))))) (q (q (q (q (q (w 0x2c261d282ef0781 0x2b82585c1c50aad 0xe3c1804a5394a6 0x26e215ec069057a) (w 0xeb415549b98492 0x2c3e2d885f4961b 0x2424e2c2871389 0xda42ac40db81b6)) (q (w 0xe9458483d49623 0x2c4e53d878e9613 0xb5254aca9508f9 0xac440e4b158092) (w 0x55c107481d8a52 0x5641094b1784ea 0xd6c1ab84cc9633 0x4a40ff4a95952a))) (q (q (w 0xb440ac84d09637 0x2c7e28e85d8963b 0x133a590c45f07a9 0x15943088b238a76) (w 0x1382592c5d50b5e 0x17bc26f84db89b6 0xafc0a24b278b12 0x25c01780789653)) (q (w 0xe1c24a4079812a 0x1572596c45b1657 0x70c0434b2f8a7a 0x1144598c0fb01f2) (w 0x14f45874b33864e 0x2cde30c85a8966b 0x157a59cc6171151 0xebc2c34b3b8a3e)))) (q (q (q (w 0x2cfe2c78b36967b 0x24ca5a0c41f0789 0x1344e74b438a3e 0x88402680c4939f) (w 0x2d0e1298b42968b 0xaaa5a3c3830ac5 0x18448e4b4980ca 0x2d2e29e85fa923b)) (q (w 0x12de01c84b70289 0xada594c2c11651 0x18425a6c6230d32 0x25040a24b4f9052) (w 0x14c42f54b5183fe 0x15142dc888096a7 0xf2c2fd85f906be 0x2d3e2bf8b4e96ab))) (q (q (w 0xfc626f83f109c1 0x12ea5abc28712a1 0xf125acc501093e 0x127c1f84b5b9652) (w 0x17d25aec58b0a02 0xe941de4b5f8a86 0x2d8e2c48a1296c3 0xef25b2c941096d)) (q (w 0x13b42574b67857e 0x16c42fb4b698936 0xf8c1f483b696d7 0x1e6c27c8a6a87d3) (w 0x2dbe1298a0496db 0x124253dc40514f5 0x7342b84b718222 0x18340e380fe96e7))))) (q (q (q (q (w 0x2dde27c879a96eb 0x12b25bcc2c10789 0x2dee152829f09f2 0x44e1c98113091d) (w 0x1c025bdc51f16f5 0x19c0604b7d80da 0x153416d84de96ff 0x13f42584b818b22)) (q (w 0x2e16216871c9707 0x2e1e15182a111dd 0x29ca5c4c2530525 0xe944484b8b846a) (w 0x2e3e53d878f171b 0x26425c8c06b1125 0xa841e7499188a6 0x1ac0604b938546))) (q (q (w 0x30a5cbc111172b 0x33438e4b99845e 0x2e7622c860c9737 0x2e7e00e80130539) (w 0x2e0a5d0c2bf0781 0x2e0e152829f0262 0x5025d1c5b10ae1 0xafc3814ba58346)) (q (w 0x21762cb885c8e07 0x2e9e15282a1149d 0x17aa25cc4b90785 0x2c041654ba9885a) (w 0x2eae2de88ae8597 0xc141b28b070025 0x14143cf4b078612 0xa9414f88fe975b)))) (q (q (q (w 0xbe01780c0975f 0x9dc1494bb181d2 0x2ed60888b2c9767 0xf625dbc10f1171) (w 0x10a44434a4b9496 0x2d8e3098b629773 0x14145ddc58b0b49 0x2efe5c38796977b)) (q (w 0x2f061df83470781 0xa72561cac3077d 0x1c74066871d1722 0x2f0e53d87969723) (w 0x2f162c486170b49 0x10e422e882b0f65 0x2f2628385a4978f 0x2eea5e5c2770bed))) (q (q (w 0x10741e24bcd8a02 0x2f462c485a4979f 0x1e5a5e9c4eb14d5 0x141c5e94bd588ae) (w 0x2f661a4853697af 0x2e9a5edc2771695 0x1ddc282879f09d6 0x17362e684ac97bb)) (q (w 0xf5c1b383ab0031 0x1634183889707b6 0x124244bc4e5009a 0x2dbc3af4bdf822e) (w 0x1ebc3cd88cd17c3 0x12fc299814097c7 0x2f9e588830697cb 0x2fa62c585051199))))))) (q (q (q (q (q (q (w 0x2fae0e682770421 0x2d042bb84b50b49 0x44407f4bed9076 0x181c585860a97df) (w 0x9dc4174bf18b12 0x13525fac5b117e7 0x54c15282a10a7a 0x2fde5968bf089ab)) (q (w 0x2e9a46ec15311b9 0x17840fe4bf989ea 0x2fee1e083c50b0a 0x3045fec1090e39) (w 0x30061d2889497ff 0x2e465c8806517fd 0x302601c46710cd 0x115c4334c0580ca))) (q (q (w 0x30261c6848e980f 0x302e1c682bb0601 0x125a606c2bf0789 0x2e9c3cf4c0f8222) (w 0xf7444e8018974f 0x30461d483be913b 0x2e7e3d28019173d 0x1941708c0b1139)) (q (w 0x13ac2818ba6913b 0x302e0d48538974f 0x123a609c3a91741 0x1640604c1588b6) (w 0xbe0178076982f 0x30662268453173d 0x123c21c83cb0f26 0xa8c150802f0726)))) (q (q (q (w 0x11745d987b29837 0x92460d8345091e 0x45c07180e5034a 0x2e4458983fb0e3a) (w 0xd2c60d43458eee 0xf1407280e304ce 0x306e1a284211722 0x39407181a51045)) (q (w 0x2f1c2478393078a 0x1ddc5c88c1b0f5e 0xd1608683450842 0x1c72411c3cb0f25) (w 0xa8c5d14345868a 0x15f42f24ba3854a 0x2f1e19f8343077a 0x248a60dc06505d5))) (q (q (w 0x434247492384aa 0x14e260fc425183b 0x16c44174c21834e 0x135626a879e9847) (w 0x16942c4858b0f66 0x15825eec77717ba 0x94c2ec4c258a76 0x2efe1a28bbe984f)) (q (w 0x238c0d1834d16b5 0x1e3c15f88db16b2 0x127c3d787a514f6 0x16241a2879717c6) (w 0x2f745df87b30c26 0x30a612981ee97c7 0x1e7a5fccbf90eed 0x184c5eb8bf917c6))))) (q (q (q (q (w 0x2efe5df87b317ba 0x2efc3c98b8f0f2d 0x2f741a285c90c3a 0x2f5e2c688cc971f) (w 0x21725f1c06d060d 0x225c57d4bf9875a 0x225e28282df0b1a 0x1e9444b858110b9)) (q (w 0x1ecc26a8bbf0f26 0x2e3c3d78bdd0c26 0x127c44b44d58eee 0x2efe268879e971f) (w 0xc1a5eec1290985 0x2edc3804c2b85b6 0x30be0328324985b 0xd9c2bc83070156))) (q (q (w 0x30c616c83d707b6 0xf6c05582e10539 0x2dec3d54c339722 0x9bc5c44b7b89aa) (w 0x2e145bd87ae986b 0x11fc1c1870096f7 0x30d407d8103021e 0xd143cb8b910872)) (q (w 0xe0c5be8308986f 0xafc61b847906ee 0x1e5c5bd879b174e 0x2e143d783fb068a) (w 0x19414e4b7b8eee 0x24b4060803316fb 0x11ec3c981031456 0x2e4415182a10796)))) (q (q (q (w 0x18d2515c3450f2e 0x1ac14e8b858752 0x2ff407c80c10096 0x1d7c51584391722) (w 0x1e3a515c3fb16f6 0xa8c1fd8a2b076a 0x2dee6068a2b853e 0x2f0a5fec4050769)) (q (w 0xb8c26f4bc3868a 0x13545b687aa986f 0x1ebc5e1878f16f6 0xa3447e80e496f7) (w 0x1e9439f810901f6 0x1ecc5bd8a2b1722 0xa841e5843911de 0xd1615183450f2e))) (q (q (w 0x9945e1c10901c9 0x1c7261dcb911873 0x2f0c38e4345868a 0x1eaa5e1ca2b1722) (w 0x30fe26a8c3d9706 0x1d7c5bd8a2b1875 0x30ee3cd871d187e 0x30ca5b0c2bf16c1)) (q (w 0x15d42c1802f00de 0x38c26184bf0a5e 0x99c0f781090252 0x7345d38b910492) (w 0x30ec5bd87770e3a 0x2f0c51583450f26 0x1d7c61c871c805f 0x28ac5bd8b91005e)))))) (q (q (q (q (q (w 0x2e7c22f8842805f 0x133429e8c310f66 0xaec42e879f09e6 0x1cfc150802f0586) (w 0x1ddc5d38b91054a 0x1e4c61d84d50f56 0x2bfc1eb402f868a 0xa745638b9f00ca)) (q (w 0x1e9439f82c30576 0xeb43bb8c3b174e 0xd143c9802f0756 0xc140358b7c89ab) (w 0x12ec2978b9f05b2 0x16041d683ab09aa 0x1e4c61d8ba7005e 0xbe3bb8b7b068a))) (q (q (w 0x2e7c4d08c2f0609 0xbc3d2873f158e 0x13561d58926868b 0xd16017859b068a) (w 0xf6410f80f1018d 0x8923bbc02f0b36 0x5ec14c816504de 0x1ddc1138141020a)) (q (w 0x130c14e81e3075a 0xb8416f87010f2e 0xc141c7838d0686 0xd14017859b0612) (w 0x1dde0a4816c868b 0x41414c826f044a 0x28ae42f8796924f 0x21743cf84f7124e)))) (q (q (q (w 0x1c0414e81e3075a 0xd1402c806d00ca 0xbc2cd897d0f56 0x249e1d583d8868b) (w 0x166c1c68b9f1832 0x41414c4aff805e 0x2df6577870116f7 0x2e46017859b09a9)) (q (w 0x94c2bf8b070f5d 0x41414d82250492 0x2bbc5be870104de 0x13440a48b91173e) (w 0xa84113875f09ee 0x1e7c2cd82a50f4a 0xd9457f879705be 0xbc0358309060a))) (q (q (w 0x1eac1a2806b018a 0xd16017859b12fa 0x13425f80310539 0x87c10d858303c6) (w 0x2e9425d4aef805e 0x2aa57fc581097e 0xa740f18aff1736 0xbc113806b00ca)) (q (w 0x2bbc0624b0797fe 0x23bc3d985950516 0x2c1c01782a30542 0x1eca1a2c3450f26) (w 0x2bbe01784410486 0x30a1a2c3450f2d 0x2c1c1a28b7d8222 0x2c1e03280c6868b))))) (q (q (q (q (w 0x1e3a5c8c1170185 0x40c4474b9b925a 0x13440a480c30436 0xa9415085030f3e) (w 0x2e961a284eb005e 0xbc2cd8a7b1455 0x2e9e53d8bd49457 0xa840a484d9177d)) (q (w 0xa4a26cc4eb054a 0x13645dfc22504de 0xbc2cd8ba707ae 0x13661298a2b0b0a) (w 0x2274515c9a10539 0x45c060806b05ea 0x2e9e01787a50e3a 0x17ac5e1c51d0ac5))) (q (q (w 0x1c04124838317ab 0x2ffe08181150536 0x1ac17a80651455 0x1ecc2de8bff0182) (w 0x140c3cf84cd0a7a 0x1e5c38e8b1307f6 0xec426c87af174e 0x1d7c27582a50542)) (q (w 0xd145cd802f044e 0xa2c11244d9974a 0xbc2ca85851457 0x52429e87b30782) (w 0x140c3cf84d1099a 0xd1427582a50542 0x2e6e082829a8f3f 0x123c0b7879703da)))) (q (q (q (w 0x16403682fd0e02 0xfec21c81090182 0x1c7458983b90796 0x13643c9879f0f1e) (w 0x13ac14f82a30542 0x2e94113875f068a 0x193405c42fd805e 0x2400383110896)) (q (w 0xf2c0178205062e 0xc462ca894e8013 0x29ac1a2c6130b51 0x1366017858f09d6) (w 0x13ac3cd82a114b1 0x163c2d584d90f66 0x16ac5d682fd005e 0x1d7a26cc02f0b1e))) (q (q (w 0xf2c577864d9706 0xa8c15084d90f56 0x1d7a26cc2fd0f36 0x1c06113822b187a) (w 0xbf43cd802f09b2 0x1e7e380802e89b3 0x253e26c892d0f25 0x1ebc38e87ad0c99)) (q (w 0x1e3c3cf802f14f6 0x193617e879b129e 0xf6c4a7c2f50189 0x166c10f85850b56) (w 0x3c44334aef805e 0x6f42828165160e 0x2bbc017859b0b56 0x1e6c3cf864d0f56))))))))) (q (q (q (q (q (q (q (q (w 0x2bbe26c879305fa 0x16ac3af84eb175d 0x166c577822103b6 0xbf43cd879f005e) (w 0x13643c9864d0f56 0x13645be879689b3 0x2dda26cc02f0456 0x193626c87ab05fa)) (q (w 0xbf43cd84d91879 0x121624280c289b3 0x1e7e20f8615107d 0xa9414f8b1b0961) (w 0x89c0ed82fd0f36 0x193401784d90ebe 0x13662c7897c85fb 0x16aa326c2bf05f9))) (q (q (w 0x2db43d5858f17a6 0x2bbe32685c9005e 0x1e6c577822717c1 0x2602326c02f0c9a) (w 0x10e42474aef8b36 0xafc5c1879a9627 0x89c5be479b85fa 0x1d7a5b6c02f1637)) (q (w 0x208a5b6cb6d0f36 0xdc41a48b9f08be 0x284c30485e50872 0x165417e82a30542) (w 0x1e4a411c5bd005e 0x1ecc48388ef0b36 0x76c113894113e2 0x2db43cb879b0ebe)))) (q (q (q (w 0xa8c3d2873f0542 0x105c5cf479b805e 0xf6c1df8bc106d6 0xbc2cd83a507b2) (w 0x2e1c3c9864d0f5e 0xd143d98b3f0f2e 0x8ac32687af0b1e 0x1936017879b0f56)) (q (w 0x1e6e2c7850712f9 0x1c724bec3fb0bd5 0x1e640624b6d92ce 0xbc3808b6c96ef) (w 0xa941508a568e03 0x2e9611c82929707 0x7ac0f6862d0ae2 0x1cf40ad81690256))) (q (q (w 0x81415280070f46 0x89c3af829f0772 0x19343c7802f16da 0x157a336c66d0546) (w 0x19b40b885450a5a 0x19b6380830d1706 0x213c41182670505 0x1b7c33687b30c2a)) (q (w 0x1ebc20686bf0d86 0xc5c18687a50e7e 0x1e5c38e83b507f6 0x1e3c01782a3053e) (w 0xcfc5cf430d8c9a 0x27a44c8848f0756 0xbf617e89d508aa 0xbf43c980091725))))) (q (q (q (q (w 0xed41fd82a10f66 0xa8c14f871d022e 0x263cb864d0f1e 0x5a417ec66f02b5) (w 0x2e0c0f589230cf2 0x2e8c2d8827904e6 0x1e8c39e82930012 0xa7c1dc8205000e)) (q (w 0x94c151864d0f1e 0x2db4113875f061a 0x4146164007805e 0x42460b4007800e) (w 0x1c14d81ed02de 0x1e3c38e829f0772 0x2db4113875f0c9a 0x502003c02f0546))) (q (q (w 0x45445c40098342 0x1eac27f80068547 0x1e0178b6d0456 0x1b52186c5951455) (w 0x1f0400c8013003a 0x19361428a22862f 0xf5c1ec82e91619 0x274470466d8b2e)) (q (w 0x83c58b821304e2 0x1c061cc83ce8dbf 0xbfc184836d1835 0xcf41f1831a8e3b) (w 0x1e8e2cc89088e7b 0x208e13d827d1101 0x27da470c0390281 0x23f456a49098712)))) (q (q (q (w 0x2bc3194991831a 0x101449b49f7815a 0x6740d48094926f 0x4c4129852c812b) (w 0x90612080d6833b 0x288e1c3838d0031 0x69c515c23b0319 0x1cf256ac5e90bca)) (q (w 0x7c42e980290c66 0x7c2586c1ef0baa 0xeac59047918f22 0x90407c4b218b26) (w 0x297605b8a5c8483 0x155a5b6c67d0c5e 0x9aa5c1c1c706e6 0xf3a5cfc17b030a))) (q (q (w 0x2e8e05b82130092 0x30a25d3c35705ad 0x1ce25d6c119023a 0x47408d822b119e) (w 0x30c0848714975f 0x2eb439a4715975e 0x46408d81668e6b 0x8b439a411980b2)) (q (w 0x184c3aa8119018a 0x289a08cc7150eb2 0xfec463416789d6 0x1cd62cc89c48e2b) (w 0x1d5630884390799 0x289a4d5c15d1355 0xf323a8c75109fe 0x16140ff486190c2)))))) (q (q (q (q (q (w 0x289e09d8946938b 0x1d625d6c22d0b59 0xe945d04759919e 0x147412485ea975f) (w 0x158c14d83fb17a7 0xe0c0828be188fe 0x2a9e24f8aa697ff 0x183260cc58d0b55)) (q (w 0xf7a60dc53b0872 0x30be3088c2d8afa 0x30c62d5857903fd 0x30ce2d884410be9) (w 0x2bd261cc4051081 0xd0c1844c3b88d2 0xd0c25d4c3d8976 0x163c11585a8987f))) (q (q (w 0x226e124889a9883 0x310e1a881a90a6d 0x299a622c6a505ad 0x8ac59f4a678806) (w 0x16243ac8738967f 0x169408e811b0b1e 0x124208cc1670232 0x4643a8411b88ba)) (q (w 0x4761b384968233 0x23ba0b3c335081d 0x1ce655583570ace 0x25123a8c5991355) (w 0x171c2c3475983c2 0x251612280a701a2 0x47a35cc2a50d71 0xa9435a411f854a)))) (q (q (q (w 0x1276152849c8d6b 0x302a152c2a50d6d 0x16241a246b786a2 0x26ae27789f4868b) (w 0x2f1a1f8c58b07e1 0x143439e49f58682 0x2f1e1168c308e7b 0x296250ec4f51439)) (q (w 0x13bc5494a5989da 0x2076204881c9527 0x28c2529c5bd14a5 0x6440ce4a318a1a) (w 0x28862788a20833b 0x138e271857509cd 0x2a32273c61314a5 0xcd455f4a538812))) (q (q (w 0x2a3e19a8a8e957f 0x21d2564c4091591 0x100c18d4c0b8262 0x126c47f4c3187fa) (w 0x2a742be84b891ff 0x99421685e90bda 0x286e00e8a1a8973 0x15f40d18bd90785)) (q (w 0x9944468a9d0bda 0x310c0744a9d885a 0x19e2623c5ed1887 0x312608c850f0a46) (w 0x2d32625c13703e5 0x185446f4b4d8232 0x313e53185e4989b 0x22362df841b1119))))) (q (q (q (q (w 0x7fa442c2291109 0x15dc2bc83c116ca 0x2a125b2c22d0b52 0x23e42674a858b2a) (w 0x1dfc51087da91f3 0x2ad63f58ab498a3 0x314e2de85950b0d 0x1e2c62ac2431019)) (q (w 0x1b1c2254c578ee6 0x42406b4c598d06 0xed206bc0ff0202 0x2d3462dc31b0802) (w 0x84a62ec1190c66 0xed262fc0b503aa 0x152a497c409125e 0x19040584c61835e))) (q (q (w 0x1842631c1190c46 0x23ac4df4c658a9e 0x145c4cd4c678a3e 0x12424cdc59109d2) (w 0x184c46f411d823a 0x2d405b8c6291bf 0x31ae21385ea98d3 0x2d7a636c1af0ac1)) (q (w 0x9542ea4b5f8ace 0x70c0d28a2a98df 0x3ec43980e301ca 0x83c02280ba834b) (w 0x13c1eb40bb8422 0x3c22b866c8387 0x148c440400f8036 0x46425884af0676)))) (q (q (q (w 0x165c16f899e9457 0x16dc22285f4933f 0x31ce41885f698e3 0x220263ac6ad05ad) (w 0x31de08c8445088e 0x11ea63cc6151509 0x151a63dc47d066a 0x46452d45478232)) (q (w 0x1e5608c879494b7 0x188a508c1191421 0x46400546238232 0x189e08c86268017) (w 0x18a2319c1190c65 0x46431746298232 0x19f608c867c8c5f 0x19e233fc1190cfd))) (q (q (w 0x46431646798232 0x19d608c86748c5b 0x22020bcc11902f1 0x46434548818232) (w 0x2a0e08c8a828d17 0x1b7a5aac11916a9 0x46441146df8232 0x1e4608c87909047)) (q (w 0x27da586c1191619 0x4645b649f78232 0x2db62c587828233 0x59c63ec6850d85) (w 0x2a9e2818aa682cf 0x269a63fc62f0cf9 0x5244d94c818456 0x320e31186369367))))))) (q (q (q (q (q (q (w 0x17ea642c58911bd 0xff423d4c87888e 0x11042fd4c898876 0x1fea35ec5710d7a) (w 0x1bba645c5890b16 0x1f7c00e80130032 0x323e319831a991b 0xeb4648c59b07b1)) (q (w 0x325609881f29927 0x325e0d481a701d1 0x102a4f0c22713c1 0x1572205c6810d7e) (w 0x1afe2a185f506b2 0x9a2435c62710d5 0x1a4a64cc17b030a 0x274631469382f2))) (q (q (w 0x10fc21d86b29937 0x276e11389da993b 0x179a64fc2830c21 0x2fa650c5150a36) (w 0x145c61b4ca380b2 0x1a9c16b4c378a32 0x54c47d4ca58d66 0x32a605b8c8e994f)) (q (w 0x2cea655c1db0b0d 0x16344d14cad8a7a 0x32c656c84d2995f 0x16b2659c5271101) (w 0x54c0b64cb58a0e 0x32e62208b34996f 0x146c1d2859b0b0d 0x1f0265dc1db0a32)))) (q (q (q (w 0x4c40b74cbd880a 0x33062c88608997f 0x89263ac63318e9 0x2ea43964cc38b32) (w 0x238425d4cc59006 0x14540c088e1897a 0xe842b84cc78a32 0x332e05a83cc9993)) (q (w 0x333600a805301ad 0x333e00a805101ad 0x302029c0531201 0x6040e44cd1822a) (w 0x76c1138b5099a7 0x335643583ce96a3 0x1cb2447c88f0c21 0x16443084cd798d6))) (q (q (w 0x146c1378277100e 0x22941ec4cd98a2e 0x271e4e383c2914b 0x146c12482531989) (w 0x29144034cc58a2a 0x11743084a4584ee 0x33761e4821499b7 0x145c28d826f1489)) (q (w 0x6440ca84ae948b 0x9dc2c9880699bf 0x13b46564a45948a 0x13c40a9890a995b) (w 0x73c0e88a1099c3 0x54c54488ce99c7 0x339631986ac9513 0x2202673c4571925))))) (q (q (q (q (w 0x33ae1268ce984aa 0x17a676c1310fd5 0x2dc4d44c839906 0x199433c49a985a6) (w 0x16cc20085d099df 0x33ce12485e699e3 0x9bc13b821b0f0d 0x33de21c894a99eb)) (q (w 0x146c12482531395 0x28440b449cb8a2a 0x33ee056886a99f3 0x9dc5448cdd1295) (w 0x19fc3754cdd82a6 0x33fe2a0888099fb 0x334a680c5890b55 0x30dc0b14cd3830e))) (q (q (w 0x1f7a61bc58b09c2 0x329c21387f507e2 0x604116876f04d2 0x9dc28c818b0a2e) (w 0x32842f28bd1100e 0x1e1c28a851b1006 0x4c45b44ca18456 0x61c28b8c369a07)) (q (w 0x147c6814c378a32 0x8b43b78cc70fd6 0x328461b87f51a0b 0x16c42e94c378456) (w 0x30de61b85ac9943 0x1e1c683c2770bf5 0xfc43fa853d09b2 0x1f4422085190a2e)))) (q (q (q (w 0x1f7c30988071832 0x1faa60ccc370c32 0x1e1c663876f19c2 0x1fd460c822b045a) (w 0x30dc30c87df07e2 0x187460cc5190a2e 0x34146808c3708de 0x146428b83f10fea)) (q (w 0x1e1a682cc191006 0x162c2c787f517ea 0x34143ef8617100e 0x342660c8803186e) (w 0x94c30b8a6f100d 0x1f7c68488cd0ede 0x30dc60c88031a0a 0x306466387ea9833))) (q (q (w 0x1f0260ccd09119a 0x30de1fd8405110e 0xf641eb8055135d 0x110423c4cc7914a) (w 0x17ec0a48cf49a0b 0x28843c34cf593c6 0x201c29e85a90b1e 0x1fac28287f5068a)) (q (w 0x201a684cc190a0e 0x342440188a91972 0x1f4460c85050fea 0xf1415784ac9153) (w 0x32f61fd8cbd09d6 0x342608288c30e19 0x32f423d4d0b8206 0x223a65ec51f0936)))))) (q (q (q (q (q (w 0x200c6858cbd0872 0x1fac28b851b0c26 0x167c28287f50a0e 0x11ea2cfcc191152) (w 0x333c0b2488f8882 0x9dc3c3821b197b 0x17ac124829704de 0x11b4685888f07f6)) (q (w 0x22a42cf88070c3a 0x62c0c3851b0fa2 0x11bc28a832d0652 0x183a2cfcc190a0a) (w 0x1cb458481150862 0xa5c12482530ede 0xe0c308870d04de 0x30dc23d847f0872))) (q (q (w 0x146c30988031a16 0x11bc19683230a2e 0x220c2c68c190a0e 0x33d43f542978b3e) (w 0x1fd414b88070a7a 0x306427585070a0a 0x43c04380d68c1f 0xeb44d780c3051e)) (q (w 0x183c21c886707b2 0x1d3c2cf858d052e 0xcb4194818b030e 0xefa14bcc190a0a) (w 0x1484440459f8bc2 0x2ce43ef460f8a46 0x141460c4883852e 0x223c65687f4911f)))) (q (q (q (w 0x1f7c59b88030fd6 0xa5e4418807052e 0x163c3fa8a1d0f0d 0x1fac44188070b16) (w 0xa5e60c8507052e 0xa4a3f5c2af1381 0x8b43b788839396 0x146c403860904de)) (q (w 0xa5c2d085a30a2e 0x9dc441488f9832 0x8ac11687870ede 0x306414b85a3111e) (w 0x220e096816e852f 0x223e09982b30961 0x22a60aa82d31355 0xf2a4d7c2731581))) (q (q (w 0x31aa4e5c35716be 0x2c2628a851b04ca 0x1dba553c597154d 0x18a25afc72d1612) (w 0x336a60cc67902a2 0xf8c2e84c378516 0x93c2e94cdb8b66 0x101c4404cf58b6a)) (q (w 0x2d7e1288b5e9a17 0x17b2686c3370a59 0x30da687c3fb0492 0x30de2ca85170a36) (w 0x11f2688c2550525 0x146c48f4d13943e 0x247e40385950a2e 0x345628c85150981))))) (q (q (q (q (w 0xa5268bc3350ac5 0x1494205429584de 0xcd42ae4d198ba6 0x157268dc5250ba2) (w 0x9cc33e455d8a3e 0x26d44174d1d84f2 0x200c584872c936b 0x347e45c80869613)) (q (w 0x88c10d85991979 0x89c196818b030e 0x149468b85d0997b 0x142c149824d18ee) (w 0x17dc2a289230f4a 0xe644974d218b62 0x9dc690882a925f 0x34865848b1b0f0e))) (q (q (w 0x1fd406080670cd9 0xb340298a89010e 0x1d3c088890107ae 0x10e42f78329030e) (w 0x2c2458d87871056 0x5b2029cd210fa2 0x8940a48b09982e 0x4ac5084d2183c6)) (q (w 0x142c0b7816d025e 0x1fd460b8d238f4a 0x1dbc04d8d210b32 0x5bc68a8cec9a43) (w 0x30402c80310066 0x30143b78d210d2e 0x1f7c029826f04e6 0xa4c1248cd699db)))) (q (q (q (w 0x145428d8ced19af 0x209a676c8030fbe 0x5bc5af824b025e 0x2d41178ca31766) (w 0x73413b8211016e 0x142c0888ced0f0e 0x1f7c029876f0f4a 0x1a5a5afc803052e)) (q (w 0x33341eb4ca3972a 0xcb40c5826f08ae 0x146c6738ca319ae 0x28ba651c1110a2a) (w 0x145c65387f50b2e 0x9dc48a81490a32 0x14c3b78ca30f0e 0x1f7c4018b5f0fa2))) (q (q (w 0x2d7e03b80e8945f 0x348c0a48cc30fe9 0xa4c137827302da 0x26c0f180c100b2) (w 0x1dbc08882530d2e 0x4ac3ca4ca380a6 0x1845af4ccd83ea 0xc8c0c080c10e5a)) (q (w 0x94c4638ca307f6 0x2d7e029876f0222 0xfec5af8bb10e59 0x1dbc0888253118e) (w 0x62c2e4826b00a6 0x1f7c51780530302 0x1144fb840a84d7 0x17dc1b083e30e7a)))))))) (q (q (q (q (q (q (q (w 0x245441587b50422 0x9ac3c381cd04ee 0x94c2e988c7067a 0x1e942858a2f0b62) (w 0x14e3ef80530ede 0x134a135c35f0635 0x1640b64a2f8292 0xbd42704b5f8292)) (q (w 0x60465b87f51336 0x14640c5874f0a2e 0x32dc3fa418180b2 0x2d7c0c085910317) (w 0x90c428878700b2 0x6063ef8053100e 0x1cb408b84270235 0x33640c542f58c2a))) (q (q (w 0x8bc064829300b2 0x44422e82970f0e 0x1dbc17a880304a6 0x14c4038181186e) (w 0x13fc3ff40538fbe 0x200a029c053052e 0x146c4158bb319e6 0x205c40141818a2a)) (q (w 0x32f439687ad04de 0x187c0c08787044e 0xa5c029880708de 0xcb4194846f08da) (w 0x14c4038441078e 0x11e41fd85e48303 0x1ec34b8a6106ee 0x414396870d019a)))) (q (q (q (w 0x14c66985150a36 0x11ec687829a8317 0x3ea17ac0530a2a 0x296a0c5c0ff0316) (w 0x9443e08b5506fa 0x228c1498545198a 0x1e94285881f0bf6 0xbd228cc0530882)) (q (w 0x150c685418b8316 0x30cc46383ff124a 0x62c40185b104a6 0x187c28c826f04f2) (w 0x11bc23687a50a16 0x1dbc1e3832d0652 0x110414b8aa30302 0x1cb20c0c053100e))) (q (q (w 0x6060c0818b8212 0x265417ac565099d 0x54c62f446d8a7a 0x1d3e60b816e8a33) (w 0x22e438647df8262 0x62c029851b17fe 0x6042f7891f0c42 0x201e14b805308de)) (q (w 0x16441008b050fe9 0x31a43aa891f8af2 0xe6442083b50056 0x2ea42f587c107f6) (w 0x145c28d872d04ca 0x1e1c0c087a50a2a 0x1d56137876f100e 0x8540ea815118c5))))) (q (q (q (q (w 0xed40158c690422 0x2ea43e083991082 0x9242f5872d07f6 0x145428d87550526) (w 0x1d5640387870f4a 0x320c4cdc2491735 0x5a409480250402 0x54c4d48cb718be)) (q (w 0x330430487f50af2 0x6043d285170a36 0x145e02988070f0e 0xddc34b8065012d) (w 0xfec2188479170a 0x3d407080e500de 0x334c196832301e6 0x60207ac05308de))) (q (q (w 0xc8e4038787123e 0xc8c574843901e9 0x40c082872d0e1a 0x9bc14982990492) (w 0x17bc23786210a2e 0x1d5402982970302 0x101c1bf40f58ede 0x8bc68480528303)) (q (w 0x3d4403818b03ce 0xde46184323852e 0x1e94285847b08fa 0x10ec18d432d80a6) (w 0x19fc533832d087e 0x94412582750f82 0xc8c14d8299198a 0x201c3c387a50a16)))) (q (q (q (w 0x18a207ac05301ea 0x5644d44323816e 0x6b40d884ce82b3 0x19c5168696865b) (w 0x2fc396870d009a 0x142e0298103020a 0x22e228bc7ad1005 0x1a5e082870d0206)) (q (w 0x193a386c0530536 0x18ba3aac0bb0016 0x101428b47a582a2 0x884285847b0e5a) (w 0x32ec0ed82270f82 0x14a285c0530b36 0x1a5e14c85178d2e 0x1dbc2858787148a))) (q (q (w 0x11ea285c0f50fa2 0x145428d851712fa 0x1c3412988030492 0x21a029c50b00a6) (w 0xca40c38867176e 0x14c21c80f50fa2 0x10e4137818b01fe 0x231a029c69700a6)) (q (w 0x13fc0294087880a 0x18a2029c2970ffe 0xd7c2b040f5815e 0x1abc096867c830f) (w 0x10c024816c8317 0xca61e7829785ae 0x142e1b083590ac1 0x20641e580471935)))))) (q (q (q (q (q (w 0x1c0228ac0070732 0x1a9c0588297013a 0x1c18d86b30c92 0x15c42a28a3a8a2f) (w 0x19cc05185b718e2 0x1a9435686270d06 0x146e023829f052e 0x289428d89cb030d)) (q (w 0x117463c451b8796 0x1c3665283ce8d2f 0x1ab414b8ba7030d 0x20641e580470c66) (w 0xd741e741878732 0x206405a81868e5b 0x18545094187800e 0x1e1e5a683b48edf))) (q (q (w 0xc6c15b83e315a1 0xfc38047c18d42 0x1c060aa82d302da 0x76411b82330525) (w 0x1fe45d587fa846f 0xed23e8c7db0e52 0x15c23fac2b1154a 0x1ffe28981770cf6)) (q (w 0x200e35082b718b5 0x278c0b4812d0a8d 0xf2c1af8b0e900f 0x1b0c206491f888e) (w 0xc4c206497d8d0a 0x10042d985d49397 0xd5c1fe86b29477 0x11f41e58c7b08f6)))) (q (q (q (w 0x2afc23f4a458732 0x317c2878c8e94b7 0x5aa530c1531442 0x5cc0ec4aa58092) (w 0x16bc2fa41738272 0x5ba582c5eb15d3 0x174a5aac027005a 0xa7c5a64b5f8b6a)) (q (w 0x8540a88c74970b 0xd745c9827719ba 0x2d325c9c399079e 0x9c5a64bab8672) (w 0x16642ca87fa982f 0x144c4b24c378442 0x1a5c3ba4c5b8a1a 0x31e63ae87730ece))) (q (q (w 0x2c3c54f835f1101 0x18bc0ec4ca38542 0x16c4497831a83b3 0x253265dc445088e) (w 0xf9c135494d8562 0x9ae68e85f90bf6 0x2c3c40b81b11945 0x15c424d851a9947)) (q (w 0x1c434886b0146 0xe641f383cb008e 0x32f615983391032 0x5a2660c00712f9) (w 0x9ac0ad8cc5825a 0x89c4f2426b8ce2 0x321c13b851a99a7 0x146e660835f059e))))) (q (q (q (q (w 0x1a9c0518a8b05ad 0xd7c18d86b30c66 0x146c0238b0f0b62 0xedc19c8007197a) (w 0xee415988190796 0x18bc11b451b8732 0x8de24d85710146 0x6b4545c2590525)) (q (w 0x5a40ad817502e2 0x15c434486730952 0xb5c05186a50d5a 0x11c003823718ea) (w 0x2a2a344c3cb046f 0x8240e98169025a 0x1a3424d81530ae2 0x1a2405a862f18ea))) (q (q (w 0x10041e58047000e 0x20641cc831307ce 0xa344ad42098566 0x1f92344c5910a9e) (w 0x3302346c77f0486 0xe641dc83b70672 0x30dc09189f09517 0x30de029822703b6)) (q (w 0x1c6a58dcb1b0f19 0x16f442988af186e 0x30de1fd8b1b0c2a 0x32f61af83570ac1) (w 0xedc1dc82091516 0x278a545c3990796 0xa4c13f814f0362 0x28c2b885b50b9e)))) (q (q (q (w 0xb3c18d86950c66 0x329234ac0470936 0xd7c2ae4cc1997a 0x2e0c3084cd786ae) (w 0x298434a4cd981fe 0x329234ac047059e 0x824545869519ae 0xedc19c80070a36)) (q (w 0xacc40c83cb008e 0x1b5a104c3990772 0x298463a451b80ca 0x15c4051800b0ffe) (w 0x144c18a83190a22 0xce400382b30412 0xf2c02383b70772 0x15c2104c8190732))) (q (q (w 0xf9c63882d7098e 0x1a8c360840d0626 0xadc05186990d36 0x11c19c8007169a) (w 0x2d45a643158796 0x20641cc83148d2b 0x132c0ad431596aa 0xc6c0c9867302d2)) (q (w 0x5c412a835f0ba6 0x328c587882b0b62 0x1c55183150802 0xe641e580470672) (w 0x89c3d643159032 0x1c6c11388488997 0x213c0b6826500b2 0xf9c2b88b1b0992))))))) (q (q (q (q (q (q (w 0xfec1cc82cf11d2 0x31e40518c370672 0x11c5a680b518ae 0x1dfa339c339000e) (w 0x19cc34646c18486 0x1c5a680b518f2 0x1ae2339c0470672 0xf9c16b85710d56)) (q (w 0x2d5433947ad8626 0xc541cc83cb1032 0x6b409c81688ce7 0x173c149827f02e2) (w 0x127433585710b6a 0x28c34c86a10d1e 0x23a45a682b7059e 0x2d7a13fc0470672))) (q (q (w 0x2d5413f468f849a 0x2d3213fc4010732 0x1a8660b815311ce 0x100413f80b51982) (w 0xce400383150ce6 0xf2c02383b70772 0x289410488190732 0xb3c0a788808413)) (q (w 0xbf617e867884ff 0x32941af8c8704f2 0x2a8c441816d04fe 0x19f4096816a862b) (w 0x321c13e827b041a 0x18cc3178c3106be 0xf2c0238315016a 0xc561fe88190732)))) (q (q (q (w 0x18fc66f8b9b00bd 0xb3c4038c3104fe 0x19ce1fe80070936 0x17c31f863d04d5) (w 0x11f4643810504f2 0x19cc652835706be 0xe641e580471546 0x1c18a83fd1032)) (q (w 0x834662867884d7 0xd7c643827d04f6 0x2d431986291862 0xf2c023800704d6) (w 0xacc19c88190732 0x1ccc265878c84d7 0x16ec11a8ba4862b 0x1c3578237046b))) (q (q (w 0x203c0c34237997a 0x8dc05a86331862 0xce400382b304d6 0x20641cc83cb008e) (w 0x2e20c3c40507fa 0x30c447486530006 0x8de1fe8339000e 0x329411b80030d41)) (q (w 0x1c0c38cbd11d2 0xe641e580470672 0x5aa0c3c3fd1032 0x82c0948a87182e) (w 0x72c05187850402 0x1cac2b884cb04ca 0x144c288876d1002 0x11c1048405030e))))) (q (q (q (q (w 0xedc1dc83cb0672 0x61e00383991032 0x82623689eb1695 0x2aca105c16109c9) (w 0xa40b7426b8046 0x145628a80238046 0x61a339c2270f15 0x14442b847ff8a2a)) (q (w 0x9440fa45118a26 0x2bc67d48078256 0xc6a473c0071107 0x17ec2fc835f0b6e) (w 0x2ace34f82b69517 0x11c58dc00710d5 0x305e2a285fa974b 0x209e0e6812b104d))) (q (q (w 0x220a61bc5310981 0x15a441c007008e 0x8c42fc4c8780f6 0x4bc43545b98b72) (w 0x5ba651c047000e 0x2e966518ba5004e 0x20641cc83cb0772 0x1b840ce855e9947)) (q (w 0x1eb415b84c70d3e 0xce41cc83e70ae2 0x1a7415b419d8262 0xf9e19c840d0d86) (w 0x6760988253033a 0x127234fc6af0d71 0xadc4748699059e 0xce41f385cf0ae2)))) (q (q (q (w 0x7cc0ce81f08b9f 0xee4651800303a2 0xe641e58047076e 0x94c400419d9032) (w 0x6740c346c394da 0x6762ca8224830f 0x1aca370c33d0a59 0x33e23d6c4090802)) (q (w 0x272a651c2510496 0x1c67c49cb8616 0xf2c4418186997b 0x2c6a441c8190732) (w 0x14540c34cc1813a 0x52c33c41879106 0x2eac1dc451582d2 0x54c36f4883876e))) (q (q (w 0xc2c4e587869757 0x272e21387328f0f 0x335e057812f10e9 0x335c1cc8c0b1105) (w 0x944125851499bf 0x1e1a673c1cd03de 0x2eaa3c3c6330d8a 0x31d40e685110256)) (q (w 0x5a400383990f0e 0x1c3c38c7502a6 0x4c46734ced8732 0x7342888ced19e7) (w 0x33b600386290732 0xa4c11c82750cf1 0x4ac5d586b90ae2 0x14440038ce704a6)))))) (q (q (q (q (q (w 0x18bc1cc8cf9839a 0x33b467980070c52 0x144466b862919be 0x2d40038399039a) (w 0x8e42b84ced816e 0x8341494239841e 0x33ee2b485d099e7 0x20641e58ced0ffd)) (q (w 0x1af20c3c399030e 0x1a741258291093a 0xadc0f8847d0d32 0x744407835706be) (w 0x11c5d282370006 0xff440c83990796 0x337a11bc3b30806 0x8da1afc047016a))) (q (q (w 0x2064003835f144a 0x8de1d983990796 0x339c0b681ed19e5 0x2914082886b1906) (w 0x1c04e80af0c52 0x20641cc83cb008e 0x14440e6886a86bf 0xf2c023800706be)) (q (w 0x2bc40c809d0732 0x8de1cc82370772 0x2bc5a6833308f1 0x8dc1db83b5013a) (w 0xe641e58047000e 0x200a11bc1871032 0x2bc4fb83570666 0xedc1da8a7108f2)))) (q (q (q (w 0xf2c0238237080a 0x61c00383991032 0x2e9c63641878ffe 0x32f433e86ad1216) (w 0x7440e786330c5e 0x7cc0fa82b3032a 0x2a1c00383b90df6 0x339c43542378262)) (q (w 0xe641e580470c52 0x2bc05680071032 0xf2c40c8047046e 0x61c1cc8131150e) (w 0xdcc30841878ffe 0x16fc52f423781fe 0xd7e542877e86af 0x5aa34ec0431549))) (q (q (w 0x1a741e78045007e 0x1af668e82928d3b 0x25f23ffc12b03da 0xce4518856308e2) (w 0xedc1dc83e9100e 0x158a401c50b144a 0x2916199880f8676 0xcf468b4aa591d2)) (q (w 0xd7c3f24ba592fa 0x337e34b871a86bf 0xd7c5b884270e66 0x33b601a800886bf) (w 0x304679c06b0db1 0x6940668b4d007a 0x18543ad87330222 0x14c05680af000e))))) (q (q (q (q (w 0x157c47e88769a13 0x3fc29d8b830a9e 0xa2c2ca81090c22 0x1dfc3a387250b7a) (w 0x21de0298d090fca 0x32324e5c6151395 0x10bc30880ff06e6 0x1c9414585950212)) (q (w 0x176c4e587e50efe 0xc3c1f0835f10ee 0x2914341435f8872 0x1c1af844b0d8e) (w 0xf8c5d2435f8a16 0x2d3c0ce45db8a16 0x5b436b814900ce 0x33406080590096))) (q (q (w 0x165408b80ff01f6 0x1e2c39887e30516 0x176c1da835f101a 0x12e21c80070732) (w 0xd7e50f880f0635 0x11d42b1833b1461 0x1a7409581ed0536 0x142c512835f13ee)) (q (w 0xd7e21d83991006 0x27dc14d81ed0d39 0xd7c1da8c3108e6 0xe64401850b144a) (w 0x28c4128829286bf 0x15842b185f30676 0x1ffc34e480f8a16 0xccc18d86af13ee)))) (q (q (q (w 0x12c1da8445101e 0x142c401835f0bb6 0x61c0038399144a 0x200e21384908097) (w 0xacc39e81d10c65 0xedc1dc86fb03e6 0xd7466a473d8262 0x1cf415981d1101f)) (q (w 0x1c1cc83b903e6 0x73c65e473d8262 0xfac2b8852310ef 0x31d418d849b1526) (w 0xac443583cf06ba 0x27dc05680af150e 0x4c434e80070e7a 0x327420649cb8732))) (q (q (w 0x272c1da8a9b07c6 0x2b44fb86290d8a 0x2a1c34e873d015e 0x1c1cc804b0262) (w 0x10fc474404b830e 0xfa419c83e7081b 0x144466b83b70772 0x112a1f3c399039a)) (q (w 0x1ffc1f586d10f0e 0x4ac5d586b50ae2 0x18bc4fb851119ce 0x2e8c1f380ad0c52) (w 0x335c0038399039a 0x1c1af804b030e 0x18a4673435f830e 0xd7c0988875015a)))))))))) (q (q (q (q (w 0x73466b85111746 0x12e00383990096 0x23a21afc50b0635 0x29b409783e78a16) (w 0x10242e4825303ea 0x1c1db83b907d2 0xcec5a646c58732 0x7a42b483b30bae)) (q (w 0x2bc1cc81eb0d3a 0x1eb22ebc007015a 0xe6434e8629101e 0x1e1e00380ad015e) (w 0x7a42eb83b514da 0x1b141cc85c903d6 0x176419d835e83d3 0xe6428882531476))) (q (q (w 0xd7e1f5857083d7 0x7a400389f703d5 0xf9a0f5c6c50766 0x7b451d85d90676) (w 0x14441d981eb0d3a 0x1b14057839903d2 0x7ae00381870096 0x193c1ae80b9079d)) (q (w 0xe644fb800b0636 0x2e605680af000e 0x1b1c1498d1d0895 0xf8c20286af0d06) (w 0x1444003850b0812 0x1e1c09581ed0732 0x7a428881eb076a 0xe6402581870d8a)))) (q (q (w 0x15c4295887683d3 0xf3c63a849b1526 0x2e4435831307d6 0x1a7439e80af015a) (w 0x7a40988a53150e 0x12c0c380070732 0x173c34a83ce8173 0xfa40f884050812)) (q (w 0x144466b83b70772 0x7a61cc81cd1746 0x33e20f5c15309a5 0x7a405686290c5e) (w 0x1c1cc81cd1746 0x2e4025818719ae 0x3d3 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,67),(4,98967120617604),(5,1805979735667294212),(7,127008694263955),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,85771705958532),(17,6979493893),(23,1491011),(37,4575337523015324442677),(41,235),(60,515044718053547161499015979150),(67,572025878663045180),(74,8744693534779314937998),(83,100067639189659),(92,4464580488033418526773),(93,10256777048639016419346),(107,8191336257911895769230),(109,547232367410423296172934414472),(122,119989023840511190087385094),(137,123709958094993),(140,17614035677211269650723988750433665028),(141,1153061707440685216),(142,1153045214430617760),(143,218259904036963),(156,10773348927599370608644),(160,98967590576260),(161,125357010657445),(162,125355869642884),(163,125356406513796),(172,468430991934283783),(173,10847144912193109417990),(177,100067236438150),(178,126455515504774),(179,2515281262251981731508037960171586),(185,8194816467083355486296141260275716),(188,1806001728584532012),(192,563003284902903825),(195,57180913590357),(197,2150185509078721687468452836917285),(206,1148522370866495654),(210,70730351792705522963292314),(225,122060220211335),(236,163425616602537183589726994436),(242,837769598330101906),(244,4464580495180378578997),(245,495453140528185399),(253,846777897297813668),(260,6789226047682892324958),(261,74357498236005667501957255),(269,104465954168998),(273,1107989974287311029),(282,1819523527012737114),(283,77078245480477032680243360),(284,3615931166055800913958),(286,1135011022027194523),(287,138001260150965),(288,67103426629303556788863118),(289,17114259637),(290,1108009767241474203),(301,8633927506343123763357),(309,57177154953221),(319,17614360255194815450199068847160786983),(321,9408893424920318804130),(330,12818284576),(331,1468230659973169223),(334,80273342496835),(337,1286289),(338,216060880781411),(339,887298196832829572),(340,896305396087570564),(341,950348591616016516),(342,124804368744580),(346,1459212463857246212),(347,1459221259950268420),(350,112713230590085),(357,8560316187478465282246),(362,1468220762757849094),(363,1468229558850871302),(373,1035945575865442438),(378,554003234286264358),(382,262474118076966323544475885574),(390,140200014921894),(392,1148555359906676919),(394,1144053405720756278),(395,981901280825409620),(397,15053020595190753755202),(399,923326993851793540),(401,119989097627488584571437060),(402,932334193106534532),(404,98531291680774605576454166),(405,986377388634980484),(406,468430992672546863),(407,119860593524899),(418,140204713124024),(427,9372085538152712339582),(431,441404996392206386),(447,436899746557460497),(465,14757800630218742456338),(471,981902380739747986),(491,14899929286),(494,15101255887),(500,52232909922324),(504,9187550532977523703905),(505,9371954918370892693659),(517,262472305979671137239970709570),(518,17614299425299583413403247268545970180),(566,572014334193680422),(578,141302345490616),(590,213861857525859),(592,15436906723),(595,37782953708079925550268453),(603,128106326491301),(604,9445872502353392214173),(613,139100503318685),(618,16510574807),(620,16712007863),(621,616568497283720817802066059390),(625,1071984270166769830),(627,1148557009912176828),(645,6980100175),(648,7181320242),(650,119687567319998165495939108),(651,144297005607451747491633209168225879891972),(652,56630687752211),(653,1134987379641188476),(662,13429788191944442740780),(667,130307430383788),(668,138554371571884),(675,314470321470415540720478142508),(677,13503584176538181550126),(682,139654017630414),(683,131407076245678),(684,139654017433774),(686,563010433540989008),(719,1157564206751039677),(723,1148557009912398008),(732,69825297096763),(733,14905536733288342437946),(739,1144052860663316666),(742,37783470230429187420225597),(749,37480611586224275021602882),(774,1153061708313116862),(775,269902968825080357342314709038),(785,1751936540138848260),(786,138553766936681),(787,1769950938648330244),(788,1787965337157812228),(789,999903583431557277),(790,1751958533056086060),(791,1823994134176776196),(792,3318039),(793,1842008532686258180),(794,115460868882579),(797,3252489),(798,3318025),(799,3350793),(801,3252501),(803,3318037),(804,3350805),(806,9408965480865357799581),(808,69827109380176),(809,3350807),(810,3186971),(814,3318049),(815,3350817),(817,3219749),(818,3252517),(819,3285285),(821,3350821),(822,1040453574143000708),(823,3252519),(825,1135008823070654518),(826,1769972931565568044),(827,14646976032994075500562),(828,1783483730447679532),(829,14757656497436332810258),(830,1819512527466643500),(831,1842030525603495980),(832,14352044320389790793794),(833,14499618272979467206722),(834,14794766178158820032578),(836,1153061709319823535),(837,37480611392548597437677612),(838,1008905830789808182),(839,8389492795),(841,38085074311363111413989420),(843,140204712927415),(845,3252549),(846,468422195505561607),(847,262474119626695511910847709250),(848,2109625644653816218676738436251654),(849,3187015),(851,3252551),(852,3285319),(853,3318087),(855,14942340130748496445506),(856,1026900988382969956),(857,14610298737421724516418),(858,224307217989731),(859,16913375373),(860,222108194734179),(862,1819524075560075308),(863,572024230133956687),(864,1148541062429278262),(865,16912310325),(868,1116972980930379896),(870,3318111),(871,80273342496875),(873,14499708363666732302394),(874,954843394345042004),(875,1134987379439861884),(876,1143994578694602878),(877,963850593599782998),(879,17614360195764021198591594200123359236),(880,13429788191944442880044),(883,819735405523927094),(886,1035908187637710950),(887,1008886589873487968),(888,810728206269186100),(889,657604719426961424),(890,8634116662475946909868),(891,4612176960270029594628),(893,486445941139087380),(896,468430991934529543),(897,1031441423663079484),(902,17614339972785212019921104479910543366),(906,121504558719036),(910,8818588628804915822788),(911,486445941139210293),(918,427889798859579414),(922,1040432681274720431),(924,4685909891720273322016),(928,468429891147628597),(935,10738270244),(936,8781695141208258961583),(938,212945636320753039272520499204),(940,9224227824150620070045),(944,1139534415078375558),(951,9408979023552627589310),(955,11208032264),(956,138548934582325),(968,2150098844208105591415719610859524),(970,262463237818372264577114210310),(972,1026921882258391177),(973,16711983287),(974,1117012568181407864),(975,1148557009039925461),(976,8560329705973257527462),(977,9224412492627606724791),(978,14942159967519330418692),(979,9445872513899271258316),(980,77380587575316034992365765),(982,119688268305299409180672066),(984,1153060608130425045),(986,32989040254996),(992,8275485591804860788177345702281220),(1000,77379738772830983683883104),(1007,87967910371381),(1013,14294949957),(1018,3837377684775725842509),(1025,9445872500154972766365),(1027,3557138452),(1032,1035927977974374454),(1033,1139547059999383672),(1034,76473782579684614331105341),(1035,69827377741886),(1036,51682885672982),(1037,779213455983091866),(1038,68726255427661),(1039,69825297276990),(1040,9298019301845659697308),(1041,2576128490155799620174094440783916),(1042,140202162667727),(1043,21103644531929143198848043130778861572),(1044,131401304367238),(1045,69827377741879),(1046,1071984270166614182),(1047,69827176489022),(1048,67624126308374),(1049,69825297047574),(1050,1013432525396541492),(1051,51682885394454),(1052,16846127317),(1053,1153060608667254997),(1054,34088551882774),(1055,1153061709319864540),(1056,50583374045204),(1057,140202632470738),(1058,846764701413171340),(1059,14295908485),(1060,15101001864),(1061,495453140528439366),(1062,12950091770787864870978),(1063,1148557008301686972),(1064,1843336),(1065,9408979012007419617453),(1066,66527836299344),(1067,1148553157259223218),(1068,139654017376430),(1069,9076843046387410722982),(1070,15503909074),(1071,135255031472338),(1072,572017632124526614),(1073,120960574963917),(1074,1153061709319864508),(1075,14899929223),(1076,69827176415287),(1077,2435213424755130548228),(1078,104464141992078),(1079,135802304004277),(1080,14765695181),(1081,122056328036494),(1082,30240126828564),(1084,76473782309396061136486432),(1085,96113661366432238636785710),(1086,136905774579798),(1087,17114521798),(1088,262470492037476332793191841836),(1089,247613700556306142509884555268),(1090,140754199961781),(1091,14765711573),(1092,1148522370933645490),(1093,1035926878865449012),(1094,1153060607526084765),(1095,468429893161099269),(1096,17114521810),(1097,1286280),(1098,139102516822173),(1099,9187532518028922773686),(1100,135254360244403),(1101,1153060607592603709),(1102,1053968221987332231),(1103,15100780680),(1104,15101255878),(1105,69825498669118),(1106,9076798001592225161382),(1107,46733808001044),(1108,544992186539368455),(1109,9445872500154033242269),(1110,140754602959056),(1111,9445872513899069612189),(1112,968375087236792486),(1113,118209849516195),(1114,55529364168724),(1115,14295867549),(1116,1310865),(1117,572025878663061559),(1118,8523276320),(1119,990912327162527901),(1120,8389042208),(1121,12349341841),(1122,122058542555278),(1123,69827377725500),(1124,1121512867863625780),(1125,136901613240372),(1126,136905708339381),(1127,69822679760934),(1128,55529364168754),(1129,32989040255012),(1130,76775054650753708889211022),(1131,77682819070750988950978738),(1132,9224322400842373619866),(1133,1044961022799683748),(1134,572013784035156023),(1135,9408979025203304448222),(1136,8707908163813707776172),(1137,76170960756909156876255428),(1138,9335106447525834768546),(1139,3136189716049103593478),(1140,262473514794756239832709087236),(1141,554002134774620196),(1142,101167352160420),(1143,572010484829143110),(1144,139102919516317),(1145,9335097462319832735940),(1146,12684083232),(1147,101167217918013),(1148,4058752127206357917734),(1149,34088551882790),(1150,9335106447525364908189),(1151,468430992873914421),(1152,9371945888628964851854),(1153,9408947487359716966578),(1154,3984965149814021595204),(1155,9076852027745256251554),(1156,1071978770998018193),(1157,57181383073830),(1158,6778429478),(1159,1026919679208005684),(1160,572010484829167686),(1161,69827377856604),(1162,69822679785510),(1163,5132058759699407531524040141357188),(1164,9445881521099734106327),(1165,1026920778988101686),(1166,12349218951),(1167,572025877991931983),(1168,1148555905367113890),(1169,8389607469),(1170,68727664451629),(1171,135254830178519),(1172,53332622442513),(1173,68727664844892),(1174,14430150852),(1175,563017029469773901),(1176,136901480063140),(1177,4612172464368527114300),(1178,68725651431484),(1179,563003285440069692),(1180,9482747975546707083364),(1181,9224371956933029675165),(1182,1148538865957093533),(1183,1148538865957134493),(1184,101167217918125),(1185,8117414157133615865989),(1186,5152356035464600899818151333830811),(1187,9335097462319832473764),(1188,69825297104947),(1189,572008833883758630),(1190,454916894383292493),(1191,15637995704),(1192,136901949841586),(1193,53332488618001),(1194,108308070047826),(1195,8634089648575770771613),(1196,1507473),(1197,9445881522749001547966),(1198,30240126844950),(1199,14295908445),(1200,391851654179504150),(1201,8560320698775009263749),(1202,68727664902197),(1203,1507485),(1204,990895282853224595),(1205,68725651243059),(1206,563000534983155732),(1207,125908847075461),(1208,115460667580563),(1209,115461003124883),(1210,117110270566547),(1211,1148553160883421371),(1212,936835043887792261),(1213,16912752764),(1214,307041169819187842248950251586),(1215,486445941139071012),(1216,135254830145749),(1217,6510313489),(1218,16711606432),(1219,68725986992145),(1220,113260906021007),(1221,1013430876867526816),(1222,1026920778719633462),(1223,14765695045),(1224,626468995135826796303411855517),(1225,15905701992),(1226,69827176489054),(1227,1121523316177813670),(1228,8117414164280642871441),(1229,12684369937),(1230,136901815623861),(1231,127008694296791),(1232,118210789040275),(1233,136905708314808),(1234,101167216959525),(1235,16711999672),(1236,3837386685925653004295),(1237,544992186539229222),(1238,69825901404198),(1239,8523726907),(1240,101166278246535),(1241,752170963739402341),(1242,4685968447862754295870),(1243,1153060607928934560),(1244,1153060609605869629),(1245,1153045214095081632),(1246,12349341829),(1247,68727664844860),(1248,14295793757),(1249,136904701681848),(1250,116010826244260),(1251,66498779337593108009074724),(1252,990895284665188509),(1254,1035944471051493460),(1255,9076843046387410083975),(1256,8781690634858913120422),(1257,9445800442560800989344),(1258,140202833797318),(1259,999903582626250897),(1260,1135011021691650204),(1261,1031424932129947781),(1262,9445881521099733065791),(1263,5192928284428055190603983178080418),(1264,135252212621487),(1265,495453140528439334),(1266,1040435979876753589),(1267,1044962121102721159),(1268,140202833797330),(1269,101167351193639),(1270,69826236973159),(1271,9408965512753543889007),(1272,77077654905422054855901346),(1273,8117414159882596360325),(1274,1153060607123661005),(1275,15089819494550180372486),(1276,139103322153170),(1277,98966516506685),(1278,633902378211967181993612247202),(1279,990909026882601092),(1280,9445872506201682968733),(1281,120960574963781),(1282,68726255222837),(1283,69825297080375),(1284,1747442840008957956),(1285,4612172464368527310884),(1286,130307430383781),(1287,382843355748802580),(1288,262474420603587145679784525828),(1289,9445881522749001416894),(1290,16039903336),(1291,16040960104),(1292,11208532072),(1293,8634058124478226407589),(1294,69825901404215),(1295,15053020599039849799746),(1296,60480052568119),(1297,1053966022494265479),(1298,876648),(1299,9335097462319832539309),(1300,118209446625427),(1301,17614380564842425028692158333682303012),(1302,118209647976595),(1303,752161617890566214),(1304,307042076661112988414421516332),(1305,34088551628819),(1306,16644866153),(1307,572010485097603104),(1308,88859885123839427820683270),(1309,68725584339004),(1310,1153061709319692478),(1311,1153060605445120093),(1312,130307430523052),(1313,4501496501875354673202),(1314,6979952709),(1315,11074084968),(1316,999903581619495047),(1317,9076766473642228793406),(1318,1148553159339819206),(1319,468430992672604215),(1320,468430992873930807),(1321,563007134804648013),(1322,139102516822221),(1323,572014334193713222),(1324,69825901404230),(1325,31435797989182994966487072),(1326,47832447205383),(1327,1144034165945630846),(1328,17115859191956264768328787597826506756),(1329,121501739794452),(1330,130299510718544),(1331,53332018831392),(1332,118210855927910),(1333,138553766772803),(1334,16912310332),(1335,69827377799228),(1336,8389484636),(1337,549493036112371767),(1338,14430101702),(1339,8389361723),(1340,9408965508355497582782),(1341,68725986992195),(1342,8523702334),(1343,486445941138825221),(1344,127008492937429),(1345,3099395315889445421062),(1346,1153061709319749815),(1347,58830852235300),(1348,572014334193483831),(1349,1010197459362776192571587182654),(1350,4612154448320146350157),(1351,563007134804615245),(1352,468430992672219143),(1353,544994935452770340),(1354,3837386691975785865248),(1355,105007051849766),(1356,486445941273698372),(1357,468429892825489444),(1358,9445872501803636400285),(1359,8523702366),(1360,69825297104955),(1361,8523595835),(1362,262474724089564780231114899460),(1363,130857387729111),(1364,1153060609606778989),(1365,572024229395554336),(1366,69827377455136),(1367,108312969494662),(1368,9076838520244908998831),(1369,1824012829767278596),(1370,1026940575633997924),(1371,105011884277854),(1372,1548320),(1373,14430027871),(1374,135254830145715),(1375,468429892288651341),(1376,69826370846779),(1377,9298167939327208341660),(1378,995412625301930000),(1379,70730204196258027511496836),(1380,68725181653069),(1381,468429893160960005),(1382,981902380337037398),(1383,118211594346631),(1384,50583642480708),(1385,9335169515514481582200),(1386,633901773896631326170330546338),(1387,56631627472951),(1388,14899929159),(1389,122408425186410819356295234),(1390,1143981382944251966),(1391,1004420928631717972),(1392,1148557009912430780),(1393,110621361560691085499023406),(1394,68726456885328),(1395,563003286044188704),(1396,137997233012830),(1397,4612154448320481894468),(1398,14430150789),(1399,122060220833975),(1400,68726725247067),(1401,8388976672),(1402,15503966423),(1403,135254360342735),(1404,1044949476047986823),(1405,74357498236005667501949062),(1406,8560298169780749336712),(1407,8560320690527531335812),(1408,127557309087877),(1409,57181517307940),(1410,76473265944723366846775390),(1411,12349341831),(1412,10738270246),(1413,131407076245695),(1414,170161456337575601869779096912309474443270),(1415,69827377872990),(1416,139654017458350),(1417,1013430876397371487),(1418,1468220762757849127),(1419,56628540227631),(1420,463901001544548359),(1421,243207025469734916),(1422,3837386691974577709063),(1423,130300517253180),(1424,140202431144134),(1425,1076417492459208742),(1426,42374132388109497791028127430919815206),(1427,9408961004756541432034),(1428,117111210213541),(1429,1153045214564835488),(1430,140752589545632),(1431,572016533284118608),(1432,8191282198221545406598),(1433,8302021209458958532742),(1434,69827377815646),(1435,1139547611433017528),(1436,140204444491960),(1437,68726859563109),(1438,619044376919506660841263349906),(1439,139104932864183),(1440,139103322153156),(1441,563007134804508725),(1442,1107986675685277831),(1443,59380608016401),(1444,950348591616041092),(1445,69825901346878),(1446,30225949706249592599789572),(1448,125356607971460),(1449,9335178527112722612397),(1450,6979887109),(1451,136901480038575),(1452,1121526065091354820),(1453,120960574652581),(1454,1121527164602982497),(1455,68726724984891),(1456,125908847091925),(1457,1148557009912316094),(1458,1153058409442615477),(1459,125908847075538),(1460,59380540940324),(1461,69827377872958),(1462,1121532109115932726),(1463,8389435445),(1464,140752589668572),(1465,549493036112338997),(1466,9445881505702812704928),(1467,125356675080370),(1468,14765695109),(1469,6510067729),(1470,1843384),(1471,10738606213),(1472,1148545463832297679),(1473,16040902799),(1474,3689691126247949647876),(1475,69825498636355),(1476,8389115957),(1477,441397847553171511),(1478,17114521813),(1479,9187532518029124100278),(1480,15101001885),(1481,2576123539907131835090954665213956),(1482,1310853),(1483,1843333),(1484,136351657132192),(1485,6510051345),(1486,9445881514501254799550),(1487,138551150149807),(1488,15369674962),(1489,391858251249369095),(1491,1468229559052197894),(1492,9335178530960543547549),(1494,140754200363189),(1495,15369691349),(1496,990895282853224581),(1497,8523317303),(1498,17181712591),(1499,145),(1500,139102651064525),(1501,140754200363239),(1502,17181909223),(1503,1107986125593821244),(1504,14295908557),(1505,15905652816),(1506,140204444549345),(1507,136904768397476),(1508,140754200477925),(1509,69827176546359),(1510,140754200355045),(1511,123709353992388),(1512,140754603155688),(1513,1139548159443050557),(1514,9335178522162772115536),(1515,136904768676021),(1516,130307430326444),(1517,69825901346871),(1518,1062977070777794597),(1519,1153045214564941981),(1520,9335178458384990601248),(1521,127557309087889),(1522,586853704768434610782174871684),(1523,9372022477312031572104),(1524,16711999669),(1525,69822679785494),(1526,633901773859715322775500136659),(1527,123709957849230),(1528,77380661420850670529659086),(1529,69827176489015),(1530,69827377815607),(1531,633902378359608692979168690336),(1532,15503909011),(1533,9482765981703577469109),(1534,563003285440184388),(1535,1139548151658323985),(1536,139102651064477),(1537,14430101639),(1538,1310855),(1539,15101255815),(1540,1013431976714674336),(1541,55529028624404),(1542,15369732309),(1543,140752589652176),(1544,14765695123),(1545,15369674899),(1546,1013430876397756576),(1547,69825297104943),(1548,2150098843603716468584701136879620),(1549,1153061705090981983),(1550,1013431976714698909),(1551,1013431975909367965),(1552,138554371571901),(1553,69827377815614),(1554,16039870544),(1555,68726725247029),(1556,68723033915428),(1557,1044962121103302792),(1558,1130538761300140230),(1559,77078097870495646521802942),(1560,123314344747336099095494722),(1561,572025879535558743),(1562,12818817077),(1563,9335083949869669654692),(1564,563003285574426644),(1565,17114652887),(1566,8560320698774472654984),(1567,8560320698774741164228),(1568,17181909175),(1569,8744783632612264771741),(1570,1765467134257324038),(1571,77380587534779238151618717),(1572,14610321265866765189166),(1573,454892702778163205),(1574,9408979023553500029150),(1575,77380587633867219133939732),(1576,8486511180285865664608),(1577,9408979012556504359090),(1578,1135007723559043196),(1579,1134976383651856436),(1580,311992929976338370547801489474),(1581,8389484597),(1582,170158797759864816824706172686144343425028),(1583,47832447107091),(1584,13503584176538181550119),(1585,2435204416456364179460),(1586,77078245480481981489201327),(1587,563007134804443172),(1588,26296571794562482562048004),(1589,9335178530961348853917),(1590,57179973738535),(1591,68727664771117),(1592,69826371084375),(1593,572017629976780822),(1594,30830486412040401280090116),(1595,2576128491667288936085707345477676),(1596,6641395388264651079732),(1597,53332622811168),(1598,12876304794493026664514),(1599,262463237744553761983627837444),(1600,16711999671),(1601,2435051291319650533380),(1602,1148557009912447198),(1603,891803995416363143),(1604,436899197473169440),(1605,136905774579814),(1606,1008926177124515936),(1607,262470492037476332790507159556),(1608,122060220809399),(1609,122060220588179),(1610,55528894382100),(1611,1067474069577007261),(1612,103915929854108),(1613,2435204417556077133828),(1614,119687567288493311217205314),(1615,5172633493308538258687149508755618),(1616,69827377856572),(1617,2150192940647523524078735307456516),(1618,262474119257666047147430658054),(1619,56629010030645),(1620,17614096576439607659654618920056406020),(1621,9224480046622017249461),(1622,69827377815653),(1623,136904567349432),(1624,8191322703127045267494),(1625,2535571103424878000936832075251758),(1626,140754200338616),(1627,57181517307912),(1628,572025879065796695),(1629,1010197460063806521014512951362),(1631,57181383073800),(1632,243207025671061508),(1633,1040435979809603750),(1634,57181383008294),(1635,74357424408490927763939490),(1636,549493036447842323),(1637,423386199232012307),(1638,32038969460250520578064390),(1639,8191336257911895941255),(1640,10537279624),(1641,127006345191605),(1643,46732935602181),(1644,77078245480481431733387424),(1645,68726725271643),(1646,572014334193623095),(1647,1148557008301162550),(1648,56631627276341),(1649,262474420603564631530274086916),(1650,1472713363241877508),(1652,2535563670948496279326199804018734),(1653,309517049676330112222436499502),(1654,12080947341),(1655,1319612968828518444),(1656,68726725238869),(1657,1143994578895945854),(1658,68726724976693),(1659,1004372540053184550),(1661,68726725247027),(1662,1652879341253935148),(1663,2251609940426824538008949281472556),(1664,140204444549304),(1665,59380540940341),(1666,572010485164728400),(1667,69826371108919),(1670,13429788191944442781740),(1672,8389115949),(1673,123314344747336649186754592),(1676,20771662150583261997584844121507905596),(1677,563017031013433421),(1678,1819524075560099884),(1679,927837191488528518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753178,get4 s2753178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18bc33e814b1215 0x7bc056824f04ae 0x2e8c0f4813110ea 0x2e40e68cd70a22) (w 0x12e00383990096 0x1a0434c8b55056d 0xce41f480070173 0x7a61cc83b70772)) (q (w 0xf3c0518b5510d5 0xee400381e906ba 0x19a40b941e98732 0x14000869d1566) (w 0xedc1dc833903d2 0x289402581870732 0x142c19c8c5882e7 0x347456041e9800e))) (q (q (w 0x7a422380b887cf 0xfa40b98511000e 0xedc1dc8339030e 0x1140b640b98732) (w 0xd740b9c3cf007e 0x173e00088e903d3 0x16542b0828b13dd 0x175e3ba875d0b7a)) (q (w 0x193e18a85bd17c1 0xedc23884730bae 0x110462b84390732 0x2e602581870172) (w 0x1b0430a88af19bd 0x291c05f46958b7a 0x1f94113811111da 0x315c63c86950f1a)))) (q (q (q (w 0x8c0038aa48d2b 0x1b042ed83b48d83 0xac00388e88d8b 0x23b4094869c8e7b) (w 0x1444113809f03b2 0x1b120bbc00702ee 0x11140038399144a 0x2df20ecc695088e)) (q (w 0x1a563b987e30ce6 0x2e402581d9030d 0x11c436083b483b3 0xa2c308853b0ac2) (w 0x1db43ae85bd0b2a 0x10fc21c83990eea 0x1b02362c43b0882 0x10ec21f839902ee))) (q (q (w 0x1e1436047878056 0x1b0621d843f0f0e 0xed423884730c9d 0x1b1422083990d82) (w 0x2e40ec844118ae 0x15c205cc04b030e 0x289462c41d98be2 0x2d451945f18a16)) (q (w 0xc6c5aa86328c9f 0x193c53e84470b9e 0x193a2f8c5f104ee 0x5aa0eac1d503b2) (w 0x317c319802d004e 0xce41f485f082d7 0x1c1cc83b70772 0x17c62858c5883b3))))) (q (q (q (q (w 0x8c63146339002 0x5b2362c0070d83 0x1ffe0a887878086 0x2dc0a88787079d) (w 0x14c40a047878c4e 0x8540a886c4901f 0x21de0a982d690d7 0x1a643ff816b0d46)) (q (w 0xc3c18c87c1056e 0x2d3218cc02b000e 0xc641e7809d016e 0x61c0038399061e) (w 0x21dc1e743198056 0x1aa400280b518be 0x112c36386cb0f0e 0x61c00383990632))) (q (q (w 0x2745a643198056 0xc2c1ae81e9079e 0x1c1cc802b0632 0xc660c380b903b2) (w 0x1c1da8a250bb5 0xc660c383190732 0x176e13b864f1725 0x176c362c0b70d89)) (q (w 0x1ffe13b864f0056 0x1b1443bc27710d5 0xc640ec82770c9e 0x7660c3804b0172) (w 0x1bd20c6c0530319 0x14c483431980a6 0x1bd602988fc8d8b 0x238a12dc05304b5)))) (q (q (q (w 0x14c4ab48e380a6 0xa0e029828291db 0x27f2472c05311c9 0x14c4ef48fd80a6) (w 0x255e02989f0920f 0x62009c0530025 0x14c00e401980a6 0x272e0298ac6803b)) (q (w 0x2b5244ec0531139 0x14c44b49df80a6 0x27c60298b8e912f 0x26424fec0531445) (w 0x14c0d2499180a6 0x286e0298a1a834b 0x762029c053193d 0x74c11c4a238b92))) (q (q (w 0x317c13580b08473 0xac0038c629467 0x291c05b8328948f 0x12c1cc87870d4a) (w 0x10fc2e480b9000e 0x1e1e0158a23030e 0x311415286d30ae1 0x27c32783cf04e2)) (q (w 0xe643c38005016a 0x110421f85c90172 0xa960c38a230876 0x16ec14c82070ae1) (w 0xa6c51982079716 0x30c435786490d72 0xa941da84730806 0x10fc003804b0732)))))) (q (q (q (q (q (w 0x288c2208a250876 0xa960c385c90172 0x1ae414d820702d5 0x100c61886af0b9e) (w 0xa941db83b908e6 0x2e40038399144a 0x10ec220843f0b92 0x318a103ca23030e)) (q (w 0x1a82135c00704d6 0x9ac1db83b90806 0x81c0a98c5f1352 0xe642e480b91446) (w 0x2002103c0070096 0x64451c426b94e2 0x191433381388323 0x11ce0c98138854b))) (q (q (w 0x12742b882330cf5 0x28ec23986610cce 0x29c439e83eb19b6 0x1401583b30172) (w 0x61c02581e90d3a 0x12742b842338732 0x317415b809f0d32 0x61c1cc873d07d6)) (q (w 0x8cc01580b9000e 0x1db40bb8784893b 0x1274660872c82ef 0xac0bb81870466) (w 0x5b2119c3990096 0xa5c0b9449d807e 0x16ee16b83ce82e7 0x1b2c35481731982)))) (q (q (q (w 0xc3c19d89130896 0x61c1cc82330616 0x5ce01583b30172 0x5dc32081e90d01) (w 0x1c00280010162 0x19161ae8ca48467 0x8c0038cc1079e 0x75436046678466)) (q (w 0x1924519811f02a2 0x12c1cc8cbb0f5a 0x29ca0eac187000e 0x1c04631467b8b6a) (w 0xf3a350c0070096 0x7a61ae81e91982 0x1bc2346c68d0ecd 0x90c39946a98026))) (q (q (w 0x53c14b46b98e36 0x18dc33a86a30d83 0x330402f83cf0c72 0x18e634e816902de) (w 0x17c1e786c102d9 0x191c0588005013a 0x19a4351862d0c7a 0x95431c81390cc2)) (q (w 0xcec23f85d9020a 0x10fc025873d0666 0x81c13581870876 0x2ff4015840514ee) (w 0x146435046398732 0x8540a88a468a33 0x10ec20646618c9e 0x11fc14885d8881b))))) (q (q (q (q (w 0x198420683330676 0x9ac015863918d2 0x61c1cc840517fa 0x103610380070096) (w 0x19d409c814f02d1 0xcec33185d904aa 0x5cc2258c590d8e 0x1034003804b030e)) (q (w 0xe641da802b14ee 0x1a7415280b08c73 0x11cc0b442a5800a 0x15c43e084c90cd6) (w 0x336c04e809f079e 0x18e4350830f07d6 0x1c025818702e6 0xe641da802b081a))) (q (q (w 0xe641da802b03d2 0xd7462c4173830e 0xe6464d81e9879e 0xf8c20680070096) (w 0x8cc0118409030e 0xe640b983e30812 0x23da0b9c04b030e 0x1e1453681cb044e)) (q (w 0xe640b9876d0a22 0x112a0b9c2070096 0x19e4365811f06be 0x27c62f814b02f2) (w 0xf3c1ae82a518c6 0x3162152c00718d2 0x95451d85d90676 0x146453b840d054a)))) (q (q (q (w 0xac63483cf06ba 0x5cc003804b076a 0x7a2152c1870732 0x1c025839918d2) (w 0x61c1f18173081a 0x289401182a50812 0x2dac4918d1c82e7 0x27c1e78571098e)) (q (w 0x1abc11986a11936 0x16c44978667088e 0x5cc1cc804b088a 0x8ce0118187000e) (w 0xe64119802302ed 0x143c0ea41778096 0x1ffc66e85f7076a 0x111c2d8817704ee))) (q (q (w 0x12c0c3839902e6 0x5de00385f082e7 0x102461c818707d2 0x7561cc8173076e) (w 0xe640b98b550771 0x75422388e88467 0xfa41dc80070466 0x5cc1db8409030e)) (q (w 0x9d433e41d58732 0x9bc1468adc8467 0x634367808117de 0x334100813b027e) (w 0x92408b80e5019e 0x1f74536872b0396 0x143c3b685110fd2 0xfec0ea874d0a26))))))) (q (q (q (q (q (q (w 0xe640b983b71872 0x81c0c384390096 0xed4400873c82e7 0x10ec21f8399076e) (w 0x5cc10381d9030e 0x7561cc83b5148a 0x54c152cc610ac1 0xd7e40086af0dd2)) (q (w 0x28cc1dc85cf02d5 0x100c618864906be 0x110421d81d508e2 0x2e440081d9087e) (w 0x61c1cc820702e6 0xf3a05cc0070096 0x5a20b9c16d007e 0xd7465281d584fe))) (q (q (w 0x14ac34e8c9b079e 0x17542ec85b50956 0x1c02581871476 0xe641da82b314a6) (w 0x27c63141d98172 0x12ac252869d0ae2 0x81e00383eb19b6 0x5a40d781ad16d5)) (q (w 0xfae01180b086bf 0x14ac2b881d703a9 0x75624d84af0b96 0x17a206c5cb1485) (w 0x278c0b681b116f6 0x145c33f8005029e 0x18ec32182550162 0xc6c53b82b303b2)))) (q (q (q (w 0x10145fe8c39193a 0x61c1cc843f0876 0x2e452980070096 0x1c04e81e8898f) (w 0xd740a681728993 0x318c32086810c5a 0x244a0a6c0070162 0x27c26485b11486)) (q (w 0xacc12a8207029a 0x21041da8a7703b2 0x294c02581870732 0x31620b9c4c70172) (w 0x81e1f181d9800e 0x81c1ac83610ab9 0x5cc2638a53030e 0x129c25642078172))) (q (q (w 0xfaa256c49b03aa 0x75465243eb8c86 0x33ac2e941d5800a 0x7541e780a3081a) (w 0x1c320eac5b106be 0x17dc0eb80a30a8e 0x4b42548d1d0ae2 0x1abc2d8839903aa)) (q (w 0xf8c05c8a53088e 0x28e0028007030e 0x27c1e784ad1949 0x1405183b9013a) (w 0x2e452984470732 0x1c103817307c6 0x93433b40a3830e 0x12a425585710ba6))))) (q (q (q (q (w 0xee415986290d3a 0x16c435980a307d6 0x5cc1f18207088e 0x1c02581870732) (w 0x2692051c0b914a6 0x1e145438a6d044e 0x2e402580a30eda 0x208c62c40a38b92)) (q (w 0xf3c0a9864483ab 0xe6400280b518be 0x2e40518a53000e 0x14520ebc18707c6) (w 0x18a4252852b0cf6 0x18a428a4207800e 0x1a74103435f800e 0x9541af42078956))) (q (q (w 0x12bc2b285d3049a 0x9d40d9435f8d3a 0x19e41b183610296 0x7a20d9c6290f5a) (w 0x19ec0d980b70bb6 0x81c1af812d0952 0x294c00383990566 0xf8c20280b90146)) (q (w 0x28e0b981d7030e 0x5320d9c51f0171 0x24cc53f824d04aa 0x75c05183b90366) (w 0x61c1cc817307c6 0x289405c8a530096 0x2d453085ba8147 0x22a4194414d800a)))) (q (q (q (w 0x1a9c0a68629016e 0x53621f843b193a 0x22a43fa888f14c1 0x1c1cc849b15ae) (w 0x325c29b41738172 0x6ce07485eb06a2 0x1ae40ebc5bd04ca 0x8d42b841e9862a)) (q (w 0xf3c04f8ca50936 0x1c3578cc1148e 0x27c00280b0813f 0xacc1588c9d0c86) (w 0x12c1cc83b7076a 0x10fc05180b9000e 0x27e0c3843b0882 0x175c35c810903d1))) (q (q (w 0x315c04f83fb08e2 0x2e425184390096 0x27e0c384410146 0xed415982b10299) (w 0x2e400381870732 0xacc0a640b1813e 0x2e400381870732 0x5360588403013e)) (q (w 0x5341dc82a51465 0x30c435786490dd2 0x5cc05884710806 0x10fc220843b013e) (w 0x1c02581870732 0x28c0258c56813f 0x17941c685368163 0x18542de8853091a)))))) (q (q (q (q (q (w 0x76c1138b76829b 0x1b9a0f4c78d02e7 0x27f4103c013003a 0x4444568b2d046b) (w 0x7fc0908906854b 0xa940ed822703fa 0x18540a684130846 0x10e4025868d03d2)) (q (w 0x2e404f84a3030e 0x28c0258c790162 0x132c39240b1813e 0x14f42b0414d8efe) (w 0x123c16b8377054b 0x1404e8427079e 0x12c1cc83eb0e36 0x44435384470872))) (q (q (w 0xac422386b3030e 0x1a540038445076a 0x2e41cc83b70162 0x61c02580a3013e) (w 0x1a54251814d02e6 0x12c051809f0172 0x1bc404d83ea800b 0x444060806500d6)) (q (w 0x111c35980050ece 0xed415880b1088a 0x12c0c38399076e 0x1604f80b9000e) (w 0x158a0a6c12103fd 0x25f455f8173867a 0x76c3cc80be85af 0x1c16b4315844e)))) (q (q (q (w 0xf8c04f80a30172 0x2c40c38447000a 0xac404f81d8800b 0xd7405c8399076a) (w 0x7436b40b1830e 0xe1c4fe801303b3 0x26c67242d7871a 0x5b436b829702a2)) (q (w 0x164032806b196e 0x2c41f082d70602 0x1c0c382cd06ba 0xed415982af000a) (w 0x28c3f180b90732 0x31a41e7435d813e 0xedc1da82b306ba 0x2e4003804b0732))) (q (q (w 0x5e4365435d800a 0x844225827504e2 0x4b41dc856d18d2 0x2a6c15887f50266) (w 0x1c025839912fa 0x1404f80a30172 0x18ca0bcc18707c6 0xd741f181790616)) (q (w 0x27c0518007030e 0xac40bb818686bb 0x27c05c8399076a 0x6ce2de81b282ef) (w 0x54c4548c5f18c5 0x193c435435f800e 0x16442a6861104de 0x10bc646835f0fb6))))) (q (q (q (q (w 0x1c94634810903ae 0x16f43b384a3000e 0x12c3f2817707c2 0x1404f81870872) (w 0xed415983b706ba 0x30920bbc0b90732 0x16444568c4d06ee 0x297a1b1c6150fa2)) (q (w 0x123c1f5c38d070e 0x10363998111084e 0x1c64252c1111005 0xf84206861506c6) (w 0x31a41af83cf0162 0x61c21c80070096 0xd74002809f0146 0xe641da82b3076e))) (q (q (w 0x1bb2058c1770172 0x5de009801d0032 0x1e9a1aec10903ad 0x142c0bc435f8686) (w 0x176a058c1870162 0x1c15982b11952 0x61c22384450172 0x1405882770c9e)) (q (w 0x31a40148a9a82f3 0xed41dc887712fa 0x111c13b864f02f2 0x27c00280b1088a) (w 0x1c02581870732 0x1651280a30172 0x1aa2025c1cd1745 0x53204fc01d0032)))) (q (q (q (w 0xc3c22540a3824a 0xa340c640b18616 0x20c12080fe8173 0x1be037803a8107) (w 0x1c4a0a6c56903dd 0x19fc35a4179820a 0x4c00c81d8830f 0x92c128867c83b3)) (q (w 0x5360a685d48483 0x3fa187c49b0961 0xa1430683639706 0x103647e818d0b22) (w 0x1832225c28d16e9 0xa3463244a9851a 0xa3437a44ad8b22 0x18444bb80b8898f))) (q (q (w 0x145629d860c8993 0x1c92206c44b0819 0x1be2225c1090222 0x12ca28bc109021e) (w 0x18545b844b38a3e 0x1c4067818c8a33 0x14ae37a80e901ca 0xa0614382810319)) (q (w 0x21b22aec0d10349 0x69437a860300fa 0x7a2ddc10901ca 0x172e009801d0032) (w 0x17b22e7c1051251 0x3340d245d7833e 0x176e0168882834b 0x17c6128813503dd)))))))) (q (q (q (q (q (q (q (w 0x242103c019040d 0x9d414c460380fa 0x18e62a285f68c67 0x265231dc01b0349) (w 0x16de167897d0b6e 0x7ba321c44b017d 0x249435e46458326 0x632324c5b104a6)) (q (w 0x25f2330c2810c56 0x15142af46638672 0x19a642c84e08ccf 0x2062181c2af0605) (w 0x10543ce466b8882 0x634490864c8cef 0x19ee22d879c8c9b 0x1e7234ac0d31665))) (q (q (w 0x99410146a188c6 0x1aa6298818c8d47 0x14e2326c25b0c99 0x12fc25e86bd8692) (w 0x1b1e12d82028d83 0x1e9c2f28343181d 0x139c29b8ae08d97 0x17dc29d84e08da7)) (q (w 0x1c3616983ce8e03 0x55e2a08157099d 0x72396c5251965 0x31a3c3c415084a) (w 0x6bc2fb40c78212 0x158c1ad855e835f 0x1f0615883b48f5b 0x18423e8c93d0f39)))) (q (q (q (w 0x109433b47f58aa6 0x1a8623586a08cef 0x27a219c3ed0865 0xa4a3ffc4130846) (w 0xd94175480384f2 0x138a435c3050612 0x33436448778a76 0xe1c1c6879c91fb)) (q (w 0x24a612987b4920f 0x190a4bbc575097d 0x1004440464380b2 0xa14315497d8812) (w 0x94c043880a8c57 0x26961438224810f 0x2f7a4d4c44f0f39 0x11745fb4a2388ba))) (q (q (w 0x254614589509467 0x28e616982cf191d 0x158243bc2cd10ed 0xb41dc4a438706) (w 0x2202441c1f31106 0x20f41388275129a 0x23a24a6c1cd0be2 0xedc00188e98806)) (q (w 0x25a522c8830772 0x1f0418d4a4780fe 0x15743ce47c19862 0x23a600088e88abb) (w 0xa4433f8c891a25 0x198c1db4a6184a2 0x9d463f46638772 0x26dc3f04a6d84e2))))) (q (q (q (q (w 0x2cb4228879c94e7 0x1f840888a73094a 0x9c41194a7d8e5e 0x29fe20d872e8467) (w 0x18342bb85530fa1 0x14bc37a828d0c16 0x16f43a985e50bd2 0x179429786a08aa7)) (q (w 0x7d22a9c5bd0aa6 0x1f6a2edca0f0bb6 0x81a3e8c783167e 0x2cf2507c46308d6) (w 0x209a54dc0a7019a 0x2dc3864827825e 0x2a964d387288e1b 0x2ace2f6851d0e3d))) (q (q (w 0x220a55fc277194d 0x2b0660581cd000e 0x15441b883731201 0x71c46a89969203) (w 0x2b1e2ac81c1038a 0x1e0a56ac5691329 0x4c42574add977a 0x2cf628e8b338936)) (q (w 0x16f430483711425 0x2d3653185e88c13 0x8d2563c901158d 0x124424a8b2d0826) (w 0x2d3e2288206846b 0x1bea065c6550195 0x1a6232ac1f51136 0x2040c640cb8196)))) (q (q (q (w 0xd42ee80e88103 0x235244dc4bf0976 0x2dc1e64b55838e 0x31d41858a8a96eb) (w 0x226a545c0af13ee 0x6d4271489b8586 0x12ec40784be9717 0x2e3e461870e901f)) (q (w 0x12fa5c9c0650d91 0x1f625d1c2c3027e 0x13f43f84ba589fa 0xedc51f86fa9757) (w 0x19a633484e48df7 0x20b40c68b5509c9 0x23ca10bc1e1042e 0x2a2c477482d8576))) (q (q (w 0x11045ba8277076e 0x23ce33580b50732 0x3a406880750f39 0x28fe569807581ca) (w 0x334545c06b1725 0x1d663ac818c96ab 0xbc3f988f30f05 0x2e4e5488cc091e7)) (q (w 0x21da5f0c10500bd 0xa1405c48778292 0x213e213884e8173 0x221abc11d06ad) (w 0x2432004c0e91762 0x1c4778c750092 0x2fde151870a97df 0x5544864bfd9306)))))) (q (q (q (q (q (w 0x20141e58c9d0c52 0x309629186de981f 0x1e340e681531666 0x201460782d31882) (w 0xac400380ad015e 0x13c4098849b0962 0x14745b44c0f8732 0x2ff46078ae11863)) (q (w 0x2cf45704bfd8262 0x2ff43ed87e509ea 0x23ce62088f297fb 0x126c55f8b931031) (w 0x2bc22088f309e2 0x2afc620877e91e7 0x23ce4798b938fb6 0x6a40704bfd97fa))) (q (q (w 0x1b4c5708a9b1873 0x1fc2369c5bd0b12 0x1e0408486d3157e 0xec45fe87e71882) (w 0x2342369c4a1078e 0x31043c18bfd839a 0x9bc6534c458492 0x1822631c60918bb)) (q (w 0x3104103873b098e 0x31146078bfd0b12 0x318c3bf44c78492 0x32343f28c410b12) (w 0x210436984c70fb6 0xfec20d842f177a 0x16241468608898f 0x1d2455a87f10dea)))) (q (q (q (w 0x2ef442086d3098e 0x131e1fd841b085e 0x1b439dc3890121 0x11042e78709010a) (w 0x1d243ec8ab50dea 0x37406f84c711e6 0x10bc5de88410da6 0x1bd206fc3fb0836)) (q (w 0xa0455844c78d12 0x16f45b487fa8da7 0x4c42f685e90a3a 0x319612488b498c7) (w 0x28544ad4c7998c6 0x179437a851d051a 0x13d42de85890bd2 0x31e43a487e70fe2))) (q (q (w 0xe6427d86fa942b 0x31e612481f48df7 0x17a237dc1310df6 0x264c2f24c7f95d2) (w 0x14f457484f50a7a 0x1bec3ec87e70882 0x285606f8bbd142a 0x237c07980f101c5)) (q (w 0x150c5f740f392b6 0x2bc1cc844118fe 0x150c2b048df815a 0x2ba627d8bef06f2) (w 0x303c2de8c310bc9 0x17925f7c131188a 0x1f6c3f285bd167a 0x2ef463184fb17de))))) (q (q (q (q (w 0x21b259ec0df142a 0x3cc3028b831536 0xc74190835117e2 0x162462085e50f4e) (w 0xec459e87f10b7a 0x37c5de84a1078e 0x237c29e8c7e81e7 0x9243a048df8882)) (q (w 0x2e4c27d88df1537 0x1c2246fc8f30766 0x11042e788f3976e 0x3cc46f8b3d8fb2) (w 0x37e06f8a15177a 0x37c079c6fb0e4d 0x2ccc3868c2491bf 0x1ca438d81cd02a6))) (q (q (w 0x13ec5de8c41142b 0x2bc00387270e56 0x37e1cc80df11be 0x5da46fc10d092d) (w 0x1b2c4db811d0b7e 0x114455a4b33822e 0x4342528b2d136e 0x2e4e06f86fb094b)) (q (w 0x3ca5f7c55712b5 0x274c3d340f39726 0x274e2de81170bca 0x45c36589b706ad) (w 0x37c21389d3084e 0x274e2138b3286af 0x143429183e71421 0x242c0aa862f16d2)))) (q (q (q (w 0x1c09884fb0a7a 0xd5c5de89d3094a 0x37c07980ad015e 0x13ec5de8a1486af) (w 0xd5c393872b167e 0x37c07980af000e 0xe6453140df8732 0x16f40888a3281e7)) (q (w 0x4244c24357977a 0x302c252c78d07cf 0x1cae30985c91272 0x85a18cc2810631) (w 0x85e18c82810b06 0x1bfa18cc37b08f9 0x320408485cf1172 0x7ca4e9c4411816))) (q (q (w 0x2846098844115aa 0x274c50883e70f05 0x2dec47949d39816 0x2856640878104ee) (w 0x2b02519c22b017d 0x1e04335870d016a 0x1c2428b806d1466 0x274c50a87e70b9e)) (q (w 0x9024e9c3990882 0x26bc63b4a158c5e 0xac40a785230412 0x14f4258890b16d2) (w 0x320411587db0936 0x4c427d8c0b0efe 0x274c3ec87970fba 0x1c6a395c6190e56))))))) (q (q (q (q (q (q (w 0x284460587291902 0x1cac39987250e4e 0x1cae06f86130c32 0x7ba4e9c14b1219) (w 0xe645ba862f0482 0x28464e981cd0262 0x1f044fb80b71299 0xe64508843f0876)) (q (w 0x1f0600380ad015e 0x1f943998805094a 0x184c30c85c91272 0xe6447383cc894b) (w 0x239a4a6c44111cf 0x2ba4473c8ef05a6 0xe642208a9f1422 0x28ce00380ad015e))) (q (q (w 0x320411582090fb5 0x13ec0038a110efe 0x1d02508c6190fba 0x18bc18d82410562) (w 0x1c05680af13ee 0x27dc05b8bea93ef 0x1dfa4fbc4fb13a6 0x111408489f7130a)) (q (w 0x1f743928a11088e 0x2b405786191466 0x186439584a5167a 0x45446140df81be) (w 0x1cae2978c4e894b 0x2f22354c5c10d51 0x7c24fbc78d0b1e 0x7341fd85e90492)))) (q (q (q (w 0x15cc2c489f71082 0x27de06f85070b4a 0x17ac29882810eb1 0x29406582b68eb3) (w 0x220c1dc8003016a 0x100c64481cd0496 0x29614d839908f6 0x414065cbb70e25)) (q (w 0xe643d98b75014a 0xedc47483b89423 0x10fc21d88e9948a 0x1e6c3c681cd1422) (w 0x184c3f287b3100a 0x128c1cc89f70c32 0x25c436c47b381be 0x424060806b00ca))) (q (q (w 0x16942bb857913ef 0x2f22508c7330a0e 0x10bc2f24a458b12 0x29145084ac18a5e) (w 0x2dec0654a1181be 0x2b5609581ee948b 0x9d413882410cfa 0xe645ba862f148a)) (q (w 0xa3a522c1cd100a 0x10bc042807702fe 0x21cc59880e101f6 0x19436c80cd034a) (w 0x1d6c5db80c100d6 0x16044fb428f8212 0x97c0d288e103ca 0xa3c2f085df04ce))))) (q (q (q (q (w 0x291421c81090eb6 0x1ccc283879b0f1a 0x284430c86130fca 0x1ecc05780ad000e) (w 0x184c5e841a581be 0x23ba147c50703cb 0x1c1cc85db008e 0xe641248b4c8f67)) (q (w 0x27dc3d983cc93ef 0x7c23d9c4410732 0x15cc3d981d113ee 0x1ece28384a30b4a) (w 0x2dc441c0b51105 0xe640e6866b1423 0x15cc4fb4a45800e 0x176e1cc85da93ef))) (q (q (w 0x1f42169c2d30795 0x7c23e8c2d316ea 0xe643e885db03a2 0x141c2d28bbb13ee) (w 0x176e25187b3000e 0x2ecc3bf81110469 0x1cac4fb85db0872 0x141c2d285730b1e)) (q (w 0x37c0d287b30732 0xe644738adc846b 0x25c437945db8882 0x1b403580650df2) (w 0x169406085770af2 0x176c13b8b7b0a2e 0x9022edc5070f36 0x4745a747b3982e)))) (q (q (q (w 0x109c08b8ac10922 0x1ca23e8c77f0e36 0xbe455f87db1156 0x112c060806b101e) (w 0x15d42b98bbb0fa2 0x1f4628385a50b1e 0x1f42455c82703dd 0x69406f82350bb6)) (q (w 0x110413c8a60846b 0x2d722edc24b000e 0x27de3c187d1958e 0x2dec37f81151696) (w 0x110430c85ef078e 0x1c6c3c285db14c3 0x1a442a1887a958f 0x201c0f886751102))) (q (q (w 0x9e4420840307fa 0x1c6c5638a6104e6 0x1c220879b0f0a 0x19ac5ba88828d23) (w 0x128c1cc8691039a 0x2faa335c0070882 0x1e6c3bf81cd1422 0x128c1cc866b0f2e)) (q (w 0xc425f466b8c32 0x18bc3d946918066 0x110400380ad015e 0x186428b87d08f67) (w 0xf1c1698b750f06 0x1eca3e8c4410bde 0x2dec1cc87d1153e 0x1ece3cd82930882)))))) (q (q (q (q (q (w 0x14ec29e8b5d0f05 0x253416989f68fa3 0x1ecc13b871b0212 0x18642f78399078e) (w 0x1ece335879b0882 0x904403c14b1229 0xb3457d487b8c5e 0x1f6c1e7849f0b16)) (q (w 0x1dfc01e870d016e 0xf443d8292807b 0x1e6c283877f04ee 0x2b400387b30fba) (w 0x8d430c866b015e 0xf61cc80df034a 0x260c06fcbb70df9 0x16f42f483fb034b))) (q (q (w 0x9bc591895a846b 0x54c11a82490526 0x31043b5875d0936 0x8d62c484fb177a) (w 0x8d4335cbc90ed1 0x8d601e87750b12 0x1dd411a83570ecd 0x173c06f4235807a)) (q (w 0x20d21abc44101bf 0x2cb43ff8491136e 0x8d41ab87670222 0xd5c3b34235807a) (w 0x8d430987750c32 0x131c623403d807a 0x17a435485ec846b 0x18245f743578dea)))) (q (q (q (w 0xd7e1af85e4898f 0x251a354c15d1349 0x198a2ebc5310bae 0x20d2223c447088a) (w 0x186424b84950846 0x153c3a846638222 0x284c53f89de8f67 0x1cac344879d0d42)) (q (w 0x2e042c885bd0ea6 0x286c25e472b893e 0x203c2ee841b085e 0x1ecc37a889b0eb2) (w 0x42424f8b810b7a 0x12f450d84ba8eb3 0x1ece2ee841b085e 0x2dd40528105171d))) (q (q (w 0x8bc08484fb0f56 0xe6439587590f12 0x13ac51a84f50fee 0x29601e87710ea6) (w 0x14c43acc62b0319 0x10e425686f50bd6 0x1d4c08487b3014a 0x1cac24f8b810b7a)) (q (w 0x13ac51a84f50fee 0xf43978399007a 0x1a842a68310814b 0x16f420d842f0f3a) (w 0x17ac0848c4290f7 0xe3c03986029107 0x220a44dc70f00da 0x1e22441c5bd10f6))))) (q (q (q (q (w 0x4c4632888310ea 0xf43b8872f0fda 0x1a8425687589107 0x1d4c2f585310a5e) (w 0x127c5c087b30b7a 0x23823acc1090a06 0x1d663ac85df04ce 0x220c24f85030e56)) (q (w 0x1cae01e83990e5e 0x13323d9c53f19fd 0x92c3d9890b04fe 0xac464488b504a2) (w 0x220e098849b0962 0x94412587b30ac1 0x21041fe847703ea 0x4c424d84b10562))) (q (q (w 0xd8e1b183108563 0x1eac3fe82b11105 0x264a158c7710fee 0x94412585eb0f66) (w 0xfec201829b0492 0x32243d587fd08f6 0xd8e14583629107 0xd8c3c481cd11d1)) (q (w 0x4244418439087e 0x1cbc3d587fd1912 0xac43fb83990ee2 0xf42de80a50e56) (w 0xe3c03983529107 0xd4e29782bb085e 0x1a841b1822f018d 0x414387806d06a6)))) (q (q (q (w 0x1fb439788830206 0x16f4052872b0562 0x185453e40a5807a 0x202c05280c78fc2) (w 0x21ec0d940a5807a 0x1cbc0848ab90563 0x242395c7890946 0x1f406c86a1071e)) (q (w 0x8d437a85bb095a 0x1c3c036887b0562 0x1e243958103020a 0x1d4c3fe84a30f82) (w 0x366397880b0b7a 0x2e0456987590aa5 0x3643f6849f0a06 0xf43b8872f1016))) (q (q (w 0x6ce56981b281b3 0x1bd414d81051135 0x11ac35081b30492 0x16f43a9810906c6) (w 0x1f043c484a30e5e 0x1c3a0d9c80b0ffa 0x14bc1a985eb1336 0x16f423586a115a6)) (q (w 0x54c0f68168846b 0x41402f816c8563 0x188c31b82b10536 0xd8a158c1530e1a) (w 0x154e2de8109046a 0x1e220f6c1ed1945 0x6cc3f682b10aa6 0xe6406c87f709ea))))))))) (q (q (q (q (q (q (q (q (w 0x2b4057880b0f56 0xf43b880a50e5e 0x47453989a8814b 0x185408b84270922) (w 0x202c39780a50fc2 0xe2418140a5807a 0x85c36940d985b6 0x166424f85d706ae)) (q (w 0xf1c08480f30367 0x17bc237861f0ea6 0x29143c485030e5e 0x11bc30f86fb0fda) (w 0x176c66642178bde 0x1fdc1698b4b04f2 0x1ff41cc8441042e 0x128c62142178f56))) (q (q (w 0x116c51f43038222 0x2ac44c845538222 0x123a2ddc5990502 0x16fc2dd8553120e) (w 0x1d4c1818c6b0afe 0x1f8463c84270222 0x85c60587890262 0x1cbc01e8771014a)) (q (w 0x30542ac4303807a 0x137c272815d1622 0xbc406045538b32 0x203c15783b88b77) (w 0x12fc2ef80088baf 0x127c2a985bb0976 0x2621381110a06 0x2411789bd0bad)))) (q (q (q (w 0x260888503093e 0xbb400e8451091d 0x2e5440786c90576 0x127c2a982e305b6) (w 0x1cba2a9c1110a06 0x17bc1cc8a7d0012 0x1dc405282170fc2 0x2601e83030fda)) (q (w 0xc0e2e48399088d 0xedc19c85b70795 0x17241cc83030772 0x1ff410b80090fee) (w 0xf405287710f56 0x85e148847a8013 0xdcc07f82190185 0xb6c27284df06e2))) (q (q (w 0x1d4c2cc81b315a6 0x6ce0848503093e 0x8bc13b8b7b171d 0xf1c08481b30f12) (w 0x17bc237861f0e5e 0x2940048a330fda 0x239a0d9c03d0ee2 0x6cc3fb84f50562)) (q (w 0x2943d583990882 0x1dc400480ad015e 0x2ec436441b3807a 0xac607280cd180a) (w 0x109c39781170492 0xf439781b30fc2 0xe341c3855c8607 0x1d3a19cc439091e))))) (q (q (q (q (w 0x1e22223c72f022e 0x13ec223455d9766 0x154c3f645b78262 0x17bc181855d0b6e) (w 0x6cc3f08427014a 0xc0e01e87710e5e 0xb4c3178d1d1695 0x13d4223812b0672)) (q (w 0x109c08b83030fee 0x2b439781b30fc2 0xe640528009015e 0x1dc43a987ab0ffa) (w 0x16643544009807a 0x2a41fa83ae814b 0x7843d182470153 0x7860ed89da8367))) (q (q (w 0x27b2169c4ff1449 0x13dc65b430389e6 0x14e2ca80528673 0x320a1fac59b1149) (w 0x1c64d4447800e 0x15761508c748aa7 0x1b122dbc0150d29 0x13f40b440a38146)) (q (w 0x175e1508ca48b77 0x240200ac0150105 0x143439640838a9a 0x177e286860e8bb7) (w 0x1eca307c2a11471 0x13c448546378a1e 0x9fe150827e8d2b 0x7b2150ca871455)))) (q (q (q (w 0x12e454e41ed8046 0x5619380148973 0xf2354c6191779 0x8140f446d397d2) (w 0x8a442b41e98f36 0xf40f481db0b1e 0x1bee094816883d3 0x1b2a351c22d0d46)) (q (w 0x1cca365c57314c6 0x54c3f884f10d46 0x1ccc132886e8d47 0x1a8c283822d119a) (w 0x232a351c7fb0f1a 0x8b41a2472b83ce 0x1b4c0f486a30e5b 0x132c55241e9807a))) (q (q (w 0x13ac10446d38452 0x163c11486d30b56 0x2d5c47246d38882 0x1b4c59b8747133a) (w 0xf4114858f03b6 0x129437f46d383d2 0x1d3e220871b0b9e 0x1b2a3acc1e71196)) (q (w 0x18644658b37196a 0x79c1cc87590efe 0x1d6611689668d97 0x1d643948a1d0e4d) (w 0x1e8e2838bac8eb3 0x2dec11689590e15 0xa4a3d9c2770fb6 0x8b4466886f0492)))))) (q (q (q (q (q (w 0x9dc5f487590a0e 0xf40f486d30d96 0x1b2e28387f083d3 0x17923acc27f14b1) (w 0x15fc11247c1868e 0x114433d480f8ae6 0x215e265872e8cf7 0x7a43c481e90012)) (q (w 0x220e032830690f7 0x15762a1853d0ab9 0xa040c685c10365 0x127c0528a2711ca) (w 0x6542af489b83b6 0xa044eb8660914b 0x1cd639a87f691cf 0x145c13280f3188d))) (q (q (w 0x1f8430f8b7b0e5e 0x202c25182770012 0xac2079c1e910f6 0xac6088842704ca) (w 0x3cc00488e98e5e 0x3641dc40f383d2 0x22341a985030f3a 0xe645a5872f0fee)) (q (w 0x2dec387806d0c3e 0x2407987ed0882 0x1f84405887b04ee 0x7a400488e903d2) (w 0x11ac2a6890881b3 0xfec1ae872e81e7 0x36400481e91082 0x9422343b98946)))) (q (q (q (w 0x21414680d690f7 0x344298879d0c9a 0x17ac315863b06a2 0x42411a80e901ca) (w 0x1d4c1fd872f04ca 0x35412340858b7a 0x6343ce828503ba 0x2e04513882d11ca)) (q (w 0x1d4c281849f095a 0x36c43940d58b7a 0x424569807f0712 0x13d40b440db80da) (w 0x1fb4042884083bb 0x7a406c80090772 0x2160f480d9018e 0x3ea063ccfd0a95))) (q (q (w 0x116459540d981a2 0x91e0e5821283d3 0x1eca142cbe90d45 0x8b4142874f11ba) (w 0x40c45e428597d2 0x1f943bf83b98186 0x1b4c01e822d050a 0x24343d28240850b)) (q (w 0x8c2a944ad93a6 0x2dc0f38085146a 0x215c3c484411032 0xa143f0880b0012) (w 0x3dc02b88fc8c57 0x7240db81b511aa 0xe24048809700e2 0x1b41a9879d00fe))))) (q (q (q (q (w 0x2dec446870f0212 0x1cbc2a980210c3e 0x9dc40c80b70c56 0x240f388570f12) (w 0xa143f0880b0882 0x22142c085078e 0x22315c2850e5a 0x1a8425446a38486)) (q (w 0x1c3a254c7530c9a 0x18441378b7b01b6 0x11ac2de85910a9a 0xa343fa40db95a6) (w 0x2c8c30346d388d6 0xda438e474f8b7a 0x242238ec46b0c22 0x2dec1e7870f059a))) (q (q (w 0x1d3c38e826f0c02 0x1fdc23585bd078e 0x1c7637d8200879f 0xac63483cf0af2) (w 0x54c24d83b5055e 0x2b4c06d87f70a12 0x79c1cc835d07f6 0x9943c487ed0f56)) (q (w 0x1a8c51a80850012 0xa6206dc62b050a 0x36c397435d8466 0x25044ab40db8c56) (w 0xf3e3a9822703b6 0x24315823501a9 0x31a206ac0db050a 0x91c38e40db8046)))) (q (q (q (w 0x54c3d581e701b6 0x1cea06dc7f709ea 0x91e038823580fe 0xf3c3c4826501b5) (w 0xa1406a80850012 0x216315872f0c56 0x24042872d0fc1 0x15345934085850a)) (q (w 0x212206ac49f0a02 0x8b459b85790f32 0x18643d1803d010a 0x183201ec03d010a) (w 0xac404240db836e 0x20ba004c009007a 0x24397408585ea 0xb6c0794009807a))) (q (q (w 0x252c43b85fa807b 0x12079c44111de 0x2600481b789fe 0x109c0748bb700ed) (w 0x3052142c11104ca 0x13bc3a542b1870e 0x13cc3b543cf8e92 0x195609886548c57)) (q (w 0xf2a351c3a912e1 0x1aac3578ba707ca 0x12444fa88348e3b 0x56e020815a8e5b) (w 0x12ec0d185dd16b5 0x1cee15f88db0b4a 0x22523a7c2bf1681 0x48c11047998752))))))) (q (q (q (q (q (q (w 0x157443047a3824a 0x2c122aec44107a2 0xa623d2c51d0ab6 0x4bc31747b39a3a) (w 0x206603f80fe8feb 0x20be24f850311b5 0x1fc07f8367012d 0x105c21485ca9083)) (q (w 0x90242bc42d1093 0x5c63d9829b02e2 0x11040b883790e39 0x21861248bd48f67) (w 0x3ca1c5c38b062d 0xf42079c441103e 0x2de05b82130092 0x15cc2bd85af0e01))) (q (q (w 0xf143d4883a87a3 0x330a2bdc42d112a 0x1c062d78ab70afe 0xcbc00c801d054d) (w 0xd5a3d4c2c9058a 0xe9c49d481f82ba 0x46241dc42d0b7e 0xcbc15441198256)) (q (w 0xb0415c83a9074e 0xc241df82db05c6 0xaaa439c505060e 0xea427289cf0246) (w 0xf1401982f10b02 0x162c2828873077e 0xbc0e6811890e7 0xe241ba4119840a)))) (q (q (q (w 0x27a1bac07f05b6 0xf3243bc4170852 0x190405948e9873e 0x1572311c0070c46) (w 0xe84665455d9982 0x14ae085852a91fb 0x188c66083a10799 0x24061bb85628743)) (q (w 0x241e098874f0d61 0x13a402b83730b95 0x19417182b902c2 0x5ba49dc599003e) (w 0x45c6024907920e 0x251c27f8906928f 0x24ec08b80c100b2 0xe9c1d485811682))) (q (q (w 0x241e20f8b7913f2 0x1cbc08b8c050ec1 0x15ea483c9070ea6 0x1c9449dc42d181a) (w 0x2142483c9070c3e 0x27e41d486f10066 0x40c60240339682 0x8941378299128f)) (q (w 0x27e42c2803302c2 0xce48387670b32 0x8ba483c07b0121 0xf0a4a6cb7d0066) (w 0x311c2be83d1096a 0x2ecc12485e90bda 0x524392844b085a 0x1f9448a82770c3e))))) (q (q (q (q (w 0xcc4a687670efe 0xf46052818c8067 0x12d6098897f11a1 0x1d024a6ca030e81) (w 0x255e3ec8ba5131e 0x325c03b80610181 0xdc1a58ba90dde 0x22543cc83c50afa)) (q (w 0x924392842d01d2 0x26145d9877e806f 0x1aa43f2844b006e 0x197c08340338066) (w 0x1de2168c46806f 0x14c42bf85c107a1 0xc121e8c5ed0bd2 0xafc03682db0a06))) (q (q (w 0x1c5c37c83d11092 0x1c04091881e87a3 0x11041e8842d0bd2 0x1706094882e87a3) (w 0x74401180410ab9 0x7bc0fa816f02d2 0x514100455d89fe 0x197e2bb8579108e)) (q (w 0x2a0a2d6cb650b59 0xef2380c1f503a2 0x25fe20b881f874e 0x271a4c7ca030e3d) (w 0x3fa4c8c3970ad6 0x1f442080f707e6 0x21061d3858687e7 0x266e0928127065e)))) (q (q (q (w 0x23424cec58f16d9 0x26960e68d031372 0xf122d6c22d0b59 0x16f441f87a70692) (w 0x26de2be83bc9353 0x2d445a0803903fd 0x32324dcc1db044e 0x13a24e3c4170852)) (q (w 0xb9e2a8815f05ce 0x27e24ebc35f1159 0xaaa4edc41f17da 0x43c18a49f7865e) (w 0x3041d48b48862b 0xfec5594a03877e 0x2463d847b1506 0x28445418a9a9423))) (q (q (w 0x26441e6869d013a 0x31ec23d83fb0caa 0x195609884fd0012 0x2d424c8cb791405) (w 0x4244c84a0396f2 0x1ccc542871a9423 0x2124399846b1457 0x1c5c4c84a33885a)) (q (w 0x1c64501871a9473 0x12e439b89909407 0x10b44c84a039406 0x1d240818727147f) (w 0x298613c8298948b 0x297447e827b1155 0x2a8441348ab839a 0x23f445581ef14ba)))))) (q (q (q (q (q (w 0x5a2413ca9f039a 0x25343ba415b82b6 0x1a7458d48ab8fe2 0x15bc0e888370056) (w 0x1d0409888d103ea 0x12d43ba41f5904e 0x29542bb895b0fe2 0x69c29b855f0a76)) (q (w 0x22aa413c2490a3a 0x209c41f85e50afa 0x92427f829304de 0x209c25c8a38904f) (w 0x1ca2413cab90206 0x18342c8853b1442 0x28ac149826f0c12 0x2124393873308d6))) (q (q (w 0x209e1248827085a 0x110450181f51489 0x2ecc41bc103170e 0x22ae27f82490536) (w 0xc5638d83150df1 0x7d438c4a038972 0x280c455842d0e4e 0x2e1c14d81051766)) (q (w 0x13fc12488270882 0x1dd425c873283eb 0x16f43f88655104f 0x195623d83fb0bd2) (w 0x16f43f8898f104d 0x17b42f4851d0afa 0x219450b860c904f 0x10e4413842d0e66)))) (q (q (q (w 0x13fc14c826f0caa 0x1de03b87328cab 0x14dc03f83770129 0x10b456288490ac6) (w 0x21942f4851d069a 0x40c08280770b7a 0x1de27f85c90caa 0x1c7434586710321)) (q (w 0x23bc1e680470f66 0x26540b38095873e 0x1ce42f485af10d2 0x11ec23e8c7b07f6) (w 0x242e4829b14c2 0x11045518a9f170e 0x20da0c8c4ff00ee 0x16bc2fc88690522))) (q (q (w 0x2b1229bc4410bd2 0x41429b86559172 0x7d403b81910206 0x188a03bc5c909fe) (w 0x11ac28a419191fa 0x14de4db85e883eb 0xb345d0839711dd 0xe0c37f806d0602)) (q (w 0x14dc1fd847906ee 0x6229bc441057e 0x54c23642e785ce 0x2dc3fa81ee8ce3) (w 0x1c7611988fd039a 0x1c7638e81cd15a9 0x18344ad8595141d 0x1474297855f0a76))))) (q (q (q (q (w 0x1d6c4c84739907e 0x1c7451987390f67 0xa4c1378a25000e 0x28fc38c471d89fe) (w 0x1c7638e87398e6e 0x18ec41d807d01ad 0x1c4c216835704be 0x14ec306875b0e66)) (q (w 0x1c7421c84750ac2 0xa4c13781050206 0x21ea12fc24909fe 0xce40ac816918be) (w 0x1a24394871382a6 0x1ccc38b818d0d72 0x97c25c826304ba 0x158212fc4ff020a))) (q (q (w 0x98e29e83031a1a 0x26422e0c5c10e51 0x10b441786898e96 0x19fc37182630b82) (w 0x17242ae81290256 0x11045518a250946 0x1dc12f82791766 0x2ae408184ff0526)) (q (w 0x2ae408187390492 0x11b60a4846c84c7 0x89c052821b0e52 0x1c5c38d88e503b6) (w 0xa4c13782630972 0x1dc12f8bb30882 0x97e1248ab909fe 0x36e0e481bb01b5)))) (q (q (q (w 0xfec2af8c1b08f5 0x16f443285e90a3a 0x15762168a1084c7 0x9bc131875b0e66) (w 0x17060d8869284c7 0x1eca131c2630531 0x1e238ec5e90b7a 0x14c406d856306ee)) (q (w 0x1fc432846b0a3a 0x10a44248ac50e66 0x41438e85c9085a 0x97c03b82630206) (w 0xc0c04a407989fe 0xfec1bc87a502ce 0x11ec63d847d04ee 0x172414d8a610532))) (q (q (w 0x2a7c5518b870012 0x1a2204ac44109fe 0x21a4081853707a2 0x17a463f85af0a7a) (w 0x195404a84410b9e 0x11042e780950206 0x172403b825f00f2 0x256c2bb83c280ef)) (q (w 0xd2428e855f0a76 0x1e62de87a7107e 0x16542c881f518a1 0x9bc03c89c70c12) (w 0x1dc27f87d90526 0x1dc3f28c0d0492 0x256216872480f3 0x2d9a03cc07700f2)))))))) (q (q (q (q (q (q (w 0xc0c28e85e50afa 0x12d42be8aa881b7 0x36c3ed4167929a 0x1d9c0b387d90066) (w 0x92427f87250972 0x1e603b80790bde 0x1e206dc0330fb5 0x4e203cc077012a)) (q (w 0x19e40b48665004a 0x4e62a081530672 0x1f942de80950bd1 0x1b120b3c07700f2) (w 0xc0c06d41f5844e 0x17b40b385ef0a3a 0x1dc392842d0972 0x10b40eb407780f2))) (q (q (w 0x36e63e840e80f3 0x4c446887010e81 0x97e0e788d082cf 0x5ac62f8acb0c1d) (w 0x126c454815309a2 0x10b46218ba882d7 0x14fc167884a84c7 0x1c6439b8a10859f)) (q (w 0xf4654f88048787 0x75e1e181d71471 0xf34023886102ce 0x172406d839f0796) (w 0x16f400384fd0012 0x11e41fd847d0206 0xb4c27e847902e6 0x9241318a3882e7)))) (q (q (q (w 0x4c40b7804102ce 0x16f40eb8009121a 0x75c5db8ac483af 0x13f42e483830a2e) (w 0x1dc2ce861f02e6 0x187c0b9837d08de 0x5ce23780770b3a 0x11e408183fb03ad)) (q (w 0xde418584fd08fa 0x1dc2ce861f02e6 0x16640fa417388de 0x177c120825e83af) (w 0x97e2b1890d18da 0x152c149817504b1 0x1abc27e816b0466 0x1b9434086870636))) (q (q (w 0xc5438c416b8d06 0x10b403c83c282eb 0x148c12f816b02ea 0x40c08285610ac6) (w 0x172406d86af08fe 0x10fc22080070012 0xb4c2ce861f0876 0x11bc03b84fd02e6)) (q (w 0x1e4290856280f3 0x6b4120407989fa 0x27bc2af40db921a 0x63c29187190cbe) (w 0x9bc06d825904c6 0xa6428b82490462 0x1abc34383830536 0x10e400385c90d02))))) (q (q (q (q (w 0x16f4169843b087e 0x1dc2ce84fd0c3e 0x5cc03c847508de 0x98a03cc07906fa) (w 0x1c2414d8249022a 0x291439385bd17fe 0x11bc03b859d0c3e 0x175a03cc07909fe)) (q (w 0x36e1e583cd008e 0x297a08ac5030611 0xf120b5c38f0712 0x5ce39982bf085a) (w 0x1bca0bac5810981 0xc0403680650706 0x2d9c1cb83cb059a 0x11f41fd837716f2))) (q (q (w 0x8c660982bf08f6 0xf0202bc16100ad 0x7c048803502ea 0xe2400a807f00da) (w 0x10b42ee8849158a 0x16f45ff8517181a 0x8c421c844102e6 0x1dc2e482bf1826)) (q (w 0x1e200ac07908de 0x15dc3694035981a 0x2445d0819b0392 0x1fc1c4806d012e) (w 0xd42168849158a 0x16742e4861f0b7a 0x40c03c846f00ee 0x28a00ac015020a)))) (q (q (q (w 0x13fc00a4035844e 0x1e629e8c70802b 0x30aa04bc0b50645 0xe2452341738712) (w 0x8c62ae872682eb 0x9661a1833f0975 0xaaa12fc55d0e35 0x2504594430b8026)) (q (w 0x76c11381ff17f6 0x107c30a89a8862b 0x255c5e98b688647 0x31221e1c7d90262) (w 0x5a454c80250c52 0x55c11c82af18be 0xf141cb81530672 0xc541df877f18a2))) (q (q (w 0x126c3cb83c30ece 0x187c2de84f31152 0x1dc2ce80150fb2 0x30320abc015012a) (w 0x25600a8157012a 0x220a0abc3a71279 0x1ec404a423993fa 0x278c638827e862b)) (q (w 0x1ecc29e8a5904e6 0x92414d82930206 0x147429185210bd6 0x2d042be82af1532) (w 0xb4c30a841f077e 0x2ad213fc09509e6 0x27f415c888305ba 0xefc4ff8b41074e)))))) (q (q (q (q (q (w 0xc5413f874916f2 0x16742848095083e 0xc2402782fe84ff 0x2543a7827e809f) (w 0x220c16e8176812b 0x1d841d382b913fa 0x14243a589f91682 0x5404a87db0b3a)) (q (w 0x25400a87db0e9e 0x1d1c2ae8724812b 0x25c58c427f802a 0x9c411986790c5e) (w 0x15941e484cc862b 0x9dc63985f70bf6 0x94432283028787 0x103e22881768793))) (q (q (w 0xcc2de861513ad 0x9fc04a841f002a 0xce1718238802b 0x27fc57d82db1335) (w 0x16042be85770066 0xce5bc83bf074e 0x8e62f58a0d0401 0xb9e3b082e711c9)) (q (w 0xdc414d8103091d 0xb9c091899b09d2 0xbbc17b82390492 0x16041d382b90066) (w 0x2d042bb857d0b0a 0x107c04a83bf1372 0x89200ac27f002a 0x15f4131403382c2)))) (q (q (q (w 0x27604e862284c7 0x4fc13fc2c90981 0x30342ee807685cf 0x127c15f84bb0e9e) (w 0x5600a80950a06 0x23342bb859f10dd 0x75c3c44077845a 0x256405875304ee)) (q (w 0x8e20ebc1050df1 0x15f42c28ba90692 0x10b41328895078a 0x13741b685568473) (w 0x15f440783df0382 0xbde2ca860b0c1a 0x3121efc2d30ff9 0x10142ea44b580d6))) (q (q (w 0x167e27b84cc8a6f 0x17ea2ebc4eb1449 0x86c1fa826f0872 0xf7c2eb84d887eb) (w 0x141426f43df8f0a 0x177601281688baf 0x183e1eb82df0ed5 0x3062322c22d0e31)) (q (w 0x1de414946558296 0x185c399465f8c8a 0xafc5ac46658e4a 0xe9c20883be8d07) (w 0x1a2609481ee8d0f 0x1c6c32f82770cc9 0x13ec2af465f8456 0x338c0f746658a3e))))) (q (q (q (q (w 0x1540b146e582d2 0xa6a380c4e109be 0x17a424882490206 0x89238ec5bf0826) (w 0x243b2473980aa 0x2436a47418ec6 0x114c595474f802a 0x1e962cd83da8f0b)) (q (w 0x1e9e5668009062d 0xf543d9c58109d1 0x164c62647f58b2e 0x20de226871c904f) (w 0x20ee22185430bf5 0x31da0abc41902ad 0x19e241fc255049a 0xa4a424caf314ee))) (q (q (w 0x11543b748618466 0x16f430f476f8b26 0x137a432c5ed0bd6 0x21ee2c5849f0a02) (w 0x2b52454c06d0df9 0x16bc52548ab84ae 0xe824a6c5730afa 0xeac21841918322)) (q (w 0x16bc2c98b8d0b0e 0xab446385d50db2 0x7c13286d707f6 0xe861a3846f0492) (w 0x24dc36b8265003d 0x9241d088870daa 0x1dea1d0c2af0db6 0x14b24abc77d0012)))) (q (q (q (w 0x1b12296c67f0dc6 0x1b162c7822b0e86 0x1eea371c501097d 0x16cc2ed495b8f36) (w 0x331c3db498f8b6a 0x9bc236821a9337 0x266a236c4f50bf6 0x273423684390882)) (q (w 0x2cfc1a287b90f8e 0x8ac2c787430f8a 0x256a236cc810f7a 0x1b143b1846d16de) (w 0x2400a87b888db 0x48c09384e48d8b 0x1d142cb82df12b7 0x119422f809e9337))) (q (q (w 0x1d9400a87409353 0x49c09189d0936f 0x2dbc36087489373 0x4840be81e50eae) (w 0x1b024e3c507024e 0x17245b787490a02 0x2746093812102fa 0x1b9c2c7822b0f45)) (q (w 0x1e8e00b80110036 0x484092822d03fd 0x1bc455f87a293af 0x6c008801713ae) (w 0x7a38ea6 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66527433515093),(3,67),(4,16979255381),(5,1805979735667294212),(7,127008694263955),(9,119860593524869),(10,139102516093015),(12,119860593524871),(14,119860593524883),(15,85771705958532),(17,6979493893),(23,1491011),(25,9076838520244908998791),(26,16510279861),(27,224856570601488),(30,140203236384913),(37,391858251249393671),(39,127557309071495),(41,77078245444448234050519202),(43,8523287575394876719239),(55,7231862353554427674757),(58,614084758006532751171349880952),(59,9482766001497202925749),(60,69825901322327),(64,837764099563708551),(65,1076487318427582624),(66,4685968447862754230310),(67,76775939693605443160678453),(74,9372063009157780799551),(75,14647106643980540108804),(78,378315014492176388),(79,981897982156111924),(81,135252279746741),(82,127005875388591),(83,100067639189659),(84,117661972979867),(88,1576329145255452749),(91,423386197420032007),(92,140200551743650),(93,10256777048639016419346),(99,311994441502579288907440308268),(101,17046683664),(106,1148554809681158351),(107,8191336257911895769230),(108,999919526551486621),(109,262474119405294048980687765580),(111,98962556829748),(121,70126220505421030774784055),(122,119989023840511190087385094),(137,123709958094993),(138,1040457421964214408),(140,2150150837085366486082543669100548),(141,1153061707440685216),(142,1153045214430617760),(143,218259904036963),(156,20106825046187582113377409605222957100),(160,98967590576260),(161,125357010657445),(162,125355869642884),(163,125356406513796),(166,563000534983155748),(171,140202431127709),(172,468430991934283783),(173,88859885123839427820683273),(177,100067236438150),(178,126455515504774),(179,31435797930627402039730182),(181,1144034166146474110),(184,1819524075560017952),(185,1044962121035686024),(186,932341890627543176),(187,1035947774888738918),(188,1143993478645817377),(192,563003284902903825),(195,32040297805993102333558828),(197,2150185509078721687468452836917285),(198,102266259734690),(200,3468379745205874638852),(206,1148522370866495654),(210,98962556813364),(215,572024227046481959),(217,5071174397523272421231499501068471),(219,8120885333),(225,122060220211335),(234,17614218290707897049534109230584750124),(235,85771571437601),(236,1135026966690889852),(238,6912524324),(240,125906363785349),(242,140204713124072),(244,1153061707440578720),(245,495453140528185399),(246,262474724200137148935392370706),(250,135252212621474),(253,846777897297813668),(259,981897982156128310),(260,6789226047682892324958),(261,74357498236005667501957255),(267,436900847075975229),(269,104465954168998),(273,1107989974287311029),(280,1139536064345817188),(281,1819512527802261548),(282,932333093527847048),(283,77078245480477032680243360),(284,1139536064345972893),(286,1135011022027194523),(287,138001260150965),(288,1819512527668027438),(289,17114259637),(290,1108009767241474203),(291,7637731257222756966536),(300,1044961022799651021),(301,851279847053607069),(303,1139527815928234038),(305,76472970765305638580125853),(309,16912310364),(319,8707894651364685676677),(320,105015642783906),(321,1148522920622260386),(322,76472860044292305928298628),(327,140204713124069),(330,12818284576),(331,1468230659973169223),(334,80273342496835),(336,2109620692289712716714784967737380),(337,1286289),(338,69825968529488),(339,887298196832829572),(340,896305396087570564),(341,950348591616016516),(342,124804368744580),(344,123709823770784),(346,1459212463857246212),(347,1459221259950268420),(350,112713230590085),(357,8560316187478465282246),(359,468430992874070095),(361,991339),(362,1468220762757849094),(363,1135030815786934396),(371,8707894651364685815941),(373,1035945575865442438),(378,554003234286264358),(379,9445881505704490549431),(382,262474118076966323544475885574),(385,69827109421159),(389,65894242622850079749456006),(390,140200014921894),(391,468430992873914404),(392,1148555359906676919),(394,144296839149656701945826493130459018575876),(395,981901280825409620),(396,436900846203306001),(397,15053020595190753755202),(399,923326993851793540),(401,1148557008503054549),(402,932334193106534532),(404,98531291680774605576454166),(405,986377388634980484),(406,468430992672546863),(407,119860593524899),(412,66527366144008),(418,140204713124024),(425,1139536613564719249),(427,77380587539282836839481501),(430,1819512527265300512),(431,9445872513899271258321),(433,9408965503957450809504),(442,1071983719807049873),(447,436899746557460497),(453,68010121088617062100770900),(464,3996102687964689983312952862449750),(465,14757800630218742456338),(471,981902380739747986),(476,12349071415),(481,4685968447862754435127),(484,4686017986905543950381),(487,1035953269560516713),(488,17046528094),(491,14899929286),(494,15101255887),(495,876598),(499,16711606429),(500,52232909922324),(501,1144038015041675390),(504,9187550532977523703905),(505,5152286701149666042906179533938824),(506,7932928714642998419566),(517,262472305979671137239970709570),(518,9445881505701604638880),(519,8486515706431924699238),(537,8265145769249046364316),(547,81073589989720068),(549,1319008),(566,136903426236500),(569,10773389486384832880644),(578,141302345490616),(590,57177154969607),(592,15436906723),(594,12349317265),(595,37782953708079925550268453),(596,5192928282917045557590630790832248),(598,262473816140690855212332761092),(601,563007134804508708),(602,1507461),(603,128106326491301),(604,1153060607123431581),(611,77380661434359820144066734),(612,77078245480485829779751074),(613,139100503318685),(618,16510574807),(620,16712007863),(621,616568497283720817802066059390),(625,1071984270166769830),(627,1148557009912176828),(645,6980100175),(648,7181320242),(650,1153061707239112815),(651,1318928),(652,1148557008301703388),(653,1134987379641188476),(661,9335043388883439165585),(662,307042076882518952194490089516),(667,563017030140862524),(668,138554371571884),(675,314470321470415540720478142508),(677,13503584176538181550126),(681,234199826416320516),(682,139654017630414),(683,131407076245678),(684,139654017433774),(686,139102516428957),(701,1153060608130326685),(719,544996034964373574),(723,1148557009912398008),(726,140754200207541),(731,1013430323420225680),(732,69825297096763),(733,66527231787044),(736,38085258972461381534007340),(739,1144052860663316666),(741,119860593524892),(742,37783470230429187420225597),(743,6510329873),(747,9187586565073077551302),(749,37782953658532082238308398),(750,57177154854917),(751,32946955232168386186657838),(760,55528894382125),(769,7674633752568625463432),(772,9445881522749001294014),(774,1153061708313116862),(775,999917326856667188),(785,378313914779222020),(786,138553766936681),(787,1769950938648330244),(788,1787965337157812228),(789,1035926878462746676),(790,1751958533056086060),(791,1823994134176776196),(792,3318039),(793,3691372576),(794,115460868882579),(795,33551491928950896100589612),(796,69827176153135),(797,999920074294010003),(798,3318025),(799,3350793),(801,12348817417),(802,136901614075956),(803,3318037),(804,1819524076835520565),(806,9408654724793481052317),(807,47832917008403),(808,69827109380176),(809,3350807),(810,262463237744594294381683556356),(814,3318049),(815,9482761497894420971616),(816,67102135280663800927486109),(817,9335174021313266614324),(818,8389509221),(819,69826236973103),(820,76775866388575340004229286),(821,9445854497298516312116),(822,1040453574143000708),(823,3252519),(824,572014334193680439),(825,1135008823070654518),(826,1769972931565568044),(827,9150598491985956544632),(828,1783483730447679532),(829,1117016417612955768),(830,1819512527466643500),(831,1842030525603495980),(832,14352044320389790793794),(833,1121526065091354837),(834,14794766178158820032578),(835,15101288661),(836,90713736257586),(837,37480611392548597437677612),(838,1008875592206434356),(839,8389492795),(840,1044961022799061125),(841,38085074311363111413989420),(842,56631627259942),(843,140204712927415),(845,3252549),(846,468422195505561607),(847,262474119626695511910847709250),(848,1148554259388268664),(849,117109935022227),(851,3252551),(852,139104932913377),(853,3318087),(855,14942340130748496445506),(856,1026900988382969956),(857,14610298737421724516418),(858,224307217989731),(859,16913375373),(860,99516272328758),(862,138554371514540),(863,572024230133956687),(864,9298203974172413362340),(865,16912310325),(866,1139533859148005463),(867,6789217066326187851933),(868,1116972980930379896),(869,1144051210187161700),(870,3318111),(871,80273342496875),(873,1148555360443424943),(874,954843394345042004),(875,1134987379439861884),(876,1143994578694602878),(877,963850593599782998),(879,17614360195764021198591594200123359236),(880,13429788191944442880044),(881,9187519006130528878756),(882,2150192940647523519575136217104388),(883,819735405523927094),(886,1035908187637710950),(887,1008886589873487968),(888,810728206269186100),(889,657604719426961424),(890,1139514621251829917),(891,4612176960270029594628),(893,11073814566),(896,74357719601440902302056622),(897,1031441423663079484),(902,463918595878346759),(905,4464580496829645774864),(906,121504558719036),(910,1153060607929073883),(911,486445941139210293),(917,136901614280758),(918,5192923324204900911046550241935412),(922,74960190042182734035484774),(924,9076694405056833142919),(925,76473745677187069708615893),(926,32040223973969267557703701),(928,1139528367697461300),(935,9334710100518767632471),(936,8781695141208258961583),(938,212945636320753039272520499204),(940,21103644623549703349952269727102763047),(944,1139534415078375558),(951,1148557008301646014),(955,11208032264),(956,138548934582325),(962,1153045214095073440),(963,1013431426018943123),(968,2150098844208105591415719610859524),(970,262463237818372264577114210310),(972,139102516387987),(973,16711983287),(974,1117012568181407864),(975,1148557009039925461),(976,8560329705973257527462),(977,89618721472615),(978,118211594469559),(979,9335034403677772824780),(980,1031444175731146949),(982,7248609359),(984,1153060608130425045),(985,9076870067984168173734),(986,32989040254996),(992,9445872513899808006341),(1000,75264081699521383719772214),(1007,87967910371381),(1013,14294949957),(1018,8781690632659889864870),(1023,9335065932723052249140),(1025,8523317295),(1027,69822679785519),(1031,138001461469350),(1032,1035927977974374454),(1033,1139547059999383672),(1034,76473782579684614331105341),(1035,69827377741886),(1036,999912929481719953),(1037,779213455983091866),(1038,68726255427661),(1039,120960977641668),(1040,9298019301845659697308),(1041,2576128490155799620174094440783916),(1042,140202162667727),(1043,9408979019154581078231),(1044,131401304367238),(1045,69827377741879),(1046,1139538264443338957),(1047,127008962683044),(1048,67624126308374),(1049,69825297047574),(1050,1013432525396541492),(1051,1153060607929049303),(1052,16846127317),(1053,69825498570814),(1054,34088551882774),(1055,2576175536713622981926657091674158),(1056,9224480046622621474994),(1057,140202632470738),(1058,846764701413171340),(1059,14295908485),(1060,14610384314611676856352),(1061,495453140528439366),(1062,12950091770787864870978),(1063,1148557008301424797),(1064,1843336),(1065,9408979012007419617453),(1066,66527836299344),(1067,139103053717710),(1068,139654017376430),(1069,9076843046387410722982),(1070,15503909074),(1071,135255031472338),(1072,1819512527600934956),(1073,120960574963917),(1074,9335169523762027266236),(1075,14899929223),(1076,69827176415287),(1077,8560325195776425787526),(1078,104464141992078),(1079,135802304004277),(1080,14765695181),(1081,1121523315573956816),(1082,30240126828564),(1083,9335047913926496256052),(1084,76473782309396061136486432),(1085,1121527164602982598),(1086,136905774579798),(1087,17114521798),(1088,262470492037476332793191841836),(1089,127557309087879),(1090,140754199961781),(1091,14765711573),(1092,1148522370933645490),(1093,1035926878865449012),(1094,1153060607526084765),(1095,468429893161099269),(1096,17114521810),(1097,1286280),(1098,139102516822173),(1099,1121523315976626358),(1100,135254360244403),(1101,5132024103726016689123682355159202),(1102,125909182636167),(1103,15100780680),(1104,15101255878),(1105,69825498669118),(1106,60480119349293),(1107,46733808001044),(1108,98965240840208),(1109,68723033915437),(1110,140754602959056),(1111,9445872513899069612189),(1112,968375087236792486),(1113,118209849516195),(1114,55529364168724),(1115,14295867549),(1116,1310865),(1117,572025878663061559),(1118,8523276320),(1119,990912327162527901),(1120,8389042208),(1121,12349341841),(1122,122058542555278),(1123,69827377725500),(1124,1121512867863625780),(1125,136901613240372),(1126,136905708339381),(1127,69822679760934),(1128,55529364168754),(1129,32989040255012),(1130,76775054650753708889211022),(1131,77682819070750988950978738),(1132,9224322400842373619866),(1133,1044961022799683748),(1134,572013784035156023),(1135,1153045214430625949),(1136,8707908163813707776172),(1137,9298203974172413624516),(1138,1139514621721690274),(1139,67102135271651103980363921),(1140,51683154124822),(1141,554002134774620196),(1142,1013422079700615325),(1143,572010484829143110),(1144,139102919516317),(1145,15301640208),(1146,12684083232),(1147,101167217918013),(1148,4058752127206357917734),(1149,34088551882790),(1150,51682885427219),(1151,468430992873914421),(1152,14026637416),(1153,9408947487359716966578),(1154,3984965149814021595204),(1155,7674566190327542120583),(1156,1071978770998018193),(1157,57181383073830),(1158,6778429478),(1159,1026919679208005684),(1160,572010484829167686),(1161,69827377856604),(1162,69822679785510),(1163,5132058759699407531524040141357188),(1164,9445881521099734106327),(1165,1026920778988101686),(1166,12349218951),(1167,572025877991931983),(1168,1148555905367113890),(1169,8389607469),(1170,68727664451629),(1171,135254830178519),(1172,68723168157716),(1173,68727664844892),(1174,14430150852),(1175,563017029469773901),(1176,136901480063140),(1177,4612172464368527114300),(1178,68725651431484),(1179,563003285440069692),(1180,9482747975546707083364),(1181,140754468642973),(1182,1148538865957093533),(1183,1148538865957134493),(1184,101167217918125),(1185,8117414157133615865989),(1186,5152356035464600899818151333830811),(1187,1105953),(1188,69825297104947),(1189,572008833883758630),(1190,138003138732094),(1191,15637995704),(1192,140204444147890),(1193,53332488618001),(1194,108308070047826),(1195,1139528367697477686),(1196,1507473),(1197,1108013067185733795),(1198,30240126844950),(1199,14295908445),(1200,391851654179504150),(1201,8560320698775009263749),(1202,68727664902197),(1203,1507485),(1204,990895282853224595),(1205,68725651243059),(1206,563000534983155732),(1207,125908847075461),(1208,115460667580563),(1209,115461003124883),(1210,117110270566547),(1211,1112516666678870180),(1212,936835043887792261),(1213,16912752764),(1214,2535563671855448907461402672087084),(1215,139102919499972),(1216,135254830145749),(1217,6510313489),(1218,16711606432),(1219,68725986992145),(1220,113260906021007),(1221,1013430876867526816),(1222,1026920778719633462),(1223,4612240021110173220910),(1224,120960574570656),(1225,15905701992),(1226,69827176489054),(1227,1121523316177813670),(1228,8117414164280642871441),(1229,127558852304982),(1230,136905774383158),(1231,127008694296791),(1232,118210789040275),(1233,136905708314808),(1234,77380587633794102684213301),(1235,16711999672),(1236,9408843898519966613556),(1237,544992186539229222),(1238,69825901404198),(1239,8523726907),(1240,101166278246535),(1241,752170963739402341),(1242,4685968447862754295870),(1243,1139528365549494324),(1244,1071983719337214115),(1245,1153045214095081632),(1246,12349341829),(1247,68727664844860),(1248,14295793757),(1249,136904701681848),(1250,116010826244260),(1251,1148554809546399797),(1252,990895284665188509),(1253,8043748802220791185540),(1254,1035944471051493460),(1255,9076843046387410083975),(1256,1121523311748030517),(1257,55529028624431),(1258,140202833797318),(1259,16711590051),(1260,1135011021691650204),(1261,9445872513349582594261),(1262,9445881521099733065791),(1263,77380587633858430155210914),(1264,135252212621487),(1265,495453140528439334),(1266,1040435979876753589),(1267,1044962121102721159),(1268,140202833797330),(1269,101167351193639),(1270,69826236973159),(1272,1121523316177952950),(1273,8117414159882596360325),(1274,1153060607123661005),(1275,65894242622850078675615876),(1277,98966516506685),(1278,123709689569415),(1280,9445872506201682968733),(1282,68726255222837),(1283,69825297080375),(1284,1747442840008957956),(1285,4612172464368527310884),(1289,9445881522749001416894),(1290,262463237855265752722788368388),(1292,11208532072),(1293,981897982156251301),(1294,69825901404215),(1295,15053020599039849799746),(1296,60480052568119),(1297,1153061707440685213),(1299,9335097462319832539309),(1300,118209446625427),(1302,118209647976595),(1303,752161617890566214),(1304,307042076661112988414421516332),(1306,16644866153),(1307,572010485097603104),(1309,68725584339004),(1310,1153061709319692478),(1312,130307430523052),(1313,60480119644177),(1316,999903581619495047),(1318,1148553159339819206),(1319,468430992672604215),(1320,468430992873930807),(1321,563007134804648013),(1323,572014334193713222),(1324,69825901404230),(1325,31435797989182994966487072),(1326,47832447205383),(1327,1144034165945630846),(1328,8523210784),(1329,121501739794452),(1330,130299510718544),(1331,53332018831392),(1332,118210855927910),(1333,138553766772803),(1334,262463237929061735117369688068),(1335,69827377799228),(1336,8389484636),(1338,14430101702),(1339,8389361723),(1340,9408965508355497582782),(1341,68725986992195),(1344,127008492937429),(1348,572014334193483831),(1349,136349240860792),(1350,4612154448320146350157),(1351,563007134804615245),(1352,468430992672219143),(1353,544994935452770340),(1354,3837386691975785865248),(1355,105007051849766),(1356,486445941273698372),(1359,8523702366),(1361,8523595835),(1362,136901546967142),(1363,130857387729111),(1365,572024229395554336),(1366,69827377455136),(1367,108312969494662),(1370,1026940575633997924),(1372,1548320),(1373,14430027871),(1374,135254830145715),(1375,69825901027381),(1376,9445872513899338244253),(1377,9298167939327208341660),(1380,68725181653069),(1382,981902380337037398),(1383,118211594346631),(1384,50583642480708),(1387,56631627472951),(1388,14899929159),(1389,122408425186410819356295234),(1391,1004420928631717972),(1392,1148557009912430780),(1393,110621361560691085499023406),(1394,68726456885328),(1395,563003286044188704),(1397,4612154448320481894468),(1398,14430150789),(1399,122060220833975),(1400,68726725247067),(1401,8388976672),(1402,15503966423),(1403,135254360342735),(1404,1044949476047986823),(1405,74357498236005667501949062),(1406,8560298169780749336712),(1407,8560320690527531335812),(1408,127557309087877),(1409,57181517307940),(1410,76473265944723366846775390),(1411,12349341831),(1412,10738270246),(1413,131407076245695),(1414,170161456337575601869779096912309474443270),(1415,69827377872990),(1416,139654017458350),(1417,1013430876397371487),(1418,1468220762757849127),(1419,56628540227631),(1422,3837386691974577709063),(1423,130300517253180),(1424,140202431144134),(1426,42374132388109497791028127430919815206),(1430,140752589545632),(1431,572016533284118608),(1432,8191282198221545406598),(1434,69827377815646),(1435,1139547611433017528),(1436,140204444491960),(1437,68726859563109),(1439,139104932864183),(1440,139103322153156),(1441,563007134804508725),(1442,1107986675685277831),(1443,59380608016401),(1444,950348591616041092),(1445,69825901346878),(1449,9335178527112722612397),(1450,1116979029653659768),(1452,1121526065091354820),(1454,1121527164602982497),(1455,68726724984891),(1456,125908847091925),(1457,1148557009912316094),(1460,59380540940324),(1461,69827377872958),(1463,8389435445),(1464,140752589668572),(1465,549493036112338997),(1467,125356675080370),(1468,14765695109),(1469,6510067729),(1470,1843384),(1471,10738606213),(1472,1148545463832297679),(1473,16040902799),(1474,3689691126247949647876),(1476,8389115957),(1477,8781695141206178537647),(1478,17114521813),(1480,15101001885),(1482,1310853),(1483,1843333),(1484,136351657132192),(1485,6510051345),(1486,9445881514501254799550),(1487,138551150149807),(1488,15369674962),(1489,1044961022799421573),(1493,1144039658134380649),(1495,15369691349),(1497,8523317303),(1498,17181712591),(1499,145),(1500,139102651064525),(1502,17181909223),(1503,1107986125593821244),(1504,14295908557),(1505,15905652816),(1506,140204444549345),(1507,136904768397476),(1508,140754200477925),(1509,69827176546359),(1510,140754200355045),(1511,123709353992388),(1515,136904768676021),(1516,130307430326444),(1517,69825901346871),(1518,1062977070777794597),(1519,1153045214564941981),(1520,9740317738225044078596),(1521,127557309087889),(1522,586853704768434610782174871684),(1523,9372022477312031572104),(1524,16711999669),(1525,69822679785494),(1528,77380661420850670529659086),(1529,69827176489015),(1530,69827377815607),(1531,126454374121488),(1532,15503909011),(1533,9482765981703577469109),(1534,55529364185141),(1535,1139548151658323985),(1536,139102651064477),(1537,14430101639),(1538,1310855),(1539,15101255815),(1540,1013431976714674336),(1541,55529028624404),(1542,15369732309),(1544,14765695123),(1545,15369674899),(1547,69825297104943),(1550,1013431976714698909),(1551,1013431975909367965),(1552,138554371571901),(1553,69827377815614),(1555,68726725247029),(1556,68723033915428),(1558,1130538761300140230),(1559,77078097870495646521802942),(1561,572025879535558743),(1562,12818817077),(1563,9335083949869669654692),(1564,8744603462786767626394),(1565,17114652887),(1566,8560320698774472654984),(1567,8560320698774741164228),(1568,17181909175),(1569,8744783632612264771741),(1571,77380587534779238151618717),(1573,454892702778163205),(1574,9408979023553500029150),(1577,9408979012556504359090),(1578,1135007723559043196),(1579,1134976383651856436),(1580,311992929976338370547801489474),(1581,8389484597),(1582,105010273116213),(1583,47832447107091),(1584,13503584176538181550119),(1587,563007134804443172),(1591,68727664771117),(1595,2576128491667288936085707345477676),(1600,16711999671),(1602,1148557009912447198),(1603,891803995416363143),(1605,136905774579814),(1606,1008926177124515936),(1608,122060220809399),(1609,122060220588179),(1610,55528894382100),(1611,1067474069577007261),(1612,103915929854108),(1614,119687567288493311217205314),(1616,69827377856572),(1619,56629010030645),(1621,9224480046622017249461),(1622,69827377815653),(1623,136904567349432),(1624,8191322703127045267494),(1626,140754200338616),(1627,57181517307912),(1628,572025879065796695),(1631,57181383073800),(1634,57181383008294),(1636,549493036447842323),(1639,8191336257911895941255),(1640,10537279624),(1641,127006345191605),(1644,77078245480481431733387424),(1645,68726725271643),(1646,572014334193623095),(1648,56631627276341),(1649,262474420603564631530274086916),(1652,2535563670948496279326199804018734),(1654,12080947341),(1655,1319612968828518444),(1656,68726725238869),(1657,1143994578895945854),(1658,68726724976693),(1659,1004372540053184550),(1661,68726725247027),(1664,140204444549304),(1665,59380540940341),(1666,572010485164728400),(1667,69826371108919),(1672,8389115949),(1676,20771662150583261997584844121507905596),(1677,563017031013433421),(1678,1819524075560099884),(1679,927837191488528518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc24e3c9c70e91 0x6c3a989d7194e 0x131a4f7c0170022 0x271a263c5890c26) (w 0x9bc263875716de 0x1b64262818313de 0x1d4c4eb86f10f46 0x271e00b80110036)) (q (w 0x1b644e389510dcd 0x5c3a981250f46 0x19a23d1c01b0022 0x48c5de85050c26) (w 0x1d5c2c58183024e 0x1bc43d1874b13a2 0x4400d875313ae 0x89c4594753802e))) (q (q (w 0x22ce1c88c1e8f47 0x92412982010e6d 0x1b624a8c121024a 0x213422449c7971a) (w 0x209e22a8826909b 0x9bc13b82250dcd 0x5c00881250036 0x199435849d18246)) (q (w 0x5c008801b0a06 0x20bc59d86b093af 0x275c4cd80050daa 0x48400b80110036) (w 0x1b624cdc74b09fe 0x4436d89d110fe 0x1b6a4e8c0170036 0x5c00d801110fe)))) (q (q (q (w 0x4400d874f13af 0xdc41eb49ef802e 0xb7c4f7855906e3 0x266c3ab874f0db6) (w 0x4400d81830a76 0x26e24cdc74b002e 0x254453749b985be 0x1d3c3ab85030d62)) (q (w 0x27be008801b002e 0x254441789bf0d61 0x1d2c09080050daa 0x5c3a787570b62) (w 0x1d1a4fcc0110036 0x1d0c178891110a2 0x13f43a4882f12ee 0x4844f784e113f2))) (q (q (w 0x26e43a281270246 0x27e2488c2cd0e96 0x2444271497789d6 0x26e43a2812312ee) (w 0xfec2ec49118e96 0x254428f8977878a 0xbbc00286b10daa 0x138427484eb0a06)) (q (w 0x1d5c48886d90b22 0x266c4dc87450e9e 0x6c09381230e96 0xce2177c0170022) (w 0x1b9c08480c100b2 0x7fc100822704da 0x624090812502fa 0x6c00b874f05de))))) (q (q (q (q (w 0x1fac2ec44e98022 0x1ac43a5c51f1686 0x254427486f10e06 0x48427580050daa) (w 0x4400d874f0eae 0x23443784703802e 0xfec2ea856909d2 0x236c3588951078a)) (q (w 0x1d3c3ab81270242 0x13a6008801b002e 0x13a4157851f1531 0x48446d86b1079e) (w 0x1d5c17784c5024e 0x5c008801b0e9e 0x13cc00243cf8e06 0xbbc1e7874309d3))) (q (q (w 0x12ac4bb43cf8ea6 0x2c7434244ab855e 0xf9405083a30016 0x126c3a6873f094e) (w 0x2c46389c68017 0x4dc25589330a52 0x254436a81cd11a6 0x6c00886db09de)) (q (w 0x166c5df400b802e 0x48c092800b0dce 0x6c00886db12a2 0x2e4a888b5002e) (w 0xcbc09bc2d914e9 0x1b6c5dc8887082e 0xe8e008801b002e 0x4400d82d9122d)))) (q (q (q (w 0x119c19743e5802e 0x2c1d18756894f 0x6c00886d505de 0x2ebc3a4400b802e) (w 0x6c36d86d50016 0x9b2005c0170022 0xe843a3841f0842 0x1cdc44383c10402)) (q (w 0x5f436a83a50016 0x1b6c0c48121024a 0x2e00b80110036 0x6c00b8011003d) (w 0x84c548855282fb 0xedc2b485650056 0x101449a85d5126e 0x4e4138829284db))) (q (q (w 0xddc28f89230ac2 0x174c2ea83fb091e 0x274209cc4f70e9a 0x159410784d1059a) (w 0x164c22a81390ad2 0x4436d84f702a6 0x1d6a09cc0170036 0x1d1c08b81391766)) (q (w 0x5f4132875704da 0x80412484f702a6 0x2c1778121024a 0x1b9c39b8753079e) (w 0x1e8c00d80170022 0x441e786db0e6e 0x892005c0170036 0x494091859b186a)))))) (q (q (q (q (q (w 0xaec29784c08273 0xcba090c1270242 0x48416c83e50756 0xf5c1d584a6824f) (w 0x486090812707b6 0x17ec45185f10a8d 0x115c3a389491546 0x10e4137873f0eb6)) (q (w 0x48435883d713ae 0x89417781390eae 0x1b6c2cd81250246 0x49e00d80170022) (w 0xa2c3ad853d0b3d 0x126c1988127059a 0x4e43ab81210d62 0x48c2cd822505de))) (q (q (w 0x6c00886db024a 0x13541974121802e 0x1b6c2cd81370242 0x48600b801b0022) (w 0x48e22f8465065d 0x11a406b81091a3d 0x60c38b89150db2 0x6c00886db0312)) (q (w 0x54c190831d002e 0x48437382ef18ba 0x49600d80170022 0x310a093c4251811) (w 0x4e621785eb0a5e 0x73405680af0ea9 0xf3c092800a82fb 0xdcc61741258ea6)))) (q (q (q (w 0xcba0c1c59306de 0x9b60918593124e 0x9b4193818301ad 0x9bc13b86d90246) (w 0x62400b80110036 0x60e0c180fe8247 0x1b9a07ac0ad01e9 0x2c09082ef194e)) (q (w 0x4400d8753079e 0x1b9c0928123002e 0xf3c36d800b0242 0x5c008801b0ea6) (w 0x461ce83b68017 0x5e2678b150999 0xf12090c3ff15e1 0x2f1442c41238842))) (q (q (w 0x162c280899709c2 0x62627689ec824b 0x164c37382770db1 0x11a4642426d8b36) (w 0x314a197c53b05df 0xaa4526437383b6 0xe8600585930556 0x2c15582a907b5)) (q (w 0x165c5a586ec8747 0xe8436c84390746 0x2c15483d68743 0x9b41ed43a18742) (w 0x2c15582a90742 0x137c0e0855884db 0x1a9c00b43a189ca 0x141457d40178d66))))) (q (q (q (q (w 0xf3e03880e08747 0x282a1f2cba10da9 0x1ac428f81311382 0x13fc00286d507ca) (w 0x9b456682ab054e 0x2c195831f064a 0x129e28388e287cb 0x1b5c2538b6f0d61)) (q (w 0x9b415382ad0f4e 0x2c195831f064a 0xa9c15583c08b3f 0x167e2cf800b0ba7) (w 0x1b243a783e50dad 0xc941368acd0b3e 0xf96005832b063e 0x2b3400285d30da9))) (q (q (w 0xcac18f832504da 0x1414272459f8016 0xab40a481530dda 0x4b409983148ba7) (w 0x317c1078275095e 0x9b4566829d0d9e 0x16241d186ed0ba6 0xc7c192832b040a)) (q (w 0xa76156800b0552 0x1ac428f85690aca 0x1e7415385c9094e 0xc7c192832b0b3e) (w 0x1ac449582ad0016 0x17242cf879d094e 0xc7c19282ad054e 0xe8a18ac00b0656)))) (q (q (q (w 0x16c449546858b16 0x1ac418a86d90d4f 0x17242cf879d094e 0xa9c18f83250656) (w 0x24aa18ac2ad0016 0x163c0ed85870b5e 0x129c35883150dce 0xa9c156859f0f3a)) (q (w 0xc7c192832b0556 0x17241f286f10016 0x8fc59c85c6862b 0x1b6430b8a22847f) (w 0xe8c2e986ed135a 0x15cc11f82290dce 0x1ac41f286f10552 0xa9c15685c9094e))) (q (q (w 0x8fe005831f0656 0x147c4d6829d0db1 0x172425386b10936 0xab400582a7063e) (w 0xe8c2e981cb0dda 0x8fc15482ad0b0e 0x1b542028c8d0b96 0xc9415382ab077a)) (q (w 0xfec005832b063e 0x1b6214ec6e7062a 0x162c2c486ed143a 0x129c35886e7053a) (w 0xa9c18f82ad0b92 0x163c655429d8016 0x32342e5823f053a 0xab41de86d5080a))))))) (q (q (q (q (q (q (w 0xc9419582ab054e 0xf94378800b063e 0x1b5211fc31507f6 0x8fc3648005077a) (w 0xaac153831507f6 0xc94195826d159a 0x1e9a11fc00b063e 0xa9c11f86d70782)) (q (w 0xc94195826d0556 0xe8211fc00b063e 0x129c2c58afb06e6 0x13d43ce8ab50dda) (w 0x8fc27584ff09f6 0xcac15683e50de2 0xc7c19282a9054e 0x130211fc00b0556))) (q (q (w 0x336c1e5429d8a72 0x170c42042ad873e 0xdce30a871c862b 0xe8e17f8c3f11c5) (w 0xf2e2858543161d 0xf9603380610db5 0x129e24d832d0531 0x742b9c013047d)) (q (w 0x46a2cfc38d13fa 0x18c483411b8c2e 0x1ac65b786ca8ba7 0xb2e28282db0595) (w 0x1ec2367c96b11a1 0xbec06246d593b6 0x8b42d6807717f6 0xbee244861c80ef)))) (q (q (q (w 0x30c0fe8585077e 0x12262d68077045a 0x1dc11682fb0185 0x12dc2d540778b5a) (w 0x1dc1df83c50aee 0x1f1c1168489033e 0x51a03bc80b0eea 0xbee1e28c0d0072)) (q (w 0xf12244c15312b9 0xafc57f44b78072 0x1bb621687328b5b 0x15dc2d4846f0c3a) (w 0x1c0e01c84b70782 0x1b2c2d6c5ad1741 0x79c38181470946 0x203450087328e07))) (q (q (w 0x4a4469471784a6 0x5040d1819f0e2e 0x54c0ee471783ce 0x77434187fa83bb) (w 0x4a40a381410346 0x8ac3c6814783ce 0xd041ca46838e06 0x21ac18482db02d6)) (q (w 0x3423785a3060a 0x1cfe1e083a5074e 0x1ac43fd89a51019 0x1cfc2d28bbd0d96) (w 0x15f42bb822b0f1a 0xc401c84b70782 0x1c5a01cc7030d06 0x1f9430c841f096e))))) (q (q (q (q (w 0x79c17d46838072 0x197c1f5849485f7 0x116c0a380310192 0x1074208842114be) (w 0x1f94341811105f6 0x8ac5be40c98072 0xe43f2878d028f 0x1f1c03b880b0192)) (q (w 0x1de1b683708073 0x32621584190025 0x3be04980ef0131 0x30a217dc1950535) (w 0x19436c4371839a 0x5bc5d58c1308b7 0x1a0e094803100b2 0x224a31dc1090c75))) (q (q (w 0x1ccc01c87c70d06 0x38c11e80e88073 0x8f624f86e281c7 0x2032341c419077d) (w 0x1ac61298733112a 0x1ba2e6c5650b99 0x6d464346cb8592 0x6d603d88d507e6)) (q (w 0x21ea1f9c421091d 0x136e24f8c8b09b6 0x34035811505d5 0x1b8e03286f0822b) (w 0x1c0e4e582d90025 0x2d7424f80770741 0xb2a38bc2df0b1a 0x175c1d0831d06d2)))) (q (q (q (w 0x1c5c27d87688baf 0x1daa39fc77109d6 0x18643b3873f09ea 0x1dc42c685a503ca) (w 0x1cfe275874109fe 0xfb41b38341013d 0x1d261628bce8e87 0x186420f872d0cc5)) (q (w 0x20ac46546638222 0x1d2441a84908e5b 0x1d3608886450842 0x1a9c3ba89011159) (w 0x1d3e3b4851f09f6 0x2df433187730e9a 0x1dcc33187408e9b 0x12341b283d68cc7))) (q (q (w 0x308c3b5475388a6 0x2f143ba8277179a 0x198c2838c410eba 0x198e28385a50b1a) (w 0x1dcc30b8bf50ee9 0x41a3aac6630c32 0x1d7232cc6750cb2 0x2bea3aac7550f36)) (q (w 0x238c06089cf05e2 0x140426c849f0b16 0x1dac4e18645022e 0x198e33186190eaa) (w 0x198c15d8be516b1 0x1d543b5849f0a02 0x198c34880c08cc7 0x127c4e18645022e)))))) (q (q (q (q (q (w 0x198e3aa876b0a02 0x16ac32281171729 0x13643ae46918b16 0x1da427689e302a6) (w 0x2f143ba888b0cc6 0x1d02348c6910ed6 0x2f401d475596f2 0xd241a88343092e)) (q (w 0x2f62f485e50286 0x1a442d0857d10bd 0x1d4c41b809f017a 0x198c30c8b7d0eaa) (w 0xf743a040bd8ee6 0x2f420f81438ffe 0x185c3a740bd8ee6 0x198c3b48cad0eea))) (q (q (w 0x1a44282876b07f6 0x45c38c45a1817a 0x12442d189bc8ea7 0x46c3ba8b350872) (w 0x1a44282876b0ea6 0x1dd205ec5a1017a 0x12142d445a188ba 0x1684396875d0b1e)) (q (w 0x168421c882b0872 0x16862a1897c890b 0x1dcc348c6190da9 0x115c3a046d5890a) (w 0x121624287730daa 0x1b5624287530921 0xfec331874f0ee5 0x50e36a81430daa)))) (q (q (q (w 0x12145b883fb0e99 0x32b43b541438286 0x185c3ba86190ee6 0x1b5633187690286) (w 0xb2c3c3472d934e 0x49c31d84870842 0x45c36a8663090a 0x1864237872d0cbe)) (q (w 0x301405e86f10286 0x11bc396865f022e 0x235a05ec1430c32 0x1d741d4858f03c6) (w 0x1ac03288bd0de2 0x128406180c50206 0xd143ba84a3098a 0x3104510875c8287))) (q (q (w 0xd143ba853d0286 0x15ec38c41438ee6 0x1dd21a2c4a30c26 0x232c0a98345135a) (w 0x1bf20a1c7730286 0x1dd413b8bb716f6 0x3204282875d03ca 0x2f43b381430ed6)) (q (w 0xcbc51041438ee6 0x50c3a0432f8eea 0x162433583c70ee6 0x2e343b287730c26) (w 0xa3e14787728287 0xf5a177c60505dd 0x1d74197876b09ae 0x162430987410b4a))))) (q (q (q (q (w 0x17bc0a1828f0ed2 0xa2c1778773190a 0x28f43b981430e82 0x1dcc30981430e82) (w 0x225c2c083da8287 0x1dd2147c58d05be 0x1c0a177c143117a 0x141c1eb8927105a)) (q (w 0x126c4ca87690872 0x1dd439b85650932 0xcbe3b9858d0286 0x52416688990449) (w 0xcbc1a2c4cf099a 0x1cfc14c826f0b1a 0x1dac44587730e82 0x50c177875d0eea))) (q (q (w 0x16042eb42ef8762 0x141416f885d0e2e 0x1d040a1858d05de 0x5a0a1c7730762) (w 0x1bf200bca67152a 0x50c08181051172 0x50c05e87668287 0x118438183da8287)) (q (w 0xbbe1d28bb91302 0x1d8c39b855d0e31 0x124a0a1c7730286 0x70c155432f8e2a) (w 0x147c2768a988387 0xb7c52c876a890b 0xb431744a1859a 0x15ee054894489af)))) (q (q (q (w 0x9142c383f70b8d 0xb7c3a182fe87ef 0xafc5b0862b1502 0x118404f45a589d6) (w 0x16962d2890e8b8f 0x10d22ebc9a91085 0x1bc407c80d3019a 0x234033808f00c2)) (q (w 0xf02030c3410e86 0x1d0c1eb408d8b02 0x1c62047c365136e 0xd0404f80f98836) (w 0x105438c408f811e 0x18161a08387013e 0x18ae1c3899f013d 0x1bf231dc387013d))) (q (q (w 0xe1c1c4876712a6 0xd041fd8377013e 0x198c20c87188cc7 0x10c41f783d48cc7) (w 0x1d942cb862b05be 0x1d0c3318763000a 0xf5627f808f0682 0x212c294824d0a8d)) (q (w 0x14740ca84bb0ed2 0x1dd42ba88c71226 0xf843af85d7124e 0x1c0c17682f307de) (w 0x1d0c1a082cd0e6e 0xfec27f83d50ed6 0x1d0c1eb808f0ee6 0x55c1c4809e811f)))))))) (q (q (q (q (q (q (q (w 0xddc4a986fd0e32 0x1d9400287630682 0x6561fd84ff011e 0xbce3b384210e31) (w 0x1d940028763032a 0xbca0cac4ff011e 0x1d8c0ca87751a0a 0x13fc0478765000a)) (q (w 0x1dc2047c3fb06ee 0x18143b34195817a 0xf562c6892685e7 0x11fa1f7c8bb0eb9) (w 0x14a617983fb06ee 0x41437e80610181 0x50c2e485290206 0xbcc237808f0ee2))) (q (q (w 0xbce29e89b480c3 0xd9c1de82b90b8d 0x14a61d2806107ae 0x151e2308467013d) (w 0x17240a184ff0ee1 0x171e50c84bc8aeb 0x181629d8aa71115 0x50c3b883d7136d)) (q (w 0x1cf41db46638b92 0x166c1a243b7876a 0x17ec3ae856504de 0x15d44db8671132a) (w 0x19ae2e481430ee2 0x1dc44db887716c1 0xeda338c5c90286 0x5c2b0856b08e2)))) (q (q (q (w 0x159455585f514ce 0x27a00bca37002e 0x140c2a6882d1642 0x26dc16f8aa7093e) (w 0xede2e481430ee2 0x23c41a9870307ad 0x2ffc37e871908d2 0x209c3b385bd0e6e)) (q (w 0x26dc29d86050eea 0x17240a187710aea 0x2d84412887688e3 0x50c3b889b7074a) (w 0xd4c38c456b8b92 0x1bf407c809f0c0b 0x20942ba85bd17fe 0x17240a18771136e))) (q (q (w 0x26dc30285d68dab 0x1dc42de8bff0dfa 0x175e2ba85c90286 0x26a404f87031211) (w 0x16f45ff86fd0e6e 0x26dc2eb83ab0aea 0x18142e481430ee2 0x15d42de8bff0dfa)) (q (w 0x6ec45480928baf 0x1bf418e834f0aae 0x1dc404783b71706 0x70a049c5c90286) (w 0x26a4381830100d2 0xeb41da82af0126 0x23c07c86d5072e 0x1d8c4db873707f6))))) (q (q (q (q (w 0x15ac2de8bff0dfa 0x15d42e481430ee2 0xb34266408f8bae 0x1cdc49f87028127) (w 0x1dc44db8719011e 0x26a433185c90286 0x17240a18771136e 0x155c64c85ea81f3)) (q (w 0x3e418e852f06a6 0x2ffc37e85d7011e 0x23e2ba83b70b7a 0x1e1407cc1030531) (w 0x1dbc30a826f1616 0x26dc0478767104e 0x17240a18771076e 0x140c0e084e4811f))) (q (q (w 0x15642cb82df093e 0x19ac3b541bb8aaa 0x173c37e8be30a06 0x50c3b889b71576) (w 0x23c3ba84710b92 0x159423a89948387 0x1d8c26680170ac2 0xb6416f86710ed6)) (q (w 0xf1c3b6875f059a 0x11c42518575136e 0x50c3b8808f0eea 0x29942f240178b92) (w 0xe241c7809f0b7e 0x173c1bb80610dfa 0x15d44db8abb0386 0x50c30f877108e2)))) (q (q (q (w 0x1d9c00b808f0b92 0x166c1a2860e802f 0x9dc2b2875d08ae 0x70e2fd85f504de) (w 0x1d742cd8abd0449 0x134c13782770292 0xb3416f876b05e6 0x5c0e1843907ae)) (q (w 0x26dc238808f0eea 0x15d42e481430ee2 0x128421c8662802f 0x1dc400b8769136e) (w 0x26da047c5c90286 0x1dc400b87690942 0x8fa0e1c5c90286 0x173c0b086fd057a))) (q (q (w 0x151c3b58585044a 0x26841a283db0ece 0x9bc2cd88a10cc6 0x70c2fd85f50aca) (w 0x1dc44db808f0aea 0x1d720e1c5c90286 0x70e04781c31a0e 0x50c3b888a1136d)) (q (w 0x37c3b342bd8b92 0x222c16f808f057a 0x50c3b889b70386 0xd243e0408f8b92) (w 0x212a06fc3d30602 0x21741ed876b059a 0x164c00b87690aea 0x1dc40478775136e)))))) (q (q (q (q (q (w 0xd7a0e1c5c90286 0x1ac5a442bd80c2 0x17fc15e80de85b3 0x17240a18771136e) (w 0x1daa06fc5bd002e 0xf5c16682df1096 0xeac04f82d901be 0x14ec03b81c3075a)) (q (w 0x5c3b485750e6e 0x1dc40478775136e 0x21e200bc5c90286 0x1c6206fc38311ea) (w 0xb6406f86fd19a2 0xf6430883ad04de 0x16f42c985750e6e 0x1dc40478775136e))) (q (q (w 0x5e00b85c90286 0x5c04784690ee9 0x17240a18771136e 0x1ffc0e289de802f) (w 0x209c3b7861507ba 0x26dc39b80170ece 0x16f42e481430ee2 0x30200bc08f0eea)) (q (w 0x40c44883ad05b2 0x1cdc0478775002e 0x17240a18771136e 0x23e03b8908802f) (w 0x239a06fc54707ad 0x18424841c38216 0x78c11042bd892a 0xae42a343458b36)))) (q (q (q (w 0x19429483d70602 0x2f0406f434f85c2 0x1da424d84d1059a 0x1bc43b58c1302a6) (w 0xe941a7806b10ba 0x1c6206fc75d0b4a 0x26841f687030856 0x1bc444380df15de)) (q (w 0x37e39b834f00d6 0x16341ed82f11259 0x37e1d280df0ee2 0x1c621a7c0170ee5) (w 0x37e06f83ab9126 0x2c3c0d885b919d1 0x2dea1dac5b10bf2 0x7142ac43b784ee))) (q (q (w 0x194171805687a7 0x248c2b488aa80af 0x12861c785d288e3 0x16141668a2f0449) (w 0xad2268c3d907ae 0x543c74027804e 0xb8c10542b58f5e 0xf4c27045298b32)) (q (w 0x6cc0fe82190506 0x8922a3c1db0b32 0x16640ae8751038a 0xdb411d8546838b) (w 0x127c2cc87a1044a 0x15f40bf801b03b6 0x7f22a3c3ad0752 0x8660ed823b0432))))) (q (q (q (q (w 0x279412e81f90d81 0x15f40bf849f0366 0x13820bfc3ad0752 0x16640bf82190a8e) (w 0x91431a417f893e 0x5fe24f859902fe 0x4ec25e81a70401 0x6cc0e2818c8367)) (q (w 0x76c24f801b02fe 0x7e624f852882ff 0x238c25e8529155d 0x161c1d783210a72) (w 0x76c24f85991242 0x6ca10cc89b02fe 0xe8211dc1db093e 0x16640fc82a9064a))) (q (q (w 0x8ec10c817f093e 0x76c0e2849f1746 0x258c15341f98016 0xaa409f8219897e) (w 0x127c27084df02c2 0x16640fc800b02fe 0x86409f823e848b 0x21640d982828433)) (q (w 0x5843d081c5044a 0x5fc0ed849f0432 0x9142cc81f90016 0x1664174820a838b) (w 0x12f412e853883f3 0xa9c55782c70402 0x4fc136420b893e 0x8ec0c6820b097e)))) (q (q (q (w 0x1664272895b02ba 0x7140fc817f03b6 0x140c0e282df093e 0x76c113822082bb) (w 0xce2cc803282ff 0x7162a683150031 0x12ea0fcc13b186d 0x143b2420b8f52)) (q (w 0x1f4a10cc7630ee2 0x2d6211dc7c30012 0x20fa122c3510696 0x2b944df8545151e) (w 0x3b410d425d8b62 0x15e0b08057160e 0x78c05580eb043d 0x40c46040eb8752))) (q (q (w 0xc7c0fa80c3013e 0x12d42cc83250656 0x3ae07580c281db 0x1664075805701d9) (w 0x3ae4a3829a80af 0x1fb2076c2530755 0x3b4075416196de 0x4540a040eb80ca)) (q (w 0x25d403586f0822b 0x3b612989fb01da 0x25d4060806b047d 0x13f465f42838206) (w 0x7c60987270e32 0x304113805900d6 0x3b414d81030506 0x166402b81f501d6))))))) (q (q (q (q (q (q (w 0xd34471401f8016 0x140c15f83c50976 0x5843b84057893e 0x32042e48057003e) (w 0x7e005859903ea 0x15e021804112c1 0x136a075c569119d 0xdca076c4c50a02)) (q (w 0x11841ea4161889e 0xa9e2cd82248507 0x14b20c1c46b0305 0xe3431542c78a1a) (w 0xc56005840c85d3 0x4e2092c49f0249 0x13c466241398b7a 0xb2e18e82ca863f))) (q (q (w 0x5f2195ca711091 0x2a7c1da417d800e 0xd4631c867c8697 0x309c0a6851d17b9) (w 0xdce12982af0766 0x33b4071819f01d1 0x1adc64b80e28743 0xebe1d084bd01c7)) (q (w 0x123a06dc3d101b5 0x15ca1d9c46f0896 0x15c21dac0d1019a 0x234a1e8c5110d3e) (w 0x64e12b8ca10326 0x1b9a12bc17b13b1 0xf5615482ab0f4a 0xf8e2d983e30ba9)))) (q (q (q (w 0x1f2c206c0090f75 0x154458882fe896b 0x136e28283f105b6 0x165c24f850310b5) (w 0x128603984a089bf 0x1ef2288c41517bd 0x1242296c009002a 0x1864213811d081e)) (q (w 0x103e3e6852d0fee 0x1c742a3c38702ed 0x18644fa840f0906 0x243de852d0fee) (w 0x109c30c88df0f9a 0x103e3e6852d0fee 0x151c247448388ae 0x103c213810d11e2))) (q (q (w 0x114c2268176891f 0x49a207c40f091e 0x103e2078483021a 0xd661ad8359161d) (w 0x118c226c10901b1 0x120e11685a888a7 0x123e24883410929 0x1cc22a3c1170e61)) (q (w 0xb5c0ec8497084a 0x114428887308aa3 0x15460888b2d0aa2 0x15562db8c050dad) (w 0x30c59880d10cbd 0xb5c1c98555001a 0x1544245848108de 0x8b40614481870e))))) (q (q (q (q (w 0x1b5c3c389688917 0x1de45ca80c100ca 0x1fbc16588d10492 0x151c0e684810762) (w 0x8f43c383a08597 0x1b5c34282f105b6 0x197c5ca80c100ca 0x162c16589a3093e)) (q (w 0x15442a3820503ce 0x329c3fc42cb88de 0x185c40682770596 0x51c3c542cb8aa2) (w 0x8b45be41478596 0x21ca0a3c1470286 0x1fbc67087f905ae 0xe842c083a7097a))) (q (q (w 0x45c21083bf01c6 0x197c2d1878b0ee6 0x1f145be822b045a 0x38e2378551028e) (w 0x1b5a0a3c4f513d9 0x49c38142cb819a 0x34420a83f885af 0xe860db880885e3)) (q (w 0xb2c07d43f981c6 0x18043988109172a 0x2312165c3a1177a 0x1445de8afd0c02) (w 0x16244e782e309ca 0x3541fc87e316ba 0x2d74165849f0742 0xb2e1fc87e30742)))) (q (q (q (w 0x2d7416585ff1779 0xb2e1d083f90fc6 0x1fe2240c62509d6 0x2ef2240c48109ea) (w 0xe841fc85478c3a 0x120427a87f90aa3 0x1fe42f785508903 0xe8428082ca8aa3)) (q (w 0x1ebc40084ac8597 0x234464a80af015a 0x203416587ef039a 0xb2e3b985510ff2) (w 0xb2c0a9848102d1 0x2004119820e895b 0x4bc317812b039a 0x1c340a980b50f5e))) (q (q (w 0x7340a982130732 0x2d63b982cb095a 0x77c165c06b0a35 0xe841168b77018a) (w 0xee440644ad816a 0x8b428388cd0b12 0x2d625680b50742 0x182a256c5891345)) (q (w 0x1a5228dc5c308c6 0x2da42918c9519c6 0x7b437245518262 0x2da42918551015a) (w 0x1fe447f82b30262 0x1ebc40087ef0a0a 0x7b628384810742 0x120605a8c570742)))))) (q (q (q (q (q (w 0x1e2c1d088850285 0x12042f7861d016a 0x7b61d081ed07f2 0xe821fcc2290b55) (w 0x7b405a878b09b2 0x7b62c4861c816b 0x264202bc03f00ad 0x4443ab87310842)) (q (w 0x33456143a18fc6 0xb2c1d4863501a6 0x25ec1d0846f0182 0xe862f78c5481a7) (w 0x1fe2240c1db1161 0xb7c3d945519512 0x14ec3fc885d0b2e 0x252c2fd814902a6))) (q (q (w 0xb3416f85508aab 0x1f542aa843907ae 0x34c3e284ff016a 0x30a2a8c80d04ee) (w 0x1e2a2a8c5510ce6 0xce43fc43a18742 0x30402c82cb17f2 0x1f1405a87d50742)) (q (w 0x27a2069c55101a6 0x122c40442cb875a 0x2a62069c97b01a6 0x194c05d43a189de) (w 0xe6c1ce831b1046 0x259c4fd439d8ade 0x5c3b988a91736 0x16c4491448b8756)))) (q (q (q (w 0x15462348a8089df 0xa4c2e684771255 0x5b40d880270532 0x1ba434c8c610a96) (w 0x1db409086af0d02 0x2a3c1ad851f0ebe 0x282223bc4fb069e 0x16cc2e6854b8d02)) (q (w 0x282c49585d90266 0x12ba099c51f09f6 0x15942d981b10316 0xd6c5af89bf0526) (w 0x147c2b18a8f0cca 0x6c407c418b89f6 0x1a9422c867507e6 0xab445b8297013e))) (q (q (w 0x95412689fb06ee 0x62c20583e10ece 0xd6c2f784770266 0x1d942b18a8f0cca) (w 0x147c3b587630aa2 0x1d7c3b684fb069e 0x11541748c1c81f3 0x8641fd84050ece)) (q (w 0x1fd2099c59d0762 0xc0429d80590eee 0x13ec48282af0cca 0x115417482df0a3e) (w 0x4cc2ce83b10432 0xa5e27d834f0e32 0x19942d7853b1231 0x4cc14b86211256))))) (q (q (q (q (w 0x3e41d882190e32 0x1dac2e484fb0b22 0x1d9a07cc59d069e 0x2a3c44083ff11be) (w 0x158c33383fb06ee 0x1a3c35f87190d4e 0x1dd430d85b109de 0x1d7c3b6859d01f2)) (q (w 0xd3c28f85c909f6 0x151a099c19501f3 0x1dac09982978b92 0x4ce1a780f90ee2) (w 0x16142c081c507e1 0x14142c5895f116e 0x1d8c5bc8c110de2 0x2ef20e2c71907f6))) (q (q (w 0x4cc0e287670c2e 0x4ce07c87710ed6 0x1d9a0e2c2e315f1 0x3e40998195034a) (w 0xc241578aea8267 0x2f43b383831152 0x14141a784fb06ee 0x1dac07c87710266)) (q (w 0x147c27d856281f3 0x3e607c834f0267 0x4843b181230ecd 0x1994547863719e2) (w 0x27ec12682550ac6 0x1db41d0818b055e 0x3e428f84fb0ebe 0x232c252418b869e)))) (q (q (q (w 0x3e424d8719149e 0xabc18082cd0dfa 0x158c1bb8b471152 0x1d9c27d834f0a3e) (w 0x2a640c58771017a 0xd3c28f80f909f6 0x141c0c5c76901f3 0x69630b8bc8832b)) (q (w 0x161a156c10d0579 0x20ac3ba40a7814e 0xabe21c814308d2 0x2f42e4861d1881) (w 0x11a4157875d0286 0x232c4158142855f 0xb0c61e42bd995e 0xeb416c82ab0e06))) (q (q (w 0xb8442189270b02 0xabc2c6873707ae 0xaec57f42e18a0e 0x4243818b9507b2) (w 0x1dd415e8abb0506 0x141c657864505c2 0x62c157858d0e6e 0x16ac44986448317)) (q (w 0x1d7445d87750b12 0x1d9c0a187690f36 0x6540c58765017a 0x27a157c0f900b2) (w 0x153430082bb08a6 0x2f3430e876716ba 0x50c2e480f90ed2 0xd0c08a409f817a))))))))) (q (q (q (q (q (q (q (q (w 0x2d6447183a30346 0x153404f8115847a 0x2f3424f8b5d0c3a 0x2f43b381430b92) (w 0x65407c87690316 0x68e27a8cb6813f 0x232c157809f0ed6 0x654680409f8e32)) (q (w 0x50c26c83ee855f 0x1dd40ca80bd0ece 0x62c3b2809f055e 0x29e05480a6813f) (w 0x115c30d82ad0e31 0x2f63b38017013e 0x5c00fc01f0ee5 0x27c3b881b70ec6))) (q (q (w 0x2f605e81438eca 0xd420c5c217102d 0x14940c58adb1a3a 0x29dc29b875f0eda) (w 0x1d8c202891318de 0xd3c05e87750b62 0x37c4db801e817b 0x7e04f8771017a)) (q (w 0xe8a05ec5330415 0xb0c281849f05be 0x37e00b80f90ed2 0x50a07cc5bd0c41) (w 0x5c31040df81be 0x37c39b866c802f 0x50c00f84690286 0xbcc13784d0803f)))) (q (q (q (w 0xb341b187751116 0x115c08888a10afa 0x27c3b884f310be 0x37e2cd801f0ed6) (w 0x26542c284391921 0x13340a48565044a 0x27c3b884f309a6 0x7c445859b0ed6)) (q (w 0x10e459a834e8287 0x8620c5c01f0ed6 0x1dac1d884f307ae 0x62c04f8771003e) (w 0xbcc13781428317 0x13cc10c818b059a 0xec400f876b0ee2 0x5c17b4143813e))) (q (q (w 0x50c3ba828b08d2 0x1dc4279821901be 0xec400f876b013e 0xeac5ca86e2802f) (w 0x1c644ba87190212 0x174200bc0170ec6 0x7e2038479066e 0xada06fc2750c59)) (q (w 0x287c56883e90056 0x2bcc195867f0d36 0x18cc533847b08fe 0x1d9c117848a8287) (w 0x2a220c5c017013e 0xefa0cac4f715b2 0x1d8c030820b874e 0x27c3b88765036e))))) (q (q (q (q (w 0x1d8c1e2833f0c76 0x1dc40c58765036e 0xfca030c061013e 0x1c6410bc45d021a) (w 0x62c3b281b70ec6 0x1dd4030809f0ee2 0x866086818a80c3 0x86449382d713a9)) (q (w 0x164c0c584550e6e 0x18638c877500c2 0x10e45d982ad13f5 0x172413b861b102e) (w 0x62c00b875d069e 0x5e04f80610bde 0x9dc0a980eb0bed 0x90431e8be080c3))) (q (q (w 0x5bc4e981cd11a2 0x4c427d816902a2 0x27c00180ba813f 0x73446882410c62) (w 0xa644e987cf04ee 0x14ec1ba400384ee 0x16442e1860a813f 0xd62bb80348317)) (q (w 0x103205bc0b70321 0x18e44404219802a 0xab640b85f706c2 0x7fa157c10b0941) (w 0x1f1215bc1db044e 0x2b9a15ec7d5016a 0x301c11f42e18882 0xbc622882f085d3)))) (q (q (q (w 0x3344c085791451 0xbcc423823e85e7 0x8fa179c3a510ce 0x2e54195c0c100ca) (w 0x164c22f8926867f 0xd3e20e88708687 0xc021a8c1d11991 0x1f1a02ac055009a)) (q (w 0xe8e3eb8375836e 0xeae39181b70e41 0xc5e56681b7062d 0x1ef21f4c04d0435) (w 0x22021f7c7cd036e 0x14b43e643f399ea 0x102e36287c8880f 0x1f2a177c59b05dd))) (q (q (w 0xcec01342198432 0x14e2013ca93061e 0x127c11e84bd058a 0x23820a0c1410a02) (w 0x8f600b8253163e 0x206c25e81a71871 0x1c6c11e8109034f 0x1e2c3bd80a7080a)) (q (w 0x2f605e8206847b 0x2f419082bf11c5 0xd344b740bd893e 0x2f447081410a72) (w 0x187406a85fd047a 0x127c1f88bcd0b16 0xeba05ec77f0a02 0x58a0a0c1170842)))))) (q (q (q (q (q (w 0x49442c8b111106 0x140424f858b0e02 0x39a092cbcd0c2e 0x1adc29c834d0af6) (w 0x4940bd8b9f11c2 0x185c32f81170282 0x127c2c580bd08de 0x1cac4e18bcd0a02)) (q (w 0x255a05ec9f11386 0x39e05e83b113e2 0x20b426d897f040d 0x14040f2849f057e) (w 0x2f3405e86190efe 0x238205ec0e70ef6 0x1e6c05e40e78a72 0x36623180d8817b))) (q (q (w 0x1f8a0a0c619106d 0x113c0c5420781c6 0x1e2c005825e8317 0x232c05e878116de) (w 0x97e21385ec847b 0x232a162c28f0ef9 0xb1400480b516de 0x2f43c0823d0ef6)) (q (w 0x8f65b78016817b 0x2f664080bd134d 0x1c9a162c2550cfd 0x24391430f96de) (w 0x1474570433b8e42 0x92c46843af8492 0x2dbc3ea41cf839e 0x7040268be6881b)))) (q (q (q (w 0x2f410289970d0a 0x2b24440444f893e 0x24237854688bf 0x91407044778fae) (w 0x4940d38b9f01ce 0x162c2bd8b6f0fe2 0x45c00b80bd040a 0x127c5b787f081cf)) (q (w 0x1f9400b850501ce 0x2d45f4873308ee 0x39e1d887d70012 0x49605e8205051d) (w 0x121c30e40e781ce 0x4c435881ee848b 0x11de1d48017039a 0xb6c52f84110c39))) (q (q (w 0x2f042f08245060e 0xea423b81df0402 0xe441787f11822 0x39c3e38bbd0a0a) (w 0x2fa411e4477817a 0x1fc460885e1101a 0x1f1c5de8039105e 0x77c100423d81ce)) (q (w 0x1fc427d8cbe8917 0x5c23b8059105e 0x1f1c01c823d0916 0x18c36c423d81ce) (w 0x105c1df406380d2 0xe4c1d3861d00d3 0x14145de81c502d6 0x18720e2c0e70f8e))))) (q (q (q (q (w 0xc240b5839312fe 0x14140e2823f0582 0x8f407387c7177a 0x2de4064873282d7) (w 0xc1417182db047e 0xc1c3768244838b 0x714160823f05c6 0x1f1c282823d177a)) (q (w 0x16041df424581ce 0xae41ca836907e2 0xb0411f82e3060e 0x1f1c282823d038a) (w 0x5ac3f2824501ce 0x1aa409980e282d7 0xb8c183837702d6 0x14140e282c1047e))) (q (q (w 0x1f1c01c882f0fe2 0xfaa099c23d01ce 0xaaa0b5c487103e 0x2de40e2c581139e) (w 0x9162c58505077a 0xd041ca808d09b5 0xbe40b587e5048a 0x39c3e38bbd0eb6)) (q (w 0x18e11e813300c6 0x141417f82e319e5 0x18e031823d0266 0x4cc03182c108b5) (w 0x18e07387c7047a 0x19b2046c43b11d1 0x29c08040e788d2 0x5ae49283f28267)))) (q (q (q (w 0x7cc0bec04502f9 0x73413b8beb122a 0x8440be820e847b 0x2164227417d839a) (w 0x2f4102858b0e02 0x31a108c501093e 0x18a122c27704ea 0x2e7217cc0bd04ee)) (q (w 0x2dbc55a42ff8a9a 0x2d8c1038111091e 0xbfc241801708ba 0x162c30b818b179a) (w 0x2dfc414418b84de 0x39e07380ff001a 0x2e5407d85ad014d 0x2f4102849f0a02))) (q (q (w 0x17f408480e70b16 0x270c076865f0bfe 0x79c1298a050fb2 0x39e30982070bde) (w 0x39c17fcbe9002d 0x9bc17c818b177a 0x184c5de418b8016 0x5c3ec8b6f040e)) (q (w 0x39a17cc9a7045a 0xbe45e680ed0c02 0x17bc4d3822d002e 0x3b614b80e78016) (w 0x225401081c50181 0x1c9432a842d12d2 0x5c1258251122a 0x2432787b9119a))))))) (q (q (q (q (q (q (w 0x1f74102802f0b16 0x14142258249017a 0x23346058016838b 0x19b214bc0bd0b16) (w 0x10e429789270026 0x14ec0bd85fb11c2 0x265c270866905ca 0x3d414b87d9093e)) (q (w 0x5240a88c010f72 0x245440387250cf2 0x233400b824b04a2 0x162c0e287c90a0a) (w 0x18c3ee8205005e 0x3b41038293017a 0x39e0c5800b01ce 0x6400e826d0f4d))) (q (q (w 0x3b6211841f0026 0x269c1168b89002d 0x62c07386a9040e 0x1414466811481cf) (w 0xafc08ac49f0b16 0xe9c34140d581aa 0x24cc2558c6682a3 0x273c4f3418b8a3e)) (q (w 0x17f43008132838b 0x814417861d0bfe 0x2d7424f846f017a 0x14044668bbd01ce) (w 0x71441486890b16 0x233400b81cd04a6 0x127c2e480bd0b16 0x9b60738b5d0a02)))) (q (q (q (w 0x5c14bc2531735 0x39c2c58505119a 0x2edc136870905cb 0xb9617288f284db) (w 0xbc1498a5d14d9 0x4ca17cc1cd040a 0x17fc2fe860100a2 0xbb430e89970d0a)) (q (w 0x4545de88cd057e 0x127c2808b5d06d2 0x8142c5826d05ca 0x1724073846f017a) (w 0x4ce2028c26822b 0x8b400b8b6f0229 0x23ac4b24115934e 0x1604526861c84db))) (q (q (w 0x162c44b82df177a 0x39c23780bd040a 0x2ef208ac1150b92 0x17bc08a82e59272) (w 0xbb605e820513e2 0x4540f280d50579 0x45417682e50a02 0x1cec3d340d58bde)) (q (w 0x20b430e42e583b2 0x2f34227836d05ca 0x162c24f8b5d13e2 0x39c23780bd040a) (w 0x1eea172c505022a 0x1fbc00580090462 0x8c606a82e5022a 0xb94118828f0f95))))) (q (q (q (q (w 0x8c606a80bd040a 0xe9c03442e58506 0xb943e580090f76 0x1a611881150fde) (w 0xc8415f873b11c5 0x2edc0eb829885cb 0xf4c031827710da 0x2f410285bf014e)) (q (w 0xaf410881c7064e 0x127c28088cd05ca 0x35408a858b0462 0x27c4073806916ba) (w 0x1a605e820500d2 0x172a06ac42d0e45 0xc220e3c8570416 0x5cc0e382b9071e))) (q (q (w 0x141407381d700da 0x5cc131889482e7 0x234445e82490206 0x184c03180690946) (w 0x233400b81cd177a 0x5ce05e858b0a0a 0x153427181491219 0x54445b81d905b6)) (q (w 0x34c00b861d0e62 0x39c2378bbd02e6 0x5ce2828069022a 0x5cc08a81250579) (w 0x241db8704822b 0x1a4073828f0006 0x18c05e820502e6 0xa8c08a850503ca)))) (q (q (q (w 0x18c092833a80c7 0x18e17f811502e6 0x1a603e828d01f9 0x1a4326825b079d) (w 0x1c432640bd819a 0x15ca038c06901c2 0x27f418540e78032 0xc1207ec38d070e)) (q (w 0x27da08ac2e3139e 0x12dc4e241258026 0x10540734173877e 0x39a0e3c4250f0e) (w 0xd84426401d803a 0x6600c812481cf 0x72092c5430bb5 0x184c27385e907da))) (q (q (w 0x10bc00e41d98b7a 0x1184646420b8836 0x1c7c19985628423 0x46c0f481c68463) (w 0xcd431b411b8c2e 0x10da0f4c55f0ac6 0xc742468495022e 0x10846084263864e)) (q (w 0x148c09a8b68851f 0x1c0c233808e826b 0x9c406f408f803a 0x21ac00685ac81bf) (w 0xf042bb82d9119a 0x304c15f850700c6 0xb06160886a8573 0x8da0fec1fd002d)))))) (q (q (q (q (q (w 0x11ac40c423788d6 0xd64221847885cb 0xbfe1d28bc085db 0x25b2185c6170905) (w 0x43c5bf432184a6 0x77e0ef8016864f 0xe2a01bc0370635 0x98400b43338722)) (q (w 0x8b6116801684c3 0x5a0ffc1ff002d 0x8a400b42238446 0x80610080168453) (w 0x5a101c203002d 0x76c00b4227844e 0x9a60f3826883b7 0x5a0fbc1f7002d))) (q (q (w 0x4fc00b413b8276 0x8be0f3822e827f 0x5a132c265002d 0x7ec00b435990a6) (w 0x28e051801683f7 0x5a12dc25b002d 0x90c00b43619262 0xe2e4a080168487)) (q (w 0x5a1c8c821002d 0x28b400b439391ca 0xef64578016872b 0x2bfa1e0c635002d) (w 0x223400b43cf83ce 0xfae5e3801687a7 0x5a1f6c4b9002d 0x78400b43f193c2)))) (q (q (q (w 0xfce265801683c3 0x5a20ac64d002d 0x21bc00b441b8d72 0x10be3638016884b) (w 0x5a21bca27002d 0x2e8c00b443b8952 0xa1614280168887 0x5a173c2e7002d)) (q (w 0x23dc00b4095812a 0x116e6698016889f 0x2e6211cc239002d 0x2f5c00b447783ce) (w 0x7d60fa801688f3 0x5a0d9c1b3002d 0x7e400b417f82fe 0x5760ae801683f3))) (q (q (w 0x5a240c481002d 0x271400b40d381a6 0x29e0f380a6890f 0x5a0f3c2b7002d) (w 0xd400b42b787f2 0xfe62418016806b 0x5a05ec0bd002d 0x5cc00b407180e2)) (q (w 0x5e185801682e7 0xace15988a71895 0xc2e3e180630f79 0x1afc678866702d5) (w 0x13e440e85b10a3e 0x17dc073881682d7 0x10ac00e40e78b62 0x26c436d44198832))))) (q (q (q (q (w 0x184407c860c8907 0x243e640f98b22 0xe1c2cf448b8616 0xd6c5478880891f) (w 0x147c33285630362 0x25f454688808363 0x10521adc51f19e2 0xba2250c25b1332)) (q (w 0x93416242e9872a 0x1c4034825a858b 0x149c677847280d3 0x89c11140718a3e) (w 0xf5600583d48447 0x107420883dd0039 0x108c3814411910e 0x33411f441d8826))) (q (q (w 0x83c2b68a4e8847 0x2d600480b488e7 0x7fa252c0351921 0xe1c13144a98af2) (w 0xe1e0a9847284c7 0xe1c137851503d5 0x11ce1d5872e870f 0xae2255c12b02dd)) (q (w 0x1f52257c7b70e8a 0x103206ac25301aa 0x2aac44044b78c32 0x8b425483f88973) (w 0x1c8c12f87d48997 0x2ff412fc24904a6 0x2f22269cd030a3a 0x2cfc20644d990fa)))) (q (q (q (w 0x1f3425b84d30efa 0x12de3e987cb00c6 0x1f2c0318a1d0f99 0x134e1168b390fae) (w 0xadc11084eb1365 0x134c3be858f03b6 0x12dc1168b390fae 0x1f2c3e980630f9a)) (q (w 0x73446784d8896f 0x1df40a98cb5045a 0x134e03187cd1882 0x86c0f181110905) (w 0x163c611826f043e 0x14f45e5877d0456 0x185c3ea87d70b62 0x18c3e684d30c32))) (q (q (w 0x120e3e984b7172e 0x179c10586d30de9 0x1c8a25bc5bd0bca 0x8ac269c0c30212) (w 0x2f243e944d98fa6 0x18c3e68ce10f96 0x184c43e84d90efa 0x54c48a87d30fae)) (q (w 0x18c3e684d90efa 0x10343e544d98fa6 0xdcc49b44db89b2 0xdce202832104a6) (w 0x13643ea84e38a0e 0x1f4c26d84830f92 0x120e3e984db095e 0x1f4c241822d09a5)))))))) (q (q (q (q (q (q (w 0x12be0ef86a28907 0x134e0fe85851741 0x43c3e48b9b0e0d 0x134c12480c30222) (w 0x13662f1853889a7 0x77c36d80650189 0x92410181fd027e 0x40c06144db8536)) (q (w 0x8bc06244db89b6 0x13040d4803a89cf 0x14c27341a9827a 0x187c5a0861a80a7) (w 0x1fe42b68a5689df 0x1304094814d03de 0xb1a280c0150a72 0xc0c13c83370792))) (q (q (w 0x231c2b089af0ada 0x1f3429e84cd0526 0x1f8a1e4c4a30a02 0x23bc12987790842) (w 0xfec1e480d5002a 0xe400a829c81ab 0x3561d880d50fae 0x35c08080cf0869)) (q (w 0x2024611826f176a 0x1fdc4058813063a 0xe9c1cb84ef01aa 0xdbc18e82cd09d6) (w 0x16040d48053181a 0xdb416e836b0552 0xc0418485070a06 0xe9460982d9057e)))) (q (q (q (w 0x802029c00b0afa 0x14c09f82e709b2 0xb741548c0d0352 0xc042c08585063a) (w 0xafc609800b05b2 0x1ca40ee871a80a7 0x10ac1a684c10252 0x16042bb817f181a)) (q (w 0xbac02a83a70032 0xc2428183a500a6 0x2c16c82bf0602 0xa5411240d59826) (w 0x3140818779045e 0x15dc21584290182 0xbac02a85070b0a 0xc041848503074a))) (q (q (w 0x35400582d9057e 0x304c1d380530032 0xd0421a4053981a 0x4e1b2801280ab) (w 0x3f416c889300a9 0x304c1d3800b00a6 0x20b40094055981a 0x4e2c08305079e)) (q (w 0x1c8a06ac8570789 0x20545cd40d7802a 0x35c3f0870f0afa 0x4061e2842d074a) (w 0x4020bfc2a50fed 0x141c06a83891786 0xafc02a801309d6 0x14c07e837705b2))))) (q (q (q (q (w 0x4e60983a70016 0x7e40bf84c91015 0x181c152880a80ab 0x1fdc1bb80550c42) (w 0x1f6c32887e480ab 0x11fc682817881ab 0x3561fd837701aa 0x89c29e80610ef9)) (q (w 0x35426987cd0fae 0x102c5bd870681ab 0x18441378621002a 0x140c02a80d50c0e) (w 0xd941b3830509d6 0xae400c83690712 0x3f40098c0d0682 0xe9c1d282d900a6))) (q (q (w 0x2c2bb857d0b02 0x4e5d08c13057e 0x661d483a70031 0x327200fc01f0695) (w 0x14e314847d0302 0x80202ac3890039 0x3245bc40d58276 0x3f655684b88193)) (q (w 0x4062cd82270145 0x12320bcc421077d 0x163c15b417f891e 0x163430c8bc88353) (w 0x6962c481a483f3 0x134214ac279182d 0x11441e429d8b36 0x22ec05a42a991f6)))) (q (q (q (w 0xae62838478856f 0xaca15fc4050d4d 0x22c14d42b3815e 0xb9e16f88a085bb) (w 0x3b2175c4550a31 0x18c0bb40ed8826 0x92c32a41778f3a 0x179c52085e88603)) (q (w 0x9f40d788fa860b 0x26bc13c8c76835f 0x14f46118b351a36 0x21213ec5b11246) (w 0x5244d643098a7a 0x3d402484cc863b 0x25b433c856505ea 0x1261298a770baa))) (q (q (w 0x1f5a17ac2771711 0x1df21a0c7c70012 0x1c1a1a5c77b036e 0x29621a6c7050012) (w 0x2b04134436585aa 0x5ec0c281d9003a 0x131c3048b630a36 0x184c2c485bd00c6)) (q (w 0x7662ce8482830b 0x9a626d82270ef9 0xbb600382ed0739 0x1e021b5c441102d) (w 0x263c571436d8026 0x47c37585710b62 0x4c40e686790cfe 0x9b6098826c86df)))))) (q (q (q (q (q (w 0xb1a108c4670421 0x56c0b74337866e 0xe262928b2e82b7 0xaa404ec0290139) (w 0x89c5be4397907a 0xfa41c58280873b 0x75c39243a783b6 0xc425483f1085e)) (q (w 0x89c08180bf00ce 0x1bba1e2c39d0016 0x2fc01a83a712e6 0x230a1e4c00b044e) (w 0xf2439243cf844e 0xe761ce8103078a 0x40c05f806d03ad 0x1bca1e4c227073a))) (q (q (w 0xf241e783a712e6 0xe7408280bf006a 0xf1400582270206 0x1c8c00a83aa806b) (w 0x244c2ad8b6a873b 0x124c19783fb0522 0x255a197c10306ee 0xad21d3c77d002a)) (q (w 0x101c24542b5816a 0x84622b8210878b 0x2bd2167c4ed059d 0x19c03743c988ca) (w 0xf3e0318bf080cf 0x31a209c92f0169 0x18c04a40c78a1e 0x10a6129844e812b)))) (q (q (q (w 0x912215c29f0a95 0x6c05e42458a1e 0x2f603180f88037 0x1c207cc5450249) (w 0x42c03440718a1a 0x49608584a080d3 0x462216c00b096d 0x14841184119825e)) (q (w 0xab628682ac8463 0x1d2a217c1290401 0x284311443584a6 0x76c11381fc889f) (w 0x59c2b7869c88cb 0x13741eb416783de 0x2f223fc5990c22 0x1fca245c28d0a9e))) (q (q (w 0xb02246c7fd00c6 0x11c536400d801a 0x592023c21311f6 0x32843eb407b80f6) (w 0x2c0411f42138faa 0x127c0dd8369038a 0xb7c2cb8aa70a06 0x71627e84348377)) (q (w 0xa6c08184690629 0x222414481648583 0x8fc5fc81e3068a 0xa26062806b00ca) (w 0x11da18ac3ad12e5 0x1dc30343458b3a 0x1de2c48469079e 0x21821b4c86702c9))))) (q (q (q (q (w 0x17642d985250d5e 0x8721e7c2530baa 0x2d141c8825702ca 0x165411381db08ca) (w 0xe462348362843b 0x2a5c53c44358206 0x7ac527853b0ada 0x52465841eb82a6)) (q (w 0x14f410483f50872 0x124e5fc81ba87eb 0x8a41fa44a18fb6 0x5920d4c1a909d6) (w 0x78c110821f037a 0x18c032806b0dde 0x8fa0dec22b0b1e 0x3fc06680cf0102))) (q (q (w 0xcd462c408181f6 0x6f40d1877e819f 0x18c3ed80c500b2 0x54c48a822c818b) (w 0x1f6c062822b0efe 0x2bc36f41a380c6 0xe6449488ab0e1a 0x4c0f287b90fc6)) (q (w 0x7343ee87970a0e 0x8ac3bf8153045a 0x1f9403187db018a 0x184c4d241bd8346) (w 0x1f645b787e30b7a 0x1dfc0d187e5037a 0x1f6c062822b045a 0x1e5c13e40c580c6)))) (q (q (w 0xf1c20587e30fba 0x1f8427980c50fc2 0x1d1c0fa41a3818a 0x6f60d187db0b32) (w 0x4f40db827f0f71 0x10e4330413d8a3a 0x247c392844b01b6 0x4c3dc83990802)) (q (w 0xcf42f78747027a 0x16c412985d512ca 0x102c3f181bd014a 0x127c06287e1078e) (w 0x52c1a30fb6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,64682217277294277523071029),(2,66527433515093),(3,67),(4,16979255381),(5,163),(6,8560325195777566638213),(7,127008694263955),(8,50583239294995),(9,1876181),(10,139102516093015),(11,1148554810687758388),(12,117112150016204),(13,77077212075463598836686900),(14,14631420108),(15,2576175541549400078894363407040573),(17,6979493893),(19,802221719300356454291347898377),(23,1491011),(25,1040435979809603719),(26,12281348129),(27,262472305868936625203332784144),(28,139649050722388),(30,140203236384913),(35,17613711158656704455845517227779571716),(36,170159462495604214973422593927070188159020),(37,391858251249393671),(39,127557309071495),(41,170158797699022539169002473085546618994692),(42,119860794851473),(43,47832446869511),(48,69826371182647),(49,2040039),(51,882795697455374469),(52,77077212084470798561189940),(55,7231862353554427674757),(56,37782953514402599168942084),(58,614084758006532751171349880952),(59,1153061709118644439),(60,69825901322327),(61,1035923583015198863),(64,67102393526068135914086532),(65,1076487318427582624),(66,4685968447862754230310),(67,76775939693605443160678453),(70,53332421566486),(71,981902929958289553),(73,896276805966422114),(74,1144041306998693940),(75,14647106643980540108804),(78,378322711207911430),(79,1040453573605990511),(81,135252279746612),(82,567044244590912629974997139543),(83,619044376919488645341228785717),(84,117661972979867),(88,1576329145255452749),(90,8322211925),(91,28412966872745219692077060),(92,140200551743650),(93,10256777048639016419346),(94,9408911461311812714686),(98,136904230830167),(99,38085258954455229361668140),(100,117111814070405),(101,17046683664),(103,2555846082366163945044986089291842),(105,16912449588),(106,1031427680707649588),(107,1139528367764373625),(108,1148538314254712989),(111,1751958533391704108),(113,138555177050236),(115,2576175536713659888931101622157374),(117,69827243204646),(118,139103322218702),(119,8228184702363708260488),(121,70126220505421030774784055),(122,14647097636781151133702),(124,38388006958742391747002426),(126,172884214057987323003512596798382260191264),(128,14429904948),(137,123709958094993),(138,9076843046387410567303),(140,262469584605147276133123006482),(141,1148554809277939869),(142,1153045214430617760),(143,218259904036963),(144,68726725288027),(145,123709353918621),(146,77077138351540448231825460),(147,1013431975707672733),(153,563009333559468085),(154,56631627259949),(155,1761487),(156,9408979001010155683997),(157,125905692565556),(159,125905155432500),(160,1139547610023682263),(161,20771337617174625293972385281488642080),(162,125355869642884),(163,8523710567),(166,563000534983155748),(168,14698586269),(171,140202431127709),(172,468430991934283783),(173,10847153945781180153892),(174,127008962437172),(176,140204712927451),(177,100067236438150),(178,126455515504774),(179,257522056758416179545309093924),(181,314474553374939049915341881397),(184,1819524075560017952),(185,990909028358987828),(186,932341890627543176),(187,981897982155620454),(188,123709354033309),(190,3173222820734921252885),(191,1153045214564942042),(192,563003284902903825),(193,1148536116372553888),(194,9408979025202163204149),(195,32040297805993102333558828),(196,69826236964965),(197,959335447086800956),(198,102266259734690),(200,3468379745205874638852),(201,572025875844210733),(202,8191322712474034954295),(206,1148522370866495654),(209,1008876142432354391),(210,140204444524769),(211,70126147164342885387837594),(212,9187446923241078972468),(215,572024226576769071),(216,2535563675180585261255187472269356),(217,8560320698772660527156),(218,5152286701149666038394332562653319),(219,8120885333),(221,1144041314314805394),(222,8264965573579119452212),(225,8191178622027722629265),(226,959335448227651637),(227,123709890871453),(231,6778478645),(234,17614218290707897049534109230584750124),(235,85771571437601),(236,16711860310),(237,12282388532),(238,6912663588),(239,12013690932),(240,125906363392052),(243,12282265652),(244,267426484357400283168719192108),(245,631424986090592554350415495223),(246,1157563659411448032),(251,101716839407668),(252,1139547610292166871),(253,846777897297674292),(254,103366442500148),(255,101167016476724),(256,103366039732276),(257,103366442385460),(259,138555176222816),(260,6789226047682892324958),(261,139103053660317),(264,122609976574048),(265,9372081014205542219836),(267,1148541614333493405),(268,1139536064412590180),(269,104465954168998),(270,9408974511154088083508),(273,135252682399796),(275,12416639028),(276,136901614297140),(278,16711622708),(279,136351858475061),(280,57181383270453),(281,1819512527802261548),(282,932333093527847048),(283,9408965512752537256096),(284,1139536064345776180),(285,1139547059529613432),(286,4685860351023115575332),(287,9798992004),(288,1819512527668027438),(289,17114259508),(290,33551454981412405790564396),(291,7637731257222756966536),(299,138551150108828),(300,1044961022799651021),(301,851275997957562420),(302,2576175538225186161389504677208130),(303,77379960331966627763953717),(304,103915459944500),(305,9445867996555345821903),(306,139100905775156),(308,1031441968183820340),(309,16912310364),(310,563009334029361205),(318,38388006936221645703667778),(320,105015642783906),(321,16711901399),(322,76472860044287357119135796),(324,140202162454711),(327,123709353599123),(330,8523595823),(331,68725986730001),(334,67103315944348156200550503),(336,2109620692289712716714784967737380),(337,1286289),(338,69825968529488),(339,968378385771675814),(340,34088551882759),(341,950348591616016516),(342,21104030036376312076124459336202666028),(343,112710479126663),(344,123709823770784),(345,55531041890309),(346,68177841807427),(347,572010484829167671),(348,136904567349300),(350,138552828133500),(351,572025878931578965),(352,1153061706769203260),(354,1842040974185308206),(355,37480722248663321169739820),(357,140202833797267),(359,56631627538511),(361,991339),(362,1468220762757849094),(363,557140121105158535093331165341),(364,116009349562505),(366,44534247596041),(368,4686035998007800537120),(370,1148531717184946321),(371,15503990999),(372,1013428124195520564),(373,1148557008301686999),(374,172884213733446484913073925241146419109932),(375,1139528917520408738),(376,1126023616599310493),(377,122060220833949),(378,69827377422389),(379,9445881505704490549431),(380,262469584678934252427826839556),(381,7315234848),(382,262474118076966323544475885574),(383,14430150861),(384,2150098844510410864820870409502724),(385,69827109421159),(386,9445872513899270996140),(388,572014334193418278),(389,116556286443604),(390,140200014921894),(391,125354795573301),(392,1148555359906676919),(394,118209782194323),(395,8043744303019680432249),(396,436900846203306001),(397,15053020595190753755202),(398,91817744588901),(399,56631627194406),(400,68725651185684),(401,1148557008503054549),(402,932334193106534532),(403,1187973),(404,98531291680774605576454166),(405,10738614404),(406,468430992672546863),(407,77379554490038381133307937),(409,8302016734450324480084),(411,37480722248666069948809260),(412,66527366144008),(413,139102583947420),(415,1310866),(416,1144053407936053374),(417,17114554583),(418,100066296537141),(421,963886880704634934),(422,1139528367697166352),(423,15101239501),(424,549493036447866899),(425,1139536613564719249),(427,77380587539282836839481501),(428,9408979012007419551796),(429,20771337627079354275789099880530952236),(430,1819512527265300512),(431,9445872513899271258321),(432,136901479923764),(433,9408965503957450809504),(434,98532140235513292693028870),(436,1035949974515728551),(437,572025878663061566),(438,117110202990646),(439,11419163622717615130900173721789359453466150666277),(440,68723168157732),(441,8560320643241886785589),(442,1144030862041358423),(447,436899746557460497),(451,77380661294670157846200375),(452,4686036001857164935245),(453,101167016550452),(456,9408965503956981047456),(457,1139514621251829812),(458,118208037281844),(459,3099332257800228478997),(462,139102583488633),(464,544994935452770372),(465,1144031967324389497),(467,1139528365683712054),(469,117661972529273),(471,1148557009911390269),(473,123709958095056),(474,927853683961716870),(475,69825498374161),(476,12349071415),(478,9445872513899069415476),(480,115459056885812),(481,4685968447862754435127),(482,1139537163924963430),(484,140203236450511),(485,69827377823823),(487,309517049750117083018978304044),(488,2474706541639984282934696663859250),(489,1153060607525888052),(490,968354193227153462),(491,14899929286),(494,15101255887),(495,876598),(497,68725852823612),(498,963850594338021462),(499,16711606429),(500,855785096552194183),(501,136904768258100),(502,1153060607123234868),(503,1035945576267456614),(504,135252212572212),(505,139100503121972),(506,7932928714640380985447),(507,76776087812551869449257115),(508,140754200477748),(515,1139537163924217958),(517,1139533865389334624),(518,1135024760620236853),(519,1139537164662710374),(520,15101255893),(521,67076048461901),(522,9408623198495906701364),(524,121510330744989),(525,85770363125812),(526,9335065932723656384674),(529,86322065752196),(530,135802304004148),(532,101167016157245),(533,32039855012066195602448388),(534,9445881522749001531549),(535,103366038814757),(537,8265145769249046364316),(538,9408965503956981047329),(539,9335097462319832473652),(541,5192928282917045557585681981571124),(545,1044961022799028276),(547,81073589989720068),(549,1319008),(550,122060489080989),(551,378347999841009668),(553,140202430939293),(557,127006345191476),(559,20771337592412197324946041076980236332),(562,12617965620),(566,136903426236500),(568,8389042221),(569,136353804877980),(571,136351656968245),(572,136904768675892),(575,631424986422665533903313756327),(576,968375087236694068),(577,14362280022),(578,68726389776452),(579,116010826104884),(580,56628540252182),(581,1148544913606688943),(582,8053940326),(583,15101280465),(585,139653480751319),(590,57177154969607),(592,9371977436918851616864),(594,122060220588084),(595,468430992873742368),(596,135802035404852),(597,57178161782792),(598,140204444524728),(599,117108525654068),(601,563007134804508708),(602,1139536064413335652),(613,140754199806004),(618,16510574807),(619,14942173484365392265222),(621,1031441974760751156),(623,127008962699430),(625,9187509941748011540533),(627,136351656771637),(628,66527366406229),(645,6980100175),(648,1153045214564933789),(651,1318928),(660,1044962122311065735),(661,9335043388883439165585),(662,1139537157682937943),(667,563017030140862524),(668,138554371571884),(681,234199826416320516),(686,139102516428957),(720,21104030009140724628202379155176013868),(723,1148557009912398008),(731,1013430323420225680),(733,66527231787044),(736,38085258972461381534007340),(739,8707908163813707669608),(743,6510329873),(749,37782953658532082238308398),(750,57177154854917),(751,32946955232168386186657838),(760,55528894382125),(769,7674633752568625463432),(787,1769950938648330244),(791,1823994134176776196),(793,3691372576),(795,33551491928950896100589612),(796,69827176153135),(798,3318025),(799,3350793),(801,12348817417),(803,3318037),(804,1819524076835520565),(807,47832917008403),(810,262463237744594294381683556356),(812,32040076255883895471611920),(814,3318049),(815,9482761497894420971616),(818,8389509221),(819,69826236973103),(823,3252519),(827,9150598491985956544632),(828,1783483730447679532),(829,1117016417612955768),(830,1819512527466643500),(831,1842030525603495980),(832,14352044320389790793794),(835,15101288661),(837,37480611392548597437677612),(838,1008875592206434356),(839,8389492795),(840,139104932864213),(841,38085074311363111413989420),(842,56631627259942),(843,140204712927415),(845,3252549),(848,1148554259388268664),(851,69827377799260),(853,3318087),(855,14942340130748496445506),(857,14610298737421724516418),(858,224307217989731),(859,16913375373),(862,138554371514540),(863,572024230133956687),(865,16912310325),(868,1116972980930379896),(869,69218862224589580804358277),(870,3318111),(871,563005484933021749),(877,963850593599782998),(879,17614360195764021198591594200123359236),(880,13429788191944442880044),(890,1139514621251829917),(891,4612176960270029594628),(893,11073814566),(897,981902929958592674),(905,4464580496829645774864),(922,74960190042182734035484774),(924,9076694405056833142919),(932,125909182619853),(940,21103644623549703349952269727102763047),(944,1139534415078375558),(955,11208032264),(956,138548934582325),(962,1153045214095073440),(968,2150098844208105591415719610859524),(970,262463237818372264577114210310),(972,139102516387987),(973,16711983287),(975,1148557009039925461),(979,9335034403677772824780),(982,7248609359),(985,9076870067984168173734),(986,32989040254996),(1000,75264081699521383719772214),(1007,87967910371381),(1013,14294949957),(1025,8523317295),(1027,69822679785519),(1031,138001461469350),(1032,1035927977974374454),(1035,69827377741886),(1044,131401304367238),(1045,69827377741879),(1046,1139538264443338957),(1047,127008962683044),(1048,67624126308374),(1049,69825297047574),(1052,16846127317),(1053,69825498570814),(1055,2576175536713622981926657091674158),(1058,846764701413171340),(1059,14295908485),(1063,1148557008301424797),(1064,1843336),(1066,66527836299344),(1067,139103053717710),(1070,15503909074),(1073,120960574963917),(1074,9335169523762027266236),(1075,14899929223),(1076,69827176415287),(1078,104464141992078),(1082,30240126828564),(1087,17114521798),(1088,262470492037476332793191841836),(1091,14765711573),(1095,468429893161099269),(1096,17114521810),(1097,1286280),(1102,125909182636167),(1103,15100780680),(1104,15101255878),(1105,69825498669118),(1106,60480119349293),(1109,68723033915437),(1110,140754602959056),(1113,1013431975707648145),(1115,14295867549),(1117,572025878663061559),(1118,8523276320),(1119,990912327162527901),(1120,8389042208),(1121,12349341841),(1123,69827377725500),(1124,1121512867863625780),(1125,136901613240372),(1128,55529364168754),(1129,32989040255012),(1132,9224322400842373619866),(1134,572013784035156023),(1142,1013422079700615325),(1144,139102919516317),(1148,4058752127206357917734),(1150,51682885427219),(1153,9408947487359716966578),(1157,57181383073830),(1158,6778429478),(1161,69827377856604),(1165,1026920778988101686),(1166,12349218951),(1167,572025877991931983),(1169,8389607469),(1172,68723168157716),(1173,68727664844892),(1179,563003285440069692),(1181,140754468642973),(1182,1148538865957093533),(1185,8117414157133615865989),(1189,572008833883758630),(1190,138003138732094),(1191,15637995704),(1194,108308070047826),(1195,1139528367697477686),(1196,1507473),(1198,30240126844950),(1202,68727664902197),(1203,1507485),(1204,990895282853224595),(1208,115460667580563),(1210,117110270566547),(1212,936835043887792261),(1217,6510313489),(1218,16711606432),(1219,68725986992145),(1220,113260906021007),(1221,1013430876867526816),(1222,1026920778719633462),(1224,120960574570656),(1225,15905701992),(1226,69827176489054),(1230,136905774383158),(1233,136905708314808),(1234,77380587633794102684213301),(1237,544992186539229222),(1239,8523726907),(1245,1153045214095081632),(1246,12349341829),(1252,990895284665188509),(1254,1035944471051493460),(1258,140202833797318),(1262,9445881521099733065791),(1268,140202833797330),(1269,101167351193639),(1273,8117414159882596360325),(1283,69825297080375),(1285,4612172464368527310884),(1289,9445881522749001416894),(1290,262463237855265752722788368388),(1293,981897982156251301),(1294,69825901404215),(1295,15053020599039849799746),(1304,307042076661112988414421516332),(1306,16644866153),(1307,572010485097603104),(1309,68725584339004),(1313,60480119644177),(1316,999903581619495047),(1320,468430992873930807),(1321,563007134804648013),(1325,31435797989182994966487072),(1326,47832447205383),(1328,8523210784),(1329,121501739794452),(1332,118210855927910),(1333,138553766772803),(1335,69827377799228),(1336,8389484636),(1338,14430101702),(1339,8389361723),(1340,9408965508355497582782),(1341,68725986992195),(1344,127008492937429),(1348,572014334193483831),(1349,136349240860792),(1353,544994935452770340),(1361,8523595835),(1362,136901546967142),(1363,130857387729111),(1372,1548320),(1375,69825901027381),(1380,68725181653069),(1383,118211594346631),(1387,56631627472951),(1389,122408425186410819356295234),(1391,1004420928631717972),(1394,68726456885328),(1398,14430150789),(1401,8388976672),(1402,15503966423),(1403,135254360342735),(1409,57181517307940),(1410,76473265944723366846775390),(1412,10738270246),(1414,170161456337575601869779096912309474443270),(1417,1013430876397371487),(1419,56628540227631),(1424,140202431144134),(1426,42374132388109497791028127430919815206),(1434,69827377815646),(1435,1139547611433017528),(1437,68726859563109),(1443,59380608016401),(1449,9335178527112722612397),(1450,1116979029653659768),(1460,59380540940324),(1461,69827377872958),(1463,8389435445),(1465,549493036112338997),(1468,14765695109),(1469,6510067729),(1470,1843384),(1472,1148545463832297679),(1474,3689691126247949647876),(1476,8389115957),(1477,8781695141206178537647),(1478,17114521813),(1480,15101001885),(1482,1310853),(1485,6510051345),(1497,8523317303),(1498,17181712591),(1499,145),(1500,139102651064525),(1506,140204444549345),(1508,140754200477925),(1509,69827176546359),(1516,130307430326444),(1517,69825901346871),(1520,9740317738225044078596),(1525,69822679785494),(1529,69827176489015),(1530,69827377815607),(1531,126454374121488),(1532,15503909011),(1534,55529364185141),(1535,1139548151658323985),(1536,139102651064477),(1537,14430101639),(1538,1310855),(1541,55529028624404),(1552,138554371571901),(1553,69827377815614),(1556,68723033915428),(1558,1130538761300140230),(1561,572025879535558743),(1562,12818817077),(1565,17114652887),(1566,8560320698774472654984),(1568,17181909175),(1571,77380587534779238151618717),(1574,9408979023553500029150),(1581,8389484597),(1583,47832447107091),(1587,563007134804443172),(1591,68727664771117),(1595,2576128491667288936085707345477676),(1608,122060220809399),(1609,122060220588179),(1616,69827377856572),(1619,56629010030645),(1623,136904567349432),(1626,140754200338616),(1628,572025879065796695),(1639,8191336257911895941255),(1644,77078245480481431733387424),(1646,572014334193623095),(1648,56631627276341),(1656,68726725238869),(1659,1004372540053184550),(1661,68726725247027),(1665,59380540940341),(1672,8389115949),(1676,20771662150583261997584844121507905596),(1678,1819524075560099884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753178 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36e06281b70fc1 0x1ee41d483f70155 0x127c052823f01b6 0x9bc01985990bde) (w 0x68c3ed81bd1712 0x1f841e3840b0fc6 0x140b340a5818a 0x259419e84fd0262)) (q (w 0x2ae2d882530baa 0x1ad40db83510165 0x347433f812f0c8e 0x72c4558c2903e2) (w 0x200c05587d9014a 0x6f41298b8904e6 0x102c3f185b10fba 0x68c1e380c50fc2))) (q (q (w 0x93c3278b0c814b 0x7342d88a0704f6 0x36e00987b88157 0xfec392844b1391) (w 0x200c2e8818d0492 0x19fc0d982ad0356 0xf4418d81cb03a6 0x9dc4348d11088a)) (q (w 0x128c3ee87470f2e 0x104c0d187db093e 0x247c00284eb0b62 0x2943bf80db0732) (w 0x3143f0840b0fc6 0x2ac0c3413d878e 0x64c0d7804b16e6 0x36c1cc891f027a)))) (q (q (q (w 0x16c43ee87970946 0x1f8c052877f0346 0x3143f083c70816 0x2f2c27c825c8097) (w 0x1dfc02587d910d2 0x1f743cb85b1014a 0x1f841e3840b0fc6 0x72c100404b818a)) (q (w 0x1f62052c14b041e 0x4a409d814b0b76 0x1d1c13a80a5082a 0x1f840d5804b0fca) (w 0x11943bf8725018a 0x29412d8724814b 0xa4a052c1ab0e8e 0x1406d40ab84ea))) (q (q (w 0x1f6406287e109fe 0x36c27e890a81b7 0x2941298293035a 0x1f841e3840b0fc6) (w 0xac43a40a5818a 0x12c346402b805a 0x76c214829a827b 0x19620c3c035044e)) (q (w 0x135c5494193849a 0x1eb406381590742 0xa4433e864f0abe 0x147c27c868f04aa) (w 0x140c587b88347 0x102c3f180db09f2 0x6ae06287e1078e 0x15fc33289dd0531))))) (q (q (q (q (w 0x282a0d7c2010af2 0x6bc09484b30fd6 0x6ac12482530346 0x12c3f287dd0f2e) (w 0x143dc8621014a 0x1f8c06d851f09f2 0x3143f083c70816 0x1f8c06d8b6f027a)) (q (w 0x3143f083c70816 0x2960a988f88097 0x316175841d13a9 0x1f403d40db8016) (w 0x4f602587c880f7 0x6ae3bd80050ef9 0x6be234828b05ed 0xa4430585af0a6d))) (q (q (w 0xa8c37f41b384de 0x103c39441bd8e36 0x78e16884cc83a7 0x12602485250c6d) (w 0x79609b83430039 0x11da0fac11708ed 0x14ec521421f8212 0x2b7c08583110e0a)) (q (w 0x18840d742218bde 0x58424788ac84bb 0xb9400e41618c2a 0x50a13dc10f08a6) (w 0x17241358205005e 0x12920a1c40514ee 0x117c2b1426b88aa 0xef213fccf10f5a)))) (q (q (q (w 0x20440d542ad8b7a 0x1f6c27487c885a3 0x2e1429f81e285d7 0x175429286f70aca) (w 0x101449b8a3b0bb2 0xbde16f89d483c7 0x2cc1cb80df0c81 0xbec12243118052)) (q (w 0x290c23e850b04e2 0x4141c18b7b168e 0xd0e08483908637 0x28c21cbc21f0e35) (w 0xde434981e9094e 0x11f4128824b07fa 0x172414d829908f6 0xde627f800707be))) (q (q (w 0x11a453c853b0539 0x13fc1cb85bd0516 0xd0c394429d8b3a 0x16f42ce8397053a) (w 0x2440dc852a853b 0x1b41c7807301de 0xcc41bc81050e0e 0x8dc21c801d0416)) (q (w 0x17bc084845319b2 0x165414587230016 0x242de87cd05a2 0x3be004829d0f92) (w 0x167431081af072d 0x1f341968692853b 0x16d427f81b71712 0x175409585130aca)))))) (q (q (q (q (q (w 0xaf42028253029a 0x53607785ef053a 0x5343bf81af05d5 0x3be2ce80ef0c42) (w 0x1b741fe86e103d1 0x37c33c80f50022 0x4ac097803f008e 0x77419c81eb04e2)) (q (w 0x338458b8ca70912 0x81401781cd02a6 0x11e27f85bd0b92 0x11a4023821f0e51) (w 0x3bc16982050b3a 0x2ffc31e805e808f 0x4ac097803f0466 0x329c24481dd0672))) (q (q (w 0xb4c27f8047078a 0x3362023c0ef0b7a 0x164c13784690212 0x1f6c2058725194e) (w 0x11e07785bd008e 0x9bc1668c2d0c15 0x17e2c98ca7070e 0x94c5c481b30535)) (q (w 0x164c234805f0ff2 0x1674023862101de 0x29dc024414d89fe 0x22ac51d8133162e) (w 0xaf43e6840504a6 0x73427f81b7029a 0x3bc1698205005e 0x190c19c4047808e)))) (q (q (q (w 0x81411780470fb6 0x2622023c59d01de 0x60c07f880f00f6 0xb340f540498722) (w 0x164c1ec83d70afa 0x46056801080f7 0x1e2c088828b0091 0x12602380db08aa)) (q (w 0x18440ce81c102c9 0x161461a80ef8e72 0x4ce4ea8c910afa 0x164c099859d072d) (w 0x1ec024804708aa 0x12627b804708aa 0x2e24099c1d30ff1 0x15f42c280ef04de))) (q (q (w 0x11542c989d51922 0x8bc5c88728829b 0x11c024859d029a 0xa4c28e825e8093) (w 0x284c29d826f0abe 0x5920a6c615189a 0x3fc6678183837e 0xd8c06c85c5101e)) (q (w 0x117414d810304de 0xaf41298b890756 0xb4402480470d2e 0x213c15e419d8092) (w 0x1b7c3c889290492 0xeac01f80250256 0x122458b833903ba 0x1f3c0ce81cd02a6))))) (q (q (q (q (w 0x6dc02483ef0f26 0x1614077403f808e 0x157c28e8864808f 0x1262ce80bd0a76) (w 0x82a095c20b0a55 0x12605e80490a9a 0x3d43c840bd8516 0x67657a803e81eb)) (q (w 0x24342f880ad0601 0x1c6058bfd0566 0x11a40ce41af839a 0x93c2da8536833b) (w 0x74e23f82a68383 0x20b2127c49d12b9 0x1f2a12fc49f0a06 0x8dc00e825f0fbe))) (q (q (w 0xfc2c8828b08a6 0x13fc19d81090b7a 0x63211bc19d036e 0x2d4c49e80b911b2) (w 0xf412f820b003a 0xd34005848b0dea 0x16f43e484ff17fe 0x118c12f801c831b)) (q (w 0x127c053818d08d6 0x8dc1d381af0f96 0xfc2c885bd0676 0x29e0db819d0f9e) (w 0x2dbc3e5850306e5 0x1f2401f80a7057a 0x532053c1b7033a 0x6dc27f859108ba)))) (q (q (q (w 0x49c5c08316829b 0x127c1d5844d0a06 0xfc0a6840d0f96 0xa2c053811108ba) (w 0x3d20c6c19d036e 0x9d432a8679049e 0x2bc238829304e2 0x6341a587b5015a)) (q (w 0xfc0a682bd04a6 0x29c3e7879309fe 0x106a01fc19d036e 0x1dfc5ff86ff0546) (w 0xfc06985bd0bde 0xc9c38540a789fe 0x219c03d83ad0556 0x2c5ff84691122))) (q (q (w 0x90c05380d30b7a 0x1ea07ac03f09fe 0x3d43ed814d88d2 0xfc27f8243014e) (w 0xf400e40a79876 0x6b4217816881eb 0x16bc49581430d26 0x9bc21c860b0afe)) (q (w 0xa6c14c847b0492 0x29c42c985ef15e6 0x50e20284ff14ee 0x940c6c07104fd) (w 0x2940ee83390a82 0x1ca2052c4ff1a22 0x29ec0de80a517ee 0x4142028a7714e2))))))) (q (q (q (q (q (q (w 0x50c2c980350366 0x29c2e4859d0c42 0x50e61d8469007e 0x18cc12a824d0319) (w 0x2920c6c4ff0536 0x7a2052c293049a 0x1c40c78b250802 0xa4413882750582)) (q (w 0x940c680a504de 0x1dfc0a981dd0672 0x164c2ce86210486 0x13fc3ee87970b92) (w 0x6760c681dc831f 0x1f6a0d7c9f30401 0x50c053803f031e 0xcfa053c46915ea))) (q (q (w 0x29e05382cb0222 0x35203dc45500f5 0x185415640d584c2 0x27542be80ee8287) (w 0x3be22a859313d2 0x1df20c7c1270039 0x29c01f81b70486 0x83c137827a8367)) (q (w 0x2ffc10087070396 0x4242de82650272 0x9d403885d883d3 0x6340528a770522) (w 0x77419c8025080a 0x54c0f48722831b 0x1f2427f81dd0252 0xfc0c682bd036e)))) (q (q (q (w 0x29c3e487cf0f26 0x29c3e681b3036e 0x22fc00e418d836e 0x2ffc383803d0416) (w 0x6342de82650272 0x1f2427f8109007e 0x1c1a09cc0a7036e 0xaf42028983176e)) (q (w 0x6dc05387c90272 0x4e40db87228273 0x77c06a4139814e 0xb8c20a823f031b) (w 0x164427084e50a9e 0x7a624f85030886 0x77419c80250339 0x7a428185c6833b))) (q (q (w 0x1f2c0ce87cd093e 0x93413f851d0a3e 0x2c319829b04aa 0x6cc0db87cf0f26) (w 0x4e40a182bd09fe 0xda0cec0a7007e 0x158c3d68ac905ba 0x9d414880711476)) (q (w 0xce4052802504e2 0xc5a01bc4ff03ba 0x127c2818b8101b2 0x6c40968c6680e3) (w 0x117409380710f96 0xa4c51d826f04e2 0x13fc08887cf0f26 0x1c60a182bd036e))))) (q (q (q (q (w 0x7dc15d89031435 0x1adc05484bd0976 0x2e040e380e901ca 0x50c26d849f0a06) (w 0x22c1c240a58b22 0x1a040a586bb02da 0x33c42b187ad04fe 0x2943e5851f14a6)) (q (w 0x1c41248255049a 0xaf40ce80370f9a 0x1f3c3c9803f0286 0x13fc0d9811108de) (w 0x1c8c05381b70272 0x12201bc1b7014e 0x2b7c0e18cd904ce 0x1c14081826f0e42))) (q (q (w 0x17bc5cd829b0526 0x16f43dc85930016 0x336201fc03709fe 0x17bc1378adf0442) (w 0x13fc3e285bd0b26 0xa62024c0370e42 0x1f142de8049086a 0x2b7c05e4049806e)) (q (w 0xfc12487210092 0x13fc3e287b90bde 0xfe01b877b006e 0x164c648804707ad) (w 0xfc2e4825c808f 0xfe01b877b0b3a 0x2e2413781d301dd 0x15f42c280c50f8a)))) (q (q (q (w 0x1154005826b1922 0xfe01b877b007e 0x12638282a30e41 0x1f142de84ff17fe) (w 0x15c2038c0370f72 0x2cc2d786b50142 0x8c323860b0cfe 0x8cc137827104ea)) (q (w 0x11c45c4892900be 0x17e2c98b6f039a 0x22e0848395067d 0x2b7c27f87bf00be) (w 0xdc01f87210bde 0x167403885c90c42 0x4542a7816280bf 0x2a9c26f8503093e))) (q (q (w 0x1ef2050c5930576 0x17c27f807b05ee 0x170201fc037007e 0x2e6c5bd82fb0496) (w 0x13fc0828b471486 0xe3c301812a80bf 0xb94036827b00e6 0x17c3828721021e)) (q (w 0x1ee43df800b0bde 0xdc3e2877b0516 0x384037842280f7 0x6e40e48199032e) (w 0xe3c037c0990122 0x1cc15782bb00da 0x114c38282e5003a 0x1c8402f87bb0212)))))) (q (q (q (q (q (w 0x1ee43df85ef16de 0x1ec01b877b0516 0x16f427f8bfe80bf 0x1ec461870480f7) (w 0x167411787210212 0x1f1402f82050f72 0x12241b7407b806e 0x2740558271087e)) (q (w 0x2e240148191089e 0x13fc494837104a6 0x1ec0e688ab14ba 0xfc3db87b900be) (w 0x17e01b87bf0f1e 0x13fc389407b8486 0x4141c18052814b 0xce40528c5f004a))) (q (q (w 0x13fc0a9815903ba 0xd1c033823e80a7 0x6e412d8125108a 0x1cc15780990122) (w 0x1a2033c06d0212 0x722034c46301a2 0x19c052c1b9032e 0x1cc1c780990122)) (q (w 0x1b401e8069003a 0x14c3de831b0e0a 0x1c8403d877b0212 0x1e3c3df800b00e2) (w 0xdc3dc87b709fe 0x584029c05f007e 0x60a02fc0370f8a 0x3fc1b1880f00a2)))) (q (q (q (w 0x140c294823e80a3 0x144038c49f172a 0x1c8422e80fb019a 0x2dbc3dd88c10206) (w 0xdc0298b8904de 0x1ee01b877b00be 0x2c41f1850b03a9 0x8cc08c86cd11fa)) (q (w 0x2e241b880ab04e2 0x73445584ff04a6 0x1e3c3df85ef00f6 0x1edc029805f08de) (w 0x90c03dc037007e 0x2a61068b08814f 0x127c28188ed09c9 0x1eb412240ab8f76))) (q (q (w 0x1644055851f0cca 0x9c40a481530f7a 0x15c02e862e8157 0x8cc0558c5f02da) (w 0x11743df812709fe 0x29c3bd81110e42 0x1e3c01f87b700be 0xf3202bc053006e)) (q (w 0x158c3d685d9019e 0x248c29385670b66 0x2a402b805d84aa 0x44423784ff0f7e) (w 0x17bc3c780a70ef6 0xfc3db805300be 0x841954057806e 0x8432a8b088043))))) (q (q (q (q (w 0x1e3c3df80fb019a 0x193c126811109fe 0x117402b8d110526 0x17c39080a70ef6) (w 0xdc01f87b700a6 0x840c687ba80af 0x1efc0a586550346 0x934390878f0222)) (q (w 0x193c08884ff1612 0x2e468882990526 0x1dec005805704de 0x14c02f807b014e) (w 0xdc2f7803f0f6e 0x25c2ee816c8043 0x8fa04bc20d00af 0x1fc0e340a99492))) (q (q (w 0x92405489791286 0x6c034829b0666 0x11bc0058721020e 0x195c382811108ba) (w 0x8402987bf01be 0x29c3bd807b04de 0xcd4359401b806e 0x158c3d685d9012e)) (q (w 0x248c293805d0b66 0x13fc3df801b04aa 0x17c053877b08de 0x1e3c01f87b700a6) (w 0x85200dc5ef006e 0x41c0a5865b00ae 0x344414c82930326 0x29c3bd80210036)))) (q (q (q (w 0x11bc27f878f0f7e 0xfc3db805300be 0x8c3ca401b806e 0xd414d40018002) (w 0x22aa010c47104aa 0x72c2174037839a 0xfe0a9820f02d2 0x59a029ccfb041d)) (q (w 0x10fc18c40578262 0x19e404b808d0d5e 0x60412682750466 0x4145798b9b16f6) (w 0x17e5c6801a80bb 0x192c1dd802b0c4d 0x1c15480bb02fa 0x290a008c011039a))) (q (q (w 0xae2e78b7b0be6 0x9dc14982a91429 0x2edc387407b900e 0x23a03fc27716f6) (w 0x23600588f106a6 0x1582047c46d0ef5 0xa7c2584097943e 0x1a540a7867f012e)) (q (w 0x4c424d81cf026a 0x1f6a04bc53d09ea 0x112c4c240a7881e 0xb5a054cabf0efe) (w 0x45c22b88a10506 0x115c0bf40ab8016 0x2ce55f871a8163 0x2c630c81410161)))))))) (q (q (q (q (q (q (q (w 0x2ee3fc84050f79 0x8fa05ec5450b41 0x25d45678af70192 0x72062c3a50b36) (w 0x2c12d40c989aa 0x3660058392819f 0xc9206fc00b0ec1 0x2c38140e18016)) (q (w 0x3be005828081cb 0xd5a08ac00b0829 0x2c0e1412b8016 0x506005855c8273) (w 0x2e20a1c00b1321 0x2c16c40b98016 0x58600582ee82b3 0x4920b3c00b0839))) (q (q (w 0x2c04041258016 0x5a600581e88103 0x1a2033c00b00cd 0xbc400e400b8016) (w 0x22442be804680d3 0x11e3c484690516 0x30403283150d91 0x2afc3c48109172a)) (q (w 0x87a0b6c72f1016 0x5b4023872f040a 0x186c4dd40478fee 0x5fe145827a82db) (w 0x2fe4449815910b9 0x2e2023c0470e5e 0x300c07041818a62 0x1fec17a813281c3)))) (q (q (q (w 0x184c03b413380c6 0x287c1c440778b7a 0x1fc20c1c43d15b6 0xc4c1b2418d99c2) (w 0xaec61e4097812e 0x7942c083ad02b2 0xedc38541919122 0x4cc3ed87290546)) (q (w 0x1e6c03187fb0f06 0x64e09481dc8267 0x7415d852f0986 0x65e28381370506) (w 0x160424c809307b5 0x4dc141801d105a 0x1e6c0cb878d0fa2 0x187427a858d0a0e))) (q (q (w 0x24e2c68bc908de 0x7e43f28abf0efd 0x24e3cd8093040e 0x187423780ab0cbd) (w 0x16345e480930b92 0x141c0c88133195e 0xf1c11e4093808e 0x1fec3948c010f7a)) (q (w 0x18c5b787f90262 0x8ac0848aa48157 0x2ac3c1822b0186 0x632055c0630fce) (w 0x1ab404b4133957e 0x1a540a781550cfe 0x1e343c08135039e 0x25e09983c707be))))) (q (q (q (q (w 0x30c08483f50e65 0x2ac27a80970456 0xf7407680b0812f 0x1e043bf8b6f01c6) (w 0x24c04b80ab0266 0x2a43f240b1808e 0xa6c1298207166e 0x2c411580c30206)) (q (w 0x24c055858d012e 0x1dc3fc4097808e 0x2a603187e716de 0x2a4055c4f50299) (w 0x2dbc03b878a8153 0xa2203bc0a90f02 0x24c04b80770456 0x96433d4047808e))) (q (q (w 0x10aa03bc4970922 0x123c10b402d805a 0x3464463409382ae 0xb8c41440978b62) (w 0x2e044c484e109ca 0x2a62c88503093e 0x8ec058c1410e5d 0x202c45d80471012)) (q (w 0x302071c0470fa6 0x4243e189751516 0x3b404380b481db 0x1e2402387d30e5e) (w 0x87c397408781c6 0xec4076872e81c7 0xaec037413581c6 0x9ec039838f055e)))) (q (q (q (w 0x2e6c3f6870f00da 0x1cbc145810916de 0x4d43e180b504a6 0x38c02387d3010e) (w 0x21e20f814280df 0x38e03781f50fc1 0x19ea03ac1c700e9 0x71c2488497071a)) (q (w 0x3b4004861b176a 0x1e6419f40ed822e 0x3b407141358476 0x1f8402387d30e5e) (w 0x4d440440ed80de 0x2a40284135808e 0x1fb4071828b01fe 0x4d4076845d16de))) (q (q (w 0x1bc3f0872f022e 0x38c459817e80a3 0x1f84076872f08ba 0x1fba028c05100de) (w 0x28c4333406f8026 0x38e3cd87f08153 0x4cc68183af11a1 0x1cc439080130e4e)) (q (w 0x1ca40238723016a 0x23040e6805100c6 0x1a544f5829881db 0x1c9c11580630e52) (w 0x144076871b0f36 0x3b45db81d681db 0xcea076c047027a 0x11c23782070d22)))))) (q (q (q (q (q (w 0x2ca07fc0ed00a2 0x141c5e287330f36 0x3b439480ff061e 0x504059c05100c6) (w 0x3fe1f3805081db 0x4c407f81dd0f15 0x18c07687f900de 0x612037c0510166)) (q (w 0x10b44d284b50302 0xd042c485bd0c26 0x1f141e2808f157e 0x2d4059806300de) (w 0x1be023805103b2 0xf3a076c3e706d9 0x50c1aa83fb006e 0x5443f4801d0212))) (q (q (w 0x1c0598013116e 0x2dbc076806f16de 0x3b603780b300a2 0x16c42048c771329) (w 0x94c5cd804881ff 0x1f9a099c06f01da 0x4d60318b6f09c6 0x2b4057825303c5)) (q (w 0x4d45b784f50642 0x11c09e8133080a 0x1f1a057c06f00a2 0x23a099c7bb034a) (w 0x23e03187bd17ea 0x1f9c3cd82f50f05 0x3fa09acb6f00c6 0x9e42d880071246)))) (q (q (q (w 0x231c62d8c2304e6 0x23e129808f026a 0x24a409780ad05f1 0x1e340e688ab03de) (w 0x45c08d80e3100a 0x2dbc241808f0266 0x2cc028804704a6 0x11e05780ed00de)) (q (w 0x1fe2028c1831669 0x35c398406f880e 0x2a60548880811f 0x1f32057c00704f9) (w 0x1e32059c7fb00be 0x1f9206bc77d00be 0x2012071c7c900be 0x1e2a076c7cf00be))) (q (q (w 0x5402440ff874e 0x4ce13b817c8237 0x27209ac2511765 0x24a446982a90266) (w 0x4ce129827717d6 0x29e3fc80a70e51 0x53612489931609 0x5563f8805f0f95)) (q (w 0x9044408adb0631 0x1561c7805482fb 0x2ff4094882f0fdd 0x6c1a0417f91a6) (w 0x53c13c80848303 0x1f1a042c4f70a92 0x53e02f87e50822 0x60e399805f0e45))))) (q (q (q (q (w 0x1420c2c01b0f8d 0x11a028c04709e6 0x3c0dd416b82d6 0x20e400c8068801f) (w 0x1a6210834f0562 0x6363be84110ef5 0x2ba034c10d00d1 0x2be02384f318b6)) (q (w 0x15a0c8c0690e4d 0x13f413686cf067a 0x8fa0cbc253008e 0x39453a40338066) (w 0x396443841710ae 0x118420c88630039 0x6661d282f308ce 0x11a072cbb901c9))) (q (q (w 0xa405b419d868a 0xa60e681f103de 0x23a05bc1370191 0xac0de40c98282) (w 0x1c6c55f8728826f 0x11c2ce84e68347 0x68c084819c834b 0x1ac032823f17f2)) (q (w 0xce406b419d834a 0x8fc5fc819d0ff6 0x69402c806b00ca 0x1ae023805f078e) (w 0x2e6c38481c50e21 0x5840628bb70ef2 0x31603580470026 0xf520b0c25102f9)))) (q (q (q (w 0x4245ca8c05062a 0xdec37c417d840a 0x1c8451b847d0d5e 0x5f40eb817115b6) (w 0x8141ef8007176e 0x1ac2cd80b70662 0x5f439240b7818a 0x1aa05bc0b700d6)) (q (w 0x11c1e3818302fa 0x56406040b7816e 0x115c6488c930222 0x1fba035c0b700d6) (w 0x86205bc7f919c2 0x11c05b806f19c2 0x50439140b780d6 0x1de2062c06b0faa))) (q (q (w 0x31400a817f12ce 0x8bc0238013016e 0x11c03580ff0b3a 0x2dc45d8132816f) (w 0xf9436586da8267 0x24740c183110136 0x234c38387cb0252 0x94c4948b9b17fa)) (q (w 0xdc62d83b100d6 0x113c194409b808e 0x4bc355843f0912 0x30a41198029013a) (w 0xdc5c482531252 0x4cc04d81cd14ba 0x167462d822f0762 0x3e2014c047016e))))))) (q (q (q (q (q (q (w 0x231c650827307fe 0x94c003836b1866 0xec40cb836c8137 0x2dc014806b0efa) (w 0x16741178b7c8053 0xa409e809d808e 0x4c0c8402980d6 0x92c20180a8816f)) (q (w 0xa4c451883b0022 0x1c09a82770006 0x1edc3e7813d0356 0x11c014801b0fae) (w 0xbb45b9400380d6 0x244c02886b50a4a 0x7040b5867d0cfe 0xc01b85b1080a))) (q (q (w 0x1f3c3db87d7100e 0x4f40d5801b000e 0xe023806b0052 0x46403d802310e9) (w 0x201c2208a0711fa 0xc0db87c70f7e 0x6ac00d8007027a 0x274023806b0052)) (q (w 0x1ac06287b68007 0x584201837e8023 0x2e6c51b8a610496 0x1ac09e8007020a) (w 0xd9c4bc823e8047 0x4e407b83b5019a 0x5ec143807d036a 0x66c0e4402980d6)))) (q (q (q (w 0x4ac1058175046a 0x187c1a9806d0052 0xcec014c0470b3a 0x6c0118517069a) (w 0xec43e780470302 0xc03587d50022 0x74405681f2806f 0x24340b78041088e)) (q (w 0xdc10c81310566 0x1f540c087cf0046 0x1ac02380110762 0xddc5898b048047) (w 0x14f40a385610a3a 0x1e9a01bc427022e 0x1ac038825f0b6e 0x14621381170562))) (q (q (w 0xe0416e84ab058d 0xdc4d785610492 0xfbc042853d028e 0x1ac0c0800300a2) (w 0xde04484a3008e 0xd4c15884510f4d 0x109c08b806b0226 0xcec01b834d0762)) (q (w 0x1ac3ea80110762 0x227c19d40518046 0x864098816f00b2 0xec4011804700a2) (w 0x4603587d50022 0xa8c3834023852e 0x4f403587230046 0x714023402380d6))))) (q (q (q (q (w 0x134186861a80a3 0x6436d889f023a 0xb241df828f0b0a 0x108402887cb0e92) (w 0x1724023859d0246 0x8c39181170022 0x176a00cc06b0006 0x200c07382730796)) (q (w 0x84c46384010812 0x6400d87b70746 0x1c011846f04a6 0x172403587cf008e) (w 0x1a6c01340118022 0x6b4020867905fa 0x242c0b782510496 0xc1028b9b16f6))) (q (q (w 0x11c00886c3000a 0xa8c38840198262 0x4f400987ef0032 0x1ac0478011002a) (w 0x1ac0478069008e 0x65c3844019808e 0x94c5cd80050026 0x4f400c80470022)) (q (w 0x65a011c2a300d6 0x9e0238011000a 0x9c01180130e4d 0x71405b40238032) (w 0x660118019008e 0x94417e80790eb1 0x8c40b7804100ae 0xa43dd8131121a)))) (q (q (q (w 0x145c14a8aa3069a 0x4f4220802b0676 0x1f1c001820500d6 0x643e287bf0036) (w 0x8e0238011000a 0x1400c80370f89 0x46c01180470022 0x643e2806b073a)) (q (w 0xa60238011000a 0x44401487df0f75 0x11c00880050032 0x26c09e40238046) (w 0x6400d87c700d6 0x8c0238011000a 0x9e01380228053 0x18bc112805b0eed))) (q (q (w 0x47c2b883510396 0x41c2cc8679073e 0xfbc1378273012e 0xa6c1e580010cba) (w 0x192405784711712 0x200c014846f004e 0x1c01185b104a6 0x6c3e3800300d6)) (q (w 0x4400280190f7e 0x602384ff008e 0x1c8a001c4390329 0x11bc2f7861f07da) (w 0x4600a859d0002 0x9a200cc001095d 0x408040238002 0xa62ed8562804f)))))) (q (q (q (q (q (w 0xae000861d07f1 0xefc1ca80e10831 0x205a01bc001074a 0x1dec3de82770006) (w 0x13dc58140038f8e 0x54c67b81948083 0x4045404784ee 0x2dac45180f8809b)) (q (w 0x14653b82771226 0x101402889830195 0x6c01784930006 0xe00080d30026) (w 0x11c385808d0e51 0x4c00d8493076e 0x15e026873280a3 0xc009801b00a2))) (q (q (w 0x2dac53b80f88007 0x722028c4051226 0x5d416d80831716 0xf4c1a984370f4e) (w 0x127c2818051057a 0x1b4124803f0f9a 0x1c8c3838bb31146 0x9dc14c8103020a)) (q (w 0xc3db87d709fe 0x4c00d861f005e 0x4da001c00108de 0xe00180d709fe) (w 0x28416f8b2102ed 0x18202dc7f70792 0x124c3fb806b8a7a 0x2ac02d40718bde)))) (q (q (q (w 0x1f4c3c480711016 0x3cc29640038006 0x14b4281827719ba 0x22ec15e8bdb09fe) (w 0x16e22083c70026 0xdd203dc1b70ef5 0x6c001807b00b6 0x27742b0405b8026)) (q (w 0x15fc2bc838316f6 0x154033843080f7 0x1ec387800b024a 0x11bc00980cf0402) (w 0x1a84040407b8002 0x1f402a897900ce 0xa344c3870f0016 0x8ec0c9807b02f6))) (q (q (w 0x1f0c05a8109078e 0x1af203ec0010026 0x1ec25e84bf02f6 0x52437d846f0c42) (w 0x1fdc24f850302d2 0xf1c11d862100fa 0x1ee000846f0026 0x5dc29c80d1034d)) (q (w 0x1f625e84bf0692 0x6fc0af842310d9 0x1f409d81150172 0x127c0b48b810886) (w 0x1ec27584f50fee 0x4c08483c70476 0xadc405872f0002 0x4c02d87c30f12))))) (q (q (q (q (w 0x23741a040038006 0x141c15c85a703b2 0x4c18580010026 0x4c46480d30b3a) (w 0x187465a405b8002 0x1f1a03dc46f0bde 0x4c464807b095a 0x4001805b0b92)) (q (w 0x1ee00082b880b7 0x1f613b81530611 0x16c05a807b0905 0x8b202dc0030b3a) (w 0x7b44d140818002 0x11bc0408083996a 0x16e001805b0b92 0x4c15c89570105))) (q (q (w 0x16c00188cb08de 0x2d40ec40038002 0x20e00081fe80b7 0x802042c00103f9) (w 0x410140898002 0x23600081de8117 0x4fa047c00103b5 0x413240978002)) (q (w 0x27600083588137 0x2322050c00103f5 0x405140a98002 0x2ae00088ca8147) (w 0xd82056c001019d 0x412140af8002 0x32e000838a818b 0x1a2a067c00101b1)))) (q (q (q (w 0x41e040d18002 0x38600083ea81b3 0x154a073c00103c1 0x41f940f38002) (w 0x406000811481ef 0x10da082c0010849 0x421d41078002 0x45600084428227)) (q (w 0x25208cc0010509 0x422d40958002 0x47600082388237 0x57208fc00108f1) (w 0x424041238002 0x4ae0008486824b 0x34a097c00103cd 0x41fc40d38002))) (q (q (w 0x4ce00082268263 0x5a09ac0010451 0x40b940178002 0x4ee00084ca8273) (w 0x12a209fc00105d1 0x401a41418002 0x52600083f0806b 0x61a0acc00108c9)) (q (w 0x410e415d8002 0x58600081a882bf 0x35201fc001007d 0x403340d58002) (w 0x5a600081ae80cf 0x88a005c0010015 0x11c3f040018002 0x5e2c4801682d7))))))))) (q (q (q (q (q (q (q (w 0x1ec3f0816b01c5 0x2e605c80fa82d7 0x8fa0b7c08116f9 0x5c62bc857712e2) (w 0x130c2c18c210111 0x49c04b82c3022a 0x49e22b810d027e 0xf1c001816b0941)) (q (w 0x17a40798a62827f 0x26c2d785671062 0x4fe2f7813e81e7 0x4fe09f80030279) (w 0x1863de89cd00c1 0x11e0018047014d 0x34c09f81f900e1 0x81c4044047808e))) (q (q (w 0x52c075863880e3 0x3c02340eb84ee 0x63a023c13f0bde 0x186c00787290f0a) (w 0x158c07c83e10872 0xa641268103065e 0x186c40b84390526 0xbc2ce84ff16d6)) (q (w 0x9dc2e4813f0bde 0x3e602385b117e6 0x1fdc3948507024d 0x16c45f980f90b92) (w 0x17bc007813f008e 0x16c11d4047827e 0x4641d540f9857a 0x140c0838115822a)))) (q (q (q (w 0xaf4030849f04be 0x1860098047027e 0x98c1988511062d 0x186c41f87210872) (w 0x3ac13b82931056 0x1efc3db80610b92 0x4fc2f7802f0026 0x452030c59d008e)) (q (w 0x4c15e810704be 0x1f43e6849f0a06 0x4fc03081b709fe 0xe6c4aa4107808e) (w 0x174428e85db0976 0xf2c688824d017a 0x140c08385b116d6 0x3ac14987cd093e))) (q (q (w 0x6dc3e7827700fa 0x11c01784ff00c2 0x4c035830a80c3 0x2ed433b807680d7) (w 0x11cc24f8503022e 0x17242f7861b0fee 0x4c07c85b117e6 0x4fc023806100d6)) (q (w 0x1ca40408b9080ef 0x16c45f9807700c6 0x4c09f806b01f2 0x1f0a023c04700c2) (w 0x38c3f04061830a 0x1f4c00d87d680d7 0x1ae025806a80ef 0x2cc19c805910a1))))) (q (q (q (q (w 0x4c023801b001e 0x13042c08890817b 0x25c161803b0d6e 0x36c44e8a8b047e) (w 0x11c05e880b0596 0x1dc001804700d6 0x2e201dc013008e 0xcfc04680cd01aa)) (q (w 0x202c239811708ba 0xec1e38061036e 0x4c001804700d6 0xea023c07b0077) (w 0xc023813d02de 0x262c0b3816c8077 0x15841bb88a10222 0x13fc00787830a7a))) (q (q (w 0x1ec3c4801b01ae 0xec3bf83c70026 0x2ac5be400f8006 0x3c1a58789008f) (w 0xc01d877f0026 0x51c45283368007 0xa6c53089af10aa 0xc27a80350946)) (q (w 0x9c001400f8a7a 0x1fec274880a8077 0x4c03080030246 0x23617080b480f7) (w 0x59412b81710145 0x2fc07783e90436 0x4f408880850196 0xd4091808f011a)))) (q (q (q (w 0x4cc07380090076 0x814011408d8006 0x3a011c03b0006 0x1f0c03084f504fa) (w 0x4c3df878f0f7a 0x23401180030246 0x31403d400f8046 0x1e6c0118003001e)) (q (w 0xdc39440038006 0x3e1d28aed10ba 0xb3427e8a890fb5 0xbfc10883d71502) (w 0x3a009c0030fb2 0x3e07280d317ea 0x3e00781990e35 0x1dec13b8b7b0091))) (q (q (w 0x1a9c3ea400f801e 0x1f2c0a183fb0022 0x2dec383810f0006 0x1df43db87d304ee) (w 0x4c3e4400f801e 0x3c3bf87b90fc2 0xd455c8158801f 0x1c6a007c00f0023)) (q (w 0x14d42194013809a 0xf5c18285e90bce 0xc0268a69129a 0x1f4028824901a6) (w 0x187c1d88a350526 0x9dc451802f0bde 0x4da011c003001e 0x8e0018023131a)))))) (q (q (q (q (q (w 0x8e011804d0e49 0x1f8201bc40314b5 0x8e011878900fe 0x52457a83690249) (w 0x8a01dc59b0266 0x187c0794023804e 0x252c2b28045111e 0x13f413b85f91066)) (q (w 0x1f4c00785ef0f96 0x82a022c0030046 0x187c6238561013e 0x1f4c27e803f0f9a) (w 0x43c001809b0f96 0x11421c88bd08ea 0xedc383827701a6 0x1c8c01187c90bde))) (q (q (w 0x1f2400787cb057e 0x3f201fc0030046 0x28dc2d8840518de 0x34c07b8722808b) (w 0x13f45308037008a 0xd43e787cb0f26 0xfc3be80030f92 0x3e00780230fa6)) (q (w 0x600080f10075 0xee2011c94f07ad 0x43c040378102 0xdc05580c30b1a) (w 0x492000c003001e 0x290c37f403b863a 0xec29e84f5021e 0xdc05580c30002)))) (q (q (q (w 0x9c3c14001801e 0x3c03180370002 0x28740b0877e8003 0x18c00087db0fb2) (w 0x16742418003001e 0x37409c4001801e 0x32c0a2400f937a 0xefc2c2812b004f)) (q (w 0x178401bc00316f2 0x5142f081388077 0x23c05780cb010a 0xfe0018c41026a) (w 0x11604081050b55 0x15dc0cf88470289 0x16ac07080450093 0x1e22022c0030102))) (q (q (w 0x24ec397405181fe 0x187c00080d3002a 0x344149407b8bde 0x228c2b282a1025a) (w 0xa5441d8aa310d2 0x1eec3df827709f2 0x814017807b0f86 0xc00080b50882)) (q (w 0x1fb410c87ee80f7 0x1424006407f8006 0x1cd400183c7098a 0x32c06781450062) (w 0x5640978133002a 0x144001808f01a6 0x3600083c700f6 0x42c4b481690065))))) (q (q (q (q (w 0x53419d826f139a 0xfec14d82990492 0x13e42e7847b0e0a 0x343e182bd006a) (w 0x1ec028808f00fe 0x422083c7016a 0xc645d8000801b 0x48400f4033801a)) (q (w 0x110427c86bf14de 0x7e28f80070b62 0x146001815d0f01 0x17bc3fb8095102d) (w 0x11040288b35003e 0x3600680010066 0xc0318bdb0fcd 0xce50e8728803f))) (q (q (w 0x4740198441003d 0x34031800101a6 0xec620401f8006 0xc055878102b2) (w 0xe0c4ac86fe8067 0x18c01f8783054a 0x34c01980ab09f6 0x41200fc00d003e)) (q (w 0x204098813b0092 0x172430e800d0006 0x82200fc5ef003e 0x13b45ed877b026a) (w 0xf1c02d87bb0616 0x342ce80010882 0xc400fc003003e 0x32e44ce81308063)))) (q (q (q (w 0x7c2e4861d0062 0x3600085ef001a 0x6006804b0001 0x512006c13316f9) (w 0x3a40b480890342 0x34000401f8006 0x7e2c2801e801b 0x9e00180270105)) (q (w 0xc62138969067d 0x29c17387230136 0x11bc0888a3500fa 0xce06980030002) (w 0x4e01980130ef9 0x1122019c111010d 0x40c24a848f07c2 0x2ecc16286d10532))) (q (q (w 0x143c2a285430872 0x9dc2378b6b102e 0x17bc2e4861b0002 0x9541ad403b8026) (w 0x32842a28543049a 0x246c0c684f90abe 0x41ef87810f12 0x4c003803b0006)) (q (w 0x1f43f34007801a 0x2009c0030f02 0xc2a003c00702de 0x1a01dc77b00fa) (w 0x1fc29e84f90786 0xfe2ce8007078e 0x1e44d785df0605 0xad401a84a7059e))))))) (q (q (q (q (q (q (w 0x14f42ce807f09f2 0x1c1e3803f01fe 0x40888030807f 0xa4c124801508e6) (w 0x167400383c701a6 0x9bc08d403184ee 0xfc03780350532 0x1c1e3803101fe)) (q (w 0x93419780288063 0x10e422282930532 0x2dac40b83cb0a8a 0x1c000827709fe) (w 0x167401885c90c36 0x1a438d40298bde 0xbc014898d0356 0xc00383c70002))) (q (q (w 0x4a409980a08053 0x9f433c866f02b6 0x9345308a6b05a6 0x13fc010829b0492) (w 0x1c0148205006a 0x8600180310b92 0x18c3f384f50025 0x4e00180210fda)) (q (w 0x5e2014c0330001 0x1cbc2108117003e 0xa40388a6f0492 0x4009802108de) (w 0x1e0a000c00102de 0x150c1ad401f8312 0x2cec014c2550a8a 0x1a3c01787fd14de)))) (q (q (q (w 0x13ec01d80b50a3e 0x4c00380210002 0x2d428f801e8063 0x8400084fb0076) (w 0xc40318013000e 0x2cec2468028803f 0x1a3c00f8a1d14de 0x13ec01d80b50a3e)) (q (w 0x8400380010026 0x60a000c00d005e 0x2b403a4007809a 0x4086880b0202) (w 0xb3c0168b68801b 0x22a009c51f090a 0x62c5b482490252 0x6411f401f8a3e))) (q (q (w 0x145c5ca80c100ca 0x57c00780268033 0x5c030400f82b2 0xe409740218002) (w 0x402b40278002 0x1ccc02e80188053 0xa43eb801501a6 0x43f884fb100a)) (q (w 0x1784015402d8006 0xdc04581410276 0x202c00080390102 0xbc3f2878d005a) (w 0x2f841ae402d8002 0xb5435686ab0c7e 0x294456b80250086 0x54c020831f0672))))) (q (q (q (q (w 0xc000815501da 0x17c06480d2804b 0x22dc07a87068063 0x147c3918b4702ae) (w 0x55401280b30062 0x402f84ff01ae 0x2edc37c40258006 0x54069805d0032)) (q (w 0x1ac01784ff05a6 0x1ac01280010b3a 0x1e0a00cc0010b3a 0x1bfc00e8013007a) (w 0x4840a888b706fa 0x246c38d8ae5168e 0x34c16980190f02 0x13fc0358025002a))) (q (q (w 0x4001802d0b3a 0x2edc5a3870e8027 0xc3f6851f146a 0x6609e80b101a6) (w 0x7c012c0030e4d 0x13ac06989670e52 0x4c402280810c26 0x2e3400c80630b12)) (q (w 0x1f9a009c02d0026 0x28d427d84f500c6 0x4cc00740198006 0x314013400f811e) (w 0x259c39040138026 0x400980610152 0x7430d8bb48027 0x1f5c343834f002a)))) (q (q (q (w 0x4c237814f0b3a 0x2f6402740158002 0x37c2de809d06be 0xc30a841f0f3e) (w 0xb344d580b6803f 0x54c19c8059060e 0x123c2ce84c50a12 0x24c38d80030d0e)) (q (w 0x142400a801f001e 0xc009859d098a 0x7e0018322801f 0xecc0a583fb00a5) (w 0x9541268245018e 0x62c28f86650e36 0x741aa8459004a 0x1a1c1a78093091e))) (q (q (w 0x7c06980010032 0x5400780130022 0x40b7880a801f 0x5c049872e8023) (w 0x3e009800f0022 0x4c00780210f8d 0x461d8800f8002 0x1fc427e8005000d)) (q (w 0x1dc0018001001e 0x202c3f884fd000a 0xc0008011001e 0xb340f587f6800b) (w 0x224443f857d15ea 0x6c3e9878908d2 0x1e00c8011000a 0x4240608b5501f5)))))) (q (q (q (q (w 0x44c123801c8027 0x133c094853b00ce 0x1fb424d815316d2 0x2c02a806d0036) (w 0x24200ac0110006 0x19c0398099014a 0x543fb803d003a 0x145c036800b00aa)) (q (w 0x147c4c1872f0e1e 0x101400487ed0c42 0x1e243f08007016a 0x3c00880050036) (w 0x1406280190006 0xb2c5458850800f 0x1400380110036 0x2da4096835a8013))) (q (q (w 0x54c26785410a7e 0x3c00c851f0936 0x1eca005c51f0d1e 0x58c06c82db0a9a) (w 0x301414680cd001a 0x164400d8013067e 0x1fdc008811108ba 0x1fb43d587890016)) (q (w 0xc008801b0ffa 0x3c00d80f908e6 0x4cc5c8400d8022 0x140048473001a) (w 0x47a002c011000e 0x11a400280810046 0x259c39340078052 0xe00180050102)))) (q (q (q (w 0x29c4102802f0015 0x1674241804b080a 0xc003800500b6 0x2040614009801e) (w 0x1ca4385810b001b 0x243ed80bb1306 0x1c02d85c900c6 0x26008800f000a)) (q (w 0x3c20289830dfd 0x163c062802a8023 0x12c006810f0022 0x16c2e4859d0906) (w 0x3c0048005000e 0x2c28784ce8013 0x13c40a98205005e 0x14003805b0936))) (q (w 0x1fea001c00f0006 0x140318003002e 0x12000c0010012 0x8009008e) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h12 h14 h20 h28 h32 h44 h56 h58 h59 h64 h74 h75 h76 h79 h100 h108 h120 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u24 := (R u56 (R u32 (R u20 Z1200 20) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753178 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4158,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1339 u74 74) u122 122),Z2335,Z3246⟩,⟨(R u79 Z343 79),(R u79 Z1591 79),Z2469,Z3557⟩,⟨(R u79 (R Z776 u75 75) 79),(R (R u100 Z1866 100) u108 108),Z2675,Z3904⟩,⟨(R u85 Z1064 85),(R u56 Z2027 56),(R u121 Z2942 121),Z4057⟩⟩,⟨⟨Z35,(R Z1391 u75 75),Z2368,(R (R Z3316 u96 96) u120 120)⟩,⟨(R u1 Z415 1),(R u37 (R u1 Z1672 1) 37),Z2537,Z3641⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1891 101),(R u56 Z2765 56),(R Z3950 u14 14)⟩,⟨(R u85 Z1108 85),(R u57 Z2080 57),Z3087,Z4090⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1487 85),Z2388,Z3412⟩,⟨(R (R u76 (R (R Z613 u74 74) u75 75) 76) u108 108),(R u100 Z1753 100),(R Z2592 u122 122),Z3745⟩,⟨(R Z930 u84 84),(R u101 Z1933 101),(R u56 Z2813 56),Z3992⟩,⟨(R u85 Z1168 85),(R (R (R Z2167 u74 74) u108 108) u122 122),(R u121 Z3138 121),Z4119⟩⟩,⟨⟨(R u76 Z172 76),Z1543,(R u79 Z2421 79),Z3488⟩,⟨(R Z718 u74 74),(R u100 Z1800 100),Z2642,Z3816⟩,⟨Z982,(R u37 Z1972 37),(R (R (R u56 (R Z2884 u24 24) 56) u64 64) u184 184),Z4037⟩,⟨(R u121 Z1274 121),Z2276,Z3200,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4165,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1353,Z2346,Z3259⟩,⟨Z353,Z1597,Z2477,Z3599⟩,⟨(R u79 (R u76 Z804 76) 79),(R (R u100 Z1870 100) u108 108),(R (R Z2695 u84 84) u120 120),Z3910⟩,⟨(R u85 Z1069 85),(R u100 Z2044 100),(R u121 Z3026 121),Z4062⟩⟩,⟨⟨(R u1 Z43 1),Z1424,Z2372,Z3321⟩,⟨(R u65 Z450 65),(R u101 (R u65 Z1698 65) 101),Z2551,Z3647⟩,⟨Z883,(R u101 Z1896 101),Z2770,(R Z3954 u14 14)⟩,⟨(R u85 Z1112 85),(R u121 Z2100 121),(R (R Z3101 u108 108) u122 122),Z4094⟩⟩,⟨⟨(R u1 Z104 1),Z1500,(R Z2404 u15 15),Z3420⟩,⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z1758,Z2610,Z3753⟩,⟨Z936,(R u101 Z1937 101),Z2824,Z4002⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z2188,Z3158,Z4124⟩⟩,⟨⟨(R u100 Z180 100),(R Z1547 u96 96),(R u79 Z2427 79),Z3495⟩,⟨(R Z723 u74 74),Z1811,Z2646,Z3824⟩,⟨(R (R (R (R u20 Z1011 20) u24 24) u28 28) u148 148),(R u101 Z1987 101),(R u57 Z2925 57),Z4042⟩,⟨Z1294,(R u37 Z2287 37),(R Z3207 u122 122),Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2356,Z3263⟩,⟨Z401,(R u32 Z1609 32),(R Z2484 u108 108),Z3608⟩,⟨(R u79 (R u76 Z810 76) 79),(R u37 Z1878 37),(R u37 (R u21 Z2719 21) 37),Z3916⟩,⟨(R u21 Z1081 21),Z2052,(R u121 Z3036 121),Z4082⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1449 21),Z2376,Z3326⟩,⟨(R (R Z480 u12 12) u14 14),Z1729,(R (R Z2565 u58 58) u178 178),Z3663⟩,⟨(R u20 Z898 20),Z1905,Z2797,(R Z3959 u14 14)⟩,⟨(R u21 Z1144 21),Z2117,(R u57 Z3106 57),Z4100⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1511 32),(R u79 Z2412 79),Z3428⟩,⟨(R u79 Z648 79),Z1784,(R (R Z2618 u59 59) u179 179),Z3757⟩,⟨(R u20 Z944 20),(R u101 Z1941 101),Z2851,Z4011⟩,⟨(R u57 Z1245 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4128⟩⟩,⟨⟨Z287,(R u32 Z1554 32),Z2437,Z3505⟩,⟨(R u79 Z760 79),(R u100 Z1848 100),(R u20 Z2651 20),Z3867⟩,⟨(R u21 Z1044 21),(R u101 Z1998 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4047⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2310 101),Z3227,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1372,Z2362,Z3302⟩,⟨Z405,(R (R (R u32 (R (R Z1631 u24 24) u28 28) 32) u64 64) u160 160),Z2488,Z3632⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1885 37),(R u101 (R u85 Z2745 85) 101),(R Z3944 u14 14)⟩,⟨(R u85 Z1104 85),(R u57 Z2067 57),(R u121 Z3040 121),Z4086⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1462 21),Z2382,Z3352⟩,⟨(R (R Z533 u12 12) u15 15),(R u100 Z1749 100),Z2586,Z3670⟩,⟨Z908,(R u37 Z1910 37),(R Z2803 u120 120),Z3985⟩,⟨(R u85 Z1158 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3118 57),Z4115⟩⟩,⟨⟨Z141,(R Z1525 u14 14),Z2416,Z3470⟩,⟨Z705,(R u100 Z1796 100),Z2630,Z3773⟩,⟨Z956,(R u37 Z1960 37),(R Z2856 u120 120),Z4015⟩,⟨Z1256,(R (R Z2219 u75 75) u108 108),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4133⟩⟩,⟨⟨(R Z298 u69 69),(R u32 Z1562 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3521⟩,⟨(R u79 (R Z772 u75 75) 79),(R u100 Z1857 100),(R u56 Z2658 56),(R Z3896 u14 14)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u56 Z2019 56),(R u121 Z2938 121),Z4052⟩,⟨Z1325,Z2325,(R (R (R Z3234 u59 59) u64 64) u191 191),Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4159,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1340 u74 74) u122 122),Z2340,Z3247⟩,⟨(R u79 Z344 79),Z1592,Z2470,Z3559⟩,⟨Z777,(R u100 Z1867 100),(R u100 Z2676 100),Z3905⟩,⟨(R u85 Z1065 85),(R u56 Z2031 56),(R u121 Z2943 121),Z4058⟩⟩,⟨⟨(R u1 Z37 1),(R Z1392 u75 75),Z2369,Z3317⟩,⟨(R u1 Z420 1),(R u37 (R u1 Z1677 1) 37),Z2541,Z3642⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1892 101),(R u56 Z2766 56),(R Z3951 u14 14)⟩,⟨(R u85 Z1109 85),Z2086,Z3096,Z4091⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1490 85),Z2390,Z3415⟩,⟨(R (R u76 (R (R Z614 u74 74) u75 75) 76) u108 108),(R u100 Z1754 100),(R Z2593 u122 122),Z3746⟩,⟨(R Z931 u84 84),(R u101 Z1934 101),(R u56 Z2814 56),Z3996⟩,⟨(R u85 Z1169 85),(R (R Z2168 u74 74) u122 122),(R u121 Z3143 121),Z4121⟩⟩,⟨⟨(R u100 Z174 100),Z1544,(R u79 Z2424 79),Z3489⟩,⟨(R Z719 u74 74),(R u100 Z1801 100),Z2643,Z3817⟩,⟨(R Z983 u84 84),(R u37 Z1973 37),(R (R (R u56 (R Z2885 u24 24) 56) u64 64) u184 184),Z4039⟩,⟨(R u121 Z1277 121),(R u37 Z2278 37),Z3204,Z4139⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4166,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1355,(R Z2351 u14 14),Z3260⟩,⟨Z371,(R u79 Z1598 79),Z2481,Z3602⟩,⟨(R u79 Z805 79),(R u37 Z1873 37),Z2700,Z3911⟩,⟨(R u85 Z1073 85),Z2046,(R u121 Z3027 121),Z4063⟩⟩,⟨⟨(R u1 Z44 1),(R u76 Z1430 76),Z2373,Z3322⟩,⟨(R (R Z455 u74 74) u75 75),(R u101 (R u65 Z1703 65) 101),Z2560,Z3649⟩,⟨(R u20 Z894 20),(R u101 Z1898 101),Z2771,(R Z3955 u14 14)⟩,⟨Z1129,(R u121 Z2102 121),(R (R Z3102 u108 108) u122 122),Z4097⟩⟩,⟨⟨(R u65 Z115 65),(R u32 Z1501 32),(R Z2406 u15 15),Z3424⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1763,Z2613,Z3754⟩,⟨(R u20 Z941 20),(R u101 Z1938 101),Z2832,Z4004⟩,⟨Z1235,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3166,Z4125⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R Z1548 u96 96),(R u79 Z2428 79),Z3496⟩,⟨(R u79 Z753 79),Z1817,Z2647,Z3825⟩,⟨(R (R (R u20 Z1013 20) u28 28) u148 148),(R u101 Z1995 101),(R u57 Z2926 57),Z4043⟩,⟨Z1296,(R u37 Z2290 37),(R Z3209 u122 122),Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2358,Z3291⟩,⟨Z402,(R (R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64) u160 160),Z2485,Z3610⟩,⟨(R u79 Z812 79),(R u37 Z1879 37),(R u37 (R u21 Z2720 21) 37),Z3917⟩,⟨(R u21 Z1083 21),(R u100 Z2055 100),(R u121 Z3037 121),Z4083⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1452 21),Z2377,Z3327⟩,⟨(R (R Z481 u12 12) u14 14),Z1732,(R (R Z2567 u58 58) u178 178),Z3665⟩,⟨(R u20 Z899 20),(R u37 Z1906 37),Z2798,(R Z3960 u14 14)⟩,⟨(R (R Z1154 u24 24) u151 151),Z2135,(R u57 Z3111 57),Z4101⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1513 32),Z2413,Z3430⟩,⟨(R u79 Z657 79),Z1785,(R (R Z2619 u59 59) u179 179),Z3765⟩,⟨(R u20 Z945 20),Z1957,Z2852,Z4012⟩,⟨(R u57 Z1248 57),Z2207,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4130⟩⟩,⟨⟨Z288,(R u32 Z1557 32),Z2439,Z3506⟩,⟨(R u79 Z766 79),(R u100 Z1850 100),(R u56 Z2652 56),Z3868⟩,⟨(R u21 Z1046 21),(R u101 Z2000 101),(R u121 Z2935 121),Z4048⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3231,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1388 u75 75),Z2365,(R (R Z3312 u96 96) u120 120)⟩,⟨Z406,(R (R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64) u160 160),(R u57 Z2490 57),Z3635⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2746 85) 101),(R Z3945 u14 14)⟩,⟨(R u85 Z1105 85),(R u57 Z2070 57),(R u121 Z3041 121),Z4087⟩⟩,⟨⟨(R Z87 u74 74),(R u85 Z1475 85),Z2383,Z3353⟩,⟨(R (R Z534 u12 12) u15 15),(R u100 Z1750 100),(R Z2588 u122 122),Z3689⟩,⟨Z927,(R u37 Z1911 37),Z2806,Z3986⟩,⟨(R u85 Z1159 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3129,Z4116⟩⟩,⟨⟨(R u20 Z147 20),Z1532,(R u79 Z2417 79),Z3471⟩,⟨Z706,(R u100 Z1797 100),Z2636,Z3774⟩,⟨Z962,(R u37 Z1961 37),(R u56 Z2862 56),Z4016⟩,⟨(R u121 Z1265 121),(R (R Z2220 u75 75) u108 108),Z3187,Z4134⟩⟩,⟨⟨(R u79 Z331 79),Z1566,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3522⟩,⟨(R u79 (R Z773 u75 75) 79),(R u100 Z1860 100),(R u56 (R u20 Z2660 20) 56),Z3899⟩,⟨(R u85 Z1060 85),Z2020,(R u121 Z2939 121),Z4054⟩,⟨(R Z1336 u122 122),Z2329,(R (R (R Z3236 u59 59) u64 64) u191 191),Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4160,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1341,Z2341,Z3257⟩,⟨(R u79 Z346 79),(R u79 Z1595 79),Z2471,Z3560⟩,⟨(R u32 Z797 32),(R (R u100 Z1868 100) u108 108),(R u100 Z2681 100),Z3907⟩,⟨(R u85 Z1066 85),(R Z2033 u36 36),(R u121 Z2944 121),Z4059⟩⟩,⟨⟨(R u1 Z38 1),(R Z1393 u75 75),Z2370,Z3318⟩,⟨(R Z429 u137 137),(R u37 (R u1 Z1678 1) 37),Z2547,Z3644⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1894 101),(R u56 Z2767 56),(R Z3952 u14 14)⟩,⟨(R u85 Z1110 85),(R u121 Z2093 121),(R (R Z3099 u108 108) u122 122),Z4092⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1493 85),Z2394,Z3417⟩,⟨(R (R u76 (R (R Z615 u74 74) u75 75) 76) u108 108),Z1755,Z2594,Z3749⟩,⟨(R Z932 u84 84),(R u101 Z1935 101),(R u56 Z2815 56),Z3998⟩,⟨(R u85 Z1170 85),(R (R (R Z2169 u74 74) u108 108) u122 122),(R u121 Z3144 121),Z4122⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z1545,Z2425,Z3491⟩,⟨(R Z720 u74 74),Z1808,Z2644,Z3820⟩,⟨(R Z985 u84 84),(R u101 Z1985 101),(R u57 Z2923 57),Z4040⟩,⟨Z1282,(R u37 Z2281 37),(R Z3205 u122 122),Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4167,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1358,(R Z2353 u14 14),Z3261⟩,⟨Z386,(R u79 Z1599 79),(R Z2482 u108 108),Z3603⟩,⟨(R u79 Z807 79),(R u37 Z1874 37),(R u37 (R u21 Z2710 21) 37),Z3913⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u100 Z2048 100),(R u121 Z3028 121),Z4064⟩⟩,⟨⟨(R u1 Z45 1),(R u76 Z1436 76),Z2374,Z3323⟩,⟨Z469,(R u101 (R u65 Z1704 65) 101),(R (R Z2562 u58 58) u178 178),Z3651⟩,⟨(R u20 Z896 20),(R u101 Z1901 101),Z2778,(R Z3956 u14 14)⟩,⟨(R u21 Z1140 21),(R u121 Z2106 121),(R (R Z3104 u108 108) u122 122),Z4098⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1504 32),Z2409,Z3425⟩,⟨(R u79 Z645 79),Z1765,(R (R Z2615 u59 59) u179 179),Z3755⟩,⟨(R u20 Z942 20),(R u101 Z1939 101),Z2849,Z4007⟩,⟨(R u57 Z1239 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3167,Z4126⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R Z1550 u96 96),Z2429,Z3498⟩,⟨(R u79 Z758 79),(R u100 Z1845 100),(R u56 Z2648 56),Z3854⟩,⟨(R (R (R (R u20 Z1014 20) u24 24) u28 28) u148 148),(R u101 Z1996 101),(R u57 Z2927 57),Z4044⟩,⟨Z1305,(R u101 Z2304 101),(R Z3210 u122 122),Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2359,Z3293⟩,⟨Z403,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R Z2486 u108 108),Z3612⟩,⟨(R u76 Z814 76),(R u37 Z1880 37),(R u101 (R u85 Z2736 85) 101),(R Z3941 u14 14)⟩,⟨(R u21 Z1085 21),(R Z2061 u120 120),(R u121 Z3038 121),Z4084⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1456 21),Z2379,Z3328⟩,⟨Z528,(R Z1734 u36 36),Z2579,Z3666⟩,⟨Z901,(R u37 Z1907 37),Z2799,Z3983⟩,⟨(R u85 Z1156 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3112 57),Z4102⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1515 32),Z2414,Z3441⟩,⟨(R u79 Z660 79),(R Z1787 u36 36),(R (R Z2620 u59 59) u179 179),Z3767⟩,⟨(R u20 Z946 20),Z1958,(R Z2853 u120 120),Z4013⟩,⟨(R u57 Z1251 57),(R Z2217 u108 108),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4131⟩⟩,⟨⟨Z293,(R u32 Z1558 32),Z2444,Z3517⟩,⟨(R u79 Z770 79),(R u100 Z1854 100),(R u56 (R u20 Z2654 20) 56),Z3870⟩,⟨(R u21 Z1050 21),Z2009,(R u121 Z2936 121),Z4049⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2320 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1389,Z2366,(R (R Z3314 u96 96) u120 120)⟩,⟨(R u1 Z408 1),Z1659,Z2511,Z3637⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1889 101),Z2753,(R Z3947 u14 14)⟩,⟨(R u85 Z1106 85),(R u57 Z2074 57),Z3052,Z4088⟩⟩,⟨⟨Z88,(R u85 Z1481 85),Z2385,Z3357⟩,⟨(R u76 Z608 76),(R u100 Z1751 100),(R Z2589 u122 122),Z3703⟩,⟨Z928,(R u37 Z1913 37),(R u56 Z2811 56),Z3989⟩,⟨(R u85 Z1166 85),(R (R Z2164 u108 108) u122 122),(R u121 Z3132 121),Z4117⟩⟩,⟨⟨(R u20 Z153 20),Z1533,(R u79 Z2418 79),Z3473⟩,⟨Z713,(R u100 Z1798 100),Z2639,Z3810⟩,⟨Z980,(R u37 Z1969 37),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4034⟩,⟨(R u121 Z1268 121),(R (R Z2221 u75 75) u108 108),Z3198,Z4135⟩⟩,⟨⟨(R u79 Z334 79),Z1571,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3524⟩,⟨(R u79 Z774 79),(R u100 Z1863 100),(R u20 Z2662 20),Z3901⟩,⟨(R u85 Z1061 85),(R u56 Z2025 56),(R u121 Z2940 121),Z4055⟩,⟨(R (R Z1337 u74 74) u122 122),Z2330,Z3239,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4161,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1352,Z2343,Z3258⟩,⟨(R Z349 u69 69),(R u79 Z1596 79),Z2475,Z3598⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R (R u100 Z1869 100) u108 108),(R u100 Z2687 100),Z3908⟩,⟨(R u85 Z1068 85),(R u100 Z2042 100),(R (R u121 Z2945 121) u122 122),Z4060⟩⟩,⟨⟨(R u1 Z39 1),(R u76 Z1423 76),Z2371,Z3319⟩,⟨(R u65 Z449 65),(R u101 (R u65 Z1692 65) 101),Z2548,Z3645⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1895 101),(R u56 Z2768 56),(R Z3953 u14 14)⟩,⟨(R u85 Z1111 85),(R u121 Z2096 121),(R Z3100 u122 122),Z4093⟩⟩,⟨⟨(R u1 Z103 1),Z1496,Z2399,Z3418⟩,⟨(R (R u76 (R Z616 u75 75) 76) u108 108),Z1757,Z2606,Z3752⟩,⟨(R Z933 u84 84),(R u101 Z1936 101),Z2823,Z4000⟩,⟨(R u85 Z1171 85),Z2170,Z3155,Z4123⟩⟩,⟨⟨(R u76 Z178 76),Z1546,(R u79 Z2426 79),Z3493⟩,⟨Z721,Z1810,Z2645,Z3823⟩,⟨(R (R (R (R u20 Z1010 20) u24 24) u28 28) u148 148),(R u101 Z1986 101),(R u57 Z2924 57),Z4041⟩,⟨Z1288,(R u37 Z2284 37),(R Z3206 u122 122),Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2354 u14 14),Z3262⟩,⟨Z397,(R Z1601 u96 96),(R Z2483 u108 108),Z3606⟩,⟨(R u79 (R u76 Z808 76) 79),(R u37 Z1875 37),(R u37 (R u21 Z2716 21) 37),Z3915⟩,⟨Z1076,(R u100 Z2050 100),(R u121 Z3029 121),Z4081⟩⟩,⟨⟨(R u65 Z62 65),(R (R Z1442 u84 84) u96 96),Z2375,Z3325⟩,⟨Z479,Z1712,(R (R Z2563 u58 58) u178 178),Z3661⟩,⟨(R u20 Z897 20),(R u101 (R Z1904 u69 69) 101),Z2796,(R Z3958 u14 14)⟩,⟨(R u21 Z1142 21),Z2112,Z3105,Z4099⟩⟩,⟨⟨(R u65 Z118 65),Z1507,Z2411,Z3427⟩,⟨(R u79 Z647 79),Z1782,(R (R Z2616 u59 59) u179 179),Z3756⟩,⟨(R u20 Z943 20),(R u101 Z1940 101),Z2850,Z4008⟩,⟨(R u57 Z1242 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3168,Z4127⟩⟩,⟨⟨Z284,Z1553,Z2435,Z3501⟩,⟨(R u79 Z759 79),(R u100 Z1847 100),Z2649,Z3866⟩,⟨(R (R (R (R u20 Z1015 20) u24 24) u28 28) u148 148),(R u101 Z1997 101),(R u57 Z2928 57),Z4045⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2307 101),Z3211,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1369,Z2361,Z3296⟩,⟨Z404,(R (R (R u32 (R Z1630 u24 24) 32) u64 64) u160 160),(R Z2487 u108 108),Z3613⟩,⟨(R u76 Z816 76),(R u37 Z1882 37),(R u101 (R u85 Z2742 85) 101),(R Z3942 u14 14)⟩,⟨(R u85 Z1103 85),Z2064,(R u121 Z3039 121),Z4085⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1458 21),Z2380,Z3351⟩,⟨Z532,(R Z1735 u36 36),Z2583,Z3668⟩,⟨Z903,(R u37 Z1908 37),(R Z2802 u120 120),Z3984⟩,⟨(R u85 Z1157 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3117 57),Z4114⟩⟩,⟨⟨(R Z139 u75 75),Z1518,(R u79 Z2415 79),Z3469⟩,⟨(R Z669 u69 69),(R Z1788 u36 36),Z2626,Z3769⟩,⟨Z954,(R u37 Z1959 37),(R Z2855 u120 120),Z4014⟩,⟨(R u57 Z1254 57),(R (R Z2218 u75 75) u108 108),(R (R Z3183 u58 58) u190 190),Z4132⟩⟩,⟨⟨(R Z296 u69 69),(R u32 Z1560 32),Z2450,Z3519⟩,⟨(R u79 (R Z771 u75 75) 79),(R u100 Z1856 100),(R u20 Z2656 20),Z3871⟩,⟨(R u21 Z1057 21),Z2011,(R u121 Z2937 121),Z4051⟩,⟨Z1316,(R u101 Z2322 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4151⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1390 u75 75),Z2367,(R (R Z3315 u96 96) u120 120)⟩,⟨(R u1 Z414 1),(R u37 (R u1 Z1666 1) 37),(R u121 Z2516 121),Z3639⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1890 101),(R u56 Z2764 56),(R Z3948 u14 14)⟩,⟨(R u85 Z1107 85),(R u57 Z2076 57),Z3083,Z4089⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1482 85),Z2387,Z3359⟩,⟨(R u76 (R (R Z612 u74 74) u75 75) 76),(R u100 Z1752 100),(R Z2591 u122 122),Z3742⟩,⟨Z929,(R u101 Z1932 101),(R u56 Z2812 56),Z3991⟩,⟨(R u85 Z1167 85),(R (R (R Z2166 u74 74) u108 108) u122 122),(R u121 Z3137 121),Z4118⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1536,Z2420,Z3475⟩,⟨Z717,(R u100 Z1799 100),Z2641,Z3814⟩,⟨Z981,(R u37 Z1970 37),(R (R (R u56 (R Z2881 u24 24) 56) u64 64) u184 184),Z4036⟩,⟨(R u121 Z1271 121),(R Z2222 u75 75),Z3199,Z4136⟩⟩,⟨⟨(R u79 Z335 79),(R Z1579 u15 15),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3525⟩,⟨(R u79 (R Z775 u75 75) 79),(R (R u100 Z1865 100) u108 108),(R u56 (R u20 Z2665 20) 56),Z3902⟩,⟨(R u85 Z1062 85),Z2026,(R u121 Z2941 121),Z4056⟩,⟨(R (R Z1338 u74 74) u122 122),Z2332,Z3245,Z4157⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
