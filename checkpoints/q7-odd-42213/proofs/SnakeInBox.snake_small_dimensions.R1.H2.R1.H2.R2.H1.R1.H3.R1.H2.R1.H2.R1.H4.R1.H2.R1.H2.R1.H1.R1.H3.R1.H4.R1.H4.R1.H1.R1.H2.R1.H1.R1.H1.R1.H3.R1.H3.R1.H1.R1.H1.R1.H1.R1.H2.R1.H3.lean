import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2689889 : Store4 := (node (node (node (node (node (lf 57349) (lf 14832738501) (lf 16913490138) (lf 57349)) (node (lf 29138736029715) (lf 123709622509721) (lf 3178821) (lf 29138736029715)) (node (lf 12148056197) (lf 1153045214564942032) (lf 1474612) (lf 12148056197)) (node (lf 32988905898004) (lf 1639378441600868428) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 13221601413) (lf 16040730831) (lf 999534) (lf 13221601413)) (node (lf 12147957909) (lf 68725718556749) (lf 3211601) (lf 12147957909)) (node (lf 26940786647049) (lf 468429893160960036) (lf 123159664394326) (lf 26940786647049)) (node (lf 4094124083) (lf 7449927759) (lf 4094124083) (lf 4094124083))) (node (node (lf 1122313) (lf 132505178595473) (lf 3178761) (lf 1122313)) (node (lf 17593863929864) (lf 16980353237) (lf 3342701) (lf 17593863929864)) (node (lf 1941669) (lf 495453140528414758) (lf 1941669) (lf 1941669)) (node (lf 125908377247941) (lf 2023669) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 13758505101) (lf 5704810516) (lf 3260709) (lf 13758505101)) (node (lf 2214797329) (lf 14967070935) (lf 131951059927056) (lf 2214797329)) (node (lf 16174686353) (lf 7047274537) (lf 16174686353) (lf 16174686353)) (node (lf 647245) (lf 16980549861) (lf 647245) (lf 647245)))) (node (node (node (lf 9798992004) (lf 8707854109071898083468) (lf 68726792364093) (lf 9798992004)) (node (lf 46730922074117) (lf 123159866671256) (lf 3293509) (lf 46730922074117)) (node (lf 25841275035655) (lf 194620404039779) (lf 1736788) (lf 25841275035655)) (node (lf 1098979476296319124) (lf 16175177957) (lf 1098979476296319124) (lf 1098979476296319124))) (node (node (lf 1105927) (lf 16040845519) (lf 17249042672) (lf 1105927)) (node (lf 12147925125) (lf 139103322218715) (lf 3293533) (lf 12147925125)) (node (lf 468400752277372936) (lf 130307497435301) (lf 126458870415456) (lf 468400752277372936)) (node (lf 8389107765) (lf 16108085454) (lf 8389107765) (lf 8389107765))) (node (node (lf 22541666230281) (lf 132506252353681) (lf 3178773) (lf 22541666230281)) (node (lf 118759605084296) (lf 6510338139) (lf 3342703) (lf 118759605084296)) (node (lf 7449485359) (lf 9076870068535266394310) (lf 7449485359) (lf 7449485359)) (node (lf 116561924366468) (lf 2007219) (lf 116561924366468) (lf 116561924366468))) (node (node (lf 13892706439) (lf 9003002017000365523092) (lf 3227943) (lf 13892706439)) (node (lf 1351717) (lf 53332690051105) (lf 116558433779736) (lf 1351717)) (node (lf 3557187603) (lf 7584161833) (lf 3557187603) (lf 3557187603)) (node (lf 1695949) (lf 16443547829) (lf 1695949) (lf 1695949)))) (node (node (node (lf 4630585349) (lf 7449747535) (lf 68726725247036) (lf 4630585349)) (node (lf 10182981059645083369476) (lf 9224371956933029675162) (lf 3293511) (lf 10182981059645083369476)) (node (lf 1324114368627269638) (lf 59930162520133) (lf 1884262) (lf 1324114368627269638)) (node (lf 1515687) (lf 16980484325) (lf 1515687) (lf 1515687))) (node (node (lf 319495) (lf 62128917192783) (lf 3195139) (lf 319495)) (node (lf 5838675987) (lf 16980353243) (lf 3318163) (lf 5838675987)) (node (lf 8560081976655523119240) (lf 9003056068993060733092) (lf 131956697071716) (lf 8560081976655523119240)) (node (lf 491568) (lf 508967238281003056) (lf 491568) (lf 491568))) (node (node (lf 92918464454791) (lf 14698586323) (lf 3326229) (lf 92918464454791)) (node (lf 14832328853) (lf 6376087639) (lf 83572547584016) (lf 14832328853)) (node (lf 62125695688745) (lf 9076870068535266164902) (lf 62125695688745) (lf 62125695688745)) (node (lf 56630687883271) (lf 2023603) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 936845489248256140) (lf 6308945990) (lf 3244331) (lf 936845489248256140)) (node (lf 55528894275589) (lf 53332622934048) (lf 138548666662936) (lf 55528894275589)) (node (lf 1466515) (lf 132506789388457) (lf 1466515) (lf 1466515)) (node (lf 1679437) (lf 2023639) (lf 1679437) (lf 1679437)))) (node (node (node (lf 9463472261) (lf 7449862223) (lf 1153060609606910172) (lf 9463472261)) (node (lf 12147925139) (lf 68725718605909) (lf 3244363) (lf 12147925139)) (node (lf 15503515783) (lf 57731139018789) (lf 125358553464916) (lf 15503515783)) (node (lf 12416622745) (lf 7584211047) (lf 12416622745) (lf 12416622745))) (node (node (lf 13355786375) (lf 12396644407632502292496) (lf 3293443) (lf 13355786375)) (node (lf 1253401) (lf 15101305037) (lf 3309923) (lf 1253401)) (node (lf 19998916654) (lf 61029942616135) (lf 19998916654) (lf 19998916654)) (node (lf 1613893) (lf 1007715) (lf 1613893) (lf 1613893))) (node (node (lf 92919001325701) (lf 1744981) (lf 3326231) (lf 92919001325701)) (node (lf 14765211788) (lf 15101321435) (lf 116557896908816) (lf 14765211788)) (node (lf 7583703081) (lf 7047274597) (lf 7583703081) (lf 7583703081)) (node (lf 118211393151111) (lf 1859795) (lf 118211393151111) (lf 118211393151111))) (node (node (lf 417811) (lf 1108007568621101254) (lf 3309875) (lf 417811)) (node (lf 12148088997) (lf 141302345474265) (lf 123156577386536) (lf 12148088997)) (node (lf 33538661720085) (lf 68727060930661) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241755205) (lf 8389615675) (lf 6241755205) (lf 6241755205))))) (node (node (node (node (lf 155653) (lf 15906480325) (lf 2072701) (lf 155653)) (node (lf 46730922074131) (lf 123709622493337) (lf 3195205) (lf 46730922074131)) (node (lf 15369412773) (lf 1153045214430691536) (lf 116560312827956) (lf 15369412773)) (node (lf 101716973625493) (lf 1639378441399468108) (lf 101716973625493) (lf 101716973625493))) (node (node (lf 11074183301) (lf 14027448463) (lf 999518) (lf 11074183301)) (node (lf 14295441557) (lf 12839366271999406669900) (lf 3178845) (lf 14295441557)) (node (lf 216195324652584968) (lf 486445941139210276) (lf 126458199326806) (lf 216195324652584968)) (node (lf 4094124085) (lf 7449927727) (lf 4094124085) (lf 4094124085))) (node (node (lf 22541666164743) (lf 132506252353741) (lf 3211529) (lf 22541666164743)) (node (lf 101165338624136) (lf 16980353229) (lf 3211631) (lf 101165338624136)) (node (lf 1941645) (lf 468430992672604198) (lf 1941645) (lf 1941645)) (node (lf 117111747289221) (lf 2056437) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 1679501) (lf 9003002018649834406084) (lf 3309861) (lf 1679501)) (node (lf 6509830169) (lf 14967038159) (lf 138548129792016) (lf 6509830169)) (node (lf 132503030800529) (lf 7584161893) (lf 132503030800529) (lf 132503030800529)) (node (lf 745549) (lf 16980549845) (lf 745549) (lf 745549)))) (node (node (node (lf 1089541) (lf 1695823) (lf 68727664902236) (lf 1089541)) (node (lf 46732801155093) (lf 6376104027) (lf 3342661) (lf 46732801155093)) (node (lf 56628003282983) (lf 15504023779) (lf 1753174) (lf 56628003282983)) (node (lf 9002839869819446395028) (lf 139104396091597) (lf 9002839869819446395028) (lf 9002839869819446395028))) (node (node (lf 73735) (lf 14966972559) (lf 17248944352) (lf 73735)) (node (lf 14295408773) (lf 15101305051) (lf 3342685) (lf 14295408773)) (node (lf 468400752277356552) (lf 9003074085041039229124) (lf 131956428636256) (lf 468400752277356552)) (node (lf 1423205656064114740) (lf 1974385) (lf 1423205656064114740) (lf 1423205656064114740))) (node (node (lf 9739988966106397196292) (lf 1080987069898670284) (lf 3227925) (lf 9739988966106397196292)) (node (lf 1269907) (lf 53332690001999) (lf 3252619) (lf 1269907)) (node (lf 7449468967) (lf 9076870068535266394278) (lf 7449468967) (lf 7449468967)) (node (lf 125358017388676) (lf 2056439) (lf 125358017388676) (lf 125358017388676))) (node (node (lf 113259362508934) (lf 9003002018649834291348) (lf 3309863) (lf 113259362508934)) (node (lf 29139809902597) (lf 53332689952801) (lf 123155503644696) (lf 29139809902597)) (node (lf 1378133375302656018) (lf 132506789404901) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 1794253) (lf 16443416757) (lf 1794253) (lf 1794253)))) (node (node (node (lf 2483200005) (lf 6375989319) (lf 9445872513900345131228) (lf 2483200005)) (node (lf 10268876947) (lf 1810525) (lf 3342663) (lf 10268876947)) (node (lf 11342766215) (lf 59930162520101) (lf 1966192) (lf 11342766215)) (node (lf 2023609) (lf 15906676941) (lf 2023609) (lf 2023609))) (node (node (lf 581639) (lf 53331750412305) (lf 3227907) (lf 581639)) (node (lf 5838675975) (lf 139103322218709) (lf 3342687) (lf 5838675975)) (node (lf 8560118005452542083208) (lf 9003074083391570215076) (lf 131956831289446) (lf 8560118005452542083208)) (node (lf 491552) (lf 508967238012370992) (lf 491552) (lf 491552))) (node (node (lf 92919001325703) (lf 14295916691) (lf 3211543) (lf 92919001325703)) (node (lf 14832328845) (lf 6376054863) (lf 92368640737296) (lf 14832328845)) (node (lf 3288719377) (lf 9076870067985174806694) (lf 3288719377) (lf 3288719377)) (node (lf 1468220762757849094) (lf 2056419) (lf 1468220762757849094) (lf 1468220762757849094))) (node (node (lf 936845489248256136) (lf 999917878962176198) (lf 3309867) (lf 936845489248256136)) (node (lf 1315079681179164676) (lf 53332622835744) (lf 98967321215016) (lf 1315079681179164676)) (node (lf 1482805) (lf 131957033582760) (lf 1482805) (lf 1482805)) (node (lf 5436448837) (lf 2056315) (lf 5436448837) (lf 5436448837)))) (node (node (node (lf 10000343173) (lf 4058707078566841466894) (lf 1139548161054703836) (lf 10000343173)) (node (lf 14295408787) (lf 53332555767885) (lf 3260747) (lf 14295408787)) (node (lf 126455112851590) (lf 59930162274341) (lf 126458065109076) (lf 126455112851590)) (node (lf 12416524441) (lf 62129856897103) (lf 12416524441) (lf 12416524441))) (node (node (lf 11208351879) (lf 12396716465226540220432) (lf 3318163) (lf 11208351879)) (node (lf 2214797333) (lf 16980386013) (lf 3178861) (lf 2214797333)) (node (lf 1450149) (lf 61029808365607) (lf 1450149) (lf 1450149)) (node (lf 55531042086981) (lf 1007667) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 92919001391241) (lf 51132995510293) (lf 3326241) (lf 92919001391241)) (node (lf 14765162636) (lf 123710025162959) (lf 117657408552976) (lf 14765162636)) (node (lf 7583703057) (lf 57731273498665) (lf 7583703057) (lf 7583703057)) (node (lf 127008023044231) (lf 1859763) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 10403094675) (lf 1108007568553951430) (lf 3178813) (lf 10403094675)) (node (lf 11342749829) (lf 141302345441489) (lf 125355600674856) (lf 11342749829)) (node (lf 32988906012708) (lf 62129722662989) (lf 32988906012708) (lf 32988906012708)) (node (lf 7315497029) (lf 1007707) (lf 7315497029) (lf 7315497029))))) (node (node (node (node (lf 155655) (lf 13758931085) (lf 68727732019293) (lf 155655)) (node (lf 46732801122323) (lf 119311374647448) (lf 3227973) (lf 46732801122323)) (node (lf 125906229436549) (lf 1859683) (lf 123157382692916) (lf 125906229436549)) (node (lf 828761849185206420) (lf 139104396091621) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 13221666949) (lf 14966972615) (lf 901214) (lf 13221666949)) (node (lf 99516071190661) (lf 12839492374438441861196) (lf 3195229) (lf 99516071190661)) (node (lf 468400752277372964) (lf 130307766132933) (lf 138552827412566) (lf 468400752277372964)) (node (lf 8389107771) (lf 13503521126143398363182) (lf 8389107771) (lf 8389107771))) (node (node (lf 13745036271621) (lf 123709085556881) (lf 3293449) (lf 13745036271621)) (node (lf 118757524668552) (lf 1826911) (lf 3285391) (lf 118757524668552)) (node (lf 129754184581260) (lf 495453140528185382) (lf 129754184581260) (lf 129754184581260)) (node (lf 125907840311429) (lf 2007267) (lf 125907840311429) (lf 125907840311429))) (node (node (lf 9731956871) (lf 8117540287063797563540) (lf 3326245) (lf 9731956871)) (node (lf 6509830161) (lf 1843297) (lf 98966247473176) (lf 6509830161)) (node (lf 1466419) (lf 62129454227497) (lf 1466419) (lf 1466419)) (node (lf 745551) (lf 16980549813) (lf 745551) (lf 745551)))) (node (node (node (lf 1409359877) (lf 5436465223) (lf 68727664902204) (lf 1409359877)) (node (lf 46732801122309) (lf 8255152219) (lf 3211591) (lf 46732801122309)) (node (lf 56627600613383) (lf 1876069) (lf 1835104) (lf 56627600613383)) (node (lf 1098977826827436180) (lf 16980517101) (lf 1098977826827436180) (lf 1098977826827436180))) (node (node (lf 2617319431) (lf 8781650092566125265038) (lf 3162371) (lf 2617319431)) (node (lf 14295670933) (lf 139103053766869) (lf 3211615) (lf 14295670933)) (node (lf 128105521225897) (lf 9003074085041039229092) (lf 138553498501216) (lf 128105521225897)) (node (lf 4094042145) (lf 62129856946225) (lf 4094042145) (lf 4094042145))) (node (node (lf 9740061023700435124228) (lf 1080978823360118928) (lf 3277077) (lf 9740061023700435124228)) (node (lf 1794203) (lf 6510338135) (lf 3187075) (lf 1794203)) (node (lf 1450033) (lf 8781695141208057757862) (lf 1450033) (lf 1450033)) (node (lf 1630279) (lf 2023651) (lf 1630279) (lf 1630279))) (node (node (lf 792713258540826760) (lf 1761367) (lf 3162411) (lf 792713258540826760)) (node (lf 55528894308389) (lf 53332622934096) (lf 125354526933016) (lf 55528894308389)) (node (lf 1482931) (lf 128108608659625) (lf 1482931) (lf 1482931)) (node (lf 1794255) (lf 16577781975) (lf 1794255) (lf 1794255)))) (node (node (node (lf 4630683653) (lf 7449731143) (lf 1153060609606975724) (lf 4630683653)) (node (lf 99516071190675) (lf 53332555817045) (lf 3162443) (lf 99516071190675)) (node (lf 15503532199) (lf 55531981545509) (lf 2064508) (lf 15503532199)) (node (lf 135252279705766) (lf 16980484301) (lf 135252279705766) (lf 135252279705766))) (node (node (lf 4765048839) (lf 62128917192781) (lf 3252619) (lf 4765048839)) (node (lf 152833727021062) (lf 15101305045) (lf 3162467) (lf 152833727021062)) (node (lf 8560118009301034123400) (lf 9003074085041038983332) (lf 138553901154406) (lf 8560118009301034123400)) (node (lf 393248) (lf 508966138500743216) (lf 393248) (lf 393248))) (node (node (lf 84122371432581) (lf 14698602707) (lf 3277079) (lf 84122371432581)) (node (lf 120956615032972) (lf 12913153249393756520526) (lf 98965710602256) (lf 120956615032972)) (node (lf 7583703087) (lf 1908841) (lf 7583703087) (lf 7583703087)) (node (lf 1468229558850871302) (lf 2056403) (lf 1468229558850871302) (lf 1468229558850871302))) (node (node (lf 936845489248239752) (lf 1108007568621101266) (lf 3326251) (lf 936845489248239752)) (node (lf 1315106069458231300) (lf 53332488618016) (lf 1376296) (lf 1315106069458231300)) (node (lf 33538661834789) (lf 131957033566376) (lf 33538661834789) (lf 33538661834789)) (node (lf 6241787981) (lf 1024123) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 11074084997) (lf 14027448519) (lf 1153060609204256988) (lf 11074084997)) (node (lf 117110136283283) (lf 68725987057749) (lf 3293515) (lf 117110136283283)) (node (lf 1384489) (lf 486445941139456068) (lf 131955623329876) (lf 1384489)) (node (lf 101716973658265) (lf 7584211023) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 13356032135) (lf 132506252353743) (lf 3326211) (lf 13356032135)) (node (lf 1677893641) (lf 139103053717709) (lf 3195245) (lf 1677893641)) (node (lf 1941681) (lf 61029808136231) (lf 1941681) (lf 1941681)) (node (lf 55531042021381) (lf 811059) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 9731940485) (lf 6174711876) (lf 3178789) (lf 9731940485)) (node (lf 1269903) (lf 15101321431) (lf 123154966773776) (lf 1269903)) (node (lf 11879653521) (lf 7584161895) (lf 11879653521) (lf 11879653521)) (node (lf 117661570228358) (lf 1728691) (lf 117661570228358) (lf 117661570228358))) (node (node (lf 945853788618653843) (lf 123709622509781) (lf 3244349) (lf 945853788618653843)) (node (lf 15369314469) (lf 1013431976714764496) (lf 126455112319016) (lf 15369314469)) (node (lf 32988906012692) (lf 68726792429645) (lf 32988906012692) (lf 32988906012692)) (node (lf 7315628109) (lf 1007675) (lf 7315628109) (lf 7315628109))))) (node (node (node (node (lf 141838207991812) (lf 15906611405) (lf 68727731888189) (lf 141838207991812)) (node (lf 29138736029701) (lf 123159866687640) (lf 3260741) (lf 29138736029701)) (node (lf 1368103) (lf 6913040483) (lf 131953475846196) (lf 1368103)) (node (lf 1098979476296319140) (lf 132507057823949) (lf 1098979476296319140) (lf 1098979476296319140))) (node (node (lf 13221798021) (lf 16040714439) (lf 141304224686305) (lf 13221798021)) (node (lf 117110136316053) (lf 12839492372788973043788) (lf 3277149) (lf 117110136316053)) (node (lf 468396903785332744) (lf 130307766132901) (lf 125359358771296) (lf 468396903785332744)) (node (lf 68723570860085) (lf 132507192058063) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 22541666164741) (lf 132505178579089) (lf 3326217) (lf 22541666164741)) (node (lf 118759605084308) (lf 53332690034775) (lf 3309935) (lf 118759605084308)) (node (lf 3288719399) (lf 128108608413863) (lf 3288719399) (lf 3288719399)) (node (lf 125908377182341) (lf 2007251) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 13892722831) (lf 9003002018649834406036) (lf 3211559) (lf 13892722831)) (node (lf 1297089471455625232) (lf 53332690051153) (lf 1245208) (lf 1297089471455625232)) (node (lf 3959857203) (lf 7047258153) (lf 3959857203) (lf 3959857203)) (node (lf 181425459019852) (lf 16443547861) (lf 181425459019852) (lf 181425459019852)))) (node (node (node (lf 2483101701) (lf 6376005711) (lf 68727664771132) (lf 2483101701)) (node (lf 10182836929063844724740) (lf 16846119067) (lf 3227975) (lf 10182836929063844724740)) (node (lf 1324083581899038726) (lf 57731139264581) (lf 1867876) (lf 1324083581899038726)) (node (lf 1098979476296204436) (lf 139104127590605) (lf 1098979476296204436) (lf 1098979476296204436))) (node (node (lf 4764803079) (lf 1712209) (lf 3187075) (lf 4764803079)) (node (lf 117110136283269) (lf 14832853205) (lf 3244383) (lf 117110136283269)) (node (lf 128105521160329) (lf 8707908163813707907236) (lf 126459138850916) (lf 128105521160329)) (node (lf 4026925088) (lf 508967238281003088) (lf 4026925088) (lf 4026925088))) (node (node (lf 84122371432583) (lf 14430150867) (lf 3293461) (lf 84122371432583)) (node (lf 10403094669) (lf 6510338127) (lf 3219847) (lf 10403094669)) (node (lf 3288719401) (lf 9076843046387410583718) (lf 3288719401) (lf 3288719401)) (node (lf 56630687948871) (lf 2023635) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 936828446616682632) (lf 6376054855) (lf 3195179) (lf 936828446616682632)) (node (lf 55528088969221) (lf 436900847076114464) (lf 126454038577176) (lf 55528088969221)) (node (lf 12148170899) (lf 132506789404841) (lf 12148170899) (lf 12148170899)) (node (lf 14631420108) (lf 2023655) (lf 14631420108) (lf 14631420108)))) (node (node (node (lf 4630814725) (lf 5302181903) (lf 1153060609606975708) (lf 4630814725)) (node (lf 117108257235091) (lf 68725987057755) (lf 3195211) (lf 117108257235091)) (node (lf 127004935774343) (lf 59930430971973) (lf 123159530176596) (lf 127004935774343)) (node (lf 12416622761) (lf 1957999) (lf 12416622761) (lf 12416622761))) (node (node (lf 11208302727) (lf 53331750395921) (lf 3260675) (lf 11208302727)) (node (lf 152837887770630) (lf 139103322218701) (lf 3228003) (lf 152837887770630)) (node (lf 483375) (lf 1892455) (lf 483375) (lf 483375)) (node (lf 4026925088) (lf 141303419314385) (lf 4026925088) (lf 4026925088))) (node (node (lf 92918464454789) (lf 14430134419) (lf 3293463) (lf 92918464454789)) (node (lf 14765211796) (lf 123710025195735) (lf 1179664) (lf 14765211796)) (node (lf 3288670225) (lf 62129454243941) (lf 3288670225) (lf 3288670225)) (node (lf 127008023109831) (lf 2056371) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 172051) (lf 1108004270019068102) (lf 3227955) (lf 172051)) (node (lf 1315106070263537668) (lf 141302345490649) (lf 116559507521576) (lf 1315106070263537668)) (node (lf 33538661834773) (lf 1941613) (lf 33538661834773) (lf 33538661834773)) (node (lf 7315529805) (lf 8389615707) (lf 7315529805) (lf 7315529805)))) (node (node (node (lf 13221568645) (lf 14966989007) (lf 8188182622) (lf 13221568645)) (node (lf 10268876933) (lf 68725987057741) (lf 3342667) (lf 10268876933)) (node (lf 26940786663461) (lf 486445941139456036) (lf 138552693194836) (lf 26940786663461)) (node (lf 101716906541208) (lf 7584210991) (lf 101716906541208) (lf 101716906541208))) (node (node (lf 891803995215036551) (lf 123709085573265) (lf 3350935) (lf 891803995215036551)) (node (lf 2214797321) (lf 14832804045) (lf 3309933) (lf 2214797321)) (node (lf 1351821) (lf 495453140528414790) (lf 1351821) (lf 1351821)) (node (lf 1459221259950268420) (lf 8188084274) (lf 1459221259950268420) (lf 1459221259950268420))) (node (node (lf 1187981) (lf 6174711828) (lf 3227941) (lf 1187981)) (node (lf 14899429518) (lf 15101321423) (lf 125353990062096) (lf 14899429518)) (node (lf 16174686377) (lf 62129454243881) (lf 16174686377) (lf 16174686377)) (node (lf 126457663250566) (lf 9224480056518695862450) (lf 126457663250566) (lf 126457663250566))) (node (node (lf 1220629) (lf 119311441764505) (lf 3350935) (lf 1220629)) (node (lf 125906229469349) (lf 1153045214564942040) (lf 131952670539816) (lf 125906229469349)) (node (lf 29140413874196) (lf 1639371844329701452) (lf 29140413874196) (lf 29140413874196)) (node (lf 15906513101) (lf 16980599003) (lf 15906513101) (lf 15906513101))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14de0e782cb04e1 0x6160c283c9031d 0x108a080c0a90202 0xf0c20c418f87ea) (w 0x22c0be43c3883a 0xcbc1e283348793 0xf441ed834a865f 0x10661cc8420866b)) (q (w 0x99c1c280250395 0xf8c1ff841304c6 0xf1c132441d84a2 0xfd4207426584d6) (w 0x9cc1e7827884d7 0x9e6183833e84e7 0x142229cc4cf092d 0x142a29dc50d0506))) (q (q (w 0x107a29ec50d0502 0xb7413a453f87ea 0x150e1fa84208a83 0x6222a2c3590a4d) (w 0x29c280454787a2 0xe141e140a78a12 0x10ee21d84568a93 0x115e1f283e30a05)) (q (w 0x79c23984b10939 0x44c0ca454b8272 0x85e10b82708a9b 0x11d22a7c3e5082d) (w 0xc8223ac139087e 0x66c2794551877a 0x10fc22c44f38332 0xb0c1c583c288b3)))) (q (q (q (w 0x5c4065807c8aa7 0x6222abc09b0aab 0x156e056855982da 0xc1c190455d87c6) (w 0x15861bb83c28abf 0x108a2b1c2dd04e5 0xf740ca456587f6 0x11cc09c4567879e)) (q (w 0x15a61cc842488e7 0x15ae1838399067d 0x6222b6c3f10329 0x222b7c16d07ca) (w 0x15ce04f85718126 0x15d60f385390985 0x132c2194577874a 0x15ee00384710af3))) (q (q (w 0x79c00385790931 0x15f626584988af3 0xa422bfc2cd04e1 0x10f22c0c0cd0562) (w 0x5bc03e443d887e 0x9740dc832a887f 0x161604c856e8b07 0xd942c3c0ed0249)) (q (w 0x1626054856e86cb 0xf7a2c5c3f50815 0x10cc003458d87fe 0x6a42074433886a) (w 0x163e0fd840a886b 0x143a2c8c16d030d 0x15ec09c4593837a 0x165608185908af7))))) (q (q (q (q (w 0x10d40d483bb02f9 0x11c623881388b2f 0x79a2ccc11509e9 0x5641b244998932) (w 0x166e045817e86cb 0x108a2cec3910659 0xa6c12e459f8776 0x10bc21680068b43)) (q (w 0x10be06681ee885b 0x102a2d1c1c70661 0x21c06045a586f2 0x16a606580d68b4f) (w 0x103a2d5c05f00e1 0x58403845ad8776 0x155e12985568b5f 0x12b22d8c24f04e9))) (q (q (w 0x6da256c1e70a72 0x6e4132453982ae 0x87610e82fc8b67 0x16d60bf83bd063d) (w 0x16de1f8825704ed 0xd022dcc04909ad 0x133c24145bb860e 0x16f601e81948907)) (q (w 0x152a2dfc2270751 0x31a2e0c3a10746 0x16c22e1c0c90036 0x740c245b184fa) (w 0xd84288401b8036 0x17161c28414803b 0x63a2e3c039069d 0x10f400345c9858a)))) (q (q (q (w 0xda41b38530887b 0x173608c81948b97 0x173e1f481050315 0xd0a2e8c3990761) (w 0xec03645d3860e 0xacc133403b806e 0xd2618583488bab 0x6fc0f3857d0909)) (q (w 0x175e1b485128afb 0x168a2cec3e10b39 0xb4c10b45a387ce 0x10e621c8006842f) (w 0x1a218c431000d 0x11b409c4007886e 0x4e62378138886f 0x5aa236c47702d5))) (q (q (w 0x12540f3416b88f2 0x11de24b81e688df 0x79a23cc49b03cd 0x127c0f34495893a) (w 0x125e25b830883cf 0xc2224dc4b90611 0x133421b4309896a 0x11be266846e886f)) (q (w 0x1292184c4cd0611 0x133c25e449d899e 0x10c62678430893f 0x11da09cc4cf0271) (w 0x132c2254477899e 0x117e265845e8897 0x1212234c4cb08d1 0x132c24744858996)))))) (q (q (q (q (q (w 0x11b6265846c891f 0x118224bc4cb092d 0x13142434461898a 0x1e2628006890f) (w 0x111223cc4c508f1 0x12c422744458962 0x12262588488889f 0x12a2248c4b10921)) (q (w 0x12c421c44a58962 0x125625884948873 0x111a232c47f08c9 0x11fc228444788fe) (w 0x116e23f845a88a3 0x16d220ec1eb0839 0x3b4191447f81da 0x3b42a8817a8953))) (q (q (w 0x12d61b3850e8963 0x12de0b481670af5 0x12e60c0817d01d6 0x45425ec3ef069d) (w 0x99c1ea8416898b 0x56c0da44cb87c6 0x13361b1850e82b7 0x133e1ac83630a65)) (q (w 0x14ce2b381130011 0x6522a8c0ed02f5 0x61a01dc3f10076 0x4fc06d45678046) (w 0xbd22ecc1850b6b 0x4342bd45db846a 0x11ec0d545dd8216 0xb242b2447b886e)))) (q (q (q (w 0x8c411a81e68bbf 0x17861bd81e6846b 0x36a2f1c0990011 0x19c0f745e580be) (w 0x1c22a80b68bcf 0xb8412a85808bd3 0x95c03e458187fe 0x17ae04c80cb02de)) (q (w 0x17b624a84bf0705 0x982188c311077d 0xa5412e45ef80fe 0xa5416482f08be3) (w 0x17d614a82f08be7 0x36a2edc29b0bb5 0xb1421145f78286 0x17ee160841a8bf3))) (q (q (w 0x1942fec05f00d9 0x180607181b48bff 0x840e5460382b2 0x36c1348205840a) (w 0x103a302c3eb015a 0x524210460787f2 0x182e0a484248c13 0x632306c4770941)) (q (w 0xc4093460f82da 0xf5413a46118086 0x12ec1c046138796 0x185e0fb861588de) (w 0x55c11d85f30c19 0xbd4178820f0376 0x186630180e304ba 0x24211dc60d0475))))) (q (q (q (q (w 0x8ea306c42d0892 0x75c0f7461b841e 0xc1c1ef851107fe 0x5b418e827b060a) (w 0x93c0f881f307e2 0xf94284823b0c2e 0xb2410782c50c06 0xbd4178861902ae)) (q (w 0xe94210423b81c6 0x8ee11d8514860b 0xdf4164861b05e9 0xe9230bc3f50816) (w 0xcc21083130686 0x20c05b86110062 0x182430b80490182 0x1254263847908aa))) (q (q (w 0xfd4205837d0592 0x242189c2f5041e 0x112422a80b70002 0x30403b846f08f2) (w 0x83c0b986170092 0x102c1be82c905ea 0xc4e301831307ea 0x181a1bec1bb04b9)) (q (w 0x38c18944c7834a 0x38c178423b8476 0xd0a11dc23b0627 0x51c2dd46078066) (w 0x22406046118292 0xc1c18f4617808e 0x186e10c833e8c33 0xc4303461d8426)))) (q (q (q (w 0x7e40fe83228c0f 0x6341eb84168c3f 0x7f430a462187ca 0x30403f860e8c47) (w 0x189607180e90242 0x130c182462787ca 0xc7c30c83b908ee 0x188c31383058c3e)) (q (w 0x8ec301828b059e 0x177c3114627829e 0xc7c1dc84228c47 0x84421246238c46) (w 0x189c17986250c46 0x38c11d860307ca 0x18961fe84228c47 0xc72311c6230a29))) (q (q (w 0xc1c303462783fa 0x18ae12782688c53 0xb3c1798211083d 0x24423784488c5b) (w 0x48407780c100ee 0xc1420481b28123 0x5cc071862d0122 0x182414b829f053a)) (q (w 0x9c004409187ea 0x8ec0488622860b 0x49a048c50f0c06 0x2b4307423b8026) (w 0x188e03c83be8c07 0x183a048c0910369 0x38c04845b58b6a 0x18be0f9825c8123))))))) (q (q (q (q (q (q (w 0x1082318c3fd0841 0x12fc1bf4633872e 0x13241d24635892a 0x18e614e82f08c6f) (w 0x24628584b50121 0x11ca31dc1a50365 0x18942a5463d829e 0x97418b840a8c7f)) (q (w 0xb3c16484948c83 0xb3c16484988c87 0x191e17181ee8c8b 0x622324c29d04b9) (w 0x95c00445678ace 0x193603080da8c97 0x1b2327c0ad0311 0x8841d4465180ca))) (q (q (w 0x19560cb84fa8ca7 0x72a32bc0ad0319 0x187417946598406 0x196e01a81d28c3b) (w 0xdfc0df8489097d 0xcfa32ec25f002a 0x187630e8211041a 0xdfa32fc1a90819)) (q (w 0x2d2330c4370976 0x37a003c00708aa 0x1ae0f682d900d6 0x104a0f6c2b304c9) (w 0x32c0044413870a 0x17361f785cc88ab 0x171a2a0c2810a81 0xd8c27f45c7806e)))) (q (q (q (w 0x13c004466389f6 0x9d411281de8ccb 0x19061fa864083bf 0x199e2168481037d) (w 0x1742334c3910835 0x40c196466b86ba 0xa7413543898712 0x19be185832c8cdb)) (q (w 0x19c604f80550185 0x97a339c24f04ed 0x85c10d46758116 0x86e15983c2842f) (w 0x97a2f1c0a90bc5 0x9413346778516 0x4140c6467984c6 0x87616d821c8cf7))) (q (q (w 0x17ea194c32904d1 0xf8c2ea45fb87c6 0x36c00c80c48cfb 0x89413b4019813e) (w 0x55c0da422584ea 0x19fe0ec827284ef 0x9ea340c0a30189 0xf84209468383b2)) (q (w 0x1a161cc85428827 0x19fa343c25304cd 0xf842e2467f85b6 0x1a2612a82748b8b) (w 0x1d2345c1590765 0xcba346c24700c2 0xb8413a468f81d2 0x109c2a4469184aa))))) (q (q (q (q (w 0xacc1f182628d27 0x1a5e08a81948d2b 0x62a34cc2930835 0x4420c5c16d07d2) (w 0x3fc0c5469b88d2 0x76c325418b832e 0x192e1f6827304ea 0xcfc1a1814b021d)) (q (w 0x1a7618584c48687 0x10f234fc0bf05e5 0x10fa350c085011a 0x5f221fc253013a) (w 0x57409844b7896e 0x9ca07dc05701f6 0xe4c19946a38502 0x1a761b6869c8727))) (q (q (w 0x1572352c20d03a9 0xf1c03e455d832e 0x1a6634c825c8d4f 0x1032354c2030391) (w 0x14c06146ab86fe 0x1abe1ea82688d5b 0xc0a2d9c07f0b65 0x7d4153421f843e)) (q (w 0xc4e1668312854f 0x174a358c20d0afd 0x9c0e445d386b2 0xe341e146b38586) (w 0xf8c13e85d48d6b 0xf9c10245d5849e 0x81613380db04ca 0x18a235bc3590b75)))) (q (q (q (w 0xfa42ca46b986b2 0x1aee1f886728b2b 0x1ab22a6c3f10a99 0xab420e46bd8336) (w 0xd5e1ab856a855b 0xdf220ec3590c31 0xfac327456b8542 0xd341e683508c9f)) (q (w 0xd46150862e869b 0xf361b083670a5d 0x18be14a829b03cd 0x1afe18380ed0641) (w 0xca2360c2bb0a91 0x105c1e1862107aa 0x1962194c0ad0582 0xf0c1ea8269004e))) (q (q (w 0xb04056854f0c42 0x7427a402787c6 0x18862dc84e68a9f 0xf0a32cc3590d7d) (w 0x3c40bf46bf8bee 0x43402181268d87 0x80e10183c28d8b 0x7ba363c28505fd)) (q (w 0x15e2154c2a9056e 0xade13880b1039e 0x97218ec37b0639 0x23a2bcc2a10b1e) (w 0x144a2c7c42d0892 0x87c17f46c9899a 0x1b2e15d841a843f 0x1b3612182b90601)))))) (q (q (q (q (q (w 0x11fa367c27d0d29 0xb4420f46d18116 0x124c0ea46d387f6 0xb44169854a8dab) (w 0xf260b383c88daf 0x1b66122823f03dd 0x1b6e17981f505e1 0xa9e1538479094d)) (q (w 0xc2c08a836d0695 0x10b621684408dbb 0x110607a843908c5 0x43e2388469021d) (w 0x109236fc2d30849 0xac40f746e1859a 0xfc413a42b18586 0x80410146e384ae))) (q (q (w 0x80e076817e8403 0xa8e23784a30545 0x5ec0be80130881 0x1b960cb85908883) (w 0x1262373c0770b1d 0xe92374c2cb058e 0x6642e743a58292 0x7fc17e45cf814a)) (q (w 0xfbc34b4207840e 0x1bae166818e8d2f 0x7520eec03903b9 0x1b52376c499091e) (w 0x1ec00446d5887a 0x1bbe15a830080f7 0x11d2367c24f0d9d 0x5a42ee46f18346)))) (q (q (q (w 0x6942a546f382ce 0x10b6216804a8deb 0x102a37bc45f08e1 0x61a1fbc3f70532) (w 0x1a0c3c3c107a2 0xfd420643d1810a 0x3bc0de83208817 0x4340e885d281df)) (q (w 0x174e044857c821b 0x1be605880b30879 0x98237dc0dd00d9 0x129c15246fd8372) (w 0x1bfe0fc847988f2 0x16c20fac1f50769 0x55c0d845b187e2 0x1c0e10a81e68e03))) (q (q (w 0xd02382c2b504c9 0x39413b47078772 0x75410a83b284ef 0x2cc218848d0d4a) (w 0x79a246c2710162 0x83c1d947098df2 0x19dc384870b8432 0x1c3e070815a8e1b)) (q (w 0x9840fc870d0919 0x2ec0da448d84be 0x1c4601581288e1b 0x6c2389c6df0af9) (w 0x97238ac16b0342 0x1892313c1bb0c4e 0xe8423981e705a2 0xe0420e811f0b76))))) (q (q (q (q (w 0x53c37c84390982 0x2ec0d9441d821a 0x22421c8473034a 0xa341df47178106) (w 0x10e42558715054a 0x73c30d47198df2 0xa6437c81e7056e 0x1c6e08683070c37)) (q (w 0x9c438ec2150a7d 0x1072390c2d30e3f 0x6f412f81f90162 0xc1c086861b04c2) (w 0x9840de825f03f2 0x1c6605887188c37 0x1be433b84ab0549 0x9840fc82710e47))) (q (q (w 0x794152472584be 0xefc20381b08e4f 0x2cc18a84390e2a 0x1c560de80b10256) (w 0x1ca615281e503a9 0xfe4093831b0819 0x10e423384730222 0x30405981ad0862)) (q (w 0x1cae0a781bd0162 0x124c25587290e49 0x9840fc80b30df2 0x5cc38c472584be) (w 0x1c6c12f826103f2 0x97c0fc83ab0c36 0x4341838261037a 0x56438d87188e53)))) (q (q (q (w 0xc1c08687290a26 0x6f412f81f902e6 0xb1438f471984c2 0x1c542dc824905fa) (w 0x6f40fc82930e12 0x1840f747098532 0xbf403a82d905be 0x1cac26b80410492)) (q (w 0x1c94384814d02ae 0xa140de825f0526 0x143412c80b904da 0x564246470984c2) (w 0x5cc38c87090a26 0x9c2384c261037a 0x1ba417986a58d4a 0x97c0fc86010c36))) (q (q (w 0x2c437c84930866 0x9840de80e30166 0x123429b862e8c37 0x97c37c861b02b2) (w 0x1c24246c261037a 0x1c5c20e461b89ea 0x189c3868159029e 0x20c0448307021a)) (q (w 0x6ac0d7410d8c36 0x2f40948111026e 0xe9431841378176 0x2cc38b41ab85a6) (w 0x189431e41af829e 0x22405984390e1a 0x5640d5441d8106 0x11f423381370c7a)))))))) (q (q (q (q (q (q (q (w 0x10cc21884390992 0x20c04480b30df2 0x5cc30d810d083a 0x4340d7870c821b) (w 0xaec2da410d8c36 0x43427a413787ca 0x4ac0a38110821b 0xae40f741ab824e)) (q (w 0x7e439141af8556 0x18ba23ec25f04c2 0x128c15244c98df2 0x16d605886668947) (w 0x107a30dc1f90166 0x1b0220fc41b07e6 0xcf42124627884e 0x4400b81270d83))) (q (q (w 0x11a423846e98cce 0x49c0d5812b028e 0x189430d8011002e 0xfe435547098166) (w 0x152c38bc4bb0e2b 0x1ba238cc29908de 0xfe420646e983f2 0x75409c81e5054a)) (q (w 0x127424f849106fe 0x51c233846b02b2 0x6ac09580e3035a 0x4400b8617024e) (w 0x9840fc86e90c36 0x2cc058827104be 0xfe607b81aa83ab 0x756086841d03a9)))) (q (q (q (w 0x684318833b077d 0x11bc38c84a28343 0x6b40ac82d30677 0x4ac093814705d2) (w 0x16d430b8011002e 0x98433b80b303f2 0x6b60ea825f021a 0x6ca0eac1a50e29)) (q (w 0x18f409383fd0342 0xfe405d870d01ee 0x10c4233843908c6 0x6b404480bd0106) (w 0x4360b9810d0166 0x49a0d0c1050011 0x43427a41ad81ee 0xff60088666821b))) (q (q (w 0x5ac369833d0b0d 0xc1c1df86250c7a 0xa940f2828d0daa 0x10240c0416b8872) (w 0x79a0f2c6d101da 0x2cc0b582990e3a 0x12ac12f826103f2 0x186c05882710df2)) (q (w 0x1c220b5c25f04c2 0x98412f82710d82 0x6f40088017024e 0x5ae20e826102d6) (w 0x14020f2c1e50a01 0x79412f433d8116 0x796086816b08fa 0x79412f861b04c1))))) (q (q (q (q (w 0xfd42bc81e683cb 0xcf2204c2d105a6 0x14020f2c1e5021a 0xcfc0d5410d821a) (w 0x152c09c821908ce 0xcf6093812b028e 0x4342cd83bd02ce 0x19dc0fc801704de)) (q (w 0x224023825f04c2 0x4360b581e50002 0x97c130848d0c35 0x5ac071861682d7) (w 0x79c10682f282d7 0x5ac04480bb0df2 0x6ec2d041e584e2 0x5ac05d85f503ca))) (q (q (w 0xbbc0f9866683cb 0xfe40e7862f04ba 0x10e4233846303ca 0x2ec05e86f90862) (w 0x2cc058816b0112 0x1a7c0d540bd84e2 0x18bc23382b7041a 0x6f407686f90862)) (q (w 0x98413880b30162 0x22c12f829b052a 0xff407180c082d7 0x97c130829b02d6) (w 0x2c405980bd0116 0x1c0a05ec10d059a 0x4362118425051a 0x139c0b5c0bd09e9)))) (q (q (q (w 0x98437f825e83cb 0x66405085d884df 0x97c0f285010526 0x2840cc856e851b) (w 0xbbe21d80b4856f 0xcea1fcc1990ab1 0xcee14c854b034a 0x75624f81d50271)) (q (w 0x10762318489037d 0x152a086c43d0219 0x11c2218c1cf0216 0xc05a44638d36) (w 0x7e4317857d08b2 0x85420f4459852a 0x11ae08c834e883f 0x8ea23ec3f30845))) (q (q (w 0x4c095423b801a 0xbbc31e448d801a 0x1c0198077091a 0xa3403b816b0c4a) (w 0x1a146c2710066 0x5fa177c2710066 0xf4224ec0170b3e 0x1274086449f811a)) (q (w 0x79a086c26103f2 0x1094211821507f6 0xfec10a8478893b 0x9c4251c423084a) (w 0x9c401983d08b0f 0xe7c21243d1811a 0x5fc0b482ee8b43 0xbbe13080ed037a)))))) (q (q (q (q (q (w 0x97c13081f90b0d 0x5a40864587831e 0x127c2c3410d82fe 0xfa2c3c2710066) (w 0x161c146403f80ca 0x11a40d5458782d6 0x16d609384710862 0x1bb229bc5370af9)) (q (w 0x1c4a2ecc29b052a 0x3ac29b85d9042a 0xa5413082710066 0x43412f82ef0536) (w 0x127c138803304be 0x5ac14682710066 0x90c0f7410d8b0e 0x129c24381be851b))) (q (q (w 0x126a177c1f9054a 0x73c1844487892a 0xefc0df857d0902 0xbbe0fc82ef080e) (w 0x14320a8c15108e1 0x78439344a78576 0x161e03b80068a6f 0x7ba161c2c303dd)) (q (w 0x186e11e85f587fe 0x12fc16584a50a6d 0x19dc30f83810c2a 0xb2e076825f08fe) (w 0x49a031c06301b5 0x15f21c0c0310056 0x55c07344a5811a 0x39e0bc81b10366)))) (q (q (q (w 0x129c209861b0601 0x14de28684270a1e 0x14da252c4a503e2 0x11e40f8810d058a) (w 0x9bc16284a504ba 0x43416682d105a6 0xdf2137c5150a26 0x21421e81e70c3e)) (q (w 0x3b41658381011a 0x43416882d304de 0xed4173847884df 0x98433b81f90bda) (w 0xb2e0ac870b04be 0x7d21bec1fb0769 0x1c2c145847903fa 0x8d41be81e683eb))) (q (q (w 0xed40fd85ec846b 0x5e40db82eb06fb 0x1c2c11a86a10702 0x8d616382cb02b2) (w 0x1a840db81790701 0x8d412e862f05d2 0x8d616581590e16 0xb1e0ac870b06f9)) (q (w 0x116c35080e70701 0xb4416381f303ce 0xb2c11a81f504ba 0x4340b581590e16) (w 0x5a400340e784de 0x3b4130817f037a 0x8d60768381093e 0x199a073c16b01ce))))) (q (q (q (q (w 0x17041a2426f82d2 0x12642a584970216 0xb2e24581be858f 0x1204184810b0689) (w 0x8641658475037e 0x101c17783bf058e 0xa74137817d034e 0x98433b825f0542)) (q (w 0x12fc0a886aa84df 0x4a40df8489090a 0x59c0ba802b0062 0x126a0a8c3810776) (w 0xc41a281bf0912 0xbbc2be83bf0432 0x9bc0a8817d080e 0x19dc12f82a1053a))) (q (q (w 0x16d419e415184c2 0x4ac1de8167028e 0x3ac008817f024e 0x19dc15081510002) (w 0x1a0a8c25f04c2 0x1e042808d0702 0x9aa137c49f02a1 0x96c137838102f2)) (q (w 0x5ac08680e702a2 0x53c0ac871884df 0x5e416981b10542 0x544137825d000e) (w 0x8d4073810d02d6 0x10740d6400782d6 0x39e000802b0062 0xcaa0a8c0150af9)))) (q (q (q (w 0xadc273423587a6 0x1c0b585150a02 0x9be1b5832a82d7 0x9ba163c1590769) (w 0x100c0b5426f8616 0x1c07342cb823a 0x2f400a8587023a 0xac0d64015823a)) (q (w 0x7ec2c541ad8062 0x96c08e816b002a 0x113423081ac802b 0x5ae0028001011e) (w 0x1b9a00ac01504b9 0x6b608e80bd000e 0x56405a81d508a5 0xc24680b5829e))) (q (q (w 0x54150816b035a 0x5608e80bd000e 0x5c00880b50255 0xa8413080e70006) (w 0x2f4003801504be 0xb4c2be40b5823a 0x43433b8261016a 0x47400a825f0542)) (q (w 0x97c0a8825c802b 0x541658514816b 0x4940a58542802b 0x6aa073c3f50c12) (w 0x3400980ef060e 0xc42006c08f0002 0x4243884013880a 0x112422784370c7a))))))) (q (q (q (q (q (q (w 0x6f403b808f0b1e 0x2f412f825d098e 0x42608e8015000e 0x3622584690019) (w 0x1e400986f50819 0x188a009c3f501ce 0xb4c1fa8013062a 0x43414580150ad6)) (q (w 0x1dc1304013823a 0x11b2009c1090026 0xc6c1df840d034a 0x6f42198381062a) (w 0x1264009800d04c2 0x42414582d307ea 0x15ac05e8007021a 0x432006c11d002a))) (q (q (w 0x13aa009c11d059a 0x1fc28a84e5026e 0x1c006801304be 0x145203bc11d017a) (w 0x140403b800d056e 0x145203bc11d000e 0x17bc09b40e7801a 0x2f427584790376)) (q (w 0xa2c009800d002a 0x47408682d300ee 0x140407382b701ce 0x13d4003c11d000e) (w 0x4e1e08546801b 0x3d200ac19703c9 0x6a420840778636 0x39e1dd817a817b)))) (q (q (q (w 0x139200ac1990029 0x11ca084c4f1086a 0x39c207410d8346 0xdc41c2832e81cf) (w 0x52e03f856e826f 0x11520a8c3910829 0x35e06180d700b2 0x5ae1f480ff0dc9)) (q (w 0x13120bdc08b093d 0x6120d5c69707b6 0x3e40c341ad81f2 0x10f207cc113032a) (w 0x6b20eac0830112 0xcea0d6c00d002a 0x3e20f2c6850746 0x6b42f1816d002a))) (q (q (w 0xe7c210400d801a 0x360068500802b 0xfbc34e85bf0db9 0x1af40cd80d681f3) (w 0xa4c13080d780fe 0xeb40d841ad84ba 0xfd40d4840d0842 0x10841d281b08597)) (q (w 0x98404584e685d7 0xc020d6c1ad001a 0x13d211ec427047a 0x7920d6c007035a) (w 0xbac20681810636 0xfd40d482cb0842 0x3423c81f904b6 0x7e423b84c3059a))))) (q (q (q (q (w 0x79616881ad05a6 0x9aa165c6090361 0x35a177c00d0352 0xbbc28a825f094e) (w 0x1bfa06bc1e5059a 0x79616682d305a2 0x1da005c00b0011 0x6a42068181002e)) (q (w 0xbbe1cf83b080ef 0xfd4003825b00ed 0x6b42048465001a 0x1dc33a810880ef) (w 0xfd420180d702e6 0x7940d64077801a 0x19d4273407780ee 0x3406b80770213))) (q (q (w 0x35e2df834a80ef 0x1dc27a41e5898a 0x1de0c78007800e 0x10920d5c36f0355) (w 0x128a184c1f90b82 0x8542124311852a 0xc4418486ed042b 0x7e601981f90c4a)) (q (w 0x9c2184c0530011 0x6b403b800703f2 0x19d400383d080ef 0x1e006807704be) (w 0x4d2006c0b30871 0x3f42ce407783ba 0x32c3538188835b 0x8f20b7c16f0132)))) (q (q (q (w 0x1442ff41dd85be 0xc46213841283f3 0xcee1c283710659 0x1aa219ec60905dd) (w 0xcc6198832d004a 0x1da0fcc15d03f1 0x6ac19a822702be 0xbba03bc1150d2e)) (q (w 0xe5c1a641ab82aa 0xcd600b826085df 0x152a1a2c5bd0011 0x9821bec2a10532) (w 0x1a941764315862a 0xbbe0e682ee85db 0x3d21c0c0f502fd 0x6f426440f58dee))) (q (q (w 0x11fa1d2c26104be 0x1a8424943b58ac2 0x198a176c25f05da 0x175c27a43d18b96) (w 0xa4c1e98582880b 0xf841c285490b8a 0x35e06b834e880f 0xd3e298835d0a5d)) (q (w 0x19ba1adc35b0c31 0x384060440986d6 0x10e408640498092 0x104e0fb85ec8823) (w 0xf0a21ac0b10871 0xe541e1443d8722 0x112e0aa810c8893 0xca2226c16d0b9d)))))) (q (q (q (q (q (w 0xf8419d432987d2 0x1de1b780768677 0x9a227c3e10cd1 0xbc1fe40278652) (w 0xca604985a8805f 0x6b21fec4130765 0xfbc0f2445387a6 0x8d420d4455822a)) (q (w 0x31211ac2930372 0x8fc180405580aa 0x118625a84f488b7 0xf3427d835909f9) (w 0x98411a825e879b 0x14a211ac00706aa 0x14aa232c4f906c2 0x1a23cc4f906d2))) (q (q (w 0x8542bf448188c2 0x17641764215859a 0xb342bf82150066 0xe141f0869885db) (w 0xcc20f86ec8913 0xb342bf85f10536 0x6e412e8293066e 0xe141f0830b0656)) (q (w 0x143400383550902 0x122220fc0070a9e 0x109c20344898372 0x1c1aa8481083e) (w 0x144220fc007080a 0x122e003848186b2 0x1432246c5450a51 0x1092176c33705da)))) (q (q (q (w 0x15fc0e6834d072e 0xd5428281cd859a 0x107c1768115000e 0x124e14986b485db) (w 0x109c17284a70d69 0x1da176c2ed092f 0xbb424540778336 0x22c11a42ed8a1e)) (q (w 0x1164130423587c2 0x854019817b04be 0xce18682350afe 0x14320bdc33904e1) (w 0x140417683850066 0x1c1aa84068067 0xce019842705da 0x856276835909dd))) (q (q (w 0x45400383550399 0xe9211ac50d083e 0x15fc179802f041a 0xbc4058829b0182) (w 0xbe16680e304c2 0x123401782b70429 0x107c0cb814b000e 0x1222017c2350066)) (q (w 0x3fc19d813707a6 0xbe019841f005e 0xa4c07fc4270d69 0x65c017814b04be) (w 0x143a017c41f0066 0x133c1a740338902 0xf4c1e28416826f 0xbc36480068297))))) (q (q (q (q (w 0xd5418581ac841b 0x6b6106841f000e 0x1442017c02f0a25 0x6b4017820d86ba) (w 0x68c220402f800e 0x8361068512835b 0x5fa10ac2c10d69 0x3c425b423582d2)) (q (w 0x124435240f18302 0xb408842ed8166 0x189431e81b48223 0x60219cc439059a) (w 0x11f2090c1b70242 0xd3e20b833b859a 0x30402380b10671 0xa4c1a743398166))) (q (q (w 0xce427b83e30626 0x106a189c0e3005e 0xcec215834f871a 0x14c219dc3e305ca) (w 0x13da1d2c50708fe 0x13da203c02f0582 0xce4203802f0676 0xc4e27380e30626)) (q (w 0x4340a7c14f0369 0x2c402384390242 0x1bba090c0c10166 0xb1438784d3047e) (w 0xffc23e84ff03de 0x86c20b838d072a 0x6d219cc2b307c6 0x112c0da433b82b2)))) (q (q (q (w 0x48427a43ff8366 0xd9c23f41218a02 0x10f41e1851906ee 0x149a203c5170576) (w 0x11e416083b5087a 0xb1c1d2441f842a 0xe341c8822f07a2 0xddc23e82c50602)) (q (w 0xacc1f1821b082e 0xf46203841f074b 0x101e0ca83d7089d 0x4a407681070a32) (w 0xda40ac82bb0256 0xfbc28b84270a3a 0xf4c1db85c6883f 0x584004806d00e2))) (q (q (w 0x10ac05580dd069e 0x155c02f80db01b2 0xf8c1f784dd0582 0x113c0768530869f) (w 0x6540b283d702fe 0x36c05580090232 0x155c1f784e100be 0xddc0d5841082ff)) (q (w 0x6541eb81b10836 0x4ac09480eb020e 0xf8c0bf836902b2 0xd3c159842707de) (w 0xf4420f819f01c2 0x2c401780b30626 0x2fe0cf8121017e 0x4f41ba85c700d9))))))))) (q (q (q (q (q (q (q (q (w 0xf5c1ed841b089e 0x464032819501d7 0x36c21380ab0012 0x13542ab805f074a) (w 0x115c28280e10566 0xbc18980bf0a06 0x2fe1f78121033e 0x4a602e80ab01b5)) (q (w 0xce40ca842701d5 0x2ac004811900ca 0xfbc2ab805f01b6 0x38426982b307c6) (w 0xc4c05f84f709f2 0x139c090819f005e 0x3ae0aa80f0817f 0x4541f7814b03c9))) (q (q (w 0x486329834a81e3 0x36c20d80210d5d 0x5fe15980ab0bee 0xbc0e6c1cd0a2d) (w 0x85608a821503cb 0x4540f282c101e1 0x18cc1a540f1842a 0xe3420d83d307e6)) (q (w 0x4540f282c107de 0x3c605f80f10856 0xbc07883e30399 0x17d2078c0bf022a) (w 0x154c0e6c41703ba 0xd2c26285bf0576 0xaec08a83ef0296 0x106c1e984548297)))) (q (q (q (w 0x6d40a681310282 0x109c02082bb022a 0x1b1a0a6c0c10296 0x1b5a0eec1ef05b2) (w 0x54190831f03f6 0xeec1de81750b3e 0x1b7c36985e082eb 0x10cc238839f0356)) (q (w 0x68c0ba86c30df2 0x6c20bac0b30162 0x3ae059817501d6 0x7e406d807b01b1) (w 0x136408a805f01f6 0x13841b180ea80f7 0xf4c09040eb89be 0x50409f841b00ea))) (q (q (w 0x57408a83ef0262 0x1442ab80088243 0x3ac08a80fb0242 0xaec017807b01f2) (w 0x534070814b084e 0x3ee15980fe80f7 0x1c3c00481f909a9 0x3ec2ab850702fe)) (q (w 0x2fc017807b0a06 0xe2c0ee407b81e2 0x16fc15484270786 0xf8c1a584c5044e) (w 0x9b4078807b078a 0x1ee05f811507de 0x98c33c84490395 0xb04215841707aa))))) (q (q (q (q (w 0x9b4143850907c6 0x1bec06c40f1805e 0x654096812f00be 0x144a07dc11507de) (w 0x3ec07540ff8e1e 0xdbc07f82bb06da 0xbec03880ea81f7 0x72c06c869501ba)) (q (w 0xf7409e83950286 0x10d206ec36d06de 0x143c1ff80290d86 0x37407080090a26) (w 0x5c420d841702fe 0xdbc07d816507ae 0x2fc28482bb06da 0x142206ec501005e))) (q (q (w 0xbc07880dd07c6 0x1ec05f836d06de 0x2fe21c83fe80f7 0x139a06ec1530c01) (w 0x59c0be407b80f6 0x3c604d800881d7 0x3ee03f82b30d7d 0x9b414382c10995)) (q (w 0x3ee07d807a81ff 0x3fe03d807f01fe 0x4561f186cd0399 0x1432090c1c103dd) (w 0xaec35f40fb81f6 0x1fc01780fb0a2e 0xbb41ff40fb80f6 0x4b607182cd05e6)))) (q (q (q (w 0x4b428e849305e1 0x3ec16680ff01c6 0x2fa07dc337005e 0x20404380b30176) (w 0x143205fc07b0a26 0x2fe07d80bf084e 0x2ec37c86db0939 0x2fc16680870afe)) (q (w 0x179203dc50100f6 0x7c03740bf8582 0x139a010c1cb0042 0x3ee051807b80f6) (w 0x31207fc19b018d 0x14ec07f401f803e 0xc9436540ff805e 0xfbc1f185c706ea))) (q (q (w 0xf540f680c50012 0x7c33e825307b2 0xbc29d80ff03da 0x7e28680fb00f6) (w 0xa32037c06500dd 0xacc181821f055a 0x1ec00f84270506 0x12c42d98180803f)) (q (w 0x11d431b40fb81da 0x4b61f0840881ff 0xddc13481b90951 0x1fc10d841707aa) (w 0x4be15983e3076a 0x1ada09ec37108a5 0x49208fc35b023e 0x47a088c12b0222)))))) (q (q (q (q (q (w 0x17ea08fc66b0732 0x169a092c2c10bee 0x73c13c4141808e 0x1ac417941438736) (w 0x177c153414b859a 0xbc417986db0296 0x52e166802f0806 0x135c16080a30bc9)) (q (w 0x38c273814b01ca 0x44191414b8296 0x4bc287400f801e 0x1432097c42709ea) (w 0x109c013414d8296 0x153c097850082a7 0x5341598693029a 0x9e0a68427004e))) (q (q (w 0x1a2c36982d30825 0x5641cc85690cd6 0x10c2097c4f50a26 0xd5c1a086d30c62) (w 0xc1c1cc811f06f6 0x101427a85130a1e 0xc34097411f804e 0x9c2028403023e)) (q (w 0x47e1f18602804f 0x8e2013c0270a21 0xdec23b84a10e1e 0xc22097c3b10766) (w 0x31c2e180c9012e 0x534013819b0506 0x2c42bd409789ce 0x109431283a30d72)))) (q (q (q (w 0x59404386c282cb 0x54c28041658b3e 0x594162811482a7 0x5340a984270566) (w 0x43a08ac50f012e 0x18c40e8812f0c22 0xe641ab812f8b76 0x59416982d10a26)) (q (w 0x141a0a9c11d0296 0x1b4c09741658aba 0x5941cc814306ae 0x143c08e814b02a6) (w 0x9c04b8115026e 0xacc09e8310822b 0x4de0b381ac825f 0xd0409ec3b90831))) (q (q (w 0x4de1cc8137021e 0x4dc0aa83fd0355 0x4de1cc86d3039e 0x2c409b813d067d) (w 0x100c28983990166 0x534097830d023a 0x25e04b8027022a 0x140209bc18b0a01)) (q (w 0x25c09b813d815a 0x4bc1068027022a 0x14440138115029a 0x4941ea8604804f) (w 0x9c0a5801e812f 0x25a013c14d003f 0x2b4013814d0566 0x40c08f4027804e))))) (q (q (q (q (w 0x7e0a68027003e 0xd22013c0e50a71 0xddc32f4097874e 0x45601580c0815b) (w 0x142a08fc7070841 0xb74180412f805e 0x14fc1778270826f 0x52e0d286d68287)) (q (w 0x9d20a6c42b0785 0xf2c1ea83f30bf2 0x95c0b8807c82a7 0x11d4260838280fb) (w 0xeec056832e82cb 0x6a40c0817d01d2 0x59e0d481b0815b 0xa8a096c3850259))) (q (q (w 0x12b416a417583fa 0x62e1c7833282ff 0xcfa0d6c1a90cd9 0x320e5c3410cb6) (w 0x158a006c0870102 0x22421c40878502 0xfd42d240838106 0x7461418704839b)) (q (w 0x75c1ef828f03dd 0x41430741dd8616 0x1c2c1ce853e83cb 0x7ee2d6855083db) (w 0x1b204bc1d7012d 0x59a036c0750446 0x8a4139416782b2 0xabc0f74215844e)))) (q (q (q (w 0xb5c344421b857e 0x88e1708120843f 0x1962113c2af04cd 0x28c0e842398372) (w 0xa741a882f483a3 0x98e0ed86ba84a7 0x9ba04bc3ed012d 0x9be0908267870e)) (q (w 0x25a138c3f104f5 0x13c037409786d6 0xfc40b88194809f 0x3c605580f082e3) (w 0x1c213cc60b0369 0x71c315428780ca 0xe6408f41c787ce 0x40c04c818c851b))) (q (q (w 0x632151c3e902da 0xaa61f482a78206 0x152a156c3310319 0x40c15642af84a6) (w 0xab61f4816d0616 0xace18583e90711 0x220d0c1190341 0x4640d082cd8b46)) (q (w 0x2408282cc8343 0xc2c0d0834a859b 0x6861f782ad0546 0xb3408c85bf0979) (w 0x68415682a30616 0x76c23541a18566 0x40c19942a387de 0x1f60c1807c855b))))))) (q (q (q (q (q (q (w 0x60e0d0836b0a25 0x62a159c2550b19 0xfa408281ef038a 0x18040fa825c8317) (w 0x139c27a81590846 0xe3c1f982ad0372 0x95c0f7819907be 0xacc0c5800902e2)) (q (w 0x5b418583ef0806 0xd1c1b6835507d2 0x60c0eb81db0342 0x95c20083de8307) (w 0xfa40b6830b07de 0x414054818c83eb 0x5b40fa82ad8012 0x60c0f581db07d2))) (q (q (w 0x5c42b383448307 0xd1c1f4816d07de 0x940c641718342 0x5b418581050666) (w 0x1f4199402587d2 0x240e4825703ba 0x5b418583ef004a 0x60c0b881db07d2)) (q (w 0xc9c2f1818c804b 0x6841f4816d004a 0x142a012c50903b6 0x940d08355000e) (w 0xb6406f40258a12 0x40c32b407d819a 0x9601283e902da 0x70413482bd0801)))) (q (q (q (w 0xa3c323828f049e 0xf7c012843f04f6 0xfbc185816d049e 0xfa433d410587d2) (w 0xd4c11483a882e3 0x60e1f7811904f6 0x4120b8c0af02e1 0x60c0b88009013a)) (q (w 0xdac0b6830b049e 0xa9a082c0250342 0xfa404e817182da 0xfa40818392813b) (w 0x1b84377852c8307 0x7062a184290a4a 0x7040e4c01f0a15 0xdac1d482290442))) (q (q (w 0xfbc08c8353072e 0x68408280250616 0x2405781e4820b 0x27604e83e9020a) (w 0x11340cc85cd0011 0xfa40b840af82da 0xd4c1cb8542820b 0x26405480090232)) (q (w 0x2ba04cc3ef0a2a 0xc2c04c40af812a 0x156204cc105004a 0x1422057c199015e) (w 0xfa40574105825e 0x7bc1008182815f 0x9ec14482f705b6 0x41415982570b6e))))) (q (q (q (q (w 0x264012809d015e 0xfbc185816d07d2 0x4641d48352825f 0x414159818b0012) (w 0x6841b58025013a 0xc2c0b683e90132 0x106a0b8c12f07de 0xf541c8841505f2)) (q (w 0xb6c13983ef04f6 0x27404c810502e2 0xab20c1c02507d2 0xa2410a83530232) (w 0x2bc08281710306 0xfa404c8025013a 0x4bc1f7830b02da 0x8641458576804b))) (q (q (w 0x108c2108149075a 0xfd432f81fd0362 0x15d204cc1a904d6 0x9ac20682eb03fa) (w 0xfd4207828b07ea 0x2762a1818f0432 0x8d2057c2dd0b61 0x1bf405641058102)) (q (w 0x1a3a056c00706aa 0x96c05e80e706ee 0xc0205ec1a90372 0x972073c2ab05b2) (w 0x78c14c83f70cba 0x17040a58716825f 0x5c62a183a308de 0x9720bdc17b0a7d)))) (q (q (q (w 0xa641fb812f062e 0x190405a4183800e 0x62e0de8260816b 0x68605986f903aa) (w 0x8320dec487077d 0x1c20286c901f2 0x706017851481f3 0x1452012c0250a01)) (q (w 0x776012802f015a 0x78e21182d103cd 0x1c8401281dd0d42 0x145401483f50af2) (w 0x67428041dd805e 0xa403f86a10d5a 0x188c219419d88c2 0x6741308593061e))) (q (q (w 0x12640f381a109ce 0x50c39082d10a1e 0x145408b83f50af2 0xbc01481dd08c2) (w 0x10ca014c00706aa 0x139a08bc49900f2 0x118413680b300ee 0xc3c1df811700ef)) (q (w 0x60c28782610b26 0x1c841d583f50af2 0x50e01780070a2a 0x1de07c8077000d) (w 0x1b9c005c3290015 0x1dc35081d509ce 0x2d40f382930286 0xa407c83ab0306)))))) (q (q (q (q (q (w 0x145439083f50af2 0x102a03bc02f000e 0x12ec047817706fe 0x6f4237845104c2) (w 0x1c842bc81e30afa 0x3e41d5812f07ea 0x1403b830d066e 0x92002c0b30002)) (q (w 0x15e40f381d5015a 0xeac09783f50e42 0x1403b830d01f2 0xa4c0058116811f) (w 0x1c842bc80b5037a 0x23c09784e707ea 0x3e41d58007000a 0x1dc1868029066e))) (q (q (w 0x5ea002c02f0a2a 0xfd42bc851102e2 0xeac240812f0e42 0x14017851501f2) (w 0x26c3434005800e 0xbc00f851a8017 0xbe0b283ae8053 0x148a03bc67702fd)) (q (w 0x83c29f40298052 0xd7c2e8408f8422 0x33415582908137 0x2d60b6856c815b) (w 0x9d207cc1c304c9 0x17c2d74117878e 0x15604f8054825f 0x18320a1c2b505f9)))) (q (q (q (w 0xf1c1fc41658476 0x91c1c5820882e3 0x48e0bc812282ef 0x7ea056c2d90159) (w 0x1428d417b8526 0x68c1e441838a46 0x53c08681b2833b 0x6860e281ee821b)) (q (w 0xffa0dec3bb0cbd 0x91418141c38c86 0x5f60de817c838b 0x140207dc17b01f5) (w 0x1ec28540918122 0x75c1a6407b8a2a 0x154332417b874e 0x86c07c4055818a))) (q (q (w 0xafc03140f983de 0x6f6128822680c7 0x10bc06a805d0499 0x5fe1fd817e80bb) (w 0x166a005c2b50015 0x75604583bd062a 0x9ba050c0a10a01 0x1942d541dd87ce)) (q (w 0x40428041e38bc6 0x6260c485008203 0x14020c6c18d0a01 0x2a42804185830a) (w 0x25604a85008153 0x1402052c0a50a01 0xfac28041e587ca 0x7d61f4850083d7))))) (q (q (q (q (w 0x14020cbc1970a01 0x5b428041998332 0x40e081850082db 0x14020cfc173033d) (w 0x156428041fb8b22 0x8062c4850083fb 0x140200dc01b0a01 0x183c28042098bd6)) (q (w 0x8463028500841b 0x140210ac64f0a01 0x1654280421b8caa 0x61e0c385008443) (w 0x1402113c44d0a01 0x178c2804229856e 0x5be0b78500846b 0x14020b5c16b0a01))) (q (q (w 0x161428040138026 0x93615485008477 0x140205ac0b50a01 0x5c428042518ab6) (w 0x1ee0b9807a82e3 0x9820b9c1e30a01 0xcd40c040118022 0xa0c06341e3811a)) (q (w 0x14b4057852484b7 0x87c09042658a3e 0x93c13e86cf044a 0x4941ea821084d3) (w 0x152a092c13d0582 0x10c09542118c5a 0x165c05e86488087 0xf0408b40bd853a)))) (q (q (q (w 0xa5c31d8210822f 0x9ac07182cb053e 0x942108c3f50352 0x1932128c1eb0332) (w 0xd4087426f857e 0x22c37e832a806b 0x18240a38706821f 0x9ce1d18542828f)) (q (w 0x97412f81f30ba5 0x13406e86f083e7 0x3040c581b30056 0x62a06ec0e30116) (w 0xb7c22d408d811a 0x50421c810c8317 0xe8416982168283 0x5ac27a408f811e))) (q (q (w 0x85e362814082d7 0x13605b80030099 0x13d200dc01b0185 0x28c12d405380a6) (w 0x4ce09984f484b7 0x9760a786f10365 0x5fa07fc21901fd 0x13620bfc60103ee)) (q (w 0x62210cc4db000a 0x5b401b81950782 0x664052801a8313 0x6242aa80088037) (w 0x66405080c302e2 0x5b410a401b8036 0x4ec36c8172814b 0x139c0708219030e)))))))) (q (q (q (q (q (q (q (w 0xfc405680a50026 0x4e00d83cb079e 0x5bc004803700dd 0x5b4080819500be) (w 0x24032807c806f 0x10a411d820100df 0x6bc14282d905fe 0x8fc122824903de)) (q (w 0x3840098219006e 0x5b410a801b09ce 0xec3108126806f 0x1184074813b027e) (w 0x14cc00481fb09ea 0x8841a28271078e 0x82405a81070202 0x5b4009803705ba))) (q (q (w 0x38c26e40138036 0x394275403789a2 0xa34295407d81c2 0xec1e6852902c2) (w 0x38c00485cd0a9a 0x404110805f09ce 0x5b410480b5020e 0x6c009807d006e)) (q (w 0x7e42e684648077 0x145c0b78009000e 0x14840b682150202 0xdc01d84e701c6) (w 0x1e00d801300fa 0x8b2009c01b09cd 0x8bc1cb806903b2 0xb1c1d881ef046a)))) (q (q (q (w 0x5641bb83950bee 0x941ba40378b02 0x65c20c85110696 0xfcc1e981910326) (w 0xb741ea82710b7e 0x1b2a01dc007092e 0x13d41b4803b006e 0x1c15d81e5032e)) (q (w 0x934092400785ba 0x142854037827a 0x1c034c5090077 0x125c289816d006e) (w 0x2a402f80d4800f 0xaac066800900d6 0x33c14340378412 0x58406d80d9046a))) (q (q (w 0x4ba035c24900be 0xae40f7807d80ce 0x1ae124806b0556 0x1ac00980e109ad) (w 0x39c13781ee80d7 0x10a415a818b027a 0x7ba052c06b000e 0x294122805d00de)) (q (w 0xad409e85570316 0x176003806b0852 0x1b1c06f8065006d 0xa1201bc0cd05b2) (w 0x7bc0e28245026e 0x144a01bc1af006e 0xa4c2878515039a 0x1c409d820d03ea))))) (q (q (q (q (w 0x8fc06f80d301a2 0xdc16f80670316 0x1c03584290036 0x4c07084d700ba) (w 0x1e00980e30a1a 0x772009c0ab01f1 0x5240a3401b83d2 0x1760d4817c806f)) (q (w 0x23a033c3f50595 0x224008406b839e 0x1be0ae84f48023 0x13d2038c15f09e9) (w 0xdbc27a408986da 0x2960b184f4811f 0x13d202dc05b09e9 0x15c27a405980b2))) (q (q (w 0x14602884f480af 0x13d2054c19b09e9 0x3f427a40cd832e 0x34608984f4819f) (w 0x13d2069c13509e9 0x47408d40d58262 0x37e08e837281b7 0x502070c11d033d)) (q (w 0x33c06a40e78166 0x7ac0c640cf80e2 0x3e6041825e81ab 0xbd417982cf0c5d) (w 0x41e002850881fb 0x3ea089c01f0a11 0x19ca07dc3670352 0x19ca08dc24f03be)))) (q (q (q (w 0x4ec069411d8072 0x166404780d2824b 0x2402c80c281a7 0x69c07541278ae6) (w 0x4c60288650825f 0x1082092c1250265 0x22099c3f50b82 0x7f2029c05300b2)) (q (w 0x34405a4059812a 0x6a40d94095819a 0x5c20e8380816b 0x5e12f82610536) (w 0x4be097866100b9 0xc1c35c81d30685 0x4de0dd831c826b 0x1b40a281ff0495))) (q (q (w 0x97a036c05f00ea 0x1c0da4075810a 0xa6c0df413b82ce 0x1d40b482610406) (w 0x98203ac003010a 0x94293413f837e 0x5161b083670a52 0x14602880570011)) (q (w 0x7ba02bc06f0bf9 0x2ac0e3406380c6 0x7400d84b4828f 0x6d401b86f08037) (w 0x160428a41498366 0x70c289415d853a 0x57c0ae82f082bf 0x57628985db03de)))))) (q (q (q (q (q (w 0x82c0afc49507fd 0x17cc28985db02ba 0x7c40e1415d8a12 0x8c40af41618a26) (w 0x144c2f9816105e6 0x5760ae81f10a12 0x18fa0afc0a90185 0x179c039416184f2)) (q (w 0x34c28840738d1a 0x1c6054814900e2 0x3f4149832900a6 0x24c2aa40d385ea) (w 0x58e029814984ae 0xb3c27381e700e2 0x1ce052807280e3 0x1c411b84d700b6))) (q (q (w 0x17cc05a85150b02 0x1c627380d3045e 0x1a3205ac6db02c1 0x7bc26b805b014a) (w 0x160405a820b0466 0xbcc178829d0a2a 0x1c62f984e700e2 0x121413080dd037d)) (q (w 0x3f414d84470c8a 0x97a052c08b05ea 0x29604580a505ce 0x8cc2c0807309ad) (w 0x1454179822f016a 0x10400880a50c72 0x17cc038808b0182 0x57a038c15d0a12)))) (q (q (q (w 0x2a402d86710ae2 0x1cc032805680e7 0x139c07284d700b6 0x15e03880e300e2) (w 0x4940af80d10ae5 0x15c1aa81630152 0xc6400b405b89ce 0x17a403c810504c2)) (q (w 0x38c060802b0022 0x16c045826d00ae 0x1acc21e40118a12 0x26c1bb832d0656) (w 0x37c289851102b2 0xb94215801107c2 0xf4c1f08150802f 0x1454172842b002e))) (q (q (w 0x18c42ee4017835a 0x16ec3798203010a 0x14442878399011a 0x5e00880170a26) (w 0x75c13d83d50829 0xe440a682b105c6 0xf841f682e50856 0xac0d685148057)) (q (w 0x120c03a4017802e 0xae025842d0886 0xac08280e30281 0xd9413b812b005a) (w 0x143c04680ed02b2 0x5e00880170a26 0x9c2015c24100f9 0x65416280db007a))))) (q (q (q (q (w 0xfc41ea83d708fa 0xba412e862e805b 0x13c2b9403d859e 0x7bc03082470c9a) (w 0x2d2025c5810056 0x13e07282f30466 0x18404586fd02ed 0xac02581ef09ce)) (q (w 0xf42c0804f09ae 0xa4c14e82950a2a 0xbd411b81e6807b 0xb2416780e504ba) (w 0xac161804a809f 0x13c178402b8b02 0x145401584d701ca 0x4400b803d035a))) (q (q (w 0x5c008803d0212 0x88a015c509002f 0xe14087403d85c6 0x1b2025c30b06d6) (w 0x32c02880090046 0x1bc2f280d90262 0x8f40f7402380be 0x13e21382dd0d9a)) (q (w 0x95410f83cb0159 0x3c40e3800880a3 0x15e044830b0546 0x14a011c2c10045) (w 0x16e06480c70126 0xd2a02fc2810cfd 0x18618585990112 0xfd413581750819)))) (q (q (q (w 0x155c02980c280cb 0xfa029c0a30152 0x2c02a403f8232 0x7a4115802107ce) (w 0x28c0e882830286 0x8603384b88017 0x14d2030c3ef00c1 0x98c07840298052)) (q (w 0xfbc203406d8baa 0xf2407a818080df 0xcfc01a834080e3 0x1b613e806c806b) (w 0x43c1ea834704f5 0xe441f0844f00de 0xc2c16e83ed0576 0x1ce1f8826880df))) (q (q (w 0xaec027c581009d 0x18e2c0806280eb 0x1802025c3e10095 0x68c0754037806e) (w 0xf4c151800880f3 0x155c03185fb0156 0xb042274063871a 0x30408a804c80fb)) (q (w 0x186030850e809b 0x1454284802309ad 0x56c026808b0047 0x38c1ff84450876) (w 0x1432042c3ab05ca 0x142c284806d80da 0x1dc2b2408984ca 0x2240ea8137092a))))))) (q (q (q (q (q (q (w 0x14441cb839d00c2 0x784107802e80c3 0xbe044867705aa 0x4dc33b82a504bd) (w 0x1094017808903aa 0x11cc25584b300c2 0x214288807908ea 0x2140448510805f)) (q (w 0x52017c02f0116 0x16841d9870b02fe 0x560aa81ab073e 0x5ec031402f805e) (w 0x23c28a80110b32 0x144c288850b00c3 0x1434253804e80c7 0x18c28585130a2a))) (q (q (w 0x155c02b402f805e 0x1841608513099a 0x144401785150022 0xc2c2cc80d680af) (w 0xfb41aa83ab099a 0x184027851280c3 0x15c28a850d094e 0xbe285802f0a22)) (q (w 0x9b4014c07b0051 0x76c01f402f805e 0x1042ab81290012 0x135c16080e30182) (w 0xc4091403f8092 0x16e426b802702ae 0x1fc04080bf0282 0x9e03680e3007e)))) (q (q (q (w 0xc625a804b0bad 0x3b41b2804308c5 0x144c2878159002a 0x674136804f00de) (w 0x5c28684a70062 0x38401385090062 0x5628a8511005e 0x5e07180b101cd)) (q (w 0x44a00ac0150051 0x56c01140278382 0x96407182e50756 0xc1c30e81348047) (w 0x2dc02281690702 0x124422f8469009a 0x11cc23884450876 0x38c03c80c1022a))) (q (q (w 0xf434180088053 0xbe1278121038e 0x143c2af81790365 0x160431581b9005e) (w 0xf8c1f882c10aaa 0xdc014807f049e 0x33a014c26d01c6 0x155c0a3800901a2)) (q (w 0xd5428980330582 0x18aa018c0c10082 0x155c018807f005e 0xcc1f882c10b02) (w 0xf8c07183370052 0x8e00880150046 0x142c014c1c10a11 0x85a011c0230392))))) (q (q (q (q (w 0x1f2017c361020a 0xac19b850f005a 0x3841b0802f01da 0xbe011801501c6) (w 0x8c01780170a15 0xe8c085811e802f 0xe840e9402386c2 0x2da017c0350686)) (q (w 0x11cc21d80030002 0x181c21c400180f2 0x41c083bd02d2 0x1e4239843708ba) (w 0x11cc248802e8003 0x2001c13908ce 0x1754284402f84da 0xbc018c07f0a1a))) (q (q (w 0xce3148002805f 0xc4183826d00f2 0xbe00a8017005e 0x72c16a848f095d) (w 0xee41fd833f0426 0xc61d18421084a 0x67400083070065 0x9b4018802f0116)) (q (w 0xa017c015002e 0x142a001c30700f2 0x1ae400140338226 0x1404580310002) (w 0x5400b802f0066 0x143c31385128003 0xd741ac80170a1a 0x143a000c0150002)))) (q (q (q (w 0x1b3a001c50900e6 0x143428480030472 0xe44016841a8007 0xcdc253850f07c2) (w 0x1ae40828438805b 0xb4076830701de 0x8c001819d08e6 0xec019800386c2)) (q (w 0x5c00080e10006 0x844000c515002a 0x9f415a82048007 0x2640004015849e) (w 0x194168818e802f 0x5c00281a900d6 0x142200bc0010006 0x22c03f850b002a))) (q (q (w 0x56001850d002e 0x60418d806700e1 0x6a40f1805d04c2 0xb605785088047) (w 0x5400b80230a16 0xe001850d0002 0x7b200ac0af0a15 0x4bc1be836902b2)) (q (w 0x1e40c0806701da 0x6a404585970542 0x400180150a12 0x54108850c802b) (w 0x6a401040158002 0x2ec08640178166 0xc00a8017001a 0x16a000c4e70002)))))) (q (q (q (q (q (w 0x2001c0010152 0x7c28a400d80a6 0x142c0068106802b 0x360068011002f) (w 0x34000853d0005 0x1a02001c01704da 0x41f8811b023a 0x155c0098008801b)) (q (w 0x89400682630d22 0x143401583f1049e 0x413f802a801b 0x4006853d001a) (w 0xaec28a400d84da 0x4600081a90032 0xbf40f782430851 0x21c140821d05fe))) (q (q (w 0x138a009c2dd0002 0x4c149826b0e02 0xa041f8821f0006 0xaec00c40178002) (w 0x2402a8011002e 0x21c16e80390dc6 0x40068281018a 0x81c36580128023)) (q (w 0x184c08b81ef0572 0x2402f82dd00a2 0xa040088093013e 0xc12006c001001a) (w 0xf8409682670292 0x175c00080bd0a2a 0xd5425a830b0546 0x460018509003a)))) (q (q (q (w 0x192c1e381a104cd 0x4428682dd0a82 0x25c34881ef0036 0x342eb801d096a) (w 0x4e00083f10006 0x4428a858103dd 0x7425a8097017a 0x9fc29e85090bae)) (q (w 0xd5413680010026 0x1452006c003001a 0x4600682590066 0x2a009c00d0a15) (w 0x1bac009400b847e 0x135a009c50d0022 0x48400581b102ae 0xc05181d1037a))) (q (q (w 0x4c14180110352 0x3ec28783e70002 0x4400180010506 0x600680690026) (w 0x18d2001c16d0499 0x40b2400b83ee 0x139c0008250801b 0x409e80028023)) (q (w 0x427984e68007 0x5e00185088027 0xbc417a82c90015 0x11c060400b8c5a) (w 0x6e00081008033 0x4f200fc0010309 0x407940218002 0xae00081ea8047))))) (q (q (q (q (w 0x5b2017c00103e9 0x407b40318002 0xd600081028067 0x7ea01bc001014d) (w 0x40fe40398002 0xf600082088077 0x11ea01fc00108d9 0x404840418002)) (q (w 0x11e0008214808b 0x89a024c0010435 0x4114404b8002 0x960008024809b) (w 0x662027c00102e1 0x405040518002 0x1e000800680a7 0x5aa02ac0010199))) (q (q (w 0x402c40578002 0x16e00080d480b3 0x51202ec0010129 0x69407f40018002) (w 0x17e04e818f0a86 0xe2030c6270a29 0x2c2c54035806a 0xbc02880348017)) (q (w 0xb3c0f9403589ce 0x106c14982f505e2 0x17cc017830d02a6 0x144c1c28017000e) (w 0xd405c80030512 0x144a001c50d0a2a 0x6d2001c00300c2 0xc02b8159000e)))) (q (q (q (w 0xfd414e800a8007 0x144029803a8017 0xbc186800b09d6 0x4ea005c007002e) (w 0x2e02b800b02b2 0x20c07c82a1027d 0x14a400086c5006b 0x602b8025061a)) (q (w 0x412986430c71 0x121400586170066 0x53c238847308be 0x5c003830d0c76) (w 0xd14351400180ae 0xfc4018804b00a2 0xbc02880590b92 0xd2000c00109ce))) (q (w 0x1b1402f400b861a 0xcc24284730016 0xc3430b847108be 0x5c000814f0c76) (w 0x9400e8057000e 0x1d80ae 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,125908510810136),(1,15369691260),(2,712789),(3,33),(5,1002829363261718590074759725060),(6,31435170547653218599583750),(7,486445941138726917),(8,1744920),(9,12415467544),(10,14295203927),(11,1876052),(12,184665178586120197),(13,1507461),(14,125908510810224),(15,12349374612),(16,1745045),(17,160531382312964),(19,16979558487),(20,14228095063),(21,2007253),(22,15101255764),(24,179),(25,160535408844804),(27,10268876884),(28,16376070308),(29,16376070292),(30,1761427),(31,218256950845458),(32,68173815037998),(33,3837138962656105013255),(34,1026874047126118425),(35,14295695538),(36,125356741525544),(38,2072729),(39,14161223828),(40,1515673),(41,1253525),(42,1515560),(43,1876008),(45,117109935079572),(46,14429511720),(47,68726993764398),(58,139104395993303),(120,14295408774),(124,1824008432324386822),(136,88859885123836129285840932),(147,828746453874688040),(153,563006584310562874),(165,4612113908225844682798),(167,3154452512),(193,126458200227942),(199,1024094),(301,123709353820313),(309,8389361724),(313,8389451823),(343,309514329593267505603159638048),(413,7583637536),(414,549501284194779183),(517,8389492796),(537,218254266122244),(539,26105823278),(559,3252517),(561,459399050916323334),(564,3252519),(568,26575585326),(569,27112456238),(578,3252549),(587,16980517089),(670,119307280056406),(682,14094074003),(693,68726255427661),(709,8389492828),(716,15503515688),(761,53332421550112),(773,6308634671),(779,382828510462550021),(783,468429892825489444),(786,770107),(797,8389091360),(834,8389533799),(860,6913040391),(885,8389402711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2689889,get4 s2689889 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2689889 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x5641b480430015 0x117c2428033003a 0x53c30b847108e6 0x1c18680010c76) (w 0x142c0018057002e 0x400280168003 0xea001c50f0003 0x11402a805d01e2)) (q (w 0x1424000802b0022 0x49a005c50d0a16 0x139c029804f0aaa 0x10200bc05d00aa) (w 0x6cc312818f0c16 0xaba00ec007036a 0x9614e826b034a 0x9428a804d09cd))) (q (q (w 0x17cc0a7801d059e 0x2200bc017000e 0x17402a803d0036 0x2c00b80450013) (w 0x2e285850d0002 0x2a00bc031008d 0x560058029002a 0x2e00a86eb0015)) (q (w 0x560008049002d 0xefa005c00b0a19 0x3400c401b807e 0x14f402980c6801b) (w 0x139c028800b05ca 0x2c03a85148033 0x4cc14c80f8803b 0x2a012c56b0d72)))) (q (q (q (w 0x9402f4029805a 0x1c31d814f08e6 0xc00c80090052 0x65200cc50b003a) (w 0xc402a83ef0b32 0x6600c8512803b 0x2c002825b0a11 0x139c00c8013004b)) (q (w 0x2c24b85148027 0x6e058801a8017 0x60c183827308e2 0x5c003801d0c76) (w 0x64136800b07ea 0x2e00980550006 0x64009c0270a29 0x1440128018802f))) (q (q (w 0x64002801109d2 0xc183801a8023 0x6e238801907ea 0x118c058800d0865) (w 0x14006c0b308e2 0x53c31d801b06ce 0x4400c8003000e 0xe289800b002e)) (q (w 0x1c001833b0011 0x117401140098a16 0x4c004400b886e 0x1400a85188023) (w 0x13a2000c0010012 0xe400f802b006e 0x187c0a5818e8027 0x441bc83f5067a))))) (q (q (w 0x5600183630012 0x1fc060800f0015 0x54074801f0026 0x162c20581a5067a) (w 0x154000837906c6 0xfd400480050006 0x16a000c0070022 0x4c02884e90042)) (q (w 0x34234811101d2 0x6940a7868508e2 0x41b48159036e 0x140018031000e) (w 0x110012 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h11 h14 h15 h28 h33 h36 h41 h44 h58 h59 h60 h64 h78 h79 h80 h91 h94 h95 h100 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u95 (R u91 (R u79 Z1585 79) 91) 95)
  have u93 := (R u95 (R u91 (R u79 Z1591 79) 91) 95)
  have u87 := (R u95 (R u91 (R u79 Z1596 79) 91) 95)
  have u127 := (R u95 (R u91 (R u79 Z1598 79) 91) 95)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u32 := (R (R (R Z4067 u36 36) u96 96) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u63 := (R (R (R Z4113 u36 36) u100 100) u127 127)
  have u86 := (R (R (R (R u85 (R (R Z1075 u69 69) u81 81) 85) u87 87) u93 93) u117 117)
  have u22 := (R u86 Z1076 86)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2689889 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u101 Z1936 101),(R (R (R Z3155 u93 93) u117 117) u127 127),(R u1 Z3 1)⟩,⟨Z462,Z2256,Z3632,Z462⟩,⟨(R u86 Z926 86),(R Z2485 u80 80),(R (R Z4038 u36 36) u100 100),(R u86 Z926 86)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2777 u22 22) u53 53),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z68 65),(R u101 Z1987 101),(R (R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64) u191 191),(R u65 Z68 65)⟩,⟨(R u78 Z497 78),Z2346,Z3690,(R u78 Z497 78)⟩,⟨Z1001,(R (R Z2565 u58 58) u178 178),Z4124,Z1001⟩,⟨(R u21 Z1452 21),(R u63 Z2823 63),(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩,⟨⟨Z141,Z2047,Z3351,Z141⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u78 Z2374 78),Z3817,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u86 (R u85 Z1109 85) 86),(R (R Z2616 u59 59) u179 179),(R u86 (R u85 Z1109 85) 86),(R u86 (R u85 Z1109 85) 86)⟩,⟨Z1755,(R u121 Z2930 121),Z1755,Z1755⟩⟩,⟨⟨(R u78 Z288 78),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3493,(R u78 Z288 78)⟩,⟨(R u32 Z794 32),(R u79 Z2421 79),Z3914,(R u32 Z794 32)⟩,⟨(R u86 Z1224 86),(R u60 Z2656 60),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u37 Z1873 37),(R u121 Z2977 121),(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1957,Z3178,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z474,(R (R Z2275 u100 100) u124 124),Z3639,Z474⟩,⟨Z942,(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R Z4103 u36 36) u100 100),Z942⟩,⟨(R Z1337 u94 94),(R u86 Z2792 86),(R Z1337 u94 94),(R Z1337 u94 94)⟩⟩,⟨⟨Z88,(R u101 Z1998 101),(R (R (R Z3312 u96 96) u124 124) u127 127),Z88⟩,⟨(R u78 Z502 78),Z2358,Z3747,(R u78 Z502 78)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2586,Z4134,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u32 Z1513 32),(R (R (R Z2856 u87 87) u117 117) u127 127),(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩,⟨⟨Z158,Z2057,Z3412,Z158⟩,⟨(R (R Z616 u75 75) u80 80),(R u63 Z2385 63),Z3825,(R (R Z616 u75 75) u80 80)⟩,⟨(R u21 Z1133 21),Z2641,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R (R Z1760 u97 97) u100 100),(R u121 Z2934 121),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩⟩,⟨⟨(R u79 Z344 79),Z2168,Z3501,(R u79 Z344 79)⟩,⟨Z883,Z2439,Z3929,Z883⟩,⟨(R u57 Z1245 57),(R u60 Z2665 60),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u101 Z1889 101),(R u121 Z2981 121),(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 Z1961 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u1 Z39 1)⟩,⟨(R Z484 u14 14),Z2325,Z3649,(R Z484 u14 14)⟩,⟨(R (R Z962 u17 17) u27 27),Z2547,(R (R Z4107 u36 36) u100 100),(R (R Z962 u17 17) u27 27)⟩,⟨(R u95 (R u91 Z1372 91) 95),(R u86 Z2797 86),(R u95 (R u91 Z1372 91) 95),(R u95 (R u91 Z1372 91) 95)⟩⟩,⟨⟨(R u11 (R u1 Z102 1) 11),Z2019,Z3319,(R u11 (R u1 Z102 1) 11)⟩,⟨(R u11 Z516 11),(R u78 Z2365 78),Z3756,(R u11 Z516 11)⟩,⟨Z1038,Z2591,Z4144,Z1038⟩,⟨(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160),(R (R Z2881 u64 64) u184 184),(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160)⟩⟩,⟨⟨Z173,(R u121 Z2096 121),Z3420,Z173⟩,⟨(R u78 Z704 78),(R u63 Z2394 63),Z3895,(R u78 Z704 78)⟩,⟨Z1189,Z2645,Z1189,Z1189⟩,⟨Z1785,(R u121 Z2938 121),Z1785,Z1785⟩⟩,⟨⟨(R Z403 u80 80),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3521,(R Z403 u80 80)⟩,⟨Z903,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3938,Z903⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2686,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z1905,(R u121 (R u91 Z3041 91) 121),Z1905,Z1905⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u37 Z1972 37),(R Z3208 u94 94),(R u65 Z62 65)⟩,⟨(R u78 Z491 78),Z2335,Z3665,(R u78 Z491 78)⟩,⟨(R u91 Z982 91),Z2557,Z4116,(R u91 Z982 91)⟩,⟨(R u91 Z1423 91),(R u63 Z2811 63),(R u91 Z1423 91),(R u91 Z1423 91)⟩⟩,⟨⟨(R u65 Z118 65),(R Z2033 u36 36),Z3325,(R u65 Z118 65)⟩,⟨Z565,(R u78 Z2370 78),Z3773,Z565⟩,⟨(R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u22 22) u53 53),Z2600,(R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u22 22) u53 53),(R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u22 22) u53 53)⟩,⟨Z1712,(R u57 Z2923 57),Z1712,Z1712⟩⟩,⟨⟨Z181,Z2117,Z3430,Z181⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R u79 Z2412 79),Z3907,(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨(R u32 Z1200 32),(R u60 Z2649 60),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1809,(R u121 Z2942 121),Z1809,Z1809⟩⟩,⟨⟨(R u11 (R u1 Z420 1) 11),(R Z2221 u75 75),Z3560,(R u11 (R u1 Z420 1) 11)⟩,⟨(R u86 Z920 86),Z2473,Z4025,(R u86 Z920 86)⟩,⟨Z1305,Z2764,Z1305,Z1305⟩,⟨(R u37 Z1910 37),(R u57 Z3112 57),(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u101 Z1937 101),Z3158,(R u1 Z5 1)⟩,⟨Z463,Z2262,Z3633,Z463⟩,⟨(R u86 Z927 86),(R Z2487 u80 80),Z4039,(R u86 Z927 86)⟩,⟨Z1328,(R (R Z2778 u22 22) u53 53),Z1328,Z1328⟩⟩,⟨⟨(R u65 Z69 65),(R u101 Z1988 101),(R (R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64) u191 191),(R u65 Z69 65)⟩,⟨(R u78 Z498 78),(R Z2351 u14 14),Z3742,(R u78 Z498 78)⟩,⟨(R (R Z1010 u28 28) u148 148),(R (R Z2567 u58 58) u178 178),Z4126,(R (R Z1010 u28 28) u148 148)⟩,⟨(R u32 Z1501 32),(R u63 Z2824 63),(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩,⟨⟨Z149,Z2051,Z3352,Z149⟩,⟨(R (R Z612 u75 75) u80 80),(R u78 Z2375 78),Z3820,(R (R Z612 u75 75) u80 80)⟩,⟨(R u86 (R u85 Z1112 85) 86),(R (R Z2618 u59 59) u179 179),(R u86 (R u85 Z1112 85) 86),(R u86 (R u85 Z1112 85) 86)⟩,⟨Z1756,(R u121 Z2931 121),Z1756,Z1756⟩⟩,⟨⟨(R u86 (R u78 Z293 78) 86),Z2164,Z3495,(R u86 (R u78 Z293 78) 86)⟩,⟨(R u32 Z796 32),(R u79 Z2426 79),Z3916,(R u32 Z796 32)⟩,⟨Z1227,(R u60 Z2658 60),Z1227,Z1227⟩,⟨(R u37 Z1875 37),(R u121 Z2978 121),(R u37 Z1875 37),(R u37 Z1875 37)⟩⟩⟩,⟨⟨⟨Z35,Z1958,(R (R (R Z3179 u58 58) u64 64) u190 190),Z35⟩,⟨Z475,(R u37 Z2278 37),Z3641,Z475⟩,⟨Z943,(R u121 Z2516 121),(R (R Z4104 u36 36) u100 100),Z943⟩,⟨Z1338,Z2793,Z1338,Z1338⟩⟩,⟨⟨(R u11 (R u1 Z90 1) 11),(R u101 Z1999 101),(R (R (R Z3315 u96 96) u124 124) u127 127),(R u11 (R u1 Z90 1) 11)⟩,⟨(R u78 Z503 78),(R u78 Z2359 78),Z3749,(R u78 Z503 78)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2588,Z4137,(R (R Z1015 u28 28) u148 148)⟩,⟨(R (R Z1525 u14 14) u22 22),Z2859,(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩⟩,⟨⟨(R Z163 u36 36),(R Z2058 u100 100),Z3415,(R Z163 u36 36)⟩,⟨(R u79 (R u78 Z645 78) 79),Z2387,Z3854,(R u79 (R u78 Z645 78) 79)⟩,⟨(R u21 Z1142 21),Z2642,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R (R Z1761 u97 97) u100 100),(R u121 Z2935 121),(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩⟩,⟨⟨(R (R Z349 u69 69) u87 87),Z2169,Z3505,(R (R Z349 u69 69) u87 87)⟩,⟨Z897,Z2444,Z3931,Z897⟩,⟨(R (R Z1256 u17 17) u27 27),Z2674,(R (R Z1256 u17 17) u27 27),(R (R Z1256 u17 17) u27 27)⟩,⟨(R u101 Z1891 101),(R u121 Z2982 121),(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u37 Z1969 37),Z3205,(R u1 Z43 1)⟩,⟨(R u78 Z486 78),Z2329,Z3651,(R u78 Z486 78)⟩,⟨(R u91 Z970 91),Z2548,(R (R Z4110 u36 36) u100 100),(R u91 Z970 91)⟩,⟨(R u95 (R u91 Z1374 91) 95),(R u86 Z2798 86),(R u95 (R u91 Z1374 91) 95),(R u95 (R u91 Z1374 91) 95)⟩⟩,⟨⟨(R u11 (R u1 Z103 1) 11),Z2020,Z3321,(R u11 (R u1 Z103 1) 11)⟩,⟨(R u11 Z521 11),Z2367,Z3757,(R u11 Z521 11)⟩,⟨Z1039,Z2592,Z4150,Z1039⟩,⟨(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160),(R (R Z2884 u64 64) u184 184),(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160)⟩⟩,⟨⟨Z175,(R u121 Z2100 121),Z3424,Z175⟩,⟨(R u78 Z706 78),(R u63 Z2399 63),Z3900,(R u78 Z706 78)⟩,⟨(R u32 Z1190 32),Z2646,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R Z1787 u33 33) u36 36),(R u121 Z2939 121),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩⟩,⟨⟨(R Z404 u80 80),(R Z2218 u75 75),Z3524,(R Z404 u80 80)⟩,⟨(R (R Z904 u17 17) u22 22),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4017,(R (R Z904 u17 17) u22 22)⟩,⟨Z1288,(R (R Z2698 u100 100) u124 124),Z1288,Z1288⟩,⟨(R u37 Z1906 37),Z3105,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1983 u167 167),(R Z3209 u94 94),(R u65 Z63 65)⟩,⟨(R u78 Z492 78),Z2340,Z3666,(R u78 Z492 78)⟩,⟨(R (R Z985 u81 81) u87 87),Z2560,Z4117,(R (R Z985 u81 81) u87 87)⟩,⟨(R u91 Z1428 91),Z2812,(R u91 Z1428 91),(R u91 Z1428 91)⟩⟩,⟨⟨(R u65 Z126 65),(R Z2034 u36 36),Z3326,(R u65 Z126 65)⟩,⟨(R u11 Z566 11),(R u78 Z2371 78),Z3810,(R u11 Z566 11)⟩,⟨(R u86 (R u85 Z1103 85) 86),Z2607,(R u86 (R u85 Z1103 85) 86),(R u86 (R u85 Z1103 85) 86)⟩,⟨Z1729,(R u57 Z2925 57),Z1729,Z1729⟩⟩,⟨⟨Z184,Z2135,Z3475,Z184⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),Z2413,Z3908,(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨(R u32 Z1202 32),Z2651,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1811,(R u121 Z2943 121),Z1811,Z1811⟩⟩,⟨⟨(R u65 Z437 65),(R Z2222 u75 75),Z3598,(R u65 Z437 65)⟩,⟨(R u86 Z921 86),Z2478,Z4026,(R u86 Z921 86)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2765,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R u37 Z1911 37),(R u63 (R u57 Z3117 57) 63),(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u101 Z1938 101),Z3166,(R u1 Z9 1)⟩,⟨Z469,(R (R Z2273 u100 100) u124 124),Z3635,Z469⟩,⟨Z929,Z2488,Z4041,Z929⟩,⟨(R Z1335 u94 94),Z2790,(R Z1335 u94 94),(R Z1335 u94 94)⟩⟩,⟨⟨(R u65 Z70 65),(R u101 Z1995 101),(R (R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64) u191 191),(R u65 Z70 65)⟩,⟨Z499,(R Z2353 u14 14),Z3743,Z499⟩,⟨(R (R Z1011 u28 28) u148 148),Z2579,Z4131,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u32 Z1504 32),(R Z2829 u53 53),(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩,⟨⟨Z152,Z2052,Z3357,Z152⟩,⟨(R (R Z613 u75 75) u80 80),Z2382,Z3823,(R (R Z613 u75 75) u80 80)⟩,⟨(R (R u86 Z1128 86) u94 94),(R (R Z2619 u59 59) u179 179),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z1757,(R u121 Z2932 121),Z1757,Z1757⟩⟩,⟨⟨(R u79 Z331 79),Z2165,Z3496,(R u79 Z331 79)⟩,⟨(R u32 Z797 32),Z2435,Z3923,(R u32 Z797 32)⟩,⟨Z1235,Z2660,Z1235,Z1235⟩,⟨(R u37 Z1879 37),(R u121 Z2979 121),(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u37 Z1959 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u1 Z37 1)⟩,⟨Z479,(R u37 Z2284 37),Z3644,Z479⟩,⟨Z946,Z2541,(R (R Z4105 u36 36) u100 100),Z946⟩,⟨(R Z1339 u94 94),(R u86 Z2794 86),(R Z1339 u94 94),(R Z1339 u94 94)⟩⟩,⟨⟨(R u1 Z91 1),Z2009,Z3317,(R u1 Z91 1)⟩,⟨(R u78 Z504 78),Z2361,Z3752,(R u78 Z504 78)⟩,⟨Z1033,Z2589,Z4139,Z1033⟩,⟨(R u32 Z1620 32),Z2863,(R u32 Z1620 32),(R u32 Z1620 32)⟩⟩,⟨⟨(R Z164 u36 36),(R Z2060 u100 100),Z3417,(R Z164 u36 36)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u63 Z2388 63),Z3866,(R u79 (R u78 Z648 78) 79)⟩,⟨Z1182,Z2643,Z1182,Z1182⟩,⟨Z1765,(R u121 Z2936 121),Z1765,Z1765⟩⟩,⟨⟨(R Z400 u80 80),Z2170,Z3517,(R Z400 u80 80)⟩,⟨Z898,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3932,Z898⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2677,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u101 Z1895 101),(R u121 Z3039 121),(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u37 Z1970 37),(R Z3206 u94 94),(R u1 Z44 1)⟩,⟨Z488,Z2330,Z3661,Z488⟩,⟨(R u91 Z971 91),Z2551,(R (R Z4112 u36 36) u100 100),(R u91 Z971 91)⟩,⟨(R u91 (R Z1391 u75 75) 91),(R u86 Z2799 86),(R u91 (R Z1391 u75 75) 91),(R u91 (R Z1391 u75 75) 91)⟩⟩,⟨⟨(R u1 Z104 1),Z2025,Z3322,(R u1 Z104 1)⟩,⟨(R (R (R u11 Z533 11) u15 15) u27 27),(R u78 Z2368 78),Z3765,(R (R (R u11 Z533 11) u15 15) u27 27)⟩,⟨Z1040,Z2593,Z4152,Z1040⟩,⟨(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160),(R (R Z2885 u64 64) u184 184),(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160)⟩⟩,⟨⟨Z178,(R u121 Z2102 121),Z3427,Z178⟩,⟨(R (R u78 Z719 78) u80 80),(R Z2404 u15 15),Z3901,(R (R u78 Z719 78) u80 80)⟩,⟨(R u32 Z1191 32),Z2647,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R Z1788 u33 33) u36 36),(R u121 Z2940 121),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩⟩,⟨⟨(R Z405 u80 80),(R Z2219 u75 75),Z3525,(R Z405 u80 80)⟩,⟨(R (R Z906 u17 17) u22 22),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z4022 u36 36) u100 100),(R (R Z906 u17 17) u22 22)⟩,⟨Z1293,(R (R Z2699 u100 100) u124 124),Z1293,Z1293⟩,⟨(R u37 Z1907 37),(R u63 (R u57 Z3106 57) 63),(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z1985 101),(R Z3210 u94 94),(R u65 Z64 65)⟩,⟨Z495,Z2341,Z3668,Z495⟩,⟨Z989,(R (R Z2562 u58 58) u178 178),Z4120,Z989⟩,⟨Z1434,(R u63 Z2814 63),Z1434,Z1434⟩⟩,⟨⟨(R u65 Z130 65),Z2045,Z3327,(R u65 Z130 65)⟩,⟨(R u11 Z567 11),Z2372,Z3811,(R u11 Z567 11)⟩,⟨(R u86 (R u85 Z1106 85) 86),Z2613,(R u86 (R u85 Z1106 85) 86),(R u86 (R u85 Z1106 85) 86)⟩,⟨Z1732,(R u57 Z2927 57),Z1732,Z1732⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3488,(R u78 Z284 78)⟩,⟨(R u95 (R u79 Z764 79) 95),(R u79 Z2415 79),Z3909,(R u95 (R u79 Z764 79) 95)⟩,⟨(R u86 Z1220 86),(R u60 Z2652 60),(R u86 Z1220 86),(R u86 Z1220 86)⟩,⟨(R (R Z1813 u97 97) u100 100),(R u121 Z2944 121),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩⟩,⟨⟨(R Z455 u75 75),Z2250,Z3601,(R Z455 u75 75)⟩,⟨(R u86 Z922 86),(R Z2483 u80 80),Z4027,(R u86 Z922 86)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2770,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R u37 Z1913 37),(R u63 (R u57 Z3118 57) 63),(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u101 Z1939 101),Z3168,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z473,(R (R Z2274 u100 100) u124 124),Z3637,Z473⟩,⟨Z936,(R u57 Z2490 57),Z4046,Z936⟩,⟨(R Z1336 u94 94),Z2791,(R Z1336 u94 94),(R Z1336 u94 94)⟩⟩,⟨⟨(R u65 Z71 65),(R u101 Z1996 101),Z3304,(R u65 Z71 65)⟩,⟨Z501,(R Z2354 u14 14),Z3746,Z501⟩,⟨(R (R Z1013 u28 28) u148 148),Z2580,Z4133,(R (R Z1013 u28 28) u148 148)⟩,⟨Z1507,Z2838,Z1507,Z1507⟩⟩,⟨⟨Z155,Z2053,Z3359,Z155⟩,⟨(R (R Z614 u75 75) u80 80),Z2383,Z3824,(R (R Z614 u75 75) u80 80)⟩,⟨(R u21 Z1130 21),Z2630,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1758,(R u121 Z2933 121),Z1758,Z1758⟩⟩,⟨⟨(R u79 Z335 79),Z2166,Z3500,(R u79 Z335 79)⟩,⟨(R (R Z799 u14 14) u15 15),Z2437,(R (R Z3928 u36 36) u100 100),(R (R Z799 u14 14) u15 15)⟩,⟨(R u57 Z1242 57),(R u60 Z2662 60),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2980 121),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u37 Z1960 37),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u1 Z38 1)⟩,⟨(R Z480 u14 14),(R u101 Z2322 101),Z3645,(R Z480 u14 14)⟩,⟨(R (R Z957 u17 17) u27 27),Z2544,(R (R Z4106 u36 36) u100 100),(R (R Z957 u17 17) u27 27)⟩,⟨(R Z1340 u94 94),Z2796,(R Z1340 u94 94),(R Z1340 u94 94)⟩⟩,⟨⟨(R u1 Z92 1),Z2011,Z3318,(R u1 Z92 1)⟩,⟨Z505,(R u78 Z2362 78),Z3753,Z505⟩,⟨Z1035,Z2590,Z4141,Z1035⟩,⟨(R (R u32 (R (R Z1627 u28 28) u31 31) 32) u160 160),(R (R Z2880 u64 64) u184 184),(R (R u32 (R (R Z1627 u28 28) u31 31) 32) u160 160),(R (R u32 (R (R Z1627 u28 28) u31 31) 32) u160 160)⟩⟩,⟨⟨Z172,(R u121 Z2093 121),Z3418,Z172⟩,⟨(R u78 Z702 78),(R u63 Z2390 63),Z3868,(R u78 Z702 78)⟩,⟨(R u32 Z1187 32),Z2644,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1782,(R u121 Z2937 121),Z1782,Z1782⟩⟩,⟨⟨(R Z401 u80 80),(R u11 Z2188 11),Z3519,(R Z401 u80 80)⟩,⟨Z899,(R (R Z2457 u44 44) u176 176),Z3933,Z899⟩,⟨(R u121 Z1271 121),Z2680,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 (R u91 Z3040 91) 121),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 Z1971 37),(R Z3207 u94 94),(R u1 Z45 1)⟩,⟨Z489,Z2332,Z3663,Z489⟩,⟨Z972,Z2553,Z4115,Z972⟩,⟨(R u91 Z1422 91),Z2806,(R u91 Z1422 91),(R u91 Z1422 91)⟩⟩,⟨⟨(R u65 Z117 65),Z2026,Z3323,(R u65 Z117 65)⟩,⟨(R (R (R u11 Z538 11) u15 15) u27 27),Z2369,Z3769,(R (R (R u11 Z538 11) u15 15) u27 27)⟩,⟨(R u21 Z1050 21),Z2594,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2902,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨Z179,(R u121 Z2106 121),Z3428,Z179⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z2409,(R (R Z3906 u36 36) u100 100),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R u32 Z1199 32),Z2648,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z1808,(R u121 Z2941 121),Z1808,Z1808⟩⟩,⟨⟨(R u11 (R u1 Z408 1) 11),(R Z2220 u75 75),Z3557,(R u11 (R u1 Z408 1) 11)⟩,⟨(R (R Z908 u17 17) u22 22),Z2467,Z4023,(R (R Z908 u17 17) u22 22)⟩,⟨Z1294,Z2753,Z1294,Z1294⟩,⟨(R u37 Z1908 37),(R u57 Z3111 57),(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1986 101),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u65 Z65 65)⟩,⟨(R u78 Z496 78),Z2343,Z3670,(R u78 Z496 78)⟩,⟨Z990,(R (R Z2563 u58 58) u178 178),Z4122,Z990⟩,⟨(R (R Z1446 u96 96) u124 124),(R u63 Z2815 63),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩⟩,⟨⟨(R Z139 u75 75),Z2046,Z3328,(R Z139 u75 75)⟩,⟨(R u11 Z570 11),(R u78 Z2373 78),Z3816,(R u11 Z570 11)⟩,⟨(R u86 (R u85 Z1108 85) 86),(R (R Z2615 u59 59) u179 179),(R u86 (R u85 Z1108 85) 86),(R u86 (R u85 Z1108 85) 86)⟩,⟨(R (R Z1735 u33 33) u36 36),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩⟩,⟨⟨(R u86 (R u78 Z287 78) 86),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3491,(R u86 (R u78 Z287 78) 86)⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),(R u79 Z2417 79),Z3910,(R (R u79 (R Z772 u75 75) 79) u80 80)⟩,⟨(R u86 Z1221 86),Z2654,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R (R Z1814 u97 97) u100 100),(R u121 Z2945 121),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩⟩,⟨⟨Z459,Z2253,Z3613,Z459⟩,⟨Z924,(R Z2484 u80 80),Z4030,Z924⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2776 u22 22) u53 53),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u101 Z1934 101),(R u121 Z3137 121),(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
