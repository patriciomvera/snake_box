import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s2689890 : Store4 := (node (node (node (node (node (lf 1106053) (lf 16845873339) (lf 2072701) (lf 1106053)) (node (lf 14295441557) (lf 15638077639) (lf 1572928) (lf 14295441557)) (node (lf 1315106070263595045) (lf 14564384921) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 35737416605737) (lf 843814) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 13356032135) (lf 139100906021045) (lf 17249050873) (lf 13356032135)) (node (lf 14429659287) (lf 15906480269) (lf 138552693194836) (lf 14429659287)) (node (lf 11342766215) (lf 14698569883) (lf 11342766215) (lf 11342766215)) (node (lf 1466419) (lf 1941613) (lf 1466419) (lf 1466419))) (node (node (lf 9731940485) (lf 1581247) (lf 3277149) (lf 9731940485)) (node (lf 828746454143238280) (lf 1712333) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8560118009301034123400) (lf 2072797) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 101716973625493) (lf 7382859824) (lf 101716973625493) (lf 101716973625493))) (node (node (lf 936845489248239752) (lf 14295867589) (lf 138548129792016) (lf 936845489248239752)) (node (lf 120958896783500) (lf 990909030104334484) (lf 120958896783500) (lf 120958896783500)) (node (lf 3288719399) (lf 140752388292816) (lf 3288719399) (lf 3288719399)) (node (lf 1107989973884518550) (lf 16712130775) (lf 1107989973884518550) (lf 1107989973884518550)))) (node (node (node (lf 11074084997) (lf 9224227824150620029082) (lf 141304224653501) (lf 11074084997)) (node (lf 14295408773) (lf 14027366537) (lf 126456722931776) (lf 14295408773)) (node (lf 125905424130181) (lf 14564368537) (lf 125905424130181) (lf 125905424130181)) (node (lf 3288670225) (lf 9076870068535266394278) (lf 3288670225) (lf 3288670225))) (node (node (lf 92918464454791) (lf 139101174472877) (lf 3227941) (lf 92918464454791)) (node (lf 1237127) (lf 14027448463) (lf 138555109113976) (lf 1237127)) (node (lf 15503581351) (lf 23354900573) (lf 15503581351) (lf 15503581351)) (node (lf 12148170899) (lf 139104127590605) (lf 12148170899) (lf 12148170899))) (node (node (lf 11610988677) (lf 1581121) (lf 3285391) (lf 11610988677)) (node (lf 972878684850667656) (lf 14430150867) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1433773) (lf 1826911) (lf 1433773) (lf 1433773)) (node (lf 846776247694688404) (lf 999474) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 14161207443) (lf 15369543813) (lf 1245208) (lf 14161207443)) (node (lf 14966546575) (lf 6308945942) (lf 14966546575) (lf 14966546575)) (node (lf 11879702695) (lf 884837) (lf 11879702695) (lf 11879702695)) (node (lf 16711622837) (lf 2023639) (lf 16711622837) (lf 16711622837)))) (node (node (node (lf 13221666949) (lf 35738221977645) (lf 1153060608667254972) (lf 13221666949)) (node (lf 10268893331) (lf 1044953874766020744) (lf 1753174) (lf 10268893331)) (node (lf 810742502202318980) (lf 2040025) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 106114751783057) (lf 136904835916005) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 11342520455) (lf 16980091061) (lf 3162411) (lf 11342520455)) (node (lf 1253401) (lf 16040845519) (lf 1253401) (lf 1253401)) (node (lf 26940786647049) (lf 139103053766869) (lf 26940786647049) (lf 26940786647049)) (node (lf 1482805) (lf 138554371571884) (lf 1482805) (lf 1482805))) (node (node (lf 13892722831) (lf 35738289143840) (lf 98965710602256) (lf 13892722831)) (node (lf 14698111123) (lf 14430134419) (lf 14698111123) (lf 14698111123)) (node (lf 4094009381) (lf 1827031) (lf 4094009381) (lf 4094009381)) (node (lf 12819308695) (lf 2056419) (lf 12819308695) (lf 12819308695))) (node (node (lf 46732801155093) (lf 15503843527) (lf 126454038577176) (lf 46732801155093)) (node (lf 122058542629014) (lf 9076770979996205891734) (lf 122058542629014) (lf 122058542629014)) (node (lf 11745419407) (lf 1062977070778040516) (lf 11745419407) (lf 11745419407)) (node (lf 12416524441) (lf 1121531562716496056) (lf 12416524441) (lf 12416524441)))) (node (node (node (lf 13355786375) (lf 11658900734477227950124) (lf 8188182622) (lf 13355786375)) (node (lf 1253527) (lf 15906513101) (lf 2064508) (lf 1253527)) (node (lf 161631296618535) (lf 16846135515) (lf 161631296618535) (lf 161631296618535)) (node (lf 864788446912544936) (lf 136904835915945) (lf 864788446912544936) (lf 864788446912544936))) (node (node (lf 11342520453) (lf 4362592303) (lf 3277107) (lf 11342520453)) (node (lf 13745371906056) (lf 22549241872) (lf 13745371906056) (lf 13745371906056)) (node (lf 26391030824968) (lf 16980353237) (lf 26391030824968) (lf 26391030824968)) (node (lf 32988906012692) (lf 131407143362735) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 792713258540826760) (lf 1153027620231151800) (lf 117657408552976) (lf 792713258540826760)) (node (lf 14832607373) (lf 696340) (lf 14832607373) (lf 14832607373)) (node (lf 11611185293) (lf 1153043565163249872) (lf 11611185293) (lf 11611185293)) (node (lf 1107989974287270054) (lf 1859763) (lf 1107989974287270054) (lf 1107989974287270054))) (node (node (lf 14295408787) (lf 118211393151111) (lf 116559507521576) (lf 14295408787)) (node (lf 1351717) (lf 1777879) (lf 1351717) (lf 1351717)) (node (lf 8781505959783715618958) (lf 1062977070777794724) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 4094124083) (lf 16980599003) (lf 4094124083) (lf 4094124083))))) (node (node (node (node (lf 1204357) (lf 16845889723) (lf 68727664902236) (lf 1204357)) (node (lf 117108257235077) (lf 14027382921) (lf 116561118134336) (lf 117108257235077)) (node (lf 95119098552453) (lf 136903762043033) (lf 95119098552453) (lf 95119098552453)) (node (lf 3288703017) (lf 7382818854) (lf 3288703017) (lf 3288703017))) (node (node (lf 7305658333200028598407) (lf 16980091067) (lf 17249050817) (lf 7305658333200028598407)) (node (lf 1237139) (lf 8707854109071898083468) (lf 125358687682646) (lf 1237139)) (node (lf 15503532199) (lf 9224371956933029675162) (lf 15503532199) (lf 15503532199)) (node (lf 3959857203) (lf 8389501029) (lf 3959857203) (lf 3959857203))) (node (node (lf 11611021453) (lf 12953575599) (lf 3293533) (lf 11611021453)) (node (lf 972861642219094152) (lf 14027432081) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 385069) (lf 139103053717709) (lf 385069) (lf 385069)) (node (lf 846777897163571364) (lf 7382630448) (lf 846777897163571364) (lf 846777897163571364))) (node (node (lf 10134659219) (lf 15369609413) (lf 92369177608216) (lf 10134659219)) (node (lf 120958896734348) (lf 990910679573102740) (lf 120958896734348) (lf 120958896734348)) (node (lf 4228259887) (lf 140752254075088) (lf 4228259887) (lf 4228259887)) (node (lf 12953526453) (lf 2040055) (lf 12953526453) (lf 12953526453)))) (node (node (node (lf 11074117765) (lf 1548349) (lf 1153060609606910172) (lf 11074117765)) (node (lf 14295670933) (lf 14564237449) (lf 136352327729216) (lf 14295670933)) (node (lf 99517413499013) (lf 16711885013) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362477585) (lf 9076843046387410583718) (lf 4362477585) (lf 4362477585))) (node (node (lf 9731907719) (lf 16980123837) (lf 3162407) (lf 9731907719)) (node (lf 14429642887) (lf 14966972615) (lf 14429642887) (lf 14429642887)) (node (lf 15503515783) (lf 14832853205) (lf 15503515783) (lf 15503515783)) (node (lf 1532083) (lf 139104127590573) (lf 1532083) (lf 1532083))) (node (node (lf 13758472325) (lf 35738356260897) (lf 3252619) (lf 13758472325)) (node (lf 1269907) (lf 14698586323) (lf 1269907) (lf 1269907)) (node (lf 1532077) (lf 14967070935) (lf 1532077) (lf 1532077)) (node (lf 846777897163456660) (lf 2056439) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 14161240211) (lf 125907840311429) (lf 116558433779736) (lf 14161240211)) (node (lf 14966841499) (lf 712726) (lf 14966841499) (lf 14966841499)) (node (lf 11879702671) (lf 7248584740) (lf 11879702671) (lf 11879702671)) (node (lf 12953526441) (lf 2039929) (lf 12953526441) (lf 12953526441)))) (node (node (node (lf 13221798021) (lf 68723839311925) (lf 8255299679) (lf 13221798021)) (node (lf 10268893331) (lf 1044953874766004360) (lf 1867876) (lf 10268893331)) (node (lf 1026915284316102788) (lf 1777817) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 106114751766697) (lf 15638257893) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 9731907717) (lf 16980091053) (lf 3244331) (lf 9731907717)) (node (lf 18143619768341) (lf 16040714383) (lf 18143619768341) (lf 18143619768341)) (node (lf 26391030841380) (lf 14832853205) (lf 26391030841380) (lf 26391030841380)) (node (lf 29140480991253) (lf 1957999) (lf 29140480991253) (lf 29140480991253))) (node (node (lf 11745222791) (lf 35738289045536) (lf 105562780467216) (lf 11745222791)) (node (lf 10403094669) (lf 14698569875) (lf 10403094669) (lf 10403094669)) (node (lf 11879686309) (lf 1827023) (lf 11879686309) (lf 11879686309)) (node (lf 12416508055) (lf 2056403) (lf 12416508055) (lf 12416508055))) (node (node (lf 10268876947) (lf 15503909063) (lf 136349643374616) (lf 10268876947)) (node (lf 122058542629006) (lf 9076798002144061472918) (lf 122058542629006) (lf 122058542629006)) (node (lf 16040452263) (lf 1062977070778040484) (lf 16040452263) (lf 16040452263)) (node (lf 16711622825) (lf 1153058409375531192) (lf 16711622825) (lf 16711622825)))) (node (node (node (lf 11208351879) (lf 106115557187765) (lf 8188182590) (lf 11208351879)) (node (lf 14429659287) (lf 14832738501) (lf 125358553464916) (lf 14429659287)) (node (lf 161635054764071) (lf 14832853147) (lf 161635054764071) (lf 161635054764071)) (node (lf 797232803100295312) (lf 15638257833) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 11342585993) (lf 12953575611) (lf 3178813) (lf 11342585993)) (node (lf 17593863929864) (lf 1712335) (lf 17593863929864) (lf 17593863929864)) (node (lf 8560118009301034123428) (lf 1810645) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 29140413874196) (lf 16040706222) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 936828446616682632) (lf 1153027620231151792) (lf 125353990062096) (lf 936828446616682632)) (node (lf 103364428988556) (lf 990910679573217476) (lf 103364428988556) (lf 103364428988556)) (node (lf 15906218149) (lf 122060556402896) (lf 15906218149) (lf 15906218149)) (node (lf 1107989974287270038) (lf 1728691) (lf 1107989974287270038) (lf 1107989974287270038))) (node (node (lf 117110136283283) (lf 127008023044231) (lf 105565196386356) (lf 117110136283283)) (node (lf 29140078370853) (lf 16711885015) (lf 29140078370853) (lf 29140078370853)) (node (lf 1450033) (lf 1892455) (lf 1450033) (lf 1450033)) (node (lf 4228341811) (lf 16980598971) (lf 4228341811) (lf 4228341811))))) (node (node (node (node (lf 9798992004) (lf 12550824091) (lf 68727664902204) (lf 9798992004)) (node (lf 117110136316053) (lf 14564253833) (lf 117660629778496) (lf 117110136316053)) (node (lf 99517145063557) (lf 1777877) (lf 99517145063557) (lf 99517145063557)) (node (lf 35737416572945) (lf 131407143297191) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 1122313) (lf 106115557138605) (lf 17249018049) (lf 1122313)) (node (lf 14429642899) (lf 14027448519) (lf 126458199326806) (lf 14429642899)) (node (lf 127004935774343) (lf 1810525) (lf 127004935774343) (lf 127004935774343)) (node (lf 168229171789875) (lf 8389500973) (lf 168229171789875) (lf 168229171789875))) (node (node (lf 13758505101) (lf 1564859) (lf 3318163) (lf 13758505101)) (node (lf 972878684850667668) (lf 14027432081) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 483373) (lf 14832804045) (lf 483373) (lf 483373)) (node (lf 846777897163571348) (lf 7248412720) (lf 846777897163571348) (lf 846777897163571348))) (node (node (lf 10403094675) (lf 15369674949) (lf 98966247473176) (lf 10403094675)) (node (lf 10403111055) (lf 1761367) (lf 10403111055) (lf 10403111055)) (node (lf 7449485359) (lf 15504023779) (lf 7449485359) (lf 7449485359)) (node (lf 12416622761) (lf 16577781975) (lf 12416622761) (lf 12416622761)))) (node (node (node (lf 13221601413) (lf 35738222026805) (lf 1153060609606779068) (lf 13221601413)) (node (lf 7822230218758660702340) (lf 1044953874766020804) (lf 138551351017536) (lf 7822230218758660702340)) (node (lf 125906229502117) (lf 14564368537) (lf 125906229502117) (lf 125906229502117)) (node (lf 106114751783081) (lf 9076870068535266164902) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 92919001325703) (lf 12685058221) (lf 3227943) (lf 92919001325703)) (node (lf 1761431) (lf 16040714439) (lf 1761431) (lf 1761431)) (node (lf 1035923583082487942) (lf 16980353243) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1466515) (lf 139104127393965) (lf 1466515) (lf 1466515))) (node (node (lf 9731956871) (lf 35738356162593) (lf 3187075) (lf 9731956871)) (node (lf 1532059) (lf 14295916691) (lf 1532059) (lf 1532059)) (node (lf 1532079) (lf 1827035) (lf 1532079) (lf 1532079)) (node (lf 12416606375) (lf 2023635) (lf 12416606375) (lf 12416606375))) (node (node (lf 7748434236364146507923) (lf 125908377182341) (lf 117657945423896) (lf 7748434236364146507923)) (node (lf 104463940632718) (lf 8191327264458147414166) (lf 104463940632718) (lf 104463940632718)) (node (lf 16040468655) (lf 827428) (lf 16040468655) (lf 16040468655)) (node (lf 12953526425) (lf 1153058410315186392) (lf 12953526425) (lf 12953526425)))) (node (node (node (lf 10134560903) (lf 68723839311917) (lf 8255299647) (lf 10134560903)) (node (lf 118207768879251) (lf 1794255) (lf 1884262) (lf 118207768879251)) (node (lf 1026919682631049348) (lf 16711884953) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 97318390276241) (lf 128108608659625) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 92919001325701) (lf 1564735) (lf 3309867) (lf 92919001325701)) (node (lf 18143619768329) (lf 8781650092566125265038) (lf 18143619768329) (lf 18143619768329)) (node (lf 22542538801160) (lf 16980353243) (lf 22542538801160) (lf 22542538801160)) (node (lf 33538661720085) (lf 909415) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 13892706439) (lf 35738154827808) (lf 1179664) (lf 13892706439)) (node (lf 12684845205) (lf 981902380739747986) (lf 12684845205) (lf 12684845205)) (node (lf 15906250925) (lf 14967070935) (lf 15906250925) (lf 15906250925)) (node (lf 16577454247) (lf 2056371) (lf 16577454247) (lf 16577454247))) (node (node (lf 117108257235091) (lf 14430036103) (lf 105564391079976) (lf 117108257235091)) (node (lf 122058542596238) (lf 14564384981) (lf 122058542596238) (lf 122058542596238)) (node (lf 16040583343) (lf 1044961022799544484) (lf 16040583343) (lf 16040583343)) (node (lf 16711622809) (lf 2056315) (lf 16711622809) (lf 16711622809)))) (node (node (node (lf 11208417415) (lf 139101174472891) (lf 8188051518) (lf 11208417415)) (node (lf 10268893319) (lf 15906480325) (lf 126458065109076) (lf 10268893319)) (node (lf 11745435815) (lf 16846151899) (lf 11745435815) (lf 11745435815)) (node (lf 864788446912512144) (lf 16712016101) (lf 864788446912512144) (lf 864788446912512144))) (node (node (lf 11342651529) (lf 12953575611) (lf 3293521) (lf 11342651529)) (node (lf 101715094462601) (lf 14027448465) (lf 101715094462601) (lf 101715094462601)) (node (lf 8560081976655523119240) (lf 16980353229) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 32988905898004) (lf 7449976913) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 936845489248256140) (lf 1153027620231119024) (lf 126453501706256) (lf 936845489248256140)) (node (lf 120956615032972) (lf 990910679573217428) (lf 120956615032972) (lf 120956615032972)) (node (lf 15906349229) (lf 140752388325592) (lf 15906349229) (lf 15906349229)) (node (lf 1107986675349635222) (lf 1126035161941164210) (lf 1107986675349635222) (lf 1107986675349635222))) (node (node (lf 10268876933) (lf 1035945575865442438) (lf 1474612) (lf 10268876933)) (node (lf 55528894308389) (lf 14564384921) (lf 55528894308389) (lf 55528894308389)) (node (lf 35737416622121) (lf 901223) (lf 35737416622121) (lf 35737416622121)) (node (lf 8254906427) (lf 16846119099) (lf 8254906427) (lf 8254906427))))) (node (node (node (node (lf 10000343173) (lf 16845856923) (lf 68727664771132) (lf 10000343173)) (node (lf 12147925125) (lf 15638077637) (lf 125357211287616) (lf 12147925125)) (node (lf 125906229469349) (lf 16711885013) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362477609) (lf 9076870068535266394310) (lf 4362477609) (lf 4362477609))) (node (node (lf 22541666230281) (lf 12953559221) (lf 141304157634752) (lf 22541666230281)) (node (lf 14429642899) (lf 16040730831) (lf 126459138850916) (lf 14429642899)) (node (lf 11745419399) (lf 23354646612) (lf 11745419399) (lf 11745419399)) (node (lf 1482931) (lf 1639378441399468076) (lf 1482931) (lf 1482931))) (node (node (lf 112711552868493) (lf 1564847) (lf 3260781) (lf 112711552868493)) (node (lf 7969822186296669536392) (lf 1712273) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 163831125229612) (lf 16980353237) (lf 163831125229612) (lf 163831125229612)) (node (lf 828761849185206420) (lf 1007667) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 14161191059) (lf 14295801989) (lf 105563317338136) (lf 14161191059)) (node (lf 12819062935) (lf 770135) (lf 12819062935) (lf 12819062935)) (node (lf 7449468967) (lf 1876069) (lf 7449468967) (lf 7449468967)) (node (lf 12416622745) (lf 2023655) (lf 12416622745) (lf 12416622745)))) (node (node (node (lf 11074183301) (lf 68723839311931) (lf 1139548160517701820) (lf 11074183301)) (node (lf 1237015) (lf 1044953874094915720) (lf 1736788) (lf 1237015)) (node (lf 125906229436549) (lf 136903762026649) (lf 125906229436549) (lf 125906229436549)) (node (lf 97318524493969) (lf 9076870067985174806694) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 10268778631) (lf 139100905971885) (lf 3260711) (lf 10268778631)) (node (lf 14429642887) (lf 13893165199) (lf 14429642887) (lf 14429642887)) (node (lf 1384489) (lf 1810651) (lf 1384489) (lf 1384489)) (node (lf 12550824083) (lf 130307430383788) (lf 12550824083) (lf 12550824083))) (node (node (lf 11745239183) (lf 35738289143856) (lf 92368640737296) (lf 11745239183)) (node (lf 1794203) (lf 14698602707) (lf 1794203) (lf 1794203)) (node (lf 12483674284) (lf 14967038159) (lf 12483674284) (lf 12483674284)) (node (lf 12819308711) (lf 2023603) (lf 12819308711) (lf 12819308711))) (node (node (lf 1220629) (lf 14430101703) (lf 125354526933016) (lf 1220629)) (node (lf 122056126677134) (lf 9076798002144061571222) (lf 122056126677134) (lf 122056126677134)) (node (lf 12819226791) (lf 7248584740) (lf 12819226791) (lf 12819226791)) (node (lf 16711688377) (lf 1153058410315055288) (lf 16711688377) (lf 16711688377)))) (node (node (node (lf 11208302727) (lf 68723570810925) (lf 7449862207) (lf 11208302727)) (node (lf 10268893319) (lf 14631420108) (lf 2031736) (lf 10268893319)) (node (lf 1368103) (lf 16711884953) (lf 1368103) (lf 1368103)) (node (lf 106114751766673) (lf 16712016103) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 10268778629) (lf 4362592315) (lf 3227955) (lf 10268778629)) (node (lf 17593863946260) (lf 1712209) (lf 17593863946260) (lf 17593863946260)) (node (lf 26391030841352) (lf 14832804045) (lf 26391030841352) (lf 26391030841352)) (node (lf 32988906012708) (lf 909359) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 13892968591) (lf 869299194305118384) (lf 116557896908816) (lf 13892968591)) (node (lf 14832328845) (lf 753749) (lf 14832328845) (lf 14832328845)) (node (lf 12684992677) (lf 17248805081) (lf 12684992677) (lf 12684992677)) (node (lf 855785096216887446) (lf 1859795) (lf 855785096216887446) (lf 855785096216887446))) (node (node (lf 12147925139) (lf 15503777927) (lf 1376296) (lf 12147925139)) (node (lf 35736342700049) (lf 119311441764505) (lf 35736342700049) (lf 35736342700049)) (node (lf 16040452239) (lf 1062975421309026468) (lf 16040452239) (lf 16040452239)) (node (lf 9150449853405299277976) (lf 1024123) (lf 9150449853405299277976) (lf 9150449853405299277976)))) (node (node (node (lf 13355901063) (lf 12685107381) (lf 7382745150) (lf 13355901063)) (node (lf 118207768879239) (lf 15906611405) (lf 136353669906516) (lf 118207768879239)) (node (lf 96218610196615) (lf 14967070875) (lf 96218610196615) (lf 96218610196615)) (node (lf 864788446778294416) (lf 16712016041) (lf 864788446778294416) (lf 864788446778294416))) (node (node (lf 6198790635083801870468) (lf 12953575599) (lf 3178845) (lf 6198790635083801870468)) (node (lf 101715094446217) (lf 14027448465) (lf 101715094446217) (lf 101715094446217)) (node (lf 8560118005452542083208) (lf 1810637) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 103916265447589) (lf 7449976881) (lf 103916265447589) (lf 103916265447589))) (node (node (lf 936845489248256136) (lf 1153027620096901296) (lf 136349106503696) (lf 936845489248256136)) (node (lf 120958896783508) (lf 972894631594852500) (lf 120958896783508) (lf 120958896783508)) (node (lf 15906218125) (lf 140752388325584) (lf 15906218125) (lf 15906218125)) (node (lf 1107989974287171734) (lf 16712130791) (lf 1107989974287171734) (lf 1107989974287171734))) (node (node (lf 12147957909) (lf 14027382981) (lf 116560312827956) (lf 12147957909)) (node (lf 1315106069726691365) (lf 16711885015) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 3288719401) (lf 7382818854) (lf 3288719401) (lf 3288719401)) (node (lf 12819341499) (lf 138555311210682) (lf 12819341499) (lf 12819341499))))))
set_option maxRecDepth 65536 in
private def p2689890 : Prog := (q (q (q (q (q (q (q (q (q (w 0x77a255c347081d 0x72a0ebc1d7079e 0x42e043810b045a 0x10720efc1a703b5) (w 0x1c40dc44ad87ee 0xf3c1ec8388895f 0x12ce1da841a8963 0xd4c25ac34d052d)) (q (w 0x24404b8004896f 0xbb41e682f28123 0xbb61a7826f012f 0x1232179c449085d) (w 0x53a217c421084a 0x127a121c23d0486 0x11aa25cc317061a 0x12e625c84730616))) (q (q (w 0x12ee189831108e5 0xbc2223c449088d 0xfdc20c444984e6 0x12fe1a882ee897b) (w 0x106a260c26105b5 0x9d404b44c387ee 0x131e1e781c4898b 0xb8a0c9c193029d)) (q (w 0xf8c1f844c984c2 0xf841f744cb873e 0x133e0d481c4899b 0x53a268c2750009) (w 0xd1c16e44d387f6 0x135e13a82f089ab 0x7121c6c3e70719 0x4740eb44d98462)))) (q (q (q (w 0x13660d384d889b7 0x25a26ec3a10821 0xf6c0ee44df86a2 0x6840ee44e1879a) (w 0x10d621a814689c7 0x13961cd81250281 0x34616980d10645 0x132218cc31907b9)) (q (w 0xfdc20344e7868a 0x6de07e81b689d3 0xec2275c26506e9 0x13b61b8837502b6) (w 0x13b2277c0fd0265 0x69c0e344f184da 0x33c19a832289e7 0x88c119814e866b))) (q (q (w 0x4600882a28447 0x1b227ac0fd06d9 0x55c0a744f78352 0x77c0e381c5048a) (w 0x6ac1ee44f9834e 0x13f6019829289f7 0x53a267c077099d 0x21c26c44ff8356)) (q (w 0x140e1fb84028a03 0x10121b7c0fd06dd 0x7bc1f94505874a 0x5bc0b4825a87e7) (w 0x142606680f08a0f 0x2da285c213080d 0x13fc0ed450d811e 0x69c0e144ff8252))))) (q (q (q (q (w 0x6e2288c10d0a1f 0x142c1098071078e 0x10ce21981468a17 0x53a10dc21b029d) (w 0x13ba10fc22d043e 0x3c0e244ef830e 0x55e0ab81c48a27 0x77a28ac1e90a1d)) (q (w 0xeac1b9451783d2 0x100e1d184028a33 0xdd228dc0cf052d 0x89c0e2451d84da) (w 0x10c02e451f80de 0x6e41e384068a43 0xb340d683dc8373 0x148e065806c880f))) (q (q (w 0xb340d6852580f2 0xc5e18b83f08a4f 0x37a294c049029d 0x7d41f8452b819e) (w 0x81c10283dc8a5b 0xe9410b8404840b 0x85e04782ea840f 0x146a10dc2250435)) (q (w 0x12dc07a80f1055e 0xe961a8835a855f 0xa4a297c3a10781 0xbec26645318012) (w 0x14ce1da8418899b 0xf7c1c883650715 0x69c28985148a6b 0x29c16882f08a27)))) (q (q (q (w 0xe741f8453787d2 0x840ee45398622 0xab41dd401f803e 0x14f61b283888a77) (w 0x14fe188839707e1 0x3222a0c16f0259 0x7c2a04543802e 0x28417881dd03b6)) (q (w 0x15161da837e8a83 0xd8a2a3c3b506f9 0x152e19e85498582 0x15361a5832f06b9) (w 0x3122a7c3a30809 0xfc22a8c0c9000e 0x8222a9c3df0722 0x240e54555819a))) (q (q (w 0xfc1484557800e 0x156606680de807f 0x3d200cc0190715 0x43c0e3455b809e) (w 0x77c0b781dc8abb 0xf9c0ef416f834e 0x55e0ab81c68abf 0x91c0eb817101e9)) (q (w 0x13e60b784f88ac3 0x8a6114821d029d 0xdda0c4c18908a5 0x564089456387a2) (w 0xbe417645658016 0x145e1f1851685db 0x144a272c03109c9 0xf7c29f451383d2)))))) (q (q (q (q (q (w 0x132e0f984ca8a7f 0x51a27fc3e709fd 0x10dc0d241478862 0x69621c81a48863) (w 0x51a215c44d0855 0x112c2144147889a 0x10b6225842c8853 0x10f2218c44b0861)) (q (w 0x11142214437888a 0x10f627f81d68873 0x12221c3e90a81 0xb7417182cd04ce) (w 0x2408944458672 0xe2a225c1c702ae 0x13fe091844d87ce 0x71a2a0c18b04a5))) (q (q (w 0x8fc12e4105820a 0x153c1e381b684bb 0xf1e00781c2836f 0xeba2b2c56501c5) (w 0x554269456782b6 0x53a269c411081a 0x120c8c1970322 0xf4c178419780ee)) (q (w 0x51c21d821885e3 0xd5416783348433 0x294036433587f2 0x1dc06581a905a2) (w 0x10ee0f1850e814b 0x10722b4c1530225 0x15ae17783f50692 0x15b61a3808b05b9)))) (q (q (q (w 0x15be020803300c1 0xcc14b82bd00c1 0x10c02c42bd8082 0x2ac2624571809a) (w 0x12641d18368898b 0xfdc2a743698926 0x135e05584d68ae7 0x58e0b181650835)) (q (w 0x10ca0b2c1a70391 0x7ee0fd84318862 0xfa42bac0ad03c1 0x15e61ea840c8aef) (w 0x9422bdc273070d 0x4c002457d846e 0x160609481e08aff 0x160e16482f50891))) (q (q (w 0x10722b2c56502c9 0x83c2be441d846a 0x135e1f484d6841f 0x1722bec3fb081d) (w 0x9bc14b45858082 0xf1e1e381c484df 0x712259c3f70965 0xeea2c3c08b043e)) (q (w 0xb5c24742a7854e 0x162e012813c8b13 0x44a2c6c2130809 0xaec1b0411384ca) (w 0x12f22c7c35306c3 0x10841f744bd876a 0x9f6155827c8b23 0x16422c9c02f0009))))) (q (q (q (q (w 0xb8a18ac31507c6 0x26c25f45918672 0x5c00c42fd85fa 0x77400b80c68033) (w 0x12fe09381d6818f 0x840b983850259 0x44e13381128043 0x1f6039807d0009)) (q (w 0xe161c8836506e1 0x28c2cac0a90009 0x44e08982e28b2f 0x75a2ccc12b0a69) (w 0xbfc1f8459b822e 0xb6a2cfc39d0b3b 0x44a2d0c30504ca 0x168e0e38113860a))) (q (q (w 0x10422d2c1690259 0x6c07a45a78672 0x144611685108b53 0x137a2d5c0870ab9) (w 0x69c00f82fb015e 0x21c0cb45ad87c6 0x16be03882d8832f 0x6da2d8c36507b9)) (q (w 0xfdc1e445b38426 0x16de16c848e8b6b 0xb8a2dcc17701e9 0x3d22ddc08904ce) (w 0xaec1ad405780ae 0xf942bd45bd869e 0x99416f457b86ca 0x17060ad81108b7f)))) (q (q (q (w 0x12422e1c22b0821 0xf9422445c585d6 0x15e1a980568893 0xfb22e3c273051d) (w 0xa6c16f45c987be 0x13d423b429b85ba 0x17261c885c88b97 0x13522e6c02f0191)) (q (w 0xbde16482f70102 0x173e1a882f90989 0x1bc16c8081091d 0x174e160835a8ba3) (w 0x1626192833b0b11 0xb722eac26505c5 0x57c1d845d7859a 0x16fe16685be8bb3))) (q (q (w 0xd6a2edc36506e9 0x8c406f45dd86a6 0xd2c1a782968bbf 0x141610a85048697) (w 0xf0a191c32f0645 0xb4422445e1830e 0x178e092813e8893 0x9bc29b8593051d)) (q (w 0x6b4039806c8b27 0xbbc26b831f000a 0x2841f48593059e 0x1cc160829280e7) (w 0x1416882fc80e7 0x1ce1f48073005e 0xa5c1a582cf05dd 0x135e1f482c105fb))))))) (q (q (q (q (q (q (w 0xd56167835505dd 0xa4c14782a509ad 0x1ce03980a1006e 0xb7a26bc0850b6d) (w 0x17041b845938102 0x148c2dbc3d706ea 0xdc0178005035a 0x79c0f880bf017a)) (q (w 0x1bc04780c2805f 0x123a05ec2d905d6 0x124401780bd0b26 0xcec17140bf80e6) (w 0x123c05f85b70106 0x79c0f8802f017a 0x322017c0730922 0x1cc248802f042e))) (q (q (w 0xbc2e880c480e7 0x20e03784d6805f 0x5404980370009 0x16fa017c073005e) (w 0x274063403780ea 0x1d62a3849480e7 0x1712017c02f0726 0xba049c08f0142)) (q (w 0xfa40f0402f8626 0xf2424881a1013b 0x8d420b841505ce 0x7c42e5847c817b) (w 0xf42e540bf83ce 0x10561098572818f 0x32401780c70925 0x124c27a847703e2)))) (q (q (q (w 0x135e05080c7805e 0x31a2c9c33905b5 0xc4c26b8491042e 0xc4e04281c6818f) (w 0x20c1b680f9038d 0x79c0d3802f0926 0x312017c0c708fa 0x21418980130122)) (q (w 0xba041c1a7005e 0x10041b4408584ca 0x1242042c085018f 0xbde1a482e705ee) (w 0x32427a81f108ed 0xd6c13282890926 0xbdc19c8309005e 0x20a042c0850932))) (q (q (w 0x21423e408383ce 0x242041c3090106 0x20e017808304ce 0xbc062828b0181) (w 0x123c16c806f0126 0xf4064402f8106 0x24605f802e810b 0x51c1e481fd049d)) (q (w 0x4cc07d81b3036a 0x11dc0f684810236 0x79c23e82d903e2 0x10ac041848f005e) (w 0xedc1d383c08127 0x2442a380930286 0x12040f88477030e 0x1104223802f03da))))) (q (q (q (q (w 0x123c16b8329087e 0x10b408d40918106 0x6cc28284330266 0xfdc11c82370a8e) (w 0x11dc0c3824f0b6a 0x20c24782d903e2 0x79c23e80910426 0xbe01781ed0902)) (q (w 0x16bc041c305091d 0x10c2048c02f08d2 0x24e0fd825103f2 0x4640c080bd04a5) (w 0x24c0a281a505e6 0x20a049c167022e 0xf2404980b305b2 0x11a41be83810826))) (q (q (w 0xbac173808f005e 0x1152041c0910922 0x8b40c280e30086 0x1bc05982530b12) (w 0x53c182848f05b2 0x8d4123824508ee 0x11a40ee81e103ca 0x24423e81a7005e)) (q (w 0x23c041849507ce 0x33429480048127 0x87c06f80e30196 0x123c16c806f0b12) (w 0x24c094812b060a 0x20c24a809108fa 0x20e17c849105d6 0x2460f181a70a3d)))) (q (q (q (w 0x123c2d7847d05b2 0x12040178469060a 0xe409f40838106 0x5b41dd40938736) (w 0x2f60c681928167 0xc5a05fc3e703b1 0xf942c1411987be 0x50e1f384fa827f)) (q (w 0x13fa0a2c0130221 0x88c2be414786ca 0xb0414b4167829e 0x51a0c6c2bb030b) (w 0xcdc2604147872a 0x6961d1836a8327 0x75a0d9c32509d1 0x14f20dac11d048e))) (q (q (w 0x1fc06041ed8252 0x5b60b6853a8183 0xa4a0f8c3490a65 0x7cc1f841f98532) (w 0xc441f641fb87c6 0x8b610584dc83fb 0x946150815f075d 0xb82144c1f50629)) (q (w 0xf8c296428b87a6 0x7b61f381ec8533 0x1122179c1ab0aa9 0xbc2344095812a) (w 0xc2615085d885ef 0xda189c5af05ed 0xc0404a4037861a 0xc5617c85bc812b)))))) (q (q (q (q (q (w 0x46218bc3df0b61 0xc142224119872e 0xda60ab85a28653 0x6760ce8149033d) (w 0x38a0cfc1e90b59 0xdb6208825184a2 0x6921bec341081d 0x68c25741a581fa)) (q (w 0xb1415f82968703 0xebe10984e8874f 0xe2208cc1f50231 0xf261b28123072a) (w 0xb441f480a705dd 0x504004813a87cb 0x102e1ea840a8277 0x10460af815d01c5))) (q (q (w 0xf22209c1e50a1d 0xcec1ae442b87ce 0x10fe1f0859e8863 0xfca220c1ef0999) (w 0x5141b843f3872e 0x742a1414586e6 0x11161058254803b 0x6f2223c4290865)) (q (w 0x28c292444981f2 0xe92234c2cd035a 0xef426143a585f2 0x12be163835a877b) (w 0x130611c82370869 0x130e21183410b85 0x2121c1c1170705 0x6b429140858602)))) (q (q (q (w 0x135e07b8540899b 0x137611883410ac9 0x4d409c81610235 0x108c1a0836c82c3) (w 0x103c1fa841889f7 0x109c06785de8833 0xd6c16082bb052e 0xd241f5808306ba)) (q (w 0xb9c16b83250122 0x3b2048c2d900de 0x8ac27d42c1819a 0xfe415d829685af) (w 0x8ac206835f0752 0xb9e21183410986 0x24416c807108f9 0x134c28381e08123))) (q (q (w 0x108c206825b0796 0xb66095838a84b7 0xf2c1fa841d03b5 0x3ec10881bc87eb) (w 0x96e2bc825a81f7 0x8a1dbc3b7083d 0x5fc219441d809a 0x24417b417f8306)) (q (w 0x60e1d581108123 0x75a09ac59b0269 0x61c1e2441f8152 0x96411d80bc878b) (w 0x2f412e423b84be 0x2f611d821d0452 0x1210ec3950bb5 0x6341ad42298146))))) (q (q (q (q (w 0x88c0c780588477 0x10406e80e301ca 0x10c066814e80b3 0x63e11180e301be) (w 0x53a12cc1070825 0x2f2122c247048a 0x14c01140bd83d6 0x13c02d4053823e)) (q (w 0x88c2ac814e823f 0x97e09180be84bb 0x15121cac121083d 0x108c05e4413822e) (w 0x51c29d83c8817b 0xefc127414787ce 0x101410384c10836 0x53a1dfc3f70426))) (q (q (w 0x93a1e4c2450a12 0x91c2dc416382c6 0x93e27f83890a76 0x31216bc2e705ad) (w 0xf8c29c40c58132 0x101629d838885cf 0x12c427f81750a75 0x7741ec81d70732)) (q (w 0xd4c14b441b87c6 0xa6014857089a7 0x13ee018839b0bc5 0xa5a014c1950051) (w 0xd72282c32f067e 0xcf414b45078682 0x8e40b1432d865a 0xcf6091841a82c7)))) (q (q (q (w 0x95200fc01f0009 0x91c0f0418b8316 0x142609181470837 0x502287c091092d) (w 0x50609184ff050a 0x142207fc44701fd 0x13041db428587ce 0x7cc19e43b7886a)) (q (w 0x1b61e7806c867b 0x58409c842d02fd 0x5fe1cb81fc82c3 0x7f60de822d06dd) (w 0x60e1b8818306e9 0x8b6134810f06e9 0x87613481090439 0x53a1cbc4050715))) (q (q (w 0x54c1b942f385e6 0xf7c0bf4435828a 0x163c2a584b482ff 0x662223c3110a0e) (w 0x10f20b5c05b02d6 0xaf40464199848a 0x57c0708065019e 0xfd2032c3ad02aa)) (q (w 0x3dc05d415f87aa 0x108422342bd804e 0xeac12282f287eb 0x4a420d42f3881e) (w 0x9142c081668837 0xfd424b416787ce 0x106e1f3841a887b 0x824035832105a9)))))))) (q (q (q (q (q (q (q (w 0x502035c1ab0286 0x88c17941418736 0x5fe210817e8287 0x6ae09183e7049d) (w 0x8261e583d503c1 0xa441c682a90775 0x9dc092802300a6 0x9142ad83c88047)) (q (w 0x49615f835e80a7 0x10f2127c2bb0bb9 0x9dc00242918122 0xaee1e8840c8553) (w 0x7f20a3c175028d 0x8441db41fd81fa 0x5fc24b420d841a 0x60c00785908423))) (q (q (w 0xe4c13284eb060a 0xb3426a418386ca 0xac20e42bf80f2 0x147400782e285e7) (w 0x4c40de400f84da 0x68c0dd413184aa 0x9dc179416182c2 0x10dc15c41a38256)) (q (w 0x103c1d0820d078a 0xae42f0415f82be 0x94c2608417086e 0x3ec098815f030e) (w 0x98402382a281f7 0xdbc1a682970742 0xb1c243835b049e 0x114c0cc83050306)))) (q (q (q (w 0x123c1a381f701f6 0x121a023c3eb0522 0x6f407dc0fd0306 0x123c023820b0262) (w 0x2ec0478291004e 0x2dc23e821108ee 0x7741ea8142808f 0x4dc07e81170936)) (q (w 0x5240c383410272 0x4c61f384830332 0x7741ea81430925 0x4e409b80fd022e) (w 0xf9c0cc8149030e 0x4de1f581f70672 0x4c409b80fb02c1 0x11c05a829106f6))) (q (q (w 0x8441f581f7011e 0x2240d18004816b 0x149c119804301c6 0xce40cc845101f7) (w 0x2d423f847b01ee 0xfac0fb8291011e 0xa5a05ac0470422 0x194028808d0022)) (q (w 0x38c02d80cf0196 0x46119804301c2 0x14020816b0add 0x440cc80a90146) (w 0xa4422b82c70682 0x384074835a8023 0x19602182c700b6 0x13bc0dd811709c5))))) (q (q (q (q (w 0x19422d408d81fa 0x23419c83050306 0x6641f38027004a 0xfac0fb81990466) (w 0xd6c1a482e880cb 0x4c619c8305058e 0x224194413788a6 0x19405480a3000a)) (q (w 0x940fb8011026e 0xfac05a80b9004e 0x4c422840118422 0x2e4013801108fe) (w 0x662008c291016a 0x16a013c33901f6 0x19606780e5074e 0x22401280b581ba))) (q (q (w 0x23c2cb80b90082 0x3dc19c844f004e 0xa44008847908ea 0x11c10883eb03ee) (w 0xd4c02880f48023 0xd04115825a804f 0xbac211808f0482 0xd941c984ea808f)) (q (w 0x46023801081f7 0x234023c18308dd 0x6f407e8046811b 0x118c232829108d6) (w 0x23423240478022 0x5e2046c3e708c6 0x6740a783b90252 0x1040258049052e)))) (q (q (q (w 0x33c06680e701ca 0x1404480df01c6 0xce404680a90146 0x7dc023820b08ce) (w 0x44148846b07d6 0xa941af40478422 0x4a41dc838f0556 0xeac1d4814f052e)) (q (w 0xfec1fc836f08de 0x169c15d840d0742 0x108c1f3846308ca 0x8ac148846b0672) (w 0x4f2008c011008e 0x106c29d40478166 0xaec1ea838909fe 0x12609183e7081a))) (q (q (w 0xa2a025c2a70711 0x944071840f001a 0x162006c3390112 0x5ec2c540598112) (w 0x23622482550176 0x2ce1b281090a39 0x103c07583d10355 0x4540ac815b01c2)) (q (w 0x34129817b027a 0xf9c0f08285046a 0xab402340cd8246 0x12c40dd84ff01f2) (w 0x11e09181a107b2 0x11c1a080cd091d 0x23c046820b004a 0x48c14880b70176)))))) (q (q (q (q (q (w 0x1841e8804a811b 0x4f40ad8159081e 0xec0ca812307ce 0x78420d8455048a) (w 0xee1a0812307ce 0x11c00c80390009 0x661f383d9035a 0x6420d82230075)) (q (w 0x51c2154019842e 0x23407b80188077 0xa7406a82e08033 0x13fc0bb82af01da) (w 0xf641ed84b10816 0x8cc11182450836 0xce402483390246 0x9402c8450808f))) (q (q (w 0x28c05c80f7000a 0x126047850d0152 0x135c002802908a1 0xa1411a8245001a) (w 0x149c09183e703c2 0x12dc14e8592801b 0xf6c20781ab06ae 0xce400683d507b2)) (q (w 0x3b406a84d4801b 0x12c40d5817706ae 0x9140b383d907b6 0x3420482330446) (w 0x12402383390246 0xa4400c847f0672 0x192006c0110902 0xe6c00640198082)))) (q (q (q (w 0x3600880bd0022 0xe6c05480310045 0x22415f80048047 0x11ac18280230652) (w 0x36008800d0522 0x14d2008c0790009 0xc142ea4023880a 0x12607b818a808f)) (q (w 0x135413b83d709fd 0x12e182839b0652 0x138202cc00d00de 0xca2030c12b042e) (w 0xc1426a806100de 0x1640fb800d00de 0xdb202cc291091e 0xaac15883870726))) (q (q (w 0x38c18f82a1052e 0x130c16b82bb01be 0x1bc1f3822b0682 0x1642118059001a) (w 0x1660658004801b 0x16a006c17f0019 0xd40024061809a 0xbe017800c806b)) (q (w 0x19619882cb05b5 0x1be1e683db03b1 0x2361f181ef07dd 0x23e11c817d04a5) (w 0x159205bc11b0265 0x2e61a3808b0462 0xa3a05dc1e709f1 0xf401b82650552))))) (q (q (q (q (w 0x3201bc0b3061a 0x3607d8037020e 0x1d201bc0a903c1 0x159c0e4402f805e) (w 0x2e4017403d881e 0xde09580368167 0xbc059808b0095 0x9dc146404b80ea)) (q (w 0x19403d8005031a 0x43c19c83050226 0xdc400683ab005e 0xd9407d82650726) (w 0xf2006c0750096 0xf4c1ed84ab053a 0x25a017c56d05c6 0x1094046403d815a))) (q (q (w 0xdcc0ac81448097 0xbe41a7836080cb 0x1ee1e582f080eb 0x2bc053c0a70009) (w 0xf2c1e9856a8167 0x2f604884848173 0x1282066c39106e9 0x7400240d58512)) (q (w 0x1c0ed81d7035a 0x12cc06280c9046a 0x46424e81f507c6 0x2c41f584b901aa) (w 0xe4401140078132 0x28418084de803b 0x2c619f85d28047 0x12f2062c3370a91)))) (q (q (q (w 0xf7c00e40c98692 0x356195835c803b 0xeea05cc2f90171 0x3861c5838702e6) (w 0xb6a024c2130091 0xb401a40e58616 0xd60158060805b 0x39e15682b1012d)) (q (w 0x332023c33b008d 0xa041ac40cd86ca 0x2b41768097065a 0xbfc21083ed06a2) (w 0x6cc1af40eb87c2 0x109418883f281fb 0x3c605680f08213 0x29e04b84c5014d))) (q (q (w 0x9d404b81930695 0x2ae05582c905ea 0x4605580890021 0xd2a044c3450695) (w 0x1b2044c0890992 0x2cc13782ef0636 0x2ac1338005014e 0xb2416e80890592)) (q (w 0xb2414d82c905be 0xeea008c2f50022 0x2cc09f406d82ea 0xb0c01a408984ce) (w 0x64411e82c0814f 0xf6c1c185748157 0x123a089c0ad05de 0xb6208ac499001a))))))) (q (q (q (q (q (q (w 0xc6208cc3e704ee 0x1b41c4411b85a6 0xf9c03581c5039e 0x74c27b4131834e) (w 0x78209bc1a7038a 0xf9c09481ed02ea 0xab40ff81308273 0xd941f3844d03c2)) (q (w 0xb4416683d3034e 0x712098c06900ce 0x4f60d381ff039e 0xdd41b9829d0761) (w 0x157c11081bf027f 0xf4c0a5836500d6 0x1a603482d1059a 0x1a409e81310711))) (q (q (w 0x19e1b283e700ce 0x5341f38365072d 0x157c0e0813e80d3 0x80c034813700c6) (w 0xf7410283fb0402 0xd941f3814b00ce 0x1dc0e44067834e 0x53c086837302ba)) (q (w 0x19c0d383650252 0x18c03681e080d3 0xe2422682ad034e 0x18e1f3836500d2) (w 0x4341b9815d0391 0x53c051813880d3 0xd94033806300d2 0xd9408c4063834e)))) (q (q (q (w 0xd941168063000a 0xf9c13d82d880c7 0x43c135837680cf 0x18e1c9806280d3) (w 0x1ae067834d01dd 0x1b6086822f0391 0x4a61ff82950775 0xda098c343081d)) (q (w 0x43421d403787ce 0x62209bc2430436 0x6a40024139830e 0x43e0e5810f038a) (w 0x4da09ec4250881 0x9040784137847e 0x761b2801c81e3 0x4fe0d6821d0009))) (q (q (w 0x51e197834d06bd 0x5361cf830b03f5 0x38e1a0823101c5 0x2f624580bd0905) (w 0x175a053c045014d 0x3424e407980f2 0xd44006c4a50522 0xa5c152803c82b3)) (q (w 0x341a0833506b6 0x2c201ec00d0696 0x3201ec03d02b2 0x352006c03d05f2) (w 0xcec2dd403d869a 0x5660f4853e81ab 0x4160d381e50209 0x1682067c0cf0645))))) (q (q (q (q (w 0x17320aec2cb0656 0xba04fc09f0602 0x22c1a38231060a 0x60410a8254805f) (w 0x24e081809282bf 0x352081c2f9012d 0xf3405d40d5860a 0x586199852a8177)) (q (w 0x15520b3c045096d 0xff406881af01b2 0x13414b814f000a 0x1140218051009e) (w 0x1652068c1670082 0x34407980f50196 0x10c12281670082 0x48c01d80be81a3))) (q (q (w 0x226044828e8077 0x12a05fc22708f9 0xd3406740d98622 0x2541688442819f) (w 0x2142a88005035a 0x78c23e4085813e 0x5c00a81d6812b 0x4ac010803e802b)) (q (w 0xfe18284e68043 0xe12003c00708d5 0x3c278826d053e 0x101c002839106ca) (w 0x512007c36507be 0xbfc2e3409f8762 0x6b4168831681eb 0xe441b280670afe)))) (q (q (q (w 0x44400480f480cf 0x334031838502b6 0xe442bd40f58722 0x52429d807a829f) (w 0xd941b9814500ce 0x14ea033c0630722 0x108404f80e10292 0x17240738067053a)) (q (w 0x3d4056814f05fe 0x18c1c8836507be 0x8602e802080cf 0x3c1ee82d50006) (w 0x16640e682950566 0x741dd82a70252 0x5240a581550a76 0xf7c2108309013e))) (q (q (w 0xe4414c855306ca 0xe14e85c900c6 0xeec15382b30041 0x1940098149003a) (w 0xc21a8373028a 0x18c1c8829906ca 0xd940fc84ec8007 0x56c08880090722)) (q (w 0x3e0668063070a 0x46c18b831d06b5 0x9fc002829705a6 0xf7c131826904e2) (w 0xe1c09581cd06ca 0x108400780030712 0xd941ef85c90aa6 0xe03383110722)))))) (q (q (q (q (q (w 0x7cc01d8119027d 0xe1b283910006 0x13fc1c4816d0281 0x48c0f9839907be) (w 0x54c27d8228801f 0x97c12281230126 0x1394114401387b2 0xcf409180130276)) (q (w 0x7cc1cc81fb001e 0x16ec03c8004801f 0x7620a84928027 0x8600e8109090d) (w 0x741b7810908e9 0xc00780210746 0xc0ac847c8007 0x3e183804a8007))) (q (q (w 0xe001817f0931 0x11f200ec241083d 0x87c23e402180fe 0xfac25d84ca8077) (w 0x17621083ec8097 0x19608682250385 0x11f2033c3c708f9 0x84c0dc40798116)) (q (w 0x1fe28b847c80f7 0x11f2039c1f500e5 0x70c23e408b8a26 0x27e0e3847c8127) (w 0x11f2066c10b08f9 0x71423e40e183be 0x3d60f4847c81cf 0x11f2043c08708f9)))) (q (q (q (w 0x79423e407780ee 0x42e0f3847c8213 0x11f208cc1a708f9 0x43423e4107820e) (w 0x4460d88110821b 0x11f208dc23108f9 0x145423e412389b2 0x4ae27c847c8253)) (q (w 0x11f209dc50108f9 0x55c23e413f8aae 0x5160b7847c8283 0x11f20a5c55d08f9) (w 0x112c23e40a5814a 0x54e0b2847c829f 0x11f20aac58708f9 0x144423e4157833e))) (q (q (w 0x5961b4847c82b3 0x11f20b3c5ab08f9 0x157c23e416b89e6 0x5be0cb847c82db) (w 0x11f20b9c4cf08f9 0x131c23e417584b2 0x5e626e847c82ef 0x11f2060c0c108f9)) (q (w 0x1a423e4137826e 0x1b6036847c80d3 0x11f2087c10f08f9 0x38c23e406380c6) (w 0x416082847c81c7 0x11f2017c02f08f9 0x19423e40bb8176 0x5ee019805a80cb))))) (q (q (q (q (w 0xec0b4817100bd 0x15340c2836280bf 0x1d603a82f90a0a 0x27a0b8c2910931) (w 0x163408c409f879e 0xfdc1bf811703ba 0x3c20bec3a3076a 0x44a0bfc0b10a36)) (q (w 0xf8402e411387d2 0xbb202ec2f9073a 0xcfc19782970142 0x8c14183a48303) (w 0xc0403e809b0186 0x492011c5cf0302 0x19c002407d86a6 0x4640da803b02e6))) (q (q (w 0x412033c109072a 0x19e0338597010e 0x2bc09382470139 0x2be0f782e68137) (w 0x11da061c17508ed 0x6dc23b4105820e 0x47401d404b8096 0x41e084811903b2)) (q (w 0x116422f809108ad 0x3e41228134823b 0x11dc08c816b0282 0x26406080250042) (w 0x42c060802d0216 0x26401080bb099a 0x961f1812a8043 0x12fa016c10702c9)))) (q (q (q (w 0x27c123857f0152 0x1e40aa846905c2 0x2661e681190676 0xe9c0208009023d) (w 0x24407b800508ae 0x2ee05180a905ee 0x2400580b50239 0x2ec236800501ee)) (q (w 0xfac01080a90146 0x12b41268132816b 0x75c23b8349022e 0x2d205dc4db0ac2) (w 0x3e412280bb0366 0x50424c820b0076 0x4640918177013e 0x2641e683cb019e))) (q (q (w 0xb14030409f87d2 0x9c076829701a6 0xf2c06781d5002e 0xd205ac04d079a) (w 0x30602180bb858e 0x47405a81d7048a 0x165c0b782f701ee 0xfa404c809f010e)) (q (w 0x6406d409987d6 0x153a00cc041027e 0xfdc07080190416 0x3342518499048a) (w 0x464043814b0276 0x1400b8060813f 0x91401d804302e6 0x165c07081dd028a))))))))) (q (q (q (q (q (q (q (w 0x4642478091013e 0x2641f5811d058e 0xb200bc2f701ee 0x1e40aa80e7048e) (w 0x26408c80170676 0x33400f8102802f 0xd4405280e1048a 0x46404c8017015a)) (q (w 0x13c1638584802f 0x2a40b4801f800a 0x53c02d402d8146 0x19c043814b0082) (w 0xf2c0678597074e 0x13c01681d900de 0x62016c119048e 0x2a401d8005010e))) (q (q (w 0x76200cc02d0146 0x504016c2450826 0xf8c23880a902de 0x8408c84730006) (w 0x3340164041802e 0xc1f1800508ba 0x3dc22f80a90146 0x5c08c80190082)) (q (w 0x11640be81708033 0x115c002845b02ae 0x21c03c807702b2 0x1fc012845d048a) (w 0x3dc22f800307c6 0x5c2016c019002e 0x55c236836b0746 0x4a40ac80f908de)))) (q (q (q (w 0x5bc01d8007048a 0x1fc012814500f2 0x84016847307c6 0x12003c019002e) (w 0x91401d80cd02e6 0x133400f4017848e 0x19c1e6812d0b4a 0x5c070816d03ae)) (q (w 0x17c0bb401782de 0x3840eb8015016a 0x14842b48092802b 0x91401d81590052) (w 0x1ac1d38015048e 0x1c00b8001009a 0xad2000c1190032 0xadc1d9805504f2))) (q (q (w 0xf141e0829702de 0x61c1d083ad0822 0x8d405c4007866a 0xdf200ac00103a2) (w 0x42423b8015000e 0xd4400083410236 0x1e4036802e800f 0x10c05d816e802b)) (q (w 0x3d4003811d031e 0xd0417b80f70002 0x1e08c80150292 0x2a41a885a90139) (w 0x5c060811c802f 0x6608c817902de 0xa1c08e80430069 0xf440b78519002e))))) (q (q (q (q (w 0x4341d5806d0ac6 0x5400380190286 0x3d408481190292 0xd0417b80f70002) (w 0xa5c1d48418800f 0x14c1da8349069a 0x9141a0811d004e 0x8241d48130802b)) (q (w 0x97402b8127052e 0x46c00a807902c2 0xdc00680a90682 0x2ea006c119048a) (w 0x47402680ed01a6 0x2a40068179005e 0x2c02c400d848a 0x5bc071815301be))) (q (q (w 0xf22005c3410236 0x2a400683510136 0x42400381190016 0xbdc07b800101ea) (w 0x3cc0e880ee800f 0xd401980048017 0x2c06580d700b6 0xb1c1a9805100fa)) (q (w 0x3a40bd80048017 0x29c0b780dd0196 0x141414b835f008a 0x109c16381470016) (w 0x924003800101ea 0xa5c03c803e8017 0x361a8834d023a 0xd7417c83050239)))) (q (q (q (w 0x116a006c505001a 0x3200ac45d00c6 0x2c1248007084e 0x407a82f701ee) (w 0x92c1de8502801b 0xadc1af80fd064a 0xed41d18014802f 0xd4c00b85e1078a)) (q (w 0x109c0058461001a 0x11dc07a8249000e 0xbdc07b80010212 0x1e0a684768003) (w 0x312005c1710229 0xf8c039400d860a 0x5e1fb8162802b 0x11da00cc39f08ed))) (q (q (w 0x7cc23b401f8736 0x960f584768043 0x11da014c03108ed 0xe423b402d8212) (w 0xc60908476805f 0x66a019c12f0221 0x56c0194035825e 0x75a019c37106ea)) (q (w 0x1201bc0310b2e 0x561ed82cd002a 0x7e00f82730111 0xe6010801907e1) (w 0x5aa01fc3d70065 0xfc0724041820a 0x134a01fc39d04ca 0xc14218403d807a)))))) (q (q (q (q (q (w 0x2fc0b7810e8087 0x64010859c808b 0x7d4042401987d2 0x632010c0a10606) (w 0xd6c1f080ad06aa 0xc94026c35105f6 0xd4419a823a809f 0x14e17c832500a3)) (q (w 0x14c124842700e9 0xf2c067404f809e 0x5fa029c2cf06aa 0x122c19282f9062a) (w 0x7f2027c351009e 0x174241848700e2 0x119c24c842f0022 0x24297837880ab))) (q (q (w 0xf0a004c2690526 0xbec1ce8009056e 0xc94026804e80af 0xbb40298296809b) (w 0xbb417e404f85f2 0xbb428d405385f2 0xd4407880ad0162 0x16e245805985f2)) (q (w 0x14617c834100a1 0x134028807b0951 0x4424f807100b6 0x64011c02308e6) (w 0x1461d784988033 0x10bc046834100a9 0x129a02ac2ff0932 0xc24480af0806)))) (q (q (q (w 0x4e416384fc80b7 0xe7417f826900ae 0xf5c06482ee80af 0x2cc02982630066) (w 0x10fc1ce81ef00ae 0x15e1da82ff07c2 0x15c09e8403090d 0x13402a83f700b6)) (q (w 0x44a00cc0190046 0x8a02ac3b503e2 0x64026805101d6 0x125a00cc0230042) (w 0x16ec01f4007800e 0xb742dd80148043 0x126200ac30f0102 0x72011c49707ea))) (q (q (w 0xc623480050062 0xa601780290009 0x8c00781a5090d 0xc1c19d80070042) (w 0x344030400f892e 0x12422d82c70056 0x1c010800f0b66 0x125c18380130046)) (q (w 0x5423740138676 0x84c02580070042 0xc1c0118013001e 0xe2003c33b092e) (w 0x3e24b83e30622 0x4e24b80d90901 0x98c053827d0519 0xb1c257834d052e))))) (q (q (q (q (w 0xc9415e824f08ba 0x129c2858071073a 0x1c0018019093a 0x3c24b83110b66) (w 0x12ba001c0230026 0x165c01340158192 0xb1c00480150a0a 0x126c024839d08ae)) (q (w 0x8d41da83110b66 0x1152004c1870966 0x1c419282bd002a 0x1c00180090a16) (w 0xc440098023001e 0x123a001c2f7092e 0x3fc0de40078626 0x7c24740098702))) (q (q (w 0x9cc29b83130052 0x3e24a80830922 0xc4c2488011091d 0x9401840118016) (w 0x3401e401381aa 0x3621383050086 0x1a007c547001d 0x3405e40138026)) (q (w 0xb9420083eb0026 0xe008800f0006 0x10e419380710011 0x13a42b983bf040e) (w 0xc10983f7002e 0x2c402940038022 0xfa417c8351015a 0x14c401940098922)))) (q (q (q (w 0x125407d83650726 0x9940ae818d0a8e 0x1c18284f50926 0x2b402740038006) (w 0xe00182f6800f 0x360018079008d 0x252007c003017d 0xc08c40118006)) (q (w 0x5600181008027 0xea00bc00300fd 0xc04540198006 0x860018218803f) (w 0x59a011c00302b1 0xc09b40258006 0xa60018068804f 0x192015c00300c5))) (q (q (w 0xc07a402f8006 0xce001816e8063 0xb2000c0030001 0xc061402d8006) (w 0xee00180408073 0x123a001c0030089 0x91c01b403d801a 0x4c01280190066)) (q (w 0x6601c802d0076 0x1342010c2370041 0xf941d483d70052 0xbe400382ef012e) (w 0x1e1a880ad07d2 0x45c09981510041 0x23c12982350aee 0x61c000801304aa))))))) (q (q (q (w 0xbe402a40218032 0x61c2a380b6804b 0x10cc214842d002a 0xd9c0af820f011e) (w 0x5601080190002 0xc400b80230489 0x8601882e6802f 0xf200ac0150921)) (q (w 0x7a00ac0150a1e 0x2a40518005088a 0x640c38001002e 0x8d40124001802a) (w 0x1c24683f70966 0x40158489090a 0x1402c8490800b 0x400680bc800b))) (q (w 0xd2000c00505ca 0x2a4093801b0156 0x3c0018257003a 0x4c01780270032) (w 0x601080010022 0x4063800b0011 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2689890 : (runProg 5 (evenMask 217) (s2689890,get4 s2689890 0) p2689890).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h33 h44 h52 h56 h58 h59 h63 h64 h78 h79 h91 h100 h112 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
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
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u80 := (R u112 (R u79 (R u78 Z807 78) 79) 112)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u97 := (R u33 Z1659 33)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u39 := (R u37 (R u33 Z1878 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u48 := (R u112 Z2435 112)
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
  have u17 := (R u33 Z3989 33)
  have u81 := (R u33 Z3991 33)
  have u53 := (R u33 Z4091 33)
  have u117 := (R u33 Z4092 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2689890 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1482 85),Z3158,(R u65 Z19 65)⟩,⟨(R u78 Z498 78),(R u100 Z1850 100),(R u33 Z4065 33),(R u78 Z498 78)⟩,⟨(R (R Z908 u2 2) u17 17),(R u100 Z2258 100),(R (R Z908 u2 2) u17 17),(R (R Z908 u2 2) u17 17)⟩,⟨Z1193,(R (R (R (R (R Z2618 u35 35) u49 49) u52 52) u59 59) u179 179),Z1193,Z1193⟩⟩,⟨⟨(R u65 Z130 65),Z1533,(R u112 Z3302 112),(R u65 Z130 65)⟩,⟨(R u91 Z548 91),(R u101 Z1941 101),Z4122,(R u91 Z548 91)⟩,⟨(R u91 Z970 91),(R u101 Z2320 101),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1235,Z2753,Z1235,Z1235⟩⟩,⟨⟨(R u78 Z284 78),(R u91 (R u79 Z1585 79) 91),Z3746,(R u78 Z284 78)⟩,⟨(R Z612 u80 80),(R u112 (R u100 Z2048 100) 112),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1040,(R u112 (R u78 Z2371 78) 112),Z1040,Z1040⟩,⟨Z1328,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z1328,Z1328⟩⟩,⟨⟨(R Z405 u80 80),(R u100 Z1749 100),Z3916,(R Z405 u80 80)⟩,⟨(R (R u78 Z721 78) u80 80),(R Z2168 u122 122),(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨(R u21 Z1130 21),(R u112 (R Z2486 u80 80) 112),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u91 Z1393 91),(R u121 Z3028 121),(R u91 Z1393 91),(R u91 Z1393 91)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1496,Z3199,(R u65 Z64 65)⟩,⟨(R u78 Z503 78),(R u100 Z1857 100),Z4072,(R u78 Z503 78)⟩,⟨Z925,(R u112 Z2262 112),Z925,Z925⟩,⟨(R u56 Z1201 56),Z2642,(R u56 Z1201 56),(R u56 Z1201 56)⟩⟩,⟨⟨Z173,Z1541,Z3491,Z173⟩,⟨(R u91 (R u79 Z555 79) 91),(R u101 Z1988 101),Z4165,(R u91 (R u79 Z555 79) 91)⟩,⟨(R u91 Z980 91),(R (R (R (R Z2353 u14 14) u38 38) u45 45) u48 48),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z1271 121),Z2796,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u78 Z290 78),Z1606,Z3823,(R u78 Z290 78)⟩,⟨(R Z616 u80 80),(R u121 Z2093 121),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u85 Z1060 85),Z2382,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R Z1339 u122 122),(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u185 185),(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨(R u65 Z447 65),(R u100 Z1754 100),(R u33 Z3926 33),(R u65 Z447 65)⟩,⟨(R u79 Z765 79),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R u79 Z765 79),(R u79 Z765 79)⟩,⟨(R u85 Z1156 85),(R (R (R (R (R Z2562 u34 34) u49 49) u52 52) u58 58) u178 178),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u91 Z1424 91),(R u121 (R u91 Z3041 91) 121),(R u91 Z1424 91),(R u91 Z1424 91)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1511,(R Z3210 u122 122),(R u65 Z70 65)⟩,⟨(R u79 Z539 79),(R u100 Z1869 100),(R u33 Z4083 33),(R u79 Z539 79)⟩,⟨(R Z930 u81 81),(R u112 (R u100 Z2266 100) 112),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1216,Z2675,Z1216,Z1216⟩⟩,⟨⟨(R u100 Z177 100),(R u78 Z1545 78),Z3517,(R u100 Z177 100)⟩,⟨Z565,(R u101 Z1998 101),Z565,Z565⟩,⟨Z1001,Z2361,Z1001,Z1001⟩,⟨Z1288,(R (R Z2803 u117 117) u120 120),Z1288,Z1288⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z3901,(R u79 Z335 79)⟩,⟨(R u78 Z651 78),(R u121 Z2106 121),(R u78 Z651 78),(R u78 Z651 78)⟩,⟨(R u21 Z1081 21),(R u112 (R u79 Z2415 79) 112),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u91 Z1373 91),(R u121 Z2939 121),(R u91 Z1373 91),(R u91 Z1373 91)⟩⟩,⟨⟨Z475,(R u100 Z1797 100),Z3933,Z475⟩,⟨(R (R u79 Z773 79) u80 80),Z2220,(R (R u79 Z773 79) u80 80),(R (R u79 Z773 79) u80 80)⟩,⟨(R u85 Z1167 85),(R Z2588 u122 122),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u91 Z1428 91),(R Z3102 u122 122),(R u91 Z1428 91),(R u91 Z1428 91)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1525 u14 14),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u65 Z118 65)⟩,⟨(R u91 (R u79 Z544 79) 91),(R u101 Z1934 101),(R u33 Z4099 33),(R u91 (R u79 Z544 79) 91)⟩,⟨(R (R (R Z957 u3 3) u17 17) u27 27),(R u101 Z2310 101),(R (R (R Z957 u3 3) u17 17) u27 27),(R (R (R Z957 u3 3) u17 17) u27 27)⟩,⟨(R Z1230 u120 120),Z2682,(R Z1230 u120 120),(R Z1230 u120 120)⟩⟩,⟨⟨(R u100 Z183 100),(R u63 Z1562 63),Z3559,(R u100 Z183 100)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R (R Z2033 u36 36) u38 38) u39 39) u48 48),(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u112 Z2367 112),(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2851,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z400 u80 80),(R Z1655 u80 80),Z3908,(R Z400 u80 80)⟩,⟨(R u78 Z717 78),(R (R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58) u170 170),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u85 Z1108 85),(R u112 Z2482 112),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u91 Z1389 91),(R u121 Z2943 121),(R u91 Z1389 91),(R u91 Z1389 91)⟩⟩,⟨⟨(R u78 Z492 78),Z1809,Z4023,(R u78 Z492 78)⟩,⟨Z883,(R u112 (R u100 Z2254 100) 112),Z883,Z883⟩,⟨Z1180,(R Z2593 u122 122),Z1180,Z1180⟩,⟨(R u21 Z1452 21),(R u121 Z3137 121),(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1488 85),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u65 Z21 65)⟩,⟨Z500,(R u100 Z1851 100),Z4068,Z500⟩,⟨Z921,Z2259,Z921,Z921⟩,⟨(R u56 Z1195 56),(R (R (R (R Z2619 u35 35) u52 52) u59 59) u179 179),(R u56 Z1195 56),(R u56 Z1195 56)⟩⟩,⟨⟨Z139,(R u78 Z1536 78),(R u112 Z3306 112),Z139⟩,⟨(R u91 (R u79 Z550 79) 91),Z1957,Z4125,(R u91 (R u79 Z550 79) 91)⟩,⟨(R u91 Z971 91),Z2325,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u57 Z1242 57),(R u56 Z2764 56),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u78 Z287 78),(R u79 Z1587 79),Z3747,(R u78 Z287 78)⟩,⟨(R Z613 u80 80),(R u100 Z2050 100),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u21 Z1044 21),Z2372,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1336 u122 122),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩,⟨⟨(R u65 Z434 65),(R u100 Z1750 100),Z3922,(R u65 Z434 65)⟩,⟨(R (R u78 Z723 78) u80 80),(R Z2169 u122 122),(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨(R u21 Z1131 21),(R u112 (R Z2487 u80 80) 112),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u91 Z1421 91),(R u121 (R u91 Z3029 91) 121),(R u91 Z1421 91),(R u91 Z1421 91)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1500,(R Z3205 u122 122),(R u65 Z67 65)⟩,⟨(R u78 Z504 78),(R u100 Z1859 100),Z4076,(R u78 Z504 78)⟩,⟨Z926,(R u100 Z2263 100),Z926,Z926⟩,⟨(R u56 Z1202 56),Z2644,(R u56 Z1202 56),(R u56 Z1202 56)⟩⟩,⟨⟨(R u100 Z174 100),(R u78 Z1542 78),Z3498,(R u100 Z174 100)⟩,⟨(R u79 Z556 79),(R u101 Z1995 101),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u91 Z982 91),(R u112 Z2356 112),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2797,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u78 Z291 78),Z1609,Z3854,(R u78 Z291 78)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u121 Z2096 121),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u85 Z1062 85),(R u112 Z2409 112),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R Z1340 u122 122),(R u121 Z2935 121),(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩,⟨⟨(R u65 Z450 65),Z1757,Z3929,(R u65 Z450 65)⟩,⟨(R u79 Z766 79),(R (R (R (R (R Z2194 u35 35) u41 41) u44 44) u59 59) u171 171),(R u79 Z766 79),(R u79 Z766 79)⟩,⟨(R u85 Z1158 85),(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178),(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨(R u91 Z1425 91),Z3052,(R u91 Z1425 91),(R u91 Z1425 91)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1513,(R u63 Z3225 63),(R u65 Z71 65)⟩,⟨(R u91 Z541 91),(R u100 Z1870 100),(R u33 Z4087 33),(R u91 Z541 91)⟩,⟨(R Z932 u81 81),(R u112 (R u100 Z2267 100) 112),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1219,(R u100 Z2676 100),Z1219,Z1219⟩⟩,⟨⟨(R u100 Z180 100),(R u78 Z1546 78),Z3521,(R u100 Z180 100)⟩,⟨Z566,(R u101 Z2000 101),Z566,Z566⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u78 Z2362 78),(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1296,Z2806,Z1296,Z1296⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z3903,(R u79 Z343 79)⟩,⟨(R u78 Z702 78),(R u121 Z2109 121),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u85 Z1103 85),(R u112 (R u79 Z2417 79) 112),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u91 Z1375 91),(R u121 Z2940 121),(R u91 Z1375 91),(R u91 Z1375 91)⟩⟩,⟨⟨(R u78 Z486 78),(R u100 Z1799 100),Z3937,(R u78 Z486 78)⟩,⟨(R (R u79 Z774 79) u80 80),Z2221,(R (R u79 Z774 79) u80 80),(R (R u79 Z774 79) u80 80)⟩,⟨(R u85 Z1168 85),(R Z2589 u122 122),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u91 Z1429 91),(R Z3104 u122 122),(R u91 Z1429 91),(R u91 Z1429 91)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1527,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R u65 Z126 65)⟩,⟨(R u79 Z545 79),(R u101 Z1936 101),Z4116,(R u79 Z545 79)⟩,⟨(R (R (R Z962 u3 3) u17 17) u27 27),(R u101 Z2311 101),(R (R (R Z962 u3 3) u17 17) u27 27),(R (R (R Z962 u3 3) u17 17) u27 27)⟩,⟨(R Z1231 u120 120),(R u100 Z2683 100),(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩,⟨⟨(R u100 Z186 100),(R u91 Z1580 91),Z3598,(R u100 Z186 100)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u112 (R u100 Z2042 100) 112),(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z1037,(R u112 (R u78 Z2368 78) 112),Z1037,Z1037⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2856 u117 117) u120 120) u127 127),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z401 u80 80),(R Z1656 u80 80),Z3910,(R Z401 u80 80)⟩,⟨(R (R u78 Z718 78) u80 80),(R Z2164 u122 122),(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,⟨(R u85 Z1109 85),(R u112 (R Z2483 u80 80) 112),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u91 Z1390 91),(R u121 Z2944 121),(R u91 Z1390 91),(R u91 Z1390 91)⟩⟩,⟨⟨Z495,Z1811,Z4035,Z495⟩,⟨Z894,(R u112 Z2255 112),Z894,Z894⟩,⟨Z1182,Z2594,Z1182,Z1182⟩,⟨(R u21 Z1458 21),(R u121 Z3138 121),(R u21 Z1458 21),(R u21 Z1458 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1490 85),(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z501,(R u100 Z1853 100),Z4069,Z501⟩,⟨Z923,(R u112 (R u100 Z2260 100) 112),Z923,Z923⟩,⟨Z1199,Z2639,Z1199,Z1199⟩⟩,⟨⟨Z141,Z1537,(R u112 Z3309 112),Z141⟩,⟨(R u79 Z551 79),(R u101 Z1985 101),Z4126,(R u79 Z551 79)⟩,⟨Z972,Z2329,Z972,Z972⟩,⟨(R (R (R Z1256 u9 9) u17 17) u27 27),(R u56 Z2768 56),(R (R (R Z1256 u9 9) u17 17) u27 27),(R (R (R Z1256 u9 9) u17 17) u27 27)⟩⟩,⟨⟨(R u78 Z288 78),(R u91 (R u79 Z1591 79) 91),Z3756,(R u78 Z288 78)⟩,⟨(R Z614 u80 80),(R u112 Z2052 112),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u21 Z1046 21),(R u78 Z2373 78),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R Z1337 u122 122),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩,⟨⟨(R u65 Z437 65),(R u100 Z1752 100),Z3923,(R u65 Z437 65)⟩,⟨(R u79 Z761 79),Z2170,(R u79 Z761 79),(R u79 Z761 79)⟩,⟨(R u21 Z1133 21),(R u121 Z2516 121),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u91 Z1422 91),(R u121 Z3039 121),(R u91 Z1422 91),(R u91 Z1422 91)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1501,(R Z3207 u122 122),(R u65 Z68 65)⟩,⟨Z509,(R u100 Z1865 100),Z4077,Z509⟩,⟨Z927,(R u100 Z2264 100),Z927,Z927⟩,⟨Z1213,Z2645,Z1213,Z1213⟩⟩,⟨⟨Z175,(R u78 Z1543 78),Z3501,Z175⟩,⟨(R u91 (R u79 Z557 79) 91),(R u101 Z1996 101),(R u91 (R u79 Z557 79) 91),(R u91 (R u79 Z557 79) 91)⟩,⟨(R Z985 u81 81),(R u112 Z2358 112),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2799,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u79 Z331 79),Z1614,Z3866,(R u79 Z331 79)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u121 Z2100 121),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u85 Z1066 85),(R u112 (R u79 Z2412 79) 112),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R u91 Z1369 91),(R u121 Z2937 121),(R u91 Z1369 91),(R u91 Z1369 91)⟩⟩,⟨⟨Z455,Z1758,Z3930,Z455⟩,⟨(R (R u79 Z771 79) u80 80),Z2218,(R (R u79 Z771 79) u80 80),(R (R u79 Z771 79) u80 80)⟩,⟨(R u85 Z1159 85),(R (R (R (R (R Z2565 u34 34) u49 49) u52 52) u58 58) u178 178),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u91 Z1426 91),(R Z3099 u122 122),(R u91 Z1426 91),(R u91 Z1426 91)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1515,(R u63 Z3226 63),(R u65 Z116 65)⟩,⟨Z542,(R u101 Z1895 101),(R u33 Z4089 33),Z542⟩,⟨(R Z934 u81 81),(R u112 Z2268 112),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1220,Z2677,Z1220,Z1220⟩⟩,⟨⟨Z181,Z1553,Z3524,Z181⟩,⟨Z570,Z2009,Z570,Z570⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u78 Z2365 78),(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1305,(R u63 (R u56 Z2811 56) 63),Z1305,Z1305⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u33 Z3904 33),(R u79 Z344 79)⟩,⟨(R u78 Z703 78),(R Z2112 u97 97),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u85 Z1106 85),(R u79 Z2421 79),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u91 Z1385 91),(R u121 Z2941 121),(R u91 Z1385 91),(R u91 Z1385 91)⟩⟩,⟨⟨Z489,(R u100 Z1800 100),Z4019,Z489⟩,⟨(R (R u79 Z775 79) u80 80),(R u100 Z2251 100),(R (R u79 Z775 79) u80 80),(R (R u79 Z775 79) u80 80)⟩,⟨(R u85 Z1170 85),(R Z2591 u122 122),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u91 Z1430 91),Z3105,(R u91 Z1430 91),(R u91 Z1430 91)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1530,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R u65 Z128 65)⟩,⟨(R u91 Z546 91),(R u101 Z1937 101),Z4117,(R u91 Z546 91)⟩,⟨(R u91 Z967 91),(R u101 Z2316 101),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1233 u120 120),(R u100 Z2687 100),(R Z1233 u120 120),(R Z1233 u120 120)⟩⟩,⟨⟨(R u100 Z187 100),(R u79 Z1582 79),Z3694,(R u100 Z187 100)⟩,⟨Z599,(R u100 Z2044 100),Z599,Z599⟩,⟨Z1038,(R u112 Z2369 112),Z1038,Z1038⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u56 Z2862 56),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z403 u80 80),(R Z1657 u80 80),Z3911,(R Z403 u80 80)⟩,⟨(R (R u78 Z719 78) u80 80),(R Z2166 u122 122),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨(R u85 Z1111 85),(R u112 (R Z2484 u80 80) 112),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u91 Z1391 91),(R (R u121 Z2945 121) u122 122),(R u91 Z1391 91),(R u91 Z1391 91)⟩⟩,⟨⟨(R u78 Z496 78),(R Z1817 u97 97),(R u33 Z4036 33),(R u78 Z496 78)⟩,⟨Z898,(R u112 Z2256 112),Z898,Z898⟩,⟨Z1187,(R (R (R (R (R Z2615 u35 35) u49 49) u52 52) u59 59) u179 179),Z1187,Z1187⟩,⟨(R u21 Z1462 21),(R u121 Z3150 121),(R u21 Z1462 21),(R u21 Z1462 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R u85 Z1493 85),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u65 Z63 65)⟩,⟨(R u78 Z502 78),(R u100 Z1856 100),Z4071,(R u78 Z502 78)⟩,⟨Z924,(R u112 Z2261 112),Z924,Z924⟩,⟨(R u56 Z1200 56),Z2641,(R u56 Z1200 56),(R u56 Z1200 56)⟩⟩,⟨⟨Z158,(R u78 Z1538 78),(R (R Z3312 u120 120) u127 127),Z158⟩,⟨(R u91 Z554 91),(R u101 Z1987 101),Z4141,(R u91 Z554 91)⟩,⟨(R u91 Z979 91),(R (R (R (R Z2351 u14 14) u38 38) u45 45) u48 48),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z2778 u38 38) u53 53),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z289,(R u91 (R u79 Z1596 79) 91),Z3814,Z289⟩,⟨Z615,(R u112 (R u100 Z2055 100) 112),Z615,Z615⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u78 Z2374 78),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1338 u122 122),(R u57 Z2925 57),(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩,⟨⟨(R u65 Z441 65),(R u100 Z1753 100),Z3925,(R u65 Z441 65)⟩,⟨(R u79 Z762 79),(R (R (R (R (R Z2191 u35 35) u41 41) u44 44) u59 59) u171 171),(R u79 Z762 79),(R u79 Z762 79)⟩,⟨(R u21 Z1142 21),Z2541,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u91 Z1423 91),(R u121 (R u91 Z3040 91) 121),(R u91 Z1423 91),(R u91 Z1423 91)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1504,(R Z3209 u122 122),(R u65 Z69 65)⟩,⟨Z512,(R u100 Z1868 100),(R u33 Z4081 33),Z512⟩,⟨Z929,Z2265,Z929,Z929⟩,⟨Z1214,Z2646,Z1214,Z1214⟩⟩,⟨⟨(R u100 Z176 100),Z1544,Z3503,(R u100 Z176 100)⟩,⟨(R u91 Z558 91),(R u101 Z1997 101),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z989,(R u112 (R u78 Z2359 78) 112),Z989,Z989⟩,⟨(R u121 Z1280 121),(R (R Z2802 u117 117) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z3900,(R u79 Z334 79)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u121 Z2102 121),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u112 Z2413 112),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u91 Z1372 91),(R u121 Z2938 121),(R u91 Z1372 91),(R u91 Z1372 91)⟩⟩,⟨⟨Z459,(R u100 Z1796 100),Z3932,Z459⟩,⟨(R (R u79 Z772 79) u80 80),Z2219,(R (R u79 Z772 79) u80 80),(R (R u79 Z772 79) u80 80)⟩,⟨(R u85 Z1166 85),(R (R (R (R Z2567 u34 34) u52 52) u58 58) u178 178),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u91 Z1427 91),(R Z3101 u122 122),(R u91 Z1427 91),(R u91 Z1427 91)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1518,(R u63 Z3231 63),(R u65 Z117 65)⟩,⟨(R u79 Z543 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u33 Z4097 33),(R u79 Z543 79)⟩,⟨Z936,(R u100 Z2269 100),Z936,Z936⟩,⟨Z1222,(R u100 Z2681 100),Z1222,Z1222⟩⟩,⟨⟨(R u100 Z182 100),(R u63 Z1557 63),Z3557,(R u100 Z182 100)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z2011,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u112 Z2366 112),(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u63 (R u56 Z2815 56) 63),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z346 79),(R Z1653 u80 80),Z3907,(R u79 Z346 79)⟩,⟨(R u78 Z706 78),(R (R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58) u170 170),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u85 Z1107 85),(R u112 Z2467 112),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u91 Z1388 91),(R u121 Z2942 121),(R u91 Z1388 91),(R u91 Z1388 91)⟩⟩,⟨⟨(R u78 Z491 78),(R u100 Z1801 100),(R u33 Z4020 33),(R u78 Z491 78)⟩,⟨Z794,Z2253,Z794,Z794⟩,⟨(R u85 Z1171 85),(R Z2592 u122 122),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1446,(R u63 (R u57 Z3106 57) 63),Z1446,Z1446⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u78 Z1532 78),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u65 Z129 65)⟩,⟨Z547,(R u101 Z1939 101),Z4121,Z547⟩,⟨Z968,(R u101 Z2317 101),Z968,Z968⟩,⟨(R Z1234 u120 120),(R u100 Z2693 100),(R Z1234 u120 120),(R Z1234 u120 120)⟩⟩,⟨⟨Z188,(R u91 Z1584 91),Z3742,Z188⟩,⟨Z605,(R u112 Z2046 112),Z605,Z605⟩,⟨Z1039,(R u112 (R u78 Z2370 78) 112),Z1039,Z1039⟩,⟨Z1325,(R u56 Z2863 56),Z1325,Z1325⟩⟩,⟨⟨(R Z404 u80 80),(R Z1658 u80 80),Z3915,(R Z404 u80 80)⟩,⟨(R (R u78 Z720 78) u80 80),(R Z2167 u122 122),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u85 Z1112 85),(R u112 (R Z2485 u80 80) 112),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u91 Z1392 91),(R u121 Z3027 121),(R u91 Z1392 91),(R u91 Z1392 91)⟩⟩,⟨⟨(R u78 Z497 78),(R u100 Z1845 100),Z4039,(R u78 Z497 78)⟩,⟨(R (R Z906 u2 2) u17 17),(R u100 Z2257 100),(R (R Z906 u2 2) u17 17),(R (R Z906 u2 2) u17 17)⟩,⟨(R u56 Z1189 56),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u85 Z1475 85),(R (R Z3155 u117 117) u127 127),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2689890 ok2689890)
