import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2715532 : Store4 := (node (node (node (node (node (lf 57349) (lf 12953575599) (lf 128108608659625) (lf 876572)) (node (lf 17593863929864) (lf 57179302821896) (lf 132507191877809) (lf 14227783764)) (node (lf 15503532199) (lf 5704933395) (lf 17249067201) (lf 15503532199)) (node (lf 132503030800529) (lf 15101321423) (lf 3244363) (lf 132503030800529))) (node (node (lf 13221601413) (lf 35738289045536) (lf 1941739) (lf 15302197348)) (node (lf 51131384569877) (lf 6241787981) (lf 679987) (lf 17046683734)) (node (lf 4094042157) (lf 972894631594852500) (lf 3187075) (lf 4094042157)) (node (lf 103915996995733) (lf 9445746397716005191840) (lf 3244399) (lf 103915996995733))) (node (node (lf 11745239183) (lf 811075) (lf 1957999) (lf 15772057652)) (node (lf 53328528744465) (lf 7449731143) (lf 2056315) (lf 131956831289446)) (node (lf 7449485359) (lf 6376087579) (lf 3178789) (lf 7449485359)) (node (lf 12819341499) (lf 130307766132901) (lf 126453501706256) (lf 12819341499))) (node (node (lf 29139004465171) (lf 5839118407) (lf 132507191861423) (lf 14227767363)) (node (lf 10773348923200854310916) (lf 62128917192781) (lf 69827243532351) (lf 10773348923200854310916)) (node (lf 62126769446929) (lf 15101305045) (lf 3326257) (lf 62126769446929)) (node (lf 12685107381) (lf 1044962122311188646) (lf 876568) (lf 12685107381)))) (node (node (node (lf 1089541) (lf 17114325179) (lf 136905372803301) (lf 17046683676)) (node (lf 17593863929864) (lf 1695949) (lf 141303419314353) (lf 14227955796)) (node (lf 792726454291169416) (lf 14698586323) (lf 141304358904001) (lf 792726454291169416)) (node (lf 1482931) (lf 1843297) (lf 3162451) (lf 1482931))) (node (node (lf 2617319431) (lf 106115557105825) (lf 1941613) (lf 16107503728)) (node (lf 1319055) (lf 3984911095072614285324) (lf 2056371) (lf 15772418144)) (node (lf 7315365933) (lf 51682885648454) (lf 3260675) (lf 7315365933)) (node (lf 99517749035156) (lf 6913040483) (lf 3187075) (lf 99517749035156))) (node (node (lf 44531361882121) (lf 1859779) (lf 69826572574799) (lf 12885450816)) (node (lf 12953329809) (lf 4058707078566841466894) (lf 2056411) (lf 16108052592)) (node (lf 4058562945784431820814) (lf 1810525) (lf 3260711) (lf 4058562945784431820814)) (node (lf 9224227824150620029082) (lf 1044961022799544484) (lf 229400) (lf 9224227824150620029082))) (node (node (lf 46731190542357) (lf 6912794631) (lf 140203773255855) (lf 15033172035)) (node (lf 99517145063557) (lf 62128917192721) (lf 69827176415294) (lf 99517145063557)) (node (lf 97318524493969) (lf 1826911) (lf 3211583) (lf 97318524493969)) (node (lf 864795044787683500) (lf 62129454243941) (lf 17046683672) (lf 864795044787683500)))) (node (node (node (lf 2483200005) (lf 2089151) (lf 1080992019110461608) (lf 1925155)) (node (lf 18143888236565) (lf 1695939) (lf 9445818464107209818288) (lf 139652204838996)) (node (lf 1044931881915957384) (lf 50583239802948) (lf 17248952545) (lf 1044931881915957384)) (node (lf 33538661834789) (lf 53332622934048) (lf 3211615) (lf 33538661834789))) (node (node (lf 1140924423) (lf 1153027620231151792) (lf 13429720636300764741676) (lf 12080144436)) (node (lf 1318945) (lf 14832738501) (lf 137454121795762) (lf 126459138850916)) (node (lf 12684992677) (lf 136904298930389) (lf 3178765) (lf 12684992677)) (node (lf 12752142502) (lf 1876069) (lf 11275468816) (lf 12752142502))) (node (node (lf 7674638256168252850312) (lf 6778691653) (lf 110620845065368920025317422) (lf 123158187999296)) (node (lf 303139) (lf 16040845519) (lf 17248919741) (lf 136355548954736)) (node (lf 16040468655) (lf 53332555767885) (lf 3244331) (lf 16040468655)) (node (lf 33539064504349) (lf 61029808136231) (lf 12885426200) (lf 33539064504349))) (node (node (lf 29139004465157) (lf 13826056386) (lf 1974385) (lf 15436636262)) (node (lf 810742502202318980) (lf 132506252353741) (lf 1153061709118554334) (lf 810742502202318980)) (node (lf 132503030849681) (lf 69825498701911) (lf 3227973) (lf 132503030849681)) (node (lf 1432179870104240174) (lf 7584161895) (lf 12885426204) (lf 1432179870104240174)))) (node (node (node (lf 10000343173) (lf 35738356162593) (lf 893035) (lf 1597608)) (node (lf 51129505521685) (lf 1925339) (lf 1007699) (lf 876630)) (node (lf 1532077) (lf 121510599237843) (lf 141303956250817) (lf 1532077)) (node (lf 32988906012708) (lf 123710025179345) (lf 3178861) (lf 32988906012708))) (node (node (lf 92918464454789) (lf 1153027620096835744) (lf 132507057627309) (lf 123157382692916)) (node (lf 35736342732817) (lf 1695823) (lf 17181909224) (lf 136354743648356)) (node (lf 15906218125) (lf 1794139) (lf 3195163) (lf 15906218125)) (node (lf 4228341811) (lf 486445941139456068) (lf 116557896908816) (lf 4228341811))) (node (node (lf 1220629) (lf 125908377182341) (lf 132507192058063) (lf 15772155968)) (node (lf 1351717) (lf 62128917192783) (lf 140754267373756) (lf 1351717)) (node (lf 1450033) (lf 12839366271999406604316) (lf 3178801) (lf 1450033)) (node (lf 33538661785629) (lf 495453140528185382) (lf 704536) (lf 33538661785629))) (node (node (lf 117110136283269) (lf 5436399625) (lf 508967238012370992) (lf 16107724912)) (node (lf 1324083581831888902) (lf 1080978823360118928) (lf 1148555359906676926) (lf 1324083581831888902)) (node (lf 106114751766673) (lf 12913288357932669026382) (lf 3293511) (lf 106114751766673)) (node (lf 140200686117051) (lf 8121032805) (lf 704540) (lf 140200686117051))))) (node (node (node (node (lf 9518817198302440767492) (lf 140200686117039) (lf 136905372803303) (lf 1925148)) (node (lf 2147688468) (lf 57179973926920) (lf 141303419347177) (lf 123159530176596)) (node (lf 15503581351) (lf 6107619411) (lf 141304358969569) (lf 15503581351)) (node (lf 1466419) (lf 17114603743) (lf 3260747) (lf 1466419))) (node (node (lf 11074183301) (lf 35738154827808) (lf 1958123) (lf 15436415078)) (node (lf 2213753419977885646860) (lf 6241755205) (lf 67076786634802) (lf 125359358771296)) (node (lf 7315267629) (lf 990909030104334484) (lf 3195139) (lf 7315267629)) (node (lf 103915996881045) (lf 9445746397716005126304) (lf 3285391) (lf 103915996881045))) (node (node (lf 13892722831) (lf 1614019) (lf 69826572574823) (lf 131953475846196)) (node (lf 53330676293657) (lf 5302181903) (lf 8523833435) (lf 136354877866086)) (node (lf 4228243495) (lf 4501428942933745877018) (lf 3227941) (lf 4228243495)) (node (lf 12685107379) (lf 130307497435301) (lf 15771762704) (lf 12685107379))) (node (node (lf 46731190509587) (lf 6912860231) (lf 140203773452495) (lf 14228676692)) (node (lf 99517413531813) (lf 7584096337) (lf 69826438225983) (lf 99517413531813)) (node (lf 11215908654132681342992) (lf 15101305037) (lf 3178813) (lf 11215908654132681342992)) (node (lf 12953559221) (lf 1071984270166769830) (lf 1925144) (lf 12953559221)))) (node (node (node (lf 872488965) (lf 17114325179) (lf 132506789388457) (lf 1376291)) (node (lf 1269787) (lf 1679555) (lf 9445818464107210014928) (lf 15772319828)) (node (lf 1044931881915957412) (lf 119860996235458) (lf 17249018097) (lf 1044931881915957412)) (node (lf 12550840499) (lf 53332690051153) (lf 3277139) (lf 12550840499))) (node (node (lf 4764803079) (lf 141300197728433) (lf 62129722662989) (lf 16644374648)) (node (lf 1826977) (lf 14027432133) (lf 1859795) (lf 131956428636256)) (node (lf 11879686309) (lf 6308946002) (lf 3293443) (lf 11879686309)) (node (lf 846776247694688404) (lf 106993846205060452603936802) (lf 3219847) (lf 846776247694688404))) (node (node (lf 6493974569610265067656) (lf 1613893) (lf 69826572574767) (lf 13087801408)) (node (lf 15100813457) (lf 14966989007) (lf 2056379) (lf 16644923512)) (node (lf 11879702695) (lf 53332555817045) (lf 3309863) (lf 11879702695)) (node (lf 1548349) (lf 1062975421309026468) (lf 286744) (lf 1548349))) (node (node (lf 29138736029701) (lf 56630687948871) (lf 9372026984762366017742) (lf 15033983072)) (node (lf 125906229469349) (lf 132506252353743) (lf 69826371108926) (lf 125906229469349)) (node (lf 132503030849705) (lf 53332690034775) (lf 3277119) (lf 132503030849705)) (node (lf 1564735) (lf 66527500755045) (lf 286748) (lf 1564735)))) (node (node (node (lf 4630683653) (lf 17114325167) (lf 1117020816129425576) (lf 12080971828)) (node (lf 33537319477275) (lf 1794255) (lf 9445818464106941382832) (lf 15033172054)) (node (lf 385069) (lf 50583239802900) (lf 17248952513) (lf 385069)) (node (lf 33538661834773) (lf 53332622835744) (lf 3277151) (lf 33538661834773))) (node (node (lf 1677795335) (lf 1153027620231151776) (lf 16175177957) (lf 13087703092)) (node (lf 18143888220177) (lf 15906480325) (lf 2039929) (lf 15301697636)) (node (lf 15906218149) (lf 15034163412) (lf 3326221) (lf 15906218149)) (node (lf 4228358203) (lf 59930162520133) (lf 98965710602256) (lf 4228358203))) (node (node (lf 7674638256168252833928) (lf 5704818693) (lf 110621361578709332567638062) (lf 125357211287616)) (node (lf 319523) (lf 1712209) (lf 15906611389) (lf 139654083887216)) (node (lf 16040452263) (lf 53332555767837) (lf 3260715) (lf 16040452263)) (node (lf 35738221977645) (lf 495453140528414790) (lf 548888) (lf 35738221977645))) (node (node (lf 46731190509573) (lf 5436399685) (lf 62129856716849) (lf 1925187)) (node (lf 1026915284316102788) (lf 123709085556881) (lf 1153061709118554302) (lf 1026915284316102788)) (node (lf 106114751766697) (lf 69825498701903) (lf 3162439) (lf 106114751766697)) (node (lf 1432213954964701230) (lf 8121032807) (lf 548892) (lf 1432213954964701230)))) (node (node (node (lf 11074084997) (lf 35738221944865) (lf 909419) (lf 14228455508)) (node (lf 33537319477261) (lf 1053962173398220994) (lf 1007667) (lf 1925206)) (node (lf 1532079) (lf 121510599237781) (lf 141303956119745) (lf 1532079)) (node (lf 32988906012692) (lf 123709890961569) (lf 3309933) (lf 32988906012692))) (node (node (lf 9887797121270329483268) (lf 565315) (lf 15906676941) (lf 125356405981236)) (node (lf 53328528777233) (lf 5436465223) (lf 17181909208) (lf 139653278580836)) (node (lf 1433647) (lf 6376104027) (lf 3293467) (lf 1433647)) (node (lf 4228341787) (lf 486445941139456036) (lf 9664380944) (lf 4228341787))) (node (node (lf 15944596496403) (lf 954875284410613892) (lf 132507192058031) (lf 131954281152576)) (node (lf 55528894341157) (lf 6510223437) (lf 137454792966332) (lf 55528894341157)) (node (lf 62126769446959) (lf 12839352759550854397980) (lf 3211569) (lf 62126769446959)) (node (lf 11658630518499585654812) (lf 128108608413863) (lf 15033171992) (lf 11658630518499585654812))) (node (node (lf 12080816260) (lf 7047012361) (lf 508966138500743216) (lf 16644595832)) (node (lf 1324114368157466630) (lf 1728595) (lf 17249067257) (lf 1324114368157466630)) (node (lf 132504104607917) (lf 140202833862875) (lf 3342663) (lf 132504104607917)) (node (lf 12953575599) (lf 8121098345) (lf 15033171996) (lf 12953575599))))) (node (node (node (node (lf 1597573) (lf 17114341567) (lf 132506789404841) (lf 16107044892)) (node (lf 1677885448) (lf 57179973910536) (lf 132507057856721) (lf 125358553464916)) (node (lf 128104447402149) (lf 5839151123) (lf 141304358969537) (lf 128104447402149)) (node (lf 3959857203) (lf 17114587355) (lf 3293515) (lf 3959857203))) (node (node (lf 13221666949) (lf 106115691421873) (lf 1925347) (lf 1376363)) (node (lf 3394471143134332141580) (lf 7315497029) (lf 2056419) (lf 126458870415456)) (node (lf 4094009381) (lf 990910679573102740) (lf 3227907) (lf 4094009381)) (node (lf 103366241173668) (lf 9445746396616225063072) (lf 3342703) (lf 103366241173668))) (node (node (lf 113811198713999) (lf 1630403) (lf 62129856897103) (lf 136351522422836)) (node (lf 53330676293649) (lf 7449862223) (lf 8523833403) (lf 139653412798566)) (node (lf 7449468967) (lf 14967087323) (lf 3211559) (lf 7449468967)) (node (lf 12685107355) (lf 1062977070778040516) (lf 131951059927056) (lf 12685107355))) (node (node (lf 15944596496389) (lf 6912925767) (lf 140203773452463) (lf 704579)) (node (lf 95119098552453) (lf 6510223377) (lf 69827176546398) (lf 95119098552453)) (node (lf 11216124826914795126800) (lf 14832804045) (lf 3277117) (lf 11216124826914795126800)) (node (lf 12953559213) (lf 1071983720075411622) (lf 16107044888) (lf 12953559213)))) (node (node (node (lf 1409359877) (lf 1564847) (lf 136904835899561) (lf 12080021539)) (node (lf 1270064576834273307) (lf 1794253) (lf 9445818464107210014896) (lf 131955623329876)) (node (lf 8560081976655523119240) (lf 1744981) (lf 17249018081) (lf 8560081976655523119240)) (node (lf 1532083) (lf 53332690051105) (lf 3178845) (lf 1532083))) (node (node (lf 4765048839) (lf 141300197630113) (lf 62129722662957) (lf 17047027838)) (node (lf 1269903) (lf 14832771277) (lf 1859763) (lf 136354475212896)) (node (lf 12685025453) (lf 5839142982) (lf 3326211) (lf 12685025453)) (node (lf 103366241058964) (lf 15504023779) (lf 9663873040) (lf 103366241058964))) (node (node (lf 7674566190327676371080) (lf 5704884293) (lf 69826438291535) (lf 116561118134336)) (node (lf 15101075617) (lf 16040730831) (lf 17114816731) (lf 17046683755)) (node (lf 12819243183) (lf 53332555816989) (lf 3162411) (lf 12819243183)) (node (lf 35738222026805) (lf 1062977070777794724) (lf 1376280) (lf 35738222026805))) (node (node (lf 46730922074117) (lf 56630687883271) (lf 8855513644349823500462) (lf 15302418532)) (node (lf 125905424130181) (lf 123709085573265) (lf 141304358887647) (lf 125905424130181)) (node (lf 106114751783057) (lf 69825498701915) (lf 3326271) (lf 106114751783057)) (node (lf 69823350956091) (lf 7047274597) (lf 1376284) (lf 69823350956091)))) (node (node (node (lf 4630814725) (lf 1581121) (lf 1117024664621449384) (lf 12886278208)) (node (lf 18143888187405) (lf 1925327) (lf 9445818463007429755056) (lf 15301640278)) (node (lf 10994736881380318609442) (lf 46734747664404) (lf 17248821441) (lf 10994736881380318609442)) (node (lf 29140480991253) (lf 53332488618016) (lf 3318163) (lf 29140480991253))) (node (node (lf 1677795333) (lf 9445602264933595480224) (lf 16175177933) (lf 116560312827956)) (node (lf 35736342732825) (lf 15906611405) (lf 141303956185305) (lf 15772450916)) (node (lf 12684992653) (lf 16644776148) (lf 3244303) (lf 12684992653)) (node (lf 4094124083) (lf 55531981545509) (lf 105562780467216) (lf 4094124083))) (node (node (lf 5570207763) (lf 6778560517) (lf 110621361574202983892762670) (lf 126456722931776)) (node (lf 417827) (lf 6510223439) (lf 140754267504860) (lf 139654620758136)) (node (lf 16040583343) (lf 53332555702301) (lf 3309867) (lf 16040583343)) (node (lf 35738221977629) (lf 495453140528414758) (lf 1597464) (lf 35738221977629))) (node (node (lf 46732801187861) (lf 4765294601) (lf 508967238281003088) (lf 1925315)) (node (lf 1026919682631049348) (lf 132506252353681) (lf 1153061709118423230) (lf 1026919682631049348)) (node (lf 97318390276241) (lf 69825364451415) (lf 3211591) (lf 97318390276241)) (node (lf 12953575611) (lf 66528037642341) (lf 1597468) (lf 12953575611)))) (node (node (node (lf 13221568645) (lf 35738289143856) (lf 876643) (lf 1376342)) (node (lf 51131384602653) (lf 1679437) (lf 811091) (lf 16107044950)) (node (lf 128655344124076) (lf 990910679573217476) (lf 9482770504547611443392) (lf 128655344124076)) (node (lf 29140413874196) (lf 141302345441489) (lf 3342701) (lf 29140413874196))) (node (node (lf 112161729912964) (lf 581699) (lf 15906676909) (lf 126455917625396)) (node (lf 53330676293661) (lf 7449747535) (lf 16712007896) (lf 15435915366)) (node (lf 3288719399) (lf 6241869907) (lf 3211553) (lf 3288719399)) (node (lf 8254906427) (lf 468429893160960036) (lf 123154966773776) (lf 8254906427))) (node (node (lf 29138736029715) (lf 1026932878448541828) (lf 140203907735759) (lf 136352327729216)) (node (lf 55528894275589) (lf 7583965261) (lf 140753327849660) (lf 55528894275589)) (node (lf 35737416605713) (lf 15101305051) (lf 3244337) (lf 35737416605713)) (node (lf 106115557187765) (lf 1071984270166999238) (lf 15301640216) (lf 106115557187765))) (node (node (lf 14228299908) (lf 57179973926980) (lf 132507192107241) (lf 17046683715)) (node (lf 11745435815) (lf 5839167571) (lf 17249067249) (lf 11745435815)) (node (lf 106114751733905) (lf 15101321435) (lf 3162443) (lf 106114751733905)) (node (lf 1581247) (lf 132506789404901) (lf 15301640220) (lf 1581247))))) (node (node (node (node (lf 1589380) (lf 1564859) (lf 136904835915945) (lf 16643981340)) (node (lf 2147688456) (lf 12175328519692063703106) (lf 132507057660081) (lf 126458065109076)) (node (lf 128104984289447) (lf 102157552558725185994768402) (lf 141304358904033) (lf 128104984289447)) (node (lf 3557187603) (lf 17114587343) (lf 3342667) (lf 3557187603))) (node (node (lf 13221798021) (lf 141300197744817) (lf 2056427) (lf 1925288)) (node (lf 1319067) (lf 7315628109) (lf 2056403) (lf 15033262176)) (node (lf 7315234853) (lf 52232641470535) (lf 3252619) (lf 7315234853)) (node (lf 103366241173652) (lf 1859683) (lf 3252619) (lf 103366241173652))) (node (node (lf 13892968591) (lf 1728707) (lf 62129856897071) (lf 139650057355316)) (node (lf 10625756950164750401552) (lf 7449731087) (lf 2089211) (lf 16107044971)) (node (lf 7449600047) (lf 9224371956933029675162) (lf 3227943) (lf 7449600047)) (node (lf 16845873339) (lf 1062977070778040484) (lf 139647641436176) (lf 16845873339))) (node (node (lf 29139004497941) (lf 5839052807) (lf 131407143362735) (lf 1597526)) (node (lf 125905692598437) (lf 7583965201) (lf 69827176546366) (lf 125905692598437)) (node (lf 106114751783081) (lf 1008927827197329612) (lf 3309885) (lf 106114751783081)) (node (lf 12685058221) (lf 1908841) (lf 16643981336) (lf 12685058221)))) (node (node (node (lf 4630585349) (lf 17114325167) (lf 136905372803241) (lf 1597475)) (node (lf 14698373275) (lf 1925325) (lf 8892402629997261095088) (lf 136353669906516)) (node (lf 1044928033423917192) (lf 51132995510293) (lf 17249018049) (lf 1044928033423917192)) (node (lf 1482805) (lf 53332622934096) (lf 3277149) (lf 1482805))) (node (node (lf 1122313) (lf 869299194305052832) (lf 13429734148749316948012) (lf 105565196386356)) (node (lf 999903581619568782) (lf 15906513101) (lf 1728691) (lf 139653010145376)) (node (lf 15906250925) (lf 6308945990) (lf 3350935) (lf 15906250925)) (node (lf 1564839) (lf 1053968771944571074) (lf 9663905808) (lf 1564839))) (node (node (lf 7674638256168252850316) (lf 6778626117) (lf 69826438291503) (lf 12885606464)) (node (lf 123158188531856) (lf 16040714439) (lf 17114816699) (lf 17047576702)) (node (lf 11879702671) (lf 51133398294557) (lf 3195179) (lf 11879702671)) (node (lf 35738222026781) (lf 1892455) (lf 12080021528) (lf 35738222026781))) (node (node (lf 46732801155093) (lf 98531217821735768159698950) (lf 9372026984762365821102) (lf 15435874371)) (node (lf 125906229436549) (lf 132505178595473) (lf 141304358887615) (lf 125906229436549)) (node (lf 132504104607919) (lf 53332690001999) (lf 3350935) (lf 132504104607919)) (node (lf 69823350956079) (lf 66528037642343) (lf 12080021532) (lf 69823350956079)))) (node (node (node (lf 9463472261) (lf 35738356260897) (lf 1925227) (lf 1376323)) (node (lf 33537319477269) (lf 1794243) (lf 1007715) (lf 15435874390)) (node (lf 1433773) (lf 50583239688212) (lf 141303956250849) (lf 1433773)) (node (lf 33538661720085) (lf 123710025212121) (lf 3162467) (lf 33538661720085))) (node (node (lf 1677860873) (lf 1153027620231053472) (lf 16175177901) (lf 12080300084)) (node (lf 53328528777241) (lf 15906480269) (lf 140754200363224) (lf 131956697071716)) (node (lf 15906349229) (lf 16644833497) (lf 3277077) (lf 15906349229)) (node (lf 4094124059) (lf 59930162274341) (lf 13087408144) (lf 4094124059))) (node (node (lf 369322658980069395) (lf 97926681115943859833552900) (lf 140203907735783) (lf 12885778496)) (node (lf 811043) (lf 7583965263) (lf 140754267504828) (lf 811043)) (node (lf 8781505959783715618958) (lf 51132995575837) (lf 3326251) (lf 8781505959783715618958)) (node (lf 35738221912093) (lf 468430992672604198) (lf 14227767320) (lf 35738221912093))) (node (node (lf 83418980840616371454885892) (lf 7047094343) (lf 508967238281003056) (lf 16107044931)) (node (lf 1368103) (lf 1080987069898670284) (lf 1153061708313116862) (lf 1368103)) (node (lf 132503030833321) (lf 69825364418639) (lf 3227975) (lf 132503030833321)) (node (lf 12953575611) (lf 7584161893) (lf 14227767324) (lf 12953575611)))) (node (node (node (lf 11074117765) (lf 35738289143840) (lf 1007723) (lf 15033761888)) (node (lf 33537050976269) (lf 5436448837) (lf 811059) (lf 16643981398)) (node (lf 3288703013) (lf 990910679573217428) (lf 3162371) (lf 3288703013)) (node (lf 32988905898004) (lf 9445746397716005191888) (lf 3211631) (lf 32988905898004))) (node (node (lf 1216014781417381894) (lf 680003) (lf 8855504637150434525356) (lf 12080472116)) (node (lf 35736342700049) (lf 6375989319) (lf 140754200363224) (lf 15772467302)) (node (lf 4228259887) (lf 6376087635) (lf 3277089) (lf 4228259887)) (node (lf 4501284810151336230938) (lf 486445941139210276) (lf 125353990062096) (lf 4501284810151336230938))) (node (node (lf 46730922074131) (lf 1630279) (lf 140203907735727) (lf 139650862661696)) (node (lf 10773132750418740527108) (lf 5436448785) (lf 2089087) (lf 10773132750418740527108)) (node (lf 62126769446957) (lf 14832853205) (lf 3309873) (lf 62126769446957)) (node (lf 12953559227) (lf 1071984270166999206) (lf 15435874328) (lf 12953559227))) (node (node (lf 18143619751945) (lf 43985163288584) (lf 132507192107217) (lf 17047249022)) (node (lf 127005338443943) (lf 6107603027) (lf 17249067233) (lf 127005338443943)) (node (lf 132504104607913) (lf 140202833862863) (lf 3195211) (lf 132504104607913)) (node (lf 17114341567) (lf 136904835916005) (lf 15435874332) (lf 17114341567))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20a36bc2650651 0xbf419546d980de 0x7e4101811c8db7 0x1b7624c84e883f3) (w 0x38236fc06f0335 0xc28f85210a82 0x1b8e25683de8dc3 0x972372c44309cd)) (q (w 0xc7418f8433004a 0x1b9e18484c909aa 0xcaa374c037010d 0x129c18f46eb8942) (w 0x131c26a46ed89aa 0x1bc617e83128ddf 0x1bba2a4c5a30a91 0x10cc31d46f389f6))) (q (q (w 0x143432846f58c86 0x80408e46f78a1e 0xea41e941f783ee 0x131c28084d88df3) (w 0x1ab4066865c8df7 0x13ec287865e8dfb 0x1c0626384d88dff 0x13fc26381e709b1)) (q (w 0x1c161f784788e07 0x1bfc36a85010cb9 0x197420686528dff 0x126427247078c2a) (w 0xc52385c3290e13 0x131c26b470d85fa 0x1c4627f87008e1f 0x14e2389c3eb0d45)))) (q (q (q (w 0x38c08e45398b56 0x1c5e0b9811c8e2b 0x1c661a4842909b5 0x126c0c284e503e5) (w 0x1c7621984dc8e37 0xa1c2aa85950b09 0x117c08e471f822a 0x1c860ef81e50846)) (q (w 0xb0e16182c70e15 0x155a163c17f0461 0xef22abc1150a5e 0x132c08e4723893e) (w 0x1c9e0c481a68e4b 0x1a394c12b0239 0x4041f1467b8cf6 0x826104811c8e57))) (q (q (w 0x1cb60d584af0645 0x13a2397c4fb0971 0x128418a47318986 0x15562aa81148e67) (w 0x13c239ac6dd0655 0x169c2924737898e 0x47239cc0030aa2 0x173239dc1e103ce)) (q (w 0x1c540d4473d8202 0x1cfe0c481a88e2b 0x17223a0c3710651 0x14bc2964743817a) (w 0x14be24e83b88a5b 0x12e23a2c18d0961 0xb8c1c943db87b6 0x1d2603a85c88e8f))))) (q (q (q (q (w 0x9c23a5c0c30721 0xb8c1ca4271848a 0x4723a7c0c30e9b 0xba41c944cf899e) (w 0x1d4e03485ee8ea3 0xa3aac2d30729 0x18ea292c5270a4a 0x564110452784a2)) (q (w 0x1d660c481a48eaf 0x45207fc0ff0239 0x92c1e447398e72 0xb8c13e475b81b2) (w 0x15462a881148ebb 0xa1a3afc1010c59 0x71c38a45818b02 0x69a0e3c4270952))) (q (q (w 0x1a418b47158046 0x1d8e09881a68ec3 0x12e23b2c50b0971 0x1a430247678a1e) (w 0x30c05b85f08ed3 0x1d4e03787528ed7 0xf1a3b6c0370b61 0x147c001476f887a)) (q (w 0x2dc3a6451f8a42 0x8be0fe822e8a43 0x133a3b8c3530721 0x16404144cf884e) (w 0x1dd626384f28ee7 0x18723bbc3530bf1 0x9fa3bcc3710202 0x30c3a3427f8496)))) (q (q (q (w 0x1df628786148ef7 0x142c3be877b0c51 0x40439e83db0ef2 0x17c43bd86048e7b) (w 0x13ec39e875e8ef3 0xdc41c943db87b6 0x1d7e12c83c88e7b 0x2223bfc21109f1)) (q (w 0x7ac10f478180d6 0x14e0ba80528f07 0x18b23c2c371071d 0x1bc23c3c61d06e2) (w 0x17da3c4c07506a6 0xbf4196478b817a 0x1e3e21484768f1b 0x87a3c8c0670bf5))) (q (q (w 0x12741e947938162 0x6923cbc32d0f2b 0x6923ccc4d70782 0x4bc26b84a90256) (w 0x1e7617382828f37 0x13923cfc04100a1 0xcc425d47a18886 0x1c5638a87588f47)) (q (w 0xea41ea47a58312 0x62c07981a48f4f 0xb3c23741198232 0x8e40bd81f68f53) (w 0x149c18a47ab8466 0xf923d7c2fd0f5b 0x1ece22087b184be 0x7da25fc403097d)))))) (q (q (q (q (q (w 0x1ed6119823902f2 0x6c23dbc04102ad 0x99419747b98206 0x1ef60ff81b08f77) (w 0x135a3dfc24b0779 0x99419647c18866 0x62c0a687288f87 0x1ca611c81a7035a)) (q (w 0x6a23e2c4ad0349 0x14b400147c7895a 0x1f2613283d88a5b 0x6a2104c20f0411) (w 0x110427947cb81de 0x1f3e0a981b08f9b 0x1f46263820f09e6 0x1f4e173844308f1))) (q (q (w 0x11da3b1c7630351 0x110427c47d58886 0x1f66173847a8faf 0x1f6e13283a907ad) (w 0x1cea3e4c4430f91 0x13ca3e8c1890fa2 0x146c25d47dd899e 0x1f86132878c8fbf)) (q (w 0x4723f1c361063d 0x1dd23f2c1e503be 0x13ca3f3c7e502a2 0x12941e547e98952) (w 0x82c27a47eb89aa 0x135a105c4cf023a 0x69c39484a90842 0x11aa394c1e30466)))) (q (q (q (w 0x108c236446b8846 0xebe12483ae88db 0x96a185c2470615 0x90c12e425b8486) (w 0x11be211846e84bb 0x1ea221fc421087d 0x106421847a98846 0x10be20c842e8863)) (q (w 0x3e207dc0d301f5 0x8fc18340d381a6 0x95e11d825681f3 0x37a137c23d04dd) (w 0x106c22940df81a2 0x114e20d8454860f 0xeaa228c41b08a1 0x34407043ab883a))) (q (q (w 0x11561f687da81c3 0x1ed23cdc1e70f35 0xa5c37347db8192 0xb0e1bb82c28dcf) (w 0x1f22115c22b0fcd 0xfc43e947c987e2 0x1b8606886e08fa7 0xa295c52b0005)) (q (w 0x14a400145238a46 0x14a62a681148007 0x4522a6c54f0229 0x15f414341158aa6) (w 0x154e2bf82868a9f 0xa1a2bec583050d 0x161c143457f8b0a 0x160e2c580f8850f))))) (q (q (q (q (w 0xeaa07cc58901f1 0x16a42b943ab8b2e 0x14a62d485288ae7 0x3e22a7c5a90a9d) (w 0x16a41d540f98b52 0x148e2d585228757 0x154a2a6c5ab0a99 0x169c2a145538b56)) (q (w 0x151e2d385468a87 0x15da2b8c5a70ae1 0x168c00145778b4e 0x4562d181148007) (w 0x14ea2bec5a30af9 0x16542bc453b8b2a 0x14ae2ca852a8af3 0x15b22bfc5950afd))) (q (q (w 0x15bc299456d8ade 0x15862b785608a67 0x1a2b7c675000d 0x91c00342918522) (w 0x90e1218006848f 0x1a2c2c60f000d 0x9240034245848a 0xa2e14580068493)) (q (w 0x1a14bc297000d 0x19b400345878c32 0x162e33180068b13 0x1a2cac64b000d) (w 0x19e400345978cfe 0x169e33380068b47 0x1a2d4c671000d 0x19ac00345ab8baa)))) (q (q (q (w 0x183e31980068bab 0x1a2dbc5b7000d 0x1414d40078bea 0x35e06b83aa800b) (w 0x8aa14dc28d0dcd 0x61439c422b844a 0x1433d43ab830e 0x4041f045f58d96)) (q (w 0x132c0bb81e88c33 0x10cc26e84d5092a 0x4dc26c46338816 0x129c331c43f0c97) (w 0x1bb418f83250566 0x754111432586c2 0x48c152871e8ccf 0x19ae1dd83bd0832))) (q (q (w 0x1492336c2650c79 0xcac197830504ce 0x19d607481a88ce3 0xfe435d46798312) (w 0x1b9e1fc86848cff 0x1bb61f583f50d81 0x18ea331c66309a9 0xfec3ec473987f2)) (q (w 0x1f9e08083de8fb3 0x1f941158203046d 0x7ee0fd82368457 0x92c19147ed82da) (w 0x8ae11582328fdf 0x13041f2844109cd 0x8c0d247f1894a 0x47408cc1190316))))))) (q (q (q (q (q (q (w 0x8e4119879b029a 0xb8c14247f38e52 0x1fde099843e8feb 0x1c92399c7330335) (w 0x1c9626e84d9025e 0x1fca3fcc4c709e9 0x4cc07947f383c6 0x12a40d281a70046)) (q (w 0x69a3fdc4dd09b2 0x47208cc18b0232 0x1cc20bcc17902da 0xb84143473186da) (w 0x10ac23a47fd85b2 0x200603280888fff 0x1c661ca871908f5 0x200e20c841b08ed))) (q (q (w 0x10c62bf859b0861 0xe421a5c34b0621 0x110423c459b86da 0x201e26584d8900b) (w 0x1fe2404c043009d 0xc29b480b840a 0x166e1a6859a8a6f 0x14aa406c2b509b1)) (q (w 0x110c1e9480f80b6 0x1652409c3a91023 0xedc23d4815800a 0x1b3c0028596902f) (w 0x206e1a483129033 0x8d240ec42908e9 0x1404405481f840a 0x4fc0a084e69043)))) (q (q (q (w 0x8fc11d83109047 0x4fc0a084ea904b 0x153c2cc842e827f 0x48c21745998832) (w 0x1ede10687b6885f 0xeea413c2110ff1 0x54c39d4829883a 0x1584143482b8846)) (q (w 0x1de29b8076905b 0x14de0a0813d0f4d 0xf4a417c3a90775 0x1c9a418c2bf058a) (w 0xea41dc483383c6 0x20de0f18758906b 0x20e615182a7077d 0x163c02f805b06b5))) (q (q (w 0x20ee2c0857d0a4a 0x6ae0d584a909b1 0x106421785570b39 0x107c20d84e4885f) (w 0x7b426284e8883f 0x13f4280865a8b3b 0x197c28986d2907b 0xa9c1dc483f907a)) (q (w 0x210e21484d49083 0xe4c422c2bd09c9 0x1064414484786e6 0x212601382429053) (w 0x2052425c0050b11 0x168422848158cb2 0x213e26284e6909b 0x21460f384370e1d))))) (q (q (q (q (w 0xf7a380c4fd0e01 0x169a429c45b0206 0x8c242ac69b000a 0x7e43ee485783fa) (w 0x1f76284817b02de 0x135a42cc44109c9 0x554105485b8996 0x97242ec7f90e6e)) (q (w 0xdb42bf485f800a 0xbfc1a5486186e6 0x218e27d870e8697 0x5be0bd816f0239) (w 0x7e20bdc2e50725 0x1e4003485190a2 0x219e1b4839290cb 0x11b21d7c425075d))) (q (q (w 0x2034431486982aa 0x10d41b286ee901b 0x21b6020804e90d7 0x21be22f821309e5) (w 0x11ba3dcc20d0f71 0xcc0434871859a 0x21d629b822090e7 0x9f2418c8310725)) (q (w 0xaec1e9426384c6 0x20c641882bd857a 0x6c243bc59f060d 0xb8c1c7487981fa) (w 0x14400b803c90f7 0x2f43b84017809e 0x14628684ba807b 0x1352394c5150e51)))) (q (q (q (w 0x10cc26a47718a22 0x8ae0ff822a90fb 0x77c3f2816f03f5 0x115c3ee47ab8f56) (w 0x21fe03a85ec8fbb 0x18a2440c4290771 0x8aa441c62107ea 0x14043ba422b8a02)) (q (w 0x1eae28987aa910b 0x188a443c50f0975 0xfec314488987e6 0x223620184b89117) (w 0xf6e1ee83db07bd 0x12e2447c3ad078d 0x5543e748918812 0x224e03c85868f9f))) (q (q (w 0x1d82448c50b1121 0x1fa43de476184a2 0x1392081c10308ca 0x49c2cc47e98892) (w 0x225633885808b33 0xb2244bc12f0461 0xb0e22482610586 0x133a164c2650505)) (q (w 0x82427b84f50f9e 0x7e00f804a9133 0xc52025c36109b9 0xfa41dd489b84a2) (w 0xdac1c8489d8752 0xcec19f8312913f 0xc74012831e9143 0x229605b80829147)))))) (q (q (q (q (q (w 0x20a453c0670105 0x2f43a648a98186 0xf61b8803c9157 0xc52456c45f09ed) (w 0x17ca457c23b047e 0x1d72457c8af00ea 0x1d7611d823d07f6 0x22c628882f50745)) (q (w 0x13c2459c0eb0359 0x8f43a048b588ae 0x8f419648b7847e 0x7540cd48b9847e) (w 0xf0c19148bb80ea 0x22f61c184f68787 0x117445fc38709ed 0x131c0f284d69183))) (q (q (w 0x75410f48c3887a 0x231e263886e918b 0x1a4464c0370111 0x233606682329197) (w 0x12da467c4fb0ff1 0x8f419448d187fe 0x21a427a48d3847e 0x5fc24a486989e2)) (q (w 0x216e219885a91ab 0xd1a46bc3ad0791 0x1352266c37b099a 0xaac157831d094e) (w 0x584173847891b3 0x237620784b891b7 0x123246fc40f0ec9 0x13f446348e1859a)))) (q (q (q (w 0x8ec1f583b8918f 0x40408748e38482 0x136c214847a91cb 0x23a6288871c91cf) (w 0x131c21984fd09a9 0x23b60a2830691d7 0x210a477c4fb0975 0x1d92421c3b90692)) (q (w 0xd8418e44038806 0xd8427f86ee8ecb 0x60e0c1819a91e3 0x12f244bc8970e1d) (w 0x11043ba48f387ce 0x90411e881091eb 0x23de45c86649023 0x162a47cc0eb0e7d))) (q (q (w 0x69247dc68b000a 0x1c5a47ec0eb0316 0xcec143471782ce 0xcc425b48ff854e) (w 0x240e01380f09203 0x34a482c3c50262 0x241e1e983d7028a 0x16aa484c3ad0c31)) (q (w 0x1b02485c5e3000a 0x1dd2486c3f307f6 0x70408e490f8412 0x244626c84d5026e) (w 0x244e36480050b45 0x245601180190211 0x4321d5c3ab0335 0x5d601c80e502ea))))) (q (q (q (q (w 0x1612484c4011211 0x3f42c2c73b0f4a 0x245e0c486110362 0x1616308820d0b09) (w 0x16162c289170c15 0x19d2305c12d1229 0x64087461180f2 0x2d4041410f81d2)) (q (w 0x13e41b4832a8ceb 0x1c26384832a922f 0x136a48cc4570ee9 0x88c1a484290396) (w 0xba4062839508f6 0x15f42c1491b82c2 0x2476159825a8b07 0x2220eec1dd11f9))) (q (q (w 0xb3c13848fd8166 0x17aa48fc3df059f 0x247c30c45eb80ce 0x248e0c681b09243) (w 0x183406880d50339 0x117c3f240d18b0a 0x1e7e0b4879e81ab 0xd6a492c2cb0749)) (q (w 0xdc43a549278542 0xaec24c87408e97 0x7fc4424847908e 0xcbc3d987089253) (w 0x1ece1b881b1095a 0x1252495c02704b5 0x172a496c43505e2 0x3442c2860d0bd6)))) (q (q (q (w 0x16161b4874681a3 0x230a06bc24101ad 0x13f448c45cb8a02 0x18361f587a68bd7) (w 0x23fa156c2ad11b1 0xd7c14d48c38832 0xfa61f488128537 0x2032409c3eb105d)) (q (w 0x1064218480d898e 0x20be28488508863 0x2032161c3770585 0x83c081480d89f6) (w 0x83e16b82c28207 0x203a161c0e3106d 0xf0a16bc0d100ca 0x136426e81ab094e))) (q (q (w 0xf0e06e819c8357 0x1852407c4ff0e6d 0xacc26e4851881e 0x142c42884b891b3) (w 0x23fe158892a90a3 0x246613283050659 0xea4497c26507a5 0x1fbe17d87ee9263)) (q (w 0x21c2499c32904fa 0x1ad4425487182a2 0x24d626384b09097 0x24de21b81e709b9) (w 0xde249cc02901a5 0x1b342c8c5530b22 0xd241ca493b8cfa 0x93c21583b8927b)))))))) (q (q (q (q (q (q (q (w 0xfe435b493f893a 0xb942e2494187f6 0x142db42e585c6 0x24941d045b78b86) (w 0x250e27d8736924b 0x251619e833f071d 0x4f609e814508f1 0x10c23f4c4990fd1)) (q (w 0x251e23a84790246 0xeec152842d0e3d 0x13924a4c0d1077a 0x1c7a4a5c4c306ea) (w 0x2536068837506ee 0x1b7a4a7c3f904f9 0xbb400246df830a 0x13fc413495185e6))) (q (q (w 0x198c21e84d492a7 0x12ae255832292ab 0x255e1c982a10721 0x19aa25bc50b096d) (w 0x34428f466b81a2 0xe06880028a3f 0x14b2291c0d10a45 0x344292452d81a2)) (q (w 0x14ae068852a8a4b 0x155a2aac0d10aa9 0x3442a8455781a2 0x14a606885288aa3) (w 0x4522a6c0d10a99 0x344338411581a2 0x1c7e068871e8ce3 0x1da41dc0d11075)))) (q (q (q (w 0x344217407781a2 0x22560688894885f 0x12f2068c0d10755 0x15f42c743ab881a) (w 0x34a493c92712b3 0x16824adc52b0a96 0xb0413384510a4a 0xf7a228c6d70e82)) (q (w 0x25761d681010802 0x257e2a8854701a5 0x17524b0c2e308f1 0xa1a4b1c6a9000a) (w 0xac446c49658a5a 0x35606a888491b3 0x6e088801b0215 0xf8a4b3c0670bed))) (q (q (w 0x44370496981fe 0xca2370c1990336 0x7a24b5c37704c2 0x6624b6c1170236) (w 0xdac2c0496f81b6 0x82427c497186de 0x25d6126896492e7 0xf924bbc4070c4d)) (q (w 0x5fc31349798202 0x5f4313497b8d92 0x108421384d692fb 0xf1449583c692ff) (w 0x24ae2128421051e 0x25fa4bdc3fb12f5 0x189a112c227044a 0x25f42e14981820e))))) (q (q (q (q (w 0x260e21188bc92fb 0x89621182251109 0x5f42db81590fa5 0x1b3c1478299052a) (w 0x189c0bf86c9044a 0x8944bb86be844b 0x261613883dc92ef 0x109414a842312ee)) (q (w 0x170a4bbc2250d7e 0xa0c313803702fa 0x25de4bb86cb12f6 0x89435f842507b9) (w 0xb9c4be497b8846 0x25dc169848b0d92 0x25ec12f84230842 0xa3c14a82991216))) (q (q (w 0x25ee12f832e8917 0xb9c4bb497d87ca 0x5fc2db86c9130f 0xf9412f862702fa) (w 0xa64485848b1302 0x1094211828f052a 0x16da245c2250d7e 0xa54147817d130e)) (q (w 0x189c08387b10532 0x109421184890d92 0xa5414c890b0916 0x41e11286bf051e) (w 0xb9c4bb825f0c31 0x5f40bf85b70d92 0x89435f8107084a 0xa3c14a82991216)))) (q (q (q (w 0x109c26a41078c4e 0x78c4bf417d8842 0x109c17d84b0844b 0xda43bf448b884a) (w 0x25fa3d8c423084e 0x2f430149778396 0x19624c3c6591303 0x1f9a3abc1070eae)) (q (w 0x180a3f3c4250846 0x262e10e898983aa 0x108c080827107c9 0x26363138425052a) (w 0x25e6212842312f1 0xfbc4c7c2650f2d 0x26464c686bf0886 0x180a3dfc7bf0645))) (q (q (w 0x26562f18993816a 0x265e08389890cb1 0x6044c8c9910d91 0x262411180bf0b86) (w 0x41c32c81590bc6 0x26661c184f89313 0x109c0f589890d9e 0x19640ac898b0846)) (q (w 0x26041114989820e 0x1a6c4c486a9132e 0x2626083865902b2 0x1f0a4c5c1890361) (w 0x263435f81890916 0xc0c194448b8d36 0x26242458640932f 0x122c39786ca8917)))))) (q (q (q (q (q (w 0x1ad41f486c89313 0x1afc25c892b0a2e 0x1b3c24586cb131a 0x1afc34d82651312) (w 0x122c3658331131a 0x266e06182209257 0x1eea4cec6dd0dad 0x1aa434d899f86e2)) (q (w 0x1b3c4c686bf1256 0x122c36584bd1312 0x109c279448b8c4e 0x25dc10e492b8846) (w 0x56449581eb12ef 0x13e2495c1070cb2 0x1b2421184270b0a 0x12244c3875703d6))) (q (q (w 0x1d5e083848b1256 0x24ae3ab84ff0d51 0x22f621181eb1179 0x25da4c3c1cb09ad) (w 0x41c32c88bd02b2 0x1d5e3ab86a91256 0x1ad41d483e7125d 0x103c3648443081a)) (q (w 0x1d5c367848b0c4e 0x24ae34d898d0d7e 0x56411180bf0bc5 0x6042e181070cb2) (w 0x109c24489870c4e 0x1b2c4c8848b0842 0x1a6c3ab86cf1256 0x1226128870c820f)))) (q (q (q (w 0xb8c23a448b80de 0x24ae1b887468eaf 0x13ec367850b0d92 0x1d9c32c85e30186) (w 0x1a6c25c850d0d52 0x261e06c810a92ef 0x2626483852b0a95 0x178a4c6c4431261)) (q (w 0x60c258499180ce 0x109c1c483670632 0x26442128299051e 0x1a2a0c1c4bb0c06) (w 0x60c35483310ec2 0x190430183490396 0x25fc25d85e303c6 0x143c213842109aa))) (q (q (w 0xa3e06c819e8307 0x60c35a840d0c4d 0x9941f4418392ee 0xc6612883b88533) (w 0x1aa21b3c0b70c05 0x23bc1b4839710f6 0x1b24203829510d2 0x13541a48977081e)) (q (w 0x1e1214ac4270842 0x263434d439785c6 0x1afc1f382950d9e 0x1b2420686b5080e) (w 0x1cca14ac977081e 0x12d4477442580de 0x12d64bb8627052a 0x19644c0892b0d35))))) (q (q (q (q (w 0x1b3c28686a90306 0x103c3648295096a 0x1c7a0c1c9770c4e 0x189a14ac42d0856) (w 0x1b24211848d080a 0x229a25ac1070842 0x1aa43018761816e 0x1e1632c82250c82)) (q (w 0x21ee14182650d35 0x66a078c02301e1 0xdc43d49778396 0x1e1443dc2f50b86) (w 0xf9c16984b50d7e 0x1084211848d0922 0x12d62f186c9020e 0x1e1636485130cb1))) (q (q (w 0x25fe1b9844d09c9 0x1cca25ac7850969 0x170a399c06f04a2 0x30c05f86a905ea) (w 0xa1415183948b87 0xdc434d478585b6 0x93c42083949303 0x1b5c34d484185b6)) (q (w 0x241a19ec391067a 0x152c043803304f2 0x26041c9833d0afe 0x105c1d488311082) (w 0xe4a19ec0c30ce6 0x102c24782d31302 0x41c21084230d6a 0xcc291855a9063)))) (q (q (q (w 0x1f9a0b2c165006a 0x20c419e86bf080a 0x1aa406184fd0d9e 0x20c219ec6c90a22) (w 0x1aa4061833d07f2 0x1b2427e85110d9e 0x21ea19ec1830d96 0xd2426a483185a6)) (q (w 0x20c4354839510f7 0x101416985c30d7e 0xcf4246849107ce 0x109c36484b50c4e) (w 0x178c08384210846 0x12d60f6884e867b 0xaee15d87e90651 0x108c21382111331))) (q (q (w 0x1afc12f89788b87 0xc0c3d086c98652 0x1fa6313833d0986 0x1afc215895d0d69) (w 0x4a422184490e3e 0x105c211847b08f2 0x20c6313833d0ce6 0x1c7a483c1d70c05)) (q (w 0x20c415d890705ba 0x105c3f489950446 0x7b40f7833d0ce6 0xfbc3f386be8577) (w 0x1b2c15d87e787ce 0xaee313833d0306 0x1b3c418c4ff1179 0x1b2215dc6a90576))))))) (q (q (q (q (q (q (w 0xcf427586dd0886 0x170c36746c98c4e 0x1aa415d85c38d92 0x5f61b0817c8577) (w 0xbf4037887b0625 0x894320817d0d16 0xaec112c6590a2a 0x1aa42f18421084e)) (q (w 0x60c3f386ca8577 0x1a6a0c1c627067a 0x110c38442bb8576 0x83c49f871e8d93) (w 0x257412f86b50652 0x1fa436486bf12f2 0x19cc20b842303da 0x1b3c0c18627067a))) (q (q (w 0x57c0ad85c31062 0x10842138225067a 0x1aa415d869b0bc6 0x8964c9821e8307) (w 0x60c2f183670e8d 0x48c23a4183867a 0x92c38642bb88f2 0x170e034860286cf)) (q (w 0x2d432c8515046d 0x20c2f181070162 0xdd42be858f06b2 0x60c339841706ee) (w 0x41e15185e30d52 0x41c36784ff1305 0x41e2f186a90b86 0x241c0e7815b1299)))) (q (q (q (w 0x196405a821f0442 0x15f42c781fd06b2 0x178c339841706ee 0x180e0f58183067a) (w 0x108c21384ff09e1 0xa8c30181068847 0x178c2e1870d0de2 0x1aa421186cf06ea)) (q (w 0x1962083c18306d2 0x170e0be8515132a 0x1ac02e88730a49 0x15ba301c6730106) (w 0x180c32081890c22 0x170c111815f0aa2 0xcf420b81ef03da 0x108c36785e30c4e))) (q (q (w 0x136c0e5818306d2 0x196421383610842 0x6fa19ec17d0a2a 0x9f20dfc4c5030a) (w 0xcf41124417849e 0x136c28a81cb0cb2 0x41c345836102fa 0x178c3548421084e)) (q (w 0x1ec436741078d36 0xd441ca417d86e2 0x60c0be869a844b 0x7b42aa4107820e) (w 0xd241cb417d83de 0xcf624b83d48307 0x10860a1814707a9 0x254a094c12908f5))))) (q (q (q (q (w 0x25c10e44238706 0x9b419644278442 0x163c1ac456f8a5a 0x8442f5458f8afa) (w 0x178e03485ec8b87 0x197a301c1e30be1 0x1f2313c6510846 0x8e41988370046)) (q (w 0x1e342c682bf0a9d 0xc5415188a106b2 0x20a1acc2fd0626 0xe3617e8313071a) (w 0x16360f185150ff5 0x8d2320c4750d8d 0x2d42f6465982b2 0xcb413a80848ce7))) (q (q (w 0x14b213ac2fd062a 0x9d2345c28704ce 0x108c323469b8bc6 0x4542b246a98c72) (w 0x30c1ca411583b6 0x74c06d819e8acb 0x1afe1bd890a8d6b 0x1b2e129826112c9)) (q (w 0x1b3e0f185150471 0x1cc1a7835712c9 0x1ec61268286869f 0x13a416084c3050d) (w 0x6cc27447e789d6 0x108c35d44e9898a 0x41c10447e98d46 0x1ec63d883108413)))) (q (q (q (w 0x131c26a843d10b9 0x13f43554831820e 0x13f4413483389fe 0x72c14787ea90bb) (w 0x1b2a147c4330e3a 0x1942126c24d04ce 0x11ea365c5110a26 0x209c357487b854a)) (q (w 0x1ff443d82869143 0x22f6152843090f7 0x1942483c5150d5d 0x197a4a9c50109fe) (w 0x1dfa483c953120e 0x7fc27a4953898e 0xddc48388a092cb 0x190a450c36906de))) (q (q (w 0x18ba4bcc6390a22 0xf12405c6471016 0x18c1a74981894a 0x18bc280880a869f) (w 0x1194407480b8c8e 0xeb41fe83c4901f 0x7e608381f89307 0x7da08ec1070239)) (q (w 0x41c3ed41f7820e 0x1f9608387e48fb7 0x82a39dc1070e75 0x41c3e8420b820e) (w 0x1608380048fa3 0x1ed23f9c1070fe5 0x41c39247b5820e 0x5e608381788e4b)))))) (q (q (q (q (q (w 0x5ba42fc10710bd 0x41c417416f820e 0x1f7608387dc905f 0x8aa3d5c1070f55) (w 0x41c44c422b820e 0x244608389109133 0x1c5a487c107121d 0x41c4a84717820e)) (q (w 0x25ce083897292a3 0x3fa4b4c10712d1 0x41c06a40ff820e 0x11ec0a0845281ab) (w 0x3342ed410788ea 0x114e002860e8283 0x25ca4c8c4730509 0x108c2f449938f9e))) (q (q (w 0x25cc3e7873a932b 0x1a6e34d85cc8f9f 0x17924b9c25f0659 0x3342fd47698ed2) (w 0x268603486089333 0x1d242e749a38bd2 0x5cc0fc47498ea6 0x19523a9c2330472)) (q (w 0x194c30a84010f86 0x269e1b48820934b 0x23324d0c9a10de1 0x26842f448cd83fa) (w 0x20bc16349a1934e 0x269e0028586905f 0x77c0fc8717046d 0x1d4e280875303ca)))) (q (q (q (w 0x20be0f18501105d 0x8e411981f50e2d 0x1f9438b81fa83eb 0x7d60fa81fb83be) (w 0x8e62e880690be1 0x22b24d0c9a10de2 0x26a639d88ad8426 0x4740c680a70391)) (q (w 0x14b4015832c814f 0xbf4061805f010e 0x26ac14f82869357 0xc4400988250aca) (w 0x235a009c6f105fa 0x74c2aa45658802 0x1bc31c4825839a 0xdac00948d78bb6))) (q (q (w 0x10cc1e6401386de 0x1d8c3e743cd8816 0x131c37880590e4e 0x22623e7c1890bd2) (w 0x1d8c2fd860909fe 0x4c189805900d2 0xda417e81890f9e 0xea41de40139342)) (q (w 0x226626389928f9f 0x1bc24c9c44109ed 0x4e00989a18e92 0x1c024d5c38d0b91) (w 0x1cea4d4c4fd1352 0x62439387631132 0x226402c89aa9133 0x2266009835306d2))))) (q (q (q (q (w 0x1a922b2c0eb0ac9 0x6c407b810107b2 0x164410882bf058a 0xcec2fd83570cd2) (w 0x226430f81890026 0x21e61048878857f 0x17ba15fc423057d 0xd4e00982bf06a6)) (q (w 0x226612f89090cd9 0xafe15f83530d51 0xd4e0b581770239 0x56c0ce81851291) (w 0x11d423c83b70766 0x11042e885e5128e 0x84427c850109fa 0xc541c684c7104e))) (q (q (w 0x22bc1b7836905fa 0xcec1c583510e92 0xd4615f818f0026 0x22821acc66906b1) (w 0xd6433485910cea 0x176c46b83150546 0x4c19d82fd06a2 0x4e21182bf031e)) (q (w 0x1d6215fc8210c29 0x81c08e435181d6 0x8c3234207841a 0x7ea1acc65f061a) (w 0x241c0fdc8cd019a 0xd64037838d0d5e 0x4c2f4862d0cbe 0x163c151831486b3)))) (q (q (q (w 0x18240348674871b 0x1b6c00985e906b2 0x59c0b980a68027 0x8c2053c1ff0462) (w 0x1a0b9c17f01aa 0x4c426e4359800a 0xe141c389628263 0x74e0e9896e9143)) (q (w 0x101422b81770919 0x4c1b886da915f 0x266439485fa919b 0x176c0a0872892df) (w 0x8e402c896f00d2 0x8e18680228473 0x1f2394c6790b29 0x25be0c4830d0e2a))) (q (q (w 0x26942a589390c19 0x1bc41ab857f0102 0x43c0b5865b0886 0x1ee432a807d122a) (w 0x25bc39d813b01fa 0xbf418680b10be2 0x1ca40c4837706ea 0x43e00986490ba2)) (q (w 0xd5e0c487150b29 0x20405180490e09 0x2bc22180b30116 0x5a40a7865b0b6a) (w 0x1f448a815902d6 0x81c07e87b90caa 0x72c30181e70e76 0x624394810f06ae))))))))) (q (q (q (q (q (q (q (q (w 0xc3411c80230ba2 0x4c1b488cd0d36 0x12628a81fa8047 0x1a6c01186390c5e) (w 0xbc0844023919a 0x8e01186da8103 0x18c1a7852d0f61 0x94c4ba406380e6)) (q (w 0x17c036852c80e7 0x2be33c85aa8117 0x1fc092811f0445 0xa8441c828501be) (w 0x147c18882870a82 0x99c12685fd0116 0xbf402f806d00d2 0x23e411e837706ea))) (q (q (w 0x8c34d8013015e 0xbf419680af04ea 0x8ec039405f8d36 0x1ce150827c80db) (w 0x9442ef89090bb9 0xbf4196825f0f86 0xa8c1b8858f0cea 0x8ec1bb83750de2)) (q (w 0x4c17e8059062a 0x8e34d802300be 0xcb202fc44b09cd 0x8c36d408b84ce) (w 0x22c03185ee8047 0x8c1bb83750c62 0x18e17e8013062a 0x43e48487a912b9)))) (q (q (q (w 0xbf429388990659 0x1b6c011861300c6 0x18e02486548047 0x63c17e87490629) (w 0x1242e841258046 0x144417583a2829f 0x61c126832c8473 0xdd401182fd1176)) (q (w 0x196a126c23b0026 0xc3c13a42538092 0x9d40a785da84eb 0xdc4151858f049a) (w 0x8ec009837706ea 0x63c4d04013824a 0x1b6c34d80230026 0x102c21989808027))) (q (q (w 0x2cc2da402390fa 0x15342b481f0824b 0x6c07a810a83e3 0x9360b7823481eb) (w 0x1af448483190d65 0x107420d8419125e 0xbf44b980130c4a 0x9d648f83e08027)) (q (w 0x1ea41ef42a1880e 0x181c03485e6861f 0x2bc03480068633 0x1640c481a901d2) (w 0x91c25840078e92 0x78c2ca434f875e 0xd5e39f81a701d2 0xcca28fc333110d))))) (q (q (q (q (w 0x81a293c4bd0a1a 0xd3a2a6c1890ec6 0x6c407e8101038e 0x1cfc0d380e90a9a) (w 0x81a0e3c18911f2 0x1cea0d7c1af0c16 0x1e940d781b101fa 0x62418681c700fa)) (q (w 0x71e28b88dc835f 0xd5a1a7c5270971 0x103439743578312 0x149e00986450f5e) (w 0x143425c840d0f5d 0x191a2a6c03d0c72 0x4c322854d0a4e 0x149e00381af0bde))) (q (q (w 0x143c25c840d0f59 0x18bc009864505fa 0x1e00381af0a4e 0x1dba0d7c4070971) (w 0x116c1ef40e781ce 0x144417a83a48a4f 0x15a61c082388a9b 0x134c0b584610921)) (q (w 0xc6418944d38e76 0x182e288887c8b1f 0x1836219840b078d 0x247233cc40f096d) (w 0x1bc61e483c7004a 0x42a394c443125d 0xf6c39d882b02a2 0x4720a8c7c7035a)))) (q (q (q (w 0x69c0d6818b01c6 0xc46421831087b7 0x134a3a4c0bf0dd1 0x103425c44d385d6) (w 0x1ebe1d6860c8f5b 0x1ec645987c50de1 0xef23e2c0370505 0x20ae2518315032a)) (q (w 0xf8a41cc0330109 0x1d42fe48438882 0x22ce23182709133 0x181a150c1010541) (w 0x89c49148bb8f12 0xbac13842278e2e 0x151e2a38970919b 0xbf418a80750c0d))) (q (q (w 0x210a48ec01304a2 0x2474003484384be 0x5ee062817a923b 0x1b0a48fc8bb0d59) (w 0xcb43e1825f1212 0x4c48e86b905fa 0x248e295817c923b 0x25be23282130ee9)) (q (w 0x25ce30584a50c19 0x163a4bac43d0e1d 0x2124011458f8692 0x7dc11849a192e6) (w 0x131c05349a5886e 0xbf41c640a783ea 0x235c1ba83770cd2 0x143427d86af031e)))))) (q (q (q (q (q (w 0xbf41898007123a 0x1434003818f11ae 0x235c2ed8675123a 0x143437b8007031e) (w 0x18221c6c6db123a 0x1c1b884fb0f12 0xe3636d891d071a 0x1c03788df0bc9)) (q (w 0x26342ef46db923a 0x24743d681af0bba 0x1b6c003806f071a 0x235e0d785de8db7) (w 0x26363d6889b0bb9 0x122c35849ab85fa 0xe3448e87ad035e 0xe3436d89ab000e))) (q (q (w 0xc42245c7e1123a 0x9441d4882b0982 0x1eb444c431185fa 0xbf44c688d70622) (w 0x1b1421186a48db7 0x226c3d687e89057 0x122c36d806f05fa 0x122e003891d071a)) (q (w 0xc3436dc3330975 0xe3448e848b0712 0xe340fd86da8917 0xc4438341fb861a) (w 0x1c25981fb0972 0x6bc03141fb871a 0xe340fd830d0db6 0x7ee2e581f880c7)))) (q (q (q (w 0x1fe2188c0630b99 0xb4626384f305a2 0x78c3f9839b0ff5 0x132c0c58798871b) (w 0x147a0c5c79b023a 0x18821cdc389061a 0x147e25c83ff1136 0x1bc28785cb85fa)) (q (w 0x8dc0ef81788e0f 0x1e660fe80c90f6a 0xbf438387c30c45 0x8cc100818a8e0f) (w 0xe340f180cd0d9e 0x184c30f84b90976 0x18c1cd87070a1e 0x25d4105418b8622))) (q (q (w 0x8063fc82130e76 0x18e031818b0c29 0x18920c5c89b0d65 0xc4644d86b30f5a) (w 0xbf418880690c01 0x18c32b85e10a1e 0xc4621b81f880c7 0xe3603183e70ecd)) (q (w 0xe341cdc7890be1 0xeb437881508d9f 0x1854329865501d6 0x214432d83f707e2) (w 0x1b3c317415187ce 0xe34031830d02a2 0x54437b84b882a3 0x135a031c06307ce))))) (q (q (q (q (w 0x79446c4151934a 0xf1c013890304b6 0xeb421983fd078a 0x4c48e862a871b) (w 0x18c2f346cf80c6 0x17ac188848c8def 0x96a188c7dd08ae 0x1d9e077870791b2)) (q (w 0x22123dac1e503ed 0x3ac3d747dd88ca 0x1c5c07f810a8f5f 0xeb40ee80eb01ce) (w 0xf140f1876681cf 0xeb4219838d078e 0xf9c44486290c42 0x3b438383c483bb))) (q (q (w 0xe361d6860d0866 0x17941f3830d0bba 0xc441c6867e8e0f 0x1c1c2ef431187ce) (w 0xc341fd83f903ba 0x123421985dc8e0f 0x17940bf87e508b6 0xfe40ee87070bbe)) (q (w 0x1b3c1f3830d07f6 0x1e2430247078dee 0x18a435580e70c86 0x14541fd890d1282) (w 0xf9c37b87070a26 0xfcc00940e78d9e 0xf82073c0e70dee 0x1bf40fa430f861e)))) (q (q (q (w 0xb0c0fb81b08d9f 0x1f72161c1890202 0x7e63f281e503f2 0x1b3a37bc43f09b5) (w 0x2c404146cf9176 0x7dc12646fd83ea 0x3d607e80f4849b 0x1c1e0fe81010f65)) (q (w 0x1d9e35b83ef0d61 0x18c32286cf0c55 0x123422d87e48d9f 0x18f437a817f071a) (w 0xe361f387390c86 0xfec1fc86fd03b9 0xe34037830d0026 0xfec1fc83f303ba))) (q (q (w 0x39c18686cf0026 0x1bd648f86448d9f 0x1ce6367851500c6 0x43c4ae846704e1) (w 0xf9c31483ad0c32 0x1e261fd890d1282 0x1b3c28987390026 0x216c0b746cf89be)) (q (w 0x1ec607587b08e73 0x1ae41f682c30d85 0x18ac48e83e70f62 0x18c36781e3061a) (w 0x1ec416186b08fbb 0xfec0f1830d03ba 0x4c1f983e707f2 0x25043d886288fe7))))))) (q (q (q (q (q (q (w 0xfec1f387f30a26 0x1b3c0f187dd0026 0xfc436846cf861a 0x7fc0fc80d50d86) (w 0x1b54315891d014e 0x35636780630dfe 0xc4618880a70d89 0xfcc18880a70da5)) (q (w 0x1b3c41f83f903ba 0xc3406a801307f6 0x67c07e89868623 0x72c0ef87e50e2e) (w 0x39c1c6806f0622 0xfe40ee83f307ce 0x4c1fd86cf107e 0x1ada073c30d01aa))) (q (q (w 0x78c3d886bb105e 0xf9c41f81dd01ce 0x35400983fb07f2 0x18ca06ac30d0d9e) (w 0x3b412d82ab0562 0x10cc1d6860d078a 0xfcc32d86530caa 0x18541f383fb07f2)) (q (w 0x77621b88ae81cf 0x1974009830d01cd 0x4a073c06301aa 0x35432e825b87f2) (w 0xfcc32a42ab80c6 0x3ac1e383ad0563 0xaac32984330c2a 0x35432e801307ce)))) (q (q (q (w 0x196a073c0e700c6 0x4c07382ab87f6 0x39e03180d50cba 0x18bc073839b0d95) (w 0x197400982ab01aa 0x1952073c06301aa 0xfe41f986530f5e 0x39c031865d0026)) (q (w 0x4c15580d50c2a 0x18e03180d50cba 0x214c26e84370239 0x35626c84a50996) (w 0x39e0a9814b0919 0x17ea0a5c47d121d 0x10dc0a54153816a 0xaae1fe888e8297))) (q (q (w 0x1dd2188c465121d 0xda4413438d88da 0xf1e29588248737 0x269a232c8a1104d) (w 0x1c6c0cc447d870a 0x1ade0c2871e8c67 0xe32367c2af0cc5 0x7040f4438d85a2)) (q (w 0x1afe16886be8e37 0x1dba367c6cf09a9 0x1dea098c43d0262 0xd04046476f86e2) (w 0x1ebe24486208ef7 0x21fc2e587e10c45 0x1ec60ad88248b97 0x18c01ec03d0bd9))))) (q (q (q (q (w 0x143430f84fb0c5a 0x18ac2e5c6130b96 0x18460c486108fbb 0x24b23f0c3f7127d) (w 0x48c21747f38a22 0x1f561f787d4885f 0x11920a5c4830295 0x106414a44658846)) (q (w 0x29e28080a6852b 0x1f9a241c51109a5 0x8ec43d44d3847a 0x1f9e41489488477) (w 0x24c2417c50d0f45 0x107c269483f87da 0x8ee401823a89a7 0x200e3fc880f1221))) (q (q (w 0x122431083ff0e5d 0x1f40d3480f8c5a 0x80242dc1890f4a 0x122431086d706d2) (w 0x203c31684fb0c46 0x1f22100c5cb05fa 0x79c10381b101ee 0x18c01e861e8daf)) (q (w 0xf4286851e807b 0x81c0d8403d85fa 0x216c36b86288a3f 0xf431187af1122) (w 0x172c100830d0312 0x62e0c5848a807b 0xd3a100c0bf1191 0x143425c434f861a)))) (q (q (q (w 0xf9c206818a8b97 0xf601e834f05fa 0xb3c4ae418b8dea 0xf435c82cf9212) (w 0x14442c789a0869f 0xd3c36183f10da2 0xbf40c584890d72 0x62e01e87dd123a)) (q (w 0xd24125898109b5 0x122605a8606869f 0x6c33d458f8bce 0x1c5439d80fd02d6) (w 0xf448e83e70cf6 0xf4315818b0312 0xfdc003862a8daf 0x1b5c368818b031e))) (q (q (w 0x1ee436146f5807a 0x24741a883f10e76 0x1b440c581890c56 0xf437a86b90dae) (w 0x62e1c189a8807b 0x1c4438183110e75 0x2f406185c88623 0x4660f081188d87)) (q (w 0x178e01e85e30b99 0x1b5e31e80750bfd 0x107a25fc50b097d 0x23cc24586a706e2) (w 0xccc477803d1346 0x172c37ac5e3061a 0x1af441f86b28b97 0x172c1f3848b0836)))))) (q (q (q (q (q (w 0x1bd428687ad035e 0x1cec1ed448b8bc6 0x122c18c803c87b7 0x1c341a78312807b) (w 0xf400983e705fa 0x1c343ad819e8633 0x4c1f3807503aa 0xd741be83a080eb)) (q (w 0x39e0738526869f 0x122e1d689050555 0x13f42f581dd0411 0x77433f801283bb) (w 0x1e32293c69b007a 0x4c1f3861904be 0x178e12d803c8b97 0x178c359c3f30d61))) (q (q (w 0x149e01e80130a4e 0xcaa37ac7130d49 0x96c351870386e2 0x96e01e852705fa) (w 0x16fc1a480cb0a99 0x1bc19a82010626 0x12cc17e85dd061a 0x18c2f1863b04b6)) (q (w 0xeb42e54335807a 0x149e01e83350d36 0x88c0ac87550929 0x67c06c83cc892b) (w 0xc6418a81cb0496 0xc66219869b05fa 0x1b5a2a6c3f30c79 0xf4009831907e6)))) (q (q (q (w 0x149c2a68527066a 0x1f218cc03d0026 0x3ac1e688f9004a 0xc6434d830d04b6) (w 0x1cec403811c804b 0x96e1fc86b280fb 0x116c4b488cd0925 0x1f419ac11b02d6)) (q (w 0xf9c17e881b126e 0x1a6c18c80250a22 0xcd217ec03d0026 0xbf402c83db022e) (w 0xf400983e704b6 0x9428883190d36 0xcd6002824885fb 0xd8c25287c10906))) (q (q (w 0x3ac4b9860d06ba 0xc64012851105fa 0x1bb43b340258d36 0xc6625284d885fb) (w 0x9401e89410025 0x120e1fd8642879b 0xeb403a80250c09 0xfec01e8063079a)) (q (w 0x4c241803d0026 0x4c486803d004a 0x244a031c03d004a 0xd9c2b2407586f6) (w 0x18e34d83cd00c6 0x4c1fd80250ed1 0x4c4868063007a 0x18aa012c03d004a))))) (q (q (q (q (w 0x9430d403d8a16 0x67c06e80d080c7 0xe6c1c943678d6a 0x143448043cd89f6) (w 0xd7c1b289a68907 0xda41b8880a8a4f 0x2cc3cc85bc8b7f 0xdc441085e88b97)) (q (w 0x7e437d45e386d2 0x8d40b687248c1b 0x8d61cd862c82db 0x192e263864b0ddd) (w 0x9e444a83030e81 0x17b234dc03505aa 0xe4a359c083016e 0x1d1c31446d7908e))) (q (q (w 0xd7c1b2890a8ddb 0x1ace35985cc8e1b 0x1c4e28884fd0d5d 0x5f410f87b10441) (w 0x20c33986148eab 0x1ace359861e8ce7 0x14541b0816d0ed9 0x49c08f847a82db)) (q (w 0x18a4169827b0eb7 0xac45883a301a2 0x2cc19683690b62 0x17b409d84a10dd6) (w 0x72c3f2819b033e 0x7f42c3800902da 0xd8428a86250c2e 0x3343098083010a)))) (q (q (q (w 0x173433980630d66 0x18e3b580828013 0x81a0a6c14d0239 0x1d242de85d502ea) (w 0x101c15084ad0362 0x40403186ad0ca2 0x14340d7416d8012 0x122624480828ce7)) (q (w 0x11d2359c1011241 0x19cc244476785ba 0x240b686730cba 0x122628781ae82db) (w 0xc8400e88490211 0x63438b8915066e 0x7f40d8867b095e 0x94244868f0202))) (q (q (w 0x79407a87e4831b 0xd8406a817f059e 0x1240c640f58a2a 0xd620b6c00902da) (w 0x18220c6c35f06ca 0xc861a485fb0e96 0x182238bc15f02f9 0x22a42fd474b83aa)) (q (w 0x3b43af47698cea 0x25ec1f140ed875a 0x1c0c24c84e50882 0x18c328470386e2) (w 0x17da3c6c76900c7 0xc6435947af86c2 0x244218cc0250f5e 0x120443847b1894a)))))))) (q (q (q (q (q (q (q (w 0x97c08683a307c6 0x1bac196802f06d2 0x364240c4a1010a 0xc640e5819b033e) (w 0x9408086750f5e 0x1f2625686b28633 0x1f7612482450c31 0x10fc4a882b70099)) (q (w 0x72426d808f015a 0x7c08640ad8996 0x2b408e81690082 0x3b42d78175003f) (w 0x2392056c1010fba 0x3963ee820701ca 0x3943d780ad0bed 0x110423c8604815b))) (q (q (w 0x9e40ac83e304f6 0x364196810d04be 0x72c0cd819f0942 0x94042802f015a) (w 0x14443e481010cea 0x20c05880bf0632 0x19d42f740ad8846 0x1202056c0ad02d3)) (q (w 0x67c06c80830162 0x144406a81cb0336 0x16d20e4c4230202 0xd842f880b3003e) (w 0x5d4092401f8162 0xf8a00fc01f0be2 0x97c13c8159100a 0x128406c832d021a)))) (q (q (q (w 0x7c0e5819b033e 0x394076865307ea 0x20c0428595005e 0x4040e4865b0f92) (w 0x18bc012864d06c2 0x1e34004816d015a 0x2b64128366803f 0x2b40ad844b0291)) (q (w 0x152c29a80fb007e 0x239a01fc52b0a4a 0x97c13c821b0fe2 0xc140c3832d0336) (w 0x2b610783cf007e 0x7bc07dc21706cd 0x2b40c38976824b 0xd40198125007e))) (q (q (w 0x180430285fd041e 0x20c05f8085079e 0x101421188b90c12 0xf9c20086750f5e) (w 0x52601280090202 0x5b60cd82170105 0x5d60e781d70aa9 0x72610f87170445)) (q (w 0x7c3b4814902d1 0x93c16e82a88293 0x130c1a141698856 0x1d9a13dc3750606) (w 0xaa64a582870856 0x3741e182550e45 0xc140c380568633 0x5a413d82870a5a))))) (q (q (q (q (w 0x24e04e809b0126 0x14b4068844b0551 0x66c0cf818701b6 0x21401980930137) (w 0x17c4313820f0106 0x196c32b86490712 0x10043298319080a 0x1f842c0409387ce)) (q (w 0x27619586710606 0x18a1a1c371041e 0x7c0a4862f0126 0x72c117401f8012) (w 0x89c08480d9033e 0x214058802f03ea 0x1eca031c1010106 0x2c43a9864703fa))) (q (q (w 0x18e42df86430e8e 0x854080804900c6 0xbc0424063880a 0x40437e82270222) (w 0x29e0fc80a68127 0x2400f80630125 0x61c02f83c6803f 0x67c0ce82170936)) (q (w 0x18e00783bc80bf 0x131c27f83831005 0x72408988248127 0x134c4a741138eaa) (w 0x10ac1db8557129a 0x236c17387d90896 0x86c056814987f6 0x17c04d81cb039a)))) (q (q (q (w 0xfec35a8319024a 0x75406340ad841e 0x7e62be819b0a7e 0xcb41ba84a10fc2) (w 0x2b41338031065e 0x232056c20f0ba6 0x14f419583410a72 0xfc063830500ae)) (q (w 0x7540e6821b0292 0x49402f809b0322 0xc6435a820f0ba6 0xb9c0fc403f87f6) (w 0xa0c1ba84a10fc2 0xfc133832f065a 0x83c16785dd015a 0x4042f085d3079e))) (q (q (w 0x942eb83610712 0xfe4ca85e507f6 0x17e45880b90b59 0x66c37583690b92) (w 0x144420280d50396 0x175c1b080b1007e 0x1dec195403f804a 0x734182818700ae)) (q (w 0x83c04d852b03aa 0x2361fd83190a76 0xcb41ba87e10afd 0x17740468267065e) (w 0x174c1078113059e 0x1722046c5e50bc2 0xfc046409b83aa 0x236004801f0b9e)))))) (q (q (q (q (q (w 0x25cc13383670bb9 0x7bc25080d9065a 0x174c10f819b033e 0x942eb83610bc2) (w 0x144420280d50396 0x942eb8361011a 0x2400f85cf007e 0xfe00f85d1132a)) (q (w 0x17942ee83c30685 0xdc420284010dd6 0x4042f085d30e06 0x72c0c2819a811b) (w 0x10a415384db0e3e 0x258423a815f02b6 0xdac1a4877f0882 0xe4c1ca836906de))) (q (q (w 0x174c17183fb0e86 0x179426385db0bc2 0x176c04685e903ba 0x173c00485d1007e) (w 0x12b40d8403f803e 0x97c22081eb07ca 0xcac19787090dba 0x1242ed85e3011b)) (q (w 0xfc05385e90202 0x16aa01fc009003e 0x31407285ad0072 0xb8c256873d0362) (w 0x176c15085e90ba2 0x19cc39784890bca 0xfc2f3840711be 0x26004801f0202)))) (q (q (q (w 0x1c3200fc8430e11 0xfe102860d05a2 0x24941d282ad1215 0xd841c48141069e) (w 0x118c3868910815b 0xda446789430426 0x13ec26380250bae 0x87403f8990818b)) (q (w 0x10a41df8197043e 0x31e12583f70096 0x1fc403f825f0501 0x31c0e58101043e) (w 0x130419184e70496 0xfdc1b08059094e 0xabc3c983a2818f 0x136426a86630396))) (q (q (w 0x31e1d88361018e 0x18042f985570551 0x7bc27181ed07ee 0xddc1b48067018e) (w 0x17c403381d30c0a 0x9c41f140c780ce 0x10141d1823908fe 0x217c1a987f28283)) (q (w 0x13241ef832308b2 0xd8425284a70996 0x1ba42d74149880a 0x13540a080b10196) (w 0x31c0a0c1010292 0xd841b4806700b2 0xfdc1de40c78762 0xc8c12580670c0a))))) (q (q (q (q (w 0x5261b08059094e 0x18142f983f90fcd 0x17c410f81ef0c0e 0x52436783a30162) (w 0xddc1ba836900ce 0x6540a083b106c2 0x31c24f81850326 0xd841b4806700b2)) (q (w 0x25b408740c78762 0x5061fd8474821f 0x9d2087c10f09b1 0x10041d684cb01fe) (w 0x1004087c131021e 0xd8426f85fd075a 0x4c44d085fc8263 0x31c1b0800900ce))) (q (q (w 0x2403385fb0012 0x130442c897c818f 0x12ac4be4131894a 0x25b414482b308de) (w 0x4c426c84d50cc6 0xec4080813189be 0x17f20a4c36100b2 0xeb4087419180ce)) (q (w 0x1c2a087c40106c2 0x24244ae825f0882 0x5240878190832b 0xcba087c00909be) (w 0x43c2028101003e 0x31c00480670bf6 0x31e03385ec803f 0x22087c0cb1161)))) (q (q (q (w 0x9641214149818e 0x217c12383228323 0x7c0a441f9800a 0x2403380250bee) (w 0x85e1b88778803f 0x101410dc1010e05 0x240338217043b 0x30c10f401f803e)) (q (w 0x19c00f85ec842f 0x12ac30c401f8012 0xa14141824b04be 0x65404e85fc845f) (w 0x1a2a13ac5f30c02 0xace1428283049e 0x99c19687ef0501 0xacc16e82870a5a))) (q (q (w 0x16403f82cf0bfa 0x1814300805d00d6 0x14aa1a0c0670be6 0xd0408980870066) (w 0x83c1fd827506ea 0x17c430086050be6 0x19c3d7805d00d6 0xb044264275804a)) (q (w 0xb0619787090ce2 0x7c26f82750a39 0x19c30342758012 0x9d60a4800904ea) (w 0x241a0c02512cd 0x14442fd427584ea 0x7c004806704ea 0x1cc40f7845084eb))))))) (q (q (q (q (q (q (w 0xb5444a83031296 0x1dac1c989570687 0xdc4469841f0be2 0x11c402e806b00ce) (w 0xd3e26f83890a3a 0x9d21a1c3710685 0x7e004801f069e 0x19c2f6899903e9)) (q (w 0x31a13ac01f0012 0x7c13a834f8e0e 0x1e4400442758012 0xd3c00f82750a2a) (w 0x18ea00fc01f0012 0xb3c050809f02d2 0xb5c29281c90b02 0x2d4318863f0066))) (q (q (w 0x21c321806500b6 0x4c213ac0b506ea 0x4041078275032a 0x18d41b0862f00b2) (w 0x184c32185ef004a 0x432098c01f0012 0x183c01784ab004e 0x88c0ac80870d66)) (q (w 0x40420280d50396 0x18bc2f780b506c2 0x35614f8280804f 0x16409880270c25) (w 0x9400f86350012 0x4363b78642804f 0x434098c21d0c25 0x7c31780270c72)))) (q (q (q (w 0x65404e863a804f 0x18c431f820f04ea 0x17bc30980650c86 0x43600f862f0012) (w 0x434238813112f1 0x18e2013c01f004e 0x8542df810d8092 0x1243a386388263)) (q (w 0x2dc08641318262 0x190c01386130262 0x43600f85ef003e 0x101407a821d0c71) (w 0x1b7207ac0250c6a 0xb04384832b028e 0x43407a86128263 0x17ea00fc01f004e))) (q (q (w 0x2403384830436 0x1a0a013c01f080e 0x9c33981010e06 0x9e00f8407004a) (w 0x143419888d10649 0x1e141a1839281eb 0x522086c371083e 0x12fc07a4027804e)) (q (w 0x2dc49540f58662 0x18d407a86390bde 0x184a0a4c059004a 0x524321850b11ba) (w 0x7e0138009003e 0x1824013c4230bf5 0x24e1b080928293 0x19c00f86090bf6))))) (q (q (q (q (w 0x19c01285f70012 0x51c3c741958012 0x167c461810684eb 0x19c00f8608820f) (w 0x14b408342818012 0xc7c17d808b0a46 0x1d3c3a3833706de 0x41e1c483fb05c6)) (q (w 0xf3c30685f10ed6 0x17cc02e806b00b2 0xa7e03386070c0a 0xd6423183870efd) (w 0x19c14f835f06ca 0x2400f8195098e 0x65600483410502 0x2414fc0670c11))) (q (q (w 0x65600f81950b86 0x82e32588670415 0xb0623183871285 0x634306876b0415) (w 0x25bc033860505c6 0x16407a84fb0bf6 0x2442192c2c100ce 0xb0419285eb031a)) (q (w 0x13ec263806712de 0x17dc0ca80090502 0x6360048067004a 0x18ba0cac4410efd) (w 0x1641e7860d020e 0x24032805b0c62 0x191c0498639016e 0x19140128635003e)))) (q (q (q (w 0x202a083c18d0c86 0xd9422983870e9e 0x190c083834906be 0x7c32380930c72) (w 0x41e0c680250c6a 0xe1c140c36508a5 0x22d44378911070a 0xc9626384fd0bd6)) (q (w 0x18d419281070bdd 0x63400f8647004a 0xb8c1058646820f 0xa061af82808417) (w 0x190c2f780b70416 0x13ec160832512de 0x41c07a86390c8e 0x9400f818d0c6a))) (q (q (w 0x7a200fc00900b2 0x13644aa8107838a 0x242c2648309068e 0xd841d182f305da) (w 0x82e14e8894831b 0xda41c0837d1216 0x132179c5e10ba6 0x13612e8021003a)) (q (w 0x13419182fb0659 0x5a4143852d04ce 0x17842e982cf0bba 0x10c2e6804d8bca) (w 0x254144804385da 0x18404c809104f6 0x17942e7820f00e2 0x2402c85e906c2)))))) (q (q (q (q (q (w 0x2c42e480b90b5a 0x7c01285d70bb6 0x74029811c85db 0x13412e80410042) (w 0x23c1ce85cd059e 0xc241a387e30646 0xbcc00ec90b0992 0x8601285d706c2)) (q (w 0x57c0ad81bf0aa9 0x1360488097084e 0x49c0cc84a10115 0x864271817d08ee) (w 0xa1c2bf852d009a 0x174c1768021053a 0x63404a80970bc2 0x264048827b05e6))) (q (q (w 0x173c107807100c2 0x17a42f385e507f6 0x2e42d6800900b2 0x176c05882150b92) (w 0x8600f80250bae 0xd8417980430039 0x8410580250bae 0x85405c85ad031a)) (q (w 0x25405885e10ba6 0x264048827b05e6 0x83c2e4807100c2 0x17a42ed85e50b9e) (w 0x16400f80250bae 0x1242e6401d8012 0x176c00e80218ba2 0x11cc499401d803e)))) (q (q (q (w 0xb3c2ee404389c6 0x17342ab80430552 0x57c0ad826703da 0x754333852b043e) (w 0x174c02c807100c2 0x1794089820f07f6 0x742e485e90bc2 0x942eb85e706c2)) (q (w 0x7c2ed80090b9e 0x7600f85db0042 0x8ba010c0b100bd 0x101429580318062) (w 0xb4c0ae85cd0aaa 0x174c45883a30b5a 0x10e28883610bc2 0x101429582df0061))) (q (q (w 0x5742e685550e3e 0x7b402180cb0b5a 0x8410f822303de 0xd842f085d305e6) (w 0x4c2010c0250bae 0x2112018c5d306ea 0x9844b589330932 0x175c1b0802106ee)) (q (w 0x26842e64021804a 0xc401083f90bba 0x1724038806103aa 0xd840048059079e) (w 0x173c2f380250bae 0x862888471003e 0x79424381f7046d 0x242c26484d909aa))))) (q (q (q (q (w 0x15a428883a305e2 0x1242018c361019a 0x132c3f2816f08b6 0x242c21a87710096) (w 0x15a4018837d0732 0x842e880cd015a 0x7c01285d706c2 0x176c2f4801d0a22)) (q (w 0xbec195401d803e 0xe5c1a4831f0043 0xe242eb8059066e 0x17a400e85e506e2) (w 0xc600f80250012 0xc400f821d0b99 0x7600f85e9003a 0x3d42ed84070435))) (q (q (w 0x1642e680250bae 0x7c004801d0bd2 0x7c04985d6803b 0x22a018c01d004a) (w 0xa1c18f852d05f6 0xdbc1b5834906aa 0x18405e8747072a 0x29c2e885c900e2)) (q (w 0x175c2f085d300b2 0xcdc2e682e3004a 0xc42ed801d0012 0xfa018c01f0b9e) (w 0xc42f2403f8a02 0xc600e85c3003e 0xfe012803f0bad 0x1724021c0bd0725)))) (q (q (q (w 0x176c2f282e3018a 0x74004805901ea 0x7c01285d70062 0x2401f85d08013) (w 0xc4201801f003a 0x7e0b085b08013 0x137426584370499 0x2ac410403189b2)) (q (w 0x264c3cb403f83ea 0x1bec39084f6809b 0x21ac4d38527070a 0x122a029c2051182) (w 0x6c202fc43307fa 0x1d843044061895e 0xb6c20b40718bd2 0xbec24e87be8117))) (q (w 0x12a407181a4811f 0x5fc163815103ee 0x1ce4079409183c6 0x62442b87150f36) (w 0x2560f18091106e 0x124204bc1c30961 0x2661658437025a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(2,119860593524869),(3,761165517469425716),(4,15503622231),(9,66527433515093),(11,62871669684270893737582734),(13,1044931881915957381),(14,139653480349783),(15,756683909819277361),(16,14160740439),(17,9445818459158333653161),(18,712789),(19,17113546780),(24,9445818454208719323296),(30,141303418781816),(31,140754602696873),(33,436900846270685213),(36,15101075625),(37,1153051262080164028),(38,633902377326325243195998003270),(40,16711950552),(41,9445881516149716820136),(47,8892371100948692893864),(48,14161526950),(49,3837377684772436910085),(54,32039855016569794759639046),(56,139646433239093),(57,468425493705179204),(58,77077876451020516003250288),(59,207993875794555023565875363844),(62,1153042463034032300),(64,792726454291169289),(69,468429893093924934),(70,1040422781911285847),(71,66498779058369931111981092),(72,1153054008711487657),(73,140203236532437),(74,140753663172789),(75,1126024165750972603),(76,77380144857959115938832557),(77,35738221977624),(78,279806489139381418888624881668),(87,99517144924184),(99,92362533707797),(104,2150098844208105591415719610859524),(105,161631296610310),(106,468418896635412488),(107,213861857525859),(111,1315079681447600132),(112,1315106069726666756),(114,1044962119962140808),(115,77380144848956866097332399),(118,8560329707623531487365),(120,810742502202318997),(124,14351972260597132320786),(125,17614319630947836689455665590504161286),(127,1040433780048076967),(129,1153061707843117231),(131,864795044384964763),(134,172882053697388513705581881325510123913220),(135,1085491220154384529),(137,122106193763037305243082784),(138,32038895677780574146494492),(140,125356876406952),(142,12483674284),(146,21103644618587364169443817899631476742),(148,4169432579004164341805),(158,508963937866604583),(159,69825296998447),(160,544997684701659216),(164,8456503324),(165,140203907719401),(166,105015844151468),(167,123706400047128),(168,9445858998150237749424),(169,1008859097451470873),(178,2271793298505211346584496205070345),(180,508962289404715020),(182,2398360485499179835412),(183,132504104681649),(185,9445881516148374618281),(186,14905446628856040898589),(188,106115355779217),(189,53332622712849),(190,14905541226988472623148),(193,995365344221339735),(197,1148550411231920309),(200,15369674949),(202,140204511576175),(213,77379702055031054783651988),(215,140754200354985),(227,136905372737705),(228,122106193763037305243140128),(233,454899300049502253),(238,140203907670185),(248,3910998008641085620268),(250,140750441750688),(251,12953575596),(252,68916889267328125742186644),(253,140203102052543),(256,35735805788177),(259,1564844),(260,17114325164),(263,69826572378191),(267,436884902144081945),(269,8560329674632410701911),(270,8892371067959182630999),(274,436895898468458528),(275,1157531218985951398),(277,17114341536),(282,140748763676767),(284,8892344075504718569632),(285,1010193228048634083570570797104),(289,1613956),(290,1630340),(291,1728644),(292,1859716),(297,1080987616969359424),(299,11953940565911115702276),(301,126459139006569),(302,125358017388676),(305,468430991464718404),(311,12027736550504854511622),(312,1687751),(314,8744265654875053228079),(319,108307264618504),(320,995412629463138356),(323,15053020595190753755202),(325,1679492),(327,77380144817425069285744660),(328,1695876),(330,279807395833728110513388732462),(331,1794180),(332,572019281996062807),(333,1153054010456604885),(335,1143983578141630485),(336,136904701657257),(341,1085497268072390820),(342,1153040266158547149),(344,1035933475532513344),(345,144297005587169337887797071298041693143044),(349,508967238012370989),(350,468430992672694351),(351,140202632085568),(352,140204444541135),(353,127006546501801),(356,468430991934488584),(359,15504023721),(360,140754602811582),(363,14942159953224739758086),(370,131951059804241),(382,1080990369707925609),(387,13503584177088541343790),(389,14631469267),(391,76775645027646455489609894),(392,9445881510652964208821),(396,468429890140667909),(400,76775054682217325239959577),(410,124809201172684),(414,554003234286264358),(421,53332421550148),(424,125906699329705),(425,132503634845865),(427,99517144924224),(428,119860593524764),(454,9445881515601101832366),(459,572019281593335895),(461,17181958239),(469,136904567357609),(471,15436906723),(486,1148554800687349792),(493,99517480640660),(500,572019281996062790),(513,16712081639),(523,468429891953074246),(527,8523702366),(528,468430992672546863),(529,2089185),(530,382843355748802585),(535,4132561606655657517102),(536,32946918338680239438708780),(543,1080994217999302828),(554,56631627538470),(562,140754602786912),(565,1144046262788341966),(566,1080995317645164718),(567,1144046262788145326),(574,1148540514352070824),(586,5192893616968946265236065999093792),(602,69826370871355),(603,136905372795096),(614,9408852908469007302810),(615,140204578291884),(628,69825297096763),(655,11946786982),(656,508960090381066265),(657,1769950938648330244),(658,1787965337157812228),(659,121510330745000),(660,1751958533056086060),(661,1823994134176776196),(662,1842008532686258180),(663,486445941139333188),(665,3350797),(667,468430992873758767),(673,3252517),(675,89162190343223924555874370),(676,3285287),(678,1035926878462746676),(679,14352044320389790793794),(680,1783483730447679532),(681,14499618272979467206722),(682,1819512527466643500),(683,1842030525603495980),(688,3350833),(690,1040457421158785193),(692,1085491220020060320),(694,3350847),(695,123616465476733269268643844),(696,3252549),(697,3187015),(699,3252551),(700,3318087),(703,14942340130748496445506),(704,14610298737421724516418),(705,2150158273189152981948456065581074),(706,122603130593312),(707,1376388),(708,15301902436),(709,14228160596),(710,8412728728486946447528),(711,136347495440417),(712,311992929976338370547801489474),(714,12885983296),(715,17046732926),(716,33853944744784538091667493),(717,572010485097168925),(718,69825297129531),(721,16107208816),(723,1081430),(724,15436120166),(725,1081368),(731,981897982155816976),(741,77379517465928795915788313),(746,15033466976),(753,869248060772507672),(757,140203907670206),(762,1117012568181407864),(769,103915996053532),(773,1126032413363544284),(776,117110136447109),(780,1044962122311188649),(787,105561572769856),(793,787363113913812902760973451300),(800,8854932610720404930640),(805,140754602918061),(812,9445602264933595349041),(817,9445858997602831007948),(821,17282012711237326575327518455906025508),(822,1035926876180766772),(824,1787980734951604228),(825,136904701649065),(826,35736074264596),(828,136905372663977),(829,16644079736),(831,1144039658134380649),(845,21103644608692307147635894787772719113),(852,98964503003188),(858,454899300049461268),(859,2150158270771006118239079124811820),(863,77380661308246384449142808),(865,6510092321),(868,572019281996005463),(869,141303418191936),(875,4685909895568966672416),(876,46732801212441),(877,140754200297684),(879,382838957635182617),(880,247607957346947703477347958790),(881,1071984270166614182),(882,572024230469492798),(883,1026937271394050132),(884,2147688465),(885,6308945971),(886,1080956276055982112),(887,140754603049180),(888,8560320698774942154901),(889,140204444582108),(890,8486529217774857560160),(891,75566719190011379015188652),(892,495453140528439366),(893,140202498072764),(895,141295700869184),(896,140203907580092),(898,4464621033075656753200),(903,140754603049148),(904,140202833838268),(905,141303418437728),(906,103366241173637),(908,619026843325644613372061548576),(909,864796144500637868),(910,1153054011127726268),(911,262470492037476332793191841836),(914,1153042463503818926),(915,12617949332),(916,4685981958661636636759),(917,1071984270166769833),(918,66498779274588898083504276),(919,17114800360),(920,69825498669118),(921,454910295635566617),(922,69825297309758),(923,140754603065566),(925,12685058222),(927,12148048020),(928,572010484829143110),(929,53330676293656),(930,137454121795771),(931,62128917299232),(932,4362280977),(933,1143983578947231797),(934,62128917282848),(935,508960090381361177),(936,508960090515308561),(939,508967238281003105),(940,12617949348),(941,508963937866588197),(942,66528037576771),(943,8560320698775009263749),(944,53329870954521),(945,99517749108884),(946,1013428677710069956),(950,92368640614409),(951,4685981954812271927321),(952,1126032413833306332),(953,9999482905),(954,140754603065534),(955,53332555776085),(958,141303955652672),(959,140204511707358),(960,238708374114467845),(961,105007723020320),(962,468427692728123400),(963,139649251811423),(964,139654083846249),(965,954816452954169377),(970,495453140528291910),(971,495453140528324678),(972,17181450385),(974,508963937195270152),(975,7674633757517434462344),(976,572024230469492830),(977,140754200305877),(978,12617949317),(979,495453140528439334),(980,1144046262788087982),(981,16174817440),(982,140754200338601),(984,1153046313942114478),(985,8523251537251001966679),(986,12953575613),(987,1071953480082833553),(988,15503605935),(989,6912983127),(990,140200686010534),(991,544758000333760900843413717028),(992,1153058959735431356),(993,6912925778),(994,468418346409467921),(995,124806717800596),(997,1031423832416747653),(998,1153061709118161007),(999,468430992873914404),(1000,140754602664117),(1001,572019281995628561),(1002,4686017992406793510960),(1003,1148555358832672879),(1005,140750441906321),(1006,127558852354180),(1007,136904298922177),(1008,62129185644621),(1010,12953559214),(1012,125352782102624),(1013,9445795941160196800676),(1014,1153027619224289425),(1017,1085495068646285488),(1018,508963939007627272),(1019,1080994217999302821),(1020,140754602934462),(1021,9445759907413227905192),(1022,123314603042287727034376258),(1023,4169459613798752714829),(1024,144131132672245765),(1028,7674777876553801015436),(1029,999898081778991156),(1030,140204444328124),(1032,572019282063188035),(1033,544994935452770340),(1034,981897982156210240),(1035,34155991781788153232621605),(1036,1144034165945630846),(1038,1067415241476603984),(1039,9445881489759759892640),(1040,17114579137),(1041,69827176046639),(1043,17181958366),(1044,58830852235300),(1045,126452293746784),(1046,11252991316006586122306),(1047,16711950549),(1048,1153061707709137116),(1049,141304357847136),(1050,486445941273698372),(1051,12953493668),(1052,1677885447),(1053,17614157431096058850378155918396276740),(1054,141304357847104),(1055,60480052568151),(1056,3837377684776531107872),(1059,4685909891720273322016),(1061,1026940575633997924),(1063,69826370846779),(1064,136905372467264),(1065,1085495069049110703),(1066,119860593524822),(1070,17114734814),(1072,122408425186410819356295234),(1073,140204444582076),(1074,117110136283164),(1076,77380661420845722727334094),(1077,1153061708514369741),(1078,7674638264415596716172),(1081,2147688455),(1082,31435871794158843363450912),(1083,14462814868921438027822),(1084,1148515773259808937),(1086,1153058959735431388),(1088,1067410293070250052),(1089,1080989266169765993),(1091,16711876801),(1092,126455112474729),(1093,131952670613609),(1094,140754200436967),(1096,16712081637),(1097,117110136438933),(1098,262471701406067351385574752260),(1099,9445881489759894208685),(1102,508966138433806372),(1103,436899747497435168),(1105,990910679573217413),(1106,53328260309012),(1107,29139205857305),(1108,53330676228116),(1109,508960090381361181),(1110,1153061708514443439),(1112,8892344075504718184593),(1113,140203773452487),(1114,9445881521099398504670),(1115,69825498636355),(1118,32946918338680238968946732),(1119,1153061708312993982),(1120,1153061708514320574),(1122,292768064196575261),(1123,17114734767),(1124,17593863929873),(1125,382823562458898449),(1127,140204444467390),(1129,6308945987),(1130,77380144848956864553558185),(1134,140754200436905),(1135,16712081577),(1136,77380144848956864620781744),(1137,544994935452770371),(1140,1085493419378966716),(1141,140203907653852),(1142,13503584177088541343783),(1144,140203572076757),(1146,140754602672239),(1147,67),(1148,125906229469332),(1149,981901280825409620),(1150,130618134431408136),(1151,121510263562405),(1155,141295700672576),(1156,127008962560169),(1157,119860593524760),(1158,131956831363177),(1159,140754603065516),(1160,1153058958325833902),(1163,9408965508353349050450),(1164,6912925715),(1165,9223881000793783410705),(1169,2576128482901765028581510140182532),(1171,2150165702038314504837535380291612),(1172,17114710209),(1173,572019281593294880),(1175,495453140528414807),(1178,140202900865202),(1179,1153054010523426989),(1180,161631296610313),(1181,76771438557433324471173196),(1182,121502545084448),(1184,131956697145449),(1185,140204444598494),(1186,53332421533776),(1187,2292184663457042605729569818902594),(1189,69826371084375),(1193,17114710238),(1195,53332622811168),(1196,12876304794493026664514),(1197,2435177404754204606468),(1198,130857387729065),(1199,3910970977696532979718),(1200,508967238012510256),(1201,1008926177124515936),(1202,1153061709118423233),(1206,105565801316527),(1207,140754603008175),(1208,119687567288493311217205314),(1215,572024229798355023),(1217,1085497268072390852),(1218,1071984270166999246),(1220,257522661627091300586346299396),(1221,12752167078),(1223,60480119693399),(1227,51683154124870),(1229,436884902143983641),(1230,572013783833829438),(1231,69825901371479),(1235,119860593524904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715532,get4 s2715532 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715532 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25a053c7ad0c25 0xebc002811d048e 0x233c2f588c1070a 0x136448888c7098e) (w 0x21ac26388eb0c96 0x23044d34097918e 0x237404b835f10d6 0x2ac11540978422)) (q (w 0x2b610288cf0157 0x2e626382131221 0x135a011c1910045 0x12a40a840c58fee) (w 0x1fec0b7831b034e 0x22440f184bb0232 0x12a406240f590a2 0xd9418d81a7035a))) (q (q (w 0x31625d81e30ff6 0x36c068c83901a1 0x72c3f2819f0276 0x19c18c80cd0062) (w 0xc61fc86250c2e 0x4661918059051d 0x3c61e580f10645 0x1cda093c86b08c9)) (q (w 0x26622e890f0132 0x62441b871501e5 0x49c35740f383c6 0xd7c1b28962824f) (w 0x20fc2ef41318046 0x2ce05986e882a3 0x67c06d831901a1 0x714456811c81a3)))) (q (q (q (w 0x36e184837b099a 0x824485837b0ff1 0xd842f4886b0c96 0x192c06d871082bb) (w 0x1ec0fc40db86c2 0xd8443580db000a 0xdf4083834680f7 0xc243b884d9086e)) (q (w 0x1b1206dc3610992 0x12442028441107e 0x132c1a981078fe6 0x206421a82f10ee2) (w 0xd8403d86bb01b6 0x5861b0818a80f7 0x1640d180810111 0x184407e825d0646))) (q (q (w 0xa34264830909b2 0x41a040c16b06c2 0x20440c843505e2 0x197c30485e9016a) (w 0x1f40b581610d76 0x1952040c361126e 0x12442028441107e 0x1dc426583530fe6)) (q (w 0x36c40a843505e2 0x165206dc65306c2 0x13da083c0db0c22 0x58622e837f0172) (w 0x58432f416f8bd2 0xdfc38d84f682c3 0xd84388845d0c96 0x171c0338200831b))))) (q (q (q (q (w 0xe0411c80cb0c12 0xd840b0818d0c8e 0x19c20b0c36102de 0x16842a9856f067e) (w 0x93c183859f0b4a 0xee448c86f904aa 0x19f436283a904ca 0x10140c586bb0d9a)) (q (w 0x1244249842907ce 0x1f409d816b08c2 0x24dc17582b908e2 0x16d20b0c36102c2) (w 0x17c406580671192 0x17441c082390162 0x7a20b7c3610c5e 0x1dc426c81c5086e))) (q (q (w 0xd842648309068e 0x1abc01f861e8317 0x137c313418d8ca2 0x1c6c23684f6837f) (w 0x172c04441c592da 0xfc431141f980ce 0x24dc03e42058c52 0x84e18584b08417)) (q (w 0x86610888f5107d 0x209c1c383851095 0x11f210cc86b0432 0x188c45a822f870e) (w 0x86610c886b098e 0x1eea126c441107d 0x7431142558f0e 0x187c12a818f04bb)))) (q (q (q (w 0x74c4af42558432 0x17fc05b85de84cf 0x184c04a861484f7 0xd541ca409584aa) (w 0x1d02154c2db051f 0xefc1dd8273093a 0x5d4111842f023e 0x24dc03e813b0e3e)) (q (w 0xe4416a83490afe 0x2f42cd82a90726 0x18b43c385ed0b3a 0xfe423886170c4a) (w 0x86412a80950c26 0x18b204ac6210c3e 0x1822029c61500a6 0x2f42f64219904e))) (q (q (w 0x3c2139c39104ab 0x129c0f281e30322 0x10cc43e871d094a 0xe4405887aa81e3) (w 0x14c1b880f10692 0x5a029c0950c2a 0x188a09ac04f026a 0x17c163c7870f76)) (q (w 0x17e38e88eb031e 0x6443f581a30645 0x129c21986130347 0x17e02f871d10fa) (w 0x17b405e87831181 0x17c0e5862d0a4e 0xb2c387862c8597 0xdc413942cb8866)))))) (q (q (q (q (q (w 0x14c02f83490596 0xafa029c61f012a 0x17e314862d0b0a 0x2ec2d8817910d9) (w 0x18540ef87e50bda 0xabc02f80958162 0x9ce09b843f056e 0x5e402080c9009d)) (q (w 0x1d440ef87e50b62 0xabc1b886290c2a 0x9cc09b843f056e 0x10fc15782b7012a) (w 0x10544c2404f826e 0x110431487a10c46 0x1304316837109ca 0x13c37784d5094a))) (q (q (w 0x78c30a404f8966 0x13e029804e812b 0xdc431487a104b9 0x198c26384c10c5a) (w 0x14c02780950512 0x80c23488be809f 0x5e40228016812b 0x2c405d82d30b62)) (q (w 0x2543c38391071e 0x17b40ef81e50fca 0xd941a486150a4e 0x207a022c04f002f) (w 0x324404404f8162 0xe5416982e90b62 0x10fc0978139009e 0x1bec15a83490a4e)))) (q (q (q (w 0x72027c6290e1e 0x13043d086230ff6 0x1e1c316862909b2 0x13c3168183009e) (w 0x16b2027c6290c2a 0x13a097c5c90176 0x13d2022c053008a 0x18b437684c706d2)) (q (w 0x1140e5821f03d6 0x13e022825500a6 0x724239894b0afd 0x255c42386290446) (w 0xdc420f88b70726 0x1140e5804f04aa 0xe1c413404f80a6 0x4de26384d90a4e))) (q (q (w 0x1e1c09cc2550e8d 0x11da09bc629026e 0x13c09b4183828e 0x17a022c053008a) (w 0xbdc09a404f80a6 0x5c377843b012a 0x2ec2d881790082 0x18b40ef87e50bda)) (q (w 0x2c402280530c2a 0xb442934017809e 0x185431681fb0df6 0x16c200bc045002e) (w 0x24ac05880bb0fda 0x18a430a87e50bda 0x1bb2020c01700a6 0x13e00b805306e2))))) (q (q (q (q (w 0x10f423d81f70cb1 0xe5c1a484dd0852 0x18a405883fb05c6 0x10400b804500a6) (w 0x18a200bc615009e 0x2074377404180a6 0x10411a8746808b 0x5c12a80411256)) (q (w 0x10645585ec802f 0x187a027c8930355 0x2dc3a34017802e 0x18a428087870b9a) (w 0xe2400b86150a26 0x2f43a340538bda 0x1a6c400889480bf 0x166c4ab8393108e))) (q (q (w 0x185c27e862d0f0e 0x136a04ac0bd0c4a 0x266c0e5817504ea 0x28a05dc0bd0446) (w 0x2e03280890016 0x1c6202fc05f0c51 0x2ec0e5857f05c2 0x19d2051c0bd0446)) (q (w 0xcb209ac5cd018e 0x16441d802b011e 0x2c06f8675010e 0x25c438f85430376) (w 0xdac1b780bd06aa 0x294005803a811f 0x1c7c299803b8376 0x23c1ca82e10ffa)))) (q (q (q (w 0x189430b821f026a 0xdbc31485cd017a 0xb8414740a586d6 0x57c0ba80a481bf) (w 0x15fc48d80a302b6 0x18a406f861706de 0x131c02f836b017a 0x25425982150a3a)) (q (w 0x18942e68389002e 0x1dfc23186228147 0x5d40a381430f4e 0x2f431282231336) (w 0x5d401d821e814b 0x2940ad815f0e3e 0x14cc05183490a4e 0xdbc1b5857f050e))) (q (q (w 0x246c06f805f06d2 0x14744418629098e 0x12cc05e85cd012a 0x189430b8389002e) (w 0x17b402982150c42 0x28e4ac835a80bf 0x296222826b0df1 0x1b5a09ac41f0d99)) (q (w 0x6544a3413786e2 0xdac1a68390828f 0x5d421881828357 0x2542e6418383ae) (w 0x14c1c480170c52 0xcbc015883a83af 0x6ec0058675010e 0x57c0ba871f042e))))))) (q (q (q (q (q (q (w 0x17342bf80bb02b6 0x234c06f81ab0c4a 0xe4c16c83910692 0x185c26381468017) (w 0xec10b40bb81be 0x56c0af81750e3e 0x37c2a785310afe 0x88c0c1899a8077)) (q (w 0x15fc05d838b0076 0x37c30b86250b9a 0xdbc1b484c71236 0x11c428e84c70016) (w 0x5c25981ab03ae 0x85402f83b10712 0x14c12a85ed00a6 0x249c13b89968017))) (q (q (w 0x4dc1c8839312ae 0x173404a85ec8077 0x222c1c4801700a6 0x144c46a400b8016) (w 0x106c41f86bc802f 0x106420d864080a7 0x154c0a2887680bf 0x14e029883f08aa)) (q (w 0x1f041a481cb0929 0x131c47584fd012b 0x3c12b40bb8866 0x2172007c28304fa) (w 0x151c49c414786d2 0xea422382831082 0xb8c132883f08aa 0x3c2b889708307)))) (q (q (q (w 0x3e1ca827d0546 0x6ee132841700a5 0x75e23a82a70145 0x25c41c98279065d) (w 0x3402d85250552 0x75e0eb83948407 0xfa048c5130121 0x174401fc00b0a02)) (q (w 0x9563dd85de846b 0x17442f1818f003a 0x18442d5401d846a 0x7400585cf046b) (w 0x63c0048254803b 0xebc010893484ab 0x79c43c873a8043 0x8240d842578312))) (q (q (w 0x84071810104bb 0x2c12b83510eb2 0x8742ef40218312 0x17a400585e50f76) (w 0x87612a85cf0042 0x1b242ef81010119 0x173c01085e9043a 0x3a010c00b04aa)) (q (w 0x60e17182650306 0x87624e832707a5 0x9400481830bbd 0x13f42f285e10ba6) (w 0xdc42f48369104e 0x1d0c00582350042 0x8ac2f8401d803a 0xfe01f86548043))))) (q (q (q (q (w 0x19bc35e869b010d 0x1b1400e839312ae 0x8ae3dd8009007e 0x91a12ac7470d81) (w 0xe142588273800a 0xb4422f811d0386 0x85c0f587f909e6 0x23ac32581cb075e)) (q (w 0x2427e886b0e02 0x1da0e1c4c7003a 0x340158203060a 0x21c041832b065e) (w 0x374031407791a6 0x70c12a40638f02 0x1eec11583910692 0x17408641c38012))) (q (q (w 0x234c34d80890f02 0x1b143b789570726 0x1eec35e863d0386 0x436004801d0456) (w 0x28a0e1c83d0735 0x80e1b5836f114e 0xdbc1ca81d701be 0x1742b7422b86d6)) (q (w 0x8aa12ac08300d6 0x87412a836b0ffa 0x9d641086568457 0x8ac11e824107a5) (w 0x70c4a9844104ea 0x1c400e8369004a 0x4341b883691016 0x18140a3810c80e3)))) (q (q (q (w 0x434012820306aa 0x23b41eb4147803a 0x95424e8327043a 0x70e2a982870b3e) (w 0xdc40a3839505b6 0x74086836b06de 0x80e42e86c6828f 0x80c0a3885d0ced)) (q (w 0x3a0a3c10d06d2 0xdbc1b882650376 0x1b34004802506d6 0xb6c08683710cfa) (w 0x51c366867d0386 0x4341b5836f06e2 0x940868183003a 0x106c20e892e801f))) (q (q (w 0x131c3eb400f801e 0x90433e821107a6 0x23c10b4147847a 0x56c2bf894702ea) (w 0x1c141a480df02be 0xdac1b7839503ae 0x13f4220864305c6 0x84441384c709f2)) (q (w 0x51c00786470c7e 0xda400e802500e2 0x66a007c10d06e2 0x37c0af815b0d6e) (w 0x75c23c81d500ce 0x13f422086c105c6 0x209c263803f09f2 0x18f433786c50422)))))) (q (q (q (q (q (w 0xdbc1b5800f0d7a 0x24086836906e2 0x1da007c01d004a 0x18442cb403f826a) (w 0x364125872c80e3 0x136c21488130772 0x1dcc39340778752 0x9401f808f84ae)) (q (w 0x2c007818f003a 0xdc40478596807f 0x740058611007e 0x2c4010400f801e) (w 0x3c05b80c30043 0x1eac302403f803a 0x2dc06185f10162 0x1822047c01d001e))) (q (q (w 0x2dc01f808f0d92 0x182201fc01d001e 0x9ea010c3710042 0x30c0048021007e) (w 0x8600e800f016e 0x8430188650e4d 0x7400780c3016e 0x7600485de801f)) (q (w 0x131c219809511d5 0xfe486800e8043 0xf12047c25b001d 0xb340c880050492) (w 0x5c246829b055a 0xac4219817f0a26 0x23c1f384b3066e 0x256007800b0712)))) (q (q (q (w 0xf9c00486110fb9 0x2c04a80df801e 0x4360338674812b 0x1b1209ac6110b11) (w 0xdc401d414787e6 0x26405e83588077 0x1c3c05d886b0536 0x18ca04cc43309fa)) (q (w 0x15b4247811f0882 0xb4c0ac813f02fa 0x88c10f82870afe 0x6ac09b839312ae) (w 0x107c45b80bd03aa 0x22dc01d40bb86e2 0x177a01dc371083e 0x2ec01d80c307e6))) (q (q (w 0x153419b8099028e 0xf9c1c484b3004a 0x23c2198095001e 0xd4c07e810a8077) (w 0x3ac1a881e10e76 0xf9c005808f0076 0x86c33f403b801e 0xec0ee800f07ce)) (q (w 0x2c01d82cf0016 0x2e00580df007e 0x3c430a400f8c3e 0x36425387be8077) (w 0xfe1d481ad00ee 0xec31080310bd9 0x14441b086150c26 0x1852018c00f0b9a))))) (q (q (q (q (w 0xd84288893701e6 0xd8401d800f0062 0x342018c00f0a22 0x189430b81cb018e) (w 0x20fc22a81450c26 0x12a428f403b8c42 0xec02584d9086e 0x1734310845501ee)) (q (w 0x3c28883610c46 0x64408c403b9112 0x182c25385110c26 0xee007803b06c2) (w 0x1edc16987c50b61 0x16401f404b8926 0x88c2d881cb0402 0x3dc025815902e2))) (q (q (w 0x20fc22a80b50882 0x18842f6820b04ca 0xc41b086230b9a 0x2224007803b0a22) (w 0x68a018c4b30826 0x10cc474860b094e 0x14441b0803b0062 0x110c3cb4031801e)) (q (w 0x99431484230c5a 0xc6018888b001e 0x188a01dc2d702e9 0x2c2ed40318062) (w 0x1b2c0b780da807f 0xa6432f404b8016 0x23e221815080ef 0x256018814f007d)))) (q (q (q (w 0x7644af803303f1 0x19a403380d103a2 0x24bc22a81450d4e 0x17ec04886390752) (w 0xc437a86a30ca2 0x24600586cb012a 0x24404ac0490061 0x11c10681568133)) (q (w 0x12c105816b020e 0x20fc22a844101ee 0xd8400586cb0062 0x11e04c86530122) (w 0xfa4025c9070319 0x2c35186ab04ca 0x20fc27187ba8123 0x24602480908133))) (q (q (w 0x128c2a281870a45 0x2ee21084e101a6 0x24602380910061 0x196c03b800b037d) (w 0x11e02380910ca6 0x1de288816102b9 0x20628881610101 0xe0c33182890389)) (q (w 0x131c27f87110c96 0x11040a8409186c2 0x346288818a818f 0x15a41d182f11215) (w 0x26c10f40db8a22 0x63c06880db0162 0x26741b48361042a 0x177411a85cf0132)))))))) (q (q (q (q (q (q (q (w 0x11c10a803100ee 0x31c4874077807e 0x17742f484ff0c96 0x1f5204dc03f06c2) (w 0x9b44af829502be 0xfa405287a71296 0x31e0f781ed0886 0x26c2ee808f0bc9)) (q (w 0x1c4c093407780ee 0x126c133408f8016 0x1e9c37c84e504da 0xcba04dc1ef03da) (w 0x1ac35a40db87a2 0x87413680bb12be 0xea427187a70df2 0x175206fc1ef03da))) (q (q (w 0xbec3e140f18c22 0x12cc19b85d51146 0x41e05a88c481e7 0x41c190800b01e5) (w 0x137c04c80f10c72 0x23e00586a3011e 0x14440b0818f00f5 0x85400580810d52)) (q (w 0xc40238077011e 0xc140e9892280f7 0xf5c136832b0dd6 0xea420f809b01b6) (w 0x26e271883e8103 0x4031806b0249 0x26c20f80018102 0x20a040c8f70752)))) (q (q (q (w 0x14dc0e6866b032e 0x26e1d48221043e 0xe8c17880d10b6d 0x2c405f88b10472) (w 0xda41bb83750136 0x14441b082150e6a 0x20647b8081031e 0xda408787490b65)) (q (w 0x364335409b933a 0x87c0e581cf0eb2 0x1d242d780b50442 0x11341b48375021e) (w 0x26c41f899d089e 0x2641d4836111ee 0x11c047807b0102 0x1e5a040c03100ee))) (q (q (w 0x23e13287bb09c6 0x18ec04781070bf9 0xc403d8081026a 0x1ee12d804700ee) (w 0x256a040c305122d 0x23e3d386f904da 0xc0c0de81b90945 0x14942b5858103e6)) (q (w 0x9b419740038006 0x258c14e80028133 0x13b41c383850102 0x1abc0f586a70cd2) (w 0x206182832a8007 0x19a40018195011d 0xe1d484210d5e 0x18e031806b01f5))))) (q (q (q (q (w 0x29404c80810006 0x19a435383a90842 0x61c02e816c8007 0x1ac031808e80d7) (w 0xea421086f904da 0x13e41b4800280d7 0x19a403584410eea 0x7ac35784c70d4e)) (q (w 0x20607886388007 0x2622001c00b0006 0x17ea047c2651232 0xc040800b020e) (w 0x1f32001c00b0d56 0x1b1c369806b1066 0x854048406b83d6 0x63c03d80470123))) (q (q (w 0x2fe1d4808e8137 0xcb418187e11275 0x266005826d0132 0x1b3404c8063017d) (w 0xea421080a50136 0x11c03d82fd0006 0x1aa031c0770062 0x2c03186d3098e)) (q (w 0x11c03b807b05fa 0x238c21488f080c7 0x95c354406b8cfa 0x26600583610e22) (w 0x264038c0710c8d 0xc4001806b00c6 0x11c03b807b05fa 0x41c048860880c7)))) (q (q (q (w 0xbf40188003031e 0x18c023807700f6 0x87c05a814880d7 0x1c41b087110396) (w 0x2c001806300d6 0xbf402380770062 0x2c3f4400380f6 0x37c00040038006)) (q (w 0x2ea000c3a90d8e 0x107c13680dd064e 0x31c1f487a71052 0x61d480010886) (w 0x1812031c8110ced 0xa640318001020e 0x190c30885a28003 0x6000829900d7))) (q (q (w 0xc000810d0bf9 0x11c03b807b05fa 0x9b43cb40718062 0x1c409a863a8123) (w 0x1ec17e80030002 0x6018804700ee 0x12a001c3610045 0x1afc27a40238016)) (q (w 0x131c47884ff0876 0x17a4478843d0412 0xa023c001007e 0x110c4c740038a22) (w 0xfc00185e50097 0xfcc02380010062 0x5c4708130807f 0x102c21986cb02fe)))))) (q (q (q (q (q (w 0x12c01140178ca2 0x5e00580170d56 0x2c011c10d0bf5 0xfcc0058081002e) (w 0x2c0248626802f 0xd41414047802e 0x15142a9852305ba 0x1074273814301a6)) (q (w 0x252c49783d9092e 0x94c221820f0122 0x99448c804700c6 0x401f80170006) (w 0x5c001890d0062 0x11e0188001007e 0x20c421d837f00e9 0xd8436988f109fe))) (q (q (w 0xa0c2a4893880e3 0x16441bc82dd0b26 0x1f0c24e830307ae 0x52203ac2650f76) (w 0xfc023810d0016 0x434025860480ef 0x400b800300ee 0x11e01f80470062)) (q (w 0x106c223844500e9 0x9943e18797047e 0x5c001800b00e2 0x1c4025806a80e3) (w 0x400b8003008e 0xc486803f0062 0xc4000803f002e 0x1a92001c5df0003)))) (q (q (q (w 0x5e000800b012a 0xfe00580011055 0x5c32a810d0bfd 0x1e7a023c0010006) (w 0x170401782f50196 0x17fc05a80b3010e 0x1ae1b085110416 0x1604050809f02d1)) (q (w 0x14ac29283750392 0x3402d8033013a 0x3605a8675010e 0x1ac360820f0bfe) (w 0x18f435886bd0cde 0x5c32a803f008e 0x2c00086a50062 0x16447c403f8006))) (q (q (w 0x11c31e85ff0cea 0xc01f80170caa 0x24001c0010062 0x2c078800e802f) (w 0x6243dc400b802e 0xd8400185110416 0x1852007c00b002e 0x2c00b83610b1a)) (q (w 0xfe049862c8063 0x11e31684ff0621 0x18a4107800d0bd9 0xa006c6250c42) (w 0x1734006800b007e 0x3630b8031001e 0x3e0068357002d 0x3400b82c30005))))) (q (q (q (q (w 0x5c00780790b2a 0x340578016801f 0xc403c85aa8063 0x81c4c54031802e) (w 0x1c9c0f381e101fe 0x3600680170006 0x3402c867510c9 0x3600780170062)) (q (w 0x185428a81e3009d 0x34005801706c2 0xc612c83ca801f 0xeb41fe843301cd) (w 0x19d443982d6807f 0x11c31480b50392 0x189430b85cd0bda 0xc0068361007e))) (q (q (w 0x3c00b873b0396 0x3bc018400b8016 0xeb400584d10b0e 0x2e001800d002e) (w 0x2c0d680ef0b0d 0x5c449800d002e 0x3b412185648017 0x3400580170802)) (q (w 0x1b2432d40038006 0x36001862a8017 0x2e1b8800b0ca9 0x1e1c31486c90c59) (w 0x1042007c61f0c46 0x5e006872f012e 0x5e00b82c70c3d 0x3a018c0030079)))) (q (q (q (w 0xc018862b09f6 0x20bc315400f802e 0x20bc2f340178006 0x3e00b800e8063) (w 0x5e006850b111a 0x1f201ec2c10a4d 0x18b401e864b12de 0xf6007800d0012)) (q (w 0xdc400b81390c51 0x10a01ec61f007a 0x17b431482e30f0e 0xf400b861f09f6) (w 0x1df40064017801a 0x31430a403d802e 0x3401e80170012 0x3d4004403d801e))) (q (q (w 0x3400b803d0a16 0x18ac007c82f001e 0xb8c02f40178006 0x1e43e5403d8d8e) (w 0x10e1f88756807f 0xf04099814b087d 0x1f443ac8863101a 0x116413840478972)) (q (w 0xa4c14d82f8809f 0x1ae347805f851a 0x1ac038c0250d3d 0xd741d080cb073e) (w 0x9441f6883480d7 0x12da03bc69500eb 0xa3414982f9090a 0x1ac264835d09aa))))))) (q (q (q (q (q (q (w 0xd741d080cb073e 0xa0c13082b280d7 0x1b9c044805b00ca 0xbe430580370d0a) (w 0x17dc2eb85b90cc2 0xa4c01280030d12 0xd74264828d0672 0x17c340406585a6)) (q (w 0x2c4065806b00ca 0x17e1ae839f0742 0x16ec2fc88cb0bb1 0x17c058806b00ca) (w 0xd741cf83a10196 0x1934001864e80bf 0x126024861c80cb 0x1ae31a80250c6d))) (q (q (w 0x1ee01280030c35 0x1f600180250b15 0x18aa040c07b0c39 0x7d430d409183ea) (w 0x145404880510662 0x1460248025019a 0x12402881f500f5 0x1872028c515019a)) (q (w 0x10a4297407b804a 0x10940e584dd062a 0x1ee03d861a8123 0x24e42a802511f5) (w 0x2561b9844909d5 0x1d7a04bc7b50fb5 0xf5a04cc0ef0f8e 0xa604380290056)))) (q (q (q (w 0x19404dc0130c9d 0x27e17087fe813b 0x1b22050c4070c35 0x28425e40a586e2) (w 0x8441c1804c8143 0x1a1413283ed0a06 0x1a1c0d7861a809b 0x1a1a026c503009a)) (q (w 0x13ec36d40a18142 0x19e430d404d809a 0x29434683890666 0xccc050804d0d22) (w 0xa6434640a18712 0x1a143438683038e 0x186c050804d0d22 0x39401c858a809b))) (q (q (w 0x19340d887490b72 0x6bc150851b095a 0x175c02684070202 0x13630d80a10d06) (w 0x28601280030d05 0x2be31b800300d5 0xaaa059c4fb0719 0xcec19440bb8866)) (q (w 0xa8c03940bf8606 0x31615e826280e7 0x4a03ec07d0cf5 0x101c3ee40c787f6) (w 0x212c2b28586819b 0xa5c1f883f70b52 0x34614582910486 0x92405289350b2d))))) (q (q (q (q (w 0x215412380cd0b52 0x62414b828b0522 0x3344178962819b 0xa4442a80070b16) (w 0x3440c782970516 0x9442a40cd8b0e 0x34614b828b0522 0x34e4b183310ec9)) (q (w 0x13ec43483690f75 0x11c40528597098e 0x215406680090b52 0x34c14b828b0522) (w 0xa2c1488243052e 0x1f4068858b048e 0xa5c148828b10aa 0xea4210887480fb))) (q (q (w 0xd4019808e819b 0x191c0748596811f 0x23c16440d18c5a 0x1abc35083a905c6) (w 0x1b1435d83e70da6 0x1eb425c88dd0f46 0x1bfc2f4867d035e 0x67a069c6d50c5a)) (q (w 0x17a406c829f0e96 0x34634880d101a6 0x34434880030d41 0xbac28b839e81a3) (w 0x24336832e81a7 0x36631b88cf06d2 0xa041c3824d1285 0x13ec004863d0172)))) (q (q (q (w 0x29c06c863b0c6e 0x18f2053c06b09f6 0x2e632180a50012 0x36605386471122) (w 0x36400788df0171 0x18dc03580a70c8e 0x18e4417806a801f 0x47c44e400f801e)) (q (w 0x8da035c42d0faa 0x3c32240a78192 0xd40198524801f 0xb6016895e8173) (w 0x9f4142802b04dd 0x3e057800e81b3 0x15619f80550b05 0x1cda057c0c10dd1))) (q (q (w 0x131c27a891102aa 0x3760aa846e81b7 0x37e0e0812d0299 0x19c2fc40e78212) (w 0xf3c02940ed8bb2 0x3c6001866080a7 0x3ce07786f10f95 0xeb407987dd0b0d)) (q (w 0x1d7c12140f38312 0x24242c340f58792 0xeb402780f501de 0x3bc07a404f81e6) (w 0x3cc1d683dd048a 0x1f603e85a281f7 0x3cc1d680f501de 0x186a027c0fb009e)))))) (q (q (q (q (q (w 0x1872077c04f0802 0xffc31540f38026 0x10041f380f30802 0x32077c0ef009e) (w 0x3bc027840107fe 0x3602784010c3a 0x1762027c0b50bf1 0xf12077c5d7004a)) (q (w 0x1c434740f38322 0x3d603388fc80e3 0x10cc4c188ff0175 0x61e780008177) (w 0x11a04cc0790131 0xfc4394404789f6 0xa61f5802881f7 0x1f2048c06f0121))) (q (q (w 0x146425c4005800a 0x41e012868481ff 0xb6c11241098d2a 0x43e08f83ba8217) (w 0x46632680250c9d 0x47e01280030d0d 0x1b2000c0010bed 0xc5c18982ff0602)) (q (w 0x4960f2889680db 0x154c05c80d50505 0x356183859f0b42 0x1d12093c3f10505) (w 0xe4a08ec11d099e 0x78c007412d85aa 0x4ce1fc86948263 0x4d61bd837f10a9)))) (q (q (q (w 0x29a083c003020d 0x9434640a782f2 0x1a4209cc003026f 0x17da0a1c6a1004a) (w 0x1a5a0a3c5f9004a 0x2843494149823e 0x53608386948297 0x53e0cd805d0dc1)) (q (w 0x2430e83ad0541 0x24349400d801a 0x56e012869282a3 0x5760d884ad0541) (w 0x101c25c810109de 0x576080815c82bf 0x1a5434e83f712c1 0x1bda0b0c1510012))) (q (q (w 0xf6c0d2831b0256 0x19cc0ac833302c2 0xa2422084bd01be 0x186425684a501ba) (w 0x57c0ae81550f52 0x1f7206ec407001a 0x101c08080dd0036 0x37e4cd85d881bb)) (q (w 0x194c2da83f70f39 0x2406f412b8cb6 0x1d8c095867302a2 0x91401780190072) (w 0x56411380e5040e 0x97c0f584b90202 0x91201cc40702ba 0x101c08080390036))))) (q (q (q (q (w 0x40406e872b0dc6 0x44a00dc407001a 0xcc43ef403990c2 0x37e00d807a81bb) (w 0x37c072c0170c39 0x492006c01b001a 0x134340401b83fe 0x36201800c809b)) (q (w 0x1a0a004c18f0011 0x69c00740df82b6 0xe4c19d80a2824b 0x13641a280048257) (w 0x54626384fb101a 0x5561af83650009 0x39202fc50d00bd 0x1882072c07b0762))) (q (q (w 0x186a072c0e51122 0x37630e802501ba 0x18720adc82308f1 0x188c06e861f014a) (w 0x5760728629001a 0xb4422081550089 0x131c00b81fb09e6 0x8140ae862d0a0a)) (q (w 0x187c171861d001a 0x186c072862901ba 0x3a022c61d004a 0x4fc23c40dd8e2a) (w 0xdbc09640e58896 0x4fe3d2800e825b 0x1a220adc44b02b5 0x38c007415d8006)))) (q (q (q (w 0x57e0d2800e81c7 0x3a0b0c1a9001d 0x1e40074169835a 0x3a6074800e80f3) (w 0x7a20b6c189001d 0x684007416f831e 0x3ae075800e82e3 0x3a0bac1e7001d)) (q (w 0x1cfc00741798eb2 0x60e39d800e82fb 0x3a0c4c837001d 0x63c4b6418b91f2) (w 0x6461a8800e831b 0x3a00ec18f0039 0x11c00740998132 0x3e01f800e808f))) (q (q (w 0xfe347800d0d0d 0x16ec07ac03701e9 0x6560288692831f 0x192087c123021d) (w 0x6a091c0a100a2 0x124327401b8a02 0x6860c18178832f 0x14240ff81730c39)) (q (w 0x3ca0b9c69d0c9e 0x9ca079c3350866 0x82427941a38612 0x9ac3ca8328834b) (w 0xc720d3c36f088a 0x1db40d1826504fe 0x32c16982f10b9a 0x188c06983a1073e))))))))) (q (q (q (q (q (q (q (q (w 0x145c198861d001a 0x18b2069c0810c56 0x269c3e982cd1286 0x32c156801f0b62) (w 0x34c1d0839f0c52 0x188c286836100be 0xcc40228615001a 0x18a200fc0810c56)) (q (w 0xd24293845d0082 0x185427d894301b6 0x18ac00f861f008a 0x224431440418102) (w 0x188c00b80a5008b 0x204315861d001a 0x7c30f80410c5a 0x7c1b2822e803f))) (q (q (w 0x294417861e8083 0x34311861d0c5a 0x8ba02fc0810c56 0x17c02086f30876) (w 0x5c00f80810c56 0x20431580450c3a 0x50200fc61d002e 0x15d406c404185c6)) (q (w 0x56c09e833c808b 0x7c03d405f8886 0x1162a98044803f 0xd7403682b90009) (w 0x7a002c34906c6 0xc4077406d82ce 0xe340c684d88063 0x39c0d8407b898e)))) (q (q (q (w 0x32e0c5801e8103 0x7a069c00301dd 0x2942f240db91be 0x4f6205801e81cf) (w 0x7a0a0c191003d 0x22cc1f041018202 0x942dd416787be 0x8540b7418b8b72)) (q (w 0x5bc056864e82df 0x34059811b022e 0xb4406d88cf02a2 0x2ce023821109f6) (w 0x20bc34985210bf1 0xd2406d869d0bb2 0x221c3a7864e822f 0x1a4c06d869d0666))) (q (q (w 0x46e08b83490bb2 0x1eb41d7816d0425 0x3408b811b06ba 0x1eb403b4117803e) (w 0x7c340800d0d2e 0x20bc021869280ef 0x45c26a842900ee 0x1a7405986a10886)) (q (w 0x10e006869701b6 0x1a7405986e50d41 0x7ac006869701b6 0x682021c0430982) (w 0x5b40d880fd020a 0x10e00f80430972 0x1de06d813f00f9 0x202059c0e90b4d))))) (q (q (q (q (w 0x5c407e807d0032 0x1dc0c180b302fa 0x22a200cc01f01b6 0x642fc85d900ce) (w 0x16ec0fb80a680ef 0x77c0f2850f01ea 0x1dc32785f90032 0x1ccc34040778bb2)) (q (w 0x14343d6882f0d2a 0x7c2ec80770d26 0x17e203bc1cb0032 0x642ec87db031e) (w 0x176203bc50f00ee 0x30c07680818106 0x176403b864f0032 0xcc34c8004814f))) (q (q (w 0xcc4340806f0112 0x29c349850d0976 0x24406d85d90032 0xcc4340825107e2) (w 0x14343d686950976 0x64053801f0d26 0x1a7400686970bb2 0x1dc327804f01b6)) (q (w 0x257400f40058bb2 0x13e202801e8033 0x7a03bc0e9003d 0x103400f409181c6) (w 0x2ce075801e814f 0x4a01fc0a5007d 0x6cc42740e387de 0xd1415a885481d3)))) (q (q (q (w 0x1b0c21185da81d7 0x30c05a8026820b 0x54c2ed4027820a 0x34c2ec41058d86) (w 0x17e40018146822f 0x2440bc411b816a 0x45e08d8116827f 0xc608b80310209)) (q (w 0x1c1d583310bed 0x18141f483f10bfa 0x17e400f81c704ca 0x2d4304800d0bfe) (w 0x41408b858f0062 0xc0a14007804e 0xc603788a8804f 0x1f205ac40f003d))) (q (q (w 0x1024079410591be 0xc2fa8105002e 0x1f41458291052e 0xa2c14b80930b4e) (w 0x9407840178522 0x3c6012815c8127 0x152000c0250001 0xea40144055847e)) (q (w 0x3ce0bb801e8053 0x7a082c17f003d 0x60400f41178802 0x50e0b5801e8237) (w 0x7a07ec0fd003d 0x1a4452401f8222 0x35620d80d480d3 0xf82088c105003d)))))) (q (q (q (q (q (w 0x4043de41518202 0x546138815082a7 0x47a0aec0030bad 0x404046411f8012) (w 0xae0158084811b 0x7e080804f003d 0x5f20b5c0770ba9 0x37c0b585d500f2)) (q (w 0x37c01185da81bf 0x37e04881f68047 0x1d43e780c50b31 0x13c42940758752) (w 0xe9c440848c818b 0x13c22d80c50286 0x50e028864c818b 0x5ae17884390921))) (q (q (w 0x4c411880df02f1 0xc434040df820a 0xdac03980a28063 0x1d1c3a788a704ca) (w 0x9409c8093034e 0x52401e80c30062 0x24340a5809d01de 0x1ce0ba813e8063)) (q (w 0x3f40c180dd002d 0x5b403982090362 0x26c32640318062 0x27609081288137) (w 0x8203ac34b00e9 0x1d2010c4fd027a 0x84085814d04a2 0x176434b86650186)))) (q (q (q (w 0x1d6009803108e2 0x1d401283f30d2d 0x14c05f889e80eb 0x4b408383a91082) (w 0x99423884df0042 0x1a04330878b07e6 0x8603a86870062 0x8432a83f30135)) (q (w 0xfcc00986928043 0x108c01086830d4a 0x1e6407a818a8043 0x842ec8501028e) (w 0x5ca018c90d0026 0x8540188471004a 0x1d842fb40318042 0x14401886830bae))) (q (q (w 0x110449440318042 0x50407b86950f4e 0x4c0b681310f7a 0xc448680130d2e) (w 0x142406f40538042 0x14e010803100a6 0x50407b84550d09 0x1a040b681310f7a)) (q (w 0x8401880530d0e 0x196c1fd809a8043 0xeb408b81668063 0x4c2ec40538202) (w 0x1d3a029c0531282 0x1d6012869d0eee 0x1d434980c70d55 0x108c010803100a6))))) (q (q (q (q (w 0x14e05d88ea8063 0xbbc07587b11309 0x16ec08d8493091a 0x9441fc80c502f6) (w 0x1cdc02983690d2a 0x9434984fd0bd6 0xc4010804f08ae 0x3cc0b540538232)) (q (w 0x129427881a5026a 0x13c22b810107be 0xc402980250a0e 0x6c08e40318042) (w 0x54c0818061095a 0x8428081ff0202 0xfec2f2401b8062 0x404039825c8063))) (q (q (w 0x24340405382da 0x84029801b0042 0x8601b81648037 0xe52029c8a70c09) (w 0x21843a340618256 0x26e05384b880eb 0xc3c1ef846702a1 0x28e1d681170202)) (q (w 0x14435687610c0d 0x179c086865d0bce 0x8a439240bb8c0e 0x1f9205fc22d00da) (w 0x1b6119823700da 0x18142ff80a50c11 0x171c05285bc818b 0x31e2dd85c50b82)))) (q (q (q (w 0x11ac25482890cc5 0x2a407e81570362 0x7f405f82310fca 0x2c4006809b127a) (w 0x2a617280bb0a1e 0xdc1738265024d 0x176c35586a50d26 0x3406380cf0152)) (q (w 0x39c2ef40a98176 0x2e006800b021a 0x17a405fc10d0cbd 0x3406280c90016) (w 0x2e05d80050152 0x324063c0230ca1 0x1b2005c0a90016 0x12054c50f03fa))) (q (q (w 0x196a064c0bb1256 0x3242f2810d0152 0x39c13d40c98176 0x31400580c9016e) (w 0x32605d800d000a 0x3242f480a9017d 0x14005800d018a 0x2a405d40bf8176)) (q (w 0x25c03640a9818e 0x2c05f80a880db 0x1ec16881548017 0xb8c1e640978422) (w 0x2592054c00b0176 0x1ea055c4fb0156 0x25a03dc38702aa 0x34054868d015a))))))) (q (q (q (q (q (q (w 0x14012800b09f6 0x1b42e840978176 0x2c405b80bd025e 0x2c05d84fb012e) (w 0x864108807a80db 0x51c27d84df015a 0x2c03680bb001a 0x131c05580ba80db)) (q (w 0x2c03680230ca2 0x1b600280ba8017 0x26c026c82f0099 0x1b405d80250a1a) (w 0x2d425c400b8016 0x142c05d800b00db 0xf5a005c0bb0016 0xaa403a407b828a))) (q (q (w 0x61c05c808480eb 0x216005875d0336 0x1fd406081630475 0x21402e80b90f0a) (w 0x156439880950afe 0x15542ab852903e2 0x216005875d0aa2 0xedc057816308f5)) (q (w 0x15d42ad82e301b2 0x47c00540958a46 0x1d7404a814e812f 0x66c02e81990022) (w 0x251407c409b8016 0x3842a080d70946 0x58c4a2882c8153 0xedc1da847b0946)))) (q (q (q (w 0xcc3fa80af049e 0x174054875d0136 0x1b7c0cc819b0022 0xb8c04284c5030a) (w 0xdcc272409b8016 0x25c04d40a98892 0x26e04284c50152 0x14b40a7809f050d)) (q (w 0x66c02e81990022 0x1fd41db88bc8023 0x126c0cc80110066 0x56c020836d06e6) (w 0x1d7404d844b01ca 0x17f204dc2e30016 0x1a5200cc5ff0032 0x62051c6970146))) (q (q (w 0x10b41dd401980ce 0x6640cf849f0032 0x26c15d84410eb6 0x2dc03a409b85c6) (w 0x1d63ae8555022a 0x5601a80150fe9 0x9bc0b185610af5 0x184215808b08f6)) (q (w 0x2c3ae86d91192 0xd6224844b05c6 0x15dc0b1881701b1 0x1f842bf85810abe) (w 0x25401a80c100ae 0x112422582e30eba 0xd6005819d002a 0xae019802b0505))))) (q (q (q (q (w 0x6dc39880350145 0x1d40d981d1036a 0xac04d809d012e 0xae225800b05c6) (w 0xa942a0857301b1 0x11201ac43101c2 0x5401a809f076e 0xdb41b9849b033a)) (q (w 0x25c03a80e502b6 0x104171809d0eba 0x26c015800b01d2 0x11ec2ae8162802b) (w 0x1e1415380370172 0xb8c3ae874d00c2 0x58c1d9847a8057 0x15fc02a855f0946))) (q (q (w 0x30400c87f5049e 0x13a4398802b00fe 0x25c03a84c50366 0x2c171809d0eba) (w 0x64c02e806700de 0x112c220809b002a 0xa9406c40198892 0x159c1b988610ae6)) (q (w 0x1d40ed80e50ac6 0xb8c04e875d012e 0x6402080e90016 0x2c04d801500ce) (w 0x5404b869c802b 0x560058789007a 0xdcc2bc82a301b1 0x1d1c08980198072)))) (q (q (q (w 0x1d74171874f0ede 0xf402980c30016 0xfec029402b8186 0x2c00a80c30056) (w 0x1b1400486a0802b 0xcc1414009802a 0xdb4008401584d2 0x13140c287a112fe)) (q (w 0x110c15d805f010a 0x2c1f982e3002a 0x4407480748023 0xb8c221805f0576) (w 0x1a72008c00b07e6 0x18c01e8011133e 0xe2008c00b07e6 0x1d3c3a38041054e))) (q (q (w 0x1814061800b0886 0x18c00880c3114e 0x4600583f3007a 0x4400580270d41) (w 0x52c00540098012 0x1762004c0090023 0x176c2e881fd0f66 0x5600481010bd2)) (q (w 0x44c1ca83710031 0x5436182e30e8e 0x17842f285d30bbe 0x242f480310bb6) (w 0x2942ec40158016 0x17942ed85e9002a 0x4342fc40098012 0x17e200cc64f002b)))))) (q (q (q (q (q (w 0x6c453802b8006 0xaa018c00b0012 0x2400d8031016e 0x1762008c0110016) (w 0x6c186801102ba 0x62004c00b0012 0x6600480118092 0xb61e9802d07a9)) (q (w 0x12c005811f0031 0x2c1fd8019004e 0x2c001801a804f 0x181200cc019004e) (w 0x24028865b021a 0x662ec80098032 0x572013c009003a 0x2401385e501c6))) (q (q (w 0xaa004c0190016 0x3b40444019821a 0x4443d5802f0162 0x13c00580190c9e) (w 0x193a00cc1010012 0x20c05880c30f56 0x52400c868100de 0x4400580090d26)) (q (w 0x16ea008c00b023e 0x17e428980f50f32 0x1d842f840198012 0x540cb86930032) (w 0x660018142802b 0x4c4cf81230015 0x2013c00b07e6 0x9e0058027021a)))) (q (q (q (w 0xc0c162807b01a9 0x1eec3e18797093a 0x2c48c826507e6 0x540498471004e) (w 0x2600580110012 0x2400e80118bb2 0x44009815c802b 0x24005801507e6)) (q (w 0x2e01280188013 0x1762008c01b0d21 0x1c04140038006 0x624065806500b2) (w 0x2418680b30006 0x5b4007867a8007 0x1f2001c0030012 0xc05388910132))) (q (q (w 0x9400240038012 0x4e004815e801f 0x49200ac00902c1 0x240b440198012) (w 0x9e0048078803b 0x5f2015c00902d9 0x240c140318012 0xd600481888067)) (q (w 0x2ca01bc009008d 0x2402140398012 0x1060048076807b 0x242003c009000d) (w 0x2406540438012 0x260048072808b 0x1a82008c0110d1d 0x175a00dc69f0036))))) (q (q (q (q (w 0x1c02280590106 0x9404040478006 0x11c003804500b2 0xc01a8118808b) (w 0x5a001c0450072 0x10400a4035804e 0x1a042d38015804e 0x1a42fc40398056)) (q (w 0xe601c86930bb2 0x5c01380410039 0x7605a80fe802f 0x522013c1390da1) (w 0xdc44cf8041811a 0x3f40198016808b 0xac00a867a802f 0xe4022801580e2))) (q (q (w 0x5c004851e808b 0x36c34640098056 0x5e022800f0012 0x116001814d0d71) (w 0xfc1b886c90081 0x2400b8039004a 0x1942011c023002f 0x1ab43558023003a)) (q (w 0x3ec00b80390142 0x1ab400686a50752 0x5c01c86a30142 0x20bc084400d8006) (w 0x5e001800d008a 0xac00cc7730031 0x43c02d8020803b 0x1a5c1d48675010e)))) (q (q (q (w 0x88c09d85f90f72 0x199400e81cb0066 0x176409980070056 0x7a00ec003002e) (w 0x21c110802f02b2 0x4040d881eb000e 0x74327401f8056 0x760068389032a)) (q (w 0x34288803d0d3d 0x34c00ec69d003a 0xb5c04140218bce 0x88c0f6810f0aaa) (w 0x222011c017043e 0xea4011803b011e 0xfac00380cd0052 0x5240008017003a))) (q (q (w 0x740788093003e 0x8400e800d0016 0x145c0364001802a 0x72000c00d0002) (w 0x344178001004e 0x600e8001026e 0x33403584b50059 0x5e00084430752)) (q (w 0x7ac10f81cb0031 0x5c34b81010362 0x4002869f07ea 0xac34c86950bb2) (w 0x32002c003000e 0x5a002c005032e 0x1141fa80f1000e 0x2c00280010966)))))))) (q (q (w 0x81a000c005001a 0x87c0e580130086 0x2c0d8800703d6 0x524015800d0202) (w 0x600a80050002 0x1400680250099 0x6a000c0030002 0x4401280010012)) (q (w 0xc2001c0010012 0x434880d1006a 0xa000c003006e 0x1001e) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h36 h44 h58 h59 h62 h64 h75 h78 h79 h81 h91 h92 h100 h122 h123 h126 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u91 (R u79 (R u75 Z544 75) 79) 91)
  have u73 := (R u91 (R u79 (R u75 Z550 75) 79) 91)
  have u67 := (R u91 (R u79 (R u75 Z555 75) 79) 91)
  have u107 := (R u91 (R u79 (R u75 Z557 75) 79) 91)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2715532 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u79 Z1587 79),Z2677,(R Z3955 u78 78)⟩,⟨(R (R (R Z587 u11 11) u44 44) u140 140),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2895,(R Z4114 u107 107)⟩,⟨(R u91 Z971 91),(R u57 Z2074 57),(R u126 Z3294 126),(R u91 Z971 91)⟩,⟨Z1227,(R u79 Z2417 79),Z3665,Z1227⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u101 (R u85 Z2736 85) 101),(R Z4026 u20 20)⟩,⟨Z690,(R u37 Z1907 37),(R u57 Z2928 57),(R Z4132 u107 107)⟩,⟨(R u21 Z1078 21),(R Z2167 u122 122),Z3318,(R u21 Z1078 21)⟩,⟨Z1320,Z2484,Z3821,Z1320⟩⟩,⟨⟨(R u79 Z334 79),(R u37 (R u1 Z1678 1) 37),Z2806,Z4045⟩,⟨Z795,(R u37 Z1970 37),Z3105,Z4150⟩,⟨(R u21 Z1133 21),(R u37 Z2291 37),Z3488,(R u21 Z1133 21)⟩,⟨(R u85 Z1475 85),Z2580,Z3911,(R u85 Z1475 85)⟩⟩,⟨⟨Z465,(R u36 Z1770 36),Z2842,Z4081⟩,⟨(R Z906 u20 20),Z2025,Z3227,(R Z906 u20 20)⟩,⟨Z1202,(R u126 Z2367 126),Z3551,Z1202⟩,⟨(R u126 Z1533 126),(R Z2644 u123 123),(R Z3934 u76 76),(R u126 Z1533 126)⟩⟩⟩,⟨⟨⟨Z35,(R u91 Z1592 91),Z2684,(R Z3960 u78 78)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 Z1889 101),Z2903,Z4118⟩,⟨(R Z1036 u92 92),(R u121 Z2096 121),Z3299,(R Z1036 u92 92)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2435,Z3697,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R u1 Z91 1),Z1646,Z2753,(R Z4030 u20 20)⟩,⟨(R u79 (R u75 Z755 75) 79),(R Z1931 u166 166),(R u121 Z2941 121),Z4136⟩,⟨(R u21 Z1085 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3323,(R u21 Z1085 21)⟩,⟨(R (R Z1338 u92 92) u122 122),(R u57 Z2490 57),Z3866,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨Z366,(R u101 (R u65 Z1704 65) 101),Z2814,Z4065⟩,⟨(R u79 Z811 79),(R Z1983 u167 167),(R u126 (R u121 Z3137 121) 126),Z4155⟩,⟨(R Z1154 u151 151),Z2329,Z3503,(R Z1154 u151 151)⟩,⟨Z1496,(R Z2591 u122 122),(R (R Z3918 u76 76) u78 78),Z1496⟩⟩,⟨⟨Z472,(R u36 Z1775 36),Z2852,Z4085⟩,⟨Z923,Z2031,(R (R (R Z3234 u59 59) u64 64) u191 191),Z923⟩,⟨Z1214,Z2382,Z3608,Z1214⟩,⟨(R Z1547 u78 78),Z2648,(R Z3939 u76 76),(R Z1547 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u91 (R u79 Z1598 79) 91),(R Z2696 u100 100),Z4006⟩,⟨Z672,(R u101 Z1894 101),Z2909,Z4123⟩,⟨(R Z1040 u92 92),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u126 Z3304 126),(R Z1040 u92 92)⟩,⟨Z1293,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3752,Z1293⟩⟩,⟨⟨(R u36 Z148 36),(R Z1654 u92 92),(R Z2778 u62 62),Z4036⟩,⟨Z777,(R u101 Z1936 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4141⟩,⟨(R u85 Z1107 85),Z2261,Z3372,(R u85 Z1107 85)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z2541,(R Z3900 u20 20),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩⟩,⟨⟨Z404,(R u36 Z1726 36),Z2829,Z4070⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1998 101),(R u126 Z3199 126),Z4162⟩,⟨(R u85 Z1159 85),Z2340,Z3521,(R u85 Z1159 85)⟩,⟨Z1506,Z2613,(R Z3925 u76 76),Z1506⟩⟩,⟨⟨Z476,(R (R (R Z1813 u67 67) u100 100) u107 107),Z2859,Z4090⟩,⟨(R Z930 u81 81),Z2051,(R Z3258 u123 123),(R Z930 u81 81)⟩,⟨Z1218,Z2388,Z3635,Z1218⟩,⟨(R (R Z1574 u15 15) u27 27),(R u36 Z2653 36),(R Z3946 u78 78),(R (R Z1574 u15 15) u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1614,(R u37 (R u21 Z2710 21) 37),(R Z4021 u20 20)⟩,⟨Z684,(R u101 Z1901 101),(R u57 Z2924 57),(R Z4127 u107 107)⟩,⟨(R u85 Z1062 85),Z2144,Z3308,(R u85 Z1062 85)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2466,Z3810,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z179,(R Z1658 u92 92),Z2795,Z4041⟩,⟨Z791,Z1958,(R (R (R Z3100 u92 92) u122 122) u123 123),Z4145⟩,⟨(R u85 Z1112 85),Z2276,Z3443,(R u85 Z1112 85)⟩,⟨(R u21 Z1458 21),(R (R Z2562 u58 58) u178 178),Z3907,(R u21 Z1458 21)⟩⟩,⟨⟨Z459,Z1758,Z2838,Z4074⟩,⟨Z883,Z2019,(R u126 (R Z3207 u122 122) 126),Z883⟩,⟨Z1182,(R Z2353 u62 62),Z3545,Z1182⟩,⟨Z1517,(R (R Z2619 u59 59) u179 179),(R (R Z3930 u76 76) u107 107),Z1517⟩⟩,⟨⟨Z505,(R u36 Z1825 36),(R (R Z2884 u64 64) u184 184),Z4096⟩,⟨(R (R Z957 u20 20) u27 27),(R Z2060 u100 100),(R Z3263 u123 123),(R (R Z957 u20 20) u27 27)⟩,⟨Z1222,(R Z2406 u15 15),Z3649,Z1222⟩,⟨Z1583,(R u36 Z2661 36),(R (R Z3951 u78 78) u107 107),Z1583⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1588,Z2678,(R Z3956 u78 78)⟩,⟨(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2896,Z4115⟩,⟨(R u91 Z980 91),(R u57 Z2076 57),Z3296,(R u91 Z980 91)⟩,⟨Z1235,(R u79 Z2418 79),Z3666,Z1235⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u101 (R u85 Z2742 85) 101),(R Z4027 u20 20)⟩,⟨(R Z692 u142 142),(R u37 Z1910 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4133⟩,⟨(R u21 Z1080 21),(R Z2168 u122 122),Z3319,(R u21 Z1080 21)⟩,⟨Z1331,Z2485,Z3823,Z1331⟩⟩,⟨⟨(R u79 Z335 79),(R u101 (R u65 Z1692 65) 101),Z2811,Z4046⟩,⟨Z796,(R u37 Z1971 37),(R u57 Z3117 57),Z4151⟩,⟨(R u21 Z1140 21),(R Z2299 u173 173),Z3491,(R u21 Z1140 21)⟩,⟨(R u85 Z1478 85),Z2586,Z3913,(R u85 Z1478 85)⟩⟩,⟨⟨Z466,(R u36 Z1771 36),Z2849,Z4082⟩,⟨Z920,(R u36 Z2028 36),Z3231,Z920⟩,⟨(R Z1203 u20 20),(R u126 Z2369 126),Z3598,(R Z1203 u20 20)⟩,⟨(R u126 Z1539 126),(R Z2645 u123 123),(R Z3935 u76 76),(R u126 Z1539 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u79 Z1595 79),Z2686,(R Z3981 u20 20)⟩,⟨Z618,(R u101 Z1890 101),Z2906,Z4119⟩,⟨(R Z1037 u92 92),(R (R Z2112 u73 73) u107 107),(R u126 Z3301 126),(R Z1037 u92 92)⟩,⟨(R u121 Z1268 121),Z2437,Z3703,(R u121 Z1268 121)⟩⟩,⟨⟨(R u1 Z92 1),Z1647,Z2765,(R Z4031 u20 20)⟩,⟨(R u79 (R u75 Z757 75) 79),(R u101 Z1932 101),(R u121 Z2942 121),Z4137⟩,⟨(R u85 Z1103 85),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3325,(R u85 Z1103 85)⟩,⟨(R Z1339 u122 122),Z2511,Z3868,(R Z1339 u122 122)⟩⟩,⟨⟨Z400,Z1712,Z2815,Z4066⟩,⟨(R u79 Z812 79),(R u101 Z1986 101),(R u126 (R u121 Z3138 121) 126),Z4157⟩,⟨(R u85 Z1156 85),Z2330,Z3505,(R u85 Z1156 85)⟩,⟨Z1500,(R Z2592 u122 122),(R Z3920 u76 76),Z1500⟩⟩,⟨⟨Z473,Z1782,Z2853,Z4086⟩,⟨Z924,Z2045,(R (R (R Z3236 u59 59) u64 64) u191 191),Z924⟩,⟨Z1215,Z2383,Z3610,Z1215⟩,⟨Z1553,Z2649,(R Z3941 u78 78),Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u79 Z1599 79),(R Z2697 u100 100),(R Z4017 u20 20)⟩,⟨Z674,(R u101 Z1895 101),Z2910,(R Z4124 u107 107)⟩,⟨(R u21 Z1044 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u126 Z3305 126),(R u21 Z1044 21)⟩,⟨Z1294,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3754,Z1294⟩⟩,⟨⟨(R u36 Z150 36),(R Z1655 u92 92),(R u126 Z2790 126),Z4037⟩,⟨Z788,(R u101 Z1937 101),Z3052,Z4142⟩,⟨(R u85 Z1109 85),(R (R (R Z2271 u76 76) u100 100) u107 107),Z3380,(R u85 Z1109 85)⟩,⟨(R u21 Z1449 21),Z2547,Z3901,(R u21 Z1449 21)⟩⟩,⟨⟨Z405,(R u36 Z1727 36),Z2830,Z4071⟩,⟨(R u21 (R u1 Z842 1) 21),Z2011,(R u126 Z3204 126),Z4164⟩,⟨(R u85 Z1168 85),Z2342,Z3522,(R u85 Z1168 85)⟩,⟨Z1511,(R (R Z2615 u59 59) u179 179),(R Z3926 u76 76),Z1511⟩⟩,⟨⟨Z477,(R u36 Z1819 36),Z2869,Z4092⟩,⟨(R Z932 u81 81),Z2052,(R Z3259 u123 123),(R Z932 u81 81)⟩,⟨Z1219,Z2390,Z3642,Z1219⟩,⟨(R (R Z1579 u15 15) u27 27),(R u36 Z2655 36),(R Z3947 u78 78),(R (R Z1579 u15 15) u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1620,(R u37 (R u21 Z2716 21) 37),(R Z4023 u20 20)⟩,⟨Z685,(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57),(R Z4128 u107 107)⟩,⟨(R u85 Z1066 85),Z2156,Z3309,(R u85 Z1066 85)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2474,Z3816,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z270 u5 5),(R u37 (R u1 Z1666 1) 37),(R u126 Z2796 126),Z4042⟩,⟨Z792,(R u37 Z1959 37),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4147⟩,⟨Z1129,(R u37 Z2278 37),Z3447,Z1129⟩,⟨(R u21 Z1461 21),(R (R Z2563 u58 58) u178 178),(R Z3908 u107 107),(R u21 Z1461 21)⟩⟩,⟨⟨Z460,(R Z1760 u100 100),Z2839,Z4075⟩,⟨Z901,(R u36 Z2022 36),(R u126 (R Z3209 u122 122) 126),Z901⟩,⟨Z1191,(R Z2354 u62 62),Z3546,Z1191⟩,⟨(R Z1524 u62 62),Z2630,(R Z3931 u76 76),(R Z1524 u62 62)⟩⟩,⟨⟨(R (R (R Z506 u73 73) u76 76) u78 78),(R u36 Z1828 36),(R (R Z2885 u64 64) u184 184),Z4098⟩,⟨(R (R Z960 u20 20) u27 27),Z2064,(R u126 Z3291 126),(R (R Z960 u20 20) u27 27)⟩,⟨Z1223,Z2411,Z3651,Z1223⟩,⟨(R u91 Z1584 91),(R u36 Z2664 36),(R Z3952 u78 78),(R u91 Z1584 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u79 Z1589 79),Z2680,(R Z3957 u78 78)⟩,⟨(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2897,Z4116⟩,⟨Z1019,(R u57 Z2080 57),Z3297,Z1019⟩,⟨(R u57 Z1242 57),(R u79 Z2424 79),Z3668,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z70 65),Z1634,(R u101 (R u85 Z2745 85) 101),(R Z4028 u20 20)⟩,⟨(R Z695 u142 142),(R u37 Z1911 37),(R u121 Z2939 121),Z4134⟩,⟨(R u21 Z1081 21),(R Z2169 u122 122),Z3321,(R u21 Z1081 21)⟩,⟨(R (R Z1336 u92 92) u122 122),Z2487,Z3825,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z336,(R u101 (R u65 Z1698 65) 101),Z2812,Z4047⟩,⟨Z797,(R u37 Z1972 37),(R u57 Z3118 57),Z4153⟩,⟨(R u21 Z1142 21),(R u101 Z2304 101),Z3500,(R u21 Z1142 21)⟩,⟨(R u85 Z1481 85),(R Z2588 u122 122),Z3914,(R u85 Z1481 85)⟩⟩,⟨⟨Z470,(R u36 Z1773 36),Z2850,(R Z4083 u107 107)⟩,⟨Z921,(R u36 Z2029 36),(R (R (R Z3232 u59 59) u64 64) u191 191),Z921⟩,⟨(R Z1205 u20 20),(R u126 Z2372 126),Z3602,(R Z1205 u20 20)⟩,⟨(R u126 Z1541 126),(R Z2646 u123 123),(R Z3936 u76 76),(R u126 Z1541 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u91 (R u79 Z1596 79) 91),Z2688,Z3983⟩,⟨(R (R Z642 u5 5) u15 15),(R u101 Z1891 101),Z2907,Z4120⟩,⟨Z1038,Z2117,(R u126 Z3302 126),Z1038⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2439,Z3742,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u1 Z104 1),Z1652,Z2766,(R Z4033 u20 20)⟩,⟨(R u79 (R u75 Z761 75) 79),(R u101 Z1933 101),(R u121 Z2943 121),Z4138⟩,⟨(R u85 Z1104 85),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3327,(R u85 Z1104 85)⟩,⟨(R (R Z1340 u92 92) u122 122),(R u121 Z2516 121),(R Z3895 u76 76),(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨Z401,(R u36 Z1723 36),Z2823,Z4068⟩,⟨(R u79 Z813 79),(R u101 Z1987 101),(R u121 Z3143 121),Z4160⟩,⟨(R u85 Z1157 85),Z2333,Z3517,(R u85 Z1157 85)⟩,⟨Z1501,(R Z2593 u122 122),(R (R Z3922 u20 20) u76 76),Z1501⟩⟩,⟨⟨Z474,Z1785,Z2855,Z4088⟩,⟨Z925,Z2046,Z3245,Z925⟩,⟨Z1216,Z2385,Z3612,Z1216⟩,⟨Z1557,(R u36 Z2650 36),(R (R Z3943 u20 20) u78 78),Z1557⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1606,(R Z2699 u100 100),(R Z4019 u20 20)⟩,⟨Z682,(R u101 Z1896 101),Z2911,(R Z4125 u107 107)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u126 Z3306 126),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1296,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3756,Z1296⟩⟩,⟨⟨(R u36 Z156 36),Z1656,(R u126 Z2793 126),Z4039⟩,⟨Z789,(R u101 Z1939 101),Z3095,Z4143⟩,⟨(R u85 Z1110 85),(R (R (R Z2273 u76 76) u100 100) u107 107),Z3385,(R u85 Z1110 85)⟩,⟨(R u21 Z1452 21),Z2551,Z3903,(R u21 Z1452 21)⟩⟩,⟨⟨(R u1 Z415 1),(R u36 Z1728 36),Z2832,Z4072⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z2016 36),(R u126 (R Z3205 u122 122) 126),Z4166⟩,⟨(R u85 Z1170 85),Z2344,Z3524,(R u85 Z1170 85)⟩,⟨Z1512,(R (R Z2616 u59 59) u179 179),(R Z3927 u76 76),Z1512⟩⟩,⟨⟨Z478,(R u36 Z1822 36),(R (R Z2880 u64 64) u184 184),Z4094⟩,⟨(R Z934 u81 81),Z2057,(R Z3260 u123 123),(R Z934 u81 81)⟩,⟨Z1220,Z2394,Z3644,Z1220⟩,⟨(R u91 Z1580 91),Z2658,(R Z3948 u78 78),(R u91 Z1580 91)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u37 (R u21 Z2719 21) 37),(R (R Z4024 u20 20) u107 107)⟩,⟨Z687,Z1905,(R u57 Z2926 57),(R Z4129 u107 107)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2164 u122 122),Z3315,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2478,Z3817,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u37 (R u1 Z1672 1) 37),(R u126 Z2797 126),Z4043⟩,⟨Z793,(R u37 Z1961 37),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4148⟩,⟨(R u21 Z1130 21),(R u37 Z2281 37),Z3470,(R u21 Z1130 21)⟩,⟨(R u21 Z1462 21),(R (R Z2565 u58 58) u178 178),Z3909,(R u21 Z1462 21)⟩⟩,⟨⟨Z462,(R Z1761 u100 100),Z2840,Z4076⟩,⟨Z903,(R u36 Z2023 36),(R u126 (R Z3210 u122 122) 126),Z903⟩,⟨Z1196,(R u126 Z2358 126),Z3547,Z1196⟩,⟨Z1527,(R Z2641 u123 123),(R Z3932 u76 76),Z1527⟩⟩,⟨⟨(R (R (R Z507 u73 73) u76 76) u78 78),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2886,Z4101⟩,⟨(R u91 Z967 91),(R u57 Z2067 57),(R u126 Z3292 126),(R u91 Z967 91)⟩,⟨Z1225,(R u79 Z2412 79),Z3661,Z1225⟩,⟨(R u91 (R u79 Z1585 79) 91),Z2674,(R Z3953 u78 78),(R u91 (R u79 Z1585 79) 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),(R u91 (R u79 Z1591 79) 91),Z2682,(R Z3958 u78 78)⟩,⟨(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),(R u37 (R Z1888 u5 5) 37),Z2901,Z4117⟩,⟨Z1022,Z2086,Z3298,Z1022⟩,⟨(R u57 Z1245 57),(R u79 Z2428 79),Z3670,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z71 65),Z1641,(R u101 (R u85 Z2746 85) 101),(R Z4029 u20 20)⟩,⟨(R u79 (R u75 Z751 75) 79),(R u37 Z1913 37),(R u121 Z2940 121),Z4135⟩,⟨(R u21 Z1083 21),Z2181,Z3322,(R u21 Z1083 21)⟩,⟨(R (R Z1337 u92 92) u122 122),Z2488,Z3854,(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨(R u79 Z346 79),(R u101 (R u65 Z1703 65) 101),Z2813,Z4049⟩,⟨(R Z799 u15 15),(R u37 Z1974 37),(R u126 (R u121 Z3132 121) 126),Z4154⟩,⟨(R u21 Z1144 21),Z2325,Z3501,(R u21 Z1144 21)⟩,⟨(R u85 Z1482 85),(R Z2589 u122 122),Z3917,(R u85 Z1482 85)⟩⟩,⟨⟨Z471,(R u36 Z1774 36),Z2851,(R Z4084 u107 107)⟩,⟨Z922,(R u36 Z2030 36),(R (R (R Z3233 u59 59) u64 64) u191 191),Z922⟩,⟨Z1213,(R Z2377 u78 78),Z3603,Z1213⟩,⟨(R u126 Z1544 126),Z2647,(R Z3937 u76 76),(R u126 Z1544 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u91 Z1597 91),Z2691,Z3990⟩,⟨(R u79 Z660 79),(R u101 Z1892 101),Z2908,Z4121⟩,⟨(R Z1039 u92 92),Z2135,(R u126 Z3303 126),(R Z1039 u92 92)⟩,⟨Z1288,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3746,Z1288⟩⟩,⟨⟨Z141,(R Z1653 u92 92),(R Z2777 u62 62),Z4035⟩,⟨(R u79 Z774 79),(R u101 Z1934 101),(R u121 Z2944 121),Z4140⟩,⟨(R u85 Z1106 85),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),Z3328,(R u85 Z1106 85)⟩,⟨(R u91 (R u75 Z1384 75) 91),(R Z2537 u81 81),(R Z3896 u78 78),(R u91 (R u75 Z1384 75) 91)⟩⟩,⟨⟨Z403,(R u36 Z1724 36),Z2824,(R Z4069 u107 107)⟩,⟨(R (R Z829 u76 76) u78 78),(R u101 Z1996 101),(R u121 Z3144 121),Z4161⟩,⟨(R u85 Z1158 85),Z2336,Z3519,(R u85 Z1158 85)⟩,⟨Z1503,Z2594,(R Z3923 u76 76),Z1503⟩⟩,⟨⟨Z475,Z1791,Z2856,Z4089⟩,⟨Z929,Z2047,Z3246,Z929⟩,⟨Z1217,Z2387,Z3613,Z1217⟩,⟨Z1562,Z2652,(R Z3944 u78 78),Z1562⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1609,Z2700,(R Z4020 u20 20)⟩,⟨Z683,(R u101 Z1898 101),(R u57 Z2923 57),(R Z4126 u107 107)⟩,⟨(R u85 Z1060 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3307,(R u85 Z1060 85)⟩,⟨Z1305,Z2462,Z3765,Z1305⟩⟩,⟨⟨(R u36 Z159 36),(R Z1657 u92 92),(R u126 Z2794 126),(R Z4040 u107 107)⟩,⟨Z790,(R u101 Z1941 101),(R (R Z3099 u122 122) u123 123),Z4144⟩,⟨(R u85 Z1111 85),(R (R (R Z2274 u76 76) u100 100) u107 107),Z3417,(R u85 Z1111 85)⟩,⟨(R u21 Z1455 21),Z2560,Z3905,(R u21 Z1455 21)⟩⟩,⟨⟨(R (R Z429 u11 11) u137 137),Z1737,Z2837,Z4073⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z2017 36),(R u126 (R Z3206 u122 122) 126),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1180,Z2347,Z3525,Z1180⟩,⟨Z1514,(R (R Z2618 u59 59) u179 179),(R Z3929 u76 76),Z1514⟩⟩,⟨⟨Z484,(R u36 Z1824 36),(R (R Z2881 u64 64) u184 184),Z4095⟩,⟨Z936,(R Z2058 u100 100),(R Z3262 u123 123),Z936⟩,⟨Z1221,Z2399,Z3645,Z1221⟩,⟨(R u79 Z1582 79),(R u36 Z2659 36),(R Z3950 u78 78),(R u79 Z1582 79)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u37 (R u21 Z2720 21) 37),(R Z4025 u20 20)⟩,⟨Z688,(R u37 Z1906 37),(R u57 Z2927 57),(R Z4130 u107 107)⟩,⟨(R u21 Z1077 21),(R Z2166 u122 122),Z3317,(R u21 Z1077 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2482,Z3820,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R u37 (R u1 Z1677 1) 37),Z2802,Z4044⟩,⟨Z794,(R u37 Z1969 37),(R (R Z3104 u92 92) u122 122),Z4149⟩,⟨(R u21 Z1131 21),(R u37 Z2287 37),Z3472,(R u21 Z1131 21)⟩,⟨(R Z1470 u157 157),(R (R Z2567 u58 58) u178 178),Z3910,(R Z1470 u157 157)⟩⟩,⟨⟨Z463,Z1765,Z2841,Z4078⟩,⟨(R Z904 u20 20),(R u36 Z2024 36),Z3211,(R Z904 u20 20)⟩,⟨Z1197,(R u126 Z2361 126),Z3550,Z1197⟩,⟨(R u126 Z1530 126),(R Z2642 u123 123),(R Z3933 u76 76),(R u126 Z1530 126)⟩⟩,⟨⟨Z576,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2888,Z4102⟩,⟨Z969,(R u57 Z2070 57),(R u126 Z3293 126),Z969⟩,⟨Z1226,Z2416,Z3663,Z1226⟩,⟨(R u91 Z1586 91),Z2675,(R Z3954 u78 78),(R u91 Z1586 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
