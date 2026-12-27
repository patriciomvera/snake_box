import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2596662 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 109961632350236) (lf 155653) (lf 155653)) (lf 11611218085) (lf 745539) (lf 2056371)) (node (node (lf 79790579942186610048679940) (lf 15436636262) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906250925) (lf 5839167571) (lf 3482023)) (node (lf 29139004497941) (lf 103915996881045) (lf 69825498701915) (lf 3350935)) (node (lf 828746454143238280) (lf 46734143692805) (lf 1071984270166999238) (lf 3408241))) (node (node (node (lf 1409359877) (lf 13422362659) (lf 1409359877) (lf 1409359877)) (lf 96218610196615) (lf 14027432133) (lf 140754200363192)) (node (node (lf 110512261177481) (lf 117661971955796) (lf 110512261177481) (lf 110512261177481)) (lf 11879702671) (lf 1531270608053633044) (lf 3375385)) (node (lf 117108525670547) (lf 136351858458792) (lf 140202833862875) (lf 3408201)) (node (lf 33537051025429) (lf 56630151028807) (lf 893035) (lf 3187075))) (node (node (node (lf 13221798021) (lf 98967321215016) (lf 13221798021) (lf 13221798021)) (lf 101716705222821) (lf 100949364644900102929432590) (lf 140754267504828)) (node (node (lf 44533509398543) (lf 136354475212896) (lf 44533509398543) (lf 44533509398543)) (lf 401453) (lf 12617996332616565440534) (lf 3211559)) (node (lf 1677910035) (lf 4094074925) (lf 193520556802128) (lf 3539285)) (node (lf 103914654638229) (lf 118211393151111) (lf 8523735143) (lf 9664225296))) (node (node (node (lf 13355835527) (lf 117659824472116) (lf 13355835527) (lf 13355835527)) (lf 1532077) (lf 6510223437) (lf 17249067233)) (node (lf 10403094675) (lf 12148170899) (lf 14698569883) (lf 3375413)) (node (lf 118207768879239) (lf 2621500) (lf 15906414757) (lf 3490145)) (node (lf 1335331) (lf 1477224663142137864) (lf 7449747505) (lf 13087473688)))) (node (node (node (node (lf 1106053) (lf 126454307012636) (lf 1106053) (lf 1106053)) (lf 12148121765) (lf 1794253) (lf 137454121795762)) (node (node (lf 110510650499207) (lf 16643981379) (lf 110510650499207) (lf 110510650499207)) (lf 12684992653) (lf 5839151123) (lf 3178761)) (node (lf 46732801155093) (lf 846776247694688404) (lf 6510338135) (lf 3473729)) (node (lf 3959660571) (lf 117111747322053) (lf 1071983720075411622) (lf 3506545))) (node (node (node (lf 2483200005) (lf 14362001443) (lf 2483200005) (lf 2483200005)) (lf 783718705347707014) (lf 13758931085) (lf 13946306040904549089338)) (node (node (lf 24740957888517) (lf 15772319828) (lf 24740957888517) (lf 24740957888517)) (lf 16040452263) (lf 14295908548) (lf 3490073)) (node (lf 117108525703317) (lf 4094124059) (lf 140202699612375) (lf 3539273)) (node (lf 51129237020685) (lf 56630687948871) (lf 1941739) (lf 3359103))) (node (node (node (lf 2617319431) (lf 116559507521576) (lf 2617319431) (lf 2617319431)) (lf 128105521225897) (lf 14027448463) (lf 2089087)) (node (node (lf 114910844690577) (lf 136354877866086) (lf 114910844690577) (lf 114910844690577)) (lf 401425) (lf 118211594469526) (lf 3375401)) (node (lf 5838675991) (lf 11658617006051033448476) (lf 140752589668560) (lf 3473751)) (node (lf 846763051944411276) (lf 8486430125394151096454) (lf 8523735087) (lf 117657408552976))) (node (node (node (lf 7305658333200028598407) (lf 15772057652) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925295) (lf 6510223377) (lf 3162371)) (node (lf 14161207443) (lf 33538661720085) (lf 53332555816989) (lf 3506485)) (node (lf 153933305790484) (lf 1597507) (lf 129757540286628) (lf 3359079)) (node (lf 811043) (lf 1044949476249747652) (lf 1657385143260282928) (lf 123155503644696)))) (node (node (node (node (lf 1204359) (lf 11274616867) (lf 1204359) (lf 1204359)) (lf 3154452519) (lf 1053962173398220994) (lf 3080313)) (node (node (lf 84122371432581) (lf 116561655005256) (lf 84122371432581) (lf 84122371432581)) (lf 3288719399) (lf 14698602707) (lf 3211535)) (node (lf 46732801122309) (lf 170427658059798) (lf 69825364451415) (lf 3178821)) (node (lf 120409073885339) (lf 117111478853765) (lf 136904835915977) (lf 3252619))) (node (node (node (lf 9463472261) (lf 15435874339) (lf 9463472261) (lf 9463472261)) (lf 22542605918217) (lf 6376005711) (lf 17114816731)) (node (node (lf 112710479126669) (lf 126458199326806) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 14295793812) (lf 3522845)) (node (lf 99516339626117) (lf 12685107355) (lf 1144037465621446862) (lf 3260747)) (node (lf 10478164980977407000588) (lf 98531217821735768159698950) (lf 1941613) (lf 3473791))) (node (node (node (lf 2617434119) (lf 11275165736) (lf 2617434119) (lf 2617434119)) (lf 8560081976655523119240) (lf 16040845519) (lf 210015244632158)) (node (node (lf 7674638256168252850316) (lf 17046683755) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318457409680) (lf 6376104027) (lf 3522857)) (node (lf 188435) (lf 103915996946589) (lf 140752589553824) (lf 3277149)) (node (lf 1288081172219478030) (lf 40136939708425) (lf 140203773452495) (lf 136349106503696))) (node (node (node (lf 40134925950983) (lf 13423370312) (lf 40134925950983) (lf 40134925950983)) (lf 1417261) (lf 123709085556937) (lf 3252619)) (node (lf 1220629) (lf 1387137825643986964) (lf 53332555702301) (lf 3424567)) (node (lf 88520954929301) (lf 811075) (lf 1612349146651181126) (lf 3539303)) (node (lf 1859747) (lf 1044949476249747592) (lf 1007699) (lf 136349643374616)))) (node (node (node (node (lf 1597587) (lf 548899) (lf 1597587) (lf 1597587)) (lf 56627600613383) (lf 7315529805) (lf 17181909224)) (node (node (lf 110511187370117) (lf 13422649416) (lf 110511187370117) (lf 110511187370117)) (lf 7449468967) (lf 1744981) (lf 3457297)) (node (lf 86321931657363) (lf 136901614280873) (lf 6376054863) (lf 3227975)) (node (lf 119859250954395) (lf 14295801989) (lf 16712016041) (lf 3449251))) (node (node (node (lf 11074117765) (lf 16643981347) (lf 11074117765) (lf 11074117765)) (lf 1333091880732491784) (lf 7449731143) (lf 17249034429)) (node (node (lf 9961593105863934074886) (lf 139652339056726) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 401455) (lf 1540282755446358086) (lf 3178789)) (node (lf 6641530511650192507012) (lf 16845856923) (lf 1585320401457348688) (lf 3375445)) (node (lf 103914654638235) (lf 127008023060679) (lf 1941677) (lf 9663963152))) (node (node (node (lf 10134560903) (lf 12080144436) (lf 10134560903) (lf 10134560903)) (lf 483373) (lf 5436465225) (lf 1153061709118423230)) (node (lf 1543675923) (lf 3557187603) (lf 6376087579) (lf 3260715)) (node (lf 5838659591) (lf 851282596235411612) (lf 15906709731) (lf 3375457)) (node (lf 88521223381137) (lf 12101424440460528091144) (lf 1144045712696983758) (lf 10939990040))) (node (node (node (lf 22541666230281) (lf 14362894422) (lf 22541666230281) (lf 22541666230281)) (lf 4094009381) (lf 1008921229322191048) (lf 3350935)) (node (lf 29139004465171) (lf 101716973740181) (lf 12839352759550854397980) (lf 3391803)) (node (lf 101715094446217) (lf 1859779) (lf 13208364209366475784230) (lf 3342701)) (node (lf 29139809902597) (lf 876621) (lf 679987) (lf 92369446043676))))) (node (node (node (node (node (lf 548871) (lf 116558702215196) (lf 548871) (lf 548871)) (lf 99517145063557) (lf 12175328519692063703106) (lf 1859795)) (node (node (lf 79791760605864921497911300) (lf 876611) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12684992677) (lf 6107603027) (lf 3514795)) (node (lf 46731190542357) (lf 846777897163571364) (lf 6510338139) (lf 3375425)) (node (lf 828750302635278472) (lf 46734412128261) (lf 1071984270166999206) (lf 3441009))) (node (node (node (lf 2483101701) (lf 13423108168) (lf 2483101701) (lf 2483101701)) (lf 127005338443943) (lf 15906513101) (lf 2056315)) (node (node (lf 110512261243017) (lf 123159530176596) (lf 110512261243017) (lf 110512261243017)) (lf 16040468655) (lf 12544200348022960848916) (lf 3408153)) (node (lf 117110136283283) (lf 136351858360472) (lf 123710025162959) (lf 3424585)) (node (lf 51129237069845) (lf 56630687899719) (lf 909419) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 11274838056) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101716168319113) (lf 14027448519) (lf 17181917372)) (node (node (lf 10035389090457605750796) (lf 139653010145376) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 3288670225) (lf 122609976631495) (lf 3227943)) (node (lf 47830433718291) (lf 4094074909) (lf 141302345490641) (lf 3359063)) (node (lf 720662262378037388) (lf 127007486173319) (lf 7449927759) (lf 13087408144))) (node (node (node (lf 11208417415) (lf 123157382692916) (lf 11208417415) (lf 11208417415)) (lf 1925293) (lf 6510223433) (lf 141304358969569)) (node (lf 12013707411) (lf 12550824083) (lf 16846119067) (lf 3391797)) (node (lf 83573018345606) (lf 21475328048) (lf 129757943185604) (lf 3514795)) (node (lf 303139) (lf 114912455614661) (lf 7315529777) (lf 109961363914776)))) (node (node (node (node (lf 1204357) (lf 10469859356) (lf 1204357) (lf 1204357)) (lf 12148056197) (lf 1695939) (lf 2039929)) (node (node (lf 92919001325703) (lf 16644595832) (lf 92919001325703) (lf 92919001325703)) (lf 15906349229) (lf 14430150867) (lf 3211529)) (node (lf 29139004465157) (lf 846777897163456660) (lf 69825498701903) (lf 3506497)) (node (lf 6107144219) (lf 13758963909) (lf 16712016103) (lf 3539313))) (node (node (node (lf 4630683653) (lf 14362632278) (lf 4630683653) (lf 4630683653)) (lf 1035923583015338118) (lf 1062963875027648652) (lf 2089211)) (node (node (lf 9887797121270329483268) (lf 136353669906516) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819226767) (lf 14295908500) (lf 3522841)) (node (lf 99516071190661) (lf 8254890043) (lf 140202699579599) (lf 3162443)) (node (lf 51131384569877) (lf 56630687883271) (lf 1958123) (lf 3383707))) (node (node (node (lf 4764803079) (lf 117659019165736) (lf 4764803079) (lf 4764803079)) (lf 128105521160329) (lf 14966972615) (lf 1720444884832075870)) (node (node (lf 6493974569610265067656) (lf 139653412798566) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524493969) (lf 122060220711062) (lf 3424553)) (node (lf 1677910023) (lf 103916399665309) (lf 123709957996704) (lf 3490135)) (node (lf 846764701413179532) (lf 8486466157489704943750) (lf 69826438291535) (lf 123154966773776))) (node (node (node (lf 1122313) (lf 136351522422836) (lf 1122313) (lf 1122313)) (lf 1532067) (lf 123709085573321) (lf 3187075)) (node (lf 12013756563) (lf 11363464594523139899412) (lf 51133398294557) (lf 3522869)) (node (lf 1261021641035644936) (lf 565315) (lf 129757942939812) (lf 3424615)) (node (lf 1351843) (lf 936859236700815496) (lf 202317522141232) (lf 126454038577176)))) (node (node (node (node (lf 1335431) (lf 11275624488) (lf 1335431) (lf 1335431)) (lf 56628003282983) (lf 1679437) (lf 3080313)) (node (node (lf 92918464454789) (lf 117661166649416) (lf 92918464454789) (lf 92918464454789)) (lf 3288719375) (lf 14430134419) (lf 3244303)) (node (lf 83417800140907063963435012) (lf 20804059158) (lf 6376087639) (lf 3260741)) (node (lf 120409073868947) (lf 13490495621) (lf 136904835915945) (lf 3375481))) (node (node (node (lf 10000343173) (lf 15436374118) (lf 10000343173) (lf 10000343173)) (lf 1333091880732508196) (lf 7449747535) (lf 17114816699)) (node (node (lf 112710479093893) (lf 14362173526) (lf 112710479093893) (lf 112710479093893)) (lf 3288719401) (lf 1761367) (lf 3359007)) (node (lf 117108525670533) (lf 12819325107) (lf 1144036915530088654) (lf 3293515)) (node (lf 10478164998020038606860) (lf 118211393167559) (lf 7315497005) (lf 3506559))) (node (node (node (lf 4764917767) (lf 15771959336) (lf 4764917767) (lf 4764917767)) (lf 8560118005452542083208) (lf 16040714383) (lf 141304358887647)) (node (node (lf 7674638256168252850312) (lf 17047576702) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1466419) (lf 8255152219) (lf 3162411)) (node (lf 5838659603) (lf 12685058221) (lf 1859683) (lf 3293533)) (node (lf 157236471218198) (lf 44535120453641) (lf 140203773452463) (lf 139647641436176))) (node (node (node (lf 22541666164741) (lf 14227767363) (lf 22541666164741) (lf 22541666164741)) (lf 3288703013) (lf 114912724066449) (lf 3260675)) (node (lf 15944596496403) (lf 1387141674136010772) (lf 51132995575837) (lf 3473719)) (node (lf 101715094462613) (lf 1614019) (lf 1612349146651181094) (lf 3178861)) (node (lf 1351717) (lf 1044949476249731208) (lf 1007667) (lf 139648178307096)))) (node (node (node (node (lf 873787397950718084) (lf 1597475) (lf 873787397950718084) (lf 873787397950718084)) (lf 6912598055) (lf 6241755205) (lf 140754200363192)) (node (node (lf 110512261111941) (lf 15772221512) (lf 110512261111941) (lf 110512261111941)) (lf 11142328842871013425166) (lf 51132995510293) (lf 3522833)) (node (lf 99516071190675) (lf 136901614280857) (lf 8523604055) (lf 3293511)) (node (lf 981886983818403986) (lf 7822338331541218279556) (lf 15638012073) (lf 3473785))) (node (node (node (lf 13221601413) (lf 16644333688) (lf 13221601413) (lf 13221601413)) (lf 101716168335525) (lf 5302181903) (lf 16846266557)) (node (node (lf 113261375774854) (lf 126458870415456) (lf 113261375774854) (lf 113261375774854)) (lf 3288703017) (lf 1540282755446358038) (lf 3227941)) (node (lf 7822122132367603810436) (lf 1548349) (lf 193520556818524) (lf 3391829)) (node (lf 86322065875085) (lf 118210990497927) (lf 15906480301) (lf 10939924496))) (node (node (node (lf 11208302727) (lf 13087703092) (lf 11208302727) (lf 11208302727)) (lf 10994736881380318609442) (lf 6510223439) (lf 1153061708313116862)) (node (lf 1812111379) (lf 483379) (lf 14967070931) (lf 3309867)) (node (lf 712727) (lf 12819316910) (lf 15906709701) (lf 3408225)) (node (lf 123705863938201) (lf 12101424440460528091144) (lf 1076488969238724782) (lf 92369177608216))) (node (node (node (lf 40133852274697) (lf 15033172035) (lf 40133852274697) (lf 40133852274697)) (lf 7315234853) (lf 941365585509941392) (lf 3391749)) (node (lf 46731190509587) (lf 103916265447589) (lf 12839366271999003951132) (lf 3277117)) (node (lf 6789122479188201341064) (lf 1613893) (lf 131407277777095) (lf 3285391)) (node (lf 10773096719422698307588) (lf 647235) (lf 1666398938913718322) (lf 98966515908636))))) (node (node (node (node (node (lf 548883) (lf 117658213859356) (lf 548883) (lf 548883)) (lf 12148088997) (lf 1695949) (lf 1859763)) (node (node (lf 84122371432583) (lf 1925187) (lf 84122371432583) (lf 84122371432583)) (lf 11611185293) (lf 5704933395) (lf 3547567)) (node (lf 29138736029701) (lf 846777897163571348) (lf 53332690001999) (lf 3408193)) (node (lf 828750302635262088) (lf 11953832472922519257092) (lf 1044962122311188646) (lf 3457393))) (node (node (node (lf 4630585349) (lf 14227767331) (lf 4630585349) (lf 4630585349)) (lf 127004935774343) (lf 14027432077) (lf 8523833435)) (node (node (lf 7379454317793297612932) (lf 126458065109076) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12819226791) (lf 1531274456545656852) (lf 3424537)) (node (lf 86321931657349) (lf 1531963) (lf 140202833862871) (lf 3457353)) (node (lf 51131384569883) (lf 47833655336967) (lf 876643) (lf 3277179))) (node (node (node (lf 1105927) (lf 13087604776) (lf 1105927) (lf 1105927)) (lf 128105521160357) (lf 14966989007) (lf 16779149500)) (node (node (lf 10035389090457605750792) (lf 15435915366) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 401449) (lf 122060220809414) (lf 3309863)) (node (lf 1677910023) (lf 4094009373) (lf 123710025113761) (lf 3408215)) (node (lf 846764701413228692) (lf 127008023044231) (lf 7449927727) (lf 109960827043856))) (node (node (node (lf 13355901063) (lf 126455917625396) (lf 13355901063) (lf 13355901063)) (lf 1433763) (lf 53331750363153) (lf 17249018081)) (node (lf 10403111059) (lf 837768498751226002) (lf 1126021967331868826) (lf 3424565)) (node (lf 1253401) (lf 2621488) (lf 129757943185572) (lf 3539297)) (node (lf 319523) (lf 110514274869385) (lf 202317522370640) (lf 116558433779736)))) (node (node (node (node (lf 1335429) (lf 136349911810076) (lf 1335429) (lf 1335429)) (lf 6641602578041397330052) (lf 1794255) (lf 3080313)) (node (node (lf 110511187370119) (lf 17046683715) (lf 110511187370119) (lf 110511187370119)) (lf 8707709976289488437388) (lf 14698586323) (lf 3326217)) (node (lf 46731190509573) (lf 20804157478) (lf 6510338127) (lf 3522881)) (node (lf 10404369013426366930962) (lf 112713432342661) (lf 15638257865) (lf 3359091))) (node (node (node (lf 4630814725) (lf 15033172003) (lf 4630814725) (lf 4630814725)) (lf 1384489) (lf 1695823) (lf 2056411)) (node (node (lf 86321394720901) (lf 139652204838996) (lf 86321394720901) (lf 86321394720901)) (lf 16040583343) (lf 117112082825364) (lf 3293467)) (node (lf 117108257235077) (lf 11585104750433446281242) (lf 1144037465621479638) (lf 3195211)) (node (lf 51131384569869) (lf 98530627489893313900199942) (lf 1925347) (lf 3408255))) (node (node (node (lf 1543626759) (lf 123156577386536) (lf 1543626759) (lf 1543626759)) (lf 6789194545579406164104) (lf 16040714439) (lf 210015244730478)) (node (node (lf 7674566190327676371080) (lf 16643981419) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318390276241) (lf 999917328870719638) (lf 3457321)) (node (lf 47830433718279) (lf 12685107381) (lf 140752589668512) (lf 3539287)) (node (lf 6375530511) (lf 1646665) (lf 69826438291503) (lf 126453501706256))) (node (node (node (lf 22541666164743) (lf 139650057355316) (lf 22541666164743) (lf 22541666164743)) (lf 1925307) (lf 114912858284177) (lf 3195139)) (node (lf 14161240211) (lf 1387141674136125476) (lf 53332555767885) (lf 3359031)) (node (lf 153933305790472) (lf 581699) (lf 1892455) (lf 3457383)) (node (lf 1368227) (lf 8560226109437932765320) (lf 202317387923504) (lf 10201423896)))) (node (node (node (node (lf 1597575) (lf 12080021539) (lf 1597575) (lf 1597575)) (lf 2751782919) (lf 5436448837) (lf 3080313)) (node (node (lf 110510650499205) (lf 123158724870216) (lf 110510650499205) (lf 110510650499205)) (lf 7449485359) (lf 14698569875) (lf 3293455)) (node (lf 83418980732527781374738436) (lf 170427658059798) (lf 8523604059) (lf 3342661)) (node (lf 102265051635858) (lf 14295867589) (lf 128108608430249) (lf 3408249))) (node (node (node (lf 11074084997) (lf 1335403) (lf 11074084997) (lf 11074084997)) (lf 1333088032240467976) (lf 5436465167) (lf 16846119099)) (node (node (lf 918828892453707908) (lf 15772336214) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719401) (lf 52232641470535) (lf 3490079)) (node (lf 117110136348821) (lf 12819325083) (lf 1843297) (lf 3342667)) (node (lf 88521223397525) (lf 127007486189767) (lf 1639370194860736556) (lf 3539327))) (node (node (node (lf 4765048839) (lf 136350717116456) (lf 4765048839) (lf 4765048839)) (lf 8560118009301034107016) (lf 1712209) (lf 1153061709118554334)) (node (node (lf 7674638256168252833928) (lf 139654620758136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 434227) (lf 6241869851) (lf 3195179)) (node (lf 5838659603) (lf 12685058205) (lf 13060772241828601151522) (lf 3342685)) (node (lf 157236471218190) (lf 44535120437257) (lf 131407143362735) (lf 85772107743256))) (node (node (node (lf 40133852209157) (lf 14228676692) (lf 40133852209157) (lf 40133852209157)) (lf 4094042157) (lf 123709085556881) (lf 3293443)) (node (lf 29138736029715) (lf 103916265447603) (lf 12839366271999406669852) (lf 3506487)) (node (lf 101715631349911) (lf 1630403) (lf 1612345298024710182) (lf 3244397)) (node (lf 29140078370853) (lf 647245) (lf 811091) (lf 10469269532)))) (node (node (node (node (lf 1089541) (lf 1335363) (lf 1089541) (lf 1089541)) (lf 6912532487) (lf 7315497029) (lf 17181909176)) (node (node (lf 92919001391241) (lf 136352864600136) (lf 92919001391241) (lf 92919001391241)) (lf 11879702695) (lf 1531274456545771588) (lf 3178773)) (node (lf 117108257235091) (lf 136901614182553) (lf 8523604047) (lf 3342663)) (node (lf 119859250946194) (lf 1630279) (lf 136904835670185) (lf 3506553))) (node (node (node (lf 11074183301) (lf 17046683683) (lf 11074183301) (lf 11074183301)) (lf 101716705222823) (lf 7449862223) (lf 17248919741)) (node (node (lf 1187857) (lf 15033262176) (lf 1187857) (lf 1187857)) (lf 3288703017) (lf 1540278906820018198) (lf 3309861)) (node (lf 1237015) (lf 4094124085) (lf 1585320401457348688) (lf 3473749)) (node (lf 103914386186381) (lf 127007083520135) (lf 15906480301) (lf 92368640737296))) (node (node (node (lf 13355786375) (lf 109963242962996) (lf 13355786375) (lf 13355786375)) (lf 1433773) (lf 53331750395977) (lf 1148555359906676926)) (node (lf 1812127763) (lf 417811) (lf 16846151899) (lf 3326251)) (node (lf 5838659591) (lf 21475328048) (lf 15906709669) (lf 3440993)) (node (lf 123705863938193) (lf 1477220814650114056) (lf 1144045712696787118) (lf 98966247473176))) (node (node (node (lf 40134926016521) (lf 15033983072) (lf 40134926016521) (lf 40134926016521)) (lf 7315365933) (lf 1008921229322190992) (lf 3416479)) (node (lf 46732801122323) (lf 103916265447573) (lf 1826911) (lf 3309885)) (node (lf 720660063086346376) (lf 46734412161093) (lf 128108608413863) (lf 3342703)) (node (lf 10773132750418740527108) (lf 745551) (lf 2056419) (lf 10469531676))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123155772080156) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11342749829) (lf 1679555) (lf 1728691)) (node (node (lf 92918464454791) (lf 1597547) (lf 92918464454791) (lf 92918464454791)) (lf 15906218149) (lf 6107619411) (lf 3383707)) (node (lf 46730922074117) (lf 828761849185206420) (lf 69825498701911) (lf 3440961)) (node (lf 1269787) (lf 11953868503918561476612) (lf 1071984270166769830) (lf 3482023))) (node (node (node (lf 4630618117) (lf 14228414548) (lf 4630618117) (lf 4630618117)) (lf 127005338427527) (lf 15906480325) (lf 8523833403)) (node (node (lf 1155085) (lf 14227955796) (lf 1155085) (lf 1155085)) (lf 11745419407) (lf 117112149942421) (lf 3473689)) (node (lf 99516339658901) (lf 4094124083) (lf 140202833862863) (lf 3490121)) (node (lf 33537050976269) (lf 56629748359175) (lf 1007723) (lf 3416479))) (node (node (node (lf 1543577607) (lf 109962437656616) (lf 1543577607) (lf 1543577607)) (lf 128104447385737) (lf 16040730831) (lf 17181802684)) (node (node (lf 10035389090457605734408) (lf 15772467302) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 3288670225) (lf 122060220809366) (lf 3326247)) (node (lf 204823) (lf 33538661785629) (lf 141302345490593) (lf 3424599)) (node (lf 846764701413228684) (lf 7896134315035445444742) (lf 8523735119) (lf 116557896908816))) (node (node (node (lf 13356032135) (lf 12080472116) (lf 13356032135) (lf 13356032135)) (lf 1532079) (lf 5436416017) (lf 141304291852512)) (node (lf 12013723795) (lf 1482805) (lf 53332555817045) (lf 3473717)) (node (lf 1261021641035644936) (lf 21475328048) (lf 127558517031076) (lf 3342691)) (node (lf 417827) (lf 128106595147913) (lf 202317522370608) (lf 117657945423896)))) (node (node (node (node (lf 1597573) (lf 139648446742556) (lf 1597573) (lf 1597573)) (lf 1368103) (lf 1794243) (lf 3080313)) (node (node (lf 110512261111943) (lf 17047249022) (lf 110512261111943) (lf 110512261111943)) (lf 1433647) (lf 14295916691) (lf 3293453)) (node (lf 46732801187861) (lf 20804157462) (lf 8523620447) (lf 3547567)) (node (lf 120407060603027) (lf 14295834821) (lf 15638257833) (lf 3391859))) (node (node (node (lf 78582687194285503361908741) (lf 15033720928) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 26940786663461) (lf 5436465223) (lf 2056379)) (node (node (lf 95118293082253) (lf 123159664394326) (lf 95118293082253) (lf 95118293082253)) (lf 16040452239) (lf 117112082825364) (lf 3326235)) (node (lf 117110136316053) (lf 12819341499) (lf 1144037465621479630) (lf 3244363)) (node (lf 10478020865789331144716) (lf 98531217785703672605851654) (lf 2056427) (lf 3441023))) (node (node (node (lf 2617368583) (lf 126455112319016) (lf 2617368583) (lf 2617368583)) (lf 8560118009301034123428) (lf 13893165199) (lf 210015244730462)) (node (node (lf 7674638247921714299016) (lf 16644923512) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318457409704) (lf 1794139) (lf 3506473)) (node (lf 5838675991) (lf 12685107357) (lf 1153045214564843680) (lf 3178845)) (node (lf 157231907782670) (lf 44535120453701) (lf 110621361574202983892762670) (lf 9664552976))) (node (node (node (lf 40133852209159) (lf 13422362691) (lf 40133852209159) (lf 40133852209159)) (lf 1053944579064430754) (lf 123709085573265) (lf 3227907)) (node (lf 7748434236364146507923) (lf 1387141674136125460) (lf 53332555767837) (lf 3408183)) (node (lf 153933305774088) (lf 680003) (lf 61029808136231) (lf 3506535)) (node (lf 1466531) (lf 1044945627757707400) (lf 1007715) (lf 15771828248)))) (node (node (node (node (lf 1335443) (lf 12080930868) (lf 1335443) (lf 1335443)) (lf 6912548903) (lf 6241787981) (lf 141303956185273)) (node (node (lf 92919001325701) (lf 126457259802696) (lf 92919001325701) (lf 92919001325701)) (lf 3154436111) (lf 8043744303020015894674) (lf 3326223)) (node (lf 83418980840616371454885892) (lf 101716973658265) (lf 69825364418639) (lf 3211591)) (node (lf 119857237680274) (lf 13758931077) (lf 16712016073) (lf 3424633))) (node (node (node (lf 13221568645) (lf 1925283) (lf 13221568645) (lf 13221568645)) (lf 1333091880732508168) (lf 6375989319) (lf 17249034477)) (node (node (lf 1171471) (lf 136353804124246) (lf 1171471) (lf 1171471)) (lf 3288719377) (lf 52232641372183) (lf 3522847)) (node (lf 117110136283269) (lf 12550824091) (lf 53332690051153) (lf 3359055)) (node (lf 88521223397517) (lf 113812943986823) (lf 1941709) (lf 83572547584016))) (node (node (node (lf 9597689991) (lf 139649252048936) (lf 9597689991) (lf 9597689991)) (lf 385069) (lf 53331750412361) (lf 1153061709118554302)) (node (lf 1204243) (lf 3959857203) (lf 6376087635) (lf 3244331)) (node (lf 188423) (lf 12684992669) (lf 1892579) (lf 3318163)) (node (lf 157236471185422) (lf 1477224663142154308) (lf 140203773255855) (lf 10200834072))) (node (node (node (lf 40134925950981) (lf 14362001475) (lf 40134925950981) (lf 40134925950981)) (lf 7315267629) (lf 123709085524113) (lf 3326211)) (node (lf 46730922074131) (lf 101716973740197) (lf 12839366271999406604316) (lf 3522871)) (node (lf 101715631349909) (lf 1728707) (lf 1612349146650951718) (lf 3309933)) (node (lf 24741763391493) (lf 745549) (lf 811059) (lf 10940022812)))) (node (node (node (node (lf 872488965) (lf 1597603) (lf 872488965) (lf 872488965)) (lf 88859811084653856798556166) (lf 7315628109) (lf 16712007864)) (node (node (lf 110511187435657) (lf 139651399532616) (lf 110511187435657) (lf 110511187435657)) (lf 12819243183) (lf 1531274456545771540) (lf 3277077)) (node (lf 99516339626131) (lf 101716906541208) (lf 123710025195735) (lf 3375433)) (node (lf 1286173) (lf 47834058006599) (lf 1117020816129196200) (lf 3539321))) (node (node (node (lf 13221666949) (lf 17046986878) (lf 13221666949) (lf 13221666949)) (lf 101716168335497) (lf 7449731087) (lf 17181917420)) (node (node (lf 26939175854089) (lf 15772418144) (lf 26939175854089) (lf 26939175854089)) (lf 3288702993) (lf 1540282755446259734) (lf 3326245)) (node (lf 1677910035) (lf 4094124061) (lf 193520556818512) (lf 3490133)) (node (lf 88521223348365) (lf 127008023109831) (lf 1957999) (lf 98965710602256))) (node (node (node (lf 11208351879) (lf 116560312827956) (lf 11208351879) (lf 11208351879)) (lf 1417379) (lf 5436448841) (lf 17249067257)) (node (lf 10134659219) (lf 12550840499) (lf 14967070875) (lf 3457327)) (node (lf 118207768879251) (lf 21475328048) (lf 15637979301) (lf 3473761)) (node (lf 123705863905425) (lf 1477224663142154248) (lf 7449976881) (lf 10201096216))) (node (node (node (lf 40134926082057) (lf 15435874371) (lf 40134926082057) (lf 40134926082057)) (lf 11879686309) (lf 1728595) (lf 3449251)) (node (lf 15944596496389) (lf 101716973625493) (lf 53332690034775) (lf 3326269)) (node (lf 828750302635278484) (lf 42336097181701) (lf 127008828350631) (lf 3375473)) (node (lf 99517413531813) (lf 876623) (lf 2056403) (lf 13087506460))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12e2314c5a70c51 0x1e643ae48d78746 0x80c18548d98d4a 0x12ea46ec13111b7) (w 0x17c432748df8902 0x1a1c3a184be91c3 0x23960b688e38d42 0xbba473c509097d)) (q (w 0x23ae16a88e98212 0x1d0a476c52b0989 0x23c638f88ef8f56 0x1bd42ba85f70621) (w 0x1d2c34086830eda 0xe8c10b84bf0e92 0x23d63d586ec91e7 0x5a418788f78d42))) (q (q (w 0x23ee08488f985aa 0x7ec12d82110619 0x19ac33886b90dae 0x23f600386690cde) (w 0x5a247fc6050b05 0x17043264901829e 0x241610283089207 0x1952483c607094e)) (q (w 0x3840ca49098bfe 0xcc40ce41b5836a 0x24360e181cb1217 0xc3a487c8ef0d41) (w 0x244e32789118be6 0x19fc34187af0dea 0x215248ac7470e96 0x21404587d10586)))) (q (q (q (w 0x24662fc84ba922f 0x12ac01f81210035 0x17fc255491b8952 0xb54187491d8c7e) (w 0x18fa490c15b123f 0x120424f49238c56 0x249e3d587a8924b 0x1204494c15b0979)) (q (w 0x146c48a84ba9257 0x132a496c48102b6 0x12b2497c5230766 0x239a498c1370722) (w 0xa9411548e78292 0x24d632f89229267 0x187a49bc86b10da 0x1eac3c949398632))) (q (q (w 0x12aa49dc6110f52 0x1eac39c493d825e 0x1e9c382493f8e86 0x250e31586429283) (w 0x1ea44a2c7ab0eb1 0x17ea4a4c53f128f 0x21523c6c6870f1a 0x18624a5c3170636)) (q (w 0x1e64372494d8cbe 0x253e1dd80688dcb 0x25463b687870e91 0x1cea4a9c8f50dc1) (w 0x255e3ad89558f4e 0x25663f185970fe1 0x1d0a4adc59b0ac5 0xee42c24743928a))))) (q (q (q (q (w 0x257e3b1876092bb 0x258e29f89618e16 0x2504371496586c6 0x1ecc4af853c9283) (w 0x19f437182f092cf 0x25ae1dc84c892d3 0x12e44b6c5f10c95 0x25c61c484a892df)) (q (w 0x252c420831d10d5 0x25ce31586409297 0x1c0a4bac3bb0995 0x19844a149778f56) (w 0x25ee47a870292f3 0x1fe24bec365061a 0xc324bfc80d063a 0x1bb41864981852e))) (q (q (w 0x261616a82f09307 0xbaa4c3c5b10c89 0x1eac3bf42eb85aa 0xd924c5c7691313) (w 0x4bc456498d92f6 0x1a0c3ce498f90da 0x264e3b089918c22 0x100c36d87570e65)) (q (w 0x187444e499584b6 0x26661708304932f 0x48c00d499b8246 0x10ec21f896e933b) (w 0x25be2ce861e8877 0x190a4cfc3bb0035 0x19e436e49a18676 0x1e9c3ca46dd84b6)))) (q (q (q (w 0x261430889a38dc6 0x269e24584aa934b 0x190a4d4c8e10971 0x25841b249ab86aa) (w 0xfc24d7c53f135b 0x1b8a4d8c3ef0842 0x222c00d49b38f4e 0x1d8c374488b9076)) (q (w 0xb5425082f10e7e 0x26de4ab8540936b 0xd9a4bbc9770f51 0x26dc25249b99282) (w 0x1cfe3b1873e936f 0x186a4ddc65f0c35 0xdd44cf49bd8632 0x151e2a38642933f))) (q (q (w 0x26fe0f581ed04a5 0x1c1c4e0c7990f2d 0xd944e2c60f1387 0x27264aa8794938f) (w 0x25d24e5c6110942 0x76c0be49cd8a3e 0x27463d58768939f 0x193a4e9c31d10ad)) (q (w 0x18b427249d58c4a 0x27662fc84a093af 0x1ea236dc6db04b5 0x19442f589899312) (w 0x12540c784e493b7 0x277e4e4860c93bb 0xd824f0c8e10975 0xe6400d49e392f6)))))) (q (q (q (q (q (w 0xfc01e856693cb 0x131c25580df0036 0x26724f3c48b03da 0xe54208499d826e) (w 0x6c071860909ba 0x279c25584a9007e 0x226c1e388910916 0x15f403381ed06ea)) (q (w 0xe2425849e78afe 0x27a6255848d0822 0x27a24f5c38f0959 0x47400d49e986ea) (w 0xdd44f489ed825a 0x27be162836693d3 0x15924f8c2c512f9 0x27d60f989f38b62))) (q (q (w 0x12aa4fbc3990959 0x217a4f6c48b13da 0x17b24fcc7e50636 0x193a4fac23313ea) (w 0x4f42f984c709fa 0x1bb43d48313061a 0x27ee1b287030d0e 0xc324fec3950951)) (q (w 0x4940c249ff93c6 0x1b2c3cc87069403 0x7b41da89e89407 0xe3c2b349e980ce) (w 0x18d631a8608940b 0x260a503c5f905dd 0x7cc11949838d0e 0xf1c245891a9413)))) (q (q (q (w 0x282e03381ed06ea 0x1a0c3d7874b1351 0xc3437886f50cfe 0x1e643a349a98a0e) (w 0x12e4506c7af0e8f 0x17e4508c64f141f 0x26a628389a90be6 0x1d74509c7990e45)) (q (w 0x14fc50bc3df142b 0x286e31586549433 0x1ebc378c7990de1 0x287e0ad8310943b) (w 0x1b5c510c7910cdd 0x8b41144a23800e 0xd4c1374a2583da 0x83c1ce89a8944f))) (q (q (w 0x1b2e3cc86ca9453 0x1cba513c34d144d 0x288620180071442 0x1bb2515c95f0a7d) (w 0xc5429f8945928a 0x1bb41884a2d8a12 0xb541764a2f8d0e 0x28ce28384b89463)) (q (w 0x28d639d87a70e41 0xe7432f89a90fe5 0x143c29f4a37841e 0x28e44c187589473) (w 0x1244316860905a6 0x15fc10783750822 0x28dc3f383bf0fde 0x260e231865f0fe6))))) (q (q (q (q (w 0xdec51dc5b70ac5 0x1e0c36789f4947b 0x1c8c393867f0d06 0x15924fac2c507ae) (w 0x1f6c11d8a3f8b6e 0x83c1ce861f13ea 0x18224fac57f0afa 0x9bc520c2e30c5e)) (q (w 0x15941cb82010036 0xc32521c5b70ac6 0x28f44fa4a4585aa 0x118c2bf857d1306) (w 0xd3c1ab826e9307 0x28f615380ba93eb 0x291e29f89470c9d 0x19e433b4a498a1e))) (q (q (w 0x19e60f682288cef 0x1d8c3a54a4b80ce 0xe12527c6f5149b 0x1cac528c66b0e22) (w 0xbdc18f4a538806 0x47e08f899885ef 0x1f9a4ccc8dd0036 0x260c3f183b9146e)) (q (w 0x28de31686089307 0x18bc20885bd04dd 0x27d432386430c5a 0x295e1bd856694ab) (w 0x186252cc5b70821 0x260e4c18a5b8afa 0x12e252ec96106c1 0x25041b04a5f8902)))) (q (q (q (w 0x2912530c2ef1283 0x1502531c6870dda 0xb141b24a6588c6 0xa7411e822894cf) (w 0x293e527831094d3 0x29ae0a782d5097e 0x1b3c536c7630e4d 0x29be11b83df0d9f)) (q (w 0x1aaa538c2c508c6 0x29ce0b786ab8d0a 0x1fea53ac4690a7d 0x19bc0034a778206) (w 0x127a53cc6710cdf 0x212a53dc2f10bf2 0x5b253ec9a914ce 0x124431a4a7f80f2))) (q (q (w 0x2a06020820c8c6b 0x1292541c13d02d1 0x1a143684a8581e2 0x1bde34286f68da3) (w 0xb8400d4a87861a 0x2a2e111826e9513 0x1fc546c46307bd 0x2a460848984951f)) (q (w 0x96a375c6850dd5 0x28542a04a239446 0x2a5603f8a709527 0x96a54bc46307ad) (w 0x17dc1864a998dae 0x2a7603f83dc9537 0x9ba397c72f0805 0x2a221a8c3510696))))))) (q (q (q (q (q (q (w 0x2a2618583050406 0x1d7c3c2c7870f09 0x2a862a085ed153f 0x2a22551ca1507ad) (w 0x3c4084886d0632 0x9bc2498a409513 0x2a9610382010036 0x203c553c4ef136d)) (q (w 0xec30483370392 0x10441cd8491007e 0x16dc1bd8a8904de 0x159c31e86370b72) (w 0x215c1118aa50aca 0x234c44f8463152a 0x7b41ce83750cbe 0x15fc2be8067041e))) (q (q (w 0x186424c83bf0772 0x8ec17b4a898afa 0x211c16289fa85ef 0x10a405280ce954b) (w 0x2aa62b180410842 0x2a961ce8a951549 0x27ec1648aa90f79 0x8a4153829d154a)) (q (w 0x18242d7862d0822 0x15f403381ed06ea 0xbdc54483bf0afe 0x260c10783b90476) (w 0x2a96081880093f7 0x124c00d80410ac5 0x19c0f6837513f6 0x1e2a4fdc57f0afa)))) (q (q (q (w 0x1a1638685ed0d0a 0x18dc304849114b1 0xdd417b89fb0b52 0x187c52d83bf0afe) (w 0x42417842f78afa 0x29660a388fa93f7 0x19a433586b903f5 0xcec4ff4aa9800e)) (q (w 0x118c52b83d89557 0x2ab63c3872487b3 0x1c941ec4aaf8d4e 0x21721ecc6a70d02) (w 0x1a1c37683d9148a 0x42453b43d98d42 0x1a041ec816e8d03 0x1c9607582e487b3))) (q (q (w 0x1394304833704dd 0x159420886370b72 0x2abc0b74a439486 0x2ac62be861e94ef) (w 0xdd42b285a91485 0x78c1b58aa89487 0x1b8439c89fb0942 0x52c37682c10d0e)) (q (w 0x23ec522897d0282 0x1042559c10905aa 0x83c5598869147e 0x19c0f6801b003a) (w 0x28d42504ab586ea 0x124c2488ab4946b 0x19c0f68a4308fe 0x8b41df857f0afa))))) (q (q (q (q (w 0x17cc3274a438446 0x1ea455bc30d156b 0x2aee3438ab98dda 0x1f1255ec53f0eb2) (w 0x33c55e846308d2 0xe6c01d84790176 0x290c27e8567147e 0x2ac411e823f0632)) (q (w 0x19c107853506ea 0xefc1dc84990afe 0x2a242be822305ee 0xd0c4ff4a439306) (w 0x217452a82d51002 0x2ac610781ed1136 0xd0c3fa880b1445 0xdbc15c82c1067a))) (q (q (w 0x2acc4be89ff0282 0x1fea559c2d511f6 0x2aca52bca57154e 0x295c1ec806f00ea) (w 0x2aaa1ecc4630d02 0x16bc434864105aa 0x2ac41ec8a550b52 0x8b41118a43137a)) (q (w 0x83c0f6839d06ea 0xefc1dc857f0afa 0x72a17bc2f71306 0x143c55e43d9815a) (w 0x1cec25249bd88c6 0x26f2521c37b0cfa 0x16e43224a55841e 0x2a9e383836494af)))) (q (q (q (w 0x29564c18a551511 0x2a2603f807b0f79 0x29de03f8a771519 0x2aae0b788d90a81) (w 0x1282558c5b90ac9 0xc4a559c56706f6 0x1a1c3768abf828e 0xd94561c7031583)) (q (w 0x83c52a8847058a 0xbde17b89830772 0x42452288f702dd 0x2b164aa86a294ab) (w 0x1a563c4ed0939 0x2662335c66b0cd2 0x13bc24f49998632 0x1a0c37a83129593))) (q (q (w 0x1e1c3664acb8e96 0x19a2567c6a7159b 0x12f2334c00714a2 0x29460a78901121e) (w 0x13bc29d4ad18902 0x2b5652784bc95a7 0x2b5e24f8ac502d1 0x2b660f181e713f5)) (q (w 0x5b256dc1470621 0x4245684add8296 0x8c3374adf873a 0x1b8436b8a910ce2) (w 0xd0415c868704b6 0x1bb40a0814b067a 0x295447d89ff12fa 0x1a92337c2d5061a)))))) (q (q (q (q (q (w 0x1b5e38386718f32 0x2b861b28a5582d2 0x21dc41488b30cdd 0x21b2337c20f15be) (w 0x83c1ce88611352 0x239c0a48aca95bf 0x2b2e4c1820f073a 0x1d6c1b285e10a81)) (q (w 0x193439d867d0e0a 0x83c18685f3093e 0xbdc565865f1172 0x1bb44c1810309de) (w 0x17e4186473b8f52 0x1cee376820f0e76 0x142c280846114a5 0x14ec2a0802507aa))) (q (q (w 0x1ce43ac816f094a 0x40c39d86870d42 0x22cc43b898309de 0xbdc565865f1172) (w 0x26645618a7c8e77 0x22e439d880506aa 0x197c3378adf1596 0x83c0f6839d06ea)) (q (w 0xbde4c182f700ce 0x29a2337c62b0cad 0xbdc30c473b83da 0x1d40b742f78afa) (w 0x279a4ccc1050f53 0x22841dc83bf137a 0x22b4107839d1352 0xbde17b8a5b0cbe)))) (q (q (q (w 0x37c00d803f0951 0xdd424584c70956 0x14fa4dec06703da 0x15f450249e78bc2) (w 0x118c55e4a698afe 0x2172565c80114fb 0x1c0c1b0834308c6 0x2b2c55c8abd0d0e)) (q (w 0x224a343c20f0a1e 0x1a1c48d848b14fa 0x19c10781ed06ea 0x187c11d8a690a1e) (w 0x187c18f89a90afa 0xbdc2be820f073a 0x52c1608aa88d0f 0x5bc1b380230282))) (q (q (w 0x1a9438582f302d2 0x19f433f86830dc6 0x14fc3ad875d0ec2 0x4041a18463152a) (w 0xefc44f8a0b101e 0xe7453588b90772 0x19f6446883d041e 0x26f433fc5091171)) (q (w 0x21b417b867d09fa 0x260c52d86870cbe 0x12c424789e48cfb 0x7b4033899d0956) (w 0xbde17b867d06ea 0x12f233ec3990acd 0x1b5c0b646838bf2 0x1c0c1b2468786ce))))) (q (q (q (q (w 0x1d86082816e8d4b 0xc4248dc5090a7d 0x1d0c29f4983827a 0x2abc0b6499d897e) (w 0x27961cc84b0937b 0x215a505c38f0951 0x1d92534c84b0a0e 0x29742a04a6b94e6)) (q (w 0x27b44304a7388c6 0xc6c32f886d1352 0x7b4107861f0c32 0x15f40338375073a) (w 0x2c423c4a7d85ee 0x2a560ec80cb01a6 0xd94554c9610a81 0x1fec55cc4ef155f))) (q (q (w 0x1ac03e87bf152a 0xefc42e846314e2 0xb144d488610772 0x8a432f82a710da) (w 0xc744a589f90e76 0x182c0f6820f0636 0x59429a8067073a 0x15f430f8a7d05ee)) (q (w 0x267239dc57d0c32 0x13bc3fc4a7d88c6 0x28fc5408562957b 0xe6c2b34a818b6e) (w 0x1824172800b041a 0x2b2e54084110c5a 0x2a0456584910821 0x2b2e3d586c89503)))) (q (q (q (w 0x27b45404adf8dda 0x8a412e826704d2 0x7b41df861f063a 0x15fc2be806706ea) (w 0x15fe39d82e705ee 0x34a4f6c9a91095 0xac416487c9013a 0x7643e44a8186ca)) (q (w 0xd941a182c9100a 0x1eac3818a8113fe 0x28a416a8a450dda 0xdd41e3844f0886) (w 0x1cec17b820f00ce 0xb544f846ed8afe 0x83c37689ed1453 0x1bb62bf873b073a))) (q (q (w 0xb54231815b1459 0x83c32f88b9113e 0x15fc37686190e76 0x142452f457f8afa) (w 0x291437a87630e96 0x1bb645688b9073a 0x27b439d820f1451 0x9a44f486ed073a)) (q (w 0x197c03381ed0452 0x15f430c861f063a 0xbdc39d857f0772 0xc7430f4269841e) (w 0x15f618e862085ef 0x131a2bfc94105d9 0x1d0c29c46ed8916 0x1e9c3778a448e77)))))))) (q (q (q (q (q (q (q (w 0x27b6164836293d3 0x187a514ca5d0a7d 0x82c1834a2d8636 0x254e4a982ee94bb) (w 0x297e1b2897b0625 0x296c13486651185 0x1b8e4f486e29503 0x2b424f4c4430a95)) (q (w 0x1a9c0b64ae38206 0x8dc366c6cd0f0e 0xfca573c07f15cb 0x29541b34ae9806a) (w 0x2bae4dc82ee94ab 0x2a02576c48b0959 0x193a52dca5b0cbe 0x2b3c0b74a818a36))) (q (q (w 0x8da577c07f046e 0x165c3104af180fe 0x12f42fa857095e7 0x180413f830295eb) (w 0x192a140c2810c82 0x62c4ca4af78b82 0x1e643d7418b8312 0x162c2ab858495f3)) (q (w 0x2bf629184c495f7 0x2bfe248851f0989 0x2c0646f893f093d 0x2c0e2bb89510979) (w 0x15d2582c44d0bb9 0x23c41ee4b078bea 0x2c2e2c8861e9613 0x179c586c7990f05)))) (q (q (q (w 0x1dfc2f54b0f8ed6 0x2c3e58785729623 0xe8c492893f0979 0x1dbc2ba49258902) (w 0x1d2e3a585f70ec6 0x2b5249fc5ef0ae1 0x15423a5c4bd0e96 0xf4c2f54b1388e2)) (q (w 0x2c5e2cb889e962b 0x15a257ccaf90ed5 0x1e1c3b64b198602 0x2c6e28f854c8edb) (w 0x28023b4cacb0ed1 0x157c2564a018132 0x60c019817e9597 0x2c7e2c5861e963b))) (q (q (w 0x1c8a590c1270615 0xf84391c5ed161a 0x12f2591c07d08ce 0x23bc3c94b25960e) (w 0xe8c30684bf164f 0x183459384ba9653 0xfaa596c4811657 0x272424f4b2f86f6)) (q (w 0x16c42b449c98c1a 0xa9403182289663 0x2cce2e088a48453 0x1c9a59ac05d0b09) (w 0x2c9c30647279322 0x2cde30283029323 0xc1a59cc37b07c1 0x108c2a84b3b8c0a))))) (q (q (q (q (w 0x19de33b8006967b 0xf8259fc5250995 0xe8c3a54b4180fa 0x22e444f84811687) (w 0x25dc3284b45915a 0x2d262e08363168f 0xfc25a5c7930c19 0x2c343cb4b4d877a)) (q (w 0x2c3629284c68f2f 0xf725a7c2c51691 0x146c5a44a35946a 0x2d462e085e69693) (w 0x1c3258ccb190c89 0xe8c581470d8e1e 0x2be43284b038b82 0xe8c2e0857716a7))) (q (q (w 0x1dae3cc876a96ab 0x1ada3ccc4811601 0x156c31f46b78e1e 0x2d5e2fe85689603) (w 0x8a202fc05f1479 0x7bc172422983da 0x17662d585d885cb 0x176a1e5c3750795)) (q (w 0xdd41e445db8b56 0xf1e1ba83c68793 0xe6a24bc377092d 0x7b4115439b86e6) (w 0x17762d585dc8457 0x24ca106c1eb0419 0xcdc392493383da 0x28f62d58b048e4b)))) (q (q (q (w 0x87a2dac5a10b69 0xdac1c3421f83ca 0xe161b58384870f 0xec21d6c36d0759) (w 0xdb41d743b186da 0x173e2d185ce875f 0x7ea2aac5a50aa9 0x78c0fe41fb83c6)) (q (w 0x2c160ad831283fb 0x10ea140c3530501 0xb1c59143538a2e 0x23f60f188fc8877) (w 0x1a33ac675000d 0x19cc003466d8cda 0xbe33d802e800f 0x96a339c6d304b5))) (q (q (w 0x1b6412d467b8daa 0xa6e36f829a84b7 0x100a196c6f90659 0x1cb420146d38e56) (w 0x1b6639884028dab 0x100a36fc7330805 0x1cdc22044038e6a 0x15563b385548883)) (q (w 0x18a22fdc78f0bf5 0x1eac35946298f4a 0x11063d584408d67 0xcb2017c7a7005d) (w 0x1e9c2fd432d8f4e 0x1a663c386988bf7 0x1aa214dc7870535 0x1d8c35a46a98ec6)))))) (q (q (q (q (q (w 0x1ac638786b08d6b 0x19ca34dc70f0d35 0x1e8436946738f42 0x19b63d1866c8da7) (w 0x1b5233dc7a30cf5 0x1e4435d46d58f46 0x1b0e3c886c28d77 0x1c4a37cc7910e31)) (q (w 0x1dec003470f8ef6 0x96e3bd825a800f 0x1a3a36cc77b0db1 0x1d5c34a468f8eae) (w 0x1ab63ab86ac8d2b 0x1d4a389c7570e35 0x1d5c33a47198eae 0x1b7e3ab86de8ceb))) (q (q (w 0x1afa34bc7010d2d 0x1c0435746bf8e02 0x1b1e38086c68d5f 0x1bfa346c7010d19) (w 0x102c00d46ff8e02 0xdde1bb801a8817 0x6a1b9c3730035 0x221c00d47019036)) (q (w 0xda61b4801a8e37 0x6a1bac3750035 0x101c00d437986f2 0x103e207801a880f) (w 0x6a395c8450035 0x21d400d472d90e2 0x1cce447801a8e63 0x6a39ac8790035)))) (q (q (q (w 0x1f8400d47379102 0x1d5e43e801a8ea7 0x6a3b1c85b0035 0x1ffc00d47678f86) (w 0x6600c84108037 0x10423bdc81f0821 0x54208400f801e 0x104641b877a802b)) (q (w 0x1c02392c1ef0e49 0x20d438d41e183c2 0xda640e83688e03 0x15521bcc1f106f1) (w 0x204c395455583d2 0x1cae411872c8e37 0x1cca396c8270e61 0x20ac39a4731907e))) (q (q (w 0x1cd641987368e67 0x1d5a39bc7d90ea5 0x205c3b14753905e 0x1d8e3dd87668eaf) (w 0xd9a00dc7f70035 0x25ec1ae4767938a 0xb5c511477b9242 0xbbc0fc878785b2)) (q (w 0x64445478f85e6 0x1e46467800f002a 0xc3a3d0c15b061d 0x523d1c7b50dee) (w 0x190a3d2c5210a4e 0x268c17747a78516 0xc1a3d5c2d50c1e 0xd823ddc20505c2))))) (q (q (q (q (w 0x1d9a3e1c6111386 0x4b438d47e18686 0xe8c43247ff823a 0xab41ad481b90ba) (w 0x207e3158a1b0cb2 0x271a41bc5c110c9 0x123c1b948458592 0x1dee1a1877a90b7)) (q (w 0x21c616a89531241 0x17b243ac91511bd 0xd0c1b048798f2e 0x2206501823290fb) (w 0x188c2c485bf0c99 0xb4c18748878bfa 0x25ee09e84c8911f 0x32a4e1c45501a9))) (q (q (w 0xc0a4e2c29f0556 0x120c5104b23807a 0x118c1f04a21890a 0x2d6e56284a496b3) (w 0x2d76277810302de 0x8e2549ca9307c1 0x13f42664b5f8da2 0x25544ec82ee96c3)) (q (w 0x8645114b639366 0x18ac32c4a238426 0x2d9e0a08a7896cb 0x100a4eac50113a9) (w 0x5ba5b4c45b08c2 0x261c2f64b6b81fe 0x2db6281853a930f 0x2dbe2df84fd0ca9)))) (q (q (q (w 0x2dc62d085a30bcd 0x2dce0f281e30465 0x1dde36f87770b69 0x14044ea89470a75) (w 0xb74187494789ce 0x12725bbc14116eb 0x140429d4b7989ce 0x139c5b64b7b89ce)) (q (w 0x2df609f816896db 0x14a43c84b7f81ee 0x2e0e2fc830e9703 0x1bea5c2c1f30611) (w 0x1a7a37dc34904b6 0x85c2ba4007800e 0x2e1e28786508d3f 0x2e26091813706d1))) (q (q (w 0x132427e813d1225 0x4d42554b8b898a 0x2e3e1d988ec971b 0x19d25c8c1370955) (w 0x17cc1864b9381e6 0x3c00a8730972b 0x16c42f24b9791a6 0x2e6e23085409733)) (q (w 0x17925cec06d15b9 0x2d9a5cfc5a10b46 0x1fc0b64b678296 0x2e8e0a3830e9743) (w 0x1ed45d2c6b703a5 0x2ea64938912974f 0x2eae3b287590dee 0x19325d6c2db0bf5))))))) (q (q (q (q (q (q (w 0xdac24e4baf852a 0xa543284bb186de 0x2ed6191830a9767 0x2ede1488b95175d) (w 0x289a5dcc3b90989 0x2eee0f685ab0552 0xc4a5dec5f70ae9 0x78c11a4bbf8522)) (q (w 0x1c08b4bc183ca 0x14e0298574800f 0x45e039810702dd 0x10dc5e1c43d0ae1) (w 0x14e0288052978b 0x5b45e3c6ab0f3d 0x2e40eb4bc98c26 0x3dc07984f89797))) (q (q (w 0x1cbc36c8a790ea2 0xc243008642979b 0x169c2d1864a979f 0x2f4e313864e97a3) (w 0x18525eac29303ad 0xee42c04bd7978e 0x2f6e19d836097b3 0xf7a5eec5b10c7d)) (q (w 0x10cc3254bdf80fe 0x2e325f0c50b0a7e 0x1041b94be38916 0x2f9e03f816e97cb) (w 0x2bb25f4c293039d 0x122c4b54beb86f6 0x1a9c566823697db 0x5bc567823897df)))) (q (q (q (w 0x2fae0788bea959f 0x12ba5f0c5ef17c1 0x2f925f8c48b026a 0x4f42654be583d6) (w 0xe7427e84ca97e7 0x19325fbc13d17eb 0x1db43cd4bf98c4e 0x641ba4bfb8c26)) (q (w 0x2ffe37c872e97fb 0xaee15982bb0db5 0x300609a83551769 0x6400780150e65) (w 0x28541f04c03916a 0x280c11b4a158a7e 0x1c341b04c0586ca 0x302624584cc980f))) (q (q (w 0xd8250bca170a81 0x5ba605c6710e0e 0x249c3284c0d8dae 0x2d1e5a38364981f) (w 0x2ea2608c62f0c89 0x2ab41f04ba991ea 0x122c5dc4c138d4e 0x305638e83ac9773)) (q (w 0x305e09e839d0995 0x3066262806502c5 0x2e745bf811714f1 0x30761bd83dc9837) (w 0x1b7a60fc6f70ee1 0xc4a610c50b0a02 0x140439748f791ee 0x25542504c238a16))))) (q (q (q (q (w 0x2de62418b78984b 0x2e5e4698019172d 0x25ea613cc0f0eb1 0x1ed4328497b873a) (w 0x25864b0853a9853 0x26ba615c70d06c9 0x110c23c4c2d858a 0x7bc0f58302985f)) (q (w 0x30ce46c853e9863 0x180c2c24c3582de 0xeec5fe4c37899a 0x23d41874bfd8766) (w 0x48c1ba4c398e06 0x24c624589309877 0xe36239838d07e5 0xfc261ec3b90995))) (q (q (w 0x28dc2084c3f88da 0x31061bc837503de 0x16142c082a90cf1 0x31163388aa69887) (w 0x4f4623cbab0a7d 0x312626284c909fa 0xfa21c6c0950719 0x1a92625c3f1006e)) (q (w 0x85c52f4c4d9752 0x314609184ac989f 0x127a629c2171809 0xc1262ac53b12ae) (w 0xab42ed4b239646 0x31665b28a1b18af 0xdda60ccc19098d 0x2c40e54c5b8926)))) (q (q (q (w 0x317e2878b4698bb 0xd92630c4470bb9 0xe845e142b7856e 0x318e5d888729787) (w 0x319654c86c3043d 0x14fa633c39d0989 0x1541d64bc5978a 0x31ae10d830c98d3)) (q (w 0x19d45b3821d0621 0x15c2636c6db1532 0x2f165e28433085e 0x14ea637c39d07ad) (w 0xf5c43749939326 0x14fa638c36d06d6 0x14a42624c738a1a 0x277e4ef8bb098eb))) (q (q (w 0x296e2c08a5b0b05 0x11341e44c778c92 0x257c3ce4c798af6 0x31f60ae821e98f7) (w 0x187263fc5db0cad 0x198c30e4c818cca 0x321624089c89907 0x321e04c812b0309)) (q (w 0x1942644c4970c11 0x1e142f54c8b8f66 0x2cd602d8b34991b 0x323e29d87430975) (w 0x118c3068c7b0a7d 0x324e04881849923 0x11a42f64c95824a 0x32660468376992f)))))) (q (q (q (q (q (w 0x2cc264dc5970c3d 0x112c1e44c9d86f6 0x124c2648c9f898e 0x328e048871a9943) (w 0x32962e183a10ae1 0x143c653c5c10ca1 0x17ac54f85409953 0x32b60ad88de9957)) (q (w 0x32be0bf80590309 0x10e42e486271329 0x249c25c86510c9e 0x262c2bb443991de) (w 0x2c1e58388d69963 0x12ba55ecabd0a81 0x181c3228cb38ac2 0x160a65ac3050c02))) (q (q (w 0x322a134c58104d2 0x12ea645c5c1149a 0x155c2b14cb791de 0xdec2d88cb98b16) (w 0x32f624584c89977 0x1c6a65fc38f0961 0x32da660c1370246 0x14fc52487590be2)) (q (w 0x162c2ab82689493 0x330e2e3864a996f 0x171c1cf83530881 0x15c21a9c92711de) (w 0x25442ba444192a2 0x331e4c485e4998b 0x12a2664c37b0951 0x274457a4ccb8916)))) (q (q (q (w 0xa8c32d4af591de 0x333e38f83de999b 0x2c0a0d2c1a503a5 0x121c6474b038902) (w 0x134426b849e99a3 0x7940f3830c89af 0x33560a784bc99a7 0x73c36d86ad0319)) (q (w 0x1f041b280bf057e 0x1ff440c81dd02da 0x335e4c88cd4817f 0x272a66cc36f06da) (w 0x336e1b5836f0212 0x184466ec8f50f25 0xb54670c30f19bf 0x33962ab860899c7))) (q (q (w 0x1a7a673c4c50792 0xc7437988430eda 0xdc41b68163061e 0xb541774ce9827a) (w 0x131c0728ce899d7 0x138426283b910fe 0x131a674c2d509be 0x33b627084df02c6)) (q (w 0x138c2068ce919cd 0xb9c39284df09c2 0x138407284c699cf 0xfc2554ce989be) (w 0x33a46764cef8952 0x339e67388590636 0x40c2778b5b02d1 0x22342878c4c96b7))))) (q (q (q (q (w 0x21ec30e865f058a 0x1384263813d1902 0xf22674cce709be 0x131430f859d0b26) (w 0x339c26f84e1081a 0x5a2673cce91086 0x23ac42c4ce98d56 0xc6446d4ced8676)) (q (w 0x2164421836906aa 0x3c4084807f031e 0x2d6c480816d0ffa 0x1d34355814f06d6) (w 0xdb41b7886f19aa 0x4040b44cf190ee 0x33d60a7891e99e7 0xdbc66a874d0dee))) (q (q (w 0x1fc4214cf786da 0xda267cc31902da 0x1fc42187bb0732 0x1aac67c8b8902da) (w 0xdb41b78cd50e9a 0x2e24257814f10de 0x33c44398cf710b2 0x32023ddc87709c2)) (q (w 0x1d34355814f19f2 0x21ec1b6836f19aa 0x33c448f885899e3 0x33543a686f70f76) (w 0x53c1b7836d10de 0x30ac3a647bb90ee 0xdb41648cd51857 0x24542604cf186de)))) (q (q (q (w 0x198c4468cf78a36 0x33c43e084770a92 0x53c26f836f06da 0x40c27784a499e3) (w 0x33ee070836899f3 0x33f62708cef0956 0x223467fc5071229 0xdbc66a814f0cbe)) (q (w 0x26ac6764d0186da 0x33e43fe8d010c86 0x1bac4aa8cfd10e6 0x21ec66a874d0e8a) (w 0xdbc1b687bb19e2 0x1eee43b84e306d6 0x2a5a676c5970c31 0x2ab4678c36b06da))) (q (q (w 0x24a4676886f0e92 0x33f643b836f06da 0x199443d4d0199ce 0x1f04161877a9a07) (w 0x210c0ed81df0ffa 0xc6c18e854d10b2 0x137c680861d10f6 0x339c3dd87df10ee)) (q (w 0x1adc0ad81d28f77 0x223451985070e9a 0x1eec332887b0cbe 0x21dc0c3836f06da) (w 0x16fc65b47bb99ce 0x3352680c65119cf 0x1d32682c36f06da 0x341e2608ba5974a))))))))) (q (q (q (q (q (q (q (q (w 0x12ac67dc12d19f5 0x342e2848c8e9a13 0x1e345a54d0d82b6 0x344666c88769a1f) (w 0x12a4070803f0271 0x12c2689c4e10956 0x1bea68ac1330722 0x1f7c66d8ba305b6)) (q (w 0x1f0405681cb03b2 0x9d415c82c90676 0x63c1b4836506c2 0x128427780f10ffa) (w 0x1c3437b895518c6 0x21cc308879f0f2a 0xdac441881906de 0xda40998d1298c7))) (q (q (w 0x12ac0708b8919f6 0x18a25c4c4e118c6 0x4ac3ef4c6384b6 0x21640e78309028e) (w 0x1a441a182070172 0x64c33d87fd06d2 0xfec19283370322 0x61c00188831032)) (q (w 0x38407589048327 0x67c1a1819510b2 0xdbc1b68928920b 0x115423b8c709a27) (w 0x77448287fc9a2f 0x64c3e08d170a96 0xb1415c82c91086 0x2f6c4e3836104ea)))) (q (q (q (w 0x1e7438686b714da 0x21ec26f86110f3e 0x64e3dd88891712 0x344a3ddc13d19c5) (w 0x2416308879311de 0x82c1844b8990ee 0x17441da85809a33 0xdda68dc557076b)) (q (w 0x2074255848f13ca 0x8141854cfb99f6 0xcfc3fe4d1d862e 0x33c069867b036e) (w 0x1f0405c809d0d22 0x257c29f84550182 0x20641fd86110f3a 0x9d415880031106))) (q (q (w 0x75414980b706c2 0x1c341b281870d6e 0xcac16d8d0e8183 0xb0c05c86910cf6) (w 0x9d414980c11086 0x1adc1b0836503aa 0x20641b783fb0e1a 0x61c1b880031106)) (q (w 0x6de3cf86108183 0x347442142938182 0xa4463143fb858a 0xb54522833d0bf6) (w 0x128407883fb10b2 0xcec13a8cfb10e6 0x1c3437b895506c2 0x18444e3879f0f2a))))) (q (q (q (q (w 0x20641b782930a1e 0x10041b8836b1106 0xcac5d6429390f6 0x34221fdc37106de) (w 0x148c4f446918916 0x2eb6059890c93d3 0x22141b48197001e 0x193c3118ce498c7)) (q (w 0x39407584c709fa 0x2e2c4f483c918c6 0x3944f48c629717 0x33ee2928b0d098a) (w 0x1e4c37b89271715 0x33ec44686110f3e 0x3942a384c69717 0x6640cb83310672))) (q (q (w 0x65a2a3cb8b03b6 0x21143e04b8b83b6 0x65c48680ad19f7 0x151c24983771716) (w 0x3c44e54547903a 0xdac1b785471a13 0x152a2a3c69110e6 0x318a348c52308d6)) (q (w 0x1a441b48197024a 0x318e16189c68d23 0x28c04f88430f82 0x1a4407080e502fa) (w 0x77c67d45478a8e 0xdb467b45478a8e 0x341a348c15b06de 0x12f267bc36f06da)))) (q (q (q (w 0x21da68fc36f06da 0x64c14985471a26 0x277c43942939322 0x6400783688a8f) (w 0x348608782ee93bf 0x1a7a691c2870419 0x310a692c37106da 0xb7c0ce4d278b1a)) (q (w 0x34ae4e588729a53 0x7ea696c3b907dd 0x4cc1b44d2f8d76 0x18ac4d54d3181c2) (w 0xc2410283229a67 0x182c1aa8d35860a 0x34d269bc0eb01c2 0x38430581990662))) (q (q (w 0x64c1498d3701d6 0x1e7c37b8ba281d7 0x216469ac2d50c22 0x3ae14987df01d6) (w 0xda4677848b1a21 0xc2410183229a23 0x1ff41aa8d29060a 0x255425080f10206)) (q (w 0x336c30888590f2a 0x21cc305836b06de 0x1f7c0c98d110fbe 0x3ae07583690526) (w 0xfec149c2750df5 0x34a61b08bb71a23 0x197c315890b0c85 0x53c67f8a329a6f)))))) (q (q (q (q (q (w 0x33ba69cc36f06da 0x34e443b8d3b8916 0x34de69b888d06d2 0xcc40cd8d3113c9) (w 0x199467785ff0c86 0x4b44f2419b86d2 0x66c43d8d370fbe 0x16dc322419b86d2)) (q (w 0xd540988d189a63 0x25be18e896e9a33 0x2c8a69bc6f70f41 0x188c3c64b238636) (w 0x93269cc37106de 0xac442182510c2e 0x29141b2820f0462 0x1ac19d8d390c86))) (q (q (w 0x1aac375816f11d6 0x1ce40f9870d0dee 0x42425089b50e82 0x26d616a836b06de) (w 0x4940e5803102f9 0x26be28789ae9a73 0x1f0469ec4690592 0x1f7c1b48d3903b2)) (q (w 0x222432f888d136a 0x1ad40e94d3981d6 0x4f418786f50a1e 0x223416a81871a72) (w 0x34e607588890cbe 0x34fe321862f0339 0x216448581931a72 0x21cc1b481971a32)))) (q (q (q (w 0x64c07588890336 0x242c3328d3e8337 0x22240c9819b10f6 0x19944d5419b81d6) (w 0x66c19b819c9217 0x11bc2a7419b8326 0x18862cc8620866f 0x3466263844b0991)) (q (w 0x39407688850032 0xc6c1824d399a62 0x197c348888c9a7f 0x34e443b86431a83) (w 0x642db86469a73 0x1a4443b84c70a46 0x39407688850cca 0x1324225852e9a87))) (q (q (w 0x22343488877098e 0x223407280ed1a86 0x350e16a8ba28d23 0x1a4669c862b0d21) (w 0x2d9269cc5991085 0x164430c4d458cbe 0x1bd45268d129a8f 0xd5442c82d50f42)) (q (w 0x3282689c3310332 0x14ba1f3c3e70b16 0xf9c30c86650cbe 0x112c07081b902fa) (w 0x39407684c70992 0xcc468988770332 0x255467c43e78d22 0x1ad43744d138e0a))))) (q (q (q (q (w 0x21640a388eb03a6 0x269c439819906aa 0x3840c384c709fa 0xcc419d80e501da) (w 0xd5457187fc8333 0x1d3437588eb10b2 0x341619d836d1a0a 0x21dc68284ab10e5)) (q (w 0x1f7c07680e10332 0x64c0cd869107ce 0xd82075c0eb1112 0xb0c1b241939872) (w 0x66e10b8a448333 0x17044818af90ae1 0x17ea1f3c37106da 0x146c67b469185aa))) (q (q (w 0x33de2c5861895f3 0x1862682c6f71a85 0x162c43f4d498cc6 0x131403284c69a97) (w 0x353e1e084ca9a9b 0x1dc46a8c70d14cd 0x21fc2cc88431a4a 0x32a443d4d538b16)) (q (w 0x35563b687b10cca 0x187c18e89b50fbd 0x26d449c8858936b 0x35662458d4c9aaf) (w 0x22342e08d550af1 0x18641b8836d0cbe 0x21cc6ab8843042e 0x1ad437a4d559ab2)))) (q (q (q (w 0x355e0a38ba303a6 0x22342e08b530ae1 0xdc41b686190cbe 0x354c0758d5509fa) (w 0x89c22885dc9aab 0x526adc5850b02 0x132426584450922 0x16c03183f11362)) (q (w 0x356c32986189abb 0x16142c080630996 0x355443f83c50aae 0x13226aac0eb1aa6) (w 0x76c2a64d5b80c6 0x13f40ad8d069abf 0x341e0c3836f06da 0x34026b0c65f19ed))) (q (q (w 0x28cc2838a4d0f66 0xfc2680c36f06da 0x23c466a4c6198c2 0x34046814d6387ba) (w 0x21dc6b08cf7111a 0x4242504d019aaa 0xc1a681c36b06de 0x13f42a44d65840a)) (q (w 0x156c30c4d6788aa 0x31fa48ec91d0962 0x14cc1338339066a 0x154426f8445033a) (w 0x152219ac0110a9a 0x103420484df08f6 0xf5a299cb8b03be 0x2ab4683854908aa))))))) (q (q (q (q (q (q (w 0x14cc3ef8cd50e92 0xdb41e68665066a 0x21ec008836b06de 0x315c32c433590ee) (w 0x2be444645338caa 0x11ac00a84e30a66 0x2214683854908e2 0xcd4437887b030e)) (q (w 0x21ec332887702b6 0x138e5438770866b 0x17041f385790be6 0xf9e10b837106da) (w 0x34046aa833501d5 0x15e61c78562866b 0x33f232ac2171351 0x187a4d4c3351aaa))) (q (q (w 0x31fe18e8af98b32 0x28cc5068507194d 0xdbc1b6865f111a 0x340443f83351352) (w 0x33c219acd5510ee 0xd0c17747278e4e 0x2222506c2d51353 0x28ce19a8905920a)) (q (w 0xd941b082970525 0x2afc5d181cf05b6 0x1bdc38688831032 0x2efc68842938d6e) (w 0x220c40c836506c2 0xa4a14bc6f70e1a 0x269c4398b5b1a06 0xdac308879512aa)))) (q (q (q (w 0x3c45198877030e 0xcd444486ab02d2 0xcd444481b70fbe 0xa4e2458970836f) (w 0x6da5adc5f319c1 0x12aa0dbc7df028e 0x33f62458cf18252 0x343a680c4df032d)) (q (w 0xdc41b78d0385aa 0x132c27e80c09a0f 0x1e7c393886f0776 0x21dc0db81610c22) (w 0xcd444480eb1466 0x6de2ff86428183 0x35320cbc011032d 0x65c27080111a02))) (q (q (w 0x20646948364832f 0x1c3437b89271106 0x18443cf87950f26 0x35644394d0199b6) (w 0x21ec330888d1a02 0x3532680c19f10ee 0x6e43214d0f8bfe 0x1f7c6878d010a9a)) (q (w 0x21ec5198877032e 0x3ac19a88890182 0x17cc3d9864e832f 0x51c0e98d570d6a) (w 0x65c27e8525111a 0x30443d81870fbe 0x191a0cbca3310ee 0xce46984335967a))))) (q (q (q (q (w 0x148c0ce80150662 0xce6008888509be 0xb242b8898b0bd5 0x11d444687c10b82) (w 0x15342a5866108aa 0x22141b68b8b002a 0x21fc1e0801106e2 0x1ad60b084cb078a)) (q (w 0x353259ec3430f55 0x65c19c86b509c2 0x21ec0758a3310ee 0x337c49040c18182) (w 0x18445938d1e81d7 0x11c41c583ea832f 0x1ad65ed81c48673 0x28ce3088d370f3d))) (q (q (w 0x2fa593c12f197d 0x51c1b082b707f6 0x40c3fe81dd0f82 0x1aac35b89550942) (w 0xdbc3cf87950e1a 0x10041b580051106 0x1e7c0a38ce8800b 0x124c07740bf8c26)) (q (w 0x3be0af811b05c2 0xfee49789cd0029 0x12aa497cbfb1a49 0x544ef49cd891e) (w 0x21fc497884293bf 0x277e44289de925f 0xfea5c5c1611a9d 0x2340b083bb0672)))) (q (q (q (w 0x16342cd892e8673 0x221419c8b8887f7 0x2fee1fd83f2925f 0x17f42724d0188d6) (w 0x147c1b4820b0ace 0x277c06080ef0922 0x34461fd892f1a02 0xda417084950c11)) (q (w 0x155c2b3820b0c5a 0xfec1f78d110796 0xfee4978d0113be 0xfee1fd847117f5) (w 0x3be1b480ef1711 0x24bc06083fb0726 0x2e2624789ea87f7 0x24bc1fd809901dd))) (q (q (w 0x1ad43fe40ef8182 0x1c344aa84a10206 0x18443cf8795000a 0xfee060836b06de) (w 0x1f7a35ac5570acd 0xdbc68480ef07f6 0x335c43b43fb86d6 0xdbc1b68ccb125f)) (q (w 0x1f7c1fd8873071e 0x147c4eb40ef81de 0xdac1b789ca87f7 0x1ff41aa81c497f7) (w 0x2fec3098103000a 0x122c49740058182 0xdb400288730956 0x2ea4446400586de)))))) (q (q (q (q (q (w 0x154427e813d0cc2 0x1f040ef854b02fa 0xf7422a846700d6 0x1e4c3ce8a6d18e2) (w 0x21bc1b5836d0c1a 0x1600287df01de 0x3c409780bf0fbd 0xdbc00280f11a56)) (q (w 0xdbc684400586d6 0x1f02077c87306d6 0x148c4ef492f93da 0x13f425c88770a3e) (w 0xdb44978d170a96 0x2c449749df86de 0x70c0e2833b13be 0x128408787fd03b6))) (q (q (w 0x1c344aa88ef14da 0x1e543c9879d0fbe 0xdbc3088cdb0f3e 0x21cc42c80c106d6) (w 0x272a077c00501de 0x24be1b5836f021e 0x70c19d842913bd 0x30409484b1038a)) (q (w 0x1e4c477879f0e1a 0x3bc308879d14da 0x3bc5d187de81df 0x18443cf86f705aa) (w 0x33ea077c00510b2 0x1392077c0ef03ba 0x196a4e5c5210c62 0x21f232dc445088e)))) (q (q (q (w 0x18443cf89df8e1a 0x216407787fd17f7 0xe3c1f44005800a 0x12a42ff863e81df) (w 0x1522680c4210846 0x166430c4d098cca 0xc7c68bc6651a23 0xb146264d1f8c3a)) (q (w 0xb041628c649a53 0xe00188831032 0x216418c83e71085 0x1430c888898cb) (w 0x1dc437b8abe9a57 0x1f7c42182171a4a 0x2162698c31b0632 0x34943b886f7148a))) (q (q (w 0x22246418d31042e 0x34ac4468d39000a 0x2222692c0051112 0x34c669580050b32) (w 0x1bdc698819b1085 0x34942e085710ee2 0x2224632837106da 0x17aa632cd25000a)) (q (w 0x1872692c2c908ce 0x352c002888918ca 0x319600288891a56 0x31920b1c00b02c5) (w 0x1600288890cca 0x11ea632c4911a99 0x164c30f4d2b83be 0x1dbc5368c709a63))))) (q (q (q (q (w 0x284c383476f8ae2 0x352e18e861c9a73 0x17aa6a7cd530c31 0x35046a74d53858a) (w 0x2bec6ae8c429a83 0x221418c85571aab 0x35762c888770772 0x1784614c6f71851)) (q (w 0x2eac626830f0a7e 0x2ee44b584fd027a 0xb544da88730916 0x5946ae8859063e) (w 0x197c446800510f6 0x21dc58585911a9e 0x124c4b54bab9a82 0x16441dc8d5492d7))) (q (q (w 0x25bc6aec5571aab 0x21dc4428bab0fbe 0x122c50548859a82 0x21644da88731757) (w 0x210c2ce861f0632 0x21dc442887f07ce 0x353c32f888d1a82 0xdb42e0876e87cf)) (q (w 0xc186476f86e2 0x2fe42f585f30572 0x249c3c48ce70c9a 0x1ca438f8a6d0dee) (w 0x118c3b7887f18e2 0xf9c002887b10de 0xe6a7865f111a 0xc3a1f3c9490ca1)))) (q (q (q (w 0x2c406a4885827a 0x33e40a38296936b 0x1e7c1b5887319b6 0x21ec308879512aa) (w 0x2eac0018889000a 0x1c9c4378cd910ee 0xc444800510f6 0x31c624589ea852f)) (q (w 0x131266cc5090a75 0xc4824cdb8792 0x12642778546920b 0xc444800510f6) (w 0x350609789a68a8f 0x18443cf870d17b5 0x35a600188891a9f 0x192431482b704b5))) (q (q (w 0x199c19e83410f82 0x714321836103b2 0x100444188191ad2 0x1ff468386230182) (w 0x3c43cf870d125e 0x18443ca89550942 0x1f7c5d5887306d6 0x21ec393886f052e)) (q (w 0x21dc0018889000a 0x33ea12dc36f120a 0xd5409381c503b2 0x96c42c85470ffa) (w 0x1f7c5d588730182 0x21ec393886f052e 0x21dc0018889000a 0x83c11b4003920a)))))))) (q (q (q (q (q (q (q (w 0x30624884c6800b 0x7162b38d230ac5 0x4745c4425b8c06 0x10060468182852f) (w 0x18722a3c51b0971 0x198449146298cbe 0x1f0609783068e4f 0x1f7e01b803f0301)) (q (w 0x14ba40cc32f0c8d 0x13f42a549058812 0x81408d8306925f 0xa16142820c99f7) (w 0xc42683c3550611 0x643964d239232 0x35a64548015001e 0x35ae08d812b0e59))) (q (q (w 0x132c26383c518b5 0x35b615185dc98b7 0x35be10282df0605 0x35c620f84d10805) (w 0x35926b9c0410419 0x27d46084d7581e2 0x44433b4c1184de 0x6439b4d7781fa)) (q (w 0x35e63f7800f002a 0x521fdc49107f5 0x2c626bdc46b08e2 0xc3a58cc6030bfe) (w 0x23d40a78d7d9232 0xcbc1374d7f91de 0x3606321863f0516 0x360e07182f905c9)))) (q (q (q (w 0x31d23c3c78705dd 0x119429f4c758922 0x12040a48b2a9b0b 0x16ee2dd85689657) (w 0x23bc18880550979 0x5743cf87930dee 0x362628389e09b0f 0xb142ba876916e5)) (q (w 0x7942c588310746 0x293446f476983d2 0x24840ad8d8b8dea 0xc744f888109b1b) (w 0x2a1a4f8c1e703ca 0x20826c7c1e703ca 0x14fc3dc8463013e 0x6046c7876514ea))) (q (q (w 0x20426c7c50713e2 0xb2416287b9013a 0x363e0788d8e9b23 0x30126c9cc051021) (w 0x32840f04d9583ca 0x28c2c9808b012e 0x365c6ca88109b2f 0x6046c8806b0c3e)) (q (w 0x20a24f8c0f113e2 0x20424f8c9f11b1e 0x197c41e4d8f8b32 0x199441649f193e2) (w 0x263458249f193e2 0x25c6c94d9583ca 0x3654414815f03c2 0x364402c806b03ca))))) (q (q (q (q (w 0x20b42878d289b23 0x204432f8665107a 0xb243dc4d29863a 0xd841a187f503b2) (w 0xc4c47a870306ca 0x2d5441847b983ca 0x7944b785931042 0xd945018b728feb)) (q (w 0x143c3fa8811058a 0x199430f883d105a 0x1ee40c247f58cbe 0x1ee609e8d291b22) (w 0xb1419d88db1021 0x57c0f08c4d13fe 0x143c3fa882902c2 0x197c332883d105a))) (q (q (w 0xc6c09e81e703ca 0x3c44f887b9102a 0x12ec49d88e083c3 0x5a23dcc51b1322) (w 0x249c65447f597ae 0x2646605816891b7 0x208403f86cd1781 0x118c50b49f18b2e)) (q (w 0x34c0df80ce9407 0x285e30a8838837f 0x2d563088bc702dd 0x1fd23dcc1490f71) (w 0x25b425d4bc1827a 0x2f1e03c816e92db 0x794605ccdf0619 0x320441c4d2983ce)))) (q (q (q (w 0x34a441c4d919a52 0x36466c8831b1a53 0x20e25b9c2c516e5 0x1db42b94c0b9816) (w 0x364e18685c10de6 0xc426cac607060d 0x7946cbc61319ba 0x19946054d9983ce)) (q (w 0x3662605c1e703ca 0x36666c887d7028e 0x366441c8c0b0c31 0x36642cb88389817) (w 0x2b043644d9b9816 0x366c410807f046a 0x36443eb81e303ca 0x36460a783109583))) (q (q (w 0x20e46058ac11b1d 0xc643104ac19b32 0x293e52784ba9817 0x2ac26c7c8f519a5) (w 0x2b345b94d998412 0x287c60588110de6 0x30b26cdc1e703ca 0x118c53889f117ee)) (q (w 0x1f5c2cb882100fe 0x366c414861d0636 0x79460588110c32 0x28124f8cac1105a) (w 0x27c46944bf78c06 0x366e19d864493e3 0x11a42f687670b62 0x197c6944d9d8592)))))) (q (q (q (q (q (w 0x2dcc40849f193e2 0x1e4c30a88390632 0x20e637988f5159a 0x334a5ecc55717b1) (w 0x7946c948399072 0x334a0f4c1e903ce 0x34c44084cd38de6 0x208423185eb058a)) (q (w 0x20b466987851616 0x2b044168ce71582 0x20e40f488311a52 0x15ca0f4c9f1107a) (w 0xc6c58f483196a6 0x27c618d861c9073 0xe6a560ca1d0c99 0xe745b04b53884e))) (q (q (w 0x198c30d4b61827a 0x79c0f28a1e99a7 0x79c0f28d909b27 0x367e3d6864e9b23) (w 0xfca6d0c44d078d 0x1c5c1d74da38846 0x2e6e2768b9a9b4b 0x2dcc531ca630d91)) (q (w 0x1da44104b739022 0xbc40f087d68ed3 0x20540f181e715b2 0x199430c482183d2) (w 0x33fc3da8d889b4f 0x20f46c8814f0dee 0x369c41686190cbe 0xc344b486ee905b)))) (q (q (q (w 0x20540f181e703ca 0x1f5c0f081e383d2 0x16640f0c619105a 0x7842cb876883cf) (w 0x5f20f0c1e71022 0x78450b41e78146 0x6de0db84aa83c3 0x364c47a879303c1)) (q (w 0x1da6222855083c3 0x13e2408c6250bf5 0x115429f482d882e 0xe741f7483d89fa) (w 0x269c07881e292d3 0x1b820f0c1e11052 0x208441241e39b1e 0x2dca410c1e303c2))) (q (q (w 0x79456c87d71a96 0x78441281e9102a 0x25aa0f0c82103c6 0x337c52241e382be) (w 0x7a603583e083cb 0x15520f0c1e11a51 0x4bc6b5437186e2 0x1f5e2d08d708aab)) (q (w 0x328240ac31719f5 0x16843bb48218022 0xd4e28b83528eef 0x2922412c5991271) (w 0x103429848298a0e 0xb8440a452d8a5a 0x205632f89428a63 0x1f421a9c45906a5))))) (q (q (q (q (w 0x222a4b5c8550142 0x100a50bc855011e 0x2e4a524c4e709da 0x32ca56cc1e101fe) (w 0x190c3238bcf0bfe 0x19a25b9c13506aa 0x198450d466983c2 0x328631689aa9727)) (q (w 0x348a659c4270c8d 0x12f266fc8f511de 0x33ee1d184890286 0x243e0b4890f11bd) (w 0x15ca694c3270619 0x35ae14a8a9b9536 0x5aa6b8c3a30ae1 0x50c25d4d89829e))) (q (q (w 0x5840af87309b1f 0x183463d85409b23 0x36a61d184bc9b27 0x133261dc1371875) (w 0xb741884dab8922 0x1a740894dad82aa 0x324a089c1e10cd6 0x46c0bf4c938256)) (q (w 0x143c33f4daf82be 0x36c628d89e08cff 0x1da42a64db382b6 0x36d632f8a1a8ed3) (w 0x53c0aa815d0225 0xa4414c85ea9b6f 0x330e2f88cc29b73 0x17942f582770eed)))) (q (q (q (w 0x25264a48af69b77 0x30e616a8c3906bd 0x36f603180670995 0x36fe02c805d0995) (w 0x192a6e0c3b915fd 0x12ea6e1c6250a22 0x19326e2c1490a26 0x1c741d74b5b96b6)) (q (w 0x144428b89949b8f 0xb5c4744dc983c2 0x11d4237800e91d3 0x37362dc863e9b97) (w 0x5b26e7c603095d 0x105c29d4dd18292 0x7840c54dd38a7e 0x1e3e0f0878e8317))) (q (q (w 0x19aa511c1e11445 0x784336466b83c2 0x28860f08a208cdb 0x29e233bc1e10ced) (w 0x78433a4a7983c2 0x1b6e0f086da8ceb 0x2a6236ec1e10db9 0x7843394a9983c2)) (q (w 0x19ee0f0867a8ce7 0xaea4cac1e11329 0x78437d42bb83c2 0x306e0f08c1a8df7) (w 0x1a5e6c1e11799 0x7845b3400783c2 0x31b60f08c6c96cf 0x1e1a21cc1e10871))))))) (q (q (q (q (q (q (w 0x7846bb478783c2 0x35de090871a83c3 0x222a6eac46312c9 0x29826ebc119024a) (w 0x87a6ecc50f156a 0x1d42362c6750d8a 0x37764168ddb8db2 0x74c0ea804d0ced)) (q (w 0x3e608581a301f2 0x6340e9804d03a9 0x3e441680fd03c2 0x100c36986af0e9e) (w 0x14ec29f8dd30866 0x257c38186b30b46 0x16345ec404d8e16 0x42e33a86da81f3))) (q (q (w 0x1320d1c1590975 0x189c6ec83610006 0x143c32889d50c9e 0x1abe0848a60809b) (w 0x100a416c20f0499 0x301c3da4bd983c2 0x1a22026c04d1bb3 0x1af2344c0830cd6)) (q (w 0x276a6efc1fb0cea 0x118c2f54de188c6 0x13fc2738c549bc7 0x379e28386509bcb) (w 0x1d4a487c14f121d 0x22fc00c800f002a 0x37ae33b84029bd3 0x37b622b839f07ad)))) (q (q (q (w 0x18fa6f7c46314a5 0x40440146018c02 0x7b45454df18212 0x5846df817c9517) (w 0x316c1e484ca9be7 0xbbc0148dde9beb 0x99c1ac4df785da 0xf142c24df984ba)) (q (w 0x3640894dfb844a 0x141427f872e8227 0x34861a18d209bfb 0x12c26ffc37d1bd5) (w 0x29ea700c391025a 0x1e7c3ca86eb12aa 0x160c033858094f7 0x1cbc37c83ae9c07))) (q (q (w 0x2cb60ad8b2c9c0b 0x612703c15b0e95 0x8da704c18301be 0x1bdc0cd4adf95be) (w 0x383610b8abe9c17 0x226c2d685a90af1 0x226c2cb85648af3 0x16a41198af103e6)) (q (w 0x85c11b4e0f8b5a 0x19dc2e18c149c23 0x182260ac5730aea 0x17dc6b84e1385ca) (w 0x385e2c588c69c2b 0x386647789271b65 0x161a70dc6110f26 0x53c25f4e1d873a))))) (q (q (q (q (w 0x38861078abe9c3f 0x371a59cc07f1671 0x17e466a4dc78cee 0x35cc2b14e238622) (w 0x16a41318d738aca 0x56c62642638b5a 0x3841ba4e258a0e 0x53c6264e27807e)) (q (w 0x4641ba4c4d8a0e 0x38a60ec817d024a 0x2ada715c4311bd5 0x1e7c3c986f7124e) (w 0x53c5c18cd4956f 0x1e4c477879f0dee 0xcf41a086dc9707 0x38be2e08c5e9c5b))) (q (q (w 0xc32718c09f07e1 0x1e7c37b8217177a 0x2c1a5dec79313a2 0x5745924b078746) (w 0x8b41674b258756 0x38d603f8dd09c67 0x190271bc07f0471 0x19062d485af0676)) (q (w 0x356a71cca230465 0x27445834d5b80ce 0x1b743be4e3b91de 0x38fe2e289949c7b) (w 0x33d2720c2e906cd 0x1b2c70749e393c6 0x383e16283650e0e 0x390e3d787471959)))) (q (q (q (w 0x187c18e831b04c5 0x17bc4e88d7084c7 0x118c29f89490eb2 0x1942722c5070b82) (w 0x53c67f89190f46 0x39262e08e478a0e 0x9a44638e450af1 0x197c46985ad0b56)) (q (w 0x15e630c8665117e 0x18241368d830955 0x15e445a85af0916 0x383a136c5ad0c3e) (w 0x231c18c8853042e 0x16ac33288bf04d2 0x187c13187ef0b5a 0x366c53045798c32))) (q (q (w 0x15e4434810905aa 0x9b445485a90b5e 0x2c0a131c2630fde 0x98a136c217029e) (w 0x141c29c45798b32 0x262c6b845ad88c6 0x98c2cc88529153 0x262e28788d2916b)) (q (w 0x98a4b0c96106cd 0xcec4b24b038b2e 0x197c6da897309fa 0x22d416285a90b56) (w 0x16ae581889b08c6 0x378c3c4898b1455 0x22d416288c70b82 0x234c581889b08c6)))))) (q (q (q (q (q (w 0x16ae131858b0b56 0x1e8a45acc0d06cd 0x283c57b47a39232 0x262e19d835e91a7) (w 0x1ebc2fa876b1ae1 0xe8c2e08af711a6 0x16ac64088be91a7 0x23d40cd8e168b57)) (q (w 0x299245fc35f0e06 0x1fc6294a0f94d6 0x162c2cb88c71136 0x98c2bc8853058a) (w 0x25dc1af45798fde 0x226e03083c88fdf 0x21a432082c5117d 0x15e418e831b10a6))) (q (q (w 0x98e13185ab0c2e 0x31b22bcc07516cd 0xf410645ab81ea 0x19062838e1e8c2f) (w 0x1c5633b8715070d 0x1502429ca230ae9 0x21a622e83e10836 0x10be2178cc30971)) (q (w 0xf8245fcc1b0e5d 0x11dc2a548c780fe 0x28ae36e8b689447 0x2a64581c21514f1) (w 0x12742f8864c9837 0x50c0a686769b07 0x385e2e48a989c1f 0xd7a70fc065078d)))) (q (q (q (w 0x2da429f4e4b8582 0x17ac13b85e49c9b 0x16bc6cd83609c9f 0x18543cf870d0b52) (w 0x1b6a131c263119e 0x353c32245a98572 0x233e27685408b5f 0xd0419e82b91329)) (q (w 0x12c0248e229ca3 0x15433b4e23829e 0x395633d86c09ca7 0xf5a72bc4170bd9) (w 0x87a72cc431086e 0x24fc4814e559caa 0x2d2a72dc5c1127f 0x4cc4f24e5d9752))) (q (q (w 0x398610783129cbf 0x287a731c2171609 0x17bc2b94a1f842e 0x399e2e08af71ccb) (w 0x35f2219c4331329 0x35f6477850902b6 0x18543cf87930dee 0x34be6978a989cd3)) (q (w 0xbb2592c21d1649 0x1bac1af8a45045e 0x2212117c70d0dee 0x9f42f64e6b85aa) (w 0x39be0888a789cdb 0x39c621e84310bd5 0x2d92739c1490fe9 0xb144e34e758cc2))))) (q (q (q (q (w 0x39e61d584bc9cef 0x39ee4048d331195 0x1b6636c875109ed 0x14143fa8e0f1491) (w 0x1e544aa8481093e 0x15411a4e7d8c26 0x127420a8d929cff 0x38346e34e819492)) (q (w 0x1bdc6e88b9d00fe 0x2cac25e84370d56 0x41c07b8149032e 0x1e7c3c988ef1ce6) (w 0x294a0cbc4810c26 0x5ac21b802507a2 0x940b743d1897a 0x12843cf86ab1cfa))) (q (q (w 0x184c3ca89550902 0x237c26b83d09657 0x120424f84a10836 0x210c73ec14907a3) (w 0x25543cf86ab10a2 0x184c3c988ef0f2a 0x155c6934e83832e 0x19a402283ab109e)) (q (w 0x349e1ce8843108e 0x215a742c2c90bd9 0x21341aa89790f72 0x65c74181030ff2) (w 0x19dc74084029d0f 0x3a1c27f816d0096 0x1e7c35588511086 0x3dc083879512aa)))) (q (q (q (w 0x120425e84371d06 0x1e4c477814911be 0x39f20cbc1970c26 0x1e4c477879f0d56) (w 0x210408488511086 0x184c3ca89551cee 0x19846994197832e 0x1f743f487f30faa)) (q (w 0xe041cf8dea9d03 0x3a1e2da85e49d07 0x1e32744c2c516e1 0x13cc6f5432b8656) (w 0x8e2275c10d09d6 0xbca3c6c0210052 0x1942745c1f50682 0x7d447e4e8d8b92))) (q (q (w 0x16e42b448fd85aa 0x3a4633b83709d1f 0x1b4c387839f0709 0x106c27b874f0ea2) (w 0xaf415a8a98870b 0xaf620f85b4856b 0x13de1a0833d1c71 0x127c250841b0cd1)) (q (w 0x6860d0835c8e1f 0x1d3e1be83a51d05 0x39fa3a8c62d172d 0x38e60ac84bd0096) (w 0x17b273fca790ee9 0x107c72b4e83883a 0xe41424e578db2 0x395a142c5690073)))))))))) (q (q (q (q (q (w 0x100a72bce7109a2 0x12f2741cb691d06 0x1ac11b4e9382b2 0x7d41a382f29d2b) (w 0xe9403883dc868f 0x3a661d28e929d2f 0x13aa74dc5fd0ac5 0x174c5c944eb81f6)) (q (w 0x2dd60aa8b749d3b 0xd8274fc2c50bd9 0x98c1374ea18356 0x27d613189f484df) (w 0x289a1a8c26306a1 0x98c0074a2784c6 0x561318014801f 0x1e9200cc2630031))) (q (q (w 0x98c5fe47a584c6 0xce6131833897fb 0x35526c0c2631b01 0x98c6ae4d5584c6) (w 0x35ee1318d7a9abb 0x372a608c2631821 0x98c5454dcb84c6 0x100c20a854084c7)) (q (w 0x2a2e01580030cee 0x7f2195c2db0655 0x3a8e119827b84f6 0x2e5a752c00f0ead) (w 0x1cd2753c47108d6 0x3aa60078019002a 0x65e73b81970fb5 0x21b43f981091391)))) (q (q (q (w 0x78416a8d869393 0x364c5cd8dee9b0f 0x18343ce895f06d6 0x6400a8ea49bdf) (w 0x3ab63c285e69d57 0x3abe00780190e35 0x35966b282df103d 0x29e26c3c4811b0d)) (q (w 0x3dc5b3816d1c46 0x1aac37b8d870fba 0x100c3c988ef0f3e 0x13fc28284151bfa) (w 0x2b40214d878056 0x19dc02584bc9d63 0x120407b8e0f02da 0x383c20a84029c1f))) (q (q (w 0x23bc3cf86ab1b26 0x12740158bb10f26 0x1204306879512aa 0x1541894bb1990a) (w 0x2dd472984bc9d67 0x394e201815b160a 0x159a75ac5190a26 0x1ad275bc3090c0a)) (q (w 0x9cc1af46b58b1e 0x3aee1768df71d73 0x3af619e83410db5 0x3afe3f4810910c5) (w 0x2e4c5b285d31b01 0x3ace7598dc69d83 0x198431587d91d81 0x141427f8bb09d87))))) (q (q (q (q (w 0xd5444783089763 0x127c0158dee911f 0x184c3ca8955093a 0x37be27f85050902) (w 0x3acc2f2856f1609 0x394c3a78415083a 0x1e4c477879f0dee 0x127c015879b0f0a)) (q (w 0x184c3ca8955093a 0x19a2759c4b70902 0x3b0c3f583ab1b52 0x13f425b8eb307ee) (w 0xac3c988ef0fe6 0x1e544aa849d093e 0x24a43f484810c26 0x3ec3c988ef0006))) (q (q (w 0x127c1738def1d02 0x1204309879512aa 0x57473f85b49253 0x39c425e85e50582) (w 0xfd421b8431087a 0x37bc74080fb1252 0x1e1424f849d0056 0x1e4c3cd895511de)) (q (w 0xb9c24086130f2a 0x166c75b49298006 0x201c44a820506aa 0x17942df8b929bdf) (w 0x1d3c20a841d1bde 0x1e7c37b84fd1ca6 0x1e6c3c2879311de 0xdec24f802b01e2)))) (q (q (w 0x184c3ca8955093a 0xc66a85130902 0x40c3c988ef1762 0x1e544aa849f01ee) (w 0x223a5d8c4810c26 0x1bdc407814f040a 0x10dc66a488f8f3e 0x3c4081888f1762)) (w 0x1e4c4aa88ef093e 0x120449486130f2a 0x197832e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(2,1333157302144147464),(3,207993875794555023565875363844),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(23,126033025614159698469126149),(28,98967322140813),(38,69825498415157),(41,1612345298024325127),(47,13825794191),(95,8120377364),(96,122060489285782),(117,8120885301),(119,1044952225498603718),(124,130857387614409),(133,262463237744553761983627837444),(137,163423802254450953630540414980),(139,1261054627659587589),(143,846777897163399315),(177,83573018247301),(197,262466865186185465618499870747),(201,4026941462),(203,3671492510118523009698472009588821),(204,21475172369),(205,170431214952489),(208,1441178270984003605),(209,1540282755446358023),(210,10551960999658220920854),(218,102265387180181),(219,140751784083604),(223,62870636581021727692275848),(226,8560307171481238175876),(240,15089819494550180372486),(241,1040449724912705683),(242,8120606758),(243,7416352313939464470676),(244,1477255999693332548),(253,1315075283132653572),(254,1315079681447600132),(262,810742502202318980),(271,10847144907794660253702),(276,105014636109975),(277,126455515504774),(279,1950091627557437481),(301,8560239617486827618436),(305,1040433780048076967),(308,9187550532977523703905),(310,38387195193903562189250585),(311,102266259734690),(317,1315111018065862660),(320,1153022671824756909),(322,8707881124070914588813),(329,118211795853513),(331,117111478493331),(333,15680227885003563122702),(346,1783483730447704105),(347,21475221521),(349,1819512527466668073),(350,200118431883308),(370,102266662445202),(373,1387141674136010772),(379,136904768299161),(405,1860040527677202491),(406,15385134029617613914138),(410,1153045213423829152),(411,9445746397715132317841),(412,1013428127148482695),(419,11363433064927097757716),(424,851279847053607069),(425,1860056470931497033),(436,80273342496835),(440,27381252195),(441,887298196832829572),(442,896305396087570564),(443,950348591616016516),(444,124804368744580),(450,17614218285756137224411465109091876868),(451,1459212463857246212),(454,1044947826981871749),(461,954875284611965060),(470,12027664488512367419398),(471,12027736546106405347334),(472,12027736550504854511622),(474,9408884439714182586569),(483,963883583378350214),(484,1035941177416278150),(485,1035945575865442438),(488,56831393532348856878730946588411346964),(492,6936696433976766767237),(499,572017632325910608),(509,123709756727450),(512,7416419867933875028103),(513,15053020595190753755202),(515,923326993851793540),(517,932334193106534532),(519,986377388634980484),(520,119860593524899),(535,115465033918152339079438415),(537,2251609936497483573855380341899308),(540,68623971410887647106870234372484120620),(541,486428896494166033),(544,1544795152240623686),(587,981902380739747986),(619,1531276106215890964),(625,24092491814),(629,262471398990104467994314973190),(635,402911936794586906575333554695848488747012),(662,139653010940118),(664,99517144965267),(665,9445881521098660233422),(675,1540300897388216390),(682,815235655193903188),(700,14647043593583743655945),(702,1153058409375146137),(703,32988906012708),(724,1819512527466668076),(725,3456759802610970293228242346074146392454111236),(726,12987079838376689066057),(727,16779149433),(730,200118431744044),(733,1017926228882333860),(743,13503584176538181550126),(748,139654017630414),(749,131407076245678),(750,139654017433774),(765,1878068121400131634),(768,17181802675),(779,810742502202318997),(784,140754199969961),(788,17114800312),(794,1017933926738911410),(800,12618144956902162350105),(810,4685936918815998263337),(813,1153061706366836926),(820,22972247214609227875139588),(821,1751936540138848260),(822,1769950938648330244),(823,140754603065534),(824,3449113),(825,1751958533056086060),(826,1823994134176776196),(827,1842008532686258180),(828,95668787273862),(829,1769972931565568044),(830,1044959372659425413),(831,139652338819167),(832,810733700538114069),(833,1540278906014556182),(834,176478864670768),(835,270242367599198216),(836,178283314408939000453610389508),(838,3350793),(839,3318029),(840,1878068121400131637),(842,3318031),(843,3350799),(844,3481873),(845,3547409),(847,1612345298024710185),(850,3375152),(852,3514649),(853,3547417),(854,3318043),(855,382838957232504857),(856,3547421),(857,3383583),(858,127006747730084),(859,3547423),(861,3252517),(863,3350821),(865,3252519),(866,252559716987521837668862312452),(867,3350823),(869,3449129),(870,163279154626568),(871,2695465),(872,3547433),(873,14352044320389790793794),(874,14499618272979467206722),(875,2629913),(876,262472305979671133941301526556),(877,1819512527466643500),(878,1842030525603495980),(879,14942340130748496445506),(881,20737073190),(882,3449141),(885,3547445),(886,122060220833942),(888,3449143),(891,3547447),(892,3252551),(893,32038784983802034472189980),(895,3350845),(896,80273342496875),(902,3547457),(903,6896229739833882389283882276012036),(905,3318087),(906,25390246427791075900964868),(908,3318109),(909,756685010740740136),(913,180876911181872),(914,12081062043),(915,17114693857),(917,900800198816596040),(918,954843394345042004),(919,14610298737421724516418),(920,1143994578694602878),(921,963850593599782998),(922,1035908187637710950),(923,684627416702812184),(925,1544788004811014224),(927,3514709),(929,2892119),(931,3449175),(933,3800421137436423536662),(935,2150158273491421285300415744196626),(936,1144052307887489150),(937,1008886589873487968),(939,810728206269186100),(944,1261037034399662085),(945,657604719426961424),(947,8120664112),(948,140752589545632),(949,3449191),(950,3481959),(951,900789751375331395),(955,4021795574921199894572),(957,47832312971293),(962,3481969),(963,51177427936563469212387987540404125700),(966,1333091880732368901),(967,51177427936563469212387987541813526534),(968,1117012568181407864),(971,3088753),(972,3468402264857574031380),(976,20804460594),(977,1725066680080195606),(978,1148541615004549255),(979,140754267513005),(980,1261048029516038149),(981,66524480446484),(988,69827109249049),(989,10134429749),(992,7859141737249454194841),(993,991292),(1003,15053034108739421585474),(1007,887310291930628229),(1008,66524010643485),(1015,25703186480),(1018,66522131382292),(1023,7859069664260307075112),(1032,15385156568508619440178),(1034,17114800316),(1036,140753327612091),(1037,8486403092793753395252),(1039,140754602934458),(1040,1035946125218201747),(1042,16711590057),(1044,572010484829126678),(1046,6789194545579271716903),(1048,4685968447312663134246),(1051,1035926878865449012),(1052,136904701288601),(1054,193529013477473),(1058,991249),(1065,487301963791058876397327476192998517260292),(1069,7859263343234412232836),(1076,12987985061900783788040),(1080,47832782774292),(1082,572008835561725974),(1084,207265190248496),(1086,21475270685),(1088,1445681871416770596),(1090,20804984882),(1091,14094443002827449352319),(1093,1116972980930379896),(1101,1035941177416278159),(1108,13614192578988086059081),(1114,270242367599181832),(1119,5679337159514763458467752835358745),(1123,12101424440460393652249),(1127,1585320400853270605),(1129,4686022490507923087433),(1131,12618036868861838114889),(1132,2892057),(1133,227057674805345),(1134,6936804533563372576901),(1135,1540282755446382614),(1136,210015244501075),(1137,1265563178176659478),(1138,3468379737509561810952),(1139,1540284404713701401),(1140,11363577188362718978073),(1141,1387155418501259289),(1142,1148536116574019782),(1143,3383639),(1144,2810185),(1145,3800452665382795550742),(1146,3383607),(1147,18857902102),(1148,29138736037908),(1149,46732801155094),(1150,51509734935509093717681610144325091332),(1151,1071984270166614182),(1152,153937466564628),(1153,210015244730471),(1154,1144037465621381325),(1155,7859263343236157448361),(1156,1153061708313116883),(1157,1126036811141259421),(1158,8043501078399339872396),(1159,423386199433093140),(1160,20804755478),(1161,1720545490481430550),(1162,188574767759382),(1163,9150274186628532469809),(1164,1540282755446104086),(1165,193520556761168),(1166,140754200207508),(1167,20804182038),(1168,20804460597),(1169,17181958380),(1170,31133234447846165530722324),(1171,3383679),(1173,188022327517254),(1174,8523538517),(1175,123709018079327),(1176,968391031363379333),(1177,126456656355462),(1178,17114800364),(1179,1062948476562636852),(1180,136904768397481),(1181,3137657),(1182,117112082702489),(1183,14094924830807067254854),(1184,2531388),(1185,17181958332),(1186,2892087),(1187,69825498669141),(1188,4686022490508124471376),(1189,833250051756556328),(1190,17114800360),(1191,64987179143083960426365063),(1192,2941271),(1193,1400652473018236948),(1194,3416405),(1195,2892117),(1196,1049422284114690072),(1197,1062973770363863209),(1198,8560329705974398525606),(1199,3514721),(1200,436900847075950640),(1201,176478126587984),(1202,436900846270644272),(1203,1724931989905834064),(1204,1044945627622998087),(1205,9150490359409638965264),(1206,115465033918161135642271766),(1207,136902687924377),(1208,117112082899145),(1209,140754603049148),(1210,999917328266346631),(1211,3137857),(1212,17114603708),(1213,118211593429015),(1214,3355836454),(1215,6825997952935096811548),(1216,170427658133519),(1217,170434436153382),(1218,169328347742228),(1219,1657462114442936368),(1220,3137905),(1221,21476384816),(1222,2547760),(1223,9371635122109512581172),(1224,32987026735124),(1225,66526963810396),(1226,262470492037476332793191841836),(1227,1153031468118638664),(1228,1261048031395127301),(1229,959370087072440467),(1230,3579091736498750930966),(1231,7933005284632488460420),(1232,17181917245),(1233,3088693),(1234,66524010545172),(1235,14430150804),(1236,1387137825643929620),(1237,140754267054237),(1238,2891824),(1239,69825498578992),(1240,1044947826982305928),(1241,3416373),(1242,62871706577752443885592712),(1243,3579082728199984545812),(1244,20737130544),(1245,140204444549304),(1246,180871340670984),(1247,1044936279962443912),(1248,3449209),(1249,6493974569610130817105),(1250,7047444454062500708488),(1251,991280),(1252,628927947227233556448997449810),(1253,1148541614736162970),(1254,14295400595),(1255,8301741982433502462088),(1256,3383655),(1257,9372067487466761732136),(1258,210015244525659),(1259,122060489244826),(1260,1531270607113969684),(1261,572017632124469296),(1262,1126021967331434643),(1263,29058572317),(1264,14094852773211955453974),(1265,47832782774297),(1266,14295400581),(1267,1585328098240086065),(1268,1013428127551512736),(1269,117112082866324),(1270,21475328017),(1271,21475328041),(1272,140754199945369),(1273,127558516768877),(1274,103915527094429),(1275,117112082432133),(1276,9187433413538822389784),(1277,11363577184513824161817),(1278,14295908557),(1279,4026941478),(1280,7416419867934143488133),(1281,436899746289336328),(1282,1044959372659728548),(1283,1387154318989631508),(1284,1333156202632519718),(1285,14295908553),(1286,169328347684884),(1287,3579082721599223398408),(1288,4686022485559650959430),(1289,3449161),(1290,3579091732649990455304),(1291,74960817064825511073480744),(1292,3579091732649990471688),(1293,140754603065566),(1294,3137847),(1295,1396172515172565033),(1296,262468981064678267941168398340),(1297,1013431975439237265),(1298,95668719894569),(1299,103915996954786),(1300,53332622835772),(1301,262472608100405034161413668908),(1302,136904768397465),(1303,227052506890262),(1304,169328817643556),(1305,8120885298),(1306,25692699261640218597556232),(1307,124259512500402),(1308,193522570109008),(1309,127558517104836),(1310,139654017376430),(1311,127558517104804),(1312,124258908332179),(1313,1878109352683544596),(1314,20804182054),(1315,572024229395677264),(1316,123314344747336099095494722),(1317,109413085282471),(1318,3514711),(1319,3468379744108309430294),(1320,391858252255797268),(1321,262470492037476336092465086468),(1322,270242367599198228),(1323,16778756269),(1324,5704687641),(1325,9187550532977523703934),(1326,828761849185075333),(1327,3221536790),(1328,32988906012692),(1329,19931766822),(1330,193520556802121),(1331,2621481),(1332,9371909852130196578344),(1333,194065480187912),(1334,3514697),(1335,24181209932205710035435528),(1336,3578997151558109806600),(1337,53332488560700),(1338,193520556818449),(1339,3578997151558109700116),(1340,1787965337157812228),(1341,13909259409475521249300),(1342,3579091736498281168918),(1343,1261030437330010129),(1344,210015244730455),(1345,153941761531924),(1346,1531305793096949828),(1347,29058547750),(1348,756683907134595081),(1349,58488181990142461720812610835634601990),(1350,1477234008990990344),(1351,12101501001654193168409),(1352,1387155418031357977),(1353,3579082725450735714312),(1354,4543769842966944693432111093366920),(1355,1477234008990990404),(1356,1783483730447679532),(1357,1612459098283761702),(1358,12101392913613734617113),(1359,3023201),(1360,486442092244631600),(1361,1589814653826416708),(1362,7379400237759766667285),(1363,3440688),(1364,176478126571600),(1365,3579082725447514095624),(1366,3481929),(1367,53332488618032),(1368,127558516842660),(1369,102767254974397362526109716),(1370,210015244501043),(1371,207266465431590),(1372,436895898468220957),(1373,227057674731558),(1374,106391670934711007672139816),(1375,20804059161),(1376,170982581944430),(1377,21542256665),(1378,2793753),(1379,12544222866021097775172),(1380,12544222866021097381908),(1381,1049455825259896980),(1382,3481897),(1383,1771072098453726330888),(1384,391859901523238932),(1385,1585320401457291293),(1386,3210102802481169088534),(1387,3394583760612538630164),(1388,14942159953224739758086),(1389,170427658059801),(1390,153933305675783),(1391,1400645875143065608),(1392,26389956968468),(1393,391859901523271705),(1394,1771072099553237975048),(1395,2693440830086247030806),(1396,8560226109437798293637),(1397,270245118056202260),(1398,118211795779732),(1399,2693440830086247030804),(1400,10920801280799883444249),(1401,140754200109240),(1402,15237506057473788264470),(1403,1720444884832018526),(1404,16711614633),(1405,136904701427878),(1406,1013428127752904902),(1407,123709756727494),(1408,140754267480261),(1409,14647012054643396198404),(1410,20804460582),(1411,108211478892378172974243878),(1412,1544774809060671496),(1413,136904701452472),(1414,1148541614467727510),(1415,4058770141607283261478),(1416,226506777952304),(1417,1153045213423935648),(1418,13577299074346180280329),(1419,1144051210187161672),(1420,1062965523690987669),(1421,1153045214363574432),(1422,828750302635278469),(1423,16711999672),(1424,6936804533563037032601),(1425,9187325324955051303045),(1426,1612476689999912967),(1427,117111478722713),(1428,4464575988282216226838),(1429,2454434034650137020804559576178708),(1430,66526762426453),(1431,936859236700323909),(1432,124257968619629),(1433,1035944471051493460),(1434,1044962122310688903),(1435,1022420481855627428),(1436,12101951365465422241817),(1437,1022418282630906004),(1438,66524010487828),(1439,1148541614467629206),(1440,12101424440460393652241),(1441,3800421137436624863254),(1442,628938225310642838764070944790),(1443,69826371108912),(1444,572013783363846192),(1445,3375225),(1446,8560329696077853819015),(1447,572013783833608233),(1448,1657394489109307440),(1449,1067469673342738564),(1450,66522131365896),(1451,138004548583588),(1452,1477234008990973960),(1453,1720444884764966934),(1454,3579051193653321211912),(1455,1950085029682249736),(1456,968389374981496855),(1457,15384967400829514850324),(1458,140754602934462),(1459,1787965337627713540),(1460,15053020599039849799746),(1461,1261023840260128773),(1462,193520556793941),(1463,1153061709117513823),(1464,24696938544),(1465,140751784026269),(1466,20804460563),(1467,20803952659),(1468,1531277205727518788),(1469,1585336894333083733),(1470,153933305774099),(1471,153937332346899),(1472,77078171589914098054824056),(1473,207263780880409),(1474,846776247694557221),(1475,210015244632161),(1476,117111478452371),(1477,999917328669024391),(1478,117112082702493),(1479,1148536116574019785),(1480,117112082702469),(1481,140203706294494),(1482,20804755494),(1483,1144034165945630846),(1484,202326045212752),(1485,193520556744781),(1486,153934379556871),(1487,24696938576),(1488,1261048030589820950),(1489,20804157465),(1490,188572552609814),(1491,210562785165334),(1492,227057674731542),(1493,14430150857),(1494,65894021054729772913016965),(1495,1720444884831576111),(1497,1720444882952527919),(1498,74960337607122626161082516),(1499,1720545490481061935),(1500,1040453574143418569),(1501,131404324577447),(1502,207264854622249),(1503,170427591024662),(1504,83021248274452),(1505,13208332681420103868489),(1506,13209454080476299665487),(1507,1261030437329993745),(1508,66522131382280),(1509,708183308432400696630166290438),(1510,17614157431096058850378155918396276740),(1511,1153024870847905940),(1512,210015244607582),(1513,210015244501051),(1514,1288081173763186710),(1515,2302073),(1516,2150158272886700134584118252052486),(1517,2621629),(1518,17181917293),(1519,12101424440460527869977),(1520,14094897809208564785231),(1521,118211795656861),(1522,108312969494662),(1523,1261048030589820948),(1524,1288056434617171990),(1525,118211794739221),(1526,1040449725718405270),(1527,1265537886321950728),(1528,968391031027835037),(1529,122060220710935),(1530,118207567093831),(1531,1044952225699930276),(1532,210015244632123),(1533,8120606749),(1534,65894390187793823386845316),(1535,12064648055249806393410),(1536,74961259944326311638704280),(1537,981902380337037398),(1538,26391030841352),(1539,3547196),(1540,999917329072046230),(1541,140754199945385),(1542,176473294143496),(1543,227057674862686),(1544,1062945181115105437),(1545,1265555480655724552),(1546,59485042142226403696183686003423232004),(1547,122060219670551),(1548,999917328870342802),(1549,2150098843603384418182525842767876),(1550,1477288984572379144),(1551,2941239),(1552,122408425186410819356295234),(1553,119688342092277903713206338),(1554,1878047779361161236),(1555,194072326029406),(1556,170982581846110),(1557,2809904),(1558,53332622835753),(1559,1008921229187940551),(1560,103366442524835),(1561,154487894032464),(1562,3579091732646768836616),(1563,70126220933327874010955926),(1564,32988905996310),(1565,7859209291242790887558),(1566,1040453574143320214),(1567,8560221605838304977032),(1568,63476206507170135196876932),(1569,8560329705973257404550),(1570,2302000),(1571,572010485298888726),(1572,7933045816477029769296),(1573,1044949476249747589),(1574,572010484828864537),(1575,56628070391830),(1576,959382182505652371),(1577,56628070391816),(1578,3579091739247865643028),(1579,131407076245695),(1580,1153061707776245966),(1581,8523395679379461947524),(1582,7564011834922329342097),(1583,69826371133488),(1584,76775608134141813517041800),(1585,8120508433),(1586,122060489285767),(1587,122060220809287),(1588,12027664488512367419431),(1589,170431214927919),(1590,421967749342159459622477478531062644752388),(1591,1477290084553793604),(1592,118211795820692),(1593,193520556703823),(1594,140202431144134),(1595,9408961004756541432034),(1596,1076488417469587590),(1597,3088737),(1598,88859811269304740122779671),(1599,16711491737),(1600,16711950520),(1601,140204444491960),(1602,544986138285875220),(1603,7416419879479216906373),(1604,75566202636138020875944082),(1605,188574767833182),(1606,233653603532848),(1607,3579091739247999860758),(1608,66526963810377),(1609,6789217058628868120709),(1610,6789122481387425898629),(1611,1657384043010195473),(1612,63778253305456582278062212),(1613,16711753912),(1614,124255820685381),(1615,69521167673658758919274630),(1616,140752186679453),(1617,50780529785106249844572200),(1618,1612345298024783945),(1619,210015244574814),(1620,210015244574817),(1621,495449291499372592),(1622,188022797295701),(1623,828750302635262087),(1624,1661888742552027174),(1625,140751247286460),(1626,7859159753297432453268),(1627,136905171460193),(1628,136905037242564),(1629,136904700698693),(1630,118211795796118),(1631,14295834772),(1632,7859128219301800099880),(1633,1720444882952806479),(1634,1544791303614152742),(1635,210563859578960),(1636,14295908421),(1637,14430150852),(1638,9445881505702812721327),(1639,1855527031841275912),(1640,3579091739248268337174),(1641,1148554809748234424),(1642,1540278906820018201),(1643,544983389171138585),(1644,193520556802135),(1645,69521425950599287018160262),(1646,3088695),(1647,1860038328989302806),(1648,8120582166),(1649,8120606742),(1650,137454457340082),(1651,136904700715105),(1652,238045945315348),(1653,169328817643540),(1654,17181909193),(1655,14295908485),(1656,117112082505881),(1657,1261037034668236822),(1658,170430141210649),(1659,17181909223),(1660,12544222866020157857817),(1661,12618036865012607426579),(1662,118211795460249),(1663,1544804497686716438),(1664,140751784255693),(1665,549505681570021429),(1666,29058572313),(1667,815249400096071828),(1668,136904298971344),(1669,436899747228958742),(1670,53332488675410),(1671,138003609215111),(1672,17181909161),(1673,11843246591219194896409),(1674,117111478526085),(1675,16711950505),(1676,118211594543254),(1677,1148545463832142025),(1678,846776247090618516),(1679,1153058408905474200),(1680,1387155418031472669),(1681,12618969113984703447062),(1682,202317522083857),(1683,3407660237952563511009048537481220),(1684,170428396429350),(1685,68009789020199388517245081),(1686,8560329699926145007752),(1687,32038674249289998237212676),(1688,136904701313193),(1689,140754602598557),(1690,8120606745),(1691,29058850866),(1692,2695489),(1693,14430150789),(1694,8523620369),(1695,9187325324955051303060),(1696,118211795656857),(1697,20804182041),(1698,140204444467390),(1699,140754200355017),(1700,140204444549345),(1701,140754199847065),(1702,122060220809351),(1703,1548409),(1704,3547177),(1705,202317522141225),(1706,9187519004480523280552),(1707,51680402161689),(1708,122060220833927),(1709,118211594215559),(1710,1121523315238314152),(1711,1153045214564425881),(1712,17114800359),(1713,26297162171447533184950280),(1714,77380661294714143546613908),(1715,140752588628049),(1716,981901280825409620),(1717,13209264929288661360678),(1718,139654017433777),(1719,846779546632364201),(1720,13208364209366475923529),(1721,8707908162161353261224),(1722,828761849185247253),(1723,64381498707634834069553192),(1724,981897982155882520),(1725,1013429776953188487),(1726,227069955678295),(1727,227055460081689),(1728,1153058956379537570),(1729,115464960131184840669831236),(1730,1585320401457192977),(1731,4203935498484687633393648006044779672922243093),(1732,1261055726097432584),(1733,1400671166997897238),(1734,51682885673013),(1735,12617996332616565071891),(1736,9371914347487110922366),(1737,66526963794000),(1738,950360688592978068),(1739,66523809234966),(1740,127558516908205),(1741,16779149373),(1742,1657462109946781713),(1743,228706942402654),(1744,1076477972109123718),(1745,8744801638765309755528),(1746,14462706763836066160646),(1747,16712007905),(1748,12618036865013211799574),(1749,999919528229519510),(1750,170430141087763),(1751,7932928713543084351635),(1752,1720563082667417622),(1753,210029673177175),(1754,140204444598494),(1755,26296571781038489540403204),(1756,202315508604967),(1757,111225234093610052337893442),(1758,122060220457095),(1759,122060220211335),(1760,1040455223679312073),(1761,1720444884026613847),(1762,1540281106178916377),(1763,252563344724350999821138575364),(1764,2576128491667288936085707345477676),(1765,1013429776952729733),(1766,17181917357),(1767,124808865546388),(1768,153937466564616),(1769,193520556818509),(1770,436900845800882224),(1771,9150292209824074612856),(1772,3137596),(1773,12876304794493026664514),(1774,2150165702038314504837535380291612),(1775,19948899517284195091136516),(1776,4685968444013859643440),(1777,1657385142522028080),(1778,3579078225700204462100),(1779,1720444884026662999),(1780,1008926177124515936),(1781,262470492037476332790507159556),(1782,12101501009351378804804),(1784,954848886466486293),(1785,8191322730618124664967),(1786,549710364806472495737670254724),(1787,6247145584145743035067464222392326),(1788,103915929854108),(1789,8560329705974398263431),(1790,119687567288493311217205314),(1791,17614096571487847391846150224063021060),(1792,117111478493317),(1793,1071984270166999175),(1794,2150187984958800258232302042628102),(1795,463918595878469670),(1796,828750302635253896),(1797,238051180060713),(1798,170431214854169),(1799,8296352363508421892837578356465668),(1800,1333122117772058632),(1801,9224389965831766179986),(1802,13208364209365737611315),(1803,14610393324560650289196),(1804,27717001303),(1805,8523817047),(1806,1071984270166507591),(1807,963883583378350231),(1808,20805115929),(1809,12618969110132251762695),(1810,69825498636336),(1811,7342691439533838475398),(1812,492749102924242514252317917318),(1813,2150170653798360943369593620054020),(1814,1842030525804879918),(1815,69825901371440),(1816,8560226109437932413073),(1817,97318457409577),(1818,1261055729318830105),(1819,10920801280799883427865),(1820,103374078441400680801665031),(1821,15237474527328594370598),(1822,1652879341253935148),(1823,2251609940426824538008949281472556),(1824,1441181021038223381),(1825,210562785665109),(1826,572013784035156041),(1827,572017632325853209),(1828,572013784035155993),(1829,21475328045),(1830,123323420585954960468557890),(1831,202317522141229),(1832,262470492037476332793393225777),(1833,56830784629252777954013929790889279492),(1834,262474118076930293647676858374),(1835,911155908990462425247439519772),(1836,1477232909882040388),(1837,1720571878760570950),(1838,69827109306390),(1839,14295474309),(1840,20805115926),(1841,170431215231017),(1842,1612356293946564646),(1843,14094924830806597419046),(1844,8120967255),(1845,20804984885),(1846,1657368647431487533),(1847,119989023840511190087385094),(1848,202316515500080),(1849,66526292156436),(1850,140202833854654),(1851,991273),(1852,12618036865013211381767),(1853,9445768893167844507676),(1854,6937425968304303818204461253468180),(1856,5608377704740800397336),(1857,8276134274198908866357629110730800),(1858,202317387923473),(1859,13578443008993101709356),(1860,24696938537),(1861,1387137825308483604),(1862,210015244501039),(1863,124257968693412),(1864,3763581683684949934084),(1865,1540278906820018183),(1866,1333140809469730854),(1867,12101455965657785245703),(1868,1540278906820042759),(1869,138004548878532),(1870,1148544913673797807),(1871,202317387923497),(1872,175928101806101),(1873,732948758863401412310371450884),(1874,65894058146388948185825332),(1875,9371959419221405409406),(1876,1035947774888738918),(1877,981897982156111924),(1878,233653603762224),(1879,8043708269822064246824),(1880,59243416400319521383055493),(1882,6937351639313267713780328000143364),(1884,175925887344677),(1885,6491133664182224201560955526725638),(1886,1819512527668027438),(1887,8264952076524132671509),(1888,77380661420840774589464738)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596662,get4 s2596662 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596662 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dd418980551515 0xc1738db7097a 0x1e7c37b84ff0a0a 0x1e744af879311de) (w 0x1e544aa849d0056 0x223e64284810c1a 0x57452983a50979 0x3ec6c98a8b082a)) (q (w 0x13fc2828003111e 0x1e744af879311de 0x1e544aa849d0056 0x223e64284810c1a) (w 0xc1a494c3551a39 0x19a2545c1ef03d6 0x153a5d8cd271d26 0xb243de81df08ee))) (q (q (w 0x2ec420a841d0bda 0x198400184fd108e 0x17ac16085b4883b 0x1dd45c985bf0bca) (w 0x24ac1e783a514f2 0x1e143c988ef0006 0x10741be86130f36 0x19844d587f901f6)) (q (w 0x120442b884d0c56 0x1e4c47784fd1cee 0xac309879b0f0a 0xc1c16987a0879f) (w 0x1bdc1e78317040a 0x127407886130f3e 0x184c3ca8955093e 0x65e0cb8481111e)))) (q (q (q (w 0x257c0018d870a81 0x255424f849d0f3a 0xf3e24086130f2a 0x1a043ea810f0fb9) (w 0x1c345ed8978883b 0x27241e78ebf0f3e 0x184c3ca8955093e 0x12f21e7c481032e)) (q (w 0x1efa340c13d12d2 0xf3c3bac1df108a 0x223e0cb850910c6 0x28c2cd868103cd) (w 0x21741be8eb48d03 0x39dc420888f0d02 0x23bc3cf86f70006 0xac1bd80f10f26))) (q (q (w 0x1e544aa849f093a 0xf3c24081970c26 0x184c3cf86f71242 0xf3e4fa8942832f) (w 0x41c0b68e231799 0x223e2408cd68d03 0x15453c810707a1 0x25544778b750626)) (q (w 0x1e543c986f70d56 0x56c44786130f3e 0x15bc3be85ce92d3 0x395c5828e0f052a) (w 0x105c20f888f0bca 0x23bc3cf86ab0dee 0x41c3cd87850f26 0x184c3ca89550942))))) (q (q (q (q (w 0x146436c841b0902 0x1424740819709a2 0x27266a78978852b 0x13cc39789690fd2) (w 0x65c2688519052a 0x1f2a14ac0030a12 0x24a24b4c1d9108a 0x21344038929824e)) (q (w 0x166c1294bb19cee 0x1d3c44a80a3040a 0x12f4107810d0942 0x23bc5828eb516ea) (w 0x1e543c986f712aa 0x2ec427986130f3e 0x1204426831702b6 0x14240cb84d11cee))) (q (q (w 0x1ad25d8c2950006 0x19842a64c85840a 0x2ec64e48bb099af 0x134427686811655) (w 0x1bdc4478437029e 0x1e4c477879f0d56 0x142443146818c26 0x19841e74b2b9762)) (q (w 0x349e1c084a0879f 0x3a642688e5309d6 0x1532275c4f30902 0xa5459586610eea) (w 0x1d4a14acbb109fa 0xa52595c119024a 0x16fc6dd429581d6 0x361e35c81fa9763)))) (q (q (q (w 0x1bea6dbc0eb10d9 0x2efc3d0836105b6 0x107c20b85ed0582 0x39f408181090db2) (w 0x1aac4aa88ef0f0a 0x1e4c3cd870d0dee 0x10dc309879f0f2a 0x1fcc340888f029e)) (q (w 0xa54446819709a2 0x223e42287d28d03 0x1424461868103be 0x11546dd4def852a) (w 0x1541d7854b0ade 0x56c58284eb097a 0x13f4240872f0df2 0x203c279888d09a2))) (q (q (w 0x1bdc0cb88c31252 0x23bc3ca89550f3e 0x184c3cd87850f26 0x215c2848def0d02) (w 0x36dc28c82951cee 0x166c1f74197852a 0x65e0cb8b2c852b 0x1d8a1d7ca270c85)) (q (w 0x22c04e80970a62 0xa56051829489d7 0xf3a300c5b70c01 0x5475746819d3a) (w 0xb41a08dde8df3 0x2cb6277880e9253 0x1f8a6dbc2b9138d 0xe046ff4ddf8292)))))) (q (q (q (q (q (w 0x1b1e363821e9bdf 0x37fe07b81070ced 0x1932529c36b14a5 0xa7c1264e0f8b92) (w 0x163c129429f944e 0xdc44084e53844a 0x65e70d819686e3 0x7ea408c5c90bcd)) (q (w 0x105c1eb427984f2 0x37bc33b83709cfb 0x321446243718702 0x21442d285a31ae2) (w 0x39fe1bd8e77032e 0x19a26bacd750941 0xa543f646698056 0x12f41ce86691ce6))) (q (q (w 0xb74477888307f2 0x35d473f889906f6 0x16942d385fb05a6 0x39dc428879512aa) (w 0x18343c989d10902 0xa560ad819710ce 0x57425e80551609 0x23bc3cf86f7052a)) (q (w 0xa5630687930902 0x40c18483551015 0xc5c3f68e7301e2 0x12042d385fb05a6) (w 0x184c3ca82050b4a 0x39dc4288867052a 0x12046814295832e 0xa540cb85a50b4e)))) (q (q (q (w 0xa5651e8582832f 0xfe640681030fe1 0x334a2fdc9511b51 0x40c3f946698b32) (w 0x40c3f44883901e 0x106c36c4951900e 0xa7e180829e99a7 0x20a2681cdef0941)) (q (w 0x1ecc7334d7588c6 0x39fe3a48a4d0eda 0x186a740c6650c85 0x339c4324e938b26) (w 0x2ac2325caf70c96 0x11d43c84eaf8402 0x2b144804eb388de 0x3352562c4810942))) (q (q (w 0xfe456b4cc5998a 0x22c4454ad78fe2 0x141c67f88de9d6b 0xd541fc89909d6f) (w 0x62a761c7f10676 0x74c32882c1087e 0x1adc3d9836303ae 0x237c3a68a4d0e1a)) (q (w 0xb2c126418b8a36 0x27b410287d109d6 0x1c3437b8315041e 0x29341e843158e9a) (w 0x1bbc37a89550d52 0x333a21fcba307a3 0x1fc2275c353073e 0x3c409382d3087e))))) (q (q (q (q (w 0x10fe1aa830b0606 0xcec513828f0315 0x2034279883b0616 0x62e0cb8205087e) (w 0x232428d8c8b11bd 0x4ac445808b1ca6 0x65c29882050316 0x146c18a88de8317)) (q (w 0xc1c19d8a2705a6 0xc56102883b0616 0xc54078851b0f31 0x1e420c5c1970316) (w 0x359429385210c02 0xc563308205060e 0x1e94126829f1999 0x18fc51385b70442))) (q (q (w 0x1984315820512f2 0xc54095888b0116 0x20ec001818b11aa 0xc0a0c5c1970a62) (w 0xf44761830f05a6 0x62c1fc87f1053f 0x65c1028003087e 0xc561aa8b208317)) (q (w 0x342a21fc5b904dd 0x120418a880d09de 0x13bc56b4601840a 0x3c414f4b21901a) (w 0x120459083550616 0x230430081970fe2 0x65c10280030316 0xa7e558826e8317)))) (q (q (q (w 0xa7a0c5c15b0315 0xa745138d6f166e 0x166c14fc25304aa 0x1592300c2050146) (w 0xd441854b2196a6 0xd3440f4c8b824e 0x1c343c54ccd8616 0x342e2df8582999f)) (q (w 0xa7a4abc9570b59 0x2d4a14fc205137e 0xfe2b38565007e 0x5b20c5caf90315) (w 0xea44ce49bf9c46 0x33524cec50508b6 0x86c2b94b53873a 0x13bc6864d658b8a))) (q (q (w 0x388e0ef87be9adf 0x1882729cccf06c9 0x24b443646218cca 0x62c43586691d8b) (w 0x1c7c6f64669832e 0x2ec465b4ec786a6 0x16b440d84ed09ce 0x2ab43c2875907ae)) (q (w 0x65c435874911de 0x2ec642e8ec708c6 0x32b643685071959 0x3b1e43288371ae1) (w 0x32dc65c85bf1731 0x192c2f78ec71733 0x1db43c287b306f6 0x32b43a48a4d1762))))))) (q (q (q (q (q (q (w 0x118c001886d0a0e 0x192e42e819710d6 0x2c2c4328e43194d 0x26ec436864b0a0e) (w 0x218c0cb886b0b32 0x2da20c5c18b0cd2 0x36e4362464b9bfe 0x2b143a78ad08cd3)) (q (w 0xc24078890e9763 0xc3c16983610676 0x237c3a686f70e1a 0x31140b64cad829e) (w 0x3b1e03d82c91c87 0x25e4764c92d11a9 0x65c765c3f906aa 0xf445bb8bb09d9b))) (q (q (w 0x243c26887f1029e 0x65c46087f11d9a 0x155c01f83089763 0xd5446482d30b1e) (w 0xf4456b8925061e 0x1fc40a784810932 0x2ec476683cd040a 0x2b12492c1971182)) (q (w 0x235428b86d90836 0x23040cf835512f2 0xd925d8c4d1032e 0xd1438586dd0572) (w 0x10dc20186a9067e 0x2b8c27981691322 0x53c2688bb1101a 0x65c4608ecb0fe2)))) (q (q (q (w 0x16fc70e88c89323 0x249c326890319aa 0x1ce410785f311de 0xf4424f8313061e) (w 0x25e446a814f0902 0x32b44c88ad706aa 0x1fc40a784811d96 0x22742cd88c1040a)) (q (w 0x32b2492c197124a 0x1fc449282050a12 0x252c0018319032e 0x249611681970316) (w 0x264674c83a51611 0x37fc201839f1ac5 0x5b21cfc4811322 0x23bc5a949919826))) (q (q (w 0x2d4e55683de9613 0x21ac2cc8d4910d9 0x2494431892d032e 0x21b432f8d109763) (w 0x1f740a78bb11d6e 0x21ac116818b1296 0x2e4a0c5c197124a 0x149c3c849258ba2)) (q (w 0x38541874bb18a42 0x1d343a486f70eda 0xae44084c139b52 0x32b6037816a9023) (w 0x161a6b1c39d0971 0x1bac75d4e158b7e 0x1b943c14ecb8e1a 0x3b3618e8b1e8dcb))))) (q (q (q (q (w 0x8aa478c8f107ad 0x954129822b853a 0x246c71d87589d9f 0x14244874e3b8a12) (w 0x1d32769c1091da3 0x14246c64ed59a6e 0x3b662e389949daf 0x1cee231873b11ad)) (q (w 0x110265dccbb0bc9 0x234c1d188d70bde 0x3b6e2e085070883 0x1e4276ec4690a81) (w 0x23d44904edf8a42 0x5240b486a11dc3 0x24aa772c1091dc7 0xf4467a492b9daa))) (q (q (w 0x3b560848003029e 0x3b9e1d583a91bd5 0x230270ac39d1c29 0x23543308ee99dae) (w 0x3bae0cb818b125a 0x1e82776c4690bd5 0x3bbe2848d8b9b16 0x3bba778c2c906c9)) (q (w 0x1a141af4ef382b6 0x3bd622f84028d0b 0xbbc178834103f5 0x12f401683849def) (w 0x348417884a1093e 0x1bd44d98955149a 0xb54240830f0dde 0xb34165826e870b)))) (q (q (q (w 0x11a44b18ef09df3 0x1284669849e92c7 0xbbc49489fa9df7 0x2c4c44e49298212) (w 0xb2464b4b139182 0x24ae1d1892a992f 0x62c0878d5f1019 0x65c46087f11dd6)) (q (w 0x144c1c24eeb89fa 0x22240c58eeb070b 0x62c6c6815b032e 0x3bf676b818a9dd7) (w 0x146c4874eeb9dd6 0xe2c74d863e9dff 0x3b947754e9b8b6e 0x24b44614ee58316))) (q (q (w 0x3b9432f86651dd7 0x3c0e23283de9e03 0x1b6c2e482b918bd 0x5641a0833d0cea) (w 0x1d6448d4f05809a 0x3c2651e8cb69e0f 0x340a77ecefd1e01 0x25541a98d038006)) (q (w 0x118c29f875b0eb2 0x1b626f2c4811bca 0xf5c24e8f0188be 0x1102785c7390e3e) (w 0x33a43a644418b82 0x3202674c4811b52 0x5246744f0d863a 0x175c2994ce98212)))))) (q (q (q (q (q (w 0x3c343f94f0f9b6a 0x1f641e74f119186 0x22ea789cebf083a 0x3a4e18e8c831d26) (w 0x3c56321833b10e1 0x3a4c3f585930c31 0xb544954e939e22 0xc742ce87e29e23)) (q (w 0x3a4c495861d0c32 0x2a7c29f492b85aa 0x3bcc4954a9f8bca 0xb544968efd1dca) (w 0x24ae0c58ed50316 0x23f2559c1f31565 0x56c52748fd83f2 0x1bdc19588fc9d27))) (q (q (w 0x7e474887410e72 0x1d0437582ef05e2 0x1ed4733432b85aa 0x399e27e8e9291fb) (w 0x127a232c4651681 0x2d924abc48112ae 0x195e315865708a2 0x2d964328edb10c5)) (q (w 0x1d2e0ad82170e95 0x310a5a2c15b1689 0x1e146f14da19b42 0xe741078afa9d23) (w 0x23bc56684b9046a 0x37ba11ac6e10dce 0x146c6c546e786d6 0x3a4e1a3878e9b17)))) (q (q (q (w 0x1f5276ac45b1799 0xa0c1064edb9ade 0x362e0ad8d8a9dfb 0x3c5e0ae8215149d) (w 0x26526c5c2d51b15 0x82c2b34f198b92 0x18c2c24f1b8726 0x3c7e2e985829e3b)) (q (w 0x1ad61c982070d69 0x1612790cd8b0fb9 0x446214f23852a 0x3c00a872a9e4b) (w 0x9e44754f278032 0x98c78f42799522 0xe2c51d4f1f84de 0xc7c4dd87f29477))) (q (q (w 0x25de4bb8ab49e53 0x3cae6b982830ac9 0x1592796c0090419 0x21c213fcd7304fe) (w 0x83c70a48718686 0xb6416b88529c2b 0xe8c32a42d98bee 0x214e76b886a8cab)) (q (w 0x188c5404f2f9182 0x3cce6a3889e9e63 0x5c0f781f11911 0x1b444778e389913) (w 0x176c3374f3583c2 0xd0421c87028cdf 0x10e6283804d06ca 0x3af279bc079159d))))) (q (q (q (q (w 0x172476c4f398cea 0x10fe317843e9db3 0x227c78ac62b1e29 0x3b5c4614f3b99da) (w 0x3cfe3328f3d8cbe 0x16dc31f4f3b9e76 0x153410b8e669e83 0x3ccc16a81db1196)) (q (w 0x399e46187f3101e 0x1da42a685211e4d 0x225440081db1e82 0x18ac30c859712b2) (w 0x4242408ed71cce 0x399e79f8f3b021e 0x215c799c5971299 0x399e73388471e77))) (q (q (w 0x16fc2e08cb70fd5 0x18fc2fe8d729e7f 0x3ab62e08eac9e87 0x317a733cd8b1ccd) (w 0x28746534f459e7e 0x317a7a4c19b1e8f 0x1dda7a5ccb70b7e 0x354c2f38f4d8832)) (q (w 0x399c676885c9e9f 0x1b6036816c9ea3 0x2a1a7a9c2c51899 0x194441887b50bee) (w 0x3d4432f8ec49063 0x257c48d4a879cce 0x1bac7454e678f12 0x13b4273874d0eee)))) (q (q (q (w 0x120439d88d70b86 0x126c4784ec58006 0x120439d83a311ae 0x76c2a8473b88c6) (w 0x190c21f864691e3 0x55479c443f93ea 0xb54479815d05de 0x1bac4aa84a10702)) (q (w 0x120425c874d0e8a 0x23ce1d188d1111a 0x3d4667b8ce91195 0x13f47a88d5f0fe5) (w 0x20fc21f828f11e6 0x33dc4658ed71186 0x23cc3bd880e91e7 0x1b4474a48f3858a))) (q (q (w 0x12e409e874d02fa 0xb5410b84fd149e 0x1fcc40781db0a9a 0x23cc0788109021e) (w 0x232c46182c50746 0x23ce67b8ed70902 0x1e3c0388219046d 0x10fc321828f0676)) (q (w 0x1d3436886eb1d16 0x35141568d809abf 0x12e427e8e959b6a 0x22ec1d18d5f1ea3) (w 0x18ac43d882f117a 0x243c3ec4f558902 0xe8c6af84b89eaf 0x243c00187ed0fd6)))))))) (q (q (q (q (q (q (q (w 0x18ac16284811eae 0x6424b8e129abf 0x1da440f85590a42 0xd3c31f81db1a92) (w 0x15663158f411d02 0xab42068c89079d 0x13f46da8d450a66 0xb147aa85591abe)) (q (w 0xf3e31584b30932 0x3a2c690838105b1 0x1d243758b630eda 0x3d441a1874d0e8a) (w 0x22f440388bb0746 0x18ac240887b105e 0x195e32b866e85b3 0x1d32337c8331b01))) (q (q (w 0xe8c25c8c899c16 0x18ac24086570cde 0x19bc6fc89788cdf 0xcbc1ac466f85b2) (w 0x18ac4bc8dcd1abf 0xb6433784fd1a8a 0x56c6d442d9879e 0xf3e24088bb1912)) (q (w 0x3c4c6c684fd1e1d 0xf3c2ac81090c56 0xf3e16c84b30932 0x43c1e78f111011) (w 0x3b5c67b88f305b2 0x156467487da85b3 0xf3e42684b30932 0x213c1e788710ff1)))) (q (q (q (w 0xb6442b8ed719ee 0x1f6c2ac87f8879f 0x21341e78109021e 0x126476b82d910ae) (w 0x16c474f42d98966 0x15661628c5e879f 0x3d3a337c6231341 0x1cf437587851d16)) (q (w 0x240a39ec2c50e82 0x146c22047ef8fde 0xb62479c8bb10e3 0xe6c0e242d99b16) (w 0x22d2674c0091913 0x83c57848b580fe 0x1d041ce86d115f6 0x28d603f84a1146a))) (q (q (w 0x23126e6c00b1911 0x168c2d28b711152 0x384e16a8d209153 0xd0c4dc4ed79012) (w 0x16b24dcc8091dae 0x399c6a945ad935a 0x19944618cb70b7e 0x3b142f64e678cbe)) (q (w 0x235c3a487851bc6 0x19fc23182c50902 0x118c2598e671196 0x1d2632f86651186) (w 0x139c74b8ded17b1 0x2a325ecc49b09da 0x13fc6f7874f00e2 0x2f6424e85390a0a))))) (q (q (q (q (w 0x1e244aa8a1312be 0x118c24087810f06 0x142439d453981fa 0x378c2df8cb71196) (w 0x234416287490a72 0x197c33288c3111a 0x1d2616289da8e77 0x10e23a7c4630a0e)) (q (w 0x13b4273874f0b46 0x1204162800312ae 0x159c0f98ace8873 0xb1403f8a3506f6) (w 0x3bea3a7c5570b16 0x255449383531b86 0x1e0624087810efe 0x12840358b5f0e81))) (q (q (w 0x2bc1bd81f301aa 0x15946b9827f03b2 0x11542d887cb1972 0x1e046a985e71a4a) (w 0x21ec1628481033e 0x9fe2ab858b117a 0x159c0f9823505e5 0x155c2c5837b07aa)) (q (w 0x1cf43d68dc2846b 0x116411a84a116c6 0xbca11ac4810e92 0x16c40f985e70dca) (w 0x12841bd8cb90ace 0x8d428b85110e7a 0xb1413f88070686 0x10e42ab858b10f6)))) (q (q (q (w 0x2acc11942358902 0x1d343a286d112aa 0x160c1ce820f0a8e 0x1fa411a85bf0b02) (w 0xb142c585570e9e 0x1204332873b0872 0x1994240843911e6 0x7d479a42358e76)) (q (w 0x1ddc20187290e3e 0x13b42738bd90b8e 0x14e42d68d530bda 0x118c00182c50902) (w 0x2f444c48b7084ff 0x9fe162850704fe 0x11641a985c71621 0x1ddc1388d728873))) (q (q (w 0x354c2f3845f0b62 0x303c3bf4539858a 0xb1421c80030a72 0x8dc0388dee8a73) (w 0x1d3447786d11e16 0x160c1ce820f0972 0x120429c85bf0b02 0x9fc00180fd021e)) (q (w 0x14e62ab82c50872 0xe741e9800515f5 0x1d1c3c284b91aa6 0x1ed43d787b10da2) (w 0x2842002c2c51b86 0x142df8581073a 0x162c2ab85390c4a 0x22f424084411176)))))) (q (q (q (q (q (w 0x117c1eb400584fe 0x8d428d800484ff 0x1616c86650e76 0x379211ac2b91d79) (w 0x2144414815302b2 0x118c32f88570a0e 0x1416c8665109a 0x3f4782882882a7)) (q (w 0x213423181530222 0x14428884310ae 0x1616c86650cbe 0xf34432881b0e95) (w 0x197c420848119ee 0x54e543800510da 0x3d2a0accd7f0d41 0x120429a8b65058a))) (q (q (w 0xf4e3678b5885b3 0x218c25cc66519ed 0xb66002884105b2 0x54c16c887110c9) (w 0x162408a87000a 0x170c71f415390a6 0x11cc058842a85b3 0x3c5229cc5b70716)) (q (w 0x21ac0a988c10cc2 0x13da2a3c00511aa 0x2c4c76f44f785d2 0x19840ed854d0ed2) (w 0x1fc440681531182 0x23542a38109021e 0xf620a9c00510d6 0x375c0be43d9824a)))) (q (q (q (w 0x1b3e4bb8a608b5b 0x144358d8b02a5 0x139c78c8de082a7 0x10e4283895709da) (w 0x672372c33d0682 0x138424b44df89be 0x1e1474f40ed81da 0xdc43128d9e892f)) (q (w 0x55419584a11df6 0x15b416a8f1710ea 0x120437283430872 0x54c2a3851b058a) (w 0x2334444886b10aa 0x1104464432b800a 0x54c240851b0656 0xd7a195c0050a8e))) (q (q (w 0xcac16283718d9e 0x1443588550a8e 0x2baa195c5470a36 0x25e4774443985aa) (w 0xcec00288d510d6 0x151e1e1858489c3 0x144358d8b09c1 0x14847a0879089c3)) (q (w 0x3ba433086810a4e 0x18ac087880d1076 0x14435832b11aa 0x1a0478888c88d03) (w 0x54e002886b02a6 0x172417681f50db5 0x2f4c3288ab50cea 0x23bc49389b30346))))) (q (q (q (q (w 0x146c1af87030e0a 0x215408880fd058a 0x138424088cd1112 0x14435832b02a6) (w 0xcae2948daa8347 0x2882270c1df1445 0x121c6e2436f86de 0x44e00181128d03)) (q (w 0x1802372c36d1b8d 0xdb47024601862e 0x1cf61b58cd28e77 0xb621b6c36d1dcd) (w 0x86c6b542d98b46 0x13ae22c84ea8e8b 0x3a0a217c431085d 0x2dc472b474786d6))) (q (q (w 0x13de3c684f68e93 0xc2a08fc355023d 0x1d2e1aa8135196a 0x351a3a3cb710e8d) (w 0xc6c585474f8cca 0xcec0a48a548f03 0x20a62408edb1037 0x1cec37283831589)) (q (w 0x310c10780451b5a 0x1a841ce88f515f6 0x2404568850509fe 0x1e0446187f3121e) (w 0x15b444f88d10e9e 0x310a1c1c5570b16 0x64007841106ea 0x155c6508f41002a)))) (q (q (q (w 0x20a44178a2690a7 0x174c4dd831b102a 0x20a62c5855718ee 0x208c438ca2712f1) (w 0xb1442988291a8e 0x197c63b85d10ba6 0x162c2ab83830c56 0x213476887da8707)) (q (w 0xe0c423874f0f02 0x1d3e03f8d888707 0x2bec10782c515e1 0x23bc5668cd5073a) (w 0x1d3e3a786a10d4e 0x1fca3c0c4ef0a81 0x162c3a78829945a 0xe0e6b083830902))) (q (q (w 0x141c18d6110ad 0x8dc039870e8707 0x255447a8acd1b5a 0x1a8c35086a70756) (w 0x1204162890115a2 0x227c2cb8829042e 0x1d3e2598b448e1f 0x215c10b870f079a)) (q (w 0x1c3e00184991196 0x207a414c8f702d1 0x190c1a6890f09fa 0x1f52429c65f0c56) (w 0x1f8a479c4ef1356 0x1c3c32f885319da 0x18a247bc0050706 0x1c3c47b89578636))))))) (q (q (q (q (q (q (w 0x1e0247bc0050706 0x20241b3870b12be 0xb14231833b06aa 0xc6c64188bb1286) (w 0x381a3c0c65f0fd6 0x214c3c082170746 0x1fe23c0c70f0902 0x21344a183551ade)) (q (w 0x2b443ed831b1906 0x23dc3c0884f0746 0x12041c1870f0cbe 0x106c39d4383800a) (w 0x1cee2e088308e1f 0x37aa1c1c92d0705 0x339c6f0478180ee 0x38e437348318a0e))) (q (q (w 0x1bdc36888ef16ea 0x214e240878b0efe 0x23bc5ba8e990dcd 0xf5411c86c911ea) (w 0x16c40f988531d3e 0x12041bd85630ace 0x309438243d5858a 0x23de23786f890a7)) (q (w 0xfb20c5c8670315 0x29644334977876e 0x24ac1c14a119256 0x234418e89ba9443) (w 0xe0c5088a210fda 0x5ba508c3830b32 0x1eb45e84a2180f6 0x219c45e86910a0e)))) (q (q (q (w 0x120449585a70b4a 0x3c82348c3831422 0x3bfc34886650afa 0x24e41c185991422) (w 0x329a1c1c3830b32 0x248450e857d8a36 0x28462268e1e8d23 0x363251ac3831e5d)) (q (w 0x28d429a815b070a 0xe0c44488cd10d6 0x11c4235800e870b 0x29561c18ec8946b) (w 0x12ea2bacc1f0ae9 0x142416284811856 0x2a360ad838310aa 0x1adc1ae81a50f31))) (q (q (w 0x120425d874d0e1a 0x20340ad8855058a 0x2304330862b1356 0xe0c1c28a55151a) (w 0x2b143878ad6834b 0x23d45828e0d042a 0x1fc44808ae30d42 0x1c3e40688cd0902)) (q (w 0x85c108867b1b49 0x12f419f8345042a 0x1bdc477835d160a 0x1e663a087390e1a) (w 0x2ace06386990e11 0x1f44013802506ba 0x1384529833b08aa 0x128427989790a92))))) (q (q (q (q (w 0x1c3c27e889d093e 0x69428c87990a26 0x198431589ab101a 0xe1452a8a8d1182) (w 0x233442a82c502b6 0x1fc2013c4810706 0x20ec0a7870f8c02 0x1e661c18385113a)) (q (w 0x227441d890f0e1d 0x14240138383070a 0x243e51786a08e1f 0x9c3cc8ec312f1) (w 0x1c3c52a88c1070a 0x20ec300470f8706 0xe0c44e80270e1e 0x38f42e74027870a))) (q (q (w 0x18062318c2c870b 0x25545ba8e991a05 0x1c0c38288f511de 0xcec4bc470f8902) (w 0x1c3c529c35d0f33 0x23040d285130a32 0x233442a82c5151a 0x3b940138a550706)) (q (w 0xd82013c383119a 0xac441641a58d9e 0x1b3e0a78eb68707 0x53c66285f715a9) (w 0x2a843688ea28e1f 0x118427686bd0eca 0xeac1b686751736 0x89c57d482d8e1e)))) (q (q (q (w 0x24b43f94a55877a 0x139c3ac8e4c951b 0x120425d8c8f11de 0x37fc3558b9c958b) (w 0x120425d8ac50e9a 0x1d0c5cd4ac5829e 0x37fc372840319aa 0x1d0e07b81070902)) (q (w 0x2e746218b090d41 0x232c2ab8743008a 0x2b1427f85050902 0x1416001885711a2) (w 0x13fc28282171059 0x23441628b17158a 0x3dc0a78eb710ae 0xb9c1e68481020e))) (q (q (w 0x2a1c7758a8d0006 0x2992282c027079a 0x2644355849b0eca 0x227c03f846302da) (w 0x1d0e0a78eb710ae 0x19543f582c51061 0x1d0c3f187db0fe6 0x1e243a4849c8cab)) (q (w 0x231c3908a6d12aa 0x155c1ea839f08be 0x13ac28888bb0b16 0x53c43a82c504da) (w 0x2134461810300fe 0x19543f48895117a 0x9c24085050006 0xf3458b8a2c84db)))))) (q (q (q (q (q (w 0x165c1f7439f925a 0xe7c00243d58726 0xb4c777439f84da 0x203a275c3551a7e) (w 0xb140ad84eb1572 0x3c442b889f08c6 0xe7c0028eeb125a 0x9b6764802704da)) (q (w 0xe7e3ec81030fed 0x2b12275c65f1a65 0x3432282c1031016 0x13ac284850511e6) (w 0x18ac01384810006 0x9b432f864902a6 0x141632f881e89d7 0x19240a9895709d5))) (q (q (w 0x26ac3fc44eb84da 0x18ac01387db0206 0x9b432f864902a6 0x19240a9895709d6) (w 0xf4c11c44eb84da 0x11a45548ef087a7 0x56c61589188a23 0x5f232acef30a12)) (q (w 0x282418447218122 0x293c66f82d30d92 0x215416286548d93 0x174463b44eb89d6) (w 0x2e1232ac5570b16 0x2b34282823305be 0xc4c36486f309fa 0x37a432a88bb042e)))) (q (q (q (w 0x53c1aa8ca11e82 0x3c424087e912a2 0x255c162865f0c56 0x2134324802702a6) (w 0x54e13684eb1182 0x1fe2136caa50fc5 0x369a275c7db0206 0xd545e786470aba)) (q (w 0x85c5a145058cca 0x141449688828d93 0x140a9802701e2 0x232c10b874e8a0b) (w 0x2c7c496849910ae 0x1994282831b15e6 0x21c2282c00502a6 0x155c2c58c770ba6))) (q (q (w 0x39ec08187ea8e87 0x9b40ad86c90e86 0x1924240839f09d6 0x1994676862b1216) (w 0x1d0e18d8c8284db 0x9c002850504da 0x43c404400582a6 0x195c197835a84db)) (q (w 0x17245a3432f9bf2 0x85c28c86e48a0b 0x2c1425d84bd042a 0xd7438188f511de) (w 0x6840e944bd8676 0x56c25e89788343 0x1c3435b81a0897b 0x3b020d0c8df0e9a))))) (q (q (q (q (w 0x1b2446481a109fa 0x56c08680fb097a 0x120431589ab101a 0x68c41d8153004e) (w 0x3b240028855058a 0x1e1437940fb800a 0x3ec3308ec88343 0x240a002c00502a6)) (q (w 0x35fc38140fb9cca 0x19c44df415386ca 0x1c0c38388f511de 0x17346148c6a8347) (w 0x14246c687dc897b 0x62a28cc0271d7e 0x1401385190212 0x1e9400c8ea48a33))) (q (q (w 0x207c2db85270a42 0x99c332886d126e 0x42440b843f125a 0x9c20e85190cca) (w 0x143f6892a804f 0x26ec44f4027804e 0x9c79e8d4a8a33 0x140c58d8b000a)) (q (w 0x14013831d0c42 0x142cc80051272 0xb0415c86dc804f 0x233477280048317) (w 0x10841cd4005804e 0x65c002402787c6 0xf8e0888f38800b 0x188612c833d1bed)))) (q (q (q (w 0x1b6a3a7c6ab1201 0x141619e83410a0a 0x14123c4c8e302d1 0xf465f4505846a) (w 0x7161c78a05038a 0x2732416c39d1839 0x23640b448318242 0x52443ac53f10e3)) (q (w 0x238e23188df8a12 0x23ce03f84631869 0x29aa485c03d0961 0x1fc5aa491980fe) (w 0x18ac3d389229257 0xd8411a83648f4f 0x248e21b86e4846b 0x24e62ab858d1409))) (q (q (w 0x255e2db83950ad1 0x1a9a4e6c4d516d1 0x1ec2338a0996a6 0x81c33e4a4f9442) (w 0xa544434a6b8aae 0x16a41b248878bfa 0x1b6a2d4c33f068a 0x8d2543c33f068a)) (q (w 0xb5c1774a8d8cea 0x2aa609e8d74954b 0x18442df8e1d1705 0x39840a7892716b6) (w 0x338a55cc14f11ea 0x11dc1f94ac5829e 0x337c70a896c95a3 0x48444546418c82))))))))) (q (q (q (q (q (q (q (q (w 0xd0475c82f295af 0x23bc493864095c7 0x942320c507029e 0x21b2575c1f30b1e) (w 0x5a43508641129a 0x21ac2c98da710c6 0x2bce739814f1dc6 0x21040a782c515c1)) (q (w 0x2652579caf31dc6 0x3ac3f84b058826 0xd0416084389613 0x2c2658487dc9617) (w 0x3cfc3284b1395e6 0x34dc3da4b438a0e 0x1f743f482d51686 0x2d0e5798b130972))) (q (q (w 0x3ca25a2c5931299 0x2d0c3f98b450b16 0xf1a579caf31626 0x16142c1844d002a) (w 0x18b42578263072a 0x163c2ab85ff0c5e 0x2d0e16487669627 0x104400a801906e5)) (q (w 0x23925a9c399072a 0x1d921d2c06f074a 0x1b234dc0c70d36 0x5341d2406d829a) (w 0x239623f84aa874b 0x1ed437a8a4d1b61 0x2d7e0a7891f0dee 0x18343c9858f1571)))) (q (q (q (w 0x2d9673b884096c7 0x2d8e5af886b16c6 0x8e25b8ce1b10d5 0x2b343858b759c82) (w 0xb140b686a70d52 0x141c673896c970b 0x36ca5ecc92711de 0x279c6264c0f8f6a)) (q (w 0x27824f3c5071c8e 0x141c48f8cff143a 0x14fc5ec8758983b 0x279a5ecc50708c6) (w 0x21742c886410eb2 0x12e4431814f17b2 0x2d4a320cb5f16c6 0x2b1446a49e7891a))) (q (q (w 0x278e19d89e296bf 0x2d7e5af8b6392f2 0x19045af8ac51181 0x2f6665f889e96bf) (w 0xb2415b8ebd0ecd 0x1e7c38686750d12 0x277400c4c258c22 0x1b9622d86e493bb)) (q (w 0x246a5c2c07f1709 0x118c16a8ba3128a 0x12c372494596be 0x1424473816d0a7e) (w 0x23bc3cf86ab0ada 0x18443ce895f0f26 0x251407a81050292 0x239a372caf316be))))) (q (q (q (q (w 0x29340b686890096 0x54c37a86a1058a 0x14245d189631afe 0x1b94444814f05aa) (w 0x2bcc07a8105128a 0x12c76a415396be 0x33640b6853f1ba6 0x1424372c8e70d02)) (q (w 0x2d7e4af89458292 0x223433f81490dc9 0x2dd2372c4b311a2 0x14fa5bac70d0da2) (w 0x1ca43b28a8f096e 0x118c1628b8516ea 0x257c3724b8580fe 0x33d2372c6a9149a))) (q (q (w 0x190446186e50dea 0x2bcc0a984b9020a 0x30a6619816c8dcb 0x524284807f08c6) (w 0x197c4f186429857 0x54c37289e38c56 0x1aa45268b5e82a7 0x3aac24689ea8dcb)) (q (w 0x158a5afc5951a36 0x2d7c1c485b71b9e 0x31ec53243898b2a 0x180c51d4b5f8c1a) (w 0x19044e4886c989b 0x1b9263bc15310d6 0x1e7c3ce86d10f1a 0x219c4208611058a)))) (q (q (q (w 0x324442e838910b2 0x1442f8af301e2 0x1424435864110da 0xe260a98c7710c6) (w 0x18ac372cbdb0c85 0x1d94386878d8cbe 0x351c42e84630a7e 0x1904284886d0cbe)) (q (w 0x54c1c484b910c6 0xd6619883588713 0x452320c4870975 0x456001866b0d3a) (w 0x17b42f585b31c2d 0x16ce39782b508be 0x307234ec3891611 0x12e43f487f302b6))) (q (q (w 0x2bce34e83890fba 0x2652584c2111489 0xb144b24c7789e2 0x2684514496588c6) (w 0x1fa423185090c56 0x197c6a387e30972 0xe261c4869d15e6 0x15442d884551d3d)) (q (w 0xb243de469d8c7e 0x77c3f089a1858a 0x162422980689453 0x366c1af40698786) (w 0x31ee506801a95e7 0x1bac70d8a0d101d 0x2baa506c6110f3e 0x1bac1af82eb0562)))))) (q (q (q (q (q (w 0x1d3460742eb8e1a 0x8941a182eb85d6 0x283446a888b12fe 0x474096812902f2) (w 0xc84116838901e2 0x25fc164877a82f3 0x1d360ef81db0fa2 0x1d340be80971d69)) (q (w 0x5e4255848f01d6 0x5e61c48321045a 0xbae112808b05d5 0xbac42a82c50871) (w 0x2354445880d0686 0x474096812901d6 0x245c3bd42eb81e2 0x76c075888b101a))) (q (q (w 0x5fc0c0848f0fbe 0x5e417584ab0962 0x2dc443641798712 0x31ea0bcc17905d7) (w 0x1d3644586111346 0x1f7e16a83430325 0x4f409480eb101a 0x10842238014922f)) (q (w 0x146c52684ba9347 0x3ac46a89210dea 0xe2448b84ab08fe 0x5e61758179027a) (w 0x218c175c0eb1181 0x3cc4321417982f2 0xdcc25449178676 0x2bae2088a0d86ee)))) (q (q (q (w 0xb141b28ee10e05 0x12e44318ecd109a 0x217a0bcc38902f2 0x5e4455800501d6) (w 0x5e445184b9000a 0x12342544b71800a 0xb5410b8d96981f 0xcec0788cea98f7)) (q (w 0x239607888e4991f 0x35f263dc14f18f5 0x12343044ca191ea 0x33160f781f10822) (w 0x334e16e80db1aad 0x5ba66fc55b0961 0x26f41ef4a099412 0xc442fa8574937b))) (q (q (w 0x1c3c2fc857595aa 0x2b562ff84a88e1f 0x33fe2b48617095d 0x1c3a681c2db0215) (w 0x33c41ac470f829e 0x25e424689cb127a 0x85c1d1870e86b3 0x242449e8d5e9397)) (q (w 0x15240ed84470cb6 0x1622686c5270ed2 0x346e2ea82270786 0x4e2699c46b0a91) (w 0x111c2c04d3781be 0x254e4a98cf49a7f 0x1ef2349c6930171 0x2c046074d57819e))))) (q (q (q (q (w 0x156c56a4b018c5a 0xdda6b5c6470c86 0x35ac6d34d6f8822 0x5660ac89009ad7) (w 0x7046af8df90cad 0x24926bac9790f4e 0x17e46d449258a4e 0x35a23d0c15b0f42)) (q (w 0xd826bec63f0b6e 0x13c42a04d89950e 0xd926c6c45d1b17 0x365e6c482b38566) (w 0x56c48a87a313c1 0x11fc6b183ea8f47 0x193a4f0c971013e 0x1e4c49386430c46))) (q (q (w 0xb5450f4d638c2a 0x2b5656a8642943f 0x25125eec62317b9 0x11024a2ce7301fe) (w 0x205a220c8d30be2 0xedc37c48d39862 0x2784607871b07d6 0xe3c14b8e01013e)) (q (w 0x324429f884708aa 0x2684477895f0a12 0x18443b387930f3a 0x2b1442049e18676) (w 0x257c4a24c318fb6 0x1e4c3ce86ab11de 0x2dcc3fc86150f3e 0x1f6c42888431862)))) (q (q (q (w 0xb143b3494593c2 0x251619d894513c3 0x251473b894310ad 0x250c2838d629287) (w 0x2f745a84943928a 0x1e143c9892715ee 0xe3c67f49458f36 0x3d0c2fe85ff0b3e)) (q (w 0x15b45a885b10c7e 0xb143f045fd8c16 0x1aec01181fc95ef 0x85c7088a990466) (w 0x39dc42641fd8b8a 0x1e8a4a1c94317bb 0x7c0d747a38a36 0x1ac435580ff02de))) (q (q (w 0x30c62308d8a835f 0x2daa67fcddb09f1 0x1cc3b04b6b80e6 0x362e09484b09ac7) (w 0x15a42b585570b3d 0x8e41bd85b103e6 0xb1c03e8b410bda 0x33241ee4b41879a)) (q (w 0x367e46b83a308fe 0x3696239846d0df1 0x227c407838f1b15 0x14ec2748b689b57) (w 0x2ecc5434dad8a7e 0x2a1e5e88361138e 0x1b7c2d4c5a906c1 0x28c2cd83f297a3))))))) (q (q (q (q (q (q (w 0x941c34db1871e 0x2a521c3c3df07ae 0xd826d9c5d7055e 0x371e36f8dc59d7a) (w 0x33ca6edcc3117a1 0x107c67f4de5829e 0x1e744af85410bca 0xfb26f6c79b0f0a)) (q (w 0x15c21f6c59b071e 0x281225ac5f5096a 0xe243f54def8b36 0xb7c48386089bef) (w 0x241e3158f1f069a 0xf2c00a8c4d12e1 0x36c460783ef0886 0xdda1e5c38f0146))) (q (q (w 0x3c44804971801e 0x38165de8614989b 0x211c5c1c3a31705 0xe8c54e4e07909e) (w 0x146c2f888d6953b 0x2a0649388ef1502 0x1e4c49389170f85 0x146c22049178c1e)) (q (w 0x121c28988d68a37 0x3a7c2f3845f05b2 0xcf41a086450b62 0x1c34162835f0676) (w 0x1e143c988ef0f3e 0x398a289c6150f36 0x213430a879f0dee 0x13da706ce691176)))) (q (q (q (w 0xd6437c44f781ea 0x25e43d385b71a1a 0x245c42b4e118e4e 0x294a48bc7db1c22) (w 0x34043a84e15858a 0x1d463b485510d3a 0x1d440ed8a29101d 0x9c47a6475190da)) (q (w 0x2d446a98dc304e3 0x385e2e083530bfa 0x1c341628e150ea2 0x1e143c989270f3e) (w 0x144a3a8c6150f36 0x385c00187f30c56 0x245c3a887dd058a 0x1e4c3cd89270f0a))) (q (q (w 0x9c2289c0030c2a 0x2d446a98dc30a2e 0x227c2e089450bfa 0x1c3449387851c2a) (w 0x183c3cf87930f36 0xc2898847058a 0x1aac71a8e0684e3 0x383413886150f3e)) (q (w 0x211c63d885c8a27 0x9c670682710a26 0x3844289ca8110ad 0x262c0db45178fb6) (w 0xb143cf870d025e 0x6dc52987f2836f 0x6de162879f0e1a 0x1ddc2fec27d06cd))))) (q (q (q (q (w 0x354c6e184190ea3 0x6dc2e0835316a2 0x1c340018517058a 0x1e143c989270f3e) (w 0x18545c186150f36 0x16c45a8889e836f 0xd9c19d864712f2 0x1e7c3cd870d0f0a)) (q (w 0x6dc42382c50c2a 0x235a0dbce0d04e2 0x17d422a81df125e 0x34946b88d530fa6) (w 0xd4e30184a884e3 0xf5c2d8837b0ac6 0x14c3c045179d3e 0x367c2fa84870912))) (q (q (w 0x152c27e88d71652 0x117c23387d303be 0x9c42e1851708aa 0xb438a40538746) (w 0x2bc411c845f0432 0x33ec03f8a9d17be 0x14c3f942718746 0x1b4400282c504e2)) (q (w 0x1e4c4e888ef0f3e 0x1e14744879d14da 0x2a0400186150f36 0x198430a87930a26) (w 0x1064217875080a7 0x1e146e18b511aa6 0x1e6c38688ef124e 0xb1430a879f0f26)))) (q (q (q (w 0x21bc44f82718b82 0x6dc3308053108e 0x14e706860b0b3e 0x14e0298e77109d) (w 0x21040788b3d0ff1 0xe3c5938cbf1b16 0x313465f41b780a6 0x1f6c30a879f0d56)) (q (w 0xd7a0dbc053036e 0x2bdc40344198686 0x39a45938d8b10c6 0x6dc02987e9071e) (w 0x13dc1b3442f9cd2 0x39a445e887b1ce6 0x18543cf86d10e1a 0x7f42f34487858a))) (q (q (w 0xcfc1a286450b62 0x1c3445e83670676 0x1e6c3c2879f0da2 0x7f631582c50c2a) (w 0x37a4035845512ed 0x12341bb82391d3e 0x15742d885b7091e 0x19144f581f30416)) (q (w 0x201c1aa81351802 0x18ac243886303fa 0x20bc30582c50cce 0x1b440b28e691286) (w 0x18543cd87850f3e 0x6dc029842f071e 0x25146b385ea83fb 0x18542e0879b0f0a)))))) (q (q (q (q (q (w 0x183c3cb869c885f 0x3aaa243c2e71aea 0x34ca27bcb271a1a 0x121c27b8d790a4e) (w 0x2b541458c0f197e 0x17fc31f85b7071e 0x28a42a844879416 0x1fcc753898f1b56)) (q (w 0x14162842f090e 0xe3c6078cbf079a 0x39cc0fe8053036e 0x10be0298cbf01e2) (w 0xf343f984191b55 0x191414186168833 0x10645a885b10ad2 0x1e7c3cd870d0f0a))) (q (q (w 0xb141c782e70c1e 0x121e4c787f28833 0x16dc4ab8efd0c89 0x35ec1f583b7002a) (w 0x38045938757011a 0x180c2ff838f181e 0x121a046ca0b091e 0x14001841904e2)) (q (w 0x282c30185ff197e 0x3c421786611ce6 0x14c0db81fd197e 0x362c3f08808836f) (w 0x1faa046c38f011a 0x3c4162808d1ce6 0x6dc45d884f197e 0x1cda029ce6900a6)))) (q (q (q (w 0xb045a8408d826e 0x7f62448d8e836f 0x9c60b48ad91b11 0x12c220cc1dd1445) (w 0x1984686835916a6 0x10be39385b912f2 0x474096801515d5 0x19842178d0d06b2)) (q (w 0x1c9c2dc85b712f2 0xc5c6a7830a86b3 0x1fa44318205025e 0x10be734805301d6) (w 0x12ac10283171b29 0xd6470d848710da 0x14c21780eb000a 0x282c3018dee8913))) (q (q (w 0x2a044e487f289ef 0x13dc3f186150f26 0x10bc24487dd040a 0x36a2217c05301d6) (w 0x23bc0a48e7311ca 0x39e2244c6150f26 0x4142578c2508fe 0x39cc6e880f101ea)) (q (w 0x23bc3cf86ab0292 0x22541c786150f26 0x8b445e887b0912 0x1ee446144899cd2) (w 0x9c45c6880689ef 0x1c3c66a821b08fe 0x22f443d814f164a 0x1e7c355870d1cd2))))) (q (q (q (q (w 0x18543c989d111de 0x4d46e745138746 0x154c6b28271100e 0x144c44a838f1bde) (w 0x22f443d814f164a 0x23bc3cf86ab0e1a 0x81430a879313a2 0x1226734848910c6)) (q (w 0x1852289c2d70c41 0x25e45ec45179706 0xd84480833b01e2 0x1e7c28b86ab0e1a) (w 0x14c3dc84890c2a 0x181c3e0442f885e 0x2194102893d062e 0x10bc02987eb01d6))) (q (q (w 0x10bc4e488ba80a7 0x26fc13844899cd2 0x10bc24488ca8a2f 0x310a029c0530f72) (w 0xcfc3e1442f8c0a 0xc3463e830e8913 0x2b643d486748b3f 0x1886078874e8c2f)) (q (w 0x53c4688517101d 0x18f479545178006 0x1c5606c81148d3b 0x1d3e73480eb10c5) (w 0x19143a8c5610611 0x1e5e7348bdc8f03 0x14c414f808b0ea5 0x241c27b429f862e)))) (q (q (q (w 0x1d3c642829f0fd2 0x1e5c2c78a6b1d5e 0x14c2ab8e69105e 0x13de65a8bb4853f) (w 0x39a41c4835902f1 0x346c513417980a6 0x27bc409453186e6 0x1c343c0833b0a62)) (q (w 0xe645a986150f3e 0x17fc303848f091a 0x155c097893d0962 0xc8c6a784f68733) (w 0xa7c0bc83990c16 0x18843ed44f780a6 0x1c3453386150f3e 0x14c1cc86150f3e))) (q (q (w 0xe6614f817909ee 0xa7a27bc7b9113d 0x8942a3417982f2 0x123c246837716a6) (w 0x29ac2ab84ab0962 0xc5c0978a8b0b1e 0x151e15182508a63 0x98c1378b3511fe)) (q (w 0x1d3e70d87f28c43 0x1bdc35588ef0a2d 0x18343cf87930e1a 0x145c55c8b4a8a2f) (w 0xa3c2c783550e9e 0x18841b94517944e 0x1e02310c2e105be 0x14c42598b130a2e)))))))) (q (q (q (q (q (q (q (w 0x8146428621120e 0x163c5358eaf02f2 0x145e02985570732 0xc4c25b827f1b91) (w 0x1b042cf821f156a 0x1f0c1a2833f0cf6 0x249c53687851022 0x1e4c3ce879b0dee)) (q (w 0x121c3ea86150f3e 0xb9c11680050fda 0xdec2b68e73008a 0xdcc00180f1190a) (w 0x241c28b8123026a 0x16c46428eaf14d6 0x163c2ab82050aca 0x14c1cc81790a62))) (q (q (w 0x18ac4928cc484ff 0x18543c98ab9107e 0x255c2c7827f0fb2 0x5e42988557040a) (w 0x9fe029829f0732 0x208c3f1890709ed 0x5e4642853104fe 0x155c1cc858f1d5e)) (q (w 0xef41f4427f80a6 0x303c09183771af6 0x82c14f8cbf1416 0xe3c2c681eb02f2) (w 0x14e029827f1272 0x29da0bcc3430afd 0x307c187427f970a 0x131214fc5f9096a)))) (q (q (q (w 0x118c5cf43998a4a 0x12de24589f6896b 0x33b227bc48b0989 0x2d4c66545178cca) (w 0x15fe5a984a88a63 0x5a22cfca07093d 0x143429e46218212 0x1e061088c1a8e9f)) (q (w 0x15cc0f985530ac9 0x1e5e566876d0466 0x1ea62c18a4b0b01 0x6523dcc66118b1) (w 0x190c07283310372 0x1f0666785e88373 0x18b4321833b1685 0xfec0dc84c68fc3))) (q (q (w 0x153431681b98922 0x11dc3f087c910f7 0x34aa3f0c0050a92 0x15342a48409081a) (w 0x40c05f48d78fc2 0x143f3880511cb 0x235c23d81dd0372 0x18b4204840d0fc2)) (q (w 0x1e2a0dcc54d0a92 0x22e42e085e5180e 0x16c467b85331162 0x22dc321863f0676) (w 0x1154316840d10f6 0x6e60dc80050a92 0x1f863168d4f0c85 0x12ac27283310369))))) (q (q (q (q (w 0x2d220dac62d091a 0x229442488ad058a 0x186467b85990a66 0x228445586430676) (w 0x21ec3f08643036a 0x6e42a6862d081a 0x6e624b8708836b 0x1822198c0bb0195)) (q (w 0x218224bc1ef03e2 0x22423f0c85f000a 0x1cb243dc7c700f6 0x131246bc053000a) (w 0x148c69948ff8766 0x245e2db8c02920f 0xdda47fc52311fd 0x146b4492f9896))) (q (q (w 0x180c2c449439806 0x180c2624945898a 0x262e01a856712ef 0x26fe22180150791) (w 0x6420883731995 0x11d46e58d69002a 0xcde2918336940f 0x132a511c51f0369)) (q (w 0x136c2974a298f76 0x1942525c4cb0992 0x1292529c50b0b8e 0x1aac083816f004a) (w 0x2a2e3ad89550eca 0x2a762e883bf0b01 0x2ad60b6802102d1 0x2b5610e83ab0e1d)))) (q (q (q (w 0x199a56cc5251ce9 0x2bae32386450c56 0x127c023802506dd 0xdbe0b4816f094a) (w 0x271c3088cdd177d 0xb6c024810a95e3 0xc3c1898ab502da 0x1bdc5bb86ab15e2)) (q (w 0x2eda024c6110f3e 0x181c262410b9276 0xdd41bb84c495ef 0x2ca62338b409627) (w 0x2cf636e87790b69 0x159a5a0c3430099 0x32c46f14b438b16 0x29f61d18a7c96a3))) (q (q (w 0x23bc57a8b6f097d 0x254e16a8952897f 0x2bd600280531145 0x2dbe0f681f10b09) (w 0x3aaa5c1c82b0772 0x1f825c2c52b0a52 0x1cd25c6c86100a6 0x7b42c44b9f8b82)) (q (w 0x35545cf4bbf83e2 0x4c0068017063a 0x3ccc41f8c9b03e2 0x1db43da80fa97b3) (w 0x66c5eec6f30dee 0x355439a8bdf842e 0x1c6c0f8831b0eae 0x5c009800d12de)))))) (q (q (q (q (q (w 0x3ccc5ec883f1936 0x3b3c04e82d097b3 0x7ac009825f049e 0xb462cc826503da) (w 0x195a600cd611065 0x9ac132865f06b6 0x2c62600cc010ada 0x118c2a0875b1486)) (q (w 0x6c417849709de 0x18e431e80f10aaa 0xc0c18383151902 0x7bc00b831b13e2) (w 0x18e60f58013001a 0xb142e08e910de5 0x2c7c38d87350336 0x4c00680170b32))) (q (q (w 0x20fc640861f105e 0x4c39586390eae 0x2bea521c017001a 0x2c6613281ed1e12) (w 0x17040cd81a11aa5 0x5c2318b190e6a 0x68641f8013001a 0x1e1411b8b150aed)) (q (w 0x66c3798acd0eda 0x33dc39a85c1042e 0xb140d0882f0cca 0x1c6c31c8757107e) (w 0x5c009800d063a 0x2f643958c011486 0x686009800d002e 0xc6c18380050aa9)))) (q (q (q (w 0x20ac0f5801303de 0xc7416846398342 0x290e41d856d05a3 0x17045218bdf0e35) (w 0x3400986390eae 0x2c1a521c83b002e 0x15dc2df8db509fa 0x2934799872b0746)) (q (w 0x66c37986f50eda 0x290c39881a11056 0x85c41d86390eae 0x1f64009800d002e) (w 0x68416888128343 0x68641d87d90ada 0xa52168c2c50e35 0x20cc2c58afb129a))) (q (q (w 0x7c40f6883b0342 0x122c24b41a184ca 0x18e61588364852b 0x7b40f5809d04a2) (w 0x34943b1879f0e1a 0x3400b879b0f0a 0x299c38d4a438026 0x343cf870d1486)) (q (w 0x16fc3068013002e 0x1cac0f881ed0b06 0x20cc00b8013001a 0x293620d8e7c9487) (w 0x20aa566c58f1025 0x4c0068b0791ae 0x255c6204b15802e 0x1cb424581f103d6))))) (q (q (q (q (w 0x255e0098017001a 0x1c6a14ac62b0529 0x2c662c78569079e 0x118c2f68c9d07ad) (w 0x5c2c7871b058a 0x7c40f58013001a 0x1e6c3c2879d14da 0x9c58c4bd98c22)) (q (w 0x5c0ed854b08aa 0x7c40f58013001a 0x2c142084b198932 0xfec244810b04ea) (w 0x6c0ca89c70f86 0x13f428e85151632 0x9ac009800d002e 0x1bdc1df8835103a))) (q (q (w 0x18443cd87850f3e 0x19d40868d268913 0x25543cf870d150e 0x18443c989270f2a) (w 0x2c642618496950f 0x1440a88a870fee 0x238455b8ba90c46 0x2f6441784890c9e)) (q (w 0x1e4c3cd89270f0a 0x255c1ce881d0c22 0x2c544198bbf077e 0x4c006872b1486) (w 0x14945c94489802e 0x2a1e648882e92af 0xe744ab8bd9105d 0x4c006872b177e)))) (q (q (q (w 0x2c542448731002e 0x5c009800d1066 0x354c56644899486 0x1942566c82f08c6) (w 0x4f45ad4b0589fa 0x249c5828b158996 0x31e441f86150f26 0x4c24485bf1486)) (q (w 0x13f42928a86960b 0x19840ef854c950f 0x34943b18a87159a 0x2c14306879b0f0a) (w 0x16fc00b800d0e56 0x20cc52184890026 0x4c0068017160e 0x65c49c872c8913))) (q (q (w 0x3400b858d1706 0x122441981eb0026 0x5c46b81a08913 0x6a521c013001a) (w 0x343968cfd10fa 0x1e7c3868013002e 0x3400b87330c1e 0x353c1844a878026)) (q (w 0x2a1c40b8555159b 0x155600981eb03de 0xcec18b89e10e35 0x7ac0f78309060e) (w 0x3440b81a10fb2 0x20ba4f0c0170026 0x25541ad8ad91592 0x1ccc13582650f2a))))))) (w 0x4c00680170aaa 0x18ac24b847f0c1e 0x4c00680170036 0x6b7))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(2,712789),(3,207993875794555023565875363844),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(19,954878033323925636),(23,126033025614159698469126149),(28,98967322140813),(31,8560307180278673342613),(36,4464589483685049475094),(38,69825498415157),(41,14295179351),(47,13825794191),(52,69823804943402543954854023),(54,1261055727171215367),(70,64381978300462753186365464),(95,8120377364),(96,122060489285782),(117,8120885301),(118,117661972979867),(119,1044952225498603718),(124,130857387614409),(125,14094924830807067254822),(133,1396185711593791535),(137,15717068780757343856017412),(138,25388475337673277540712452),(139,1261054627659587589),(143,101167217746067),(169,8523206493555462152217),(172,51682885181460),(177,83573018247301),(188,29140413874205),(197,224857241894961),(201,4026941462),(203,8120885333),(204,21475172369),(205,170431214952489),(208,10939727896),(209,1445703310819639303),(210,572008833749524500),(215,15975150599754777567237),(218,140752589668571),(219,1657394489109307437),(220,176478864670761),(223,62870636581021727692275848),(226,8560307180828496396456),(240,15089819494550180372486),(241,1040449724912705683),(242,8120606758),(243,7416352313939464470676),(244,1477255999693332548),(253,1315075283132653572),(254,1540282755445891091),(262,810742502202318980),(271,10847144907794660253702),(276,105014636109975),(277,126455716831366),(279,1950091627557437481),(282,222122824515637),(301,8560239617486827618436),(305,1040433780048076967),(308,9187550532977523703905),(310,8486204891529061244949),(311,102266259734690),(312,6491064351629503745803994167164934),(316,93098061391700600899706884),(317,1315111018065862660),(319,29319661187924842210730009),(320,1153022671824756909),(322,8707881124070914588813),(329,118211795853513),(330,140202162692259),(331,117111478493331),(333,15680227885003563122702),(335,4058747619210361987094),(345,21475221545),(346,1783483730447704105),(347,21475221521),(349,1819512527466668073),(350,200118431883308),(360,756685010740740145),(364,33551491928950896100589612),(370,102266662445202),(373,1117015859333357621),(379,136904768299161),(394,828761848245624985),(405,1148538315932745878),(406,15385134029617613914138),(407,9445881510100792148124),(408,510084495341827310257418862726),(410,1153045213423829152),(411,9445746393866841620625),(412,1013428127148482695),(419,11363433064927097757716),(424,851279847053607069),(425,15235457220),(428,140202833780889),(429,77075035341646301831544852),(436,80273342496835),(438,262474421489161483201370275844),(439,6896712543703496560642099014475796),(440,4685896366076104933396),(441,887298196832829572),(442,896305396087570564),(443,950348591616016516),(444,124804368744580),(449,6789163017631221293095),(450,311994441502579288907440308268),(451,99143871076905710380458054),(452,127005673848919),(454,1044947826981871749),(460,1148541614467727558),(461,954875284611965060),(463,734172511369601045),(466,423386198627786759),(470,12027664488512367419398),(471,1153058955708448930),(472,12027736550504854511622),(474,9408884439714182586569),(483,963883583378350214),(484,1035941177416278150),(485,70126184003809830262612121),(487,202326044966953),(488,770030744179842629739735072788),(489,29319144656560684773179400),(490,1121506821422514309),(492,6936696433977102311557),(497,2150145887743282344719585862893574),(499,572017632325910608),(502,7859249834636969582728),(508,9150287705672744869909),(509,123709756727450),(512,7416419867933875028103),(513,15053020595190753755202),(515,923326993851793540),(517,932334193106534532),(519,986377388634980484),(520,119860593524899),(524,1013431975439212689),(526,810733705034899477),(535,8560329690578819547270),(537,2251609936497483573855380341899308),(540,32988905996308),(541,486428896494166033),(543,140749166624925),(544,572013783833829449),(562,12101501001654058950673),(579,9371617095063800545304),(580,89620466311270),(587,16778936483),(602,202317320953929),(603,118211795386501),(604,16711999713),(606,572013783833526319),(607,1022615853111144877463259627542),(619,1531276106215890964),(623,122608030015634),(624,1013431975439179921),(625,24092491814),(629,6198808653876867432469),(635,122060220833990),(642,14905541226990418763829),(648,6510313489),(649,93089723346285693870686214),(651,16711950537),(652,9187523493784418500680),(653,69825901289545),(662,139653010940118),(664,119861197578446),(665,9445881521098660233422),(668,112713432014993),(675,72241877799447149084442760),(682,734170860021792852),(684,69826371133481),(698,3800421130838011592726),(700,14647043593583743655945),(702,210015244574807),(703,119861063336142),(719,102770058275970783923052564),(724,222122824515613),(725,3456759802610970293228242346074146392454111236),(726,614066622311299973877240742008),(727,16779149433),(729,65804250032556289356926093745115840553),(730,200118431744044),(733,1017926228882333860),(743,13503584176538181550126),(748,139654017630414),(749,131407076245678),(750,139654017433774),(765,13245226163519336554518),(766,175929175703597),(768,53332622778409),(779,1002816059322052934992117514246),(784,1261054628464893974),(788,17114800312),(794,1017933926738911410),(796,2621617),(800,1540282755714834454),(805,2150175605558665681361281499701254),(810,140204444541135),(811,1153061707775983790),(813,1153061706366836926),(820,7464179298092780476264407829102596),(821,1751936540138848260),(822,1769950938648330244),(823,17180876861),(824,3449113),(825,1751958533056086060),(826,1823994134176776196),(827,1842008532686258180),(828,95668787273862),(829,1769972931565568044),(830,1044959372659425413),(831,139652338819167),(832,188022595969049),(833,1540278906014556182),(834,59378997100592),(835,270242367599198216),(836,178283314408939000453610389508),(838,3350793),(839,3318029),(840,69825901289525),(841,14610172612438741082118),(842,3318031),(843,3350799),(844,3481873),(845,13023761630398553096200),(846,9482671413257758474408),(847,1612345298024710185),(850,3375152),(852,3514649),(853,3547417),(854,3318043),(855,382838957232504857),(856,3547421),(857,3383583),(858,127007083274373),(859,3547423),(861,3252517),(863,3350821),(865,3252519),(866,252559716987521837668862312452),(867,15089896044747857125382),(868,3800421137436624887830),(869,3449129),(870,163279154626568),(871,572010484829167641),(872,3547433),(873,14352044320389790793794),(874,14499618272979467206722),(875,2629913),(876,262472305979671133941301526556),(877,1819512527466643500),(878,1842030525603495980),(879,14942340130748496445506),(881,20737073190),(882,21476933882),(883,262470492295739760873408970758),(885,3547445),(886,122060220833942),(888,3449143),(891,3547447),(892,981897982156013608),(893,32038784983802034472189980),(895,3350845),(896,80273342496875),(902,3547457),(903,463918595072901145),(905,3318087),(906,25388475337674377253666820),(908,3318109),(909,756685010740740136),(912,5903647236803349586053),(913,180876911181872),(914,12081062043),(915,17114693857),(917,900800198816596040),(918,954843394345042004),(919,14610298737421724516418),(920,1143994578694602878),(921,963850593599782998),(922,1035908187637710950),(923,684627416702812184),(925,69825901346854),(926,32040076413534073967386652),(927,3514709),(929,1148554809278111897),(930,1612459097813557295),(931,123324010841229073163264048),(932,111224717607301132627345436),(933,117110337872029),(934,74959156857857227945844756),(935,1585320401323032655),(936,8744644003431160627348),(937,1008886589873487968),(939,810728206269186100),(944,1261037034399662085),(945,657604719426961424),(947,8120664112),(948,140752589545632),(949,3449191),(950,3481959),(951,900789751375331395),(954,8301845569623179599924),(955,4021795574921199894572),(957,47832312971293),(960,262463237744544753136515039236),(962,3481969),(963,51177427936563469212387987540404125700),(964,3468379737509561810964),(966,21476925689),(967,51177427936563469212387987541813526534),(968,1117012568181407864),(971,1052320368575715199573876351014),(972,17114603581),(976,1540401503775940681),(977,1040471),(978,1148541615004549255),(979,17181958317),(980,8781695141208057561256),(981,66524480446484),(988,1148544363917983950),(989,10134429749),(992,1445715960773869616),(993,991292),(1003,15053034108739421585474),(1007,3557007382),(1008,117661972725812),(1015,572024229798051888),(1018,66522131382292),(1023,7859069664260307075112),(1032,202318663221295),(1034,17114800316),(1036,140753327612091),(1037,851228161550262292),(1039,140754602934458),(1040,1035946125218201747),(1042,16711590057),(1044,20892398829588),(1046,1477290092405530632),(1048,14295474323),(1051,1035926878865449012),(1052,136904701288601),(1054,193529013477473),(1058,991249),(1065,1445702215133593620),(1069,7859263343234412232836),(1076,12987985061900783788040),(1080,194065480204308),(1082,3579091732646768853012),(1084,207265190248496),(1085,7822320286348798533641),(1086,21475270685),(1088,1445681871416770596),(1089,9371648634557662142485),(1090,20804984882),(1091,945862966064886546096540926079),(1093,1116972980930379896),(1095,139647641436281),(1101,1035941177416278159),(1108,1035886744006369328),(1114,2693494877130267500564),(1119,5679337159514763458467752835358745),(1123,12101424440460393652249),(1127,1585320400853270605),(1129,103366442377268),(1131,657599221734514775),(1132,2892057),(1133,227057674805345),(1134,6936804533563372576901),(1135,436896997979660308),(1136,210015244501075),(1137,436896997509898260),(1138,66526157971481),(1139,1540284404713701401),(1140,11363577188362718978073),(1141,1387155418501259289),(1142,1148536116574019782),(1143,3383639),(1144,1153045213624901785),(1145,3579091728799551922196),(1146,3383607),(1147,68010121075103512023670824),(1148,29138736037908),(1149,46732801155094),(1150,15939599238177552580646),(1151,1013428127752904905),(1152,153937466564628),(1153,210015244730471),(1154,1144037465621381325),(1155,1153045214095073481),(1156,1153061708313116883),(1157,117111143047301),(1158,8043501078399339872396),(1159,154484739457046),(1160,20804755478),(1161,1720545490481430550),(1162,188574767759382),(1163,1067472972817219670),(1164,1589810803387867156),(1165,193520556761168),(1166,140754200207508),(1167,20804182038),(1168,20804460597),(1169,30831113605845255811284996),(1170,140203236532431),(1171,3383679),(1172,51177002013391246151768800441105793030),(1173,544975689837912084),(1174,8523538517),(1175,574467956740151986292958314630),(1176,968391031363379333),(1177,126456656355462),(1178,17114800364),(1179,1062948476562636852),(1180,127007888842916),(1181,3137657),(1182,117112082702489),(1183,14094924830807067254854),(1184,2531388),(1185,981902380739707084),(1186,8781690632659889864870),(1187,69825498669141),(1188,4686022490508124471376),(1189,833250051756556328),(1190,17114800360),(1191,64987179143083960426365063),(1192,8264843990133075779605),(1193,391846156487041044),(1194,3416405),(1195,140203706294487),(1196,1049422284114690072),(1197,1062973770363863209),(1198,8560329705974398525606),(1199,3514721),(1200,436900847075950640),(1201,6510329873),(1202,436900845800882217),(1203,1724931989905834064),(1204,8264866510883817201760),(1205,9150490359409638965264),(1206,115465033918161135642271766),(1207,136902687924377),(1208,65894242622850079749456006),(1209,140754603049148),(1210,999917328266346631),(1211,124809469681862),(1212,17114603708),(1213,118211593429015),(1214,3355836454),(1215,6825997952935096811548),(1216,170427658133519),(1217,170434436153382),(1218,169328347742228),(1219,1657462114442936368),(1220,3137905),(1221,70125888860400003864141957),(1222,2547760),(1223,9371635122109512581172),(1224,2951807851951399550984),(1225,66526963810396),(1226,262470492037476332793191841836),(1227,1153031468118638664),(1228,1261048031395127301),(1229,959370087072440467),(1230,463924093772226582),(1231,7933005284632488460420),(1232,11275468849),(1233,1076480171736342663),(1234,66524010545172),(1235,14430150804),(1236,1387137825643929620),(1237,140754267054237),(1238,2891824),(1239,69825498578992),(1240,1044947826982305928),(1241,3416373),(1242,62871706577752443885592712),(1243,3579082728199984545812),(1244,8486204891529061244976),(1245,140204444549304),(1246,2951807853050911178760),(1247,8486484173537817460935),(1248,3449209),(1249,6493974569610130817105),(1250,7047444454062500708488),(1251,991280),(1252,17114603641),(1253,463918595274252313),(1254,123314344747336098826960923),(1255,8301741982433502462088),(1256,3383655),(1257,9372067487466761732136),(1258,210015244525659),(1259,122060489244826),(1260,1531270607113969684),(1261,572017632124469296),(1262,9224371949235441213587),(1263,29058572317),(1264,89620130201624),(1265,1148554800016039961),(1266,14295400581),(1267,117112150016197),(1268,1013428127551512736),(1269,117112082866324),(1270,21475328017),(1271,21475328041),(1272,140754199945369),(1273,127558516768877),(1274,103915527094429),(1275,117112082432133),(1276,9187433413538822389784),(1277,11363577184513824161817),(1278,14295908557),(1279,4026941478),(1280,7416419867934143488133),(1281,436899746289336328),(1282,1044959372659728548),(1283,68010121102127861117100116),(1284,2951807853050911162376),(1285,14295908553),(1286,959355790870757508),(1287,3579082721599223398408),(1288,1076477972109123735),(1289,3449161),(1290,3579091732649990455304),(1291,74960817064825511073480744),(1292,3579091732649990471688),(1293,140754603065566),(1294,3137847),(1295,1396172515172589609),(1296,1261048029516038161),(1297,140752589643991),(1298,95668719894569),(1299,103915996954786),(1300,999917328064782389),(1301,262472608100405034161413668908),(1302,136904768397465),(1303,227052506890262),(1304,169328817643556),(1305,8120885298),(1306,1013429776953188485),(1307,124259512500402),(1308,193522570109008),(1309,127558517104841),(1310,139654017376430),(1311,127558517104804),(1312,124258908332179),(1313,10939457560),(1314,20804182054),(1315,572024229395677264),(1316,123314344747336099095494722),(1317,9371954913972309246102),(1318,1477231810236194886),(1319,328801257382903825),(1320,391858252255797268),(1321,210015244525647),(1322,1121523314298577031),(1323,16778756269),(1324,5704687641),(1325,9187550532977523703934),(1326,828761849185075333),(1327,3221536790),(1328,32988906012692),(1329,19931766822),(1330,193520556802121),(1331,2621481),(1332,9371909852130196578344),(1333,1044962121438535813),(1334,3514697),(1335,24181209932205710035435528),(1336,3578997151558109806600),(1337,53332488560700),(1338,193520556818449),(1339,3578997151558109700116),(1340,1787965337157812228),(1341,13909259409475521249300),(1342,3800466180030908145686),(1343,1261030437330010129),(1344,1860056472005304393),(1345,153941761531924),(1346,1531305793096949828),(1348,756683907134595081),(1349,1589821251701121029),(1350,96717976576180674074034180),(1351,12101501001654193168409),(1352,1387155418031357977),(1353,3579082725450735714312),(1354,4543769842966944693432111093366920),(1355,1477234008990990404),(1356,1783483730447679532),(1357,1612459098283761702),(1358,9408884439714182652111),(1359,495455339148984400),(1360,486442092244631600),(1361,1589814653826416708),(1362,1387141674538803220),(1363,3440688),(1364,680113369231581257),(1365,3579082725447514095624),(1366,3481929),(1367,53332488618032),(1368,127558516842660),(1369,11843170009681141792776),(1370,153933305790469),(1371,207266465431590),(1372,124830151204862004552196121),(1373,227057674731558),(1374,106391670934711007672139816),(1375,20804059161),(1376,170982581944430),(1377,21542256665),(1378,66526292385817),(1379,12544222866021097775172),(1380,12544222866021097381908),(1381,1049455825259896980),(1382,815249400095998073),(1383,1771072098453726330888),(1384,8560302670631463428232),(1385,1585320401457291293),(1386,56630687506439),(1387,74961259836229473207877752),(1388,140202833797310),(1389,170427658059801),(1390,153933305675783),(1391,1400645875143065608),(1392,26389956968468),(1393,1441321209106374676),(1394,1771072099553237975048),(1395,2693440830086247030806),(1396,8560226109437798293637),(1397,136355281371324),(1398,118211795779732),(1399,2693440830086247030804),(1400,8120557590),(1401,175938639593520),(1402,123153423269975),(1403,122060220711091),(1404,16711614633),(1405,136904701427878),(1406,1013428127752904902),(1407,123709756727494),(1408,140753126514901),(1409,14647012054643396198404),(1412,170427859460137),(1413,3557138452),(1414,1148541614467727510),(1415,4058770141607283261478),(1416,226506777952304),(1417,8191322731717166416004),(1418,115460607095948593284980846),(1419,1144051210187161672),(1421,1153045214363574432),(1422,828750302635278469),(1423,16711999672),(1424,70126036420842894237401220),(1425,9187325324955051303045),(1426,1612476689999912967),(1427,117111478722713),(1428,911223011752837758625599791121),(1429,8264848494286016135264),(1430,9371648620262064889941),(1431,936859236700323909),(1432,124257968619629),(1433,1035944471051493460),(1434,1044962122310688903),(1435,1022420481855627428),(1436,12101951365465422241817),(1437,1022418282630906004),(1438,4021867631414518071340),(1439,1148541614467629206),(1440,69825498357789),(1441,1121523315976470692),(1442,140204444541097),(1443,69826371108912),(1444,572013783363846192),(1445,3375225),(1446,8560329696077853819015),(1447,572013783833608233),(1448,33249260505570787199418406),(1449,119861063303365),(1450,66522131365896),(1451,138004548583588),(1452,1477234008990973960),(1453,1720444884764966934),(1454,3579051193653321211912),(1455,66526963793993),(1456,968389374981496855),(1457,1148541605876506649),(1458,98967321780276),(1459,1787965337627713540),(1460,15053020599039849799746),(1461,1261030437598470149),(1462,193520556793941),(1463,127558852591779),(1464,1144041311025496151),(1465,140751784026269),(1466,15975119085003753037832),(1467,20803952659),(1468,1531277205727518788),(1469,1585336894333083733),(1470,153933305774099),(1471,153937332346899),(1472,77078171589914098054824056),(1473,1044962120633180246),(1474,9408843898519966613556),(1475,210015244632161),(1476,117111478452371),(1477,999917328669024391),(1478,117659824758836),(1479,1148536116574019785),(1480,117112082702469),(1481,140203706294494),(1482,20804755494),(1483,1144034165945630846),(1484,13577925161564192383056),(1485,193520556744781),(1486,153934379556871),(1487,8486159873128128307311),(1488,1261048030589820950),(1489,20804157465),(1490,188572552609814),(1491,210562785165334),(1492,227057674731542),(1493,14430150857),(1494,65894021054729772913016965),(1495,1720444884831576111),(1496,9408956494009484279928),(1497,1720444882952527919),(1498,74960337607122626161082516),(1499,1720545490481061935),(1500,1040453574143418569),(1501,131404324577447),(1502,207264854622249),(1503,130857387475107),(1504,83021248274452),(1505,13208332681420103868489),(1506,13209454080476299665487),(1507,1261030437329993745),(1508,66522131382280),(1509,708183308432400696630166290438),(1510,17614157431096058850378155918396276740),(1511,1153024870847905940),(1512,96717976684280812919078941),(1513,210015244501051),(1514,1288081173763186710),(1515,2302073),(1517,2621629),(1518,1400689310483406886),(1519,572017632728227881),(1520,14094897809208564785231),(1521,118211795656861),(1522,108312969494662),(1523,1261048030589820948),(1524,1288056434617171990),(1525,118211794739221),(1526,1040449725718405270),(1527,1265537886321950728),(1528,968391031027835037),(1529,122060220710935),(1530,118207567093831),(1531,1044952225699930276),(1532,210015244632123),(1533,8120606749),(1534,65894390187793823386845316),(1535,12064648055249806393410),(1537,981902380337037398),(1538,26391030841352),(1539,3547196),(1540,999917329072046230),(1541,140754199945385),(1542,176473294143496),(1543,14698586308),(1544,1062945181115105437),(1545,4058747614811979849750),(1546,59485042142226403696183686003423232004),(1547,122060219670551),(1548,999917328870342802),(1550,572010484828905494),(1551,2941239),(1552,122408425186410819356295234),(1553,119688342092277903713206338),(1555,194072326029406),(1556,3579091732646768853000),(1557,436896997510029337),(1558,53332622835753),(1559,1008921229187940551),(1560,193520556679197),(1561,154487894032464),(1562,3579091732646768836616),(1563,70126220933327874010955926),(1564,32988905996310),(1565,7859209291242790887558),(1566,1040453574143320214),(1567,8560221605838304977032),(1568,63476206507170135196876932),(1569,8560329705973257404550),(1570,2302000),(1571,572010485298888726),(1572,7933045816477029769296),(1573,1044949476249747589),(1575,56628070391830),(1576,959382182505652371),(1577,56628070391816),(1578,3579091739247865643028),(1579,131407076245695),(1580,1153061707776245966),(1581,8523395679379461947524),(1582,7564011834922329342097),(1583,69826371133488),(1584,76775608134141813517041800),(1585,8120508433),(1586,122060489285767),(1587,122060220809287),(1588,12027664488512367419431),(1589,170431214927919),(1590,421967749342159459622477478531062644752388),(1591,1477290084553793604),(1592,118211795820692),(1593,193520556703823),(1594,140202431144134),(1595,17614238568165740544017971682778382365),(1599,16711491737),(1600,16711950520),(1601,140204444491960),(1602,127006747828393),(1603,7416419879479216906373),(1604,574472490359563005641641754756),(1605,55617266207344130883035289),(1606,233653603532848),(1607,169337475473461),(1608,66526963810377),(1609,6789217058628868120709),(1610,6789122481387425898629),(1611,202317388062737),(1612,63778253305456582278062212),(1613,16711753912),(1615,69521167673658758919274630),(1616,27716755543),(1617,50780529785106249844572200),(1618,1612345298024783945),(1619,210015244574814),(1620,210015244574817),(1621,495449291499372592),(1622,10330505457795518857223),(1623,828750302635262087),(1625,140751247286460),(1627,136905171460193),(1628,136905037242564),(1629,13577925161558420881477),(1630,118211795796118),(1631,14295834772),(1632,7859128219301800099880),(1633,1720444882952806479),(1635,210563859578960),(1636,14295908421),(1637,14430150852),(1638,77380661294714143546572948),(1639,3023169),(1640,3579091739248268337174),(1641,51678724399123),(1643,140202833854624),(1644,193520556802135),(1645,69521425950599287018160262),(1647,130307766001812),(1648,8120582166),(1649,8120606742),(1650,137454457340082),(1651,136904700715105),(1652,574472490359563005641641754759),(1653,169328817643540),(1654,17181909193),(1655,14295908485),(1656,117112082505881),(1657,1261037034668236822),(1658,170430141210649),(1659,17181909223),(1660,12544222866020157857817),(1662,118211795460249),(1663,262471399174598936929398964252),(1664,140751784255693),(1665,262463237486299344951694114820),(1666,29058572313),(1667,815249400096071828),(1668,136904298971344),(1669,1044962122310926447),(1671,138003609215111),(1672,17181909161),(1673,11843246591219194896409),(1674,117111478526085),(1675,16711950505),(1676,118211594543254),(1678,846776247090618516),(1679,1153058408905474200),(1680,1387155418031472669),(1681,12618969113984703447062),(1682,202317522083857),(1684,170428396429350),(1686,8560329699926145007752),(1687,32038674249289998237212676),(1688,136904701313193),(1690,8120606745),(1691,6641530511650326749316),(1692,2695489),(1693,14430150789),(1694,8523620369),(1695,8560329705973995921606),(1696,118211795656857),(1697,20804182041),(1698,140204444467390),(1699,140754200355017),(1700,140204444549345),(1701,140754199847065),(1702,122060220809351),(1703,1548409),(1704,3547177),(1705,202317522141225),(1707,515036255277526834930159779856),(1708,122060220833927),(1709,118211594215559),(1710,1121523315238314152),(1711,860291444757594268),(1712,17114800359),(1713,1261037035473543173),(1714,196819494387759),(1716,981901280825409620),(1717,1153058408905744572),(1718,139654017433777),(1719,65894242622850078675615876),(1721,8707908162161353261224),(1723,64381498707634834069553192),(1724,981897982155882520),(1725,1013429776953188487),(1726,9445858985507129245780),(1727,227055460081689),(1728,1153058956379537570),(1729,115464960131184840669831236),(1730,1585320401457192977),(1731,1747420847360221188),(1732,1819630178432040989),(1733,117111142981785),(1734,1585320400316342301),(1736,9371914347487110922366),(1737,66526963794000),(1738,950360688592978068),(1739,1819630178432000029),(1740,127558516908205),(1741,16779149373),(1742,1657462109946781713),(1744,591805464999363113124680237190),(1745,8744801638765309755528),(1746,8043721778971679006760),(1747,16712007905),(1750,123323420585954960468361245),(1751,7932928713543084351635),(1752,959381083329470617),(1753,42373990416197056582913398255519932552),(1754,140204444598494),(1755,991279),(1756,202315508604967),(1757,111225234093610052337893442),(1758,122060220457095),(1759,122060220211335),(1760,1040455223679312073),(1762,1819630178432098350),(1763,792313664997628419433094881326),(1765,1013429776952729733),(1766,574472490359563005641641754771),(1767,124808865546388),(1768,153937466564616),(1769,193520556818509),(1770,436900845800882224),(1771,9150292209824074612856),(1772,3137596),(1773,871606505633623526136498110493),(1774,2150165702038314504837535380291612),(1775,900803494196871191),(1776,4685968444013859643440),(1777,1657385142522028080),(1778,1261055727976554521),(1779,1720444884026662999),(1780,1008926177124515936),(1781,262470492037476332790507159556),(1782,62642100628893170294757094571572215836),(1783,1017930627264356516),(1784,954848886466486293),(1785,8191322730618124664967),(1786,549710364806472495737670254724),(1787,810731502656217112),(1788,103915929854108),(1789,8560329705974398263431),(1790,119687567288493311217205314),(1791,15089819494548301324294),(1792,117111478493317),(1793,1071984270166999175),(1794,66527366266921),(1796,828750302635253896),(1797,238051180060713),(1799,210015244730415),(1801,169330495365149),(1804,27717001303),(1805,8523817047),(1808,20805115929),(1809,8301845569623179034640),(1810,69825498636336),(1811,7342691439533838475398),(1812,492749102924242514252317917318),(1813,2150170653798360943369593620054020),(1814,1842030525804879918),(1815,69825901371440),(1816,8560226109437932413073),(1817,97318457409577),(1819,10920801280799883427865),(1821,3800466176182147686438),(1825,26389956968456),(1826,572013784035156041),(1827,572017632325853209),(1828,572013784035155993),(1829,21475328045),(1831,202317522141229),(1832,262470492037476332793393225777),(1833,3022896),(1834,262474118076930293647676858374),(1836,1477232909882040388),(1837,1720571878760570950),(1838,69827109306390),(1839,14295474309),(1842,1612356293946564646),(1844,8120967255),(1845,20804984885),(1846,1657368647431487533),(1847,119989023840511190087385094),(1848,202316515500080),(1851,991273),(1855,1544804498089426982),(1856,137455665422524),(1858,202317387923473),(1859,13578443008993101709356),(1861,1387137825308483604),(1862,210015244501039),(1863,124257968693412),(1864,1914090321282146352),(1865,51177427936563469212387985891740778502),(1866,9445881521099935301794),(1869,140753059291337),(1870,1148544913673797807),(1871,202317387923497),(1872,175928101806101),(1876,1035947774888738918),(1877,981897982156111924),(1878,1914099667869425712),(1879,127558516842665),(1880,59243416400319521383055493),(1881,9150598490336890331256),(1885,6491133664182224201560955526725638),(1886,1819512527668027438),(1887,8264952076524132671509),(1891,40133852315665),(1893,1072076023511010966559896256518),(1894,136904701190297),(1897,436896998315434009),(1900,314470321581096005162735452204),(1902,193520556802065),(1910,1657385142521823249),(1912,2621457),(1914,123314344715804304164331586),(1915,93098061247583763556368388),(1916,837766848812695697),(1917,56494339993988603185526910993064755220),(1918,851279296895164548),(1920,2150173130585465942759040969359388),(1921,12101501001654192971784),(1923,226505905594448),(1926,136904298537113),(1932,2576140874392338483305826174320684),(1933,1044959371854258309),(1934,8560329705973257265287),(1935,631419546256495266526410383522),(1937,9371990951566763212966),(1938,8560329705973257404563),(1939,981897982156275784),(1942,810742502202318983),(1945,17114800329),(1947,1771072098453726330897),(1948,262463237855265752722788368388),(1949,1121506819409166376),(1952,17181917389),(1954,9187163165676215336984),(1955,170982581788766),(1956,572013783833550889),(1958,4021795576570601553964),(1961,572010484828807193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596662 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38143078bf5156d 0xd6c3984a87842e 0x353c4698173150e 0x4c00687330912) (w 0x205c09380f1002e 0xc5c6a788d286b7 0x278440b835b1026 0xd6e3ec81a11486)) (q (w 0x20741a1810f1d25 0x16dc2b449e1906a 0x2c162488410950f 0x2c1e294852b0821) (w 0x1c6c58cc21703c9 0x5c009800d0912 0x1c34778876297b3 0x18443a6879f03b2))) (q (q (w 0x5c009800d0c16 0x3bc405887628e9b 0x1fdc3a6819d038e 0x9ac3d5833b0686) (w 0x183c3cf870d0812 0x67600b8013001a 0x3af433a821d1489 0xcc2135c835103a)) (q (w 0x1d8c0ec809d0162 0x101413282b10592 0xb5469087f717b2 0x1554307879f0dd6) (w 0x1f640d08a4306b6 0xd7c00b8013001a 0x3f4088826b0e1a 0x1bdc16a8c6b033a)))) (q (q (q (w 0xd6c2aa860f0f3e 0x1f640d084891486 0x2c1c0608410833b 0x5fc0f3832084d7) (w 0xcc63e181a083cf 0x1bdc187813d0181 0x104428f860f0f3e 0x148c4f48a288e9b)) (q (w 0x1d3616a81db0e9a 0x20744ea8b9b1329 0x1e744af8793124e 0x1bdc635833d0682) (w 0x1d3441786110f3e 0x12242aa83430fee 0x674198883505aa 0x1f640d08a430e66))) (q (q (w 0xd6c009800d002e 0x2f6607e8e6e9453 0x874263847f093e 0x2c1c6718a45027a) (w 0x10b45248a290e62 0x2a643ca8955103a 0x1e7c37b8c6b0dba 0x1fdc3a6882f0c22)) (q (w 0xb5424485550686 0xcc419e88350682 0x6845218733033a 0x3400b835b0fb2) (w 0x172c5c345558026 0x4f4135883f1452 0x18443c9892719c6 0xd0c3fb874d105e))))) (q (q (q (q (w 0x674244835b0662 0x3400b8a430e66 0x15540d087d90026 0x6861d38a78833b) (w 0x9ae10e83a70aed 0x204a198c485093d 0x13f4262435b8b32 0x155627e8c668913)) (q (w 0x354a2bbc4430791 0x118c1ad82c51ca6 0x394c6f1435b8b7e 0x2a3c69c83648e9b) (w 0x7ac59847d9858a 0x15e40b74a2983e2 0x205c18480f102d2 0x7bc36f872f1d7a))) (q (q (w 0x67441a881d03d6 0xdec5144a438676 0x118c21e8e590bca 0x2efc5cf883e9453) (w 0x37b41ce82950b7e 0x13c42768a4d0e5a 0x235c3998a291486 0x29b43c283650572)) (q (w 0x1e6c268870d0d56 0x32445af879f0f3a 0x3400b87c30c2a 0x118c41a881d0026) (w 0xefc5828c409453 0x4c00680170b12 0x1d32521c1f103da 0xd6c2b342d185a2)))) (q (q (q (w 0x10141cd81f103d6 0x197c6da829518b2 0x1ccc27e83cd107e 0x5c514883b0a12) (w 0xa562878013001a 0x164c1ce87d90e35 0x3400b85830b12 0x6740f881ed0026)) (q (w 0x5c2c982d086b7 0x28f2168c013001a 0x16fc1688b6f129a 0x20ec132829506b6) (w 0x253441f42959452 0xd6c2df82d10ca2 0x329c3c6883e85a3 0x1c3449382d10e6a))) (q (q (w 0xa5429f87650eb2 0x118c009800d002e 0xf5a14aca291076 0x2eac41142d18dce) (w 0x222c46b8733052a 0xd6e0098017001a 0x4241cf8d07102d 0x5940f581ef01e2)) (q (w 0x20745ff83ac873f 0x31a42b843ad906a 0xe7c05f478d8ae6 0x222c1ad8827033a) (w 0xd6e0098017001a 0x20fc18c8f530e35 0x5c006894d0c3e 0x2b3a3ecc35b0026)))))) (q (q (q (q (q (w 0xe245c14a29858a 0x2843b14acf8b22 0x5c15882c904a2 0x7b40f58013001a) (w 0x208c16288130b3a 0x2e0a582c35b052a 0x208c2c88acf0fb2 0x1f660b2835b052a)) (q (w 0xd6c14a8f331045 0x118402a83ac86b7 0x379c2f585710ae6 0x294c48185c10bde) (w 0xa541ad883f13aa 0x249c4e887d90e6a 0xd9438487850e06 0x4c0068017160a))) (q (q (w 0x14943764295833a 0x160c6a48a3c86b7 0x15421d6c58b15f6 0xeb23ecccb30382) (w 0x20bc13281f103da 0x108406a43ad852a 0x35aa411c39b0852 0x2b3e332891d05fa)) (q (w 0xc7c14a8d17105d 0x32040ce8165159e 0x2782567c295105e 0x84c10c86a31366) (w 0xeb439a8aef02de 0x1fc1628757073e 0x209c30c85990e36 0x1994676872b159e)))) (q (q (q (w 0x4c0068295105e 0x240a10cc19d002e 0x16c42e085e71312 0x25e43238623107e) (w 0xeb439a8e8113c3 0x18642cc871b058a 0x4c00680170cca 0x1042582c295105e)) (q (w 0x1da42a885690846 0x7ac00681dd1046 0x26cc3c74b0783e2 0x15435181f50426) (w 0x293c5108f3715de 0x2c1419d8b070ec6 0x29416282190fee 0x1664395871b059e))) (q (q (w 0x99412f875719da 0x1cd40b28835103a 0x288c0ce839f075a 0x209c00287330c32) (w 0x4c00b800d159e 0x15614a882f0cca 0x1cd44d5835513c1 0x1c6c16283ad0cca)) (q (w 0x20bc64080550632 0x4c0068017052a 0xcec561835c814b 0xb14052813b0612) (w 0x15418c871b042e 0xeb439a8c81159e 0x7bc00b819d02ca 0x20bc0f58013001a))))) (q (q (q (q (w 0x19d42d44055852a 0x5bc02380750282 0x1fd43cf870d0d56 0x20745d5872b0c22) (w 0x222c46b8733106a 0x4c00b800d00aa 0x7bc18480f10276 0x6c0ce816503d6)) (q (w 0x353c00680170026 0x5c00980551116 0x18b424b401b801a 0x134c39e40478922) (w 0x104439a842d1206 0x127c01f85b70b1e 0x191424b847f0942 0xa5441a81f103d6))) (q (q (w 0x5c009800d104e 0x2c423a80d4814b 0x221c521824b0492 0x240c32688330b7e) (w 0x20fc13281ed0c46 0x4ee14a882f03ba 0x12842a584c3165d 0x29423f84770142)) (q (w 0x67c023813b092e 0x7744bc883f104e 0x21143b18295105e 0x25541cf81650646) (w 0x18443c989270f2a 0x5c02a888b104e 0x234c1848013001a 0xb9c0f581ef06aa)))) (q (q (q (w 0x6c0ce8be30036 0x1cb409a8acc808f 0x20ac0f581ef032e 0x5c02a888b008e) (w 0x6e00d8013001a 0x67400d8d350ead 0x5c00680551116 0x162439a400d8026)) (q (w 0x24ec6534017841e 0x342928b128037 0x1562448c90808f 0x1543c8865f0c85) (w 0x37a4315837706ea 0x103c203840b008e 0x1561b0833b001a 0xfaa052c59d1299))) (q (q (w 0x1e744af84c5107a 0x284052888b0c2a 0xdd41b980551e4e 0x1c6c778876306ee) (w 0x11c6f48365058a 0x3420784070816 0x15605083ee808f 0x182416988850991)) (q (w 0x341bb837506f2 0x11c38188f50c56 0x296308888a808f 0x2aec65385bf002d) (w 0x341ba8379168e 0x5e1b28703124e 0x5c09dc4fd1625 0x11c398800d058a))))))) (q (q (q (q (q (q (w 0xc3c0378d0283d7 0x1bc40b68ab516ee 0x3409d41ed8ce2 0x1cd42c985808277) (w 0xde43288ca70b7e 0x7b20f7c00d06ea 0x1520f8c4c9027a 0x1ebc0f88f270b3a)) (q (w 0xb0415c876303de 0x1c6c09d80170592 0x103c1b4870103d6 0x101c205837506e6) (w 0x11c398800d06ee 0x12202ac0a5002f 0x2961b282c1028e 0x1c0402a879f0e1a))) (q (q (w 0x5e00b888b06d2 0x1560238e5d0e61 0xd941628f0d0e35 0x1543c88ba90e06) (w 0xdd4264813d0a5e 0x35e4023873106ee 0x103c2058407002e 0x3458984fd001a)) (q (w 0x3dc0838674802f 0x160415485dc808f 0x1db447e40558b0a 0x310a09dc6f30dee) (w 0x50c34441eb8b22 0x250c0068a0c8287 0x102c203840f002e 0xc6469841ef801a)))) (q (q (q (w 0x7d6766838883e3 0x3532109c14f14f9 0x147c6a642198a46 0x97e33081b48497) (w 0xbb4177811103f5 0x1cca132c33d05ae 0x276214ac11b0256 0x25544d98d21021e)) (q (w 0xda6565830a86bb 0xe7e516855f0961 0xeb6258855f0c3d 0x21b4456898f073d) (w 0x101e30b8d88873f 0xeb2208c20510d9 0xbee46a82fb0602 0x30a211cc6cd0471))) (q (q (w 0x19d46cb430180fe 0x334c5ce8ab5000e 0x35fc0ac87030d42 0x51c44688d10a12) (w 0x12244d388b88913 0x215c1cf87f3115a 0x378a244c86d05fe 0x2c5c30f4497858a)) (q (w 0x232a261c8d51396 0x215c46a84c3163e 0x356427e88f28987 0xda458b873101e2) (w 0x22e430f848b0416 0x215c3f984c31336 0xe7c20882fb0912 0xbee45688d510da))))) (q (q (q (q (w 0x53c162807f0471 0x7cc565848b1172 0x215c64082ff162e 0xbec46187f31b4e) (w 0x2354436839f0822 0x96c50542fb915a 0x32fc01e8597071e 0xe7e020890a86d3)) (q (w 0x104606a84490195 0x83414382830c8d 0xb14119428385ce 0xb1453182328893) (w 0x1d32119c857042e 0xe3c44f8489858a 0x232c65b8cb90b7e 0x7cc10682870466))) (q (q (w 0x15d2119c85705ce 0x8ca261c2170746 0xe7c1414233873e 0x235411988c30cca) (w 0xa0e2848a7c8467 0x134e46a8c7f0465 0x1bc10e890f02d9 0x10401e84ac8a5f)) (q (w 0x1a246e844ad8916 0x11407a81050d42 0x1cc40ac8ca112c6 0x232c141839f1062) (w 0x22340a485090712 0x230c3f9822d05ce 0x25ec1eb41598cca 0x1d743558a1302d2)))) (q (q (q (w 0x227c231853f0eca 0xdec4d380f11756 0x356427e848b0952 0x22e425688310e62) (w 0x1fcc33288c302b2 0x1874122861882b3 0x134c11988d502b2 0xd0c4a082f282b3)) (q (w 0x203c3f9810103e6 0x22b417d84d302b2 0x22b2119c61102b3 0x24ac0ac42459756) (w 0x81442b8245113e 0x2694436424581e2 0x5640f987f3048a 0x1e54119424581e2))) (q (q (w 0x9144c789851366 0x1312119c1f301e2 0x132a122c58108a2 0x269a17dc44d08a2) (w 0x2b72119c8ad0466 0x1440b644ad80de 0x3c7462144d380de 0x185e1df8afc8abf)) (q (w 0x9f613e82770ecd 0x22b2366c48f18a1 0x56411988b900a6 0x8ce22c8f0082b3) (w 0x2d0a378c51f0181 0x33c440747018aae 0x48c255472b8686 0x9cc179472d891e)))))) (q (q (q (q (q (w 0x155c52d42f384ea 0xb540808a608e6b 0x1d8e16a8a608e7b 0x614255803710b5) (w 0x1db60ed8d8b195e 0x3ba3c7c463155d 0x111423e40ef8b2e 0x1fde28783e6888b)) (q (w 0x20765fe83b3001d 0x111c03180e9125d 0x2bec02a82fb048a 0x3a61dc8cb70aae) (w 0x346467284dd16a5 0x12ac24580df01c6 0x122c6fd87571996 0x3aaa417ca6b0aae))) (q (q (w 0x21b241ac47508de 0x35ac1ac833b1692 0x33dc43288610fc2 0xd666a58841058a) (w 0x2e2c2a785770995 0x188c3f7483d8a46 0x191c31f89370676 0x132a3f7ceab0b6e)) (q (w 0x1da42a481750886 0x1f4629485b8a46 0x219441e81df0f7e 0x2b7a41ec2c510ba) (w 0xcdc3df831300fa 0x1fbc41e813d02ea 0xb1464083591446 0x85c305859710ba)))) (q (q (q (w 0x33dc4328d4b1082 0x10245d641758c32 0x5d6332817486b3 0x1d5a3f7c2af0175) (w 0x1d5a41ec16102be 0x180c247855f00ca 0x157c4f58a1080cb 0x32dc2c5855700ca)) (q (w 0x3b340ba8863107a 0xf1a442c9f700cb 0x157c134844d1c02 0x218c44286030916) (w 0x1940048ecd02ea 0x118c71d40658b16 0x165c4a5885d042e 0x5d44a6861d10c6))) (q (q (w 0x197c67b88650c16 0x272c6888840910b 0x1f74676886510ba 0x221632f8cf7110a) (w 0x25cc1b285b10371 0x33f4431832f08c6 0x2174162831f02ea 0x162c2cc85971082)) (q (w 0x6e632f861d0c32 0x6e60dc888510c1 0x221616284fd1ba9 0x205c2db8b851d29) (w 0x6e43f0865f0c56 0x6e6324860b126e 0x5b455a8ef10d11 0x25bc3ee814716ee))))) (q (q (q (q (w 0x221e42e88591082 0x221c3ee821d157d 0x1c3437b86ab1296 0x329c5a387b5058a) (w 0x326c0748865106e 0x1f8440b860b0b2e 0x21b4287885d0932 0x145c43140e98372)) (q (w 0x1562074c85d01d2 0x21b40ba8863106e 0x1f8618f88410372 0x21b40ba8e2510c5) (w 0x192443c2c50372 0x221c4308bed02e6 0x217c42e831f0fc2 0x348a032c84101d2))) (q (q (w 0x4ee10b8e7f0276 0x326a3f0c2170e75 0xfba032c85d00ca 0x2841c78c0f103a) (w 0x2ea43818ef10f7e 0x218c3ee81470a1e 0x205c1498da712de 0x167442f81b910da)) (q (w 0x221e42e80e900ca 0xf2e72383cb0fb9 0x2174032859d1b4d 0x252c72487dc911b) (w 0xf2a469c22d0c16 0x7d44468863106e 0x1942ce888710c2 0x21b442e80e910be)))) (q (q (q (w 0x2c7c43240658372 0x1940dc886d1c8a 0x6e4722886c81d3 0xb146f043cb80ca) (w 0xf2c4328cb70b7e 0x21b428380651082 0x234c43243cb8372 0x21b407483cb03ea)) (q (w 0x1fdc43640e98372 0x7d603284630372 0x19423185c10fed 0x2e621e5c1b910da) (w 0x25543c28cf906f6 0x13bc532875b0ebe 0x19423183cb10ca 0x27546ed48878ff6))) (q (q (w 0x2ab438689270ebe 0xe741eb87290e3e 0x171c665837b1892 0x221c42f848b03ea) (w 0x6e4436886710b2 0x19423180e910c2 0x219476687dd0ff6 0xae437d471f8796)) (q (w 0xd941b08d290582 0x217a443c70d0dee 0x4f40838c5b105e 0x7403a8ab502de) (w 0x2ddc26982b90d8a 0x1bdc355888706ca 0x219c42c88170e1a 0x3b343ee822d00ca)))))))) (q (q (q (q (q (q (q (w 0x3a4430871f033e 0x3a61e588650b26 0x21b407487651471 0x3a603284630372) (w 0x125a1e5c0090271 0x339c0fa4497906e 0x1bdc3b58a9a83eb 0x125c46d877e89a7)) (q (w 0x3a442081b910da 0x1960fa886500ca 0x218c0ba86651a3d 0x119c4c8406580ca) (w 0x29fc2348c3281d3 0x6e616d878082eb 0x1eba0fac91914c9 0x125e32687b509a6))) (q (q (w 0x38c26384dd0c11 0x155c24584ab01be 0x134e438854081c7 0x4e41e2883d0991) (w 0x2e1426344dd8eae 0x31d463283c88d8b 0x1dae22987ee8e3f 0x1e0603a806f14f1)) (q (w 0x23b23f7c4551b25 0x20be22384431212 0x21aa438ccf70a65 0x249c49f488780ca) (w 0x234e2e0888d93a2 0x235e2df80f9106d 0x132c035813d02d9 0x2e3471887dd07e2)))) (q (q (q (w 0x7ba46dc06510d6 0x18c073842f0d6a 0x3aac248832b0c12 0x16342c285d11476) (w 0x2e341dc80f90aae 0x39e315806510d6 0x132a217c7250c11 0x1f7409e894f1c52)) (q (w 0x2e8c187820f0556 0xc941938d2904de 0x13bc05089950ff6 0x364c4208b9b09ce) (w 0xb042f082c510be 0x19743e189c71756 0x21642db85b9170a 0x17142e1881710ce))) (q (q (w 0x36743df879f0dee 0x1e744af895710c6 0x1e1446b886d0c56 0x3e4432860d0f36) (w 0x1944358b8d0b7e 0xaac31585ae8557 0x21ac5c688d710da 0x207426542ab80ca)) (q (w 0x21ac5d58b8c8b5f 0x357c32e45e180ca 0x10ac569828909fa 0x14e423986450ff6) (w 0x217c31585b70716 0x1784307879d12be 0xc3a144c06510d6 0x4f41ce85710bee))))) (q (q (q (q (w 0xa245c286c5098a 0x1e7c37b8b8d0556 0x36743df879313a2 0x183c3cd87850c56) (w 0x19443580e710ca 0x236c2cd8b648d6b 0x2e14755881d08da 0x1efc3cf86ab102e)) (q (w 0x1e6c3c2862b1b3a 0x2e3435a84910c1e 0x1efc144806510d6 0x1e6c3c2862b1b3a) (w 0xa26032886b0c1e 0x36743df80a116c9 0x183c3cd87850c56 0x1dda35ac06510d6))) (q (q (w 0x179c230845b04fa 0x133c42082c51aa6 0xfac1f9881d0b36 0x1e14155881710b2) (w 0x2e3435a860f0f36 0x1fbc35ac06510d6 0x255442f849d06f6 0x21ac2f0860f0f2a)) (q (w 0xe742b846c580ca 0x11fc2fa84c50fdf 0x13942a9842e91af 0xe7440e85710922) (w 0x27445c2862b102e 0x39c432860f0f26 0x1944358b8d0556 0x27d42ad8aea91fb)))) (q (q (q (w 0x11b42eb86b511b6 0x1fec47e8c751d56 0x2e1446b86c509de 0x217c5c682ab102e) (w 0x1e4c4e8879f0d56 0x18ac6ce87bf0a6a 0x1784307879b0f0a 0x19443580e710ca)) (q (w 0x37e432245d78512 0x10142db85390bb6 0x36743df82890bae 0x183c3cd87850c56) (w 0xa26032886b01ce 0x2b64330890718ad 0x2e34144886312ae 0x39e032886b01ce))) (q (q (w 0x155c2c682a90b09 0xa262ec85dd0772 0xe741dc88d310c9 0x249c32884fd162a) (w 0x39c436860d0f26 0x1944358b8d0556 0xaae488864c81cf 0x32622ebc5250f71)) (q (w 0x101448245d98132 0x17861be8ac68bb7 0xf5c1f0804b0761 0x155c2c78dfa8d6b) (w 0x1ee61e284c88d8b 0x131c1ce84fd1431 0x4b425b48d78992 0x34642bf48db907a)))))) (q (q (q (q (q (w 0x236c24584c70a52 0x241609489ce91fb 0x249c4698bf5194d 0x13744328b4b11a7) (w 0x33f469d84ab023a 0x236c24588fd10da 0x37c1ba44dd910e 0x221e27b8d590dda)) (q (w 0x13921e5c0110795 0x3aaa46dc4a91c4e 0x1f7247ec51f0a46 0x1f743fa84dd028e) (w 0x19426e80f110d6 0x31bc2654909934e 0x1fd43ce813d14da 0x9d41b2490b8c2a))) (q (q (w 0x2446024890f8f86 0x246630a879f0e1a 0x2652299c6310a65 0xab450d4435886a) (w 0xab631586591b02 0x122c6778887134d 0x24be22b8c728cb3 0x170424b85ef161d)) (q (w 0x34c0ec80b4926f 0x4941ac40b5819e 0x3aba069c1db0016 0xe6a1acc5570b1e) (w 0x1c02214c03b0852 0x8fc121858507ca 0x26921f2c5570b2e 0x1d863b081050046)))) (q (q (q (w 0x8dc2f3820f1a15 0xa16142842a9277 0xfde27d83f709e9 0x8242b2828b0611) (w 0x159c33e83728517 0x13d410581ee89eb 0x13ee2488a3689eb 0x82c0078397150d)) (q (w 0x10e0988042927f 0x16ea098c2c51169 0x143f345bb8412 0x1442548b58fca) (w 0x82474749419092 0x255e5a98562929f 0x102e08e812d0815 0x1cd2046c1230119))) (q (q (w 0xb840f747358b16 0x258e185820b060a 0x2bca4b7c6610559 0x18944ca82c10b6e) (w 0x193c2e485c70c46 0x23f45e984130ca2 0x23f642c886709fa 0x97a4b9c58f14d5)) (q (w 0x4bc046425f8a42 0xf660ec83d8811b 0x35aa4bdc6651239 0x1244125498f8cca) (w 0x20be295882e8497 0x2cf24e7c46f140d 0xefc12249d98b42 0x105e20b8ddc848b))))) (q (q (q (q (w 0x14ba074c07b01d1 0xdac494452f8296 0x27861168b289253 0x35406682a10175) (w 0xa8600781ee8177 0x155c64282051641 0x5b40a58dfe93ef 0x28363c08a0782de)) (q (w 0x5a222ec45d119d 0x1d40378b67179a 0x139c3978403140e 0x37fc5be48cf89da) (w 0x281c03a806f0cee 0x1e0428e86929423 0x2fa40e981cf00de 0x271c4228bc916fe))) (q (q (w 0x18343cf86b70d56 0x286616080488d27 0x159a510c3550395 0x1d4a51bc58d0726) (w 0xc3a521c15f02c2 0x16344ae4a4f864e 0x182c4cb495d8aae 0x265e332885d0636)) (q (w 0x353252dc52519ad 0x37643264a638a4a 0x29fe23a8ea894d7 0x77458d83370aa2) (w 0x3204094831e950f 0x2a1c4588005114a 0x14c4524a878cca 0x2c6c4e74a9b800a)))) (q (q (q (w 0x22924e7c1dd0aa2 0x2aee54d88b10a62 0x115423b890b112d 0x1fac55d851f0a96) (w 0x12ac67e837b01e2 0x22c4452848b1996 0x1a4a485c1dd1536 0xc82349c87f028e)) (q (w 0x6ec09380cb1df2 0x1740308df30306 0xf622bbc4cb0aee 0x338c207886506aa) (w 0x1fac2bb813d02c2 0x11dc46488970d26 0x152c0c381910cca 0x147c1fd818f1636))) (q (q (w 0x22c452d88cb1066 0x29fa0c7c1dd000a 0x16dc215419188de 0x171c36c849d06f6) (w 0x193c32888e10c4a 0x249c20988c510fe 0x18343ca879312aa 0x3aa405886651192)) (q (w 0x152c2a884fd0a46 0x296c465818f0322 0x22c40ee819f0a6a 0x27642f2418f800a) (w 0x11bc291854a8857 0x1994464890b08ef 0x15de0c781dd139e 0x3be4043822104a1))))))) (q (q (q (q (q (q (w 0x18fc1a78a870ac2 0x103c4c7843f1602 0x644099862d181e 0x15445b98831123a) (w 0x22c402988c90cca 0x7740c788a50aee 0x3c40d2418f9066 0x190c46584ab0676)) (q (w 0x13f4316825f09b6 0x21943b4854d1d52 0x2a6c464866516e6 0x6464588005114a) (w 0x25ec1a7c1c1131d 0x23243328d010322 0x22c400288a51536 0x6441a785508323))) (q (q (w 0x229454d88c90cca 0x23244bd88b1000a 0x22c40028a9b114a 0x3aa468087d88323) (w 0x332c32c89a70a46 0x6443328a231066 0x15244df84c4869f 0x16dc7548523120e)) (q (w 0x103e74086470bfe 0x19940c88a230382 0x2194164837089b7 0x232c19a833b06aa) (w 0x153452d8ea909fa 0x1f3407884db0ed2 0x6443328a23031e 0x70c072882089b7)))) (q (q (q (w 0x336a072c545121a 0x18fc2ff80e51a1e 0x288c211842508e2 0x232a072c4050cca) (w 0x13f42928109034a 0x199447885490fd6 0xd54432833b0322 0x390a0e1c34f114a)) (q (w 0x1ec164834f827a 0x110c3f588970996 0x3aa442d8523120e 0x63c3e681c301ca) (w 0x64464086651446 0x1994511840f09b6 0x11c41e4407b8322 0x10142a48d0f098a))) (q (q (w 0x271c46440e58bfe 0x63c3e682c900f6 0x63e029884880f7 0x153a0c8c9f100c9) (w 0xa7c60941c3905e 0xcec0c9429f8882 0x24dc2d88796881f 0x10962e08217058a)) (q (w 0x282a220c2ff1271 0xf1c62144db891a 0x53c283813a8a8b 0x19dc6fe8dac8277) (w 0x662003c00714f2 0x14346ed454f8e1a 0x293c13a86fa8ac3 0x1e7c38686f706c2))))) (q (q (q (q (w 0x15de30889c715e2 0x127c24184850dcd 0x584200463f894a 0x57c2498b0c8803) (w 0x1e3e162878e8d27 0xc3cbc1471231 0x20ce1db83f08fb3 0x125a470c4830465)) (q (w 0x53c0d14907842e 0x23bc341830e8347 0x20b4380468391ea 0x38dc10781f315f6) (w 0x1fc50986cb046e 0x15aa416caa7046f 0x35443b2490b8846 0xeec04f8e289233))) (q (q (w 0x2fda4f8c4cb126f 0x28121b4c4a906d2 0x29fe301825b006a 0x17dc2fc85fb0d3d) (w 0x165c4dd44c38986 0x3b6076842e8bf7 0x16fc6a982370f05 0x8de1628463196e)) (q (w 0x2dfc2018a0d0e5d 0x2db422e892f085f 0x1c860928720941b 0x36e05c80db03a1) (w 0x5240fe8ab506d9 0x21aa0e8c50911ce 0x1782543c06516ca 0xb4c27d4aa78be2)))) (q (q (q (w 0x257c51c4abb861a 0x194435860d0f3a 0x39c42e886308c6 0x1945a5886a9587) (w 0x2b1c6508862958f 0x39c648885c958f 0x2b2e032886b10c6 0x2b360738b5f10b9)) (q (w 0x217c563890910c1 0x10f41608e869213 0x299423188cf1ce2 0x2174508845d0ef2) (w 0x1aac4af878501ce 0x18443cf879d0f36 0x218c42c88671212 0x19443587dd1596))) (q (q (w 0x233e107895c887b 0xac43468e710e8d 0xf7c54a83810102 0xe741e0806107ae) (w 0xf06022846302ca 0x19dc5ac80210941 0x15dc0a88a490dce 0x124c3ab80450a1a)) (q (w 0x2b2c42c886708fe 0x1e74536879512aa 0x139c032886b0c22 0x218426e885f10c6) (w 0x1b9a3a3c43d158e 0x35c286857702ae 0xe741e083d70eae 0x219c41e8747099a)))))) (q (q (q (q (q (w 0x1fec56584fd045a 0x1e6c3c2879d14da 0x118c032886b0c22 0x217c43184e710ba) (w 0x274563886109ba 0xf0621e8a870f7e 0xb2c4e28db30cb9 0xf041ec80ad13ea)) (q (w 0x18ac42287bf013a 0x205c42e84631b26 0x13f4561886d150e 0x218c3fd843d1596) (w 0xf06073806510d6 0xf040ec8ef10f7d 0x10f4308879f0e1a 0xf06032886b0ff6))) (q (q (w 0x218c1e084ef1599 0x218421e84dd10be 0xf06032886b158e 0x85c5de8c170625) (w 0x32b221ec79f0dee 0x2e3443544dd8296 0x1034299457780ca 0x149440b896e8a67)) (q (w 0x15de1e0886d0aee 0xf0409e88fd0995 0x1e4c493879f0e1a 0x21ac2bb8b8d0c26) (w 0x83c4a2474780ca 0x23f42df88370626 0x1bdc38683c116b6 0x184c3c989270f3e)))) (q (q (q (w 0x1944358577171a 0x1e5c43547478e8e 0x1d5e433885900ca 0x11542338e230a95) (w 0x1c343ab87dd11fa 0x184c3c989270f3e 0x2e34073885d0aee 0x1fee1e0806510d6)) (q (w 0x21ac3ab87750fb9 0x158a3abc3c100ca 0x278421188410b1e 0x1e1436887bf08f6) (w 0xf5c2ab837b0f36 0x1e74536839d0ff6 0x1c3447e87570a96 0x184c3c989270f3e))) (q (q (w 0xefc073885d0aee 0x1d1c032886b171a 0x1c9427d40e78782 0x152c073883507f6) (w 0x249c47e85570eae 0x184c3cf87930e1a 0x21ac2bb83c1171a 0x22343c940e780ca)) (q (w 0x21943a3839d0c2a 0x21ac0738577106e 0x113c44d406580ca 0x14fc13a843281cf) (w 0x2ecc4ea8bd31ba6 0x249c4af8361170e 0x1e7c3c9879d0e1a 0x110c60143c1938e))))) (q (q (q (q (w 0x10dc2b844338846 0x15de29081b4889f 0x149e29085271805 0x523a3c14118d9) (w 0xcb23abc24b0432 0xc02196c62705b6 0x27419047758a12 0x2e023dfc17d02fe)) (q (w 0x5843dc47dd8a56 0x6e616e81b88ff7 0x205e099812103dd 0x2d9a41ac7a31141) (w 0x2edc14d48378ec2 0x26042e6821b0537 0x20f629480c08b9b 0x36bc420c40103dd))) (q (q (w 0x52c7154859990e 0x12142418025082a 0x2b4c0b4854102de 0x13bc0818ac919f2) (w 0x1e544aa879f0d56 0x2176308879d12be 0x1f9a42fc4310a81 0x29ea430c7e5032e)) (q (w 0x65c45648638212 0x35a2433c8b910cb 0x2292435cc03032e 0x1332436c8b1032e) (w 0x2a6c458488d903a 0x23f657a88ae9137 0xd9a484c2e509f5 0x32ec5ac47c18f82)))) (q (q (q (w 0x155c13485bf08c6 0xcf447442698b16 0x27161598dc491d3 0x1f0623182c50f81) (w 0x9a24f0c49519c9 0x288a134caad0f0a 0xe5c0074a118cca 0xe2433288ae872f)) (q (w 0x2a1e00288ae94f7 0x47c1aa88dd002d 0x308411a48dd8632 0x2a0e3558a829537) (w 0x2b0e68a883103dd 0x1ca2563c4750aa1 0x119603e846516ea 0x2b2640180051009))) (q (q (w 0x26f21a8c3510609 0x235c09e83010aaa 0x1556231830180fe 0x13aa3bac1490ee9) (w 0x1cc21a8c0f106a2 0x16c63044eb966a 0x155c57d81eb0552 0x235e00288b880b7)) (q (w 0x32245cb800b1211 0x99c2ea8d730b6e 0x33a2484c55704ba 0x28f42ee8c43080a) (w 0x162c39a89090aae 0xb9c11688d70932 0x3b3452c87f29213 0x2832484c90910ae))))))))) (q (q (q (q (q (q (q (q (w 0x20e40324acb92be 0x8dc46148399212 0x20e43f98237913e 0x1b1446e4acd8972) (w 0x215c484806511ae 0x9a435348dd959a 0x209442b807f02de 0x220c44f890900ca)) (q (w 0x1fcc25c88c311ba 0x88c63042699072 0x326c6ae895d07ca 0x9a42c883b90e6a) (w 0x48c184426991ae 0x4dc18f483985c2 0x24e246ece010962 0x242613488ad02b2))) (q (q (w 0xb9c2438237846e 0xc7c58f448784d2 0x1f02566c22d02ca 0x1cd42b285bf0b62) (w 0x1fcc39585570b16 0x5642438065159a 0x242444f8269115a 0x50454644879186)) (q (w 0x1bc38686ab02d2 0x14fc61a876500ea 0x118c45c865909fa 0xbdc03287f302a6) (w 0x121c42b859303e2 0x20fc00180f1094e 0x227c13488ad11a2 0xe22243c8c31212)))) (q (q (q (w 0x121c4d388b903e2 0x9a4456859305ee 0x13ae01b84ea85ef 0x1f4a17bc2f710ad) (w 0x114c21d82cf016a 0x36844d185b10baa 0xe545588b5309d6 0x162c39a867d0aca)) (q (w 0x12ac301848f091a 0x22e41bd81590712 0x9a44568487134e 0xbdc1168909113e) (w 0xc6c6ca84aa816b 0x10ee27f8640859f 0x2d416782370fe5 0x564456848705ee))) (q (q (w 0xcec34340b584d2 0x147c5a94237829e 0x2d625c80b485ef 0x1c02243c9d30fe5) (w 0x2d61348159016a 0x3c1a134c0f111bd 0xfc2275c4631942 0x19061f785871346)) (q (w 0x2e1a343c817134d 0x161c18785bf143a 0x1ee46ad83c5027a 0x1341a187d50d0e) (w 0x1f9c245894d016a 0x19416a87e50712 0x1cd618e83190b26 0xc7439a8da70fd1))))) (q (q (q (q (w 0x22d239acb1f0b26 0x1f0639a84991d9a 0xcf441fc3411db1 0x194450e891e91bf) (w 0x131426484fd027a 0x274e23187f69213 0x2b362df82890fc6 0x23d4567c7030469)) (q (w 0x1b7c57d820f148a 0x32dc566842d077e 0x13b42738b45016a 0x1943e087350006) (w 0x369a566c7ed104a 0x2b3656687e90b26 0x14a427d83331a89 0x35e42db89348667))) (q (q (w 0x164c32a8f1f0666 0xcce1ac85570f82 0xb8e31782e319c9 0xbb4178815707c5) (w 0xc37b86eb123e 0x1ed46c143e385aa 0xa3c2df83e30e82 0xb8c131826f0b06)) (q (w 0xdec5f280d70926 0x16dc51f8cb903e6 0x1cd441280650b26 0x1b142ab8acd0fda) (w 0xccc05a83590f82 0x143c3f44655833a 0x35e43da8a110ca2 0xa3c2ea85bf07c6)))) (q (q (q (w 0xb8c131826f0b06 0x81c39b80d70926 0x19439a859303e6 0x1f0436285570fda) (w 0x67419980b506b2 0xb8c131895c87c7 0xd6400584930736 0x9bc2a385828017)) (q (w 0x32dc3f4426384c6 0x27d43268e810b7e 0x1ed424e87d50be2 0x1bbc37b895506ba) (w 0x18bc791820f148a 0x1cdc01b826304ce 0xf8c380837b0016 0xd6419980b50caa))) (q (q (w 0x12642c985570d8a 0x19439a819d0f82 0x30da005cacd104a 0x247c522813d041e) (w 0x2e766800a84c7 0x228a199c16103dd 0x28f402d43e3950e 0x151e2c585570f52)) (q (w 0xc18781b90625 0x164e25c87e88373 0x192117c2d5045d 0x24ea317ca2d1242) (w 0x8c42ab85650b62 0x228c5ec82f103e6 0x201c0288a9919fa 0xd0448f8a451612)))))) (q (q (q (q (q (w 0x19416a8343067a 0xc31788af145a 0x1bac36886f7117a 0x1ed416287b10f0a) (w 0x18ba118c84d0b16 0x2632317c58b131a 0x2c8a32ac84d058a 0x247c187806505a6)) (q (w 0x316a368c13d1486 0x13f42db80c1001e 0x16fc12e86511ae6 0x2bec2c18f23077e) (w 0x194522820f0aae 0x1954368858b145a 0xcec118862f115e 0x8c642682c5016a))) (q (q (w 0xe5c6f485b71971 0x1b441df80c118b6 0x1864032869d04c6 0xe5e2c58557145a) (w 0x18be1078d0b0ca1 0x19562c58a2d16e1 0x19427e862f1489 0x19544578a2d072e)) (q (w 0x23d405a85570b16 0xb141af8703124e 0x2c6b0884d0462 0x316a118c593033a) (w 0x12e411843338666 0x4743fd83728463 0x122c4d38ccb19de 0xccc0af8c5a86e7)))) (q (q (q (w 0xe5e59a8b4c8667 0x49c6498caf002d 0x1f6a00bc31b1b5e 0x16fc00580b50ab2) (w 0x12e66b08231196e 0x8c46b085590169 0x274c42345598b7e 0x358405a800b0ab2)) (q (w 0x8c465b85bf0462 0x28ec0e289428ab3 0x32dc6ae805b089a 0x1644118800b0aae) (w 0x35842ac8591145a 0x14b44eb45598972 0x71431680ed0a6a 0x15642ab858b145a))) (q (q (w 0x8c400584b91ac2 0x7240bc8ac88a5b 0x28dc01e81f30072 0x3b4296849506ee) (w 0xb540e2862d0d3a 0x16c51683bd00ca 0x3584005819d1a8e 0x162c2ab85590972)) (q (w 0x339201cc231196e 0x1774246826705ca 0x1024206862d1912 0x3584516858b0aae) (w 0x441188cb70972 0x162c01c85450012 0x2c2ac840d0aae 0xdcc6e682e48013))))) (q (q (q (q (w 0x67427d85dd04ce 0x1564204840d1ac2 0x35741188cb70aae 0x242c58a2d0016) (w 0x197c15640098972 0x76400b80648017 0xe60f88d5c802f 0x7bc31682e113c1)) (q (w 0x28ec52a85d51286 0x155c65b8f1b0a8e 0xf8c2c8894d03e2 0xe66a386650072) (w 0xf62df8e210b05 0x19202dca351895 0xabc06840398072 0x25c2076cd6d0bba))) (q (q (w 0x5e6238846b1af6 0x6761de8b3507dd 0xdd20e2c00f1add 0x18c32041c9801a) (w 0xe4446e406380b2 0x12344d185808463 0x110425584b10c06 0x3be07785910c3e)) (q (w 0x1cb4077837903d5 0x7c42c8861f0462 0x3bc1de81c881df 0x187c01c872d0462) (w 0xe603281f10b22 0x1cb40f7813713c9 0x339431b856481df 0x186425582f905fe)))) (q (q (q (w 0x1d420e4c5570c3e 0x1c020f5c607094e 0x1912118c4b105fe 0xa2c137834d03d6) (w 0x17fc3038231094e 0x155c57d82270392 0x3bc009858b0c3e 0x2c7c5a982308027)) (q (w 0x3bc00983c3091a 0x4c2c581c88027 0x4dc1cf8d948027 0x4c03240ef9722) (w 0x6400a82a08027 0x4de0ee8ac68033 0x4dc58d83370031 0x157c265413783ba))) (q (q (w 0x7ae2e383e68393 0x37aa113cc230e5e 0x45e08b8b9d1736 0x19c44af850b16ee) (w 0x1c1c3858b4711ea 0x251c1b285bf0e06 0x224444a82c5196e 0x240018899108e)) (q (w 0x24162882c8463 0x4c30c86650462 0x2d403281f10072 0x1fda145c58b129a) (w 0x21342318cb70b7e 0x253405a82310516 0x4c2c586190cca 0x4e03281f10072))))))) (q (q (q (q (q (q (w 0xe61df855f05f5 0x5b20e4c9770391 0x2b0418741f1828e 0x286a118c5f90be2) (w 0x712145c5d10a56 0x13a46684015802a 0x309c29d41c589fe 0xabe1a1873c8543)) (q (w 0x24d415685b70a4d 0x19e217cc6651056 0x175457d823b1e5a 0x8ee00982e7089a) (w 0xcde246862d19c9 0xb9419b891712ad 0xb8e24782e285cb 0x5aa19bc33d1ca9))) (q (q (w 0x29821a6c6f50d52 0x143c6234373867a 0x34143da4375828e 0x38e0718b5286f3) (w 0x1b144b98ccb0ea6 0x162c58f8245063e 0x199453d848b0aae 0xb9c004816519ee)) (q (w 0x34b460143918026 0x28ec1f2823b181e 0xb9c0a98939071e 0x155c00481650026) (w 0xf0e1ac8b1f0b16 0xf1c133801105c9 0x462ab80550bba 0x9bc11282e30e65)))) (q (q (q (w 0x54c00885d51e46 0x240b2801305ce 0xd642c58557001a 0x332a008c3c312e6) (w 0x91436281ef01c6 0xc7c4b980110916 0x155c2c58b1f196e 0x5941c88cf70cbe)) (q (w 0x4600982e70012 0x228414489d31121 0x59400982e702a6 0x16fc4a680b50012) (w 0x162c6d388a3196e 0x21ec0b640b58022 0xec1f886a9019e 0x8fc11e86f503de))) (q (q (w 0x98c249813d0e02 0x111c229823b15f6 0xefc12282fb08a2 0x32dc1ac86c5016a) (w 0x2c7c6d388a3063e 0x4445085570b16 0x59400982e702a6 0xa3c79140118012)) (q (w 0xee2b6820f1caa 0x240098a590021 0x4623880188013 0x3b72009c9230975) (w 0x19205acbc711b2 0x3d1c67a40cf8632 0x6d633281b481c7 0x282c1f9848f02f1))))) (q (q (q (q (w 0x20ca0bcc38f09b6 0xf9a11dc0191af6 0x8fe2e084bd1456 0x12aa122c2170891) (w 0xa82131c62d11b6 0xca436e83e7139a 0x1c3435b836103a6 0x317c3da82b90582)) (q (w 0x74e2e0850f1952 0x293c37d821d04e1 0x247c18982b90582 0x1bdc355836506c2) (w 0x210c0e942a18e1a 0x1994426813d10a2 0x197c42b8009109e 0x1ef45448f0283a7))) (q (q (w 0x1ed43b88e5a85c7 0x24290853285cb 0x359460f8ada85f7 0xde45c343198436) (w 0x286a1bcc5c106b3 0xe4629588ed089a 0x1be21e1c133096d 0x104c37c43c78a56)) (q (w 0xf960cb884a87c7 0x2d9c67944419092 0xf0628783c08893 0x2d9c0b48bd501b5) (w 0x36e03a806f0f02 0x29b45268537070d 0x2d9a1c3c4990f3a 0xf740b7816d0056)))) (q (q (q (w 0x1a5c388838701b6 0x100c369872f06ca 0x1e7c35b86ab0e1a 0x36e3ce8a6d149a) (w 0x2d7a099c1331aed 0x29b417180bd01b6 0x257c5068849125e 0x21443cf86ab0f3a)) (q (w 0x140c30a839d1086 0x65c0c740bd9922 0x1bdc49382aa81b7 0x12aa0c7c79f0f26) (w 0xc3c09e87b90ffe 0x1943cf82d50dee 0xaae245893d0c1e 0x192171c7ff134d))) (q (q (w 0x57c6514135826a 0xe1e0bf8185195e 0x1c7a093c12700c9 0x2a8a228c40d0a52) (w 0xb84032445388c6 0x252c1d682ce85c3 0x17aa167c0650c16 0x229a1d6c5c9175e)) (q (w 0x7fc032447180a6 0xc6e18d806483ff 0x192181c30300c9 0xc140324307860e) (w 0x4be0978064860b 0x192184c30900c9 0xb9c09c430b8616 0x46e08d80648273)))))) (q (q (q (q (q (w 0x192091c12300c9 0xbf4032412b8256 0xbfe17f806485fb 0x19218bc31700c9) (w 0xbd403242038406 0xb7e16f806485eb 0x1921a5c34b00c9 0x8240324205840a)) (q (w 0x82e10580648413 0xc8218fc2e7063d 0xb9c106432185ce 0xd561aa8064841b) (w 0x1c9224ac93d00c9 0x28b403244a785ce 0xa061408064896f 0x19225cca2700c9))) (q (q (w 0x2cdc03244ff94ba 0x14b659d80648a43 0x192299cbb500c9 0x2eec0324545979e) (w 0x156666080648a8f 0x1922c5c9ab00c9 0x34740324591964e 0x17566a080648b27)) (q (w 0x19212dc2e704b5 0x324c032462f9262 0x19065b980648c6f 0x37e232acc3b00c9) (w 0xb9c75f46c585ce 0x1076173841c8da3 0x192380cc8500c9 0x333403247119916)))) (q (q (q (w 0xc5618a80648e3f 0x192392cc0b00c9 0xb9c6b9472d8e96 0x1cde6cc80648e6b) (w 0x19208fc11f00c9 0xb9c197473d9e36 0x54e1738152865f 0x2dc23a5c2e71abd)) (q (w 0xb9c6fb475185ce 0x1a76173869c8ea7 0xe221d7c3af00c9 0xb9c69b438985ce) (w 0x79e17381e68f83 0x1923fbc2e71df9 0x266c03246cd8d9a 0x10e0218064904b))) (q (q (w 0x19227ac4f500c9 0x24fc03245bb8b76 0x20ce4fb8064905b 0x192142c2e70509) (w 0xb9c1e5408d811a 0x21ee4b180648797 0x19246cc94f00c9 0x2fc403248db9442)) (q (w 0xda6173836891bb 0x192476c2e714fd 0x216403249179b2a 0xa5614a806490b3) (w 0x1923dfc2e70f7d 0xd4403248399072 0xb9e1738c8886a3 0x192077c0ef00c9))))) (q (q (q (q (w 0x17e44fd40658e86 0x9401187438942 0x22ac00488a49243 0x24c62ab8a369247) (w 0x24ee08881f91349 0x1fd249ec1251d61 0x2ab45ac493f8206 0x15ca4a1c16f0d4e)) (q (w 0xc424a5c49f0bea 0xae44be434d869a 0x2a2c5cd494f8436 0x8fc2858c211492) (w 0x3af419e8e2d0cea 0x1abc0a0814b1616 0x8fe47d89470212 0x276a357cced1125))) (q (q (w 0x1d8a47dc2c908ce 0x25ec4c780f10676 0x19343378eba92af 0x1c3437589270282) (w 0x1e7c3c9818f043a 0x22dc3098b1903ca 0x170416a887712ae 0x184c0a3818e8cdf)) (q (w 0x258e2e088b712af 0x274439f8ca51df5 0xcec47586e10dd2 0x17bc2f886250c86) (w 0xf82374c1090c46 0x8c25284a111c2 0x2a44289892918da 0x1bac4aa8a1316ee)))) (q (q (q (w 0x1ebc10b821d0dee 0x240c24b87b50f5a 0x201421f828f0dd2 0x228408482af1616) (w 0x21dc41588b30cde 0x199445785c105aa 0x250a337c8af12c6 0x2654082807506fe)) (q (w 0x249c5bb8bf918da 0x140428582d511ea 0xdfe2e0846307ce 0x29942f28e2d0fad) (w 0x1c0c3ac877f06c2 0xf9c160850b06fe 0x118c2e0894f0e9a 0x18ac32e437f85aa))) (q (q (w 0x248c00288b08dd3 0x1eb64f788548e7f 0x18ce31982df0c11 0x313a008c46b0021) (w 0x313a235c2c5028e 0x2284415c2c50292 0xb7c1a5830891c3 0xfa41de84f48697)) (q (w 0xef636685570b1a 0x195427a860313d5 0x1b341f483f300ba 0x13d616f826e87d3) (w 0x12ac06f8d4d1625 0xd6c292848b1a76 0x23ae5f3889c81bf 0x16544a282290cb9)))))))) (q (q (q (q (q (q (w 0x17fc26583b50ba2 0x250e1dc84c50c06 0x157a4a2cd1515ad 0x1fdc2b449638aae) (w 0x12a42588603025a 0x1e443a5865a8fef 0x97c2a487a70b6e 0x196e33089790e4e)) (q (w 0x1e9e4458d151019 0x274418685f70d3d 0x4ac18b830a8d3f 0x34643788b5292e3) (w 0x3e24b9c48b1996 0x77c31b49778512 0x26cc4aa859e8c6f 0x8540ab83108b3f))) (q (q (w 0x3b2c1a08e54842b 0x22824bec6eb0a26 0xd4c502499b997e 0x266c64d82ff1357) (w 0x266e450838f0b2e 0x22841c785971355 0xfbc21985629357 0x12a4121860307e6)) (q (w 0x187c4d58369181e 0xda64cd88a1071e 0x85c16a86e31a41 0x17cc2718e648867) (w 0x22e42e0849709c7 0x2445882171906 0x29142e08bdc892f 0x266c17c88b89337)))) (q (q (q (w 0x24458884b042e 0xbe642584970636 0x22da24bc5c1120d 0xbe645b8f0d05f2) (w 0x22c2483cc7f116d 0x212c45b80090fc2 0xbe4457850f120e 0x91413d8e9e9357)) (q (w 0x1b2c3c286bd0336 0x1c1c384867511ea 0x1dc03881510e06 0x85c6028a5f06ca) (w 0x22c443b8463058a 0xbe445788b70012 0x197c35789071096 0x9ee45b89ab1172))) (q (q (w 0xbe61aa81270609 0x792483c5c117bd 0x2140c049ab8532 0x318c18787c9027a) (w 0x82c16982e10e66 0x164c18583051096 0x9ec308879f0dee 0xc341c189c6810b)) (q (w 0x814045830305a6 0x9ec308879f0dee 0x9ea042c085052a 0xcec042884b1cee) (w 0xa561e08610810b 0x9ea1c1c2e10609 0x32fa042c0850f86 0x17641f583b70816))))) (q (q (q (q (w 0x102e1c78297001a 0x16442c9c5b70509 0xe3c6d8840b002a 0x102e14b848d0c06) (w 0x31da399c443001d 0x110c00a49cd89d2 0x166c4ad83ef0846 0x17642468603071e)) (q (w 0x110e2058297001a 0xfbc12d8a3b0e65 0x1fdc322425b8c06 0x17fc00a84230e67) (w 0x17fc39947f7891a 0x183c16388788e67 0x21e6029884b0f92 0xb1c2f6854f0f15))) (q (q (w 0x16c443c88550fa2 0x165c3fb846d0e66 0x1764245838f04b6 0x1234006840b08aa) (w 0x282c2c88443052e 0xeec6df83ee84b7 0x123c2468014852f 0x102e2838d7e802b)) (q (w 0x25b2090c1211711 0xd32221c8ef124e 0x23240a782d5042e 0x23c50b88ed0b1a) (w 0x2b0c72f88b701e2 0x4845d584a90962 0x96c3f8806b071e 0x123628887d08243)))) (q (q (q (w 0xe3c09081350961 0x153e3bb85ec8243 0xd0c4f789ed12d5 0x4040b786a90e16) (w 0x1fc4090880d00d6 0x8dc41c459184b6 0x26c10282c9142e 0x96c3f8885512d6)) (q (w 0x6a476e423780d6 0x1a644af8bc7018e 0x1c1c384870b0ce2 0x3b720d4c469058a) (w 0x11a40d581a70d36 0x6b434c80c6834f 0x69c0b780b50d4e 0xb1423481a913da))) (q (q (w 0x31e6188006816b 0x69e11683231049 0x2dac0b7806d018d 0x1c1c385867112be) (w 0x35c0d3833b13de 0x1f4404a80891116 0x222424c8237016a 0x484406806b119a)) (q (w 0x1b62c8825b0fe2 0x1b405acbab116d 0x85c5f7816680db 0x23243e882c7029e) (w 0x285c0f783bd0112 0x3407880330272 0x1ac12d87f1071e 0x22dc26d80110242)))))) (q (q (q (q (q (w 0x12c403688c11756 0x123c2544033871e 0x258a019c38f0066 0x3cc003406d8b1a) (w 0x1d644808b6b1862 0x48c0f740078d42 0x2152044cc710c5e 0xef42cd88c91056)) (q (w 0x2eac00888b707d2 0x1fc41c7800d09b6 0x11fc52840c784b6 0xe3c25884a901e2) (w 0x96c3f88bab116e 0x157457540d7873a 0x85c51780068243 0x48418182d3029e))) (q (q (w 0x206c46088cd1112 0x20344648855058a 0x4d42c6859b008a 0x3bc1f7888b01e2) (w 0x22dc06b86cd0962 0x1fc41c784991756 0x1e063803304b6 0x31e003825b0645)) (q (w 0x1aac38587651bb5 0x24044ce81c50d52 0x1fc44668889029e 0xbfc40689391192) (w 0x96c00380f1026a 0x37ba06bcbab116e 0x35c6e780c7040a 0x166c19140c7871e)))) (q (q (q (w 0x1c06388c102f2 0x1e019825b001a 0x196c3848ead11a9 0x16c41a182c50f5a) (w 0x7bc3d3839f0ad2 0x541db844b128a 0x32fc301848f0b26 0x23241f580071416)) (q (w 0xfcc2cd88550b1a 0xcc46084db0022 0x1a040e84015871e 0x35e0828788818f) (w 0xe741f6845510e9 0x54082803301ae 0x52412d87f1000e 0x28a2019c25b0fe2))) (q (q (w 0xcc42a807303f2 0x96c3f88007020a 0xce05a80150a12 0x105c06384d51749) (w 0x336448d899d1ba6 0x12640cf81490a12 0x232400a88cd1112 0x1a845d588b702a6)) (q (w 0x96c3f880070eb2 0x27b40a68142816b 0xd0c0b4816f13de 0xf3405a880d0202) (w 0x1fc401980071112 0x1c0c5d588b704b6 0x170422140b58d42 0x9a44f540c78a0e))))) (q (q (w 0x12ec1b6847f08c2 0x10ec28488e703fa 0x232400a8033119a 0x23bc5d588b702a6) (w 0x96c3f88007016a 0x1fc45d588b70292 0xeac5e5401584b6 0x1ed426086b70752)) (q (w 0x17042be89150462 0x1b6c34a8f3b02b6 0xd1416482b9108e 0xd841b284eb067e) (w 0x2442788510a12 0x19c05310aa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,67),(2,712789),(3,1117009819066105908),(4,2040039),(5,140204444467362),(6,163),(7,119860593524869),(8,123709689569481),(9,56826565841011078508630176460699648004),(10,136353737678968),(11,9187446908949172985908),(12,14631420108),(13,69827109380190),(19,954878033323925636),(23,126033025614159698469126149),(25,96721924638803803796471837),(28,72241878051680067587268776),(29,42207694957195732521859120074718502918),(30,11438026287822232477721),(31,8560307180278673342613),(33,59243416400315122732539956),(35,14942245541958624911366),(36,4464589483685049475094),(38,69825498415157),(41,14295179351),(42,9371990951566763475142),(45,8560302679977648242821),(47,13825794191),(49,70126220915305778919956615),(50,1148554809277882420),(52,69823804943402543954854023),(54,1040442028130107543),(61,126458937974886),(66,963871485595402292),(68,968391031362994228),(70,959348643239198744),(82,1441218408326119449),(93,62871743399174749788635270),(94,60150258176825453976027161),(95,8120377364),(96,122060489285782),(99,15237582618668124790806),(103,136901614182452),(105,1013422626637553797),(109,92367097618472),(111,1148541614467752098),(113,4685936917166730682393),(114,77380513756812893629374669),(115,126457260597391),(116,328800157871292433),(117,8120885301),(118,76775608026058168688844940),(124,130857387614409),(125,14094924830807067254822),(133,1396185711593791535),(137,15717068780757343856017412),(138,25388475337673277540712452),(139,479164097754709434170648748361523145154578),(141,84122639949876),(143,101165607051316),(145,117107988783156),(147,86321931657268),(149,84122639835188),(151,117108257234996),(152,328795760898547732),(153,7859069666459330330664),(154,117108525670452),(155,1153045214094663825),(157,4685936918815998025753),(172,139649050722388),(177,83573018247301),(186,3579091711206292111377),(197,224857241894961),(199,207266465562646),(200,140754199715892),(201,4026941462),(203,8120885333),(204,21475172369),(205,170431214952489),(206,8560329705973458960519),(208,119989687954832939647385604),(209,176477454934023),(210,572008833749524500),(215,15975150599754777567237),(218,136904298971355),(219,1657394489109307437),(220,11437458731452430729220),(223,62870636581021727692275848),(225,77380661308245835431665824),(228,8560329703775375245480),(233,1157562004707401768),(240,15089819494550180372486),(241,1040449724912705683),(242,8120606758),(243,74960817127884703157878837),(244,1477255999693332548),(245,572010485298888783),(246,1042377552306031876766913732630),(247,9798992004),(248,18790686728),(250,3579082721600297181204),(253,1315075283132653572),(254,1540282755445891091),(255,95119098552372),(257,92919806599220),(258,11342749748),(260,11611185204),(261,11074052148),(262,774711505958502453),(265,3800466180030908145689),(266,170427658084359),(268,1013428127752904839),(271,10847144907794660253702),(275,980486898419940584470075768898),(276,105014636109975),(277,126455716831366),(279,238048294379561),(280,69826371018774),(281,262472305979671135590367641628),(282,222122824515637),(284,1771072098453726347272),(285,70125999554378543873982599),(287,21103644623548494239570626123737186329),(290,162734633459748),(293,123709756727431),(301,14295834777),(303,17114603739),(305,67103463621898386686623878),(306,93098061391703900307161128),(309,1612349146650976263),(310,8486204891529061244949),(311,102266259734690),(312,6491064351629503745803994167164934),(316,93098061391700600899706884),(317,117658012811350),(318,8121065517),(319,29319661187924842210730009),(320,1153022671556288564),(321,463924093772177430),(322,71334962222445873614618677),(324,1144045711421718729),(325,1153061707843297487),(329,118211795853513),(330,572023680243867714),(331,8560289167529498673287),(333,1052364497245899774079332040718),(335,4685968447311924764694),(336,15975357806022251192342),(341,69823399142055619821772840),(342,140754602934434),(343,3557007385),(345,21475221545),(346,1783483730447704105),(347,21475221521),(349,1819512527466668073),(350,200118431883308),(359,9187437899550558683176),(360,54500497985454437562986660933270650886),(364,33551491928950896100589612),(367,12550823988),(368,12013690932),(369,7933059310784982597672),(370,237503035269190),(371,574472490359563005640836153397),(373,1117015859333357621),(377,1387137825576951828),(378,103916265431092),(379,8302039254097997709509),(380,828760198508388404),(381,1153061709051338971),(382,103916265185332),(384,64987510873690425371467801),(385,846777896962129972),(386,846777896961998900),(387,828760198978109492),(388,846774597487591476),(389,846777896022474804),(394,828752501926993972),(395,101716168220724),(396,463924641044750361),(397,136901614051380),(399,101716101103669),(400,136351858360373),(405,1148538315932745878),(406,1878070867628875802),(407,9445881510100791951413),(408,1531274456545263635),(409,8523395679379461972100),(410,1153045213423829152),(411,2150187976193165593699170983927814),(412,1013428127148482695),(419,11363433064927097757716),(421,842263300809064500),(422,1844845557902167146504),(423,83016349327368),(424,30575854602816429607288848845398933525),(425,15235457220),(426,12684861492),(428,572017632325574681),(429,1148541614467752086),(430,1878047778421514269),(436,9187523501482140418132),(439,6896712543703496560642099014475796),(440,4685896366076104933396),(441,32439150198804),(442,69825498578969),(443,950348591616016516),(444,572013784034877465),(447,314468810313172545982133870617),(449,846777894948724788),(450,311994441502579288907440308268),(451,532369833679242459978021347368),(452,127003794268213),(454,1044947826981871749),(456,1153061706769514703),(459,8560329705973928763527),(460,1148541614467727558),(461,954875284611965060),(466,423386198627786759),(470,14094969866804146077743),(471,1153058955238588468),(472,12027736550504854511622),(474,9408884439714182586569),(480,13909417055257245786178),(481,118211795460229),(483,77077249230192414305878056),(484,1035941177416278150),(485,702645114753835061),(487,202326044966953),(488,770030744179842629739735072788),(489,29319144656560684773179400),(490,1121506821422514309),(492,846763051877277829),(497,981897979739349032),(498,963862687354888232),(499,572017632325910608),(500,70125556787483128968265780),(507,1567305453124878364),(508,9150287705672744869909),(509,123709756727450),(512,7933005276386017091719),(513,15053020595190753755202),(515,53174799168551011043756972159742918662),(517,1860056471602651161),(519,12683984918),(520,7637744768020833730696),(523,262471399174598938578800623644),(524,1013431975439212689),(526,702645110458195989),(530,1914157393504952361),(532,116561655931021),(533,111225234048571855698509868),(535,5679337159514763458467753305325593),(537,463917494420447261),(538,2150158271677700482952799449350159),(540,32988905996308),(541,1540284404982276118),(542,1697979119738609705),(543,140749166624925),(544,963886879765110824),(546,1008928926104912016),(548,119996218070699937349443588),(551,13208364209366475989071),(552,1148544363515273416),(553,1589823999675252804),(558,1585320400853246025),(562,240182433026567651508648845329),(565,6912548889),(568,66527634841684),(571,1013428127551193233),(579,9372067487464949088280),(580,60479649685545),(582,1116971880478941276),(586,117112082473012),(587,69827176489001),(595,12013756469),(598,153936527040519),(602,202317320953929),(603,136904768167988),(604,103915527094324),(606,572013783833526319),(607,1022615853111144877463259627542),(609,3800421132488621236246),(617,3579082725447514112020),(619,1531276106215890964),(621,14698586313),(622,1261048029516038151),(623,122608030015634),(624,1013431975439179921),(625,67627347927078),(629,6510272585),(634,806240002354987060),(635,122060220833990),(637,124259512541362),(639,828760197904244788),(642,14905541226990418763829),(648,6510313489),(649,93089723346285693870686214),(651,16711950537),(652,9187523493784418500680),(653,69825901289545),(656,1022420481855488052),(659,9408852910117939150934),(662,1022418281489924148),(663,463910897149222919),(664,119861197578446),(665,74960337548573631176671284),(668,112713432014993),(674,1153024869706924084),(675,131404324462644),(679,911151072696811585832520908844),(682,7933045760948068229145),(684,7859069662060276514856),(687,8560329705973257404567),(688,871606505633623528886082486301),(698,3800421130838011592726),(699,140754602959067),(700,14647043593583743655945),(702,210015244574807),(703,119861063336142),(709,140754266857524),(719,15384998935372755279892),(724,222122824515613),(725,3456759802610970293228242346074146392454111236),(726,614066622311299973877240742008),(727,67103426737414140121596054),(729,65804250032556289356926093745115840553),(730,200118431744044),(733,1017926228882333748),(742,128462463042712374295805999),(743,13503584176538181550126),(746,118211795427380),(747,1148544363917926606),(749,139653010940109),(750,139654017433774),(752,12544222866021097775177),(765,140204444295352),(766,175929175703597),(768,53332622778409),(779,1040455223410835663),(784,1261054628464893974),(788,17114800312),(793,1148542163887808564),(794,1017933926738911410),(795,8301863579623105798196),(796,2621617),(799,841831266642862133021270769670),(800,140751783829556),(805,2150175605558665681361281499701254),(810,7859209280796557885492),(811,1153061707775983790),(812,122060220833954),(820,7464179298092780476264407829102596),(821,1751936540138848260),(822,1769950938648330244),(823,529876724009377194165416665113),(824,3449113),(825,1751958533056086060),(826,1823994134176776196),(827,1842008532686258180),(828,95668787273862),(829,1769972931565568044),(830,1044959372659425413),(831,139652338819167),(833,227054990180374),(834,59378997100592),(835,118211795460230),(836,178283314408939000453610389508),(838,3350793),(839,3318029),(840,69825901289525),(841,1148541614467260563),(843,3350799),(844,3481873),(846,9482671413257758375989),(847,15238406777398121275430),(850,3375152),(852,3514649),(853,3547417),(854,3318043),(855,1153058408166506568),(856,3547421),(857,3383583),(858,812187196989031197201966637124),(859,3547423),(861,3252517),(863,3350821),(865,3252519),(866,103915594154037),(867,15089896044747857125382),(868,3800421137436624887830),(869,3449129),(871,572010484829167641),(872,8264825944947502260245),(873,14352044320389790793794),(874,14499618272979467206722),(875,2629913),(876,262472305979671133941301526556),(877,1819512527466643500),(878,1842030525603495980),(879,14942340130748496445506),(881,20737073190),(882,21476933882),(883,262470492295739760873408970758),(884,140203706269886),(885,3547445),(886,122060220833942),(888,123709756727446),(891,3547447),(892,981897982156013608),(893,32038784983802034472189980),(895,3350845),(896,127006747729972),(902,3547457),(903,463918595072901145),(904,55617007907890002828402740),(905,3318087),(906,25388475337674377253666820),(908,3318109),(909,756685010740740136),(911,77380661294714142405591092),(912,5903665252851260727429),(913,180876911181872),(914,140754199846964),(915,17114693857),(917,76774648804344395706376245),(918,117110337675316),(919,14610298737421724516418),(920,1143994578694602878),(922,8707908162160816357429),(923,127558516842548),(925,69825901346854),(926,1044959371853865012),(927,1035945576267448422),(929,841892317138421679822616076308),(930,1612459097813557295),(931,421967749342159459622477478531062644793348),(932,111224717607301132627345436),(933,860291444220592181),(934,60479649685552),(935,1585320401323032655),(936,1144041305388277813),(937,684603224292237336),(939,1013428127752880263),(944,1261074419674193925),(945,4026966036),(947,8120664112),(948,140752589545632),(949,16040190086),(950,68009936495049693761577108),(951,900789751375331395),(954,3579060207452598640665),(955,4021795574921199894572),(957,47832312971293),(960,14647043593583743614985),(962,3481969),(963,51177427936563469212387987540404125700),(964,3468379737509561810964),(966,886463599641378489965073776712),(967,53332488560681),(968,1117012568181407864),(971,66527567560729),(972,17114603581),(976,1540401503775940681),(977,1040471),(978,1148541615004549255),(980,8781695141208057561256),(981,66524480446484),(988,1040449725516660871),(989,10134429749),(991,74959304463343812181368885),(992,5756068781163868618805),(993,991292),(1003,15053034108739421585474),(1004,8121040921),(1006,9408956492909435781240),(1007,3557007382),(1008,69825901346857),(1015,1612398075388420194),(1018,66522131382292),(1021,1040449725516685447),(1023,7859069664260307075112),(1032,202318663221295),(1034,17114800316),(1035,117108525670534),(1036,140753327612091),(1038,8043748802220925706402),(1039,140754602934458),(1040,1035946125218201747),(1041,524947030216791854562606645380),(1044,20892398829588),(1045,56630687637529),(1046,1017933376378675252),(1047,1153061706769506511),(1048,14295474323),(1049,70126220888283629453606964),(1050,117661972291668),(1051,119996218318405065291014167),(1052,959370085729984564),(1054,140202431144086),(1055,2576140874392338474293129025896501),(1056,64987179224154252015452292),(1058,991249),(1065,1445702215133593620),(1068,7933005276386017091636),(1069,9445746393866841825433),(1070,36573917189982056488345625),(1071,1585320401524457551),(1072,963886878691368984),(1073,13909259409475521249305),(1074,1144030862041358423),(1075,1144031967324389497),(1076,12987985061900783788040),(1077,8043744303019680432249),(1078,1035945576267456614),(1080,9445881521099935301838),(1085,846777894948618292),(1086,21475270685),(1088,1445681871416770596),(1089,9371648634557662142485),(1090,1004356048117006377),(1091,8191322759755786788996),(1093,1116972980930379896),(1094,549711271832923659125763883158),(1095,139647641436281),(1101,126458199482470),(1108,1035886744006369328),(1114,117661972496408),(1119,5679337159514763458467752835358745),(1123,12101424440460393652249),(1127,127008023060519),(1129,1860104853671370855),(1131,139652339056725),(1132,124257968693300),(1133,720662261975318580),(1134,968391031027638324),(1135,314470321581096005162735476789),(1136,7896161283299176947737),(1137,436896997509898260),(1138,66526157971481),(1140,1387155418434150425),(1141,84633957858870501090467860),(1143,3383639),(1144,1153045213624901785),(1145,3579091728799551922196),(1146,3383607),(1147,68010121075103512023670824),(1148,29138736037908),(1149,572017632124411921),(1150,123159664599136),(1151,1013428127752904905),(1153,210015244730471),(1154,8301994186211859808392),(1155,69825901010985),(1156,7933045816477029875765),(1157,1044950026273980580),(1158,8043501078399339872396),(1159,21475827757),(1160,11806461201007570526230),(1161,1720545490481430550),(1163,950360687451996212),(1164,2891817),(1166,140754200207508),(1167,20804182038),(1168,841892317138354110433968857093),(1169,116556286443604),(1170,140203236532431),(1171,3383679),(1172,6247192628587318973648626002313222),(1173,544975689837912084),(1174,8523538517),(1175,193520556695625),(1176,127007083233413),(1177,126456656355462),(1178,17114800364),(1179,532374972757682964120619630737),(1180,127007888842916),(1181,544982287713116165),(1182,59243416400322270162124933),(1183,544982286102372374),(1184,117661972627496),(1185,9408879931166014693577),(1187,69825498669141),(1188,4686022490508124471376),(1189,886467830881747137868582928404),(1190,17114800360),(1191,6912622639),(1192,8264843990133075779605),(1193,391846156487041044),(1194,3416405),(1195,69827109437465),(1196,1049422284114690072),(1198,127008023060646),(1199,3514721),(1200,436900847075950640),(1202,436900845800882217),(1203,1724931989905834064),(1204,8264866510883817201760),(1205,9150490359409638965264),(1207,140202833854626),(1208,6936736970222039244852),(1209,123709488275606),(1210,999917328266346631),(1211,1144041313375207625),(1212,17114603708),(1213,136904298897556),(1214,589386673846978772531648840443060801388550),(1215,6825997952935096811548),(1216,170427658133519),(1217,170434436153382),(1218,169328347742228),(1219,1657462114442936368),(1220,3137905),(1221,70125888860400003864141957),(1222,2547760),(1223,136904298897596),(1224,2951807851951399550984),(1225,66526963810396),(1226,262470492037476332793191841836),(1227,9187491968584946090036),(1228,1261048031395127301),(1229,69825901010982),(1230,463924093772226582),(1231,7933005284632488460420),(1232,11275468849),(1233,1076480171736342663),(1234,66524010545172),(1235,14430150804),(1236,1387137825643929620),(1237,66527902998575),(1238,2891824),(1239,69825498578992),(1240,1044947826982305928),(1241,3416373),(1242,62871706577752443885592712),(1243,3579082728199984545812),(1244,8486204891529061244976),(1245,140204444549304),(1246,2951807853050911178760),(1247,8486484173537817460935),(1248,3449209),(1249,6493974569610130817105),(1250,1819630178432098345),(1251,991280),(1252,17114603641),(1253,463918595274252313),(1254,2150175606465101724096830399414301),(1255,9445746393863486054484),(1256,3383655),(1257,69826371133513),(1258,210015244525659),(1259,122060489244826),(1260,490934144717930540),(1261,572017632124469296),(1262,9224371949235441213587),(1263,29058572317),(1265,1148554800016039961),(1267,117112150016197),(1268,1013428127551512736),(1271,21475328041),(1272,549710364621833915466157047953),(1273,127558516768877),(1274,103915527094429),(1276,9187433413538822389784),(1277,11363577184513824161817),(1278,14295908557),(1279,4026941478),(1280,7416419867934143488133),(1281,436899746289336328),(1283,15090697706923750531080),(1284,2951807853050911162376),(1286,871594416375427377095636434969),(1287,3579082721599223398408),(1288,136904298946775),(1289,3449161),(1290,3579091732649990455304),(1292,4464589483685385019414),(1294,3137847),(1295,1396172515172589609),(1297,140752589643991),(1298,95668719894569),(1300,184667377609375752),(1304,169328817643556),(1305,8120885298),(1308,193522570109008),(1309,127558517104841),(1311,127558517104804),(1312,124258908332179),(1314,20804182054),(1315,572024229395677264),(1316,123314344747336099095494722),(1317,9371954913972309246102),(1318,1477231810236194886),(1319,170428396429334),(1321,210015244525647),(1323,16778756269),(1324,5704687641),(1325,140202833797280),(1327,3221536790),(1328,32988906012692),(1329,1148541614467727495),(1330,193520556802121),(1331,2621481),(1332,9371909852130196578344),(1333,69827176546364),(1334,3514697),(1335,24181209932205710035435528),(1336,3578997151558109806600),(1337,53332488560700),(1338,193520556818449),(1339,3578997151558109700116),(1340,1787965337157812228),(1342,3800466180030908145686),(1344,1860056472005304393),(1345,238054401056788),(1346,1531305793096949828),(1348,756683907134595081),(1350,96717976576180674074034180),(1351,12101501001654193168409),(1353,3579082725450735714312),(1354,4543769842966944693432111093366920),(1355,1477234008990990404),(1356,1783483730447679532),(1357,792320012448562785433919438901),(1358,9408884439714182652111),(1359,495455339148984400),(1360,486442092244631600),(1362,1387141674538803220),(1363,12544339966208680501321),(1364,680113369231581257),(1365,3579082725447514095624),(1367,53332488618032),(1368,127558516842660),(1369,11843170009681141792776),(1370,153933305790469),(1371,207266465431590),(1372,124830151204862004552196121),(1373,1396240143997394982),(1374,106391670934711007672139816),(1375,20804059161),(1378,66526292385817),(1380,117661972529180),(1381,1062237182425375939430101565465),(1383,226526508171317),(1384,8560302670631463428232),(1385,1585320401457291293),(1386,56630687506439),(1388,140202833797310),(1392,26389956968468),(1393,1441321209106374676),(1394,1771072099553237975048),(1395,2693440830086247030806),(1396,8560226109437798293637),(1397,136355281371324),(1398,118211795779732),(1399,2693440830086247030804),(1403,122060220711091),(1404,16711614633),(1407,123709756727494),(1409,14647012054643396198404),(1412,170427859460137),(1413,3557138452),(1416,226506777952304),(1419,1144051210187161672),(1420,66527366127657),(1422,828750302635278469),(1426,1612476689999912967),(1429,8264848494286016135264),(1430,9371648620262064889941),(1433,1035944471051493460),(1436,12101951365465422241817),(1439,1148541614467629206),(1440,69825498357789),(1443,69826371108912),(1447,572013783833608233),(1448,33249260505570787199418406),(1449,119861063303365),(1450,66522131365896),(1451,138004548583588),(1452,1477234008990973960),(1453,1720444884764966934),(1454,3579051193653321211912),(1455,66526963793993),(1456,968389374981496855),(1457,1148541605876506649),(1459,1787965337627713540),(1460,15053020599039849799746),(1462,193520556793941),(1466,15975119085003753037832),(1467,20803952659),(1468,1531277205727518788),(1469,1585336894333083733),(1471,153937332346899),(1475,210015244632161),(1477,999917328669024391),(1479,1148536116574019785),(1481,140203706294494),(1482,20804755494),(1485,193520556744781),(1488,1261048030589820950),(1489,20804157465),(1491,210562785165334),(1492,227057674731542),(1493,14430150857),(1496,9408956494009484279928),(1500,1040453574143418569),(1504,83021248274452),(1505,13208332681420103868489),(1506,13209454080476299665487),(1508,66522131382280),(1510,17614157431096058850378155918396276740),(1512,96717976684280812919078941),(1513,210015244501051),(1514,1288081173763186710),(1515,2302073),(1516,14647097636781151133702),(1517,2621629),(1520,14094897809208564785231),(1525,118211794739221),(1526,1040449725718405270),(1529,122060220710935),(1532,210015244632123),(1533,8120606749),(1538,26391030841352),(1539,3547196),(1540,999917329072046230),(1542,176473294143496),(1543,14698586308),(1544,1062945181115105437),(1546,59485042142226403696183686003423232004),(1548,999917328870342802),(1550,572010484828905494),(1553,119688342092277903713206338),(1557,436896997510029337),(1558,53332622835753),(1559,1008921229187940551),(1560,193520556679197),(1562,3579091732646768836616),(1564,32988905996310),(1566,1040453574143320214),(1567,8560221605838304977032),(1569,8560329705973257404550),(1570,2302000),(1573,1044949476249747589),(1575,56628070391830),(1577,56628070391816),(1578,3579091739247865643028),(1581,8523395679379461947524),(1582,7564011834922329342097),(1583,69826371133488),(1586,122060489285767),(1589,170431214927919),(1590,421967749342159459622477478531062644752388),(1591,1477290084553793604),(1593,193520556703823),(1594,140202431144134),(1600,16711950520),(1606,233653603532848),(1607,169337475473461),(1608,66526963810377),(1610,6789122481387425898629),(1611,202317388062737),(1613,16711753912),(1615,69521167673658758919274630),(1618,1612345298024783945),(1619,210015244574814),(1620,210015244574817),(1621,495449291499372592),(1630,118211795796118),(1633,1720444882952806479),(1635,210563859578960),(1636,14295908421),(1637,14430150852),(1639,3023169),(1645,69521425950599287018160262),(1647,130307766001812),(1648,8120582166),(1649,8120606742),(1650,137454457340082),(1653,169328817643540),(1654,17181909193),(1655,14295908485),(1657,1261037034668236822),(1662,118211795460249),(1663,262471399174598936929398964252),(1664,140751784255693),(1666,29058572313),(1668,136904298971344),(1673,11843246591219194896409),(1674,117111478526085),(1675,16711950505),(1676,118211594543254),(1680,1387155418031472669),(1682,202317522083857),(1684,170428396429350),(1687,32038674249289998237212676),(1690,8120606745),(1693,14430150789),(1694,8523620369),(1695,8560329705973995921606),(1697,20804182041),(1702,122060220809351),(1703,1548409),(1705,202317522141225),(1707,515036255277526834930159779856),(1709,118211594215559),(1713,1261037035473543173),(1726,9445858985507129245780),(1730,1585320401457192977),(1731,1747420847360221188),(1732,1819630178432040989),(1733,117111142981785),(1734,1585320400316342301),(1736,9371914347487110922366),(1737,66526963794000),(1741,16779149373),(1742,1657462109946781713),(1745,8744801638765309755528),(1746,8043721778971679006760),(1747,16712007905),(1755,991279),(1756,202315508604967),(1757,111225234093610052337893442),(1758,122060220457095),(1759,122060220211335),(1760,1040455223679312073),(1763,792313664997628419433094881326),(1765,1013429776952729733),(1771,9150292209824074612856),(1773,871606505633623526136498110493),(1775,900803494196871191),(1777,1657385142522028080),(1778,1261055727976554521),(1779,1720444884026662999),(1784,954848886466486293),(1786,549710364806472495737670254724),(1791,15089819494548301324294),(1793,1071984270166999175),(1796,828750302635253896),(1797,238051180060713),(1799,210015244730415),(1801,169330495365149),(1804,27717001303),(1805,8523817047),(1810,69825498636336),(1814,1842030525804879918),(1815,69825901371440),(1816,8560226109437932413073),(1817,97318457409577),(1825,26389956968456),(1826,572013784035156041),(1828,572013784035155993),(1829,21475328045),(1831,202317522141229),(1832,262470492037476332793393225777),(1834,262474118076930293647676858374),(1836,1477232909882040388),(1842,1612356293946564646),(1844,8120967255),(1845,20804984885),(1846,1657368647431487533),(1848,202316515500080),(1851,991273),(1858,202317387923473),(1861,1387137825308483604),(1862,210015244501039),(1864,1914090321282146352),(1869,140753059291337),(1870,1148544913673797807),(1871,202317387923497),(1872,175928101806101),(1876,1035947774888738918),(1881,9150598490336890331256),(1885,6491133664182224201560955526725638),(1886,1819512527668027438),(1891,40133852315665),(1893,1072076023511010966559896256518),(1897,436896998315434009),(1910,1657385142521823249),(1912,2621457),(1914,123314344715804304164331586),(1915,93098061247583763556368388),(1917,56494339993988603185526910993064755220),(1932,2576140874392338483305826174320684),(1937,9371990951566763212966),(1938,8560329705973257404563),(1945,17114800329),(1948,262463237855265752722788368388),(1952,17181917389),(1954,9187163165676215336984),(1956,572013783833550889),(1958,4021795576570601553964)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2596662 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5842ea83210305 0x2d630582e31b7e 0x215c1558ca7109d 0x249c05a84fd0a4a) (w 0x1ef205ac60f0f26 0x2d40ef80d7908a 0x2d405f87da816b 0x212a05ac9a701e2)) (q (w 0x19da05ac0b501b6 0x39a442640db8096 0x143c5e940ef816a 0x107c50c85ec8243) (w 0x12bc1bd8e5919fe 0x1e1409e87f501e2 0x1e6c26884cd14da 0x2d7c05e84fd0f3a))) (q (q (w 0x214464884630c1a 0x211c24584991086 0x1f6c0cf80b5109a 0x4e6077884b19fa) (w 0x2f420a1c13d1811 0x3634648850d0a06 0x1e7c3ce870d12be 0x211c42188510c2a)) (q (w 0x4e43fc80b5109a 0x3bc5d5884a816b 0x259c65340b5816a 0x1c6c3e0882081df) (w 0x34ec09985590ffe 0x215424580090956 0xe442984133816a 0x4ce5d581328273)))) (q (q (q (w 0x211c0a6c46307cd 0x2442785c11756 0x122c0998d4d09fa 0x15fa0a9c0b510aa) (w 0x54c4268a110432 0x4cc05a88550916 0x1144295853082a7 0x35345d5815310ae)) (q (w 0x215424580090266 0x4bc1674133816a 0xe8c54489bc82a7 0x4437c884708de) (w 0x6d42a484551a02 0x2154004884f0cca 0x4cc4258149016a 0x5e6008854882cf))) (q (q (w 0x1fe40d3c15b0fbd 0x59c3ed815303b6 0x2d442a81331096 0x59c332854c82cf) (w 0xab20b3c0b510aa 0x21540d4c65f1026 0x1c3401941ab816a 0x6b672487da8067)) (q (w 0x213c65380330f69 0x29a442b884b0012 0x6ac0b3884d0266 0x215a019c0b510aa) (w 0x54c48e865f0d22 0x1fe4004884f0252 0x2154099884b0066 0x2442781ad016a))))) (q (q (q (q (w 0x2c42b81331096 0x2d442a8167109a 0x441f440339026 0x215c72480e3109a) (w 0x96c4a68c0f0fb6 0x213c4098597071e 0x13f4099884b0012 0x38e05a88550066)) (q (w 0x1e2442680f112f5 0xcc27e814914fa 0x2154004884f0746 0x212c0718847016a) (w 0x323c18d40338266 0x1bac640897b131e 0x215c72282e5109a 0x212c07188470746))) (q (q (w 0x2154004884f0266 0x4a41974153816a 0x197c004897b131e 0x59c275884c82cf) (w 0x21540a9865f0322 0x212c0718847016a 0xcc3ed40b58266 0x26841b24033816a)) (q (w 0x38e19e8aa4816b 0x4ce16085fd0bcd 0x1de43fc8e2d002d 0x178c29e82bd09de) (w 0x213477887bd06ca 0x21442d886470cca 0xcc42480051096 0x1be200bc33b0266)))) (q (q (q (w 0x371c1d9838b099e 0x27c25b8e3107e6 0x118c22d88470b2e 0x1154421885108c2) (w 0x19940ef855082a7 0x11544d08153109a 0x212c00b85e50bce 0x301c0198849000a)) (q (w 0xa8200bc70d0fb6 0x5c4218851028e 0x1e144af873b0436 0x329c3da87b10f66) (w 0x5e00d88550b82 0x204c4f8883d078d 0x1c6c5ed83d882a7 0x14e40a9816102be))) (q (q (w 0x14fc42384690f7a 0x1e7c38688571922 0x1e744af8ad30ff2 0x65c42580170c22) (w 0x21ea0a9c0331092 0x3c41aa80450646 0x1fd455a86210106 0x1aac305813d1792)) (q (w 0xcc42486110f3e 0x371c08f41678fb6 0x210c42883231b6e 0x82c02141918c16) (w 0x2b404a8b670c42 0x2124421801d0726 0x64438d40958066 0x223423f84a08323)))))) (q (q (q (q (q (w 0x1be4041852b004a 0xeec6ff832b16aa 0x21244218813008a 0x9634688470066) (w 0x59c01280950321 0x2da439785390d1a 0x1ef442384e708b6 0x32445cd853b0a7e)) (q (w 0x212c0a987db14ea 0x257c56987f9032e 0x1e7438686ab12aa 0x2144308879f0f2a) (w 0x215c01988491086 0x16dc37c4025802e 0x250449a852b0a52 0x204c01288550016))) (q (q (w 0x9600b88570066 0x20e33085250559 0x25601988131282 0x215c0128153909a) (w 0x211442a4017802e 0x9cc51840258012 0x2154648884682cf 0x64600b884f0012)) (q (w 0x1b041df83e30da9 0x83c10f86f10b12 0x14431285bf0b8e 0x193c3288ab7027a) (w 0x25442b8ba91d1a 0x210c4288191109a 0x1e4c49384410aae 0x2442a80330c1a)))) (q (q (q (w 0x21520c8c017109e 0xcc424800907ca 0x441cb8c428357 0xee42c685571b82) (w 0xd4485847c835b 0x312c1f78da5088e 0x268c1cb41b58726 0x3c940da871b033a)) (q (w 0xee407c858d0aae 0x6440d581b5835a 0xcaa0e2c017109e 0x71414a885700da) (w 0x6ac1dc81ad109a 0x213c00488550322 0x5e4218851002e 0x13f4248855f0999))) (q (q (w 0x6d41dc858d0aae 0x2d7c423406d802e 0x143c00b419190aa 0x2bac34e84b88357) (w 0x1e6c3c285e50b62 0x174c156860d08c6 0x204c2df81ab10ae 0x211c2ab801709fa)) (q (w 0x14d4004885500da 0x1ba415287a88357 0x160c00b84fd10ae 0x5c0d5850f0aae) (w 0x16dc55d86f88357 0x1e7c37b820f0aae 0x6b600488550c1a 0x160a0dac4590bc9))))) (q (q (q (q (w 0x155c2c083bf035a 0x119c0358d56835b 0x1e7453683d707ba 0x19e414e82a70c26) (w 0x380c0048855108e 0x9c2c0839d0b06 0x15941bd84290082 0xcc03681ad0ac6)) (q (w 0x218a013c5570b02 0xbcc00e86d31b0e 0xb9c218845f0466 0x16c42db85e50bce) (w 0x1e7c375884310a2 0x42426b879b0f0a 0x211c308879512aa 0x1d0a020c0331092))) (q (q (w 0x158c2b2837b03e6 0x112439741ad8212 0xb9c218845f003a 0x16c42db80410bca) (w 0x214408484d7035a 0x1e7c37586ab1086 0x1e6c3c2879512aa 0xcc42488470c22)) (q (w 0x17942d887348083 0x152c2ee845504ba 0x34943de81df08ee 0x1e6c3c280410fb6) (w 0x5c27e80950c22 0x215403688470aae 0x16fc0d5884d0012 0x1bc44164041804e)))) (q (q (q (w 0xf145ad813d1bea 0x155c40981c90072 0x18443c989270b7e 0x25442b800910aa) (w 0x2134036801709fa 0x9e02080270356 0x16ec137832513b1 0x204c23c84130842)) (q (w 0x1dcc2f085b48073 0xc94319867308fe 0x21442b4820904de 0xae42d8879512aa) (w 0x118c2f28de30582 0x1e142df8095109a 0x212442386150f36 0x1b442b85d30066))) (q (q (w 0x204c2ab800910aa 0xdec0f488228083 0x118c3ce8a6d0082 0x2544268de30562) (w 0x1e1442b8d250f7a 0x1b442386150f36 0x16fc00488550066 0x15a421480d48083)) (q (w 0xac4020820b0122 0xb0415c80390b62 0x213423185e51bc6 0x16fc69287bd012a) (w 0x211c30a879b0f0a 0x215c2e985d10066 0x155c004885500da 0x2bdc1a88bc08073))))))) (q (q (q (q (q (q (w 0x204c3ed83230996 0x10642a80331092 0x10401c81d91579 0x1ef404a884d08c6) (w 0x16fc2bd85d31a4a 0x1e744af801709fa 0x9c30a879b0f0a 0xcc424806d108e)) (q (w 0xe642b800910aa 0x21343fc8b6d0ac1 0x210c42881df03b2 0xcca020c0331092) (w 0x13bc19d87f907b2 0x13f440985410f86 0x215430a879d12be 0x5c01988490012))) (q (q (w 0x6ae036884708c6 0x18cc0ca82f507b1 0x124431884e50c12 0xccc2a58dcb0c6e) (w 0x1040d5884d0d26 0x155c00b84fd1026 0x1e744af879f0e1a 0x215c00488550c2a)) (q (w 0x132c1148588832b 0x25442686e9017a 0x155c00b84fd0fb6 0x1b4423800910aa) (w 0x65406b41ab90ae 0x2442a80390356 0xccc09283868073 0x1c3427e80411026)))) (q (q (q (w 0x384c3fc879d12be 0x212430a879f0dd6 0x10600488550066 0x42405e8bf302d1) (w 0x25442680410fb6 0xe419080250f7a 0x1e7c355801709fa 0x212403688470c2a)) (q (w 0x215c00488550066 0x11747288364804b 0x1c34281850d0f86 0x18543ce895f0f3e) (w 0x106287884c8073 0x20b419980a50fb5 0x83c2c483bf09f6 0xc3c18985bf05a6))) (q (q (w 0x214409e8b5b123e 0x5c27e88431026 0x1e7c37b870d0aae 0x9430a8793124e) (w 0x1fe204ac00910aa 0x20b46fa40bd823e 0x13ec2c483c5077e 0xc4c2df82d3041e)) (q (w 0x204c5ad891f061e 0x1bdc2ab801709fa 0x18543c989270f3e 0x254004885500da) (w 0x15742a240d7804a 0x1fe41aa81270c8e 0x199c280850b1bb6 0x5c4218851109a))))) (q (q (q (q (w 0x1e744af879f0e1a 0x65632488550c2a 0x316c37883bf1059 0x13f440981950996) (w 0x9c0048557002e 0x1f6a013c095004a 0x9e06b8027028e 0x383c2d886230c89)) (q (w 0x3b2c4be833b1022 0x1de42da8810812b 0x1afc19e8e5506fa 0x3bdc3d58b0b0942) (w 0x25400080d9090a 0x9c52282d500a2 0x15b4421885101ae 0x25543cf86eb0dee))) (q (q (w 0x1e143c989270f2a 0x1b442386150f36 0x2442a80331092 0x12140d04001804a) (w 0x12741f083d70042 0x1f5c1be845f094a 0x9f454c86dd13b2 0x1e544aa884310a2)) (q (w 0x2124306879d14da 0x6dc4ca40258066 0x214401285e508be 0x1e6c3c285c11086) (w 0x215400b85150c1a 0x5c28e8001109e 0x2bfc12583c8804b 0x284447b8548804f)))) (q (q (q (w 0x14544ca84130cca 0x17ac2f287bd04ee 0x13f442188511a4a 0x1994372406d909a) (w 0x1c342e0864d0c46 0x2563bf89270f16 0x25403684551a11 0x143c42680250a3a)) (q (w 0x213c2e0801709fa 0x9c37c40258002 0x1ef4684847508de 0x1e1430688551a4a) (w 0x2fe43d787b11382 0x10442785c1079a 0x36e4732402789fa 0x249c4e885c1075a))) (q (q (w 0x1b63cd87850f26 0x210c04a87771021 0x35e12b8001109e 0x1e6c3bb87851021) (w 0x117c06b88550c1a 0x143c42682571086 0x9c012851d0a2a 0x17aa06bc0170002)) (q (w 0x183442a80950572 0x143c42680d700da 0x5c2e08027004a 0x26fa012c001109e) (w 0x17fc262854901ca 0x17bc38b878c804f 0x2565fc864d0cf6 0x2540368f4d1021)))))) (q (q (q (q (q (w 0x27443cf870d0266 0x1e6c3c28793124e 0x183c28a851d0b82 0x12cc00b884310a2) (w 0x1b60128001109e 0x180c06bc1d3098d 0x211c676801709fa 0x3960368855004a)) (q (w 0x33b400b84fd01ad 0x1b442a8025108e 0xe2c11d804081af 0x10627e82971b7e) (w 0xe4c2cb898b07a9 0x207401a8da2832b 0xe4c2b181950ace 0x124c248804106ee))) (q (q (w 0x21542cb80e501ae 0x204c012884700da 0x6a2012c01709fa 0xd642b801709fa) (w 0x20b2020cda50169 0xecc40e85b7050a 0x1c3402083930c06 0x2154409860f0f3e)) (q (w 0x1b60128491006a 0x1ac04c816d0fb5 0x1b426583eb027a 0x1e7c38686ab0082) (w 0x5c27e83930c1e 0x9401a88550922 0x2ad415f86888083 0x2dfc4e380491792)))) (q (q (q (w 0x4f40b087db17ae 0xddc02283bb0996 0x124c01a88550082 0x2124421881310a2) (w 0x9400b84fd0066 0x24fc05e4041879a 0x57c3ed832314b2 0x182c09e80331092)) (q (w 0x82c1aa853280db 0x5a43fc80f10212 0x1e7c355860b127e 0xcc42487db0c22) (w 0x131c036871b027a 0x5c27e80411a9a 0xc241698ce0816b 0x1be431884e5037a))) (q (q (w 0x13f410580430166 0x4946718393002e 0x1c6c04c813d171e 0x13f46a684c700da) (w 0x9442b80b5002e 0xb4c18440438082 0x1bdc1b0830f0676 0x4ac308879f0e1a)) (q (w 0x10c3fc87df0416 0x3534036871b016a 0x13f402084c7027a 0xd442a4041802e) (w 0x64201ac0250082 0x9442b80350016 0x106409801709fa 0x5440ab856f05a1))))) (q (q (q (q (w 0xd24193830f061a 0x1bfc1b0890f0072 0x13b42778a491b76 0x29b43c2804109ce) (w 0x1e743cd870d0dee 0x2154231860d0f3e 0x210c40988510016 0x4427801709fa)) (q (w 0xd4423802510ae 0x5c28680331092 0x2504012885702a6 0xd0c3b140018066) (w 0x2914028891e802f 0x1e743558aca804b 0x2f6431f40338f3e 0xe66898360806b))) (q (q (w 0x106252841506dd 0xc22021c597096d 0x118c119406d950a 0x39646c280808133) (w 0x2f64336872f0d16 0x13b41eb804b01fa 0x12e2318b7916b2 0x1494330825f02f1)) (q (w 0x2ce28b87f08103 0xfec05ac4a709f5 0x1e440048ea8817b 0x39628f879081af) (w 0x22d20a9ce191159 0x2ae4102883312e2 0xcec4bc88ad0ea2 0x14c29a858f06be)))) (q (q (q (w 0x18543cf870d0f26 0x1e8444d416d800a 0x1bdc477816d02f3 0xf3430a879f0f26) (w 0x35f20b6ce770002 0x54c3158577124a 0x3aea0a9c00500a6 0x5e20c8c00305aa)) (q (w 0x1bdc3c988ef02a6 0x9520a9c6150f3e 0x1c0401b88b5062e 0x1d444198ab9040a) (w 0x22b4540889b0b1e 0x5b415881530cc2 0x1e4c02983cd0a6a 0x1473b80010c2a))) (q (q (w 0x53c2e0829e82a7 0x5e62e088fa82db 0x18ac32b86c50c85 0x5844ba889c832b) (w 0x358c33a89c48343 0x24c043888a8353 0xac416280cb0002 0x274449380fa810f)) (q (w 0x326c3f140938b82 0xf5c01080da8197 0x3a8408940db87c2 0xc34250849d00a2) (w 0x63c32685f30be2 0x25543cf86f70e1a 0x3ee3c989270f2a 0x44e0a0814b0cd5)))))))) (q (q (q (q (q (q (q (w 0x6ae13c86b9061e 0x22da0d6c8d71159 0x1bac0d541b7925a 0x6ae308879f0dee) (w 0x6aa0dec3b90731 0x24c35241ab85aa 0x71600488b1058a 0x1a9a0e4c2050001)) (q (w 0x2bbc0b7856f1d22 0x746162807f14ee 0xb140a38ae70d5d 0x85c0e288b90cbe) (w 0x9ec3f380091162 0x20520e2c0010c16 0x9ec3f38147081e 0x197c39282d50c16))) (q (q (w 0x331c32641d3838a 0x7140678af883d3 0x9ec1ac87e683f3 0x74c45c85c10c16) (w 0x8160fc80091162 0x82616a894f047d 0x167443b88b306d2 0x1f9c68b88af1126)) (q (w 0x24458860b04f6 0x7140e988b903f2 0x714102866e838b 0x1f9c0e988b903f2) (w 0x2430588b104f6 0x74e2338e84838b 0x20fccba70c9d 0x108c1f5420584aa)))) (q (q (q (w 0x180c034420b884e 0x866302830480d3 0x8a608d82e1060d 0x132208dc11b0705) (w 0x5844454233933e 0x2be4000423782be 0x8fe3d188c28477 0x22ea045c08b0001)) (q (w 0x85c537424b8a36 0x97631488ac84ab 0x2134c1290ed9 0x94c00042738b32) (w 0x9de0f181ee84a7 0x122c14982631039 0x52c34442638776 0x9e63fa8b550282))) (q (q (w 0x9f61598e2d06c1 0x2e82014c0290e29 0x22c2142c3670dae 0x14ac00c42978012) (w 0x2da4639429f8a52 0xa861a08e2d132a 0x1912019c0330c19 0x102448642a796ae)) (q (w 0xab600284708557 0xbea159c5250a4d 0x226c39f42bd8cc6 0xb3e0ec8720857f) (w 0x24f2168c52b1285 0x3419940918122 0xb9e2d1838485c7 0x248212cc25904c9))))) (q (q (q (q (w 0xb0c2324265820e 0xbce18e80008587 0x2166c2cd0001 0x167400041ff83fe) (w 0xbee2c7800085eb 0x217fc59b0001 0xb2c000431d8b2a 0x92612480008597)) (q (w 0x211ec23d0001 0x284000409d813a 0x28e05180008143 0x204bc0970001) (w 0x80c000408f811e 0x88611080008407 0x2111c2230001 0x8040004225844a))) (q (q (w 0x81e10380008403 0x204dc09b0001 0x91c00042418482 0x90e1218000848f) (w 0x218bc3170001 0x93c00040cf819e 0x9361268000849f 0x832000c2510001)) (q (w 0x8b4191420d845a 0xc7e116831e84a3 0x159a116c22d0641 0xa1c10643218392) (w 0x187a143c5630ace 0x12dc143832385e6 0xcbe05183ee864f 0x4140b5802305e1)))) (q (q (q (w 0x11c198867482d7 0xcc66228a06808f 0xcce46680091189 0x23521a8c2c507a5) (w 0x3a341ce87910656 0x2a641eb842d1cb2 0x2f644938a130e5e 0x3a7c038877f0f06)) (q (w 0xa9c2d8846306a2 0x10a405780b1041a 0x7641ec81cb046e 0x233400182c30fa2) (w 0xd74406895516f2 0xa9e07888ab09da 0x23045758463079d 0x20ec2d7889c8587))) (q (q (w 0x27c21a8c40d080a 0x4f446a85390fba 0x3bc41878ca90fa2 0x1dfc38686f7124e) (w 0xd7616a883b0f16 0x2a640f98bd905e1 0xcf4107821d0002 0x31ac52282b10582)) (q (w 0x1bdc375836506c2 0x242178c2d50e1a 0x27c411b82070726 0x32a446a85390fba) (w 0x28c17f82f10f6a 0x24644488cd1076 0xd9e162898d0335 0xd9c0488c970fa1)))))) (q (q (q (q (q (w 0x116c3a7409186ba 0x39629180e486bb 0x2b8429f8bd50869 0x1a8435981d716da) (w 0xda60b486ab0eca 0x6d2027c04f0171 0x15c06840b98b86 0x14c3f2405781aa)) (q (w 0x17bc3f784ca81a3 0x6c326813d09fa 0x27443cf86f7123e 0x17043078793124e) (w 0x4f404589048037 0x6d6305891f045a 0x60a1b6c3411c95 0x34fc2a54383813a))) (q (q (w 0xe5c62581ee870b 0x16342ab8289088e 0x79a144c3b901f2 0xc8a1c3c60b0f76) (w 0xc7c64d439184e6 0x26c04781ee872f 0x13244d884930137 0x1fc1628c528733)) (q (w 0x253466f8934873f 0x85c37143a98252 0xb143bd88ae8757 0x4e62458138875b) (w 0x1a7a1d9c2c5189d 0x21dbc21711ea 0x181c11943bd8562 0xc2c181812b02e2)))) (q (q (q (w 0x327c65e42338236 0x155c103867c878f 0x16465e43c985f6 0x33bc3e043cf8776) (w 0xf560f1828887a7 0x22ea1ebc9a9100d 0x2cac1eb43dd87aa 0x54479c43d781e2)) (q (w 0x10f427e8ab687c7 0xf140348a4a87cb 0x4ac27f40698ff6 0x4ac101830a87d7) (w 0x109437983128407 0x326c2cb80cf042e 0xbd40f9800087db 0x66c4fd82b1041e))) (q (q (w 0x1bdc3758365148a 0x1c0a0cdc2d50e1a 0x180c14343f391a6 0x6fe0df89a6880b) (w 0x32f21e3c48b078d 0x94a02cc05900ba 0x186a02ec2050456 0x14451422b84e6)) (q (w 0x103618d86288813 0x10341d483ad100d 0x8fc20483910966 0xeb622f8776847f) (w 0x2612204c12f0811 0x7ba015c02d0056 0x22c04b82470452 0x91e11f82ea805b))))) (q (q (q (q (w 0xc5c18382d31465 0x102411f88c10392 0x8fc4608e77048e 0x91e17a861e847f) (w 0x12a2175c2731375 0xc1e2cb838f080a 0x3c40f84231031 0x2b641718a230a92)) (q (w 0x336a007c5250516 0x12aa145c52514c6 0x1b7c11a44058caa 0x24bc22e8b6d0813) (w 0x2bc166828c881b 0x8042b240af8402 0x25c0f742018b72 0x28343f5428d8116))) (q (q (w 0x103e43f8897114a 0x21dc4498a0d1141 0x5241418890882b 0x22cc20a4423800a) (w 0xcc45044238846 0x2262019c8771126 0x8fc4574425896a 0x62e0c584028853)) (q (w 0x1e7c38680030819 0x1036309879d12be 0x2db4218c33d0541 0x225c3e18c6b1736) (w 0x1bdc16a8003081a 0x10943ce895f0f3e 0x1036309879b0f0a 0x2932025c49b0095)))) (q (q (q (w 0x140c2f28cff0ade 0x364c1a18e2d0fae 0x29143e1892f1922 0x1e744af8a6d0006) (w 0xb54635879b0f0a 0x118c309879f0dee 0x103444888a5086b 0x184c3cd8785084a)) (q (w 0x3f424d80da881b 0x1b9c0118b5881b7 0x9d4736443d8cee 0x139c21e8a488883) (w 0x120c04c83e0887b 0x269425284a10046 0x1bac00181110056 0x29b43ca89550f3e))) (q (q (w 0x2a6204cc6130f3a 0x19ac53c86b904b2 0x87448f836d02a2 0x31ac3868003148a) (w 0x1bac69080990dee 0x225416a86130f3e 0x103445e88a31176 0xf860e4824c84b3)) (q (w 0xd2437384ef0939 0xc3469481510bf2 0x22c1f0820f0626 0x46c37e81ef008a) (w 0xac419d86df0406 0x11745b6892f121e 0xc5c00183650f86 0x25543cf86f70e1a))))))) (q (q (q (q (q (q (w 0x10943ce895f0f2a 0x46e30a879b0f0a 0x34a42fb8bc51329 0x1f0c1f0820f061a) (w 0x2db46db82b10582 0x1c3400183651736 0x1e4c4e8879f0dee 0x1e14212879d12be)) (q (w 0x1f1404e86150f36 0x46c44b8317108a 0x265427886fa8237 0x2741f0820f1a52) (w 0xae416484d10f8e 0x32442a082b10582 0xc1b287c3125e 0x1e7c37b870d062e))) (q (q (w 0x1e14212879d12be 0x224423186150f36 0xc0a08dc2590236 0x83c18682d30392) (w 0xd9419d82b107c2 0x1e7c37b870d0f86 0x1f2c04e83170c26 0x46e12c811b108a)) (q (w 0xd260018b771519 0x54426586e718dd 0x34a4527821d027a 0x24bc20782c10df6) (w 0x1bdc38683650f86 0x36dc536879f0d56 0x13bc64884d109fa 0x1e744af84630a82)))) (q (q (q (w 0x1e1421282590c2a 0x96608d86150f36 0x9643f384231161 0x1e744af879f0d56) (w 0x9660cb811b0c2a 0x1f8c052c0030149 0x1e7c386825907c3 0x18543cd8785084a)) (q (w 0x2943f242598236 0x1c343c2842504b2 0x46c30a879f0f36 0x103645e80a484b3) (w 0x1e7c386840f8fd2 0x46c12c84238c26 0x96620a87e68237 0x64220acae30e8d))) (q (q (w 0xaca0c8ca45043a 0x18ac330896f1e82 0x64607e81908887 0x149433081c30bad) (w 0x65c00684428387 0x20e0068082888f 0x212224c70d0149 0x21143e34085862e)) (q (w 0x46e4e4811a8897 0x2920a9c1531141 0x2943f34465918a 0x8c01089a488df) (w 0x2102010c02b16b2 0x2baa015ca011c12 0x132c29580190416 0x70441e899f0417))))) (q (q (q (q (w 0x5c60b88119024a 0x182c0b887bb0301 0x82a0b8c00d0056 0x33ac41e899f0676) (w 0x3c40b98119024a 0x10c20b9c00d0c16 0x21145b683610f9e 0x257c5cd879f0e1a)) (q (w 0x7646db86110f3a 0x28c0b88173070e 0x1e7c37580030236 0x10c41b041718c22) (w 0x31ac4058b6d1736 0xb540018e131012 0x1e7c37586f70e1a 0x5c4308879d12be))) (q (q (w 0xf5c0b9840082e3 0x384c4038969070e 0xb5408d80a302e2 0x5c6308879f0dd6) (w 0x10240e0c45b18e5 0xc3cf870d1736 0x82e3ce895f16da 0xb2477643878c2a)) (q (w 0x1a2415b8a988803 0x9945bf814516ce 0x42457188e90006 0x102616a8ef6856f) (w 0x10221c3c7ed070d 0x1ae4308879f0dd6 0x4243b087f50226 0x1e7c3558003070e)))) (q (q (q (w 0x20dc3fa41138c22 0x18443cf86ab0006 0x10266a187e8870f 0x18443cf86f70226) (w 0x44e08d808102e2 0x182c0c1817303cd 0x5c40ec844a82e3 0x28c7358bfb1006)) (q (w 0x183c3cf86eb0dee 0x2a6407a838682e3 0x1f0c1a0833d18da 0x1f9416a8db70ec2) (w 0x1e7c37b86ab02e2 0x21cc453811b0c1e 0x46c0408113114a 0x5c6459820a8227))) (q (q (w 0x5ce3088197115e 0x6443d543878226 0x1e7c37586f70e1a 0xe1c43687990c1e) (w 0x16e405741918226 0x64407588a0815f 0xa7425c41138226 0x724102823304a6)) (q (w 0x216418b80a305fe 0x14a400c4191862e 0xaa414f865c8467 0x14e4057826f054a) (w 0x18ac17f81c90002 0x340c840af8142 0x2ba14ec1130236 0x2f444ca87d5064a)))))) (q (q (q (q (q (w 0x9d415c8b9b0676 0x2db40e087b70562 0xc05283650f86 0x3674006879f0e1a) (w 0x1e6c3c2879d12be 0xa7408d862b0c1a 0x37fc05f40af8226 0x15cc3c6821d0e3a)) (q (w 0xffc2d185a50fda 0x1e4c4e88003032e 0x46c1e680af0c1a 0x2be14e8423053a) (w 0xa7405784650fd5 0x2be306879f0e1a 0x1f6205fc1970109 0x2fc3f381971166))) (q (q (w 0x2bc0cb8113017f 0xa76040811a815f 0x15941bd860500d9 0x2ba036c5b10ad6) (w 0x83c1de40af853a 0xc96315858a854b 0x44c0cb80af017d 0x94c110805c815f)) (q (w 0x2fe05183170e22 0x72405f87d90fc9 0x209c089811b05fe 0x27ca05fc0af114e) (w 0x170c5e285e50aa6 0xb04055438788b6 0x1ac43b381af0366 0x1e744af8c310f3e)))) (q (q (q (w 0x7c0d840ab8c2a 0x1e7c3588b5504f2 0xb4c63641af8c2a 0x3c407980ff0612) (w 0xcec1a2833f035e 0x36dc6c4868f0156 0x18543cf86f70e1a 0x2f44274853b09b2)) (q (w 0x1e146188d9d070e 0x1e6c38689d112be 0x18543cf87930f3a 0xbfc0e481910fca) (w 0x21cc4538827079a 0x2294089811b0c56 0x2bc45180bf1006 0x1cdc27a40ab853a))) (q (q (w 0x1d9c19d85210606 0x94c02e82b10442 0x209c17f81c9040a 0x44c18b811b0146) (w 0x95c02440f3815e 0x27440a78b2504e2 0x1e4c38686ab11de 0x3cc3f286150f3e)) (q (w 0x21cc45380bf1006 0x2bc05588a1114a 0x94c033805c8093 0x2ae7a0801880cf) (w 0x1e6c3c284250415 0xf143b540af8c22 0x17e02f85830b0a 0xa44012890f066d))))) (q (q (q (q (w 0x1c3452283650f86 0x2fe308879f0dee 0x5ec2f3824113e5 0x25f454a83d70572) (w 0x54404e85bf078a 0x1f2c2c18585027a 0x2114107891f004a 0xb542b6805f148a)) (q (w 0x25a445e86eb0dee 0x201c2ab8a9d0aae 0x2bc3f486eb1c26 0x18443cf879b0f0a) (w 0x2be001804905f6 0x1aac16a814702d5 0x6ac308879f0dd6 0x5c2057c003015e))) (q (q (w 0x3ce0578611000a 0x3cc089c4290fd1 0xcc45740f3815e 0x2bc0798ac51166) (w 0x3e330800e8067 0x260a019c4470065 0x6427d832b05a6 0xe4c13b40af9476)) (q (w 0x8941dc831d065e 0x1bdc05740f392ba 0x24c2057c6110f3e 0x124452081ef040e) (w 0x28ec100801904de 0x88c1128557063a 0x83c057411b92ba 0xc742ab895d076a)))) (q (q (q (w 0x26c400c40af8772 0xc740518c7505a2 0x2bc019416b8772 0xdda057c1730092) (w 0x2cfc02d849300c6 0x16e6e083b9037a 0xed412f8a3b10d5 0xc74057805b0aae)) (q (w 0xce00680490066 0xc01084630cd1 0x1e74536879f0dd6 0x16e308879b0f0a) (w 0xfc031c63d0615 0x2be2ab81c90aca 0x9bc0b8c5d31c05 0x86416f81ff03de))) (q (q (w 0xbe408f83150406 0x47e18b8355024e 0xc742ab83b50235 0x8cc38f411b801a) (w 0x2bc54e803f147e 0x2be2ab82fb0392 0x2ba0b9c2df0605 0xcc024831702d6)) (q (w 0x31940b180c082f7 0x28fc00c839b0a52 0x155c0e48567153a 0x124019817b05f6) (w 0x2b4c42f8bd082c7 0x5ee5cd800309de 0x46e024811b02c5 0x14459808504b1))))))))) (q (q (q (q (q (q (q (q (w 0x20145b6817a82c7 0x1e7c38688b3023e 0xc74308879d12be 0x1aac4af816308de) (w 0x18443cf879d0e1a 0x12400680051166 0x46c47e811b0066 0x15b405f4033888e)) (q (w 0x46e01988a70092 0x47e4518e691141 0x5ac08d8317015d 0x229c3ec40af8092) (w 0xcc05787e502c7 0x179415889c2815f 0xcc08f41918bce 0xe74341411f815e))) (q (q (w 0xd840ad85870e06 0xc7419d85d30446 0x54c4488979075e 0x12400686610c56) (w 0x2bc450811f0236 0xb6421540338066 0x132c1ce83b6815f 0x17c54a411b827a)) (q (w 0x47e0ec8c5c80bf 0x8ba0a9c8bd0fb1 0x2914108891f07c6 0x6ae16a86f7042a) (w 0x28ea019ce770065 0x1c9a0d7c5570b1a 0x2db445f41b18b6e 0x6ce4af8b9b0382)))) (q (q (q (w 0x18d20dec521007d 0x198419241ff85be 0x6742e98a24840f 0x3e44ae858d0aae) (w 0x24bc36f419d8716 0x33aa10ccb6d08ba 0x12a407884271b36 0x39ac263422f8956)) (q (w 0xcc245822f053e 0x1bdc37585d50c56 0x8be01986150f3e 0x1264119c435017d) (w 0x10540b442418066 0x90212bc2d518d6 0x18443cd8785084a 0x18443cf86f70812))) (q (q (w 0x1d842d582568483 0x1f0c6358341067a 0xb5444b88990fc6 0x1aac37b870d0482) (w 0xc308879f0dd6 0x15bc6944241845e 0x376c67f86fb149a 0x2bac2d880b90bca)) (q (w 0x243c1b2833b0572 0x32446c984d10f86 0x1c3401984990c16 0x257c536879f0dee) (w 0x18543cd87850f3a 0x109405240b988c6 0x1e7c386879b0f0a 0x90405c42578c2a))))) (q (q (q (q (w 0x1e6c3c284250006 0x95c11787eb0c2a 0x1e7c386842507c2 0x8bc30a879b0f0a) (w 0x18543cf870d081e 0x98c26240b9845e 0x342458293053e 0x2e601980b9045f)) (q (w 0xd6a120cebd0f0d 0x11345c942579cd6 0x122c05c828b09ee 0x1bdc12b40b98066) (w 0x7ba12bc6150f3e 0x2eac01942598786 0x33bc17140b98172 0x1fb4119425f8916))) (q (q (w 0xcc24c87e90fc6 0xcc5dc825f1a6a 0x9402d42338172 0x1e7c37b8b7703ca) (w 0x95c11941e58c2a 0x14436342338066 0x173c5278d290efa 0x2bac2d885e505ce)) (q (w 0x24bc19d84410572 0x118c30587c306ca 0x1e7c37b870d0fd2 0x1e6c3c2879d12be) (w 0x192412f87e30c1a 0xcc05c8bb90ada 0x97e386840c84af 0x1e7c12f84250891)))) (q (q (q (w 0x95c30a879b0f0a 0x2e601980b91772 0x122c531840509ed 0xcc11980b9001a) (w 0x3406f40b99cee 0x122c4fe803281bf 0x14ac29480190066 0x4b40f740b98172)) (q (w 0xd0c67e8806825b 0x143c10588ac8467 0x1e1425a80b91922 0x63212bc6150f36) (w 0x2dc0eb81d501ba 0x63659688ac816f 0x75608c81250e61 0x224430688990415))) (q (q (w 0x63453241d784ae 0x29e406c8ef684af 0x97e5a0880281b3 0x98e2d385a30c99) (w 0x16a13bc36d1ca9 0xcf4196890301ba 0x1e4c49387950c4e 0x1bdc1878a4500a2)) (q (w 0x16e16a860d0f3e 0x6aa06ec2630781 0xb5c1b941ab9276 0x30d42bc836884f3) (w 0xae40c58a990a1a 0xa2e23184ed09ce 0x1c1c38586711595 0xd941b6828a8523)))))) (q (q (q (q (q (w 0xa2e08482790522 0x197c3158f41053d 0x171c0a642938016 0x1dbc43f414d8a16) (w 0x7ae28581ea853b 0xb5e7788ccf0801 0x2554338826502dd 0x1c143838b671366)) (q (w 0x1cbc0c5823515c2 0xb9e08482790dbe 0xf9c5a3845b0315 0x62c646870885f3) (w 0xc7628585371536 0x9e40d2883f05f1 0xc961c887e2834b 0x2a641d087811411))) (q (q (w 0x23e415c818b0282 0x234446582d90e9a 0x9e419d8341102a 0x2416a846314c2) (w 0x233414542d98212 0x139c276800305b2 0x205405788ca8517 0xd8415c833b067a)) (q (w 0x1c343c2836506da 0xb6600487650ebe 0x31ac13c82a114c1 0x23d450988cb01b6) (w 0x292438187070016 0x14fc0e0823509fa 0x13b427382d90432 0x3400482d508c6)))) (q (q (q (w 0x8641c887ec8433 0x284c4af804a8433 0x1c14383870b12aa 0x1adc05b404b8222) (w 0x2743b286ad152a 0xa8436d842d0a1a 0xb2415c818b0fa2 0x23340cf85350562)) (q (w 0x7043bb40b78682 0x1c2c3c2895f0bda 0xd0405b83650e12 0x118c1e6827914c2) (w 0xcf405b42a185aa 0xa84025836506c2 0x1fc446684ed09ce 0xa2c00183cd0432))) (q (q (w 0x26542e4874c816f 0x262413142198316 0x2c2c10c428b896a 0xc0a6821984f2) (w 0x12c10c42d98212 0x139c0f586df046a 0xb64001846309da 0x2dc14584e709da)) (q (w 0x26cc4aa82648097 0x2b84198870516ce 0x1b7c397818b046a 0x9e427684e71492) (w 0x121c30f40b78212 0x86619282f5129a 0x7043b282ff05e1 0x2f645304265919a))))) (q (q (q (q (w 0x2914635821d1c5a 0x1cbc11a870311ea 0x13b42738a490dbe 0x5ac464826505aa) (w 0x233444e87f10146 0xc52c821911aa 0xc740d2416b8096 0x99627684e704f2)) (q (w 0x139c05b850b0349 0x66a05bc10909da 0xb5c3da87cf0142 0x168c199889904c6) (w 0x2da145c003016e 0xa2e001828b119a 0x89a16bc2f50645 0x9945ec81e116d2))) (q (q (w 0x1fac4cd85c1043a 0xc9417a861f05e6 0x89e00484ed09ce 0x89c44c82d70fd9) (w 0x142c78c42278006 0x2c2c13c81a504ca 0xbe20d2c4ed09ce 0x2334287804d067a)) (q (w 0x64c02889fe84cb 0x171c5248e2d0cee 0x3f408882650b92 0x233427684e7034a) (w 0x5ac145822705aa 0xf9a025c04b0006 0x14628584570b96 0x1dc43da8be11789)))) (q (q (q (w 0x3414940fd8eca 0x5ae05087b68223 0x1d940d2c70d0469 0x33fc27c87190382) (w 0x12c44488cd033e 0x3d43818a8c844f 0xb545d188f911ea 0x26440378075028e)) (q (w 0x227444488cd028e 0x106c67e87f1045e 0x8bc44e8463044e 0x89e02588ab11aa) (w 0x1bdc67e8d430fe1 0x2274231853f0eca 0x134446a88ab045e 0x2272113c04b044e))) (q (q (w 0x99646485c113a6 0x13e407e87190349 0x284c35a40fd99fe 0x28e4282875d0e26) (w 0x106c231850f009a 0x67c259814d19fe 0x15b444e8889119a 0x536113804b04ca)) (q (w 0x5342808625148d 0x54113889d08c6 0x22b20a6c04b1156 0x25220d2c00d0526) (w 0x118c07e85010c4a 0x107c2878a9e81fb 0x118c43988a701fa 0x2ccc491819f1122))))))) (q (q (q (q (q (q (w 0x12c0a68009034a 0x207461f801881fb 0xd643f24227801a 0xbd430f82f304cb) (w 0x240d28b3301fa 0x176a07ec04b029a 0x69629a8427126a 0x429f82b11359)) (q (w 0x227c0ac827308c6 0x13f466581a5053e 0x1642458d5b0cb2 0x26345d141a5801a) (w 0x56400082d50562 0xf3411782f50432 0x1642458d5b034a 0x1edc15881be834b))) (q (q (w 0x5e44ed80e7185e 0x170423183951212 0x2429a87eb0fc6 0x16602c84fd0916) (w 0x39e23184530a7d 0xe743b28a831979 0x39e23180e70a7e 0x39c0bcc379112d)) (q (w 0x1641bd84fd0012 0x3c40d28bab19fa 0x196466589a70d0e 0x34025814d01fa) (w 0x16668c8b528097 0x13f429f89df0ec9 0x8dc41e805881cf 0x16624584a919de)))) (q (q (q (w 0x1643e080e7098d 0x22742318cef0956 0x122c40688d5045e 0x166455880d1682) (w 0x122c08e87fb03dd 0x2034277805881cf 0x16f43a540598096 0x205432f829f032a)) (q (w 0x3400489350016 0xe4405b87d481fb 0x63427787fd1016 0x97c0c640b781fa) (w 0x12c02c80b701fa 0xf2c5d583c6816f 0x33bc1c8814d8f82 0x2405b848b134e))) (q (q (w 0x64a025c04b00b2 0x2de16a8059828e 0x1faa0cac2fb0ac9 0x1d920d2c8090252) (w 0x23cc29f81bf96ea 0x2274162846300fe 0xaec4d74219845e 0x33fc27c84570e32)) (q (w 0x13f4300889c845f 0x231a12fc0150096 0x33fc20d841f0e46 0x14dc281850d058a) (w 0x2224466804b0432 0x97c5dc889d0932 0x118c4d742799192 0x9e446a828b858a))))) (q (q (q (q (w 0x232412f8bb9113a 0x106c50a425f8096 0x6a2117c22f082e 0x51409f870d0d56) (w 0x13544ea81f90f6a 0xcf4028822f0c4a 0x2ce2028c07f009a 0x3c45ba8aed0e52)) (q (w 0x86429b82c503a2 0x14209fc04b00fe 0x227409f88d50a1e 0x126444488cd0096) (w 0x2272028c01504be 0x4fe08083430262 0x4fc4d383d317d9 0x4fe0cf848b02ca))) (q (q (w 0x232400a81d11139 0x12c0288101027e 0x27bc19d82c280a3 0x1a9c35487850e16) (w 0x42429a889d11d6 0x124405a89d6827f 0x16340d78a9d0032 0x199c32980b58aae)) (q (w 0x3e44ae82a9087e 0x4fc277880d0a6a 0x12c02888ab1192 0x1460258367001a) (w 0x17b46a985c30eed 0x1c244d98785068e 0xb1423189ef0e0a 0x5444e88890686)))) (q (q (q (w 0x13a44648cfd101a 0x203407880e709e2 0x122c67e84ab19de 0x1443f8804b1156) (w 0xba4153875a81cf 0x14fc19d8341067a 0x2274231849912ca 0x1443f880e70936)) (q (w 0x1c45ba413f8096 0x292406d81e10e52 0x2224466813f0a1a 0x118c02580e7058a) (w 0x1e141614071913a 0x259429f833b0ebe 0x153a06dc4630a6a 0x1c244d987851d16))) (q (q (w 0x14341b282c50e0a 0x13b4273888901b6 0x22740388463058a 0x2d2038c0e70096) (w 0x78c0d782890fba 0x1443f880711192 0x1c61ab820c80a3 0x14405ac3670095)) (q (w 0x36e14588ca80a3 0x2402588970222 0x237c62f40e780a2 0x232c43f88c5009a) (w 0x248c27384ed0222 0x12c16280e71756 0x38ba025c0510012 0x116c1734051858a)))))) (q (q (q (q (q (w 0x12e05a804a81cf 0x122c4d38cef0299 0x1ec45d40b58012 0x51618f861c827f) (w 0x230c0a6c4fd0fc1 0x196408881450cca 0x6a60068009027e 0x2ccc6a98ccf04f9)) (q (w 0x1f1c44888ad08ce 0x19944e785170886 0x12cc0d488a71146 0x22b20d4c00d0012) (w 0x228c0ed890714b6 0x2409f81a919fa 0x1fa428280b68353 0x9cc6d388c3117a))) (q (q (w 0x3432c811109fa 0x7861398da6835f 0x228a0d7c1af1146 0x6bc1798cfd1902) (w 0xfdc3aa87190352 0xbda0d4c19f0096 0x9c43841af8a46 0x14942a48011105e)) (q (w 0x230a013c663057a 0x39ac46941e38222 0x29643f441f991ea 0x86620f86d8841b) (w 0x2409f890703c5 0x12c0d4820d0722 0x78e18f8c808353 0x108419a807116ad)))) (q (q (q (w 0x6406985b71e82 0x78c0ed88f110b6 0x1c63328a111902 0x6a60d48da704e6) (w 0xaa013c009004d 0x37c400b402b8146 0x2d605a88030fca 0x83620e8017100d)) (q (w 0x784106422f83c6 0x6a402580b5045e 0xa7c5a788c2816b 0x8cc00488bb072a) (w 0x1964665839109fa 0x14c2106c00d1146 0x3204332885b1422 0x8bc4838922845f))) (q (q (w 0x6be0d78cca8467 0x8cc106425f8cb2 0x8cc12f88ac8467 0x8ce006820d004e) (w 0x8cc12fc2f31901 0x241c461420d841a 0xe4400482339176 0xd0c21c40fd81fa)) (q (w 0x241c404826d058a 0x10cc465426d8012 0x9c004826d101e 0x2d4106839101fa) (w 0x64a05ac04b0352 0x4f427e82d50a0a 0x7bc38c87b91a9a 0x233469d883107ee))))) (q (q (q (q (w 0x2d4455848b033e 0x7e456740fd8096 0x235438c80fd1192 0x67c46680df07ee) (w 0x2d402588c11156 0xb143a48ca681bf 0x1fc452c80de81fb 0x7744da40df816a)) (q (w 0xac4164896b0fa2 0x147c0728b470022 0x17c448141a989fa 0xdc407887be83bb) (w 0x8dc46a84fd03b6 0x230429280e501a6 0x2d416280df0096 0x99c7198056841b))) (q (q (w 0x38426f8dd704c2 0x83419d81c70396 0x147c75980df03b6 0x12c46080e50162) (w 0x27640c84057816a 0x170425e81f90efe 0xb542c3833d1192 0x8f403083711616)) (q (w 0x2ec07882b10492 0x60c0be80d5019a 0x2c40768057013a 0x148c27e81db1d66) (w 0x149446a84130a3e 0x230407280d3046e 0x15e05a80df0096 0x1b6205dc5ff0c89)))) (q (q (q (w 0x171c493864f0c4a 0xb241b28b470e06 0x235420980570fa2 0x233427e852501ca) (w 0x12c460819f1112 0x32541714057816a 0x76c11689071192 0x8b47358b1c819b)) (q (w 0x1e1407e88c905c6 0x1c0c38488f5124e 0x222406687d10332 0x37c0ed8057033e) (w 0x33602580b51182 0x334070ca5b11a9 0x2d446080df03b6 0x21c58840cd8096))) (q (q (w 0x1842e081f90376 0x7bc46484cb0f7e 0x28c2030c2e3046e 0xb044d9832d1a5e) (w 0x247c61c828f0dde 0xf6409e833b13ea 0x61c030801d059e 0x11d431683fb13ba)) (q (w 0x115446684771d66 0x18600681db0a96 0x17a4268851d0431 0x11ea043c5c1194e) (w 0x23241718c3d01a6 0x4f426589e9010e 0x23d44938785123e 0xb241b287030e12)))))))) (q (q (q (q (q (w 0x222446680610fa2 0x15c2a58455033e 0x12c46081db019a 0x76c07080b501be) (w 0x12c05a88c101be 0x203415787f08097 0x21e0ef838280af 0x3c408789a71155)) (q (w 0x12c00bc80d002e 0x143c479404b816a 0x3362e081e8816b 0xdd206fc1470699) (w 0x89403440e188c6 0x4946eb82370116 0x3b62878f4880d3 0x3f64c08db90535))) (q (q (w 0x43e1c0807516b9 0x50438686ab080d 0x1d454641258296 0x134c0b784dd0282) (w 0x1d94355870d08c6 0x230444e807594ca 0x61e02588cd1112 0x41407a84ad1519)) (q (w 0x1d9438686ab030e 0x2224460889d14ca 0x39a0c3c04b119a 0x6ee5cd854116da) (w 0x255431082b702dd 0x1d6c38686ab0dd6 0x22ac08481bb0eca 0x12c0c383cd002a)))) (q (q (q (w 0x23043f88889119a 0x71e0fa889c830f 0x1fc0e38beb1525 0x1fc4025889d08c6) (w 0x71e00a81871182 0x71c45589190375 0x1fc444488cd0096 0x9ba0c3c1871182)) (q (w 0x3425c41bb801a 0x72e006881c838f 0x221a0f4c00d1821 0x3432c420d801a) (w 0x89600689368433 0x9a211ec00d07d1 0x340054261801a 0x6bc6a688168017))) (q (q (w 0x61c455848b134e 0x61e52c87f0801b 0x255449381dd093d 0x320eec6a30d42) (w 0xf54006c057030e 0x31d40ce879080af 0x3a6a02bc05705a2 0x14ac1a8418785fe)) (q (w 0x3be28780ee84cf 0x60c0bf81190519 0xfd41fe82a08233 0xcf454c803517b2) (w 0xdb41b08c6b043a 0x233444482d5148a 0x25543b286f70e1a 0xd623185410eb6))))) (q (q (q (q (w 0x5c0068cfd1155 0x5c006804b006a 0xd6460889d1192 0x118c01a82c5155d) (w 0xd644e88c10096 0x3bc62f85e30121 0x340258cfd1156 0x230446a85c1002e)) (q (w 0x100c00f86768123 0x73428180c50186 0xd7429e821d02a2 0x1a644af8a45061e) (w 0x1c0c384870b11ea 0xb541648ef108d2 0xe6412480d4803f 0x89423980b10056))) (q (q (w 0x104c00f87d103b2 0x12c133883d0f22 0x28c1e688cd1112 0x1f4200fc00d002e) (w 0xcec3818ef107b2 0x8dc187819311ea 0x5c16a801f027a 0x23240488367001a)) (q (w 0x29e200fc0351182 0x7a2015c15702a2 0x64416682cb0b62 0x3942a180b101aa) (w 0x1f4404e8061026e 0x17040fc877f1a4a 0x5c006801f03b6 0x235201ac89d1192)))) (q (q (q (w 0x7c0ed80350386 0x235201ac017001a 0xd4030c8c9120e 0x5c00f81db0386) (w 0x6a40d04035801a 0x76c1e681e71bae 0x3400b801f006a 0x1f42048c8c90b82)) (q (w 0x1c0c27080b19de2 0xc3c06988f501ca 0x2354048813d046e 0x5c00f803505aa) (w 0x7c01a8081001a 0x7c01a808100c2 0x76469e87d0803f 0x12c04e848c806b))) (q (q (w 0x1a40be4061801a 0x3446a803500c2 0xd6460801f002e 0x155c17d8a9d00bd) (w 0xd9428882b10fa2 0x7c2a087650e1a 0x118c01a800d002e 0xd6025889d1182)) (w 0x1c3401a809d0161 0x118c02585410eca 0xd644e88c1001a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8560081975006121230376),(1,67),(2,712789),(3,1117009819066105908),(4,2040039),(5,17114800350),(6,1117010915289399349),(7,1148544913673740441),(8,123709689569481),(9,56826565841011078508630176460699648004),(10,136353737678968),(11,1117010915557834805),(12,14631420108),(13,968343746994036789),(15,1117019165854466101),(16,99143280947737883534860293),(18,20804182023),(19,140204444491991),(20,25388807397082652425232390),(21,218257487486980),(22,8597011484801921089576),(23,126033025614159698469126149),(25,17114497145),(26,614085967264447789675756036136),(28,3579051193655401619481),(29,42207694957195732521859120074718502918),(30,11438026287822232477721),(31,8560307180278673342613),(32,6896712543703496560643748416135188),(33,136902687793204),(35,1002834193910409017964586123268),(36,1148544363044741160),(37,118205553811509),(38,69825498415157),(39,9961593105865477586959),(40,69825901371433),(41,14295179351),(42,9371990951566763475142),(43,614088082884636645264718209065),(44,4026941465),(45,38387859321719613997621288),(46,70126183868674899044253736),(49,9482693908164473159732),(50,1148554809277882420),(51,70126183936239890450153512),(54,841869351348310657406776025140),(56,9187491976831551578153),(58,262472608174155981658897195028),(61,126458937974886),(65,17114603735),(66,963854438668599336),(67,8301863579623441440808),(68,968391031362994228),(69,84121834545192),(70,959348643239198744),(71,110510113611816),(73,227057674805286),(74,520010942184143745670088409442779130085420),(75,84121834528808),(76,36573917135932263017709573),(77,110510717607976),(80,110510650499112),(81,110511187370024),(82,175929981485081),(85,140754267357390),(87,7464181776995690267040027108556844),(89,1013420427278483480),(90,4685909884021007130644),(91,4026966041),(92,17114521721),(93,15839420604),(94,1017937225542459445),(95,544993835873640488),(96,122060489285782),(99,15237582618668124790806),(101,1121497472486146072),(102,572024230133948496),(103,136901613223976),(104,684613669652955160),(105,1013422626637553797),(107,981897982155620454),(108,65969186995961307081607796828636495876),(109,9371981873440350609449),(110,14095010399200725442626),(111,225200873767337992),(112,69825498521625),(113,169328750534676),(115,2150175605558665681366781809565721),(116,328800157871292433),(117,8120885301),(118,572013784034877481),(119,572013784035197008),(121,1040449724912705576),(124,130857387614409),(125,933445177074616031321549635588),(126,8620969978974586918596819907133487),(133,1396185711593791535),(135,3579051196402100281349),(136,17114800343),(137,123159664394264),(138,25388475337673277540712452),(139,479164097754709434170648748361523145154578),(140,6789122481387425939496),(141,15238010522205778419735),(143,7564011833272793464977),(144,210015244525627),(145,117107988783156),(146,1072088113248881003363486081047),(147,86321931657268),(149,84122639835188),(150,959350843269857414),(151,117108257234996),(152,328795760898547732),(153,202331615248429),(154,117108525670452),(156,1153061706970882261),(157,4685936918815998025753),(159,126454374121568),(161,999917329072046103),(162,1153058404005486633),(166,122604070166569),(169,123153423269913),(172,139649050722388),(177,116556353404953),(179,1387141674136117293),(181,7416275740093831118864),(182,572013783363952665),(184,9408884439714182324359),(185,846779546632224820),(186,3579091711206292111377),(188,69520613897481145188524057),(189,106397278519729434342891549),(195,140751247319080),(197,32039854985043497655418929),(198,9371900838335818244189),(199,207266465562646),(202,1062976520820391976),(203,8120885333),(204,21475172369),(205,1072131337069613992539882692633),(206,9408879927317052858409),(209,176477454934023),(210,8486461622547485261848),(211,5838905373),(213,130870684562777740048506921),(214,139652339761278),(215,123710025162965),(216,17114603725),(217,1062237182425375939429631598617),(218,6288104114531822149482891789148213),(219,1117010363855863893),(220,11437458731452430729220),(221,12483674284),(222,574468258676400430279296196660),(223,13023640033210224779272),(224,23623114831),(226,16711860310),(227,12685000756),(228,11073388584),(229,981902929958609095),(232,3800466168482948653076),(233,202317387866129),(234,9371653138708589232254),(235,7933054824775393484853),(238,10367642183208467603476),(240,16711950376),(241,1121520012474359849),(242,36573769616022868869840921),(243,74960817127884703157878837),(245,69825498579023),(246,1042377552306031876766913732630),(247,9798992004),(248,18790686728),(250,3579082721600297181204),(252,1860104852127670325),(253,1315075283132653572),(254,1540282755445891091),(255,1017933926738911284),(256,127558516842536),(257,6936804518167793008680),(258,8560118009300698333224),(259,140202833322036),(260,314468810313172552579203637273),(261,1697915340145205301),(262,999917329071644804),(265,3800466180030908145689),(266,170427658084359),(268,14899929301),(271,10847144907794660253702),(272,96218475716648),(273,127005338427432),(274,64987179291706597158600849),(275,70125741286450713058222216),(276,828752501658509364),(277,140754199969832),(278,136351857418281),(279,1121520016703529113),(280,69826371018774),(281,9371981940510492631081),(282,222122824515637),(283,9150553418602596302968),(284,1771072098453726347272),(285,16711614504),(286,8560248631284561641524),(287,123155570753623),(288,67132261031759413856219153544220033028),(289,101715899654184),(290,162734633459748),(291,136902688047144),(293,8486511150048356261961),(294,6789194543930004275240),(295,8560118009300832780328),(296,136351858229289),(297,8560118003803140194344),(298,31132791662929753703522312),(299,106394844026925703192387657),(300,968391028410302598),(301,14295834777),(302,1121512867796861012),(303,136904298405928),(304,1013427026496037017),(305,25636626539),(306,64078676821791386288947253),(309,1612349146650976263),(312,6491064351629503745803994167164934),(313,16712015912),(315,6490633547286611497483064991604742),(317,117658012811350),(319,29319661187924842210730009),(320,1153022671556288564),(321,463924093772177430),(322,2693494877130267500566),(323,8560307171478016008233),(324,1144041313375166610),(325,69825498521641),(326,84122438541352),(328,97020208170713515693719577),(330,572023680243867714),(331,136903559790678),(334,1035937873981472835),(335,140202699579596),(338,8560027915310200061991),(341,7563885732482891530380),(342,8121049175),(345,1148541615004549206),(346,1783483730447704105),(350,140204444491995),(351,126458200227942),(357,97318524297256),(360,1148544913002586313),(367,12550823988),(368,12013690932),(369,1040453574142926980),(370,237503035269190),(373,140204444155944),(376,8782857803666790750575226658398248),(377,136901614051368),(378,136904835670056),(381,15638257704),(382,103916265185332),(383,15638011944),(384,64987510873690425371467801),(385,846777896962129972),(386,846777896961998900),(387,9187437925937764016169),(388,846774597487591476),(389,846777896022474804),(394,828752501926993972),(395,101715093651496),(396,463924641044750361),(397,136901614051380),(399,101715026550825),(400,1044959371517657128),(401,136904768167976),(403,9187523508078875189380),(406,1878070867628875802),(409,8053940326),(412,1013428127148482695),(420,96725503027906733135675396),(421,842263300809064500),(423,83016349327368),(425,15235457220),(426,12684861492),(435,6912647209),(438,21475270701),(439,6896712543703496560642099014475796),(442,69825498578969),(447,314468810313172545982133870617),(450,574474002033440945680592453792),(452,127003794268213),(454,1044947826981871749),(456,16711360552),(459,1121506818334826537),(461,954875284611965060),(463,56629748113433),(466,423386198627786759),(468,1148554808472608921),(469,169881459138601),(470,32946549363266368400015404),(472,12027736550504854511622),(473,6912548886),(484,127007888285736),(487,968391031363018887),(488,770030744179842629739735072788),(490,1144041313375166617),(492,846763051877277829),(494,76775054655258405544706144),(498,13909813375322787487782),(499,572017632325910608),(501,828760198239789108),(502,9187383842058359177238),(505,1445773687953285223),(508,9150287705672744869909),(512,202317522280465),(513,15053020595190753755202),(517,1860056471602651161),(520,7637744768020833730696),(523,262471399174598938578800623644),(524,1013431975439212689),(530,202323562160225),(532,123159664861280),(535,5679337159514763458467753305325593),(540,32988905996308),(541,1540284404982276118),(542,446468079638839428293334259933471037341702),(544,202315508719661),(546,1008928926104912016),(551,13208364209366475989071),(552,1148544363515273416),(558,1585320400853246025),(565,6912548889),(571,1013428127551193233),(580,60479649685545),(586,117112082473012),(587,69827176489001),(603,136904768167988),(607,1022615853111144877463259627542),(609,3800421132488621236246),(617,3579082725447514112020),(621,14698586313),(622,1261048029516038151),(625,67627347927078),(629,6510272585),(648,6510313489),(649,93089723346285693870686214),(651,16711950537),(652,9187523493784418500680),(656,1022420481855488052),(662,1022418281489924148),(663,463910897149222919),(675,131404324462644),(682,7933045760948068229145),(698,3800421130838011592726),(702,210015244574807),(719,15384998935372755279892),(724,222122824515613),(726,614066622311299973877240742008),(729,65804250032556289356926093745115840553),(742,128462463042712374295805999),(746,118211795427380),(765,140204444295352),(779,1040455223410835663),(788,17114800312),(793,1148542163887808564),(795,8301863579623105798196),(796,2621617),(800,140751783829556),(805,2150175605558665681361281499701254),(824,3449113),(826,1823994134176776196),(831,139652338819167),(833,227054990180374),(834,59378997100592),(840,69825901289525),(843,3350799),(852,3514649),(853,3547417),(857,3383583),(861,3252517),(865,3252519),(868,3800421137436624887830),(869,3449129),(871,572010484829167641),(872,8264825944947502260245),(875,2629913),(877,1819512527466643500),(878,1842030525603495980),(883,262470492295739760873408970758),(885,3547445),(886,122060220833942),(891,3547447),(893,32038784983802034472189980),(902,3547457),(903,463918595072901145),(905,3318087),(915,17114693857),(917,76774648804344395706376245),(918,117110337675316),(926,1044959371853865012),(930,1612459097813557295),(934,60479649685552),(937,684603224292237336),(939,1013428127752880263),(948,140752589545632),(954,3579060207452598640665),(962,3481969),(967,53332488560681),(968,1117012568181407864),(971,66527567560729),(977,1040471),(978,1148541615004549255),(988,1040449725516660871),(991,74959304463343812181368885),(993,991292),(1004,8121040921),(1008,69825901346857),(1034,17114800316),(1044,20892398829588),(1045,56630687637529),(1046,1017933376378675252),(1048,14295474323),(1050,117661972291668),(1052,959370085729984564),(1058,991249),(1065,1445702215133593620),(1068,7933005276386017091636),(1070,36573917189982056488345625),(1072,963886878691368984),(1074,1144030862041358423),(1075,1144031967324389497),(1076,12987985061900783788040),(1085,846777894948618292),(1086,21475270685),(1088,1445681871416770596),(1089,9371648634557662142485),(1090,1004356048117006377),(1093,1116972980930379896),(1095,139647641436281),(1108,1035886744006369328),(1114,117661972496408),(1127,127008023060519),(1129,1860104853671370855),(1132,124257968693300),(1133,720662261975318580),(1134,968391031027638324),(1136,7896161283299176947737),(1137,436896997509898260),(1138,66526157971481),(1143,3383639),(1146,3383607),(1151,1013428127752904905),(1153,210015244730471),(1155,69825901010985),(1156,7933045816477029875765),(1158,8043501078399339872396),(1160,11806461201007570526230),(1161,1720545490481430550),(1163,950360687451996212),(1166,140754200207508),(1167,20804182038),(1169,116556286443604),(1170,140203236532431),(1171,3383679),(1172,6247192628587318973648626002313222),(1173,544975689837912084),(1174,8523538517),(1177,126456656355462),(1178,17114800364),(1180,127007888842916),(1187,69825498669141),(1189,886467830881747137868582928404),(1190,17114800360),(1191,6912622639),(1192,8264843990133075779605),(1193,391846156487041044),(1194,3416405),(1195,69827109437465),(1196,1049422284114690072),(1198,127008023060646),(1199,3514721),(1200,436900847075950640),(1205,9150490359409638965264),(1209,123709488275606),(1211,1144041313375207625),(1212,17114603708),(1213,136904298897556),(1215,6825997952935096811548),(1219,1657462114442936368),(1220,3137905),(1223,136904298897596),(1224,2951807851951399550984),(1225,66526963810396),(1226,262470492037476332793191841836),(1227,9187491968584946090036),(1228,1261048031395127301),(1230,463924093772226582),(1235,14430150804),(1237,66527902998575),(1240,1044947826982305928),(1241,3416373),(1243,3579082728199984545812),(1244,8486204891529061244976),(1245,140204444549304),(1246,2951807853050911178760),(1253,463918595274252313),(1254,2150175606465101724096830399414301),(1256,3383655),(1258,210015244525659),(1265,1148554800016039961),(1267,117112150016197),(1271,21475328041),(1276,9187433413538822389784),(1277,11363577184513824161817),(1281,436899746289336328),(1287,3579082721599223398408),(1289,3449161),(1294,3137847),(1295,1396172515172589609),(1300,184667377609375752),(1311,127558517104804),(1314,20804182054),(1316,123314344747336099095494722),(1321,210015244525647),(1323,16778756269),(1324,5704687641),(1327,3221536790),(1330,193520556802121),(1331,2621481),(1333,69827176546364),(1334,3514697),(1336,3578997151558109806600),(1337,53332488560700),(1339,3578997151558109700116),(1340,1787965337157812228),(1351,12101501001654193168409),(1355,1477234008990990404),(1356,1783483730447679532),(1357,792320012448562785433919438901),(1360,486442092244631600),(1363,12544339966208680501321),(1364,680113369231581257),(1365,3579082725447514095624),(1367,53332488618032),(1368,127558516842660),(1369,11843170009681141792776),(1375,20804059161),(1378,66526292385817),(1380,117661972529180),(1384,8560302670631463428232),(1386,56630687506439),(1392,26389956968468),(1394,1771072099553237975048),(1396,8560226109437798293637),(1397,136355281371324),(1399,2693440830086247030804),(1403,122060220711091),(1409,14647012054643396198404),(1412,170427859460137),(1419,1144051210187161672),(1420,66527366127657),(1433,1035944471051493460),(1448,33249260505570787199418406),(1455,66526963793993),(1456,968389374981496855),(1457,1148541605876506649),(1467,20803952659),(1469,1585336894333083733),(1475,210015244632161),(1477,999917328669024391),(1482,20804755494),(1489,20804157465),(1493,14430150857),(1496,9408956494009484279928),(1505,13208332681420103868489),(1510,17614157431096058850378155918396276740),(1512,96717976684280812919078941),(1513,210015244501051),(1516,14647097636781151133702),(1532,210015244632123),(1533,8120606749),(1538,26391030841352),(1539,3547196),(1542,176473294143496),(1543,14698586308),(1546,59485042142226403696183686003423232004),(1548,999917328870342802),(1550,572010484828905494),(1553,119688342092277903713206338),(1557,436896997510029337),(1558,53332622835753),(1575,56628070391830),(1578,3579091739247865643028),(1589,170431214927919),(1594,140202431144134),(1600,16711950520),(1608,66526963810377),(1613,16711753912),(1618,1612345298024783945),(1619,210015244574814),(1620,210015244574817),(1621,495449291499372592),(1630,118211795796118),(1633,1720444882952806479),(1636,14295908421),(1637,14430150852),(1649,8120606742),(1650,137454457340082),(1654,17181909193),(1657,1261037034668236822),(1663,262471399174598936929398964252),(1664,140751784255693),(1666,29058572313),(1674,117111478526085),(1682,202317522083857),(1684,170428396429350),(1690,8120606745),(1693,14430150789),(1702,122060220809351),(1703,1548409),(1705,202317522141225),(1733,117111142981785),(1734,1585320400316342301),(1736,9371914347487110922366),(1737,66526963794000),(1747,16712007905),(1757,111225234093610052337893442),(1758,122060220457095),(1771,9150292209824074612856),(1775,900803494196871191),(1777,1657385142522028080),(1778,1261055727976554521),(1779,1720444884026662999),(1791,15089819494548301324294),(1797,238051180060713),(1799,210015244730415),(1801,169330495365149),(1805,8523817047),(1810,69825498636336),(1815,69825901371440),(1825,26389956968456),(1826,572013784035156041),(1828,572013784035155993),(1831,202317522141229),(1834,262474118076930293647676858374),(1844,8120967255),(1848,202316515500080),(1851,991273),(1861,1387137825308483604),(1870,1148544913673797807),(1872,175928101806101),(1891,40133852315665),(1897,436896998315434009),(1912,2621457),(1914,123314344715804304164331586),(1917,56494339993988603185526910993064755220),(1937,9371990951566763212966),(1945,17114800329),(1954,9187163165676215336984)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2596662 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35420882ab08f1 0x76405683650562 0x14443b287d10e1a 0x8dc1468dd70a82) (w 0x118c01a815f02c2 0x227400b800d0096 0x12c3c740359182 0xd601a88c1113a)) (q (w 0x17e1df85230709 0x8dc08c82430b59 0x1e441e280d3147e 0xbec05e805f00aa) (w 0x3c00b81db0aae 0x612007c01f001a 0xb8c6eb890d0062 0x185c2918b8b0926))) (q (q (w 0xcec05d403183b6 0x3c46eb84390f72 0x34c2db823702fe 0x8b405e80310f22) (w 0x3400b82c503b6 0xd200bc01f0aae 0x3e01a8017001e 0x7c00780f30019)) (q (w 0x3c1dc8056801b 0x330a006c00d003e 0x3e24f836f1536 0x1fac2e08ca51b75) (w 0x98c2fa8483001e 0x27444938785093e 0x1d7c38686ab12aa 0xdf43b2875b0eb2)))) (q (q (q (w 0x118c14e89b70a82 0x48415a400f8212 0x1d641d3892714f2 0x1fc5328cab1406) (w 0x2d408280f508c6 0x2ccc4538873114a 0x5e3f288910012 0x7e453887300e9)) (q (w 0x17e435e81fb13f5 0x1e1424f80470882 0x1bc37589550b3e 0xe043b2875b0ebe) (w 0x26dc5328aab06d6 0x2964451403188c6 0x74416281be806b 0x11e03f88a514ca))) (q (q (w 0x1fc0238109141d 0x120c62a40478012 0x2abc23080e70a06 0x42444c886f058a) (w 0xb5410b80de80ab 0x15e36880091176 0x122c25580f100e9 0x17e00488c510fe)) (q (w 0x2292030c2730c31 0x24465800f00be 0xe746648a96801f 0x1d7409e8a13197a) (w 0x122c2318a6509a6 0x22b200fc04b003e 0x17e00189a706fe 0x16842d380cd11a1))))) (q (q (q (q (w 0x7c078805e80d3 0x34007846300d2 0x424018400f8096 0x3ba007c04b001e) (w 0x243f587f308c6 0x3e007804b001a 0x3400fc65f00c1 0x122c2aa400f801e)) (q (w 0x5e00b88ac8063 0xc400b810903e9 0xc632f8138802f 0x2400b8451008e) (w 0x11e2288030802f 0x2402fc0ed0fd5 0xc7c3144069802e 0x3c00b80690fe6))) (q (q (w 0x5e2007c00d0096 0x3c3f1800d0012 0x7c007889f002f 0x1544484069801a) (w 0x5c44f84510062 0x1f8c00680090096 0xb92007c069001e 0x1704484839d1a0a)) (q (w 0x9cc6d388bb1186 0x7843f4848b0012 0x24a200bc009008e 0x1ce4252849f090a) (w 0x7740fc84dd0dc2 0x230c45182d50da2 0x241398da71176 0x7843f44017802e)))) (q (q (q (w 0x34007804b002e 0x225200bc00d003e 0x3c006801703c2 0xd3c0a686ec802f) (w 0x2445d88c3058a 0x34ec0d7820c803f 0x3c245801f0956 0x7e00b807f001a)) (q (w 0x1fa402ac1af0431 0x7e007801f00d3 0x85c3a087711295 0x228c2e086d11c16) (w 0x78c00488bb1186 0x12c0078017003e 0x241c44f401f801a 0x3400b8009112e))) (q (q (w 0x15c451401f803e 0x1fc00484510062 0x3c00b801f0fd2 0x198c0a24031801a) (w 0x15c018889480af 0x340078017003e 0x3c1c8800c801f 0xd9c00480da802f)) (q (w 0x26e200fc0090466 0x2411788a500f6 0x1c44074031858a 0x291437789b31c26) (w 0x22b400b8217001a 0x5c0188907045e 0xd92007c00d001e 0x3c00f405787e6)))))) (q (q (q (q (q (w 0x22ea007c00d002e 0x20c00483670f1e 0x5c006804b001e 0x241b38896801f) (w 0x3e0068017001e 0x245d58a591149 0x3400780090fd6 0x98c0cd87b4802f)) (q (w 0x7740b7820900d6 0xbc200fc0030212 0x3bc3da846902d6 0x99400f87ed1952) (w 0x2eac2e0800305ea 0x7e007800d0096 0x1fcc5d58a591159 0x5e0078017003e))) (q (q (w 0x5c3f48bab0069 0x2845684017801e 0xbd46d38016803f 0x253200bc00f001a) (w 0x3c00b803585ea 0x340078397001a 0x1c611284c8802f 0x57c0b083d903dd)) (q (w 0xe34193407180e2 0x180c24882270716 0x1c604f859700e2 0x104c26580c10395) (w 0x14f409e899509fa 0x2c2448f89d514a6 0x1c2c47a892712be 0x1f340cc84690e06)))) (q (q (q (w 0xcf41a1880900e2 0x22ec026833b0682 0x2446288cb0062 0xe441b383910006) (w 0x3c00b8ced0cbe 0x22da006c04b001a 0x2354006800f8f46 0xc62ab8194802f)) (q (w 0x3445b83891191 0x22dc0a482828097 0x13600a889d001a 0x12c0268ed31155) (w 0x12e3f8800d116e 0x1fc40068b63116d 0x12e02588c1002e 0x13616a82170ae9))) (q (q (w 0x132038c92d1155 0x474096404d8746 0x1ee275889c80eb 0x5600a800d116e) (w 0x54040c0051155 0x203200ac00d116e 0x24600688b7034e 0x15342a884211761)) (q (w 0x76c6c580170cc2 0x12c00a88c10122 0x5600688b70102 0x200200bc3a304a9) (w 0x12e404880f1c8a 0x2467228ddf018d 0x1f4c3e58e450f89 0x238a04ec7c90f9a))))) (q (q (q (q (w 0x1a84679409f8202 0x225412588c28143 0x391404f8752815b 0x12c00a800d038a) (w 0x54004800d038a 0x2443508de4813f 0x27c00488970fc6 0x2400681c50096)) (q (w 0x19fc1094091802a 0x2443f988cb113e 0x5400681c50012 0x2400681c5015a) (w 0x69c0254091802a 0x3413d80150012 0x34048827b047e 0x3427581c48097))) (q (q (w 0x69c4004091802a 0x5400681c50122 0x53c25f80a0813f 0x22ec1d1862b0cbe) (w 0x44c44a88070012 0x5400681c5013e 0x340e2404b8096 0xbd204fc1a7002a)) (q (w 0x203c314894d063e 0x59400488091c92 0x1412d88028143 0x2843ea800d100a) (w 0x34402804b002a 0xd0c4a9404b813e 0x44c45788070202 0x1f9a025c00d0096)))) (q (q (q (w 0x253440740a184f6 0x2024402816d04e6 0xbd430c40ad8012 0x25fc3ea80ad1002) (w 0x1e92056cc810cca 0x15442a6880f1a02 0x20240bb8075120e 0x25ec64086650012)) (q (w 0x2b2464080ad063e 0x27c0258015001a 0x1d668a83068097 0x8d40fe89990ce9) (w 0x1d6438686ab11de 0x141c1d2853f0eca 0x278c465409f88c6 0x24462887f013e))) (q (q (w 0x53c60e88ca815b 0x2b444b82f5129a 0x2aa444b40ad8012 0xa3446582470302) (w 0x69417988310c52 0x2445d80ad0fd6 0x5b444a40ad833e 0x2058c0ad1c92)) (q (w 0xcec05b40b58596 0x24444f80b7902a 0x540e2804b0162 0x278c4614091801a) (w 0x71402580b10122 0x159a048c00d002a 0x140ac838f06a6 0xbd44a68e4905ea))))))) (q (q (q (q (q (q (w 0x2ee23680188163 0x253405886911185 0x5417a800d038a 0x340e280ad0122) (w 0x15f2048c0150096 0x170404e84011312 0x18a40c2889f03b2 0x20c41798129051a)) (q (w 0x71405680090fc6 0x24408980150096 0x28746f3409d801a 0x2c62e082d5061e) (w 0xbd419186910fe5 0x2b4275809d006a 0x44c00a804b038a 0x221201ac00d0122))) (q (q (w 0x232c40a800b0676 0x24462887f013e 0x24403a88968123 0xe8c13f40918012) (w 0x105c477843a813b 0x27bc4b086850e06 0x24d419d84fd0b62 0x21bc44f88150016)) (q (w 0x1d416280051132 0x2740cf899d0276 0x1d46ef400b8122 0x12c048809d0016) (w 0xd400a800d038a 0x272c45d400b82ca 0x1d444a40918012 0x5400681c50122)))) (q (q (q (w 0x2e01a804b0016 0x232a048c28b112d 0x69448e865f1c4a 0xb140cf80150012) (w 0x276025800d0226 0xb140068e2f0225 0x540e28035013a 0x227a04fc00b001a)) (q (w 0x27c03a87e30752 0x5401a800b0096 0x19d4745824080eb 0x2d4403b85c5022a) (w 0x57400b81550756 0xe8c00182c5042e 0x1d4454804d08c6 0x12c0cf8009013a))) (q (q (w 0xb1400a81c5000a 0x340058113006a 0x392405b81ac8017 0x540e28009057e) (w 0x1400588a3001a 0x5e0068015038a 0xafc05882eb0359 0xbcc00681c50012)) (q (w 0x71445a815b002a 0x5c1b38015001a 0x2400582bf1146 0x3400a81c5000a) (w 0x32040b2831e8017 0x5e00a800b03c2 0x25ec0f08129063d 0x18ac05540359902))))) (q (q (q (q (w 0x97c48381ad057a 0xd445a81db0ed2 0x14d409f8665002e 0x54004800d0016) (w 0x3669a800b8096 0x1bdc16a89ab01f9 0x1e143c989270f3e 0x5600586110f36)) (q (w 0x9da00bc0251ca9 0x16c5228015004a 0x1fb43f487f308c6 0x1e7c37b870d001a) (w 0x378a00ac00b0c22 0x1e7c37b89ab0e8a 0x1e6c3c2879313a2 0xc3a01ac00b0c22))) (q (q (w 0x2fe454c86bb01b2 0x170401a8e4f04d6 0x1fa43f984630042 0x1e1400a800d0fda) (w 0x1bac4e8892714da 0x1e4c3ce879b0dee 0xb5430880030f3e 0x1bc1ef40158016)) (q (w 0x10dc67f4035874e 0x21a4084810109a2 0xc4958c9114ca 0x29b4547807f12be) (w 0x12e00586130f3a 0x2754529802b0b65 0x8428781211226 0x1e7c37586f70006)))) (q (q (q (w 0x1e745368793124e 0x1fb4309879b0f0a 0x543f487f30016 0x7940054015801a) (w 0x16e0298804809b 0x1e6c3c284250095 0x2c0268613079a 0x1c3401083488097)) (q (w 0xd43cf86eb0dee 0x18343ce8a6d08c6 0x1e6c3c284250016 0x2c025860d079a) (w 0x22bc562800a8097 0x12c00a800b0172 0x136075800a8097 0x2c00a80b90fce))) (q (q (w 0x2fc00540158096 0x1d600687ed0097 0x1f9c05c801b0fe5 0x13403a800d0016) (w 0xc3c09e897280eb 0x183c3cf86f705aa 0x6ac3f2409d8016 0x1e7c3f68003013a)) (q (w 0x54005809d8c26 0x343f3800d00ea 0x34200ac00d0ea6 0x2c6403a409f832e) (w 0x22c200ac0150016 0x62055c8cb0172 0x2e446140198a3e 0x2e446840ad915e)))))) (q (q (q (q (q (w 0x59c1af40b19166 0x4fc40440b78682 0x5e00b8a44817b 0x2ea060c0b10fb1) (w 0xa5400540bb88e6 0xc14a40c38006 0x31e15688b2818b 0x113a066cbfb0015)) (q (w 0x193404a86510bde 0x2e444f409584c6 0x2e440240d19126 0xcc45640d3901e) (w 0x1634574828681ab 0x291206cc9390aae 0x16fc1078b87143a 0x543f180f912ba))) (q (q (w 0xa2424988fe81b7 0x27403a40df92ee 0x27600687e90016 0x136c008838f01b1) (w 0x2c04e886100ea 0x343f480150fc6 0x4450f87ea8023 0x1f9c307879f0dee)) (q (w 0x2c03a800d013a 0x2e43f980db0023 0x17c006800b0fce 0x343f380b90fe6) (w 0x3ac03a800b0022 0x16fc5fc400d8016 0x94107803b0b06 0x2f2008c0b7148a)))) (q (q (q (w 0x22cc0254015819a 0x249c13180108097 0x1e4c38686f70dd6 0x2c05c860f0f3e) (w 0x54025855705f6 0xec0a885128023 0x29141b68025123e 0x2c05c80b10006)) (q (w 0x1e7c38686f70dd6 0x2ac17d85570c26 0x46005804b0022 0x15b47348015809a) (w 0x2c405f403b8016 0xee005856d0076 0x594176802905dd 0x1bb433f4029801a))) (q (q (w 0x5c14c865109fa 0x941318029067a 0x249c43e80b7061a 0x4f438686f70dd6) (w 0x1844671879f0f26 0xb5424c856d002a 0x5e01d86490016 0xc06382950359)) (q (w 0x5c2b680150066 0x3cc0eb403b8016 0x15b400a800d0076 0x338a00ac00b002e) (w 0xcf454c80210056 0x29b437588b30006 0x1bdc16a8c6b0f3a 0xd84005860f0f3e))))) (q (q (q (q (w 0x344307879f0e1a 0x13400580150156 0x5c1a087c2802f 0x77c3e440178016) (w 0x16c415981d30a9a 0x22e433087270362 0x1e1400b800d115e 0x134068860f0f36)) (q (w 0x5e006825b0016 0x22cc06240218f46 0x20c40da81ee8077 0x7406188af04c2) (w 0xa419e8a990056 0x2dc48f802500b6 0x12640068003019a 0x1734375870d1166))) (q (q (w 0x1e4c493879f0dee 0x183c3cd801705aa 0x2c00a80211162 0x5c0248866802f) (w 0x863d1800b002a 0x124010803b1171 0xa60058015002e 0x2f0c54c8bd91df5)) (q (w 0x2542f785f10c4a 0x17044818ca717f2 0x255445980030052 0x1c3405b89d10f2a) (w 0xb543c989270b9a 0x1bdc012879b1162 0x384c00a80491172 0x2c308879f0dd6)))) (q (q (q (w 0x5600b80211142 0x122c006872b180d 0x5405c860f0f3e 0xc06e40178016) (w 0x2c3078793124e 0x2a012c0170043 0x12cc01280110036 0x82a00bc017002a)) (q (w 0x5405c860f11a2 0x2e401088ad0016 0x860058017002a 0x54259801b0021) (w 0x75200dc0210016 0x2e430581e70672 0x9600681db0016 0x1efc54c80f101c5))) (q (q (w 0xdb404c87d30056 0x4f401280d1108a 0x1c34001860b061e 0x4416a8c6b11a2) (w 0x384c06981db0dee 0x1e7c3758017115a 0x2b400680b90c1e 0x54259801b0042)) (q (w 0x1e7c3868a670016 0x12aa005c00b0c1e 0x1852006c4b113ce 0x1752008c21707ca) (w 0x22041b240158016 0x2c1aa8644802f 0x14c73b80848037 0x1252010c00b002a)))))))) (q (q (q (q (q (q (q (w 0x72418b8025922e 0x1ea014c00b025e 0x9201dc27b04b6 0xec18d862902b2) (w 0x9ec09784990f46 0x249446440258016 0x1e8c0ad88d50d92 0x34255889d08fe)) (q (w 0xa4012842912f6 0x2c13d825b025e 0x7fa006c0150042 0xfba00ac1bb0016) (w 0x22417f83bb011e 0x234a010c00b071e 0x17043c9818f027a 0x1f546c68bd0804b))) (q (q (w 0x199c52989d50c82 0x1fb4001860b0fd2 0x14c3f380b90fe6 0x6bc6a640298016) (w 0x122c01489a7011a 0x1e7c38680530fce 0x1e744af8793124e 0x843f1800b0c1a)) (q (w 0xa600680530fce 0xb8441c863b19c9 0x9601286148077 0x1c3449382630149) (w 0x12630a879f0f26 0x29201dc00b0075 0x14c024804b8162 0xa430a879f0e1a)))) (q (q (q (w 0x33c11d40299cee 0xf3c1f740498016 0xe3c04483bb0b2e 0x1243f8404d8016) (w 0x384029c029001a 0xa40108049113a 0x1f4403580b480b7 0x51c07482211322)) (q (w 0x295c1bd855b0376 0x23741a5801b04b2 0x124010889d026a 0x6e00581c91072) (w 0x1c0c0b48ea114c9 0x1bd447a86a912be 0xb4c02fc1471746 0x6c40681c90612))) (q (q (w 0x8444e84630c56 0x2ba03ac00b0092 0x13c427486a70f0a 0x5a416d82c10572) (w 0x51c02f8ae109a6 0x1d4078808988c6 0x118c001801b101a 0x232402d88d50c56)) (q (w 0x84024889d00a6 0xd45e6401b8052 0x13a44e88a13194a 0x3fc381870709e2) (w 0x2241b08a730bee 0xd54406846300be 0xc464801b0676 0x14c010889d119a))))) (q (q (q (q (w 0x6e00580490052 0xec0dd81711115 0xc41e486331562 0x235400d855705f6) (w 0x724245802900b6 0x1d5a00dc00b0092 0x332c091888b072a 0x8646089a71a76)) (q (w 0x122c01480490036 0x1704244401b8016 0x1340048046806b 0x1a41628f448077) (w 0x343f8803b0fe6 0x1cb2023c01b0052 0x2b92029c00b04a2 0x85c6168a7116c2))) (q (q (w 0x232423182c500fe 0x2c003889d0916 0xf140a1823880b7 0x2c185887b03e6) (w 0x10dc10889cc80bf 0x2bbc555833f068a 0x30b4162813114ee 0xa12034c46300fe)) (q (w 0x3c402f833b028e 0x94461684fd00d2 0x118c029880d00b6 0x2224466800d058a) (w 0xa4003889d00fe 0x8400580470036 0x86005848b0052 0x2444f8051112d)))) (q (q (q (w 0x122c2aa803b009a 0x22541cf88ba8077 0x24026803b00aa 0x6e00d80470042) (w 0x1ea007c029001e 0xa400d88b7000e 0x1a8413840218016 0xe8c56a86830e06)) (q (w 0xa3c74e814f1192 0x6c40e3880d1762 0x844608979040e 0x2224466800f11aa) (w 0x343f88007113a 0x2c014801b116e 0x83c0358252800f 0x32a007c70f137a))) (q (q (w 0x26ec08987f31c8a 0x1fac06782731902 0x1f82010c00b0012 0xee00487eb0a0e) (w 0x25ec64082fd131d 0xec01040478016 0x11c089800d038a 0x2532010c01b000e)) (q (w 0x843f984eb12b2 0x714014800d0226 0x3600380470036 0x8600580cf048d) (w 0x2444b8e491129 0x14fc20587588053 0x22ea01dc50708c6 0x84014803b02da)))))) (q (q (q (q (q (w 0x6c0e2800d0012 0x1f32014c007008e 0x303c05d814f02ea 0x225c1c78597047a) (w 0x2c00485070276 0xb1c03c8ae48077 0x2ec0a782170f96 0xe3c2cb823d181e)) (q (w 0x2401d88951176 0x92a01dc00b008e 0x24014803b1856 0x11c00d81c5001a) (w 0x8428c4029800e 0x20ac00580cf04e6 0x225c79988ca8077 0x3a01dc0090076))) (q (q (w 0x724067827308c6 0x2c1d1814f1396 0x71400680290076 0x8aa007c0070036) (w 0x230c32f89cb019e 0xa401d8047001e 0x1c00d81c5001a 0x1dd4030400f8016)) (q (w 0x232c45d865f08c6 0x34014803b001e 0x1c00481c5008e 0x2143f340078036) (w 0xe8c261400d8016 0x25c02e400f82b6 0xa543f9401b83de 0xa63f887ed0066)))) (q (q (q (w 0x2c0018007062e 0x11e06484448077 0x8140b083f10996 0x21640c3801b00ce) (w 0x8a407982ff0146 0x6ea026c00b0392 0xa0411081c702e6 0x2c045820504a6)) (q (w 0x94c11181c680a3 0x7bc00d80970406 0x146005822900a2 0x1404278833f0315) (w 0x7ac6c9874d0f86 0x200c599846307ce 0x14e00188a71122 0x36ea02ac17b1001))) (q (q (w 0x294c2e08903154e 0x5ec404405b88c6 0x1c344ea805500b6 0x249c3ca89550f3e) (w 0x1e143ce895f0f26 0x249c131860d0f36 0x1c029860d0f26 0x6345af40558006)) (q (w 0x156003805501a2 0x93402dc20f0125 0x32ac2a082b10eb2 0x22742e0846309de) (w 0x232445588d5101a 0x14417d802d00aa 0x7240038315009a 0x14d4333800d0076))))) (q (q (q (q (w 0x26c4023404d8016 0x94c0338dbd07e2 0x28c42c801b040a 0x72411480f305fe) (w 0x71c03640478016 0x94c15882211542 0x8a400d808b040a 0x15043ad89550392)) (q (w 0x14b441640558016 0x1974095852b0a52 0x934110893303de 0x17942f685bf0562) (w 0x2c31581c90452 0x14ac294882c80bb 0x15cc0f7865d0aa6 0x83c11082a91266))) (q (q (w 0x72415885df049a 0x1741b1800b0c56 0x1c34114833b038e 0x1e143ac89d10eca) (w 0xb446485410ebe 0xc5440684ef00aa 0x2c00388ab0392 0x6ec2d8805c80bf)) (q (w 0x12941bd88d90ad2 0x148418582df01e2 0x154016805f0606 0x1d7c3c2875b12aa) (w 0xc5440684ef0a82 0x118c00388ab0392 0x18c02840558016 0x155c17d8031007e)))) (q (q (q (w 0x134019889d00aa 0x72429a8007008e 0xa4005800d0076 0x39dc014c003000e) (w 0xee463a80d68077 0x13646482d1033a 0x170424b821709c5 0x19241ea88c900ab)) (q (w 0x17dc0118c1480bb 0x2744365830d048a 0x1c1c0ab815111ea 0xd946278c050e06) (w 0x134011c217058a 0xc1e6805d11aa 0xec45b87f10052 0x13bc1aa880c80bf))) (q (q (w 0x257c0058541130e 0x299c384870b0f0a 0x118c14588d50c56 0x22ac162805f113a) (w 0xa600380290076 0x14a01dc22104a5 0x14418a82fb05fe 0xc5c0e48007000a)) (q (w 0x1c01988650016 0xa429a86671cee 0xa404f80070066 0xa601480070102) (w 0x292029c00702c5 0x170410f405f91a2 0x2fe46948c230d86 0x9d427686fb17a6))))))) (q (q (q (q (q (q (w 0x192c02040638016 0x18c4c985410a16 0xd8442e810b0296 0x98c1b28b7b1222) (w 0x1e7c35586f70e1a 0x1e4c493879512aa 0x17c308879d12be 0x18443cf870d0066)) (q (w 0xc73b800700a6 0x2dec21740418052 0x83c4b5800080a7 0x2b8441482b10592) (w 0x7045e6405f828e 0x1bd40f7895f008a 0x18141708ba30e7a 0x3c4083830905a6))) (q (q (w 0x139c276835500be 0x72446680071156 0x17a022c00b05fe 0x18e00582ff0392) (w 0x6ec16582210001 0x80404d87d103de 0x181417085110e7a 0xd2c17f83550612)) (q (w 0x18c078800b0392 0x1040018029008a 0x1141fc805e808b 0xa40b281c905fe) (w 0x2c02080071156 0x297c46788c8808b 0x22dc1e681470046 0x22ac0018005058a)))) (q (q (q (w 0x1040148045000e 0x17e35481b2808b 0x70402786971491 0x1aac3598765039e) (w 0x51c0b488290d42 0x181c1708c18809f 0xa7c02780f10612 0x14d40b28aeb0b6e)) (q (w 0xd9415c81471d8e 0x235446680030522 0x11444e846306ea 0x22ac00288b70052) (w 0x13e0058041000e 0x13c53281ed0eb9 0xb0415c86fb0652 0x51c148836106ca))) (q (q (w 0x233400388ab0006 0xa40e48045113a 0x2c0208355033e 0x19d438685a8809f) (w 0x299403781410eca 0x13bc0878aab09a6 0xc027880d07f2 0x1c455802902ca)) (q (w 0x11444e8463119a 0x3c4514404f8082 0x181c181830503e6 0x22dc23183550602) (w 0x1fc00388ab000a 0x13c1288045113a 0x2c014804102ca 0x20341fc806880c7))))) (q (q (q (q (w 0x1c455800300c6 0x13c022889d119a 0xa6020802902ca 0x14a020c1bd0615) (w 0x1c2c338895f08ba 0x2c02140458e0e 0x248c01a8390809f 0x224412e860b000e)) (q (w 0x27e43f28007009e 0xd6014800b000e 0xfb4162813d00ad 0x10c64d87eb019e) (w 0x102029c00b0012 0x26da020c00b000e 0x14b41bd84ef01e2 0xd542b2856b0faa))) (q (q (w 0x1f8c23180410c7a 0x33c139839100c2 0x24a02bc00b0392 0x1c0c0488063842e) (w 0x14c02b82c506ca 0xd400280a10012 0x1fca029c0290c16 0x2c2cb8043129a)) (q (w 0x19e08887f28087 0x284c4af843d0a81 0x1c1c385815702a2 0xd9400b83b30b86) (w 0x85c23182c50e9a 0x18a458b88d11196 0x15c033831b096e 0x1405080530086)))) (q (q (q (w 0xa430580090006 0x10200bc00b006a 0x2c0e480cf04e6 0x7bc16983ea806b) (w 0x2c09e81610622 0x1c01189228087 0x33c25983cd0c16 0x8a029c00b1936)) (q (w 0x326c06784b3079a 0x294c08b40238016 0x249c338895f16ee 0x1c0c383870b11ea) (w 0x15e1628365128e 0xccc02f870b14cd 0x326c06780530046 0x22b2011c00b0c16))) (q (q (w 0x1c4508e490bf6 0x33c00180170046 0x712029c00b0052 0x1c0d6405f8d9e) (w 0x33c029805f0bf6 0xc01480170046 0x1c47040538016 0x140e2405f8046)) (q (w 0x8c029805f00cf 0xafc0018029002e 0x2400180070046 0x93a011c0170052) (w 0xd84158870300b6 0x22b2029cb330e9a 0x2444880531376 0x9cc06781c9000e)))))) (q (q (q (q (q (w 0xa401180350676 0x11440040538016 0xdec1318a530072 0xd54381856b124e) (w 0x2c19d83610c7a 0x2c1aa80348073 0x492022c0290046 0x71c2698765051e)) (q (w 0x220c407846304ae 0x59444f88d1031a 0xe402289bb0016 0x9cc01a861b00a6) (w 0xa400181c9019e 0x2c00380170046 0x232a022c01708d6 0xd403089bb0072))) (q (q (w 0x22940e480cf04e6 0xe60058009000e 0xe402b81111195 0x11419988a500ce) (w 0x2400180070046 0x5e00b80290c16 0xb7a011c00b0611 0x2c1aa40298016)) (q (w 0x11600581c68073 0x151a029c00b0df5 0x2c4cb40578016 0x17e00588da80b7) (w 0xc6a030c00b00c9 0x2c09340658016 0x1a6005863680cf 0x33a035c00b0641)))) (q (q (q (w 0x2c0e4406d8016 0x1d6005831680df 0x8a203cc00b01f5 0x2c016407b8016) (w 0x2060058202805b 0x6a005c00b07d5 0x1d403d82ff0672 0x22c01d408580de)) (q (w 0x1ec020801b008a 0x93200dc06f00ea 0x230201dc20f0c72 0x19464040118022) (w 0x230400880ac8113 0x18f40204011809e 0x1d401882fb00a2 0x64171403180de))) (q (q (w 0x11dc03383d9023e 0x7401581b88033 0x24b4457404185c6 0x2afc10d81ec809f) (w 0x6dc455408b828e 0x1c3401d8092811b 0x22ec016879f0f26 0x199c01880510c1a)) (q (w 0x1d41c880471182 0xee00b864900de 0x5c44a801107b9 0x39c41d640118966) (w 0x354c2f386250266 0x1f8424b87030efe 0x11e16280630b82 0x22ec0048e771181))))) (q (q (q (q (w 0xc3248011008e 0x4600b87e90076 0x230201dc01702a6 0x5c44a803b0042) (w 0xdec2f888528043 0x25442b58a6b06c2 0xcec01c863d0b82 0x9cc036861b1176)) (q (w 0xec4608009006a 0x1c4518021079a 0x1bc0088165002e 0x2402a88ba8023) (w 0x4400b803b1182 0x5c00388a3009e 0x22ac01288a48023 0xc2010c0070722))) (q (q (w 0x1f94010803181be 0x860088649000e 0x4404280250fd5 0x83c0218086806b) (w 0xac4164824d0f9a 0xd94037807500f6 0x1fac03a801b005a 0x1e7c38686f7004a)) (q (w 0x6e00880350c1e 0xc3402282d30045 0x16fc2c1820f0446 0x183c3cf80790dee) (w 0x28fc1bd839b003a 0x37c17d806b007e 0x1924003801b0aae 0x6e010801100de)))) (q (q (q (w 0x2bdc0b0800b03dd 0x17bc2b8839d0996 0x1704653864d09fa 0x8604280b28017) (w 0x2e4e889270015 0x1f440348237010d 0x2274005877f1a4a 0x1bc03a839100f6)) (q (w 0x1fc401088c90b82 0x7843f8803103c2 0x2e00886490036 0x9405e88e51149) (w 0x6e0058017000e 0x13cc1bd83f90945 0x62c00f841900a6 0x3bc41b287d10582))) (q (q (w 0x1bbc47a89550e06 0x14745d18059129e 0x329c2f9862509fa 0x23340b28bf91206) (w 0x7e2e081470462 0xd9455f896b0549 0x1ed438686f71de2 0x6c45588c9003e)) (q (w 0x1bc001800705fe 0x7e00580110092 0x16c46ff8ef50bc9 0x67c01c86451df6) (w 0x84138880c8043 0x25543c286a90e06 0x1bbc37986f511ea 0x2e8c28e83190a5e))))))))) (q (q (q (q (q (q (w 0x329c2e088cd028e 0x17c42f786230be6 0x5c00189030c4a 0x227446480071156) (w 0x2c00d8049003e 0x1e14099808a8043 0x1ebc3d8870d0dee 0x233400180210f6a)) (q (w 0x227446485c10016 0x6e024801f0036 0x7e0dd80290045 0x1e7c37b803d12ad) (w 0x155c17d800b0c1a 0x5406b400b8036 0x16042c183bf0446 0x88c00f40158ada))) (q (q (w 0xa8c000401f80ae 0x80400a801f1e46 0xe6c01b803f0016 0x1c0378565084e) (w 0x1ac008864901be 0x600d855705f6 0x1743f8400b9cee 0x16c44e40158a2e)) (q (w 0x224464401b8fc6 0x5400d401f8fd6 0x40088003008e 0x560058011003e) (w 0x40c03f8c0d06c9 0x229405e8517112e 0x1c16280551192 0x2c0088001002e)))) (q (q (q (w 0x2acc0cc4015802a 0x7e162807d08ce 0x29c00f80190fa1 0x76c033803900be) (w 0x62419640198012 0xdf403b83da803f 0x100c01583b108be 0x17cc312830f042a)) (q (w 0x193c27e80408043 0x1b7454c87130042 0x862b684b30db6 0x7dc03b80a9005d) (w 0x54401586e7021a 0x189418782150b66 0x1c0c47a87050be6 0xb141b287090f0a))) (q (q (w 0xc4c16e8b028047 0x16cc00e802b061e 0x193c27e851505c6 0x249c47a80210046) (w 0x1e143838a130e06 0x7616283650e12 0x8622c85c71aa5 0x23d41088b951c1d)) (q (w 0xcfc00f4023924e 0x1e140108023003a 0xd9438187050e12 0x22743f88019101a) (w 0x1c00588ab119a 0x5406f80090006 0x416280110c92 0x1fc0a38e428033))))) (q (q (q (q (w 0xb1432480df113a 0x2c00880090002 0x20d2000c0150032 0x1e5c006400b800e) (w 0xc00581971166 0x4046400b8002 0x22da005c00b000e 0xf445bb400d852e)) (q (w 0x2a008c14f01ee 0x22dc73b800b8092 0x386c03840158002 0x3200ac007002a) (w 0x543d1860b00aa 0x22aa000c0010016 0x2b4460400b81aa 0x56386804a801b))) (q (q (w 0x6645b80331171 0x1fcc03a8087111d 0x36446a78080803b 0x1fcc03a88b9003a) (w 0x5400080070066 0x5c00686110f3e 0x20c00640158002 0x5446a88b7002e)) (q (w 0x1c00580050002 0x1400540158002 0x560248014800b 0x363f4823f0019) (w 0x3200ece770029 0x446a80170106 0xcc433400d803a 0x40068018803b)))) (q (q (q (w 0x1c0008005000e 0x12cc00080c1000b 0x2274235804c801b 0x54002800d11aa) (w 0x1b5c0f8400d8002 0x7e03f801994ce 0x360028015001a 0x1400a846b1191)) (q (w 0x1c000800d003a 0x1cc47780128043 0x68c008868300fe 0x233453380190e06) (w 0x842b68481029e 0x3400e88b70006 0x40058005002a 0x1943144003800e))) (q (q (w 0xc00b80011186 0x2423588ba800b 0x143f480150006 0x2243f94005802e) (w 0x1e00180050002 0xd941d9811b0e05 0x149400487eb058a 0x140038061002a)) (q (w 0x11ac465400b8006 0xc0058009001b 0x140138001002a 0x3c00d400b8006) (w 0x198c0308ced0fd6 0x5c08980a1000e 0xc3058009002a 0x400640078016)))))) (q (w 0x5400380030012 0x11ac00f88968003 0x43318ced000e 0xc0048015000a) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h16 h27 h28 h32 h44 h52 h56 h58 h59 h64 h91 h108 h110 h114 h120 h122 h123 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u32 (R u27 (R u15 Z1559 15) 27) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2596662 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3949,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u114 Z922 114),(R u37 Z1882 37),(R u121 Z2941 121)⟩,⟨⟨Z162,Z4090,Z162,Z162⟩,(R u85 Z1106 85),(R u57 Z2067 57),Z3335⟩,⟨Z471,Z1331,Z2385,Z3613⟩,⟨(R Z615 u108 108),Z1727,(R Z2641 u123 123),Z3827⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3993,(R u1 Z37 1),(R u1 Z37 1)⟩,Z968,(R u101 Z1932 101),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z186,Z4114,Z186,Z186⟩,(R u85 Z1158 85),(R (R Z2141 u44 44) u58 58),Z3432⟩,⟨Z492,(R (R Z1442 u91 91) u96 96),Z2411,Z3653⟩,⟨Z677,Z1771,(R u37 (R u21 Z2710 21) 37),Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4017,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1026,Z1983,(R u126 (R Z3206 u122 122) 126)⟩,⟨⟨Z363,Z4138,Z363,Z363⟩,(R u56 (R u32 Z1197 32) 56),(R Z2196 u59 59),Z3500⟩,⟨(R u27 Z515 27),(R u32 Z1511 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3715⟩,⟨Z709,Z1809,(R u56 Z2811 56),Z3904⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4040,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1062 85),(R u56 Z2025 56),(R u126 Z3293 126)⟩,⟨(R u65 Z437 65),(R u121 Z1271 121),(R u101 Z2320 101),Z3563⟩,⟨Z547,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R u114 Z2586 114),Z3762⟩,⟨Z830,(R (R Z1844 u44 44) u52 52),(R u56 Z2869 56),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3954,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u114 Z927 114),(R u101 Z1891 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z174,Z4097,Z174,Z174⟩,(R u85 Z1110 85),(R u57 Z2080 57),Z3351⟩,⟨Z475,(R Z1339 u122 122),(R u15 Z2389 15),Z3617⟩,⟨(R u15 Z621 15),Z1749,(R Z2646 u123 123),Z3831⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3997,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z983 u91 91),(R u101 Z1938 101),(R Z3129 u62 62)⟩,⟨⟨Z264,Z4119,Z264,Z264⟩,(R u85 Z1168 85),(R (R (R Z2164 u108 108) u110 110) u122 122),Z3437⟩,⟨Z498,(R u21 Z1455 21),Z2420,Z3660⟩,⟨Z689,Z1782,(R u101 (R u85 Z2736 85) 101),Z3880⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4023,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1033,(R u101 Z1988 101),Z3211⟩,⟨⟨Z399,Z4151,Z399,Z399⟩,(R u56 (R u32 Z1202 32) 56),(R (R Z2220 u108 108) u123 123),Z3508⟩,⟨(R u15 Z519 15),(R Z1525 u62 62),(R (R Z2482 u108 108) u110 110),Z3721⟩,⟨(R Z722 u110 110),Z1814,(R u56 Z2815 56),Z3908⟩⟩,⟨⟨⟨Z139,Z4045,Z139,Z139⟩,(R u85 Z1068 85),(R u56 Z2031 56),Z3317⟩,⟨(R u65 Z447 65),Z1305,Z2333,Z3569⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1659,(R (R u114 Z2592 114) u122 122),Z3784⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1865 u108 108),(R (R u56 Z2883 56) u64 64),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3981,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z941 27),(R u101 (R Z1904 u69 69) 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z178,Z4103,Z178,Z178⟩,(R u21 Z1130 21),(R u121 Z2102 121),Z3384⟩,⟨Z479,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2394,Z3632⟩,⟨Z654,Z1753,Z2681,Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4003,(R u65 Z62 65),(R u65 Z62 65)⟩,Z992,(R u37 Z1960 37),(R u121 Z3143 121)⟩,⟨⟨Z288,Z4126,Z288,Z288⟩,Z1182,(R (R (R Z2169 u108 108) u110 110) u122 122),Z3458⟩,⟨Z502,(R u85 Z1481 85),(R Z2433 u79 79),Z3666⟩,⟨(R Z693 u16 16),Z1791,Z2753,Z3884⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4028,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1038,(R u101 Z1998 101),(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨⟨Z403,Z4160,Z403,Z403⟩,(R (R Z1232 u96 96) u120 120),(R u37 Z2278 37),Z3515⟩,⟨(R u27 (R u15 Z524 15) 27),Z1543,(R (R Z2487 u108 108) u110 110),Z3746⟩,⟨(R (R u15 Z746 15) u16 16),Z1822,Z2849,Z3915⟩⟩,⟨⟨⟨Z151,Z4080,Z151,Z151⟩,Z1076,Z2048,Z3322⟩,⟨Z459,(R (R Z1312 u28 28) u58 58),Z2344,Z3575⟩,⟨Z592,(R u37 (R u1 Z1678 1) 37),(R (R Z2615 u52 52) u59 59),Z3792⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1869 u108 108),(R u57 Z2924 57),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3989,(R u65 Z32 65),(R u65 Z32 65)⟩,Z946,(R u37 Z1908 37),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z182,Z4108,Z182,Z182⟩,(R u21 Z1142 21),Z2117,Z3395⟩,⟨Z486,Z1435,(R u15 Z2400 15),Z3645⟩,⟨(R (R Z668 u69 69) u79 79),(R u114 Z1758 114),(R u114 Z2688 114),Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4011,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1015 u28 28) u52 52),(R u37 Z1970 37),(R u126 Z3188 126)⟩,⟨⟨(R Z323 u5 5),Z4132,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u56 (R u32 Z1191 32) 56),(R (R Z2191 u44 44) u59 59),Z3488⟩,⟨Z506,(R u85 Z1493 85),(R (R Z2456 u44 44) u64 64),Z3707⟩,⟨Z700,Z1799,(R u126 (R u114 Z2797 114) 126),Z3898⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4036,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1046 21),(R u56 Z2017 56),(R Z3260 u123 123)⟩,⟨(R u1 Z408 1),(R u57 Z1245 57),(R u37 Z2291 37),Z3522⟩,⟨(R u15 Z530 15),(R Z1547 u96 96),(R u114 Z2568 114),Z3758⟩,⟨Z814,(R Z1840 u44 44),(R Z2853 u120 120),Z3921⟩⟩,⟨⟨⟨Z158,Z4084,Z158,Z158⟩,(R u21 Z1081 21),(R Z2058 u120 120),Z3328⟩,⟨Z465,Z1317,(R Z2354 u62 62),Z3591⟩,⟨Z605,(R u101 (R u65 Z1704 65) 101),(R Z2620 u59 59),Z3817⟩,⟨Z897,(R u37 Z1876 37),(R u57 Z2928 57),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3950,(R u1 Z11 1),(R u1 Z11 1)⟩,Z923,(R u37 (R Z1888 u5 5) 37),(R u121 Z2942 121)⟩,⟨⟨Z164,Z4091,Z164,Z164⟩,(R u85 Z1107 85),(R u57 Z2070 57),Z3337⟩,⟨Z472,(R Z1336 u122 122),(R u15 Z2386 15),Z3614⟩,⟨(R Z616 u108 108),Z1730,(R Z2642 u123 123),Z3828⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3994,(R u1 Z38 1),(R u1 Z38 1)⟩,Z969,(R u101 Z1934 101),Z3105⟩,⟨⟨Z187,Z4115,Z187,Z187⟩,(R u85 Z1159 85),(R Z2142 u58 58),Z3433⟩,⟨Z495,(R (R Z1445 u91 91) u96 96),Z2413,Z3654⟩,⟨Z678,Z1773,(R u37 (R u21 Z2716 21) 37),Z3868⟩⟩,⟨⟨⟨Z87,Z4020,Z87,Z87⟩,Z1029,(R u101 Z1985 101),(R u126 (R (R Z3207 u110 110) u122 122) 126)⟩,⟨⟨(R Z377 u16 16),Z4140,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u32 Z1199 32),Z2207,Z3501⟩,⟨Z516,(R u32 Z1512 32),Z2469,Z3716⟩,⟨(R Z719 u110 110),Z1810,(R u56 Z2812 56),Z3905⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4041,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1064 85),(R u56 Z2028 56),Z3296⟩,⟨(R u65 Z440 65),(R u121 Z1280 121),(R u101 Z2322 101),Z3564⟩,⟨(R (R Z559 u79 79) u91 91),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R u114 Z2588 114) u122 122),Z3763⟩,⟨(R u21 (R u1 Z836 1) 21),Z1845,(R u56 Z2875 56),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3955,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u114 Z929 114),(R u101 Z1894 101),Z3052⟩,⟨⟨Z175,Z4098,Z175,Z175⟩,(R u85 Z1111 85),(R u121 Z2093 121),Z3352⟩,⟨Z476,(R Z1340 u122 122),Z2390,Z3618⟩,⟨(R u15 Z622 15),(R u114 Z1750 114),(R u114 Z2675 114),Z3832⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3998,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z988 u91 91),(R Z1957 u110 110),(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨(R Z270 u5 5),Z4121,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1169 85),(R (R (R Z2166 u108 108) u110 110) u122 122),Z3439⟩,⟨Z499,(R u21 Z1456 21),Z2425,Z3661⟩,⟨Z690,Z1785,(R u101 (R u85 Z2742 85) 101),Z3881⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4024,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1035,(R u101 Z1995 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z400,Z4153,Z400,Z400⟩,Z1214,(R (R Z2221 u108 108) u123 123),Z3510⟩,⟨(R u27 Z520 27),Z1532,(R (R Z2483 u108 108) u110 110),Z3722⟩,⟨(R Z723 u110 110),Z1817,Z2823,Z3909⟩⟩,⟨⟨⟨Z141,Z4047,Z141,Z141⟩,(R u85 Z1069 85),Z2042,Z3318⟩,⟨(R u65 Z449 65),(R Z1309 u28 28),Z2336,Z3570⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),(R (R u114 Z2593 114) u122 122),Z3787⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1866 u108 108),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3982,(R u65 Z26 65),(R u65 Z26 65)⟩,Z943,Z1905,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z179,Z4104,Z179,Z179⟩,(R u21 Z1132 21),(R u121 Z2106 121),Z3385⟩,⟨Z480,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R u15 Z2395 15),Z3637⟩,⟨Z663,(R u114 Z1754 114),Z2682,Z3858⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4004,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1011 u28 28) u52 52),(R u37 Z1961 37),(R u121 Z3144 121)⟩,⟨⟨Z291,Z4127,Z291,Z291⟩,(R u32 Z1187 32),Z2170,Z3460⟩,⟨Z503,(R u85 Z1484 85),(R Z2434 u79 79),Z3668⟩,⟨(R Z695 u16 16),Z1796,(R u56 Z2769 56),Z3885⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4029,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1039,(R u101 Z2000 101),Z3245⟩,⟨⟨Z404,Z4161,Z404,Z404⟩,Z1235,(R u37 Z2284 37),Z3517⟩,⟨(R u15 Z525 15),(R u126 Z1544 126),Z2488,Z3747⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z1825,Z2850,Z3917⟩⟩,⟨⟨⟨Z155,Z4081,Z155,Z155⟩,(R u21 Z1077 21),Z2050,Z3323⟩,⟨Z460,(R (R Z1314 u28 28) u58 58),Z2347,Z3577⟩,⟨Z594,(R u101 (R u65 Z1692 65) 101),(R (R Z2616 u52 52) u59 59),Z3810⟩,⟨Z883,(R Z1870 u108 108),(R u57 Z2925 57),Z3939⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3990,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u27 Z954 27),(R u37 Z1910 37),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z183,Z4109,Z183,Z183⟩,(R Z1154 u31 31),Z2135,Z3399⟩,⟨Z488,Z1436,(R u15 Z2401 15),Z3649⟩,⟨(R Z669 u69 69),Z1760,(R u114 Z2689 114),Z3862⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4012,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1017,(R u37 Z1971 37),(R u126 Z3193 126)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4134,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u32 Z1193 32),(R (R Z2193 u44 44) u59 59),Z3491⟩,⟨Z507,Z1500,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3708⟩,⟨Z702,Z1800,(R u114 Z2798 114),Z3899⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4037,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u56 Z2019 56),(R Z3262 u123 123)⟩,⟨(R u1 Z411 1),(R u57 (R u27 Z1248 27) 57),(R u101 Z2313 101),Z3524⟩,⟨(R u27 (R u15 Z531 15) 27),(R (R (R Z1600 u79 79) u91 91) u96 96),(R u114 Z2579 114),Z3759⟩,⟨Z816,(R Z1841 u52 52),(R Z2855 u120 120),Z3922⟩⟩,⟨⟨⟨Z159,Z4085,Z159,Z159⟩,(R u21 Z1083 21),(R Z2060 u120 120),Z3330⟩,⟨Z466,Z1325,(R Z2355 u62 62),Z3602⟩,⟨Z612,Z1712,Z2626,Z3823⟩,⟨(R Z906 u50 50),(R u37 Z1878 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3951,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u114 Z924 114),(R u101 Z1889 101),(R u121 Z2943 121)⟩,⟨⟨Z172,Z4092,Z172,Z172⟩,(R u85 Z1108 85),(R u57 Z2074 57),Z3339⟩,⟨Z473,(R Z1337 u122 122),Z2387,Z3615⟩,⟨(R Z617 u108 108),(R Z1735 u50 50),(R Z2644 u123 123),Z3829⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3995,(R u1 Z39 1),(R u1 Z39 1)⟩,Z972,(R u101 Z1935 101),(R u57 Z3117 57)⟩,⟨⟨Z191,Z4117,Z191,Z191⟩,(R u85 Z1166 85),(R (R Z2143 u44 44) u58 58),Z3434⟩,⟨Z496,Z1447,Z2414,Z3656⟩,⟨Z681,Z1774,(R u37 (R u21 Z2719 21) 37),Z3870⟩⟩,⟨⟨⟨Z88,Z4021,Z88,Z88⟩,Z1030,(R u101 Z1986 101),(R u126 (R (R Z3209 u110 110) u122 122) 126)⟩,⟨⟨(R Z378 u16 16),Z4148,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u56 (R u32 Z1200 32) 56),(R (R Z2217 u108 108) u123 123),Z3505⟩,⟨(R u15 Z517 15),(R u32 Z1514 32),Z2470,Z3718⟩,⟨(R Z720 u110 110),Z1811,(R u56 Z2813 56),Z3906⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4043,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1065 85),Z2029,(R u126 Z3302 126)⟩,⟨(R u65 Z443 65),(R Z1282 u91 91),(R Z2325 u110 110),Z3566⟩,⟨Z565,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R (R u114 Z2589 114) u122 122),Z3764⟩,⟨(R u21 (R u1 Z842 1) 21),Z1848,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3958,(R u65 Z22 65),(R u65 Z22 65)⟩,Z930,(R u101 Z1895 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z176,Z4101,Z176,Z176⟩,Z1128,(R u121 Z2096 121),Z3359⟩,⟨Z477,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R u15 Z2391 15),Z3619⟩,⟨(R Z643 u5 5),Z1751,(R u114 Z2676 114),Z3833⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3999,(R u1 Z45 1),(R u1 Z45 1)⟩,Z989,Z1958,(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨Z284,Z4123,Z284,Z284⟩,(R u85 Z1170 85),(R (R Z2167 u108 108) u122 122),Z3447⟩,⟨Z500,(R Z1470 u31 31),(R Z2431 u79 79),Z3663⟩,⟨Z691,Z1787,(R u101 (R u85 Z2745 85) 101),Z3882⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4025,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1036,(R u101 Z1996 101),(R (R (R Z3233 u31 31) u59 59) u64 64)⟩,⟨⟨Z401,Z4156,Z401,Z401⟩,Z1220,(R Z2222 u123 123),Z3512⟩,⟨Z521,(R u126 Z1533 126),(R (R Z2484 u108 108) u110 110),Z3724⟩,⟨(R u15 Z742 15),Z1818,Z2824,Z3911⟩⟩,⟨⟨⟨Z149,Z4049,Z149,Z149⟩,(R u85 Z1073 85),Z2044,Z3319⟩,⟨(R u65 Z450 65),(R (R Z1310 u28 28) u58 58),Z2340,Z3572⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),Z2594,Z3789⟩,⟨(R u85 (R u65 Z868 65) 85),Z1867,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3983,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u27 Z944 27),(R u37 Z1906 37),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z180,Z4105,Z180,Z180⟩,(R u21 Z1133 21),(R u121 Z2109 121),Z3388⟩,⟨Z481,(R (R (R u27 Z1367 27) u31 31) u59 59),(R u15 Z2398 15),Z3641⟩,⟨(R (R Z665 u69 69) u79 79),(R u114 Z1755 114),Z2683,Z3859⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4007,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1013 u28 28) u52 52),(R u37 Z1962 37),(R u121 Z3150 121)⟩,⟨⟨(R Z298 u69 69),Z4128,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u56 Z1189 56),Z2181,Z3465⟩,⟨Z504,(R u85 Z1487 85),Z2435,Z3670⟩,⟨Z698,Z1797,(R (R Z2778 u50 50) u62 62),Z3886⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4031,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1041,Z2011,(R Z3258 u123 123)⟩,⟨⟨Z405,Z4166,Z405,Z405⟩,(R u57 (R u27 Z1239 27) 57),(R u37 Z2285 37),Z3519⟩,⟨(R u27 Z528 27),(R u126 Z1545 126),(R Z2511 u50 50),Z3749⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),Z1831,Z2851,Z3918⟩⟩,⟨⟨⟨Z156,Z4082,Z156,Z156⟩,(R u21 Z1078 21),Z2052,Z3325⟩,⟨Z462,Z1315,(R Z2352 u62 62),Z3578⟩,⟨Z597,(R u101 (R u65 Z1698 65) 101),(R (R Z2618 u52 52) u59 59),Z3813⟩,⟨Z894,(R u37 Z1873 37),(R u57 Z2926 57),Z3941⟩⟩⟩,⟨⟨⟨⟨Z35,Z3991,Z35,Z35⟩,(R u27 Z956 27),(R u37 Z1911 37),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z184,Z4111,Z184,Z184⟩,(R u85 Z1156 85),(R (R Z2138 u44 44) u58 58),Z3412⟩,⟨Z489,Z1440,(R u15 Z2402 15),Z3651⟩,⟨(R (R Z670 u69 69) u79 79),Z1765,Z2693,Z3863⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4015,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1020,(R u37 Z1972 37),(R u126 Z3199 126)⟩,⟨⟨Z353,Z4135,Z353,Z353⟩,(R u56 Z1195 56),(R (R Z2194 u44 44) u59 59),Z3495⟩,⟨Z512,(R u32 Z1501 32),(R (R Z2459 u16 16) u64 64),Z3712⟩,⟨Z705,Z1801,(R u126 Z2799 126),Z3900⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4038,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1060 85),Z2022,(R Z3263 u123 123)⟩,⟨(R u1 Z417 1),(R u57 (R u27 Z1251 27) 57),(R u101 Z2316 101),Z3525⟩,⟨(R u27 Z532 27),(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R u114 Z2580 114),Z3760⟩,⟨Z818,(R (R Z1842 u44 44) u52 52),(R Z2856 u120 120),Z3923⟩⟩,⟨⟨⟨Z160,Z4086,Z160,Z160⟩,(R u21 Z1085 21),(R Z2061 u120 120),Z3331⟩,⟨Z469,Z1326,Z2382,Z3603⟩,⟨(R Z613 u108 108),Z1723,Z2630,Z3825⟩,⟨(R Z908 u50 50),(R u37 Z1879 37),(R u121 Z2939 121),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3952,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u114 Z925 114),(R u101 Z1890 101),(R u121 Z2944 121)⟩,⟨⟨Z173,Z4093,Z173,Z173⟩,(R u85 Z1109 85),(R u57 Z2076 57),Z3341⟩,⟨Z474,(R Z1338 u122 122),Z2388,Z3616⟩,⟨Z618,(R Z1737 u50 50),(R Z2645 u123 123),Z3830⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3996,(R u1 Z42 1),(R u1 Z42 1)⟩,Z981,(R u101 Z1937 101),(R u57 Z3118 57)⟩,⟨⟨Z247,Z4118,Z247,Z247⟩,(R u85 Z1167 85),Z2152,Z3436⟩,⟨Z497,(R u21 Z1452 21),Z2416,Z3658⟩,⟨Z688,Z1775,(R u37 (R u21 Z2720 21) 37),Z3875⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4022,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1031,(R u101 Z1987 101),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,⟨⟨(R Z379 u16 16),Z4149,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u56 Z1201 56),(R (R Z2219 u108 108) u123 123),Z3506⟩,⟨(R u27 (R u15 Z518 15) 27),Z1517,Z2471,Z3719⟩,⟨(R Z721 u110 110),Z1813,(R u56 Z2814 56),Z3907⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4044,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1066 85),(R u56 Z2030 56),(R (R Z3315 u96 96) u120 120)⟩,⟨(R u65 Z446 65),Z1288,Z2330,Z3568⟩,⟨(R (R Z586 u16 16) u28 28),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R u114 Z2591 114) u122 122),Z3774⟩,⟨(R u21 (R u1 Z847 1) 21),Z1854,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3960,(R u65 Z23 65),(R u65 Z23 65)⟩,Z936,(R u101 Z1898 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z177,Z4102,Z177,Z177⟩,Z1129,(R u121 Z2100 121),Z3378⟩,⟨Z478,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R u15 Z2392 15),Z3620⟩,⟨Z651,(R u114 Z1752 114),(R u114 Z2677 114),Z3835⟩⟩,⟨⟨⟨Z61,Z4000,Z61,Z61⟩,Z990,(R u37 Z1959 37),(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨Z287,Z4124,Z287,Z287⟩,(R u85 Z1171 85),(R (R Z2168 u110 110) u122 122),Z3449⟩,⟨Z501,(R u85 Z1475 85),(R Z2432 u79 79),Z3665⟩,⟨(R Z692 u16 16),Z1788,(R u101 (R u85 Z2746 85) 101),Z3883⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4027,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1037,(R u101 Z1997 101),(R (R (R Z3234 u31 31) u59 59) u64 64)⟩,⟨⟨Z402,Z4157,Z402,Z402⟩,(R (R Z1230 u96 96) u120 120),Z2276,Z3514⟩,⟨(R u27 Z522 27),(R u126 Z1536 126),(R Z2486 u108 108),Z3742⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),Z1819,Z2832,Z3912⟩⟩,⟨⟨⟨Z150,Z4079,Z150,Z150⟩,(R u85 (R Z1075 u69 69) 85),Z2046,Z3321⟩,⟨Z455,(R (R Z1311 u28 28) u58 58),Z2342,Z3574⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u37 (R u1 Z1677 1) 37),Z2613,Z3791⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1868 u108 108),(R u57 Z2923 57),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3984,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u27 Z945 27),(R u37 Z1907 37),Z3096⟩,⟨⟨Z181,Z4107,Z181,Z181⟩,(R u21 Z1141 21),Z2112,Z3390⟩,⟨Z484,Z1434,Z2399,Z3644⟩,⟨(R (R Z666 u69 69) u79 79),(R u114 Z1757 114),(R u114 Z2687 114),Z3860⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4008,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1014 u28 28) u52 52),(R u37 Z1969 37),(R u126 Z3186 126)⟩,⟨⟨Z300,Z4130,Z300,Z300⟩,(R u32 Z1190 32),Z2188,Z3467⟩,⟨Z505,(R u85 Z1490 85),Z2437,Z3680⟩,⟨Z699,Z1798,(R u126 (R u114 Z2796 114) 126),Z3895⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4033,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1044 21),Z2016,(R Z3259 u123 123)⟩,⟨Z406,(R u57 Z1242 57),(R u37 Z2287 37),Z3521⟩,⟨(R u27 (R u15 Z529 15) 27),(R u126 Z1546 126),(R u121 (R u114 Z2516 114) 121),Z3756⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R (R Z1839 u44 44) u52 52),Z2852,Z3920⟩⟩,⟨⟨⟨Z157,Z4083,Z157,Z157⟩,(R u21 Z1080 21),Z2055,Z3327⟩,⟨Z463,Z1316,(R Z2353 u62 62),Z3579⟩,⟨Z603,(R u101 (R u65 Z1703 65) 101),(R (R Z2619 u52 52) u59 59),Z3816⟩,⟨Z895,(R u37 Z1875 37),(R u57 Z2927 57),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3992,(R u1 Z36 1),(R u1 Z36 1)⟩,Z959,(R u37 Z1913 37),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z185,Z4113,Z185,Z185⟩,(R u85 Z1157 85),(R (R Z2140 u44 44) u58 58),Z3417⟩,⟨Z491,(R (R Z1441 u91 91) u96 96),Z2409,Z3652⟩,⟨Z671,Z1770,(R Z2698 u120 120),Z3864⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4016,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1023,(R u37 Z1974 37),(R u126 (R (R Z3205 u110 110) u122 122) 126)⟩,⟨⟨Z359,Z4136,Z359,Z359⟩,(R u32 Z1196 32),(R (R Z2195 u44 44) u59 59),Z3496⟩,⟨(R u15 Z513 15),(R u32 Z1503 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3713⟩,⟨Z708,Z1808,Z2806,Z3901⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4039,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1061 85),(R u56 Z2023 56),(R u126 Z3291 126)⟩,⟨(R u65 Z434 65),(R u121 Z1268 121),(R u101 Z2317 101),Z3540⟩,⟨Z542,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u114 Z2583 114),Z3761⟩,⟨Z821,(R (R Z1843 u44 44) u52 52),(R u56 Z2863 56),Z3926⟩⟩,⟨⟨⟨Z161,Z4089,Z161,Z161⟩,(R u85 Z1103 85),Z2064,Z3333⟩,⟨Z470,Z1328,Z2383,Z3604⟩,⟨(R Z614 u108 108),Z1725,Z2636,Z3826⟩,⟨Z920,(R u37 Z1880 37),(R u121 Z2940 121),Z3948⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
