import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2722622 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 14362673238) (lf 286725) (lf 286725)) (lf 95119098552453) (lf 7047094341) (lf 1711436586065690684)) (node (node (lf 95117487743109) (lf 876628) (lf 95117487743109) (lf 95117487743109)) (lf 15906218149) (lf 6107619411) (lf 3490077)) (node (lf 1237015) (lf 1396149973036711958) (lf 1843423) (lf 3375457)) (node (lf 103914386186389) (lf 106115691372719) (lf 893035) (lf 100065759117336))) (node (node (node (lf 1409359877) (lf 126455917625396) (lf 1409359877) (lf 1409359877)) (lf 56628540137479) (lf 1794243) (lf 2072801)) (node (node (lf 927837190414786694) (lf 138553498501216) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040468655) (lf 1540282755446259734) (lf 3391797)) (node (lf 100615582834823) (lf 12819341499) (lf 123710025212121) (lf 3506535)) (node (lf 855771900466610318) (lf 1441187619047702576) (lf 139104127590573) (lf 98966515908636))) (node (node (node (lf 2617319431) (lf 12885450816) (lf 2617319431) (lf 2617319431)) (lf 128104447402121) (lf 8707854109071898083468) (lf 3318163)) (node (lf 14161191059) (lf 106114751766673) (lf 123159866687640) (lf 3408193)) (node (lf 1261025489527685140) (lf 35738221912093) (lf 1062977070778040516) (lf 3219847)) (node (lf 53330676293649) (lf 1728707) (lf 7315529777) (lf 12080930868))) (node (node (node (lf 1677795335) (lf 15033983072) (lf 1677795335) (lf 1677795335)) (lf 1925307) (lf 6510223439) (lf 3522835)) (node (lf 46732801155093) (lf 1482805) (lf 139103322218701) (lf 3293515)) (node (lf 1270064576834265106) (lf 139101174472861) (lf 127008828350631) (lf 105562780467216)) (node (lf 123708011454617) (lf 6912860231) (lf 1859795) (lf 15435874339)))) (node (node (node (node (lf 1106053) (lf 1376363) (lf 1106053) (lf 1106053)) (lf 125905424130181) (lf 1477224662940811272) (lf 16980484285)) (node (node (lf 112710479093893) (lf 123159664394326) (lf 112710479093893) (lf 112710479093893)) (lf 8707709976289488437388) (lf 981902380672499858) (lf 3309861)) (node (lf 47830433718279) (lf 100617327796375) (lf 14967038159) (lf 3490145)) (node (lf 121506840682645) (lf 1581247) (lf 1941739) (lf 10201235480))) (node (node (node (lf 4630814725) (lf 138550545711156) (lf 4630814725) (lf 4630814725)) (lf 96218610196615) (lf 7315497029) (lf 1843393)) (node (node (lf 7674566190327676371080) (lf 16644866148) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819226767) (lf 122610110881943) (lf 3522869)) (node (lf 14429642899) (lf 16845889723) (lf 15101272225) (lf 3375473)) (node (lf 999903581619536014) (lf 1441187618913386528) (lf 1135037413930401964) (lf 10469670940))) (node (node (node (lf 10134560903) (lf 123158187999296) (lf 10134560903) (lf 10134560903)) (lf 1044928033423917192) (lf 7449862223) (lf 3449251)) (node (lf 7748434236364146507923) (lf 1466419) (lf 6376087635) (lf 3522881)) (node (lf 84122774184073) (lf 68723570810909) (lf 1062977070777794724) (lf 3441021)) (node (lf 15100813469) (lf 6778626117) (lf 1657385142991847472) (lf 12886237248))) (node (node (node (lf 9739988966106397196292) (lf 15436636262) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4094042157) (lf 794705) (lf 3293461)) (node (lf 83417800140907063963435012) (lf 1387137825643986964) (lf 1135030266232520860) (lf 3424597)) (node (lf 102814874558611) (lf 139100905906333) (lf 1044962122311188646) (lf 117657408552976)) (node (lf 417827) (lf 56630687948871) (lf 16712016089) (lf 1335403)))) (node (node (node (node (lf 1204359) (lf 100067638165556) (lf 1204359) (lf 1204359)) (lf 125906229436549) (lf 12175328519692063703106) (lf 2056383)) (node (node (lf 1216014783430647814) (lf 15772336214) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 7449485359) (lf 1531270608053633044) (lf 3326247)) (node (lf 10256632912558071889926) (lf 100617260679318) (lf 1843297) (lf 3391845)) (node (lf 8117414157133615939732) (lf 12819292335) (lf 1941613) (lf 126454038577176))) (node (node (node (lf 11074117765) (lf 12214501430) (lf 11074117765) (lf 11074117765)) (lf 127004935774343) (lf 15906513101) (lf 138555109933248)) (node (node (lf 7674638256168252833928) (lf 16644882534) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4362477615) (lf 972895731106496662) (lf 3473719)) (node (lf 14429905047) (lf 35738222026805) (lf 15504023779) (lf 3482023)) (node (lf 35736342732825) (lf 869299194305052832) (lf 13503516619794991923246) (lf 126454307012636))) (node (node (node (lf 11208351879) (lf 15772155968) (lf 11208351879) (lf 11208351879)) (lf 10994736881380318609442) (lf 14966972615) (lf 3383707)) (node (lf 46730922074131) (lf 3691405331) (lf 14832853203) (lf 3408201)) (node (lf 119307280490633) (lf 106115557187741) (lf 13208364209916567371814) (lf 3383707)) (node (lf 12953329809) (lf 55531042086981) (lf 1007667) (lf 688163))) (node (node (node (lf 84122371432581) (lf 2031683) (lf 84122371432581) (lf 84122371432581)) (lf 7315365933) (lf 123709085573265) (lf 3375385)) (node (lf 99516071190675) (lf 103366241173668) (lf 53332690001999) (lf 3359063)) (node (lf 981886983818403986) (lf 9298023808193998979228) (lf 7047274597) (lf 15771762704)) (node (lf 1466531) (lf 127008023044231) (lf 8389615675) (lf 16912449571)))) (node (node (node (node (lf 1597587) (lf 12080283700) (lf 1597587) (lf 1597587)) (lf 8412526040113556504708) (lf 1925325) (lf 16846282975)) (node (node (lf 13892722831) (lf 126458870415456) (lf 13892722831) (lf 13892722831)) (lf 7449468943) (lf 52232641372183) (lf 3260715)) (node (lf 118207768879251) (lf 4228358203) (lf 193520556818464) (lf 3539301)) (node (lf 12819112087) (lf 1581121) (lf 8389500973) (lf 138548666662936))) (node (node (node (lf 13221798021) (lf 126456051843126) (lf 13221798021) (lf 13221798021)) (lf 8486285992611741450374) (lf 13758931085) (lf 3227907)) (node (node (lf 5570224147) (lf 16912449643) (lf 5570224147) (lf 5570224147)) (lf 97318524493969) (lf 123709622509721) (lf 3211583)) (node (lf 13745439023113) (lf 68723570860061) (lf 13134568226422340206660) (lf 3539315)) (node (lf 53330676293661) (lf 680003) (lf 1076488969238724782) (lf 138548935098396))) (node (node (node (lf 13356032135) (lf 1597524) (lf 13356032135) (lf 13356032135)) (lf 1433763) (lf 8781650092566125265038) (lf 3178765)) (node (lf 29139004497941) (lf 12550856883) (lf 9224371956933029675162) (lf 3539273)) (node (lf 972861642219094152) (lf 106115557138605) (lf 131407277777095) (lf 10939924496)) (node (lf 123705863938201) (lf 112163408068740) (lf 1666398938913718322) (lf 15033172003))) (node (node (node (lf 756688309476966532) (lf 14362001492) (lf 756688309476966532) (lf 756688309476966532)) (lf 11879686285) (lf 1728595) (lf 3490073)) (node (lf 99516071190661) (lf 103366241058964) (lf 123710025162959) (lf 3539287)) (node (lf 10478020865789331144716) (lf 1432179870104240174) (lf 128108608659625) (lf 10200834072)) (node (lf 55528894275589) (lf 1035945575395639430) (lf 2056411) (lf 12886278208))))) (node (node (node (node (node (lf 155655) (lf 15033761888) (lf 155655) (lf 155655)) (lf 125905692598437) (lf 5436383241) (lf 208915598884924)) (node (node (lf 95118293082253) (lf 1925204) (lf 95118293082253) (lf 95118293082253)) (lf 12684992653) (lf 5839151123) (lf 3522845)) (node (lf 30238247673875) (lf 1396146124410372118) (lf 14967070935) (lf 3408225)) (node (lf 121506572230805) (lf 12953575607) (lf 909419) (lf 105563317338136))) (node (node (node (lf 4630585349) (lf 12080472116) (lf 4630585349) (lf 4630585349)) (lf 10846928735012479320070) (lf 1053962173398220994) (lf 2072769)) (node (node (lf 82209907429036952849072136) (lf 126459138850916) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12819226791) (lf 119311441748167) (lf 3424565)) (node (lf 118207768879239) (lf 12685107355) (lf 15101321433) (lf 3539303)) (node (lf 999887088542466190) (lf 1441187619047702560) (lf 130307497500845) (lf 100066027552796))) (node (node (node (lf 4764803079) (lf 13087801408) (lf 4764803079) (lf 4764803079)) (lf 128104447385737) (lf 1695823) (lf 3326211)) (node (lf 14161207443) (lf 106114751733905) (lf 136354006220952) (lf 3440961)) (node (lf 1261021641035644936) (lf 68723839311917) (lf 1062977070778040484) (lf 3375485)) (node (lf 10805813401) (lf 1859779) (lf 1657385143260479568) (lf 12214255651))) (node (node (node (lf 13745036271621) (lf 15301640259) (lf 13745036271621) (lf 13745036271621)) (lf 1053944579064430754) (lf 6510223437) (lf 3178773)) (node (lf 46731190509573) (lf 29140480991253) (lf 123709890863261) (lf 3342667)) (node (lf 10537361555) (lf 103915996946589) (lf 131407143297191) (lf 9664225296)) (node (lf 1335331) (lf 6912925767) (lf 1859763) (lf 15436374118)))) (node (node (node (node (lf 1204357) (lf 1925288) (lf 1204357) (lf 1204357)) (lf 99517413499013) (lf 1477237857080344584) (lf 16980353213)) (node (node (lf 112711552966797) (lf 125358687682646) (lf 112711552966797) (lf 112711552966797)) (lf 1433647) (lf 46734814781461) (lf 3211559)) (node (lf 47832447000599) (lf 105015642742935) (lf 14967038159) (lf 3514795)) (node (lf 103914654638221) (lf 12819325111) (lf 1958123) (lf 117657945423896))) (node (node (node (lf 10000343173) (lf 105565330604086) (lf 10000343173) (lf 10000343173)) (lf 127005338443943) (lf 7315496973) (lf 16980582625)) (node (node (lf 7674638247921714299016) (lf 138553766936676) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040583343) (lf 119311441649815) (lf 3359031)) (node (lf 118209782145171) (lf 12550824091) (lf 8302034753247350751392) (lf 3408241)) (node (lf 999903581216882830) (lf 12953575613) (lf 1957999) (lf 117658213859356))) (node (node (node (lf 11208302727) (lf 125357211287616) (lf 11208302727) (lf 11208302727)) (lf 1044931881915957384) (lf 14027448519) (lf 3482023)) (node (lf 1220629) (lf 3691421747) (lf 8255168603) (lf 3547567)) (node (lf 119307280507029) (lf 68723570745373) (lf 1892455) (lf 3473789)) (node (lf 10805780625) (lf 6778691653) (lf 1657384043480219696) (lf 548899))) (node (node (node (lf 84122371432583) (lf 1925187) (lf 84122371432583) (lf 84122371432583)) (lf 7315267629) (lf 6510223377) (lf 3326229)) (node (lf 83418980732527781374738436) (lf 11363464594523139899412) (lf 1135030266232406172) (lf 3473749)) (node (lf 120407060603027) (lf 9298023808194401697964) (lf 1071984270166769830) (lf 123154966773776)) (node (lf 811043) (lf 56630687883271) (lf 16712007896) (lf 1925283)))) (node (node (node (node (lf 1335431) (lf 105565196386356) (lf 1335431) (lf 1335431)) (lf 6641602578041397330052) (lf 1695949) (lf 1958111)) (node (node (lf 9731956871) (lf 16644751446) (lf 9731956871) (lf 9731956871)) (lf 4228243495) (lf 1531270608053633044) (lf 3162411)) (node (lf 10256777027746147745798) (lf 104465886920854) (lf 53332689952801) (lf 3424613)) (node (lf 8117414157133615939724) (lf 12819292335) (lf 8389501029) (lf 10201423896))) (node (node (node (lf 13221601413) (lf 117659958689846) (lf 13221601413) (lf 13221601413)) (lf 127005875364007) (lf 14027432077) (lf 3162371)) (node (node (lf 1204243) (lf 138553901154406) (lf 1204243) (lf 1204243)) (lf 4362477613) (lf 999917878962077846) (lf 3506487)) (node (lf 118209782145159) (lf 35738222026781) (lf 8634112179769926238370) (lf 3506545)) (node (lf 53328528777241) (lf 1597507) (lf 16040911055) (lf 10469859356))) (node (node (node (lf 13355835527) (lf 16644571200) (lf 13355835527) (lf 13355835527)) (lf 1433773) (lf 16040714439) (lf 3178761)) (node (lf 46731190509587) (lf 12282405043) (lf 14832853147) (lf 3424585)) (node (lf 720660063086346376) (lf 103916399665309) (lf 13208337187768711561254) (lf 83572547584016)) (node (lf 15100813457) (lf 55531042021381) (lf 811091) (lf 1335380))) (node (node (node (lf 92918464454789) (lf 2031811) (lf 92918464454789) (lf 92918464454789)) (lf 7315234829) (lf 123709085556881) (lf 3408153)) (node (lf 99516339626131) (lf 103366241173652) (lf 1576312652513886286) (lf 3408215)) (node (lf 1286173) (lf 1564735) (lf 860263) (lf 16644177936)) (node (lf 1859747) (lf 1035945575865442498) (lf 2072827) (lf 16912769148)))) (node (node (node (node (lf 873787397950718084) (lf 117659824472116) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 1695939) (lf 16846282943)) (node (node (lf 11745222791) (lf 15033262176) (lf 11745222791) (lf 11745222791)) (lf 11879702695) (lf 1540282755446358086) (lf 3309867)) (node (lf 10268893319) (lf 4094124083) (lf 1585320401457250336) (lf 3359079)) (node (lf 10403111055) (lf 35738356260913) (lf 68726792429645) (lf 10469269532))) (node (node (node (lf 7231862348606289805445) (lf 12214689846) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486322024707295297670) (lf 15906611405) (lf 3252619)) (node (node (lf 82814444134824463330082835) (lf 16913358972) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751783057) (lf 136903762043033) (lf 3277119)) (node (lf 18143619768329) (lf 35738221977645) (lf 13134568226422340206628) (lf 3252619)) (node (lf 35736342700049) (lf 811075) (lf 7449976881) (lf 1376291))) (node (node (node (lf 7305658333200028598407) (lf 14362001475) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532079) (lf 1712209) (lf 3244301)) (node (lf 46731190542357) (lf 12282388627) (lf 139103322218715) (lf 3162443)) (node (lf 972865490711134344) (lf 106115557138589) (lf 131407277777063) (lf 11275468816)) (node (lf 106113677893777) (lf 125357547602052) (lf 2056419) (lf 15033720928))) (node (node (node (lf 1155085) (lf 15033172052) (lf 1155085) (lf 1155085)) (lf 15906250925) (lf 5839167571) (lf 3522841)) (node (lf 99516339626117) (lf 1499191) (lf 15101321431) (lf 3211615)) (node (lf 10478020867438799912972) (lf 1432179320012849198) (lf 136904835915945) (lf 10939990040)) (node (lf 10773132750418740527108) (lf 7047012421) (lf 2056379) (lf 1376323))))) (node (node (node (node (node (lf 286739) (lf 15302197348) (lf 286739) (lf 286739)) (lf 99517145063557) (lf 7046995977) (lf 1711436586065690684)) (node (node (lf 112710479126669) (lf 2031700) (lf 112710479126669) (lf 112710479126669)) (lf 15906349229) (lf 14698602707) (lf 3178789)) (node (lf 47830433718291) (lf 1396149973036613654) (lf 14967070935) (lf 3440993)) (node (lf 103914386186381) (lf 12953575607) (lf 876643) (lf 10201096216))) (node (node (node (lf 2483200005) (lf 15772057652) (lf 2483200005) (lf 2483200005)) (lf 10847144907794593103878) (lf 1679437) (lf 2040033)) (node (node (lf 97316510998665) (lf 15301697636) (lf 97316510998665) (lf 97316510998665)) (lf 11745419407) (lf 119311441748119) (lf 3473717)) (node (lf 118209782161559) (lf 16845873339) (lf 15101305049) (lf 3285391)) (node (lf 999903581619568790) (lf 11806208975238779502624) (lf 139104127393965) (lf 105563585773596))) (node (node (node (lf 2617434119) (lf 12885590080) (lf 2617434119) (lf 2617434119)) (lf 792726454291169416) (lf 6376005711) (lf 3350935)) (node (lf 12013756563) (lf 864788446912544936) (lf 136354476007576) (lf 3473729)) (node (lf 1261025489527685128) (lf 68723839311901) (lf 1044961022799544484) (lf 3391869)) (node (lf 10805813393) (lf 1613893) (lf 1657385143260479536) (lf 12215148598))) (node (node (node (lf 1677795333) (lf 15302418532) (lf 1677795333) (lf 1677795333)) (lf 1417261) (lf 663629) (lf 3227925)) (node (lf 46732801187861) (lf 1387141674136125476) (lf 139103053652125) (lf 3375445)) (node (lf 12550643867) (lf 139100905971885) (lf 1071984270166999238) (lf 13087408144)) (node (lf 303139) (lf 5839052807) (lf 1728691) (lf 876579)))) (node (node (node (node (lf 1335429) (lf 2031784) (lf 1335429) (lf 1335429)) (lf 125906229502117) (lf 1477237857751449608) (lf 1139548160517701820)) (node (node (lf 918828891648401540) (lf 126458199326806) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288719399) (lf 186922681647172) (lf 3227943)) (node (lf 47832446984211) (lf 104465887019174) (lf 1827031) (lf 3539297)) (node (lf 6936696433977169445004) (lf 12819325111) (lf 1925347) (lf 123155503644696))) (node (node (node (lf 11074084997) (lf 12214362166) (lf 11074084997) (lf 11074084997)) (lf 100616656707719) (lf 14027432133) (lf 16980582593)) (node (node (lf 7674638256168252850316) (lf 15435915366) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040452239) (lf 999917878962176198) (lf 3408183)) (node (lf 12282159239) (lf 9224227824150620029082) (lf 1859683) (lf 3441009)) (node (lf 1318945) (lf 12953575601) (lf 7449927759) (lf 123155772080156))) (node (node (node (lf 13355786375) (lf 126456722931776) (lf 13355786375) (lf 13355786375)) (lf 1044931881915941000) (lf 14966989007) (lf 3514795)) (node (lf 15944596496403) (lf 3959857203) (lf 6376087579) (lf 3227973)) (node (lf 119307280507017) (lf 95509714816837451367415836) (lf 61029808136231) (lf 3506557)) (node (lf 12953329817) (lf 5704818693) (lf 1007715) (lf 1597475))) (node (node (node (lf 92918464454791) (lf 1597547) (lf 92918464454791) (lf 92918464454791)) (lf 4094009381) (lf 663569) (lf 3211543)) (node (lf 83418980840616371454885892) (lf 1387141674136010772) (lf 1826911) (lf 3490133)) (node (lf 12550627475) (lf 9298023808194401697948) (lf 1908841) (lf 125353990062096)) (node (lf 1351843) (lf 127008023109831) (lf 2056315) (lf 2031651)))) (node (node (node (node (lf 1597575) (lf 12080144436) (lf 1597575) (lf 1597575)) (lf 8412526040113757855906) (lf 1679555) (lf 1958079)) (node (node (lf 113809185431687) (lf 138552827412566) (lf 113809185431687) (lf 113809185431687)) (lf 7449468967) (lf 186922681532436) (lf 3195179)) (node (lf 10268893331) (lf 855784546461073558) (lf 193520556818512) (lf 3457381)) (node (lf 8117414155484147122316) (lf 1564855) (lf 7315693645) (lf 15771828248))) (node (node (node (lf 11074183301) (lf 123157516910646) (lf 11074183301) (lf 11074183301)) (lf 127005875298439) (lf 14832738501) (lf 3187075)) (node (node (lf 1543675923) (lf 2031723) (lf 1543675923) (lf 1543675923)) (lf 4362477585) (lf 999917328870719638) (lf 3522871)) (node (lf 7896026202252887867526) (lf 68723839311931) (lf 1876069) (lf 3539313)) (node (lf 35736342732817) (lf 565315) (lf 16040911023) (lf 15771861020))) (node (node (node (lf 11208417415) (lf 138551351017536) (lf 11208417415) (lf 11208417415)) (lf 1417379) (lf 13893165199) (lf 3211529)) (node (lf 46732801122323) (lf 12550840499) (lf 14967070875) (lf 3457353)) (node (lf 7969714099905612644488) (lf 139100906021045) (lf 13208364209916567142438) (lf 85771570872336)) (node (lf 88521223381137) (lf 97926681115943859833552900) (lf 811059) (lf 14362001443))) (node (node (node (lf 92919001325701) (lf 16912449603) (lf 92919001325701) (lf 92919001325701)) (lf 11879686309) (lf 123159329751244) (lf 3424537)) (node (lf 86321931657349) (lf 99517749035156) (lf 1576312102422495310) (lf 3473751)) (node (lf 10478020867438799962132) (lf 35738356244535) (lf 860261) (lf 138548129792016)) (node (lf 1351717) (lf 963883583311200390) (lf 16980599003) (lf 12080971828)))) (node (node (node (node (lf 1089541) (lf 123157382692916) (lf 1089541) (lf 1089541)) (lf 30239724199943) (lf 1794255) (lf 137454927200446)) (node (node (lf 13892706439) (lf 15772418144) (lf 13892706439) (lf 13892706439)) (lf 12819243183) (lf 1540282755446358038) (lf 3326251)) (node (lf 12282175639) (lf 4228341787) (lf 1585320401457250336) (lf 3408231)) (node (lf 12819062935) (lf 35738356260897) (lf 68726792233005) (lf 10940022812))) (node (node (node (lf 1105927) (lf 16644489270) (lf 1105927) (lf 1105927)) (lf 92919941079177) (lf 14832738445) (lf 3260675)) (node (node (lf 10134659219) (lf 16913465468) (lf 10134659219) (lf 10134659219)) (lf 106114751766697) (lf 136904298930329) (lf 3350935)) (node (lf 10330320810210796666888) (lf 35738221977629) (lf 13134550210374361710628) (lf 3449251)) (node (lf 53328528744465) (lf 1614019) (lf 7315726417) (lf 1376419))) (node (node (node (lf 1122313) (lf 14362894422) (lf 1122313) (lf 1122313)) (lf 1925295) (lf 6510223439) (lf 3244303)) (node (lf 29138736029701) (lf 12550824083) (lf 123709890977949) (lf 3195211)) (node (lf 972865490711117960) (lf 139101174472885) (lf 128108608413863) (lf 98965710602256)) (node (lf 123705863938193) (lf 1630279) (lf 2056403) (lf 15301640227))) (node (node (node (lf 9887797121270329483268) (lf 15301640276) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12684992677) (lf 6107603027) (lf 3244315)) (node (lf 702645114753925252) (lf 34638307581975) (lf 15101321431) (lf 3293535)) (node (lf 88521223397525) (lf 106115691405495) (lf 136904835899561) (lf 11275534360)) (node (lf 10773348923200854310916) (lf 4765294601) (lf 2072701) (lf 1597608))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15436415078) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229469349) (lf 1477237857751449668) (lf 208915598770236)) (node (node (lf 95118293049477) (lf 16912449620) (lf 95118293049477) (lf 95118293049477)) (lf 15906218125) (lf 14430134419) (lf 3227941)) (node (lf 30238247673863) (lf 11437260579116744491030) (lf 1827035) (lf 3473761)) (node (lf 121508719730843) (lf 12953575599) (lf 1007723) (lf 13087473688))) (node (node (node (lf 4630683653) (lf 16644472884) (lf 4630683653) (lf 4630683653)) (lf 100617059377319) (lf 7315529805) (lf 2040001)) (node (node (lf 6493974569610265067656) (lf 15772450916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040452263) (lf 122610110881991) (lf 3506485)) (node (lf 12282159251) (lf 12819325083) (lf 15101272273) (lf 3342703)) (node (lf 999903581619568782) (lf 1441187619047604256) (lf 1135037413930598604) (lf 10469531676))) (node (node (node (lf 4764917767) (lf 117660629778496) (lf 4764917767) (lf 4764917767)) (lf 1044931881915957412) (lf 6375989319) (lf 3416479)) (node (lf 14161240211) (lf 864788446912544912) (lf 1794139) (lf 3506497)) (node (lf 1261025489527668744) (lf 68723570810925) (lf 1062975421309026468) (lf 3416479)) (node (lf 12953329821) (lf 5704884293) (lf 1657385143260282928) (lf 12885426211))) (node (node (node (lf 1677860873) (lf 15435874371) (lf 1677860873) (lf 1677860873)) (lf 3288703013) (lf 6510223437) (lf 3277077)) (node (lf 46732801122309) (lf 1387141674136125460) (lf 1135030266232520908) (lf 3391829)) (node (lf 14698127515) (lf 139100905971869) (lf 1071984270166999206) (lf 9664364560)) (node (lf 319523) (lf 6912794631) (lf 137454121795762) (lf 1925155)))) (node (node (node (node (lf 1597573) (lf 16912810108) (lf 1597573) (lf 1597573)) (lf 125905692565637) (lf 1477237857751433224) (lf 2056431)) (node (node (lf 918828892453707908) (lf 14362173526) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228259887) (lf 186922681647124) (lf 3309863)) (node (lf 47832446984199) (lf 104465887019158) (lf 1827023) (lf 3375461)) (node (lf 8117288054694580748428) (lf 1564859) (lf 2056427) (lf 125354526933016))) (node (node (node (lf 13221568645) (lf 13087719478) (lf 13221568645) (lf 13221568645)) (lf 127005875314855) (lf 14832771277) (lf 16711950529)) (node (node (lf 7674638256168252850312) (lf 15772467302) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1450033) (lf 999917878962176150) (lf 3424567)) (node (lf 14429642887) (lf 1548349) (lf 6913040483) (lf 3457393)) (node (lf 18143888220177) (lf 12953559201) (lf 7449927727) (lf 125354795368476))) (node (node (node (lf 10134610055) (lf 12885778496) (lf 10134610055) (lf 10134610055)) (lf 483375) (lf 14027448463) (lf 3547567)) (node (lf 29138736029715) (lf 3959873587) (lf 8255135771) (lf 3375433)) (node (lf 119307817394325) (lf 106115557187765) (lf 13208364209916567371846) (lf 3539325)) (node (lf 15100813465) (lf 6778560517) (lf 1007699) (lf 1335363))) (node (node (node (lf 92919001325703) (lf 1925315) (lf 92919001325703) (lf 92919001325703)) (lf 7315234853) (lf 6510223377) (lf 3277079)) (node (lf 86321931657363) (lf 103915996881045) (lf 53332690034775) (lf 3539285)) (node (lf 14698111123) (lf 9298023808194401632412) (lf 7047274597) (lf 126453501706256)) (node (lf 1368227) (lf 118211393151111) (lf 8389615707) (lf 2031779)))) (node (node (node (node (lf 1335443) (lf 13087703092) (lf 1335443) (lf 1335443)) (lf 8412490009117514285188) (lf 1794253) (lf 1827007)) (node (node (lf 11745239183) (lf 125359358771296) (lf 11745239183) (lf 11745239183)) (lf 7449600047) (lf 1761367) (lf 3244331)) (node (lf 100615582834835) (lf 1531963) (lf 1585320401457250336) (lf 3506533)) (node (lf 8117414157133615890572) (lf 1564847) (lf 8389501005) (lf 16644243480))) (node (node (node (lf 13221666949) (lf 125356540198966) (lf 13221666949) (lf 13221666949)) (lf 6715398561535624495238) (lf 15906480325) (lf 3195139)) (node (node (lf 1812127763) (lf 2031851) (lf 1812127763) (lf 1812127763)) (lf 106114751783081) (lf 136904298930391) (lf 3244349)) (node (lf 1253401) (lf 68723570860085) (lf 59930162520101) (lf 3359091)) (node (lf 53328528777233) (lf 581699) (lf 16040714415) (lf 16644276252))) (node (node (node (lf 13355901063) (lf 688195) (lf 13355901063) (lf 13355901063)) (lf 1532077) (lf 16040714383) (lf 3227913)) (node (lf 15944596496389) (lf 12148170899) (lf 14698569883) (lf 3490121)) (node (lf 972865490711134356) (lf 139100906021021) (lf 13208364209366475784230) (lf 9663963152)) (node (lf 106113677893785) (lf 125907840311429) (lf 679987) (lf 14362632278))) (node (node (node (lf 92919001391241) (lf 16913031292) (lf 92919001391241) (lf 92919001391241)) (lf 12685025453) (lf 114912791199888) (lf 3473689)) (node (lf 99516339658901) (lf 846776247694688404) (lf 15101321435) (lf 3490135)) (node (lf 10478020867438799962124) (lf 35738356211759) (lf 136904835916005) (lf 85772107743256)) (node (lf 55528894341157) (lf 1035941177349128326) (lf 16980598971) (lf 12215189558)))) (node (node (node (node (lf 872488965) (lf 125356405981236) (lf 872488965) (lf 872488965)) (lf 56628540203047) (lf 1925327) (lf 2072825)) (node (node (lf 13892968591) (lf 16644833376) (lf 13892968591) (lf 13892968591)) (lf 11879702671) (lf 1540278906820018198) (lf 3375413)) (node (lf 14429659287) (lf 8254873627) (lf 193520556703776) (lf 3457383)) (node (lf 12819062927) (lf 35738356162593) (lf 139104127590605) (lf 11275567132))) (node (node (node (lf 1543577607) (lf 138550679928886) (lf 1543577607) (lf 1543577607)) (lf 128104447402149) (lf 15906480269) (lf 3293443)) (node (lf 10403094675) (lf 97318390276241) (lf 136354476007638) (lf 3375425)) (node (lf 10330320810210796666888) (lf 68723839311925) (lf 13134568226422339960868) (lf 3187075)) (node (lf 53330676293657) (lf 1630403) (lf 7315726385) (lf 12080021539))) (node (node (node (lf 1140924423) (lf 15033172035) (lf 1140924423) (lf 1140924423)) (lf 1532067) (lf 663631) (lf 3457297)) (node (lf 46730922074117) (lf 6863008549520194945170) (lf 139103053766813) (lf 3244363)) (node (lf 1269787) (lf 106115557073053) (lf 131407143526599) (lf 100065222246416)) (node (lf 106113677861009) (lf 5839118407) (lf 2056371) (lf 15302156388))) (node (node (node (lf 86321394720901) (lf 15435874388) (lf 86321394720901) (lf 86321394720901)) (lf 11611185293) (lf 5704933395) (lf 3277083)) (node (lf 810733704834072708) (lf 1396149973036711974) (lf 15101321423) (lf 3318163)) (node (lf 86322065875085) (lf 12953575611) (lf 136355080093924) (lf 98966247473176)) (node (lf 99517413531813) (lf 5436399625) (lf 208915598884972) (lf 1376340))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x126a45fc3e30935 0x1042460c3e909e2 0x147c28c846709de 0x19d439e87049187) (w 0x82c1b182f8918b 0xb4c187420b81f6 0x3ec10282f8918f 0x232e23d849c9193)) (q (w 0x233613e827f0319 0x233e2ff85cf0919 0x192432587490dd6 0x15d429f87130e2a) (w 0x98a468c5930796 0x11621bfc37f070e 0xa8427f81a900ae 0x1d1c3884459853a))) (q (q (w 0x128246ac72b11a7 0x51433886510de2 0xb2c07082e691af 0x236e3a886f091b3) (w 0x1d4435548dd8d9e 0x23863a3874491bf 0x23962ff88e38e06 0x18cc31a868503f9)) (q (w 0xab405048e7800e 0x23ae2f1856691d3 0x19c2476c10b0281 0x1272477c49d11b6) (w 0xb2c18048f18bae 0x23d623d848e91e7 0x6a47bc11f095d 0x6a47cc0f101f2)))) (q (q (q (w 0x1caa47dc1150236 0x170c2ff88fd91c2 0x240606c82e691ff 0x5c2481c5d7067a) (w 0x56a482c2db05b2 0x7340ad4907839e 0x242e10382489213 0x1b92486c52f0a9d)) (q (w 0x1762487c6f10ea2 0x1b0239bc6510e6e 0x187c42a49118e8e 0x1d0436e49138c4e) (w 0x245e3a88700922b 0x147248cc73d0d45 0x188c429491b8e02 0x244c48fc8bd123b))) (q (q (w 0x1c7c39886f49243 0x24961ca83129247 0xc3a493c5d30a79 0x1d1c3734929872a) (w 0x212a496c7031257 0x24be3fc88530afa 0x24c632386a105d1 0x145c48bc9170de1)) (q (w 0x24ce381851e8a2f 0x126a49ac6e70c8e 0x1c2c3844937922e 0x1a8249dc6c71273) (w 0xc7c0b0493d9222 0x24a4415431f899e 0x24fe39e86e8899f 0x24a24a0c4fd095d))))) (q (q (q (q (w 0x229c131494385a6 0x25160f681ff040e 0x4424a3c23100b5 0x237c35f41118cda) (w 0x25260ff82628cdb 0x98a4a5c1c302a5 0x70c0d1494d857a 0x254616582e8929f)) (q (w 0x254e38d87510e51 0x1b82340c64d0d01 0x944208869b0dfe 0x255e116831092ab) (w 0xbe24acc2d705e5 0x191434e495b83fe 0x8b4189469d84a2 0x23de28688f692bb))) (q (q (w 0x257e3d480f71031 0x252a4b0c2d305e5 0x9d413149638202 0x259e3a386a092cb) (w 0x21ce3f788730035 0x25a6376870b0d4d 0x25ae38a87310dd5 0x25be29e896d8922)) (q (w 0x98a4b8c2270625 0x24d424a4973871a 0x25de38586ec92eb 0xc3a4bcc9690921) (w 0x7bc124497b8706 0x13f4259497d83da 0x1c6e3a8871a92ff 0x1a6c12849818e1e)))) (q (q (q (w 0x1f5c42e88fa9307 0x1f4c47d4985823e 0xc443e2498790b2 0xe8a4c4c1ef03e2) (w 0x1aac181498b8cda 0x24643a4498d8ca2 0xd2430182e71233 0x1cf43a4498f81b2)) (q (w 0x264e48c86029323 0x21f24cac5930c0d 0xa6c1d849978a86 0x3bc00d49998546) (w 0x189c422499b81ea 0x164c2a1878e933b 0x24443a2499f8b22 0x268630383a31223))) (q (q (w 0x268e3b382b50751 0x1ffa4d2c0f502b9 0x10dc2d449a7845e 0x26ae4c982e49353) (w 0x18724d6c5d705cd 0x1b4a4d7c2ff06e6 0x26ce38289b18e7a 0x26de28e89b5881a)) (q (w 0x18e2357c73d0d5d 0xa042d449b98e76 0x9324ddc5410a8a 0x26f62d4827b0502) (w 0x98a0b4c1690329 0x1b7a0cac35506ca 0xd5620880071372 0x6a40d581c51209)))))) (q (q (q (q (q (w 0x239428a4365861e 0x24162ef861c91cb 0xb6c2f38611061d 0x191c3a286029373) (w 0x27064718602937f 0x252417a49c38a3e 0x271616582e49293 0xbd24e3c5cd0a75)) (q (w 0x1d1c36849c985a6 0x273620389cb8dce 0x125c4e7c4c10bd5 0x12324e8c55d0a22) (w 0x13624e9c51f125a 0x150a4eac16709be 0xb2c17f49d78b3e 0xd5c1b4826293b3))) (q (q (w 0x190e322864293b7 0x1b6a322c2d70191 0x196620886590e7e 0x9342a2827b1351) (w 0x179a4d4c2070a86 0x128c4eec2dd0bf6 0x8242f589df8036 0x168c21b82630a8a)) (q (w 0x1640f783bf137a 0x17ac4ef826293c3 0x150c4efc2030412 0x1640f783bf13c2) (w 0x15d43c749e38f2a 0x267c2ff49e593c6 0x1b9c3a2848d0b9e 0x8f420486d10c8e)))) (q (q (q (w 0x1e641ee89e500ba 0x277c2a249e58f12 0x277e1e283cb0f1e 0x1640f783bf13ca) (w 0x277a4f2c7890f2a 0x1e5402c81ef077e 0x8f44f1878e93bf 0x173c2ff899f0b26)) (q (w 0x191c3738745091a 0xf744ef84070da2 0xbfa4cfc7890f32 0x14e24efc48d0bae) (w 0x1b9c388848d0ba6 0x278e36887118c8e 0x8ac23489e5133d 0x267e3c585610aba))) (q (q (w 0xbcc1c5827d04c5 0xe2e16988c705ea 0x179a4f2c0f30035 0xf142a049e785b2) (w 0x267c3be49e9891a 0x1bda4cfc9d10c3e 0x27b635989eb8e16 0x6c4acc0f312b1)) (q (w 0xb6413149ef9192 0x27ce25385ea93e3 0x147a4fac0e5091d 0x24ec1d149f791c6) (w 0x24dc28c49f98a32 0x27ee1e5884a926f 0xfd24fec92d0a31 0x164c41b49ff877e))))) (q (q (q (q (w 0x280e23d849a9403 0xb9c49ec93d0745 0x281e234851e940b 0xcfc4254a09837e) (w 0x16442c98541103e 0x1462505c5ff0c06 0x269c4184a0d9382 0x283e22883f4934f)) (q (w 0xc0a508c5fb04c5 0x16643004a1393da 0x285e38586d6942b 0x125233dc64f0cf5) (w 0xf2c2464a198796 0x287606d87a09437 0x125450fc93f0e91 0x15142c883c50bfe))) (q (q (w 0x173c2474a218a86 0x1d243768a238c06 0x1a8c35386490c9a 0x18ec31c8006944b) (w 0x1924374848e944f 0x180c17387490bae 0x272c2044a29944a 0x6f428f4a2b892a)) (q (w 0x28be0b281a4945b 0x277a518c5110981 0x194432486ab0dd2 0x207a4efc7430e92) (w 0xcfc5144a338796 0xf2c41b4a3581c2 0x10a621485fe946f 0x7bc11989f1061d)))) (q (q (q (w 0x8bc1e588049473 0xe41ed4a3b946e 0x163c1948262947b 0x85416985e7118e) (w 0x28fe0658494842b 0x1d72520c2d305e1 0x193c35a4a4388d6 0x147c4d984088d6b)) (q (w 0x291e16b801a948b 0x64a524c22b04c5 0x3844a84a4b82ca 0x175c09c830292a3) (w 0x193c3544a4d8812 0x293e36884068d53 0xf62528c20d1481 0x150c2a2802f086e))) (q (q (w 0x16a2529c2071352 0x29564e4823704a6 0x291252bc9b30a3d 0x6fc3ad846900ce) (w 0xa9414d80ab0ff2 0x179c2fd862704c6 0xb5c20c842d0872 0x6c1ec8079090e)) (q (w 0xf1401c8207041a 0xf741df85410a86 0x28b2522c05903de 0x2ac504876108d2) (w 0x10fc21882a50536 0x189c2fd85a904c6 0x191c381858903de 0x179c2f685ff0e8a))))))) (q (q (q (q (q (q (w 0x6c03c848705ae 0x7bc1df820d0422 0x1e62c885fd00b2 0x10dc1ec803714a9) (w 0x162452980790a8a 0x1640f783bf148a 0x289417340798bfa 0x384516c5d10157)) (q (w 0x1fd451aca35067e 0x29563138a458ff2 0xf14515805d13c1 0x27861ee85430a8a) (w 0x6c131848713b9 0x2784515c2090406 0x1640f783bf08d2 0x17f40708a3510a2))) (q (q (w 0xf142e78a0a93c3 0x1d143738975091e 0x296628f87030c8e 0x98c00d832f02d1) (w 0x82421d843f0c0e 0x15144dd85910502 0x12320b4c5fd0a82 0x1e840b483c5149a)) (q (w 0x1b4c52c80cb01b6 0x192435586e70e8a 0x1c0c38286510c8e 0x6fc234851f0e02) (w 0x278441288131022 0x295402c81ef077e 0x8ac31383dd0436 0x157403c8a55045e)))) (q (q (q (w 0x101a03cc99f0ac2 0x192c36a857508d2 0x212c4fd84950dd6 0x38451a864b8c4e) (w 0x278603c899f07ba 0x18ec34bc69704a1 0x1c17f863906ee 0xed410d80611476)) (q (w 0xf2c45287dd079a 0x180c1388335028e 0x173c2eb847f0bfe 0x1b9c3a28675091e) (w 0x194432386490d56 0x147c38087030e0a 0x18e60df846912ea 0x17fc2e885ed135d))) (q (q (w 0x194432486ab0e92 0x123a31dc6e50dd2 0x173429c4649943e 0xf7431c864a935f) (w 0x192e36f84108c73 0x267a36fc34f04c5 0x1b4231cc0790c72 0xf2c20385ff11c2)) (q (w 0x1ebc2ba84690b26 0xd8c1a982629477 0xbcc1028a4686a7 0xd4c3d24a4785f2) (w 0x24443034a4d90a2 0xdcc2c989a09223 0x181a4d0c8a70c3a 0xf2c1b9859313be))))) (q (q (q (q (w 0xd4c3d787a30c3a 0x26860df832f1342 0x163c2ef83251291 0x26843138a4c9293) (w 0x17ac2538a471292 0x7bc1df822f0456 0x158c2ae80590436 0x12ac25182149343)) (q (w 0x8dc4e485eb04fa 0x1fe210ac05903de 0x36c1ee8a3b06b6 0x12342e7860293bf) (w 0x28ee32386e70e8a 0x281a4f9c9f30c39 0x29663238a558e06 0x180c4ef8745037e))) (q (q (w 0x85415189f30bda 0x1cba10ac0cb065e 0x277e383872f8e62 0x18724f9c51f0b96) (w 0xa8c30e4a5b89da 0xbdc52ec2370bbe 0x234428681f51392 0x297e0f781bf1096)) (q (w 0x298628f89b3080d 0x11a41e58a638aea 0x189c52f880514cb 0x1641ee89a1042a) (w 0x32c2b085630aba 0x11a4531421581b6 0x28cc3138813037e 0x278431c8215103e)))) (q (q (q (w 0x1e64cf83dd00f2 0x8561e58575080d 0x6fc532861f1155 0x26f231cc3dd1226) (w 0x151421b83d9005e 0x277413149a18a86 0x268410482030036 0x8ac251c5eb0946)) (q (w 0x7bc1df88bb101e 0x187c2b0855d00b2 0x11a44ba46398c72 0x1a843a3867293bb) (w 0x297e46986d093c3 0x1b242e5864f0e69 0x298e01a82f28c9f 0x18e2533c27d05e5))) (q (q (w 0xba203cc99f00f2 0x1cc436a463981c2 0x2872534c6770dab 0x31416f4a1d81c2) (w 0x29ae03f8196818b 0x147a536c1650659 0x29c60a38a6f918a 0x1242539c5a10a85)) (q (w 0x6cc3d24a75878a 0x24ac3394a77837e 0x18d4319800694f3 0x18d60b181a48c67) (w 0x2904179803513c9 0x179a4f2c2d306a6 0x236c34f4a7b8186 0x284e509849e94fb)))))) (q (q (q (q (q (w 0x2f44dc4a7f8596 0xbcc01a801b0182 0x28424dcc2d31482 0x17b452d458f8b1e) (w 0x1d1438486030a32 0x1b0436386470c9a 0xf145054a118752 0x296e23d89369417)) (q (w 0x1b9c3a28a0b0919 0x123c53c81409417 0x2a0e53c848e9503 0x2a160f281e90c71) (w 0x2a1e2fc85070c39 0x1e42ae8511139d 0x7bc11989e480f3 0x2a261e2848c93cb))) (q (q (w 0x222c2c885cf13d1 0x1b9c4ca86070c06 0x1bc424f49e98e8a 0x2a2e24786e50ca2) (w 0x19d2546c22b0ff1 0x2a3e36186758e7a 0xb641964a918282 0x2a5623d8a809527)) (q (w 0x51c24a84030a3d 0x2a5e03281468807 0x2a6624f85d70605 0x2a6254dc5d7093d) (w 0x512355c6ab0de2 0x281a54cc3a9151e 0x1936363864d0e12 0x147c28c84451185)))) (q (q (q (w 0x42c35586510e02 0x230e2f689c28ca3 0x21e4253861d08d2 0x1a6c32086e10ca2) (w 0xac41b9837504a2 0x19341d483a30566 0x1ffc11788310bd6 0x157410d83dd068a)) (q (w 0x220442b87d10ac6 0x6fc30f8079110e 0xd4c4f74641933e 0x1ffc328c1ef0456) (w 0x1641df86410f52 0x1ffa320c0791106 0x19044ce469b8456 0xe5430e464180f2))) (q (q (w 0x2a7606e814693df 0x1640f783bf0945 0x262c4ec44a39106 0x143430e83731317) (w 0x180254fc1bf0bda 0x6fc19f8a9f13ee 0x21f42c98879133a 0x8ac41884690946)) (q (w 0x274443c87ff045e 0x157410d88871032 0x1e44cf85610ac6 0x64203cc6410c3e) (w 0x11541fa44a382c6 0xb9c2e886028c83 0x191c3508745133f 0x262a350c7030c8f))))) (q (q (q (q (w 0x145c250498b867e 0x29a6534814493a3 0x8bc54fc61f101d 0x2a8e1c7861c9543) (w 0x267a552c58f04c6 0x147a4cfc74d0d4e 0x187c414493b9276 0x22ac0dc8a64954f)) (q (w 0x203c3288a530f72 0x1641df83dd1226 0x187c44385610aba 0x12ec1fa841f154e) (w 0x157402c83bf0bd6 0x11a44e84aa980f2 0x2ab625d85ea9557 0x2a2557c0790aba))) (q (q (w 0x12242f34ab180e2 0x29c21984749567 0x18445594ab5815e 0x6a40b280c502c6) (w 0x11545098101129e 0xfd423d841d08a2 0xf740f7821b110e 0xb2c1708059077e)) (q (w 0x2a8441f856100f2 0x187c55788951552 0x27d2550c0790386 0x11a449ac47b126a) (w 0x6e45578895110e 0x2aa44898aa10f72 0x11440d44aa18c3e 0x2ace0d6815c9553)))) (q (q (q (w 0x2ae1a480e50155 0x123a55bc05d0819 0x24f41724ab98196 0x2aee51282ea927b) (w 0x180255ec5930bfd 0x145255fc599068e 0x245437d4ac1922e 0x2ac248ac4f50822)) (q (w 0x26ec1ec8ac380fe 0x104c22584551116 0x1da423483f5042a 0x6b40dc81c10f56) (w 0x1d1c3688703140e 0x2244423833f13d2 0x17f402c83bf07ba 0x2b16191836a93d3))) (q (q (w 0x2b40cb818f04ee 0x54c16e8a7a958f 0xa6c05282630b1e 0xe3430e40a583de) (w 0x7bc12d85fb046e 0xe341b584a2871b 0x20c05280af00ee 0x266c561801b158e)) (q (w 0x189c17085fd03de 0x128e03b879e814b 0x2a414d82791549 0x29413cc4a3015e) (w 0x128e0dc81ad03de 0x6a551c5fb1545 0x54c0b18aa580ea 0x284c08081a3158f)))))))) (q (q (q (q (q (q (q (w 0xe5411b875f0596 0x266c1ee821b0546 0x2b260f783bf00b2 0x40408e8a7f0ebd) (w 0x128c3aa8ac90352 0x1144225845509ce 0xfd420f8413083a 0x1641df83dd0436)) (q (w 0x27a423d85fd0a22 0x7040dc81ad0c4e 0x28615280a08947 0x29fe376870b133d) (w 0x23ec564c1630345 0x112c22a8ac30036 0x158c2514acb88a2 0x2a842ae856100f2))) (q (q (w 0x2b2e1df8aca8947 0x11ec4fa80e514fd 0xefc0524a7f867e 0x112c228841f00b2) (w 0x72c53f827908aa 0x1144225845509ce 0xfd420f8413083a 0x158c02c83bf03de)) (q (w 0x189c4f485fd0a22 0x2a842ae856100f2 0x1db415a83a4814b 0xf1430e854106e6) (w 0x180c24685910bda 0x1b1c3a686e70c0e 0x1c24381870b0e8e 0x9e62348a650a3e)))) (q (q (q (w 0x1c2438586c70751 0xf7413c4a7f8a3e 0xcfc2b185610aba 0xefc1fa84511542) (w 0x11ec25180a500b2 0x1e4550862713d2 0x27ea052c55d0ac2 0x1b9c24683c502d2)) (q (w 0x1c2c3a3899b0e9a 0x24d438487030f4a 0x5a6428847b0a3e 0x5a213cc3490f49) (w 0xa8c1ca823708d2 0x157402c83bf03de 0x5a655080790ac2 0x18742f68a591415))) (q (q (w 0x158c2b0855d02d2 0x5a623d8aa105c2 0x282c3a386f3093d 0x18740d485ed0202) (w 0x27b424f44a388f6 0x266c56349ed860e 0x5c406385e69337 0x4040d180c51336)) (q (w 0x20ac11b82cb13da 0x128c1b98611072a 0xfd420e8455151a 0x86c5518169035a) (w 0x1641df83dd03de 0x27a423d82e10ac6 0x15742b080791542 0x280a052c627014a))))) (q (q (q (q (w 0x145438087510de2 0xefc50780a482d3 0x128e4ce80a580b2 0x184602c83bf0c81) (w 0x7043d48acb0ecd 0x2842320c1ad0372 0x27a60e58767056a 0x1d4456586bf1345)) (q (w 0x40408a86ab02e2 0xdcc4f481a9034e 0xfd420e86411316 0xefc1ee81ef0436) (w 0x1844551833f00b2 0x128c05280790ac6 0x21e405289a71542 0x1641df8a0f014a))) (q (q (w 0x29603c855d155a 0x1d1c30e85ed1415 0x147c52d870309da 0x128e23d846f0382) (w 0x1906052822b0fe9 0x1d74355cacb07e9 0x6b40dc81c10f42 0x262e02c83bf03de)) (q (w 0x1641df81ef0d55 0x69c08a81708d57 0x115455189a38352 0x1aac1fa841d08a2) (w 0x1aae0e58059077e 0xe6435584a30eb9 0x128e40d83dd1032 0x1aae4a781c31335)))) (q (q (q (w 0x127c1a281010f42 0x1d4436386f1074a 0x147c38487010e16 0x29a378c2b508de) (w 0xafc03b824d04fe 0x1844378875d0396 0xdcc1ca8263046e 0x296c27684a31546)) (q (w 0xf740f786411316 0x158c2b08059077e 0x206423d8aa1104a 0x2abc40d855d00f2) (w 0x189c409427f814a 0x296052827f0947 0xdba13fc3590dbd 0x26e41c6861184fa))) (q (q (w 0x7bc4f2822f1392 0x158c2b08059077e 0x2344425438d8c4e 0x23ec17a821103ea) (w 0x70c30e81a90bbe 0x7bc131836f0546 0x2a92320caa30bfa 0x1b7e17a824d05ae)) (q (w 0x94c13e8277046e 0x19060f788f90c82 0x291c378ca5d05e5 0x158c313838d0c82) (w 0x7bc47c8aa10bfa 0xfd422a8451083e 0xefc03c855d014a 0x2662320c059155e)))))) (q (q (q (q (q (w 0xbcc1698237039a 0x1640f788f9148e 0xeac4d14751877e 0x1d441ad834f075e) (w 0x114420e8641108a 0x1e405283f508aa 0x190602c8aaf077e 0x294c3a6899510f9)) (q (w 0xe3438482370e16 0x23e42b084690a3e 0x1ea40dc832f08a2 0x2a842fe869b06a6) (w 0x2abc1df83f5083e 0x1e40f780a500b2 0x1bc21c6c6410aba 0x7bc52382f305a6))) (q (q (w 0x123423d88008d37 0x222a374c73d0dd2 0x258c24f46f191a2 0x1d1c37986f108f6) (w 0x8442f686030e8a 0x6c24485e7005a 0x1bc647c82f503ea 0x2c1ec89bb042d)) (q (w 0xdbc48282f50de2 0x94c12d82a30456 0xcbc20e856107ba 0x19041cc869b071a) (w 0xfd420f841308a2 0x1e40f788f9155e 0x15742b185fd014a 0xe3655083bf00b2)))) (q (q (q (w 0x179c51c80c30911 0x9f413183250642 0xefc0f782d31392 0x9dc36f46418ac2) (w 0x1874190826304fa 0xe3432082371292 0x107c20e84510d36 0x2abc05288f907ea)) (q (w 0x157402c83bf03de 0xdc203cc0790ac6 0xc12052c36d04ae 0x1242182c3a70cda) (w 0x150a1b6c6010b9e 0xe362a28371886e 0x14aa320c4bd0bd5 0x287c246444b8896))) (q (q (w 0x164c34dc3cb0c0e 0x1e4070887a8dbf 0x1c2654883a88de3 0x1d161a281b10751) (w 0x40435580ab0f59 0x7bc10d82cb1426 0x18ec24646ab88f6 0x294c44b85930796)) (q (w 0x21ec23d86ab103a 0x15842ae83dd0436 0x187c450889d0ac6 0x1144401822f106a) (w 0x189444483f508aa 0x273c02c83bf00f2 0x12521fac6250aba 0x129c2c983cb0c76))))) (q (q (q (q (w 0x1eb42f5889701b6 0x86c3288a5310f6 0x15842ae8059077e 0x187c450889d0ac6) (w 0xfd4401822f106a 0xdb22b1c0790c4a 0x26821b6c5930796 0x21ec1b688971456)) (q (w 0x189430f88a1113a 0x1bb402c83bf03de 0x1a9c39e870b0e92 0xb2c37882e70d46) (w 0x15742b1881d067e 0x212430f88a10ac2 0x8bc41a822b0c4e 0x1e431283f51006))) (q (q (w 0xdb4556878c86db 0x189403c855d07ea 0xfd608e830e86db 0x39447a8a1f0c05) (w 0x174c2a7455d8692 0x23d22b1c49f0ac3 0x11b4206463b81b6 0x1a8e29885688ca3)) (q (w 0x272c20746ab8aee 0x1bc64c887128ddb 0x3ec520832106dd 0x298c5204751806a) (w 0x243c24748f985a6 0x1c2c39048fb9196 0xd441af826292c7 0x4fe541813e86a3)))) (q (q (q (w 0x127a1afc6490c05 0x1b5a324c5551246 0x258e2a986d792c6 0x1c724c5c101099d) (w 0x16418847478e8e 0x174c2a9499180ae 0x237646e840a932b 0x1cb24ccc5310acd)) (q (w 0xf8c545472d8e7a 0x260429d499b88f6 0x1c2c39085529343 0x127c4f686f70baa) (w 0x124c50f86048def 0x1c4e39e87128e43 0x1c7a39ec96b0a71 0x1d1c373471f8e62))) (q (q (w 0x11ec51984908dcf 0x268e09289888e8f 0x12324d3c5930c01 0x1cc438a49b9921e) (w 0x56c01581568e2b 0x27a62bb85ea93cb 0xbd417983210c21 0x282e07b82f88c23)) (q (w 0x15a2369c72d0da5 0x127a396c21b07ba 0x11ec4464995932a 0xa744b24a0f90fe) (w 0x2846026856892cb 0x103a515c5e305e1 0x178c17a4a4788da 0x190e321800694a7))))))) (q (q (q (q (q (q (w 0x25ca52cc0970351 0x96c1b749738726 0x297610882f494b7 0xc42531c2a70619) (w 0x2a0e16988c70546 0xbd2545c52f0aa1 0x1b2c3644a6794ce 0xc4c15281a88d93)) (q (w 0x11b42e542a58722 0x2a464b988c6951b 0x2a861f1852f0aa5 0x19221c5ca830715) (w 0x3042f3464987c6 0x4400480fc954b 0x2b1e02a830c955f 0x23ea4d1c2fb1345))) (q (q (w 0x24441d248fb88f6 0x4744944acb8b26 0x22aa567c2d3159b 0x115c4744ad18796) (w 0x28602880a091d3 0x16e216fc1f105bd 0xefc1f945b98b16 0xfde1df83f687e7)) (q (w 0x1222299c3c30a65 0xef41ec44898782 0xf6e1de83da87b3 0x8ea11bc1ef046d) (w 0x7bc11c423b83de 0xfe61df83f88473 0x16a22d3c5890b4d 0x7b410b45a98b12)))) (q (q (q (w 0x84e0f68212842f 0x28f210cc1ed0431 0xcac0624a3d877a 0xcae0f68964818b) (w 0x892111c1e70445 0xed41ea422583ce 0x7ee0f281fa87ab 0x7f22d8c5830b61)) (q (w 0x1f2452641fd83ca 0x29360ea8ac292cb 0x26f2550c5711541 0x42c4c549bd8b12) (w 0x116614f84589317 0x1a473c1e511cd 0x18dc003463f8c7e 0x1e31e80068c6f))) (q (q (w 0x94205dc6610175 0x1a54128463d8d26 0x94634c82508cc3 0x1042349c6db0821) (w 0x1b8420846958dba 0x104637184108d33 0x197a2ecc7390bb1 0x1c2c33c465f8e62)) (q (w 0x1a0e36586828cf3 0x18f205dc6cb0175 0x1cfc349463d8e7e 0x18de3a086368d27) (w 0x1a52330c7410cc1 0x1cec32b46958e82 0x199639d86648caf 0x1a32343c73b0d0d))))) (q (q (q (q (w 0x1cec366468d8e76 0x1e39280068d97 0x19a2128c72504a1 0x1bfc37e46698dfe) (w 0x18fe37f863e8d9b 0x1a4234cc6ff0d31 0x1af433546918d7a 0x1af6437801a8cd7)) (q (w 0x6a20dc41b0035 0xef400d43c18782 0x1b6e3e6801a877b 0x6a36ec86d0035) (w 0xefc00d43b38766 0xf0e1e1801a877f 0x6a20ac4150035 0x1ff400d44218842))) (q (q (w 0x1b8e432801a8dc3 0x6a37ec8590035 0x21dc00d46ff9086 0x1c9642e801a8e17) (w 0x6a398c82f0035 0x1e1c00d473990d2 0x1cfe430801a8e77 0x6a3a0c8170035)) (q (w 0x64211401b8eca 0x3e00784228033 0x1af200ac0150845 0x7cc29944238fd6) (w 0x3160f880c48a67 0x1b7235ec1e30db5 0x1f3c1d946db8fd2 0xf0e0f983c28767)))) (q (q (q (w 0x1b8a36ec7bd0dc1 0x1f4c37e46e18fbe 0x1bf63e486fe8dc7 0x1c9237fc7f30e15) (w 0x1f14398470b8fae 0x1cc63f187388e4b 0x1cfa39cc77b0e75 0x1f043a0473b8fb6)) (q (w 0x6e3ac801a8e7f 0x26a23a0ca390625 0x45c37e47598afa 0x16442a347658242) (w 0x299c01682168f0f 0x64439421785ea 0x1f1645b800f002a 0x1f3609081170779))) (q (q (w 0x1fae090811710e5 0xc323fec22f0ad1 0xdbc17946118c22 0x17ee2ef85fb14ce) (w 0x205e10382d705e9 0x2a32417c973061d 0x2082421c2b50b26 0xf94513485987c6)) (q (w 0x217624e84a10906 0x2186169820505e9 0x219619f83450f41 0xd52434c03505e1) (w 0x12521aac47f08fa 0x36c4ba486d81b6 0x21de53c849490df 0x103a4d4c0db028e)))))) (q (q (q (q (q (w 0x7d429e4a3994ae 0x123406585d305f2 0x24ac4698a57892a 0x28a65168a28951b) (w 0xb0616082bb04c5 0x1042516c103144d 0x1b8a233c46108ce 0xb545364ac381e6)) (q (w 0x141424289d495a7 0x4a406445f58bea 0x3cc0b182d7090e 0x2b56168830093ab) (w 0x140c3e24ad78206 0x2b6e04981a895b3 0x23a333c0070ccd 0x1b4c207408f8872))) (q (q (w 0x2b662858ad88da7 0x1bf256ec0cd0c7d 0x2b7e00780150032 0x2b6a570c07f0161) (w 0x20c0534adb825e 0x11242e14ae38126 0x28b60838a2c95cb 0x21d4573c5930a71)) (q (w 0x2ba61da83bb10c6 0x1aea575c3850761 0xde618c837904a2 0x147a576c5870bfd) (w 0x17c430145c18b82 0x21ca19cc33915df 0x1232578c129025e 0x154a579c3b9076a)))) (q (q (q (w 0x16045764af58baa 0x2bde134860695db 0x17fa57cc33515dd 0x199c0764afb935e) (w 0x11e023855281db 0x199e148828d1515 0x2a2e22384490a9d 0xc02023c045008d)) (q (w 0x14bc29c4afd8baa 0x26be4d7860095ff 0xef2076c0b501d9 0x11ac2074b018072) (w 0x34405c848e9607 0x6400a86e08173 0x9ac57b4b05801e 0x2c060f68b0095ef))) (q (q (w 0x187256fc85115bd 0x543854b078bda 0x2c264488019001e 0x26ce28e89b3081d) (w 0x147a35dc6bb06f5 0x11f424649b5936a 0x19d436183a29617 0x2a3e5478146961b)) (q (w 0x2c3e27284df0f89 0x2c4633b86d5081d 0x1c8a589c6f10a71 0x142c56f4b158d6a) (w 0x4c44944b178a0a 0x2c6e2c985ca9633 0x2c760f881ed05e1 0x3f258fc5df05e9))))) (q (q (q (q (w 0xcbc51d41898312 0x164c3884a8d951a 0x2c8e46985389643 0x1e763ce835b1639) (w 0x2c9635f88df0601 0xea2593c5ef0bfd 0x24461a185991222 0x15a42b282a7046d)) (q (w 0x14ce2c68532846f 0x2ca628c892d091d 0xf02434c86905e5 0xb4c58c4b2b890e) (w 0x2cb604980a69633 0x512581c0671605 0x36c2474b2f80c2 0x2cce1ff81449663))) (q (q (w 0x14e2333c667074d 0x215a59ac3c90b36 0x143430e4b3795e6 0xed42034b3986e6) (w 0x87c17f4b3b876e 0x8841814b3d86ee 0x1a5c31f8a2d167f 0x1fc37e4b419306)) (q (w 0x2d0e05780b10126 0x7ea5a2c2270619 0x16ac2a84b4784de 0x17b45a4c5cd0c3a) (w 0xdb42b34b4b8c06 0x18025a6c56506db 0x114c1fb4b4f867e 0x11a428a4b518ab2)))) (q (q (q (w 0x13ac20b84e896a7 0x2d5607b82f289d7 0x1b725abc8e1134d 0x179a5acc1150236) (w 0x1b4c4214b5b8912 0x174c39046d388da 0x25dc24947218b9a 0x14e42e7896c96bb)) (q (w 0x11da390c7210c0a 0x12c508496d80e2 0x1c0446d849c9423 0x2d862e7849c96bf) (w 0xcfc2c98b130c0d 0x2d7e5af851896c7 0x5725b2c5cf1419 0x236c4654b6780e2))) (q (q (w 0xad423789f296d3 0x12bc22883f696d7 0x2db624384518962 0x1ac0e5811b02b5) (w 0x16b41f0854e96df 0x277e4ef851e96e3 0x1bc43034b738b92 0x2dde529854496eb)) (q (w 0x18724fbc9f70c0d 0x22fa5bcc5df11d2 0x24d25bdc3cb1372 0x1e42b34b7d8372) (w 0x14c42a14b7f8aca 0x173420085529703 0x1c7c38086030a2a 0x1bd446d88e11476))))))))) (q (q (q (q (q (q (q (q (w 0xf8c23d88bf0de6 0x3d403881528803 0x15dc29885409707 0x25c14d80a6970b) (w 0x298e1558a62970f 0x2e26093812d0db9 0x231a5c5c2350d55 0x21b2563c2d3158e)) (q (w 0x14c45bf4b8d8796 0x248c2a94b8f8aee 0x25be1e5896e9723 0x158a5c9c52f0ae2) (w 0x19c22b1c8db0e36 0xd8c5284b6996d2 0x2e5607d8a5c94a3 0x2e5e297856f0a75))) (q (q (w 0x2e66277848116bd 0x238e50388e30c0d 0x2bdc1d44b9b8b2e 0x13242474af78686) (w 0x79c0f482fe8993 0x2e7e085849e973b 0xb9a5d0c5310bcd 0x6cc4d44ba38596)) (q (w 0x6cc43b81409353 0x189442f487781b6 0x59c3d38877174b 0x12bc42b8101076a) (w 0x269243bc4d709aa 0x6cc28f49a580ea 0x17ac2bd83f6974f 0x135c20e84bb095a)))) (q (q (q (w 0x1e125d4c7fb09aa 0x2bca43bcba910ee 0x189c4208a09125a 0x2ea45d6c7851757) (w 0x21dc42b84b710be 0x2ea64958af290ef 0xedc1dc8b9f0de6 0x5025d8c85b175f)) (q (w 0x2ec442b4bb3837e 0x1e9c0dc8a069763 0x1c0c31381671082 0x21d25dacaf31256) (w 0x2ed442b4bb78c3e 0x21945ae899e9773 0x18bc315884110ea 0xed41dc8bb910be))) (q (q (w 0x3e407a8857102a 0x21dc5d887850196 0x25b40ae462b905a 0x217a4b6c1cf0a56) (w 0x18ac4b68b5d976a 0x134c26a8417083a 0x21dc5d8878510ae 0x12f45ae44d5905a)) (q (w 0x21dc5d8878510ae 0x5bc1d9462b905a 0x2e7a0b7c62b09aa 0xb9a26ac3b9076e) (w 0x5bc438462b92d2 0x27e04f81a882df 0x112a43bc20705f1 0xedc24f444b89f2))))) (q (q (q (q (w 0x39417344f98772 0x2d760e6815692db 0x7f204fc4ff013d 0x1fc3b14bb18d0e) (w 0x1d8e0d681c1032e 0x1c625dac61f10e1 0x24b44364bb98d52 0x2eee0d6819690db)) (q (w 0x2ef60e5807702a5 0x189c50381bf1081 0x2f0625d8bac977f 0x12ec5dfcbbf0f09) (w 0x215c5d688709787 0x2c941d14bad90be 0x2eb608f8bac964b 0x15cc37586d51675))) (q (q (w 0xfb44338af308d2 0x2f145e084b2978b 0x217c4388bad0a12 0x281a5d6c85b10ae) (w 0x12ec3c28bc58366 0x31c0b184af0f4e 0x2ba41eb8440978f 0x16442de807b08b6)) (q (w 0x6e430381770a3e 0x13a43138841068a 0x1bbc341815f0f4e 0x24ac38186eb0e2a) (w 0x217c57989770e9a 0x218a03dc85710ea 0x1d8a0bbc3b7042a 0x168c01a821106d6)))) (q (q (q (w 0x15042a288410876 0xf5c25785e10c4e 0x13a649587031786 0x5dc274856d1675) (w 0x1bac36a84690a3e 0x594579892b0e06 0x3c42b885f00f6 0x1c0c4358bc70766)) (q (w 0x215c42f8af31256 0x1ec08f8bbe80f7 0x2bcc495870310b6 0x216c286885710be) (w 0x2ed4438816f175a 0x5de2448ba080f7 0x1d6430780bf018a 0x1742988b8f02a6))) (q (q (w 0x102443187fb035a 0x219c23485750a3e 0x5bc1da886b0ae6 0x1c0c37586d5092e) (w 0xedc27c81011256 0x236c26a878510e2 0x2ed442f8af30dca 0x1ee416807b10ae)) (q (w 0x2cea0b7c5ab0a9d 0x1b5403d83b388d2 0x217c42b8af30dd6 0x13a62bd87fa80f7) (w 0x1ec3b1c62510e1 0x2eb62be87fa80f7 0x15c2574bb595d2 0x25dc59b4bbf895a)))))) (q (q (q (q (q (w 0x1fec2be8ae90e2e 0xfbc2594bc38ada 0x2f0a5e3c12f07df 0x2eac42f4bc38c3e) (w 0x2eae2f584b710ae 0x2f0c5d58aad0f09 0x2f0e11885689757 0x14e446ac8d50b85)) (q (w 0x13a627485ea9793 0x217c25e8baf0f09 0x101c52f8ae8975f 0xed41db88630aea) (w 0x135e26b848895d3 0x2ba45c7860f1742 0x314008861f08d2 0x2f2e03d8bab05c2))) (q (q (w 0x218c3fd82311215 0x101c204857500ba 0x242e4958b368813 0xedc24d8bcd8de6) (w 0xedc2044bcf8772 0x242c3684409876a 0x205423484091217 0x13a403d85e91796)) (q (w 0x2ebc42b4409974a 0x1fec037890689d3 0x135427c87850202 0x217c59b86e511b6) (w 0x2eac03d885b09d2 0x242c203407b905a 0xed41db857308d2 0x1ee204886700f6)))) (q (q (q (w 0x54a204c37f0761 0x1ec43844d58236 0xfbe09183ee80f7 0x1512274c2870b51) (w 0xd0c50a482d8a62 0x138c0e4852a9217 0xad423685c8942b 0x2eae14285a8966f)) (q (w 0xb925d7c57b0bd5 0x18545c74bcb867e 0x15cc0d68867034a 0x1b5438184070a3e) (w 0x2bcc57486eb1256 0x187c03d83b5076e 0x217c2348bcf09da 0x234c5da407b8ec6))) (q (q (w 0x2ba62b68b3b0da2 0x13e4080807b10ad 0x2f0442b407b979a 0x1d8c42f8ae90bd6) (w 0x11a42fe807b10b6 0xbe203dc76310be 0x275c1ec8609006e 0x13e610385450a86)) (q (w 0x1bca03dc07b176d 0x7d42a447639646 0x2bce0dc83a295d3 0x21c2591c3f70959) (w 0x1414257407b80f6 0x12142574b3b890a 0x2ede1178248976b 0x2eb65d685eb10e1))))) (q (q (q (q (w 0x21c25e0c5790ff5 0x47403d4bad975a 0x1f3c4b98740979b 0x15123a0c07b10d6) (w 0x14c45e687410406 0x154a3a0cbc10ff6 0x1b3c38d89250436 0x12f442f85730766)) (q (w 0x2f343a0886710e2 0x1ec1dd83b7175a 0x1b444958a1a8777 0x218c1dc85750766) (w 0x218e1ca830c8e83 0x2e941dd874110ad 0x8bc18843bb90e2 0x2eb60e781568e83))) (q (q (w 0x215c1d98ba90da1 0x15b42f543b3974a 0x2edc3fd4ba58766 0xf6c51e802f1753) (w 0x219c2b683bb00f6 0x2ea21edc3b30ae6 0x15b403d802f0072 0xb641558262947b)) (q (w 0x8bc10183110626 0x1fec03d886b0f9e 0x1f341ec84370a86 0xf6c5c78531147a) (w 0x12f442f857310ce 0x1f3c1d9856d174a 0xece43883bb00f6 0xeee10380f105e9)))) (q (q (q (w 0xcb20b5c16b0191 0x81c4e4416d82da 0xf6e19f83a2865b 0xc0a3e6c0e111d9) (w 0xe3c569486b91e2 0x3c407c86e291e3 0x12bc1f88b2a947b 0x24c4a34ad38966)) (q (w 0xbc2595c3f1128f 0x25325d2c20705aa 0xa54111494d856e 0x1ff2111c54f0aa6) (w 0x15cc5b84ba98a62 0x354073864296e3 0x5400c87389783 0x5c25e6c795001e))) (q (q (w 0xc841314327864e 0x2f4608e8312979f 0x2f4e01a802b0489 0x55a193c3270345) (w 0x15e45d44bd5897e 0x2ec65d886969753 0x16e25ebc26f0c0d 0xb92156c2ad08ae)) (q (w 0x23844b3834717ae 0x94c12d836a97af 0x198c5e580e886d7 0xf1c27881b90d26) (w 0x123428a851f0bde 0x1f1c23485d9091e 0x24e430f86270fe2 0x1acc35a89671256))))))) (q (q (q (q (q (q (w 0x1400081e90d5a 0x1f943e581eb03ca 0x7a45e5400188f6 0x1d43dd400583ca) (w 0x176602481150d7a 0x1a4e3f381e30715 0x1d5a3e5c1c30f35 0x147c3dd81c100ee)) (q (w 0x1af23f2c6a71272 0x2f2e0378075102e 0x1f9400287bf0f76 0x1f4423488d10fba) (w 0x32c31387c703ca 0x1eea3f2c61f0fe2 0x1419787bf10ee 0x1f7436486a90752))) (q (q (w 0x11a428f88d10e1a 0x7940a987d1035a 0x1f72002c6270f8e 0x39446887bf040e) (w 0x75412687d10f36 0x1eec0ac81530bd2 0x1415782b50eae 0x79430f87f10fca)) (q (w 0x1606586270f8e 0x143ec84bd1759 0x43e840058196 0x7a40f38303026e) (w 0x12f40e7815c8003 0x1f0c3ea80010fb2 0x1764080811d023e 0x1a4a000c0cb000a)))) (q (q (q (w 0x51c0a280cb0202 0x1a4e1a28a0c8bb3 0x23e417980bd0d79 0x2b1c1868227032a) (w 0xb4c3f381e3118e 0x2eb607c8a5c8fcb 0xbcc05e812d0d79 0x6545ecc8f905a6)) (q (w 0x2f6e0f187e70722 0x1af429983291549 0x7fc116822f04c6 0x1eec16987e703c6) (w 0xbcc47c8bdb0622 0x1f9c1c8819505e2 0x1eea552c2d303c6 0x6541788aa5040e))) (q (q (w 0xb4c3f381e30722 0x2a943f287ba954b 0x4b407d86bc8fcb 0x2f40d8879b154b) (w 0x2a9605e8aa497b7 0x32c0808b0d0281 0x2a943cd834517b6 0x2b1c1b987e50fe2)) (q (w 0x2f4e13b8bd2961b 0x1f723a8c30b0ea2 0x7945eec57d11a2 0x238e2c888e297bf) (w 0x179c3ec85330a92 0x266c3ea84a5096e 0xdbc19287e10202 0x2f7c2f5824d04ee))))) (q (q (q (q (w 0xb4c3a8830d045e 0xd145ed80cb0732 0xac01a803711f2 0x2f458686bd0fa2) (w 0x2a943cd87e50fe2 0x25cc186402b8f76 0x1eec3f381e3047e 0x19d402e85d88ea3)) (q (w 0xe8c19586c30496 0x1f9c18683730642 0x29ea2ecc32f05a6 0x8bc35e89490a66) (w 0x8142ec8055044e 0x6fc0f187bb065a 0xbcc31287510fb2 0xb4c01589c914ce))) (q (q (w 0x176623489b48057 0x9fc3a8c3811689 0xac3e387bb17b2 0x250c16987e703c6) (w 0x79c1f185528057 0x2b3c3bc47e583d6 0xf2c29e402b8056 0x2c360998956954b)) (q (w 0x1f740f581e51549 0xae01587ec97b3 0xbd24ccc2331331 0x42c1814bdb8bca) (w 0x2f8e0d6851e97c3 0x1fb2595c06d1655 0x157c25a4be58c3e 0x2f743e8455f8bce)))) (q (q (q (w 0x2f760f284bb0bd6 0x164c29d846911a9 0x1fc40f581e50fba 0x16445c048d597ca) (w 0x1cbc2a885c30fc2 0x282438087070e36 0x2354103857d08d2 0x2f743bc81eb03ce)) (q (w 0x23565f287f10f76 0xbc5eec43707b1 0x1d642a1854517cf 0x1eec3f082070a62) (w 0x15b42ba85730fba 0x23545f4cbe50fce 0x18742ee84b491ab 0x154c28683dd17d7))) (q (q (w 0xc0c3f083730202 0x1ad438d8b8f173a 0x234438687010fba 0x12ec3e887791412) (w 0x7940f481e70bd6 0x1fc401587c303d6 0x23542d58be917ca 0x18042868b0697db)) (q (w 0x2e742e583730736 0x1c5435a872b0e96 0x164c29d871911a6 0x7942be87dd08d2) (w 0x1fc401587c303d6 0x23542d58be917ca 0x18943ec87bb17da 0x2c1e31387c691ab)))))) (q (q (q (q (q (w 0x26843f248d591aa 0x15ec3ee87e10b26 0x7942b687bb0afa 0x2f943f881eb83d6) (w 0x1f424d0c8d50faa 0x1fc45cec1e511a2 0xf145bb4be997ca 0x2dde247848d0196)) (q (w 0x2f860f481e717c1 0x14c43ab80770eb1 0x1f9428f87e10382 0x1f1c5f0877908d2) (w 0x1ad438d87030c4e 0x2ddc37786e51256 0xac3e187e708f6 0x2f944d088d50faa))) (q (q (w 0x1f7410386250fb2 0x294c3ac475797d2 0x2ecc0a280cb00ba 0x2f840df86b30cf2) (w 0x1f641038be50fce 0x23543ea810b0c4a 0x1f42015c02b0f86 0x2f2a3abc7bb0eae)) (q (w 0x17ac3ac877902a2 0x1f843ee802b0a62 0x1f9c2b985750f76 0x189c3e3875717ca) (w 0x2794569402b9342 0x1af23abc1cf023e 0x11ac28f47e580ea 0x151421b89bc91ab)))) (q (q (q (w 0x73420449a18a86 0xd3e1a78ba48813 0x1fb20d7c1af028d 0x114c4ff402b8056) (w 0x54a5e5c56716ef 0x1af25f0c12100de 0x54c188807505b6 0xfe408e822f17c2)) (q (w 0x9321fccbe1092e 0x1af413180750402 0xb641168227129a 0x78c187831305b6) (w 0x28a20f1c3850fce 0x40401587bf000a 0x7a40f3833f0606 0x2c1c3e8802b0f7e))) (q (q (w 0x417440058fda 0xac3df81e503d2 0x1fb400286ad12ce 0xd240728aba800b) (w 0xac3df81e503d2 0x7940f48aba870b 0x1f0a35ec02b0f7e 0x78a3f3c005023a)) (q (w 0x1f0c3f687e717be 0x78e3dd87d1000a 0x1f2e3e883850f95 0x6940a981630fc9) (w 0x10042768395023a 0xfe45f08ba90fc2 0x1af406587bb0f96 0x12f41c287d90f36))))) (q (q (q (q (w 0xac3df833f03ce 0x1f743e881e30f8e 0x1fb400287c3173a 0x140f585ea800b) (w 0x25dc24740058fda 0x1efc070847b0d4e 0xac3df8a850056 0x163e880050ef2)) (q (w 0x2a1417480010ef1 0xac3df81e503d2 0x145f287f08003 0xae16c8a6c800b) (w 0x2f620f1c3c51709 0x7963e8856d0afa 0x12ec3ec8a090ef1 0x143ea85eb096e))) (q (q (w 0x1eec0f286a71272 0x1658386a50e2a 0x600280010fa1 0x1fb2002c07502b9) (w 0xe41ec40018002 0x7961d987848073 0x2caa0f3c43f09d1 0x15d442141e9825e)) (q (w 0xe162f985fa83d7 0x21ba1d9c01116d9 0xacc48843f98366 0x13a62ba86d28803) (w 0x13e22fdc1c51685 0xb5c1dd44f98afa 0x10d421c81928777 0x2400881888327)))) (q (q (q (w 0x406b8adc8313 0xba60fc82e88d7b 0xf2c369c6ed0919 0x1b9c55046ed88f6) (w 0x237c46d886a8dcf 0x120c082849e8ef3 0x2da40a0478587c6 0x1eee07c87648f37)) (q (w 0xd7a3dfc10b1335 0x27da1afc5d10bae 0x153a3e1c4690b26 0x1f2e29787c787c6) (w 0x9223e8c8a71609 0x3fa3eac06f045a 0x13ca07fc0110012 0x127a279c6950df6))) (q (q (w 0x165429c46fb87c6 0x12d23ecc5d30792 0x70c0b847dd890a 0xc0a3f0c1a90356) (w 0x16c2168c10d05a2 0x198c07447e5852a 0x2d9a3f3c0010c66 0x3c40ab47ed81f2)) (q (w 0x141c3e247f18232 0x79c01d48438a1e 0x21be2da856a90d7 0x1872488c60f0bcd) (w 0x8a41224a6d8b6a 0x2aee4e389a6950b 0x2b7608d81150e75 0x232a582cb75172d)))))))) (q (q (q (q (q (q (q (w 0x1f9a583c515122e 0x2cae085810d021e 0x17225a1c4fb0969 0x2f3a146c28d052a) (w 0x63c0c882a90506 0x44a154c1a5129e 0x44e18082ff008a 0x2d9e024804d0965)) (q (w 0x2da62398471001d 0x1a319c0010c65 0x431b40078002 0xd5600083548c6f) (w 0x289a321c0010c85 0x431f4a278002 0x260e00089828c7f 0x1a5a34ec0010d39))) (q (q (w 0x431e46978002 0x198600086608c7b 0x2172128c00104a1 0x44aa485d8002) (w 0x3b600080ec92ab 0x28b21bcc00106f1 0x45a04a2d8002 0x2db60008bc09683)) (q (w 0x17aa000c0011761 0x3bc4394b758afa 0x1bc116824a973b 0x15ec2be88a29763) (w 0x21e425d87889783 0x3bc07a8872979f 0x18fc347822497b3 0x2f9631f898297bf)))) (q (q (q (w 0x9125f4c68503f9 0x89c1314bed80ee 0x2fbe2ef85f70622 0x56a329c6330ca5) (w 0x1e5c3b981d500ee 0x11a42e44bf18f6e 0x2fd62778b2897e7 0x1fac439806f02b5)) (q (w 0x14bc4b747eb934a 0x3c00a873a92df 0x10425fbc89d0032 0xf7c2034bf98c86) (w 0x3643d44bfb88ba 0x17440554bfd81c2 0xa140cb455d8aba 0x7bc5244287850e))) (q (q (w 0x12ca5ffc56b1493 0x239a600cad307ee 0x300e17282e7004a 0x442107c20f0a91) (w 0xfc42b441118c6e 0x13bc3254c058462 0x89c4f84c0789e2 0x18724f8c313061e)) (q (w 0xcf44b64c0992e6 0x302e1e38bf892db 0x3036165810b0601 0x150401cc0390a85) (w 0x303e2c685890832 0x572608c04d13fd 0x2552609c15b017a 0x17543e34c158b32))))) (q (q (q (q (w 0x30661f18406982f 0x2e7a3bcc10b0ef1 0x54a60dc3030bae 0x43424e4c1d81ea) (w 0x15c02987e0983f 0x1443f04c218022 0x56a611c01100aa 0x25142a14c25824a)) (q (w 0x1624130825d114e 0x47c0a9425d8b1a 0x1d4102824884c3 0xbd407b836e8b13) (w 0x2efc591494585e2 0xfac08789949647 0x309e0df83a6932b 0x304c5b789a50845))) (q (q (w 0x3bc08a8bbc9827 0x68430b894e9853 0x46c054815302fe 0x182c318417f8126) (w 0x66c2f4818f031a 0x293403f80f5177a 0x11d4614817f0846 0x6e43ca87b51826)) (q (w 0x107c20c81ad037e 0xbfa20cc51110a2 0x107e35a871b15ea 0xfda211c11f0965) (w 0x974405405980b2 0x182e2d7895484bb 0x2d8a30bcc070a29 0x11a447f47b58796)))) (q (q (q (w 0x164c1e589e295eb 0xf8c2b988a7042a 0x2ab44488c0f08d2 0x16342c58b7f115e) (w 0x224630f88bb1106 0x224644886251139 0xf2c5048b210e05 0x2144312889d13c7)) (q (w 0x22ec44887950c4e 0x2d34457856f0c3e 0x974441858d0b16 0x209451a888284bb) (w 0x22ec313885104ba 0x97644887950c3e 0x162e111863f0d1d 0x10622c6c7150a71))) (q (q (w 0x21440e0877100ee 0x1dc652f84068833 0x17bc4aa48258a72 0x15b44f188829123) (w 0x2c8449948af84ba 0x9742b688830796 0x106444e84691176 0x227445d88af0f2a)) (q (w 0x189c42886250c3e 0x974405857d114e 0x106654783a884bb 0x1e562ff8a1f1435) (w 0x1242405c05307ed 0x33c5a048518796 0x227608181409107 0x229e29e8b470a71)))))) (q (q (q (q (q (w 0x190a457c2cd05c9 0x180245dc1050212 0xe824f1c5f1066e 0x170a52fc3430566) (w 0x1a5a547c5c904d6 0x6fc1ed4b418cae 0x10c0208c1a87b7 0x165c2e14b478216)) (q (w 0x303e07b8bd496c7 0x3072609c5cd0aa1 0x43c5134c1b80ea 0x30ae1ba8696983b) (w 0x15424cac2211329 0x19ba616c293052e 0xf62089c113000e 0x9c42e5466f805e))) (q (q (w 0x249e1e5892684e3 0x22da617c0e7144d 0x11142e4425d84ba 0xd1430144458892) (w 0x30c61e8848c916f 0x50a619c5f10c01 0x11ec248849f07fa 0x30de15a85ca986b)) (q (w 0x30e61e683df17f1 0x98a61dc2350ad1 0xc441be838103de 0x1cda61ec25d061e) (w 0x10422c2c5870b0a 0x16842a34737878e 0x22be19b88ae987f 0x12322a6c54d0b85)))) (q (q (q (w 0xf9461c4c418e6e 0x7bc1864c39878e 0x43424f4c4383e2 0x2b560868ad4988b) (w 0x98a1bfc25d06fd 0x9741c5426384ba 0x1d6612e87588717 0xd4a4edc25d13b5)) (q (w 0x9744dd435384ba 0x9fe12e827e9377 0xcaa1a8c25d06a1 0x9744b9432b84ba) (w 0x65612e819492e7 0x20ba548c25d1521 0x974007482f84ba 0xb0612e82c0801f))) (q (q (w 0x6200ac25d0029 0x9744a6401984ba 0x2da612e8b68929b 0x1022154c25d0551) (w 0x9744f8440984ba 0x302612e8c0893e3 0x29225ffc25d17fd 0x9745f74a4984ba)) (q (w 0x79405a811084bb 0x2fbe08a86fe8223 0xc4a55bcab702a5 0x111c2794c47825a) (w 0x312e1bb89829893 0x30221ffc3ff0b95 0x243c37d4c4d94c6 0x313e113827e921f))))) (q (q (q (q (w 0xaf44a6858f0055 0x71c1c48aeb056e 0x31465eb8c0295d7 0x4744f8c39513e1) (w 0x1cde5b6873698a7 0x17342658a8b09e5 0x2ef45bc81a88997 0x2f8408e83951252)) (q (w 0x2de64a683b09517 0x6436e4be186fe 0xe5c1314c55801e 0x27419381a898af) (w 0x3843c04c598236 0x286c3c74c5b9022 0x317e023822298bb 0x181a545c1c31515))) (q (q (w 0x17441724c61867e 0x31962bc882c98c7 0xb9460182670741 0x31a61a2879e98cf) (w 0x31ae3c680e11039 0x172a636cc630c05 0xf9424f4c6f873e 0x7b417a4c71821e)) (q (w 0x14bc29e4c7383e2 0x31de15681a898eb 0x21dc52986090a8d 0x17cc6264c79840e) (w 0x1ddc072877e989b 0xe5c5364a1d943a 0x70c0e787ac94db 0x31f60e1879e98f7)))) (q (q (q (w 0x31cc5338c4d0329 0x14fa626c2d312c2 0x81c632453f8b26 0x31fe1e289fb18cb) (w 0x32061f1852f1049 0x2594641c9731689 0x25963e482d306c6 0x29a624cc49093d)) (q (w 0x2ea442c4c85812e 0x4844ae4c8787ba 0x3bc07a873a92bb 0x20c0b282629913) (w 0x322e4ed81970322 0x1f862dc841d0fc1 0x81c5204c8d855a 0x32460ff8c3c991f))) (q (q (w 0x12425bcc16516f1 0x30e424d4c93939a 0x325e0738110992b 0x303a64cc4df15bd) (w 0x26c02d4c0f8386 0x8944ec4c9b8452 0x327e0b182a8993b 0x1ddc07980fb0e71)) (q (w 0x1db41dd801a9943 0x328e037807700ea 0xb92652c5a50c19 0x325a653c33b03ee) (w 0xddc4ec4ca981c2 0x31522d8c5b10fca 0xcec47347e5802a 0xdf413140298052))))))) (q (q (q (q (q (q (w 0x239e2d785c886fb 0x2b5462ac2930449 0x13c0d24cab85a2 0x5945f04cad834e) (w 0x2f841bf8cac97c3 0x32c65f08190995f 0x232659c089001d 0x6341d8843d0586)) (q (w 0x2365f0837f1962 0x31025f0c22d188d 0x1bc26a4c418c86 0x311e08a8c9e89ab) (w 0xbcc10282d70df9 0x34c6204c9f85f2 0xe041be4c4181c6 0x8a4037824486fb))) (q (q (w 0x302e1e68c0a8703 0x32c6093812d0e75 0x32d606880df0c85 0x311a65bc3b51815) (w 0xa741224cb9802e 0x15e41244cbb832a 0x24ac6184cbd8462 0x20b6103882c9863)) (q (w 0x54a643cc871465 0x32fe06580e518f6 0x7f25bcc35116f1 0xb4c308426d84da) (w 0x7b44e487c08c23 0x299c64183529983 0x21ca641c2d305e6 0x2a42661c12d024e)))) (q (q (q (w 0x248c5504cc583fe 0x2f2c2b449238df6 0x1e5a663c57b1797 0x209a664c7b701b6) (w 0x33046418ccb8c4a 0x333e4c88568999b 0x1d8e29787630df5 0x248c2608b75103d)) (q (w 0x10742dc4cd1892e 0x334e2f3861d0912 0x2082435c86b0a91 0x40410d822f19a2) (w 0x2a2c23d8929061a 0x33466668827072a 0x1c0441088590ac5 0xc2424b8a09198e))) (q (q (w 0x33562d585e30202 0x1d7415a846f16e5 0x16e4156841d06ca 0x33544928971045e) (w 0x33442ef861d0b56 0xe543bf8be1037e 0x320c413881d1516 0xd962768cc1199a)) (q (w 0xc34122827712e5 0x14cc53d8cd29517 0x30243088a63045e 0xe146268a9112e6) (w 0x125c169832d14ce 0x184627683990196 0xb6c30e88e90fc1 0x95c5de822f0bbe))))) (q (q (q (q (w 0x4745e8830f12e2 0x28741ca8c5317c2 0x330427683650c22 0x330464146118196) (w 0x22ac568853c8fc3 0x1eb406d878c94f7 0x26dc64389b297c3 0x54c3ae805d0382)) (q (w 0x26ce23481c3177a 0xd4c11383930619 0x179c06183c0989b 0xc3411785338a66) (w 0xe145488973158e 0x320c4e48a67040a 0xe6406582d3065a 0x33360658ccc990f))) (q (q (w 0x334642c8a65103d 0x2074065811d1365 0x15f466849b3999a 0x125c26085eb0af6) (w 0x26cc3bf81bf103a 0x321c4138ccd103a 0x26ce0658cc10c22 0x16cc4ff8c111979)) (q (w 0x20845c78ba90406 0x236c24688bf1466 0x1c0c38089f11256 0x20740dc8519023a) (w 0x26cc3d08a1d1996 0x125c3088c87104e 0x18460658cc108f6 0x49c1868c4f0df9)))) (q (q (q (w 0x26ce169812d12e6 0x304650d8a1f1579 0x25960b9835b12c9 0x2a4406d87650f05) (w 0x1d4413f47658f4a 0x8144b287650ea3 0xb4c4e482f314ce 0x128c41347658196)) (q (w 0x32c66086110eca 0x1d961778cba8c23 0x25961e5806709d1 0x21cc1168cc30621) (w 0xb4c64180f301f6 0x21846614a918fde 0x2d2a627c2d31252 0x25dc276871b0e9a))) (q (q (w 0x2d2e24788fb0dca 0x11ec1978195117a 0x8bc45888690fde 0xe54186821b044e) (w 0xb4c08080bd01fa 0x2b3c627892910d3 0x2a4616986111522 0x1cc2626c2d31899)) (q (w 0x1b84186822f12de 0x7d423d812d12e6 0x163a4b7c1ff05a6 0xf0418685e7044e) (w 0x7fc09689730786 0x3cc1698c4d1482 0xe546214c4f81f6 0x33145204c4f989e)))))) (q (q (q (q (q (w 0x2a0c18881ef06a6 0x313e16987e1189e 0x89c11789490a65 0xc2c5e989728a67) (w 0x299c4b9830c9293 0xbcc196853305a6 0x14ce4e4820505a6 0x299c2998973158d)) (q (w 0x2a2a299c2d31982 0x52617782d30292 0x2f40a4894901f9 0x29040ff89728293) (w 0x526169830d0292 0x1962545c99b0e61 0x9cc24f807d07be 0x180c303842b0bde))) (q (q (w 0x1a0c46d874d02f6 0x1bbc372897700ce 0x1ec40d8848f027e 0x4fe23d88670f22) (w 0x4fa32cc6250981 0x4fe197847b1696 0x3e409f899b1165 0x4040ca8a8b003a)) (q (w 0x8bc113821b017a 0x184429981490616 0x23e4545413f989e 0x4040a4822f027e) (w 0x18446278533017a 0x2409080fc827f 0x187c1b74149817a 0x4fc12a825f163a)))) (q (q (q (w 0x2a441cc85330292 0xdf209fc943189e 0x323c4b7430b83fe 0x3ec0798c4d1482) (w 0x1e763ce87c88a67 0x8b4520830b0df9 0x231c541831106a6 0x3cc07d879d0a66)) (q (w 0xb4c30881730fc2 0xb4c3a8430b827e 0x1d464b087ef0a67 0x52443980f910d1) (w 0x1d464298751017a 0xd6413f837d12e1 0x1e746488a408f3b 0x1fbc42987510f3b))) (q (q (w 0x8144d9475185a6 0xb4c4e482f314ce 0x8bc4cd884c8fc3 0x3f447c8949061a) (w 0xb4c3f087bb017a 0xdf45a247bb8202 0xb4c1798a6704fe 0x17ac2bd8a8a86fb)) (q (w 0x14cc47c80fd0296 0x1eec1be80bd0292 0x2c7207ec1010ea2 0x3f43e48c430756) (w 0xb4c17d84ce81fb 0x3f418881ef0f3a 0x1844169813f0616 0x18441b288fa81fb))))) (q (q (q (q (w 0xab40d3413f8202 0xc2e043818c8293 0x13021b2c1011335 0x15ec2f586250296) (w 0xdf41b2882086fb 0x3f44138611092e 0xd96492813f827e 0xdf640f86e70e8d)) (q (w 0x154c2e6852d1441 0x123c372871b0757 0x15f4101861f1052 0x209c23d885906fa) (w 0x86c11789f11042 0x1f04308813f06ca 0x24ac52a413f81fa 0x6e41bec48f06cb))) (q (q (w 0x4fc3d08625103a 0x3f4413861108f6 0x3f607e88270946 0x269a09fc20314e5) (w 0xae43b981eb11fa 0x8ac49188b08947 0xd4c25182450436 0x8144648075065e)) (q (w 0x1fbc08a811b10e6 0x19c3b944a38202 0x18460248134899f 0x1b9e08a811b10e5) (w 0xd6c464895b0119 0xaf402a8244811b 0x14fc27681f5195e 0x12446d87151196)))) (q (q (q (w 0x124409a86e50dd6 0x1b9c04680cb017a 0x1fbc23d835b1192 0x13a2046c101092e) (w 0x2ef40a9877300ba 0x13743e244e981ee 0x86c2bf85888a7f 0xd4c53688b11246)) (q (w 0x128c37385ed1192 0x128e08085350fde 0x162623884730f89 0x1d1e2c9832f0d35) (w 0x50c5cf82af07fd 0x19ec46d872f048a 0x1b9437580550092 0x2f424881350dde))) (q (q (w 0x23440fa82f90196 0x128c3cb85930e8e 0x125c41e847b0a02 0x23c21ffc3cb0202) (w 0x1ca23a8c2630b1e 0x3f41ff479d8ac6 0x13a21ffc62910a6 0xf2c314885303b2)) (q (w 0x14e41b98afc89d3 0x24c35a87150352 0x124443986ef0dd6 0x232417c80cb01e6) (w 0x23443b981f50e8e 0x724280859312ca 0x1e5c08583cb08f6 0x13a6314885309d2)))))))))) (q (w 0x13a229cca7911d9 0xffe07e883d07fe 0x6fc274cb330a3d 0x128e08084a30f2e) (w 0x128c42981c70119 0x40424f88cb09da 0x1c0c379867308f6 0x46c3cb151a)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,32040223829836485148057604),(2,7969754636150751002757),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(20,2028411816040262799992341643018246),(21,9224227824150620070045),(28,8707908163813707972805),(35,13208337187768711176199),(44,126457663250599),(60,1121523314164293729),(61,1491011),(70,2765540160258127233367383056727195868461719637),(71,887303695062114436),(79,8301967182757513920662),(80,113260906021007),(82,1135012671898681500),(85,562996686222671901),(92,1531270604228059155),(93,130869245464505973024653331),(98,100067639189659),(118,207993875794555024665588318212),(126,55314591724304939516338228),(127,98966516703367),(136,1992356458997481521156),(137,51509329287318229683920247373133037572),(159,9335097462319832473769),(164,8818579617206003564698),(180,3579091736499086557254),(181,66196437058138960729112723),(182,9224227824150620029075),(183,13208945174268498165830),(187,75566387153120553030008978),(191,62870046285213568009830535),(196,995384038536683655),(201,7564052382712339865754),(202,1139514621721690274),(215,10330307299411780313096),(241,1121526065091354693),(242,548888),(243,16913375373),(244,1040449722765156487),(245,1657393389127606289),(253,1315079681447600132),(254,1315106069726666756),(261,99517413433477),(263,8707908163811694452869),(265,810742502202318980),(266,1477236208819634246),(267,8412530547011919970441),(268,1026919682631049348),(273,886453928013460644046087569414),(274,1324114368627269638),(283,70126220951332925597876358),(284,1035923583082487942),(285,1035927981531652230),(296,1806001728584532012),(302,76473819180403598646591638),(304,968361891083747464),(305,102266259734690),(310,1315106070867517444),(312,13577272056596035665965),(316,7084252354570109820981),(319,869298644079460514),(323,8744747577974843482260),(326,1657381842846081063),(338,999899734335553686),(340,4503239674595355761083128193663124),(342,16040902799),(352,869296994543485073),(360,1396163716931960851),(367,837769598330101906),(372,11363649242107861958661),(386,19647332212727234408218646),(389,56825896815999337094086789),(399,155039394127890),(403,549711270947254737214635131022),(405,105015844151461),(406,1031424932129874068),(412,208915598368797),(423,1031430430090764457),(424,869298643609600157),(425,851279847053607069),(426,262468981064678267941168398340),(431,562996686692442132),(434,22884917280),(437,1135012671898681519),(438,9187550532977523704007),(440,8560320698774472663204),(444,3910998008641286946860),(446,436895898602307604),(447,106115691282594),(448,6494042136800291659911),(450,1130509071734243476),(453,824258248483979412),(454,1044961022799618212),(469,487322901687739523591754029703116523618324),(473,1035946675980648595),(477,1031423831812808851),(478,887298196832829572),(479,896305396087570564),(480,950348591616016516),(481,124804368744580),(490,11953940565911115702276),(492,13691822212),(493,96718677692073663508422681),(503,8191327264457945718919),(505,126458200178887),(506,104465887019161),(507,126457663250566),(508,3579051200253008257049),(511,2765598688825237634775240038355904241324433460),(512,68723839180832),(513,871612556682188534181429190676),(516,7121289985950399873177),(520,15053020595190753755202),(522,923326993851793540),(524,19647258394216945212882952),(525,932334193106534532),(527,1072180899449401205105204060198),(528,986377388634980484),(529,999917878962077849),(532,1711436586065436741),(546,1657381843852976176),(549,68010194893611054185111712),(552,8486475169637499846790),(556,68009752131199995640807559),(563,15053020599039849799746),(580,119861130453138),(612,1531276106215890964),(613,7261407203397333821799290414661698),(615,136349105725449),(618,761196308224704647),(619,117661905412242),(628,106395802739656843388461078),(629,138553499295900),(633,32040076422541273222185026),(636,9335174023513497837737),(651,1544788004810915872),(665,7121294493398921978018),(668,12581071301676212887572),(671,9150598491985956929693),(678,111225160369696796800770087),(686,562997787881807901),(687,619042261483807790925434208406),(688,13208364209916567248966),(689,124825649627337670324174870),(706,227056332455986),(708,1117016417277452433),(709,59485062437019034444379789088444694532),(710,15680218908594258329668),(711,138000387637410),(723,138554371768524),(724,138554371571884),(728,906265804603555089398026919989),(732,131407076245678),(736,1585326998728089632),(748,468427692258361352),(762,139102919516317),(765,515041091276020755919761637440),(773,2251609940426824538008949281472556),(776,7896026202252887867529),(779,980554900497293905711885549634),(789,1535760461839351828),(793,1751936540138848260),(794,8191210140627708854419),(795,1769950938648330244),(796,11363577184513824161817),(797,1531271707766267929),(798,1751958533056086060),(799,1823994134176776196),(800,136904768757913),(801,1842008532686258180),(802,7748447747163028619411),(803,1878069768117198868),(804,33249297426088229769363478),(805,14610298737421724516418),(806,21542740000),(807,1445714860993806384),(808,1477237857079926792),(809,1193490186344906756),(811,3252489),(812,136903762034840),(815,3481873),(816,1769972931565568044),(818,3252501),(819,7261894951168312449307894763348000),(820,3318037),(821,3350805),(822,2629943),(823,13691822217),(826,3449113),(828,3514649),(829,3547417),(832,3514653),(833,3547421),(835,3252517),(838,3252519),(840,3350823),(841,37783433305411992103944221),(842,14499618272979467206722),(843,1783483730447679532),(844,14942340130748496445506),(845,4612172462718186045500),(846,1842030525603495980),(848,1589839391965487124),(849,1044962122512515238),(852,3547445),(853,1121523316177813670),(855,3449143),(858,3547447),(861,1801474489457229870),(862,14942159953224739758086),(868,3547457),(869,3252549),(870,3318111),(873,3837305618385259233288),(874,3481929),(875,2941257),(877,80273342496875),(878,92368775725188),(879,563005484463439932),(880,1026900988382969956),(881,80273342496852),(883,136349710737540),(884,1896133102142136388),(886,3837377678728411873288),(888,3121509),(891,2109625640725028670359478737354774),(893,1540287703248683030),(894,864771401797632064),(895,1134987379439861884),(900,19647258394216945212899348),(901,963850593599782998),(904,15385071003414905397316),(905,3449189),(906,3481957),(909,3383655),(911,3481959),(912,7707625167042290613441295746039828),(914,819735405523927094),(918,1044962122310148135),(919,3481969),(920,1035908187637710950),(923,2150158272886700103058920860459014),(924,684627416702812184),(925,1008886589873487968),(926,12581165904211053658180),(927,810728206269186100),(928,1040432131183288470),(930,11806479192864883712025),(936,6936791018916401135773),(939,69823768117495883099291801),(940,76171514145718916993065096),(945,267426484357436310317544538134),(946,5131922579947303091869184766943368),(952,1607842246945194052),(956,15237433991081509568537),(962,1540287703248216083),(963,1031448572636463213),(970,4612235516962333696082),(973,28412966877236173258014740),(974,111527465611576749402406934),(986,37782769240641937435271221),(991,3800421139084684238868),(993,563005485268566048),(994,136354073264332),(995,13208364209916567371863),(997,13208364209916567396439),(998,84628017489329076144701465),(1000,1026940575633997924),(1002,8560113501852780404871),(1004,1603338648727216205),(1006,999919528229519510),(1010,119860593524904),(1011,163423802254450952530827460612),(1013,614083548232077333611588821138),(1014,7969808679346279424133),(1016,7969961813278951940243),(1022,8560329705973257527465),(1029,126457663250575),(1035,1031423831812767891),(1042,32644834507279763107266628),(1046,8560329707622390735017),(1047,824256599887724694),(1057,16644825292),(1064,1531279404348096532),(1068,1035926876180766772),(1070,119998505593084561080893444),(1072,824258248953725061),(1073,12282380454),(1074,810733703222796349),(1077,623991905946860888497117528197),(1078,1589817402269605913),(1079,1044962120431952038),(1081,136349240836228),(1083,1031427680908943508),(1089,28317776302989068642130713966038496449290116964356),(1096,2535605765745535260714062871642156),(1102,10330424396850718212115),(1107,881501563393400308432514744324),(1111,1387177408666705956),(1115,1711436586065338397),(1117,15089828501747556081668),(1119,1540287703718486098),(1120,12618036870511105556559),(1121,9260828528287299371040),(1122,2892057),(1123,104465887043734),(1124,846776247090651269),(1125,1540282755446382614),(1126,6383316631413488566420),(1127,14021056788619290386500),(1128,68726255427620),(1129,3416421),(1130,193520556310545),(1131,28412966809682178847457288),(1132,11363577188362450542617),(1133,3383639),(1134,1544791851490902024),(1135,3383607),(1136,3416445),(1137,1067421837673594912),(1138,4612235516962065334352),(1139,13577272069241694453807),(1140,131401304367238),(1141,1071984270166614182),(1142,10330568524683647590420),(1143,1265563178176757782),(1145,1396149973036736534),(1146,186922815889428),(1147,118761685926041),(1149,423386199433068564),(1151,4612235518062315241552),(1152,11363464594523139842073),(1153,11363568183911840456729),(1154,130856783429811),(1155,1013428673683046536),(1156,972883632652992648),(1157,1711436586065338413),(1158,13208364209916567396422),(1159,1535784103621312534),(1160,131406807842994),(1161,16711123008),(1162,32040039506532928642973762),(1163,2892119),(1164,3121461),(1165,1855536379099480096),(1166,16980574272),(1167,16644014144),(1168,1015872),(1169,3800484190580791099414),(1170,12282282134),(1171,13134550210373489418276),(1172,12282380438),(1173,3416405),(1174,2892117),(1175,128105990357056),(1176,1878030185027371028),(1177,228704928792608),(1178,29319661241973535297241117),(1179,3579091736498885148704),(1180,3514721),(1181,176478126473248),(1182,19647332235247982129479712),(1183,3449173),(1184,1013428677844287638),(1185,12282405014),(1186,623979815102177205570130706585),(1187,69822771754588833951318151),(1189,707149264204234888),(1190,869296994543542434),(1191,8191061518541202309262),(1192,11363577185613537116185),(1193,3023207),(1194,262470492037476332793191841836),(1195,824256599686299783),(1196,103366241001619),(1198,855784545856987271),(1199,689132662241525788),(1200,103366375415956),(1201,12138426031493557567526),(1202,4612140928723358785553),(1203,3416373),(1204,2793781),(1205,2924885),(1206,11363577191111095369757),(1208,855784546259771542),(1209,105015642783906),(1210,3579051200253008281620),(1211,3514709),(1212,1391659019605147668),(1213,106115154460822),(1214,127554691555464),(1215,1013428677844189334),(1216,2941285),(1217,1819512527466643500),(1218,84122774044758),(1219,84122774044756),(1220,10939973686),(1221,7084351412871190749207),(1222,1860016886029533206),(1223,4612235486722340921369),(1224,109413689344135),(1225,169882936098876),(1226,108211478896886720403791879),(1227,8707908162160278929492),(1228,8781695141208258961583),(1229,463918596079403028),(1230,16710795328),(1231,1927609364018274324),(1232,76170886956420410062962824),(1233,118209782243481),(1234,7969754636151019479173),(1235,1711436586065633340),(1236,3579051193653321211912),(1237,4612235490570833117220),(1238,1387154318989631508),(1239,940942028867007175288410374204),(1240,3449161),(1242,3837359660480604667912),(1243,31435650401713008331194376),(1244,188571949088836),(1245,9298203974172413624516),(1246,9298226493818341236872),(1247,229256563998780),(1248,194072191909948),(1249,4612235510913610252320),(1250,1387141674270367780),(1251,13134635782615975370788),(1252,100617461989524),(1253,2793801),(1254,1535784652907266116),(1255,1121523865598214296),(1256,29319919505397767626555414),(1257,3579051201353325510688),(1258,118209647976595),(1259,9335097462319832735908),(1260,1396149973036736550),(1261,1139514621251829917),(1262,436895897662783508),(1263,202866405539872),(1264,2531609),(1265,1711436585125765173),(1266,972865490711134341),(1267,1126024165750956215),(1268,136904701681880),(1269,3514711),(1270,215426352397781691466688806934),(1271,137454927200439),(1272,824253301151514774),(1273,3984965147614192730144),(1274,1531270608053510173),(1275,4612172460518827065376),(1276,3579091724402914983968),(1277,1026926273861558336),(1278,187473242865696),(1279,117661570228358),(1280,1026920778988101686),(1281,1540282755446382662),(1282,19647332235247982129446932),(1283,23623114784),(1284,193520556580889),(1285,846776246755106969),(1286,4612235510914549776416),(1287,126458199326803),(1288,1044962122310688903),(1289,26297162157928486757777430),(1290,8302034751047790600349),(1291,3514697),(1292,186923755413524),(1293,186923755413586),(1294,810733705034899477),(1295,3121493),(1297,14021056788617746677780),(1298,1391681010038964244),(1299,1787965337157812228),(1300,562996686692458516),(1301,124807187701924),(1302,14647012062339038109700),(1303,8191210155471317213334),(1304,119311374155873),(1305,1026919676791791668),(1306,562996687028002841),(1307,1026920776303419446),(1308,3837359660480470450184),(1309,1878069769795043388),(1310,815235655193903188),(1311,186926976639044),(1312,103366375415972),(1313,810727104274112564),(1314,7084360464604760547353),(1315,1477237856945709064),(1316,1040433780048076967),(1317,8117414171977224265868),(1318,7674552683927042113669),(1319,1873554624960053316),(1320,1031424932129906845),(1321,124806717800596),(1322,27918082080),(1323,881516073602648979636755275844),(1324,8191210148874247389329),(1325,9298023808193663434908),(1326,1031423832416747653),(1327,1441220604597878829),(1328,3837359660480604962848),(1329,131403921899695),(1330,454916894383194144),(1331,99517749108884),(1332,1481701871268839432),(1333,66497856775238581375606917),(1334,137454457438383),(1335,154487893917728),(1336,3579028655863706583048),(1337,9335097462319832473764),(1338,1531332180906229780),(1339,864776896871931929),(1341,881489478710100278512714424356),(1342,2810165),(1343,3579028674007997480992),(1344,3136315805293932101652),(1346,6494042136800291520647),(1347,15973703870),(1348,186930197864530),(1350,126037194979186909125451844),(1351,1657385142991847469),(1353,9224227824150620070042),(1354,3210116292387652419604),(1355,1261025489527668741),(1356,19647258394216945212899336),(1357,1540278906014556182),(1358,10330415389651463372805),(1359,16711483516),(1360,1612345298226176038),(1361,15973728443),(1362,13134550210374361849892),(1363,136901278269492),(1364,7637848367305944383630),(1365,3579091736498079531030),(1366,136904768675993),(1367,85772108734599),(1368,62870046267194771252543621),(1369,972861642084778017),(1370,67707446749699107198189704),(1371,812137028449373353370882539590),(1372,186926976639058),(1373,940942028867007175288410308644),(1374,208915598884965),(1375,1711436586065240109),(1376,188572754493520),(1377,6678428501746964791380),(1378,9298023808193998979227),(1379,104465887043719),(1380,8191075030989150511246),(1381,37782658398028115705462816),(1382,12282380441),(1383,12282405017),(1384,1135032458745126981),(1385,69823657410009289765077124),(1386,1396163717401862163),(1387,1396149973036507155),(1388,136354408882380),(1389,8191322747111268819079),(1390,1008890439305035872),(1391,981897982156210240),(1392,62870636594536924620849285),(1393,53199119357155448965890183),(1394,13577290084190966644815),(1395,13134644787616005505092),(1396,1062977070777794597),(1397,7121289989798489243805),(1398,25502392427),(1399,208915598377019),(1400,136353871487108),(1401,11806353092076257116189),(1402,4612235518062315241569),(1403,14020966716623856967712),(1404,208915598417979),(1405,114861087508179586827198532),(1407,13134568226422474448964),(1408,108312969494662),(1409,12101532540045589946385),(1410,4612172463818771234852),(1411,3579091736499086557206),(1412,981902380337037398),(1413,186923084324932),(1414,968374537145360519),(1415,1139547059999326365),(1416,1265568675265019912),(1417,14056905430107817787460),(1418,2941239),(1419,1004420928095387712),(1420,14429905077),(1421,13577366645385034596400),(1422,12617949347),(1423,138000857333908),(1424,15385147564608570695748),(1425,8486502191785355919566),(1426,19647332235249081641074710),(1427,208915598770267),(1428,3579091735399373209620),(1429,215421516141055859897210675204),(1430,6493974569610130817159),(1431,1261025489527685127),(1432,1531270608053313561),(1434,13134644787616005505101),(1435,1657385142991724561),(1436,137454927142975),(1437,120411020517526),(1438,11437445232199360462895),(1439,11437445226701466550279),(1440,1193512179262144556),(1441,1013428127752831126),(1443,103374594950219900188172295),(1444,886440634183268311434378666022),(1446,1121527164670107874),(1447,14020088513050138124341),(1448,131407277514886),(1449,23623114846),(1450,846776247694631065),(1451,1878069772278341692),(1452,92369245626500),(1453,9224389970231691722898),(1454,972883632652992660),(1455,3579091736498884837398),(1456,1540298698834763798),(1457,13577366648683770806349),(1458,4612122919273859874848),(1459,999917878961578119),(1460,1013429776952729733),(1461,3984965147613185966097),(1462,15089819494550180372486),(1463,118757524643975),(1464,196819494387791),(1465,4058752123909030936608),(1466,136904567357609),(1467,131406002446470),(1468,477902285560816616055990624411),(1469,3800484194429417726034),(1470,29319661241973536102719517),(1471,9187550532977523703905),(1472,1062977070912282788),(1473,5903665252851260727429),(1474,1121526065091354820),(1475,6457112614906776092808),(1476,100616589467780),(1477,9187519006128649724039),(1478,1531279404347662361),(1479,1121527164602982497),(1480,12654934865557425012774),(1481,3800484189481279455252),(1482,1031423832416821381),(1483,1603340847884836900),(1484,436899197472735254),(1485,563003284903133216),(1486,9150292209824074612868),(1487,12617964804669589348377),(1488,1126026915805282482),(1489,1387141674270367764),(1490,1031427681311695017),(1491,1585320400517308441),(1492,1040457421293019305),(1493,138554371571901),(1494,1031423832416788613),(1495,136904701575337),(1496,8560113505701406646407),(1497,10330613566177009647636),(1498,999919528296767638),(1499,8560329682331811217544),(1500,2924853),(1501,8117414155483744403489),(1502,761192459732680849),(1503,999917878962176135),(1504,1121524411662123108),(1505,8560329705973257412743),(1506,193520556285977),(1507,999917878962151559),(1508,33249445004552116728627268),(1509,8560329705974331129990),(1510,981897982155882520),(1511,1121515609998917656),(1512,104465886920857),(1514,74961665921310322167300244),(1515,1878069767647412269),(1516,1116979029519540358),(1517,116010624778388),(1518,15906414724),(1519,30830043577577798159613956),(1520,8264843990133075779605),(1521,193524851810384),(1522,262463237744553761983627837444),(1523,15906414729),(1524,1747451633954234372),(1525,8781650096413811916950),(1526,6494015113553259995281),(1527,9297848146914723266684),(1528,74961370570737653635022864),(1529,1657385142991986736),(1530,29319808824936074953621524),(1531,1008926177124515936),(1532,262470492037476332790507159556),(1533,12101532540046865457220),(1534,85765463941141),(1535,71939646596761015184359593),(1536,549710667369995814319500083332),(1537,6247229765882061438279230744051718),(1538,8560329705974398263431),(1539,119687567288493311217205314),(1540,9224444015624163000482),(1541,262470492295739758674184388614),(1542,11437373172956055117849),(1543,74961665921321867307851926),(1544,563017030409298002),(1545,13208422760010325221414),(1546,2535571103424878000936832075251758),(1547,13208364209916567281715),(1548,12101532543345400348740),(1549,6235720159176139391109),(1550,119989097627488584571437060),(1551,12617996332616565317651),(1552,67103426665348848495566983),(1553,67103426624814251550908551),(1554,7969961814378463568008),(1555,11806353092076257017881),(1556,761194658957254801),(1557,119687567144360528807575596),(1558,13208337187768711503919),(1559,119989023840511190087385094),(1560,1878056575655624781),(1561,1711436585125773371),(1562,846853755896435892686703214612),(1563,13577290084189959888913),(1564,262470492369558261266127536146),(1565,8560329705973257527431),(1566,869295345343234198),(1567,9335083949869669654692),(1568,56494339979131811446129343967487238150),(1569,12752183459),(1570,12617964804669589348371),(1571,549711874340253388804025647251),(1572,56826646992936343495517341979530248214),(1573,122105418783589787358388268),(1576,69292256571961899991677416072374534150),(1577,824253301151514777),(1578,1324114369768120326),(1579,105015844110498),(1580,549711271537550547573542109319),(1581,6715425574331791884309),(1582,12544812874406124208152),(1583,886453928013460644046087569431),(1584,1711436585125814325),(1585,1387176309222187044),(1586,1040457421158785193),(1587,435612606965043340591911241923478046261254),(1588,756690507694350397),(1589,8264952076524132671509),(1590,14020912673427993042980),(1591,111225160369684151410352161),(1592,1540278906819895303),(1593,12148039828),(1594,13134550211474074664996),(1595,8818579617206003564694),(1596,9335083933375988572308),(1597,88520954478620),(1598,92369782513692),(1599,69822550447713586298527808),(1600,32644834516288612099293252),(1602,6494042131851214160008),(1604,8264848494286016135264),(1605,626464157218677832465591206033),(1606,4848065414793214095374973951721618),(1607,1031427681043259561),(1609,31435207625812043773804564),(1610,56826646987983072070411830951483555858),(1611,25691666153874806527926278),(1612,76472712479359561232523328),(1613,7305698876042572267655),(1614,767611684168092490135570333702),(1615,58035376132518366397120576),(1616,6678405983748827086872),(1617,6678482547141717557264),(1618,9335178522163913654445),(1619,11363649248705133297709),(1620,3136189716049103593478),(1621,93702598165064096694820870),(1622,999903581619568775),(1624,1008906931979452512),(1625,981897979001675909),(1626,15089819494548301324294),(1627,32039855016569794759639046),(1628,67103500276666613709832339),(1630,8523427179288220205191),(1631,46246947236024010383204373),(1633,136351724003460),(1635,75264155684703894810968198),(1636,1116978479696093205),(1637,15100969012),(1639,70126220951324678992216199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722622,get4 s2722622 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722622 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42c0df84e9173d 0x13a60e088d48947 0x1dca3a3c4a317e2 0x1e5c1d88b030586) (w 0x227c6078389038e 0x2343a3885306b6 0x19cc36886f30e06 0x11ec25f83cb151a)) (q (w 0x227c0b98497107a 0x1d1e5c88b9e811b 0xec415e82b70ea1 0x1e861ad8389038e) (w 0x23607e83ff0119 0x14e21ffc47b0dbd 0x1e5c29cc48f0362 0x1b7e3db847b1992))) (q (q (w 0x1eee3db834507fd 0x1eec3f0c62910a5 0x6e43e147bb811a 0x227c434c34510cf) (w 0x235604687b70f76 0x1743f686e71211 0x6cc37687730f2e 0x281c0d68513036e)) (q (w 0x2a3437987031196 0x227c24b84bf0796 0x2bc04b827e8fdb 0x11bc3b982c30762) (w 0x1eda478c7ef08b6 0x12fc48447ed8fda 0x3e4439806f11f3 0x1e5c0e68bd501e2)))) (q (q (q (w 0x125c3f681010216 0x2343dd88d510a6 0x22f2046c0fd107a 0x2a1443947bb8c42) (w 0x54c07880f905de 0x3e462c887285df 0x1eec44f47ed81e2 0x33240d88a8091ab)) (q (w 0x1b9a47ec7970f6e 0x25261b38c0f1192 0x21ca4adc3651435 0xbbc07880f900de) (w 0x6e44ad42ef97aa 0x125c4a487b712df 0x1c0a4a4c51108f6 0x119c208851f1862))) (q (q (w 0xb5c439803d196a 0x232454080cb05e6 0x2d7c1b384ef09e2 0x1e5c08581bf11fa) (w 0x1ec23d88d51292 0x286a46ac8bd107a 0x2482487c47b121e 0x23607e808d11aa)) (q (w 0x1d415382a10489 0x13541cb88730c3a 0xd4c2ef850111ab 0x1844122494985ea) (w 0xab415382a10352 0xbd42ef8a6d0c3a 0x18461cb8207102e 0x3ec0c08cad10e5))))) (q (q (q (q (w 0xe5c280861101e6 0x125c3f783530392 0x205e4f58c348c23 0x1ab4359892b0cf2) (w 0x76407b89489367 0x22a41dd82070fde 0x9342bc823a9293 0xdbc03a8277048a)) (q (w 0x135416a887311aa 0xeec10382f5070a 0x22c40378cbc86df 0x32c07c899b10e6) (w 0x73c280836f1443 0x17f44a483bb040e 0x21da1b7c8a90732 0x81c1dd836f1442))) (q (q (w 0x184436f436f9152 0x165c2794611907a 0x180c30384450bde 0x1cbc3a6839f073a) (w 0x26cc37589770602 0xb2447d848f1502 0x184417c82f10196 0x1ec23d836f0f2e)) (q (w 0x227c4548207107a 0x54c03a887286df 0x109c203439d89aa 0x1f1c22484cb1816) (w 0x180c30385cd0bde 0xf8c24d834507c6 0x1b543a68cbd1162 0x25dc03788db0e36)))) (q (q (q (w 0x1edc43986e50dd6 0xe7407b80f91572 0x43c3cb81cf0776 0xdbc080810b021a) (w 0x20f403d847b113e 0x2ae21b7c8a9040e 0x17f431844cb86ca 0xdbc28886118732)) (q (w 0x31021b7c08d01fa 0x23c458346df98e2 0x235437384ed00ea 0x227c24b81cd17aa) (w 0x3e452e85df070e 0xec413f82ef0dce 0xeec31481cd0712 0xd3c4a68207092e))) (q (q (w 0x1b457142ef8fde 0x33240d9837c870f 0x18a444f87a10f6e 0x1fbc23d82ef0f2e) (w 0xdbc429808d1152 0x242431484be85df 0xe7407c887300de 0x42c3cb81cd0776)) (q (w 0xdbc42982ef0202 0x22a407e8497107a 0xd9c50542ef811a 0xf141b2848c86df) (w 0x81c510436598f2 0x6e41b2437d8776 0x1edc1be862310a6 0xd96103847b06de)))))) (q (q (q (q (q (w 0xd9c17c80cb1501 0x22f423d81bf11fa 0x227c1b2891d0f2e 0x22f445482070f76) (w 0x1d9455483f286cb 0x654114809b1936 0x91414e81a886fb 0x148c13182290136)) (q (w 0x1f121f9c60d0b42 0x136c27085210fda 0x2e9417885df07e6 0x1bc65e890706fa) (w 0x73c1ce80f910e6 0x81c1b783bb0fde 0x151c4958a8886fb 0x2dac28f85910e06))) (q (q (w 0x294c5de877308de 0x81c1b787b70372 0x136e539826287e7 0x11ec0dc84cb07e5) (w 0x125c080837d113e 0xdf6103836f0f6e 0x18342a3843507b1 0x102407c85df0b42)) (q (w 0x253417c8a2b05e2 0xdf4429835d069e 0x22f41b2810b0f2e 0x234454820705de) (w 0x23607e87ef107a 0x6545d28a2b09b5 0xbbe124824d0536 0xec21b2c10d1815)))) (q (q (q (w 0x454392437d83b6 0x1bac2e6858c87e7 0x164c265ca1b1822 0x1386312808c89b7) (w 0x1d3429a8a0115f5 0x286c37589770e2a 0x3f423d883f146e 0x16d45a645218a6a)) (q (w 0xd4c3a8458d8af6 0x1d961e584da8ea3 0x1e861e5847b09b5 0x1eee03a806f0dfd) (w 0x14f437d80251655 0x24ac46988db0922 0xf8c20386d10d9e 0xd4a29ec47b0a5e))) (q (q (w 0x1fb617c8a530b1a 0xd4c13182d516a9 0x29ec1ee877091ab 0x1634115852d10de) (w 0x1fb40fa81ff11aa 0x11a429e88b30af6 0x1fcc03d817301ee 0x1dc6450853515a2)) (q (w 0x1ee44ad81b91225 0x14843d088a10ee2 0x23407e847b09c2 0x1dc608a86e08a43) (w 0x150c478c4370b51 0x225c47ec57d0a8a 0x26ce51d8a4e9293 0x1db427681c1126d))))) (q (q (q (q (w 0xa8414e82b90c3a 0x5742f4824c8543 0x1b8403a803b0316 0x26cc1e282a10702) (w 0x1fb423488a307c6 0xd6c197847b1096 0xd4c17a82d70bbe 0x23f407b8c7305f2)) (q (w 0xbe452983631292 0x7044da418b81ee 0x1fb602e8ca30703 0x176c1ee82a10496) (w 0x228c2c6822b10de 0x1dc2150c4691782 0x1fb40a948fd89aa 0xa841f181c311fa))) (q (q (w 0x212a150c46901ee 0x225c15087ed8c4e 0x7fc103820511aa 0x3dc639847b0316) (w 0x62e290808d0c4a 0x15142a1828511e1 0x81c2be887714a6 0x86c1f183aa8543)) (q (w 0x1c6c65e82491072 0x123c39286e500de 0xeec15080cb01f2 0x11ec41b857d040e) (w 0x236c36f848e8757 0x1c0427784f11256 0x11ec28f89370e06 0x23560dc87ec8dbf)))) (q (q (q (w 0x123c30185ef1881 0xf7c1f2892b11c2 0x235428f86df0e06 0x1ebc312889708d2) (w 0x11ec17c82a1065e 0x23f65ee854291e3 0x24ac38188d5140d 0x11ec3d78897091e)) (q (w 0x23c21680a89417 0xb1c2c8854907b2 0x14419782770c0e 0x92451583c30452) (w 0x5440a78759049a 0x3e407886270bd6 0x123c4bb874d0afa 0x23c406586251416))) (q (q (w 0x62c1d5807b08f6 0x23e07e808d0a42 0x31fc27785ef0d25 0x228c2468c410c4e) (w 0xf7c1f183e51256 0x11a428f86df0e06 0x1894505889711aa 0xeac04782070f5e)) (q (w 0x3f403d847b0316 0xbe2047c521011a 0x1d620c5c0f706a6 0x1b9438d85530a5a) (w 0x32f445983e3091e 0xa8406580f90dfe 0xeec3dd82490436 0x23c455857d040e))))))) (q (q (q (q (q (q (w 0x23e046847b0a42 0x1bec20384ef06c9 0x31c41f188bf1182 0x1b2439a42a188f6) (w 0x1c5c4bb8a1a86cb 0x148630f808c8757 0x25f4177408f811e 0xae412342ef840e)) (q (w 0x86c12446df8456 0x20e42348c808e2f 0x20fc51b88351402 0x11a42c9882491ab) (w 0x1e3429783e311e3 0x6fc4ad4a018f22 0x164c3b18899109a 0xf2c23d8a010216))) (q (q (w 0x11a41fc853c8ec7 0x1d8c45087991166 0x1ec46a86270796 0x24bc48b8a088a7b) (w 0x2f04313810b0df6 0x14f441b88970f1e 0x138426085eb0af6 0x23407e847b092e)) (q (w 0x150a270c521011e 0x14c4416875917ce 0x2f72290c2070afa 0xde2a28543006e) (w 0x13842be86590bd5 0x236047808d092e 0xbe416a81ff04c5 0xe1a047c35305e6)))) (q (q (q (w 0x2d1c0a24387857e 0x14f6313884c89c3 0x1d8e2d7821f0aa1 0x1e8a416c5971829) (w 0x1cfa46ac72501e6 0x189440e4a01822a 0x11a41504a0b904e 0x2886413857b1042)) (q (w 0x8ec5bf85ab17e5 0x92412682af0536 0x8c45508820946f 0x28de1248a370436) (w 0x17403b8a430dd9 0x23440fa8a368ddb 0x2884397871b104e 0x1b9446d86eb0daa))) (q (q (w 0x1ec408847b1436 0x2343bf86ed01fa 0x1bb42968ae68ddb 0x282c50d86eb0e2a) (w 0x234519881f08f6 0x1c5e0fa87168ddb 0x288626e84e30031 0x204a505c08d1415)) (q (w 0x19ec46d87030946 0x1bbc372892b0c4e 0x207c3768a0b1436 0x3f4408882708f6) (w 0x20b2251c08d1052 0x16ac5f985c30562 0x2be441084ef171e 0x1d345fd82a10a2a))))) (q (q (q (q (w 0x236c36a872f0e06 0x1b94375892b12ee 0x11a4413847b091a 0x3a400180688ddb) (w 0x103428f81b90382 0x1b5438086570cca 0x266c37a88db180e 0x3a623d86fb160e)) (q (w 0x43c5138c0702d1 0x208442c80e9021a 0xcbc5dd886481d3 0x23d4303851f0196) (w 0x1ccc49588e11272 0x79c21d85c30e56 0x2e142d589bb0b22 0xf340748b8f0a62))) (q (q (w 0x204c37683c5078e 0x189440e862708d2 0x20a407e881100f6 0x23441384a30afa) (w 0x273c0468cca81d3 0x128c2be80e9026e 0x3a60468827092e 0x3a207ec73d0919)) (q (w 0x23604688270c3e 0x3a62cd83d10995 0x18720b4c2b1074d 0xf9446e44a38b6e) (w 0x1045ef44cb98e2 0x199658881448caf 0x1032376c3d91375 0x138c29f473d8daa)))) (q (q (q (w 0x20a616a82628a7f 0x216643b8a2b006d 0xc0207ec3cb01f9 0x1bd435a871f182e) (w 0xffa432c6fb0df2 0x282e04688dd867e 0x50a519c8bd1152 0x2b442484a3780c2)) (q (w 0x293e08d8bee9487 0x28ca539c8bb0821 0xab44824a338c4a 0x6a4187822f120b) (w 0x140408e81cf17a2 0xcfc3014a79872a 0x11ec37d86f311c2 0x2a0e5b88c0a94f7))) (q (q (w 0x2a160d482ad0c39 0x1e5a482c9050351 0x23445e8a79146a 0x14942918c4694f3) (w 0x7243f78157073a 0x11ec4dc86fa8a47 0x88438f8a829373 0x284c37a85cd0bde)) (q (w 0xf8c37d8a7b1372 0x26e606a82cb08f6 0x1ab453dc96718a1 0x284c18183e51507) (w 0x22c42bc82490436 0x14d423d80d51372 0x234165833f10e2 0x1e5c37380750412)))))) (q (q (q (q (q (w 0x23419f8a2901c2 0x148c3cb4a8b8202 0x2a2c51480cb01c2 0xcfc16580ab0f6e) (w 0xddc0004523811a 0x2f5c18082e515f2 0x1bcc35a86a911c2 0x2a2e165833f0df2)) (q (w 0x2a3636486a918cd 0x1be437986a918a1 0x148e291883c9523 0x236c33c89771869) (w 0x148a554c69f0d4e 0x148e51988bd14f2 0x14c4519c22f198d 0x2b8e346822294f3))) (q (q (w 0xfca291c6250a45 0xe6431843f38236 0x225a57dc52315cf 0x16c45b148dd91ba) (w 0x1c9c20886ad0e56 0x13bc2348b6d14f6 0x232c22383e307ca 0x7406a8a8b093e)) (q (w 0x46c16587711452 0x4dc0f28a0b106e 0x11ec046833f0202 0x234291811d11ba) (w 0x1dc60658a28888f 0x23ae189861511d5 0x2323a0c22f0e82 0x1b4410a48dd91ba)))) (q (q (q (w 0x2c0e0e08b6a95fb 0x11ac0e082b514fd 0x32c5de876d1623 0x23419f87a11452) (w 0x111e291844711ba 0x1e3a30bc4670c2d 0x2342238a351416 0x1e8623d8b7a888f)) (q (w 0x325a3a0c57b0e81 0x1c6c248849f008e 0x1b44367892b11b6 0xf2c23483e3042a) (w 0x1d04459852f08f6 0x228404682fb023a 0x4dc22388ab0a46 0x104509404795f6))) (q (q (w 0x1a2020c3e50996 0x741ba83771682 0x1aa437f8301194e 0x70408d81150d6a) (w 0x286c4ad86d30dde 0x11ec1e584690082 0x40404682cb026e 0x27d44b4896c8083)) (q (w 0x10445544cb8596 0x251c37f4041907e 0xa8461483dd1166 0x1b5460d8775080e) (w 0x6b40e0805d11b6 0x256c36986e50dd6 0x21d41e584691436 0x23441f84cb0f72))))) (q (q (q (q (w 0x2284023804108f6 0x10622388ab0a46 0x504339892b1485 0x23423d80e10202) (w 0x22840208799037e 0x324a023c523088e 0x11ec1e5846907c6 0x2bec02387411166)) (q (w 0x1e6404680e11156 0x148c22388a10082 0x23760858a80808f 0x11ec0708047107e) (w 0x1043cc81bf011a 0x10629184471142 0x17ac24b811d0981 0x70c60d40478afa))) (q (q (w 0x10dc03a89bc888f 0xb6c2a28543077a 0x24a43eac7d50bc6 0x15f44c489f10406) (w 0x148c57d8041008e 0x17ac24b84c105f6 0x148c57d80410afa 0x252413d824c808f)) (q (w 0x1cec29882090a86 0x26e408d81151132 0x15f42f5814d1452 0x23429a8101067e) (w 0x1e3455482e6928f 0xb84080894718d6 0x1ec19f804115f6 0x11c29188350596)))) (q (q (q (w 0x31c453d4947811a 0x103436886cf11b6 0x2cc3b5805d08da 0x322439d8bbd02a6) (w 0xcfc63d8c1b08f6 0x23416580ab0f5a 0x1bc65f8a289293 0x15124adc08d067e)) (q (w 0x14c466383c5047a 0x17444c846d0da6 0x2ef40a983e30ed6 0x31ec4ad8c891292) (w 0x15f429a847b092e 0x23416580ab0f5a 0xb9c0858aa89293 0x251c4a48c6b0f1a))) (q (q (w 0x148c17088350596 0x23419f804115f6 0x8ea4a3c04700f6 0x93412489498536) (w 0x1cc44dc899a92b7 0x4544ad820907e6 0x40403d808d0236 0x2c0420a89ba87e7)) (q (w 0x2684104811b022a 0x25f41f98a0b8a62 0x1042be85eb029a 0x15321f9c04715f6) (w 0x119c20883030b2e 0x29ec5b686ad0e56 0x23406a82cb07d6 0x31c454183028a9b)))))))) (q (q (q (q (q (q (q (w 0x15343c886ab0436 0x232c1ee84f109de 0x3540738a8b093e 0xfcc3c082cb1452) (w 0x10429a8afb08f6 0x28d4023807b067e 0xfce080808d128e 0x1bd406586d5156d)) (q (w 0xf8c23d86fb1336 0xfc1c0875e8a9b 0x1d7e0658111177a 0x301c01f85cd15c5) (w 0x1d3424d840d0c06 0x25dc46d871b0daa 0x1d7c47a86e50dd6 0x1ec23d81c30a9a))) (q (q (w 0xf345be87a3146a 0xcfc1f189b3078e 0x58c0bb475f811a 0x70c0d280c502ce) (w 0x184c307861502ef 0x20e4521cb8f1367 0x11a45be87a30ebe 0x1d7e04682e1092e)) (q (w 0xa823b7cb110edd 0x43c53d8a910da2 0x35416584691372 0x26e6046833f1452) (w 0x28a40658bbd0ede 0x2cda3b7c08d067e 0x1d5423481c113be 0x2e3c2d58bbd02ee)))) (q (q (q (w 0x1d5610d830282ef 0xf7453d86ab0d5a 0x14d4545849f18e2 0x301a4efc2cb067e) (w 0x1cac28a85c30b2e 0x43c53d8a270e06 0x5da4efc46913be 0x2e3c309860f0c2a)) (q (w 0x132c51480cb0ede 0xb8423d84970ebe 0x1ec046833f0a6a 0xcfc29a89de82ef) (w 0x1e445c785ab0596 0x28a406a80e71372 0x28d41f981770f02 0xcfc023807b128e))) (q (q (w 0x14d457d808d08f6 0x82452741778082 0xf8c509821b0492 0x282c45943f38202) (w 0x11ec2f5814d07e6 0xfce16587f30afa 0xa8646d86d50541 0x2ef402e83810ee9)) (q (w 0xa84375438182a6 0x2ae41c042a18dca 0x23426587b90386 0x11a415083e308f6) (w 0x125c52142a190ea 0x11ec26587b905c2 0x20fc57d804107e6 0x23429188a1008e))))) (q (q (q (q (w 0xa84459438182ee 0x11c41f83f30702 0x1040bb85231142 0x2372020c08d15f6) (w 0x1043cc80e1037e 0x5dc4508047107e 0x106291808d08f6 0x2122023c7e1113d)) (q (w 0x11c31281778c4e 0xe0629889a08543 0x1232150c0410541 0xfce23d8a471396) (w 0x22c45d487651151 0x1eda291c47b1336 0x1fbc197834915d6 0xf74291475f917a))) (q (q (w 0x123c37288db093e 0x11ec08e879701c2 0x932291c101117a 0x22c445482c30af2) (w 0xd44cd83ff0ee6 0x39449a8349036e 0x269403a87b702ba 0x11a425f81cd0dce)) (q (w 0x404288808d092e 0x10442988bd0f2e 0xa4c1bc43ff8542 0x303446ec3030edf) (w 0x28a437783470d6a 0xb2c1ff80e1091e 0x22f423d8523107a 0xffe020808d0202)))) (q (q (q (w 0xe74291c75f0ee1 0x25ec16d88bd039a 0x214c1ff808d0f2e 0x1740ad439d8082) (w 0x11a461c84bf0da6 0x21c4288847b092e 0x69424f815f0176 0x1b9427684ef11b6)) (q (w 0x32c24788fb0dde 0x125c1c481cd17aa 0x234165851108f6 0xa84429839d107a) (w 0x2ee3cb804107fe 0x2f520afc75f1451 0x1e5c42981cd0a46 0xe7645e84970a22))) (q (q (w 0x126402e8c0b0815 0x14540ad84f109de 0x144424b8469097e 0x190c30b452390e2) (w 0x2af41e985ef144e 0x3a623d84db01d2 0x20f4086810f0a45 0x24ac36a8703073a)) (q (w 0x2f54065848f0dd6 0x144423d8497039a 0xa841ff87970176 0x2ee0208853011a) (w 0x177c3018b491161 0x24a43af821b045e 0xe761c488bd124a 0x144c1a3828d06f1)))))) (q (q (q (q (q (w 0x30343e688d90606 0xe7441e83798596 0x1ad41ff88fb09da 0x1c6c37786a90cf6) (w 0x1d34375872f0dca 0x11ec070848f12ee 0x23415080bb117a 0x20f21cec04110a6)) (q (w 0x3841ce810b02be 0x214c04680bb117a 0x11a458340bb8082 0x8241c0895a82bf) (w 0x212c4fd84da8703 0x26942f483818702 0x215407287a50386 0x15ec1c0439d80ea))) (q (q (w 0x215423d899b109a 0x45437e8075073a 0x11ec080811d0236 0x16ac32443818f06) (w 0x14f410d85df0c3a 0x1d041ca89251252 0x213452189fa873b 0x11ac02e854d07e6)) (q (w 0x1e940e1876102a6 0x125c06580e5177a 0x25521e9c08d05c2 0x165c2cc828f0672) (w 0x170c2e487a5060e 0x1aac2d589b30436 0x21343b2884b171e 0xb8424b84691336)))) (q (q (q (w 0x1ad441582cb1082 0x1d34375872f0dde 0x236c24f83dd12ee 0xf4c23d848f0dca) (w 0x13b427884ef073a 0x57e046847b02be 0x1d9449787d51095 0x257416d86fd0402)) (q (w 0x27c442a83951252 0x2b0445f43078f92 0x11ec183439d88d2 0x302c4e6848c860f) (w 0x11ec27884ef0932 0x26cc4fa87a487a7 0x21343818b8f1256 0x212c1e9839d0a2a))) (q (q (w 0x11ec24b84690eca 0x43c086884105c2 0xe040af83071056 0x2154150808d0f06) (w 0x212a0afc0410176 0x266c3b2884d14f2 0x2ec096847b092e 0xc1e080804110aa)) (q (w 0xc1c1bcc3791055 0x19ec35a81011196 0x1b9446d86ef0d52 0x38424786eb0e5e) (w 0xa8442a808d08f6 0x14f2183c04102be 0x23407087411336 0xc1c05d804102be))))) (q (q (q (q (w 0x3a449789ce860f 0x125c18381050212 0x4dc05d88410a22 0x24ac38189770e9a) (w 0x23423d80e1091e 0x1040af82a110aa 0x42c1bc88ca81d3 0x236c39780e91056)) (q (w 0x1bac35a867b0d52 0x38424786ef0dca 0x23423d885502be 0x27f2020c2a10082) (w 0x102074c9f50366 0x28ba020c0bb0c4e 0xad420c40bb871e 0x14520afc1bb00ce))) (q (q (w 0x28ca150c48f125a 0xd1c3b74307825a 0xe063468c0686f3 0xf4e1f583e917f1) (w 0x1041f9c621113d 0x2f540378b9c87ff 0x70c4d286e702b6 0x1faa20cc4cb0f6e)) (q (w 0x4740e1892905b6 0x24842348b7d0f6e 0x125c310889f097e 0x106226dc7970bfa) (w 0x20f44908621097e 0x23423d849709b6 0x10663cb80410bfa 0x136e0e082b5074d)))) (q (q (q (w 0x98a289c64f0741 0xea2291c2bf0572 0x17f4490454d8382 0xb9c01486388c2f) (w 0x194539402981c2 0x1b54203840b08ca 0x11ec60584910dd6 0x2a52324c499020a)) (q (w 0x10640df808d01c2 0x1b4e02083ff0c2e 0x13bc36981090c91 0x38443883ff09e2) (w 0x2a4a324c08d0832 0xaf44a68b7904ba 0xe0c0e383b112e2 0x3840df879a84bb))) (q (q (w 0x145a369c5fd1242 0xff445d849b08ce 0x236c64a43fd8046 0x11ec1fe81470ce2) (w 0x27f4248810510e2 0x11ec07081bf17ea 0xd8412e43fd8da6 0x42c41e83fd10a6)) (q (w 0x3a43db86d30202 0x11ec20c864907fe 0x3a63f78041011a 0x97611083eb1425) (w 0x2a021b0c3751895 0x187c07443fd837e 0x13045d740418082 0x45408d86fc87ff))))))) (q (q (q (q (q (q (w 0x145e38185148833 0x2d6a324c4ed0739 0xff2369c0c502c6 0xff608580e108f6) (w 0x9723afc4e51931 0x2ddc11b425d821e 0x1d9605e8310846f 0x12323b8c2a70625)) (q (w 0x15cc42641e383c6 0x1f3604d82628f37 0x159a3eac5751151 0x9b446c47eb8b6a) (w 0x24b6342826d92a2 0x22c242cc20710b1 0x29243f549478ae6 0x22c3e247eb84c6))) (q (q (w 0x25760c8819702ce 0x315a015c02b04c5 0x4740ad438f871e 0x16844b9802a92e3) (w 0x141c3f2402b8c1a 0x269600482369343 0x25b2166c2cd12a9 0xb641fa49b38596)) (q (w 0x26621fac97304c6 0x16cc4f749b98b6a 0x137c27287c51086 0x16b430549cd8be6) (w 0x47463b89ee8c17 0x3d453549cf872a 0x27f630f880c93bf 0x1f72063c0c709ad)))) (q (q (q (w 0xb4c5d644d78a06 0x1f662ba87d88fbb 0x1f9a1aac3b906a9 0x31cc04747e783ca) (w 0xe2e639838a811f 0x30e23abc4fd0ead 0x4462c4a0b876e 0x20b62c0882c945f)) (q (w 0x182a1e9c3b707a5 0x70c154460b8b06 0x28ce2408bf48553 0x5fa001c0031955) (w 0xd9c4ac417f838a 0x1f2e2b887ca9487 0x1d5a1c3c1c5070d 0x107451747578972))) (q (q (w 0x291e0778cb8945f 0xaa0bfc06b02fd 0x4fc131402b93b6 0xae01585db0bee) (w 0x51a2fbc5750081 0x1b4a527c1bb00ce 0x273401546d382ce 0x22a45be89b90f6e)) (q (w 0x15b43f7857508d2 0x185c0748827128e 0x187c4fe889f116a 0x27362ba80e88057) (w 0xfca015c6210055 0xff630b861f07fa 0x1e5c1fe802b1079 0x27f21fec61f104e))))) (q (q (q (q (w 0x273630f88b5139a 0x64e2cf81930a81 0x16cc07a8b0f0321 0x210c05d8aa30dce) (w 0x1b4c3f583570326 0x70c3f78531027e 0x273445489470be6 0x11ec24b84cb0f6e)) (q (w 0x3a42b683fd104e 0x20f445a861713fa 0x2032015c61f0056 0xb8445a8575011a) (w 0xbbc4eb866e827f 0x107c372419198ca 0x2c542a941938dde 0x22c4298819085df))) (q (q (w 0x3a4103856d0ae6 0x22d409f88a9101a 0x502015c61f0056 0x263433840e98362) (w 0x6460b381a4827f 0x1dda1abc0db0f3d 0x284a1fec1b9037e 0x107e08587470baa)) (q (w 0x704237893b09b5 0x143c1cb84a288df 0x154e038815489b7 0x14c42bb85b31699) (w 0xd5e1ab877c8bab 0x185e40f80e50f5d 0x138210bc21702b1 0x1b0c46f88db0cea)))) (q (q (q (w 0xb6429144e18d7e 0x1b4e186824b0cdf 0x28023a3c0f7011d 0x23bc0a048438236) (w 0x502477c483020a 0x7bc18848c5918a 0x2da4054498d83e2 0x6a24e6c1670336)) (q (w 0x1aea27fc4ff0132 0xa74131425184a2 0x11b439e8676853b 0x1ff235dca4f00ce) (w 0x273239ec3c3077e 0x260a4e6c07f0392 0x192a199c3330682 0x127442e84810fb2))) (q (q (w 0xbb413383a88683 0x1c9c2d842ed8676 0xedc1dc849a8b63 0x1841f288d6876f) (w 0x198c07543b98212 0x307a331c1e50c66 0x71464547278906 0x444241849c91af)) (q (w 0xad43ad41118cc6 0x5044f08ba2893b 0x2806534840c93fb 0x284c18185d305dd) (w 0x1d563aa856885df 0xbbe20f85d705dd 0x2f9220fc10b13f9 0x42c17749fd859e)))))) (q (q (q (q (q (w 0x284e02981a885df 0x6824d0c50f1341 0x1c9c33141a18646 0xb1613b82c48cc7) (w 0xd82534cb1d0f81 0x29ae1d483a30566 0x243253cc06b02a5 0x1fda486c5ad07d2)) (q (w 0xddc0b44a7b872a 0x1a64199ca6b0666 0xd061ef83409507 0x7b40f78bed0035) (w 0x2a2e00b800d0026 0x170a548c10d1839 0xf52549c5810b06 0xf5620684070046))) (q (q (w 0x195431b84831889 0x12643aa465580d2 0x8c32a449987ba 0xf8c4ca8407081a) (w 0x33c321465583ca 0x10b42a0475581ba 0x2cfa2a0c4750862 0xd8434b863f1522)) (q (w 0xfac250499586ea 0x1e142c54aa38212 0xf4c2b1458b87c6 0x18dc35e8a968f0b) (w 0x2172347c68b0d1e 0xd0425046bd9522 0x236c38d858a8683 0x18403287010b17)))) (q (q (q (w 0xf8c4db851d10bb 0x198419882e4952f 0x8945ef868b03f2 0x2b54180810f194e) (w 0xb2c35a86a913b2 0x89622985b883f3 0x114e2ba83cb1641 0x2a4a269c4d309cd)) (q (w 0x1d2c397866188d2 0x22e42b98af49527 0x160c2c385810c3e 0x208c5a7884e9553) (w 0x2b0623c84b4956f 0x502571c9ad091d 0x10ac03e4aeb81c2 0x3fc169831080fb))) (q (q (w 0x1f0c43e40ff845a 0x187c44385eb0afa 0xcf40d6890710f6 0x206448488450f52) (w 0x70c0ac80ff147a 0x17aa07fc11d12e2 0x1b8c16d83110482 0x47407f807500de)) (q (w 0x1f2c0fb860a81ff 0x1bd4469871f172e 0x173c2f7849f0de6 0xf8c2c986011866) (w 0x9063a1870f166a 0x39417389190c09 0x25dc40b442b8692 0x18ac4fa46058cf2))))) (q (q (q (q (w 0xd942e3462b81ca 0x205e4b488508f97 0x2bfa483c0670ecd 0xf2c57f490991a6) (w 0x1ffc015880092d3 0x2bd6015889292e3 0x37c0a380230929 0x1c0c495870d0cf6)) (q (w 0x2c1e2b98c1895f7 0x2c562d983ed0ac9 0x2c760a280210281 0xfae11083eb05dd) (w 0x19d456b8b1d0c85 0x2c8635f86c311be 0x2cce57b8af90d2d 0x159259fc5f30c19))) (q (q (w 0x4425a0c5310aee 0x179425641118cc6 0xefc1e084ac8cc7 0x20cc0158830968b) (w 0xd144af82f29693 0x1ffa5a5c2e1065e 0x15dc2a24b5b8af6 0x2d6e5ad85ea96c7)) (q (w 0x26da07fc0ff0ffd 0x17bc4164b6988d6 0x2dde19c860316d7 0x265a5b5c5f116d5) (w 0x9343d4886704f6 0x1d41008447067e 0x187c2f486e3110e 0xb6c3ff8c53045a)))) (q (q (q (w 0x20643e98acd0bc6 0x3fc25e887b159e 0x2aaa07fc99d124a 0x182c2e1486787c6) (w 0x3fe08e80fe932f 0x9062b8852f0481 0x125c2608b5b10fd 0x1c6c1114aab81fe)) (q (w 0xcfc500824100c2 0x88e1f185710a5e 0x1c742e7832f16ad 0x8fc55089231482) (w 0xb4c18685eb0436 0xe5445d82231032 0x13bc60384110d1a 0x2a5c1e783c909e2))) (q (q (w 0x164c23488250ffe 0x187c4ce8887037e 0x1e2417d888110ae 0xf8c2b8852f01fe) (w 0x189443d84c11556 0x88e24b887d01fe 0x26f211fc57b176d 0x240c37d4241805e)) (q (w 0x19cc338896711b6 0x2512074c0d901d2 0x97c0f681f104aa 0x256c03b82c684bf) (w 0x7b40098255048e 0x153212cc25903de 0x189439a87db0d92 0x15d419f82b5166e))))))))) (q (q (q (q (q (q (q (q (w 0x6b44c2815a8a9b 0x171439a86c90752 0x6c5458077055e 0x125c2ba85930a9a) (w 0x5c009800d0976 0x2dd43ef401b867e 0x3436e84bb0036 0x187c3f980170026)) (q (w 0x234c4b487d28037 0x1f6c23485cb0e56 0x15362c985730c4a 0x22ee15782b51515) (w 0x153412c857d0fbd 0x1fcc3de88bb0a96 0x5c37e861f1346 0x159a2a6c013001a))) (q (q (w 0x1ef42a687e30af6 0x97c39f801b0b56 0x1bf40f981ef0c3e 0x6e00b8013001a) (w 0x28f22a6c57d0db9 0x7c417a825f0056 0x6c3eb81ed0026 0x159e19f83a084bf)) (q (w 0x127c39585cf16ad 0x1f7e2c984690b96 0x1f7c491c6250fb5 0x236c38d8aa105fa) (w 0x17bc30547df87c6 0x18046538b350b8a 0x1d0c34f870f0e52 0x1fcc19f85930fbe)))) (q (q (q (w 0xb2c3e783750c3e 0x30cc44845c58a5e 0x117c59e8ca70c02 0x237c4b388e108ca) (w 0x164c35f86c10a26 0x1fa43e7833f0ace 0xac37144658596 0x1b842e284650fe6)) (q (w 0x22ec12c856d0afa 0x1f5c37e82fb0f7a 0x152c12f873f0036 0x3400980170ef6) (w 0x2b3439242598fde 0x3400981f104b2 0x331a0f8c77b002e 0x1b740f981ef0026))) (q (q (w 0x1fbc00d81f10fc6 0x4c00680170ef6 0x7c62398a148037 0x966197833f14d1) (w 0x151a12fc3e1080d 0x39c08944658b3e 0x2faa089c2cb01aa 0x167e0d4845508ae)) (q (w 0x123a2e2c0d5185d 0x12ec439460188fe 0x1c963e186e08e1f 0xe3239fc0cb02b9) (w 0x150c2d481f303da 0x9542be861f071b 0x21ca3bdc1f303da 0x1f3e0098017001a))))) (q (q (q (q (w 0x1c923efcae512a9 0x6c0df82590ef6 0x1f3c30f87f30732 0x1b740098017001a) (w 0x9660098017001a 0x7cc0f682550719 0x956229851683e7 0x3400b854d03e5)) (q (w 0x9643e4862d0026 0x11a412a41f38fde 0xe360de897484ab 0xabc02e82450f79) (w 0x1b4439585cb081e 0x7bc0f684530b26 0x1f4c1e5857508d2 0x7bc31187f283df))) (q (q (w 0x5c37082590f92 0x233a0f7c013001a 0x7ba12cc3c70b2e 0x19b461341ef83e6) (w 0x29f45cf41f38602 0x7be0f789228a2f 0x18b63a4871312d1 0x19b615a81bb0751)) (q (w 0x3400981ef10e5 0x12dc256400d802e 0xf041df84fd10e6 0x47c4bf4013801a) (w 0x1c3c25841ef8972 0x261400683c1077e 0x4c5fb81bf179a 0x3420a841b0842)))) (q (q (q (w 0xd0c1b043bf892e 0x187c3e243c194d6 0x3421084150836 0x1f442a689ba8dc3) (w 0x1b8c503870308a6 0x105420d83bf0786 0x1bfc00683bd0842 0x1f14370801317ee)) (q (w 0x3420a84210836 0xc0403089fc8027 0x1abc0a28b1d15ae 0x37c31f43bf8cea) (w 0x18bc439454d81a2 0x1b8604b83508d5f 0x2b7a387c5cf1579 0x108420d80130c4e))) (q (q (w 0x1c96439800d082a 0x318a3bdc0830319 0x1f3e55f834703ee 0xefa152c2a50471) (w 0x15f44dd439b8736 0x1f8e02086dc877f 0x15cc3928b090db6 0x3421084150836)) (q (w 0x11a42298afc8fd3 0x1b6c2ba87e29123 0x106c20a87251612 0x26ea36dc00d0842) (w 0x1cc436d87d10aee 0xac1de83c30fd2 0x105420d87251612 0x21cc371800d0842)))))) (q (q (q (q (q (w 0x12344e58b06877b 0x173407e441588f6 0x10862ff80fd8b9e 0x17fe07880f90e15) (w 0x1b6e08b81210e15 0x1c9603780750e15 0x199e2978c2d0ccd 0x145e23d851711b1)) (q (w 0xbae512835f05d5 0x1cc64b388e118d9 0x1c9a315c3490c55 0x12321c0c0030702) (w 0x1c9e49588d3124e 0x12ec2f5824302b1 0x194030858a8fa3 0x2c422780a68b17))) (q (q (w 0x1fa619f893c8fc7 0x22ee37d89170a3d 0x245e278845d13a1 0x184110813f0289) (w 0x1c7c1488556827f 0x27b435881f30ba6 0x42c10f8b3d06ee 0xb942e889a683e7)) (q (w 0x1c6438a86a90e96 0x98a2abc593172e 0x181a491cc3d05b2 0x291a1a5c34b0b32) (w 0x2b140cb49278386 0x6d41d4493d831e 0x14c45b141b5868a 0x25fe1ae8baa928b)))) (q (q (q (w 0xdb6298836d1681 0x84a4c2c4fd1801 0x1cb425048cd919a 0x1cb608588db0ef2) (w 0x293a07ec0fd0f29 0x2eba3bcc46b14de 0x4a45a247958976 0x12d24d1cad3025e)) (q (w 0x10dc12049d1823e 0x90610485430a8a 0x2bfa4f6ca91180d 0x14524fec5930ade) (w 0x189c41349c19382 0x28962298a54942b 0x108251ec4690b85 0x59c0d3462d8c5a))) (q (q (w 0x293e2e98b12948f 0x404462c8c50a3d 0x29be09884b494d3 0x29f60328061144d) (w 0x1b861d886e1034d 0x1872545c11f1769 0x12ec54541498292 0x1a632980689517)) (q (w 0x12d2329c60b0a9d 0x153a184c5e50612 0x11e42e984ad07ba 0x22604484408a9f) (w 0x2b8254bc3c70919 0x15e46024aab80e6 0x24243954abd8a62 0x24262b881eb0b26))))) (q (q (q (q (w 0x292a056c0930159 0xaee15d82c106a2 0x14aa160c2b10fbd 0x27d221ec433087a) (w 0x1c3435480e5135a 0x18723efc7031256 0x23844d744a7894e 0x15d42e1872b11a6)) (q (w 0x10e41ec49ad8b26 0x9dc14e40338066 0x3643d5429d8642 0x6e43494a4b8f16) (w 0x1ffc2bd82488d27 0x2afe0fa821b00ba 0x128424d85d318bd 0xc52562c71b11b6))) (q (q (w 0xaae11989990556 0x2666169832105e5 0x3044cc80c3118d 0x258405e88c68183) (w 0x3042f383250652 0x1ea205ec2d30a62 0xbda060c845068a 0x8342a18285006e)) (q (w 0xb4c298823304c6 0x1d92061c0bd002e 0xbda061c0c305a6 0xca61068543050a) (w 0xca413181270555 0x14c400b80bd0186 0xdc52e40bd85a6 0x8d466740c38422)))) (q (q (q (w 0x1b72155c2d30a62 0x30c05e82ab0e7a 0x2f600682d30a62 0x1192061c3f11875) (w 0xaae108800f07ae 0x2032194c0fb0075 0x2f4232c5790aee 0x3cc07d83bc817b)) (q (w 0x1e24015878a8e7b 0x26661068c3e8ecb 0xc562f3861b0629 0xd7e05580e506bd) (w 0x206c44a80ab0f55 0x23ac4c84adf90f2 0x8d602b82350aee 0x2e12475caf51109))) (q (q (w 0xcaa21cc43f0872 0x109c4aa432b85b2 0xea41d18607051e 0x6ba213caf715f2) (w 0x15dc1b641af81b2 0x264608d8a7886db 0x84417982d70779 0x31541814a7985f2)) (q (w 0xac44734ae18602 0x5bc30e48e79666 0x69a0b7c5ed0b9a 0x9cc03e4ae582ca) (w 0x9ce09286da80fb 0x277a36dc5051515 0x74c27f49df83aa 0x13560e684d483a7))))))) (q (q (q (q (q (q (w 0xd7a27fc50f0b3d 0xf7c48b435f8692 0x167e1e587268a1f 0x1b4a15dc1db0575) (w 0x6f43bc46d392fa 0x1de606d8a948e4f 0xa209fc107027d 0x2bb45994029876a)) (q (w 0xd061db8340922f 0x109a089c1e50225 0x164457443b795da 0x23841e28c610e62) (w 0xa1c49e4427867e 0x160455b41e783ce 0x160600783bc850f 0x23f24bec16702c6))) (q (q (w 0x23f62988c65040e 0x180a52dc25314b5 0x41c65a4a8b8bde 0x227254ac147028a) (w 0x1940308643196a 0xd844fc489d952a 0x18fc19f82cb17ae 0x24ac24680271656)) (q (w 0x2d7c381810f021a 0x43623d85191652 0x24f40cb827d0075 0x124fcc42f085a) (w 0xd244804a9581f2 0xc6c18c83009203 0xc6e07c82f88633 0x27940ad804d1309)))) (q (q (q (w 0x47c0f784b9039e 0x2ade53e8696930b 0xa5e14982970aa9 0x141c2aac1c30321) (w 0x58c3dd815295d3 0x9d41254af5834a 0x2254020856d0492 0x22e445e815b0976)) (q (w 0x98c02888870f76 0x2bd407a86ff0136 0x5943f981a902c6 0x7d44a8409b834a) (w 0x2bd608f815a84eb 0x136257bc5df1251 0x91a26cc16709ba 0x2bf6103834f129a))) (q (q (w 0x2652584c6251179 0x59c0a44995967a 0x22e402041498bf2 0xe644904b13901e) (w 0xcc101893c963b 0x14c40f38b850a86 0x24f40a5809a9657 0x2e1421c85a30876)) (q (w 0x70c4e983c5077e 0x14c44f486150c26 0x15d445988ab171e 0x1ee4170847b0ae6) (w 0x2c7458488a1126a 0x1e6458988bd101e 0x26e58488a108d2 0x228404d81b91241))))) (q (q (q (q (w 0x244c45e44399612 0x15040bf49d38732 0x175429882410dfe 0x1dd445988ab1852) (w 0x1040e085730aea 0x1e6445c89d310aa 0x2c2445088bd101e 0x26e21c87b90136)) (q (w 0x26e04d856d1625 0x15d445989e91155 0x125c2608b130ae6 0x26c09b88bd1612) (w 0x10e609b84c08137 0x22ac298824111f9 0x15b42b985751166 0x26c04688bd154e))) (q (q (w 0x2a0a04dc8b9101e 0x46437f49d38d92 0x2c2445046ff8246 0x2c4e0e589909613) (w 0x23da599c2050dfd 0x26c44a84bb17b6 0x1f425a0c8bd110e 0x221c04d88951666)) (q (w 0x27723e8cb41117a 0x2ab4450857d15a2 0x221c04d88950c4a 0x6b445e87d10196) (w 0x11f423f8cb69667 0x56c25d88bc9683 0x3c437f87bb1666 0x26c44a87d101f2)))) (q (q (q (w 0x2d0424746ff910e 0x121c4a047bb892a 0x203a3e8c4b90232 0x7d458246ff8dfe) (w 0x164c17982f5065e 0x13bc233851e9283 0x182c3e345198a32 0x6d615a81b48f8f)) (q (w 0x2c1619a82cf1649 0x2c8649c8b210a31 0x309c18286c7043a 0x8760df810b0562) (w 0x2c860858b210d8d 0xc02270c10b09c1 0x2a6e46f88db1536 0x260a592c54d091d))) (q (q (w 0xf040b44b338a9a 0x18453e863f122e 0x23845d9814501a2 0x1c3438186c90cf6) (w 0x18b440c4169940e 0x15f4410881f0b26 0x2a9c2f58baf0ada 0x104c20e84e68783)) (q (w 0xf061e087f489cf 0x245e0dc834514fd 0x26fe38185cf137d 0x2044183c3070e81) (w 0x12341fd8a0294ff 0x1c0c380892b11b6 0x179a1fdc47b0a2a 0x15a2062c0c7018a)))))) (q (q (q (q (q (w 0x72c47480a100a6 0x210c06281a50356 0x18543078a7f05f6 0x14c45c782410c26) (w 0x15cc40f88210baa 0x1fd404685e90aea 0x208c25d881b1032 0x2a9c312881d0bfa)) (q (w 0x19641e040c78782 0x210e0df8a248bd3 0x2a9c40c8a151026 0x29fe312881d0efe) (w 0x1d063a084ab1751 0x1a5c1588377184d 0x100457d8169145a 0x238457c870d0d92))) (q (q (w 0x5a60df8a070e06 0x1fd43a088119022 0x17a440c8a25103e 0xf0455388151046) (w 0x189440e877f037e 0x17a60638a151026 0x298622e83e114c1 0x12062778481126d)) (q (w 0x207e40f80c714fd 0xf0453fc4970981 0x20425a0c625018e 0x31c3bf88151046) (w 0x28544098625103a 0x4a408caa71032 0x80c10489f10256 0x26f42f18549161a)))) (q (q (q (w 0x1872009c57d077e 0x1b4c11385b90b1e 0x12a64f889730952 0x12a410185a30a91) (w 0x101c1e280130826 0x17403389b10eba 0x15cc50389b50e0a 0x1f042be881108d2)) (q (w 0x6fc1e08aa70bfa 0x189440e80c70efe 0x17a44108a151026 0x1fd45a0881b103e) (w 0x34451388e68027 0x238439787bb01be 0x1c0c38386c91256 0x11a42b98a070e1a))) (q (q (w 0x206400983e707c2 0x1dfc0df85e91042 0x207440a8823018e 0x28544098aa70c4a) (w 0x98c2c789e68027 0xf062f98630818f 0xede1a283b70a3d 0xe02203c3770c79)) (q (w 0x2a4432184830df6 0x12a649c8a088703 0x2cfa2f4c3dd1581 0x12c11d45a58b4a) (w 0x103e032840e8da7 0x1a5a3aec107146d 0x2b5c53e81390632 0x4e00988268273))))) (q (q (q (q (w 0x222a18cc4551015 0x113451744558a92 0x2bc053843308ea 0xbca035c09300d6) (w 0x4a219c2d701e2 0xd3c009427f84fe 0xd761ae8012869f 0xd0646988db0681)) (q (w 0x3ac56a83771855 0x7f434486870cd2 0xaec642444d804a 0xc94131466986a2) (w 0x1dfe1588954864b 0xd244fa85cf1385 0x1f0628f87031256 0x221a3fac1150779))) (q (q (w 0x932405c8950136 0x38451448118586 0xc0c2c2876e9027 0x2e8c0858c0d068e) (w 0x1aa435a847b0596 0x38447a86e50dde 0x24044f081ae8edf 0xa8e151823a835f)) (q (w 0x2a0433985d71261 0x136240ac0e115d6 0xd244c944d989ee 0x4cc09583bc89ef) (w 0x4ce09383bc8257 0x12602580490625 0x1e62025c2db02d5 0x15ec01b416b8dfe)))) (q (q (q (w 0xbac41848198a62 0x20fc19f80130196 0x4c0fa86271056 0x20665a48819040e) (w 0x4c595835f0f45 0x1494120881911fa 0x15dc298862f0a52 0x20c425b861f107e)) (q (w 0x14a63fb89e9106a 0x10d43818be31655 0x23f41e283d91476 0x6b4595481b8aee) (w 0x26ec2c8843b13ee 0xcfc3d1881b170a 0x23f4234801316fa 0x20fc3ca88331032))) (q (q (w 0x14c430f82410a52 0x14a641588310aee 0x1e0240cc57711f9 0x20ac294881d946a) (w 0x90440c8013107e 0x187c41885770a62 0x1f2c1d445298c4e 0x20664e584948f97)) (q (w 0x202a294c5290fed 0x1e2240fc5eb0976 0x10ec5c2482181fe 0x8d611a8b8a8877) (w 0x2dfc08b8615061d 0x130416d85770a62 0x27a42888235077a 0x186403c84b4846b)))))))) (q (q (q (q (q (q (w 0xb6c24385e7062a 0x8d4061812b077a 0x1e62bb853116fe 0x25cc2f284a5061d) (w 0x15dc29889b9018e 0x2e142d189e9001a 0x31a061c07907ae 0xf5c5c285a30912)) (q (w 0x104c4ff85690466 0x3429885770012 0x1e400580c3082e 0x203c51a87fe8187) (w 0x2c04017823f0efa 0x15dc29880c31376 0x4c03c80090016 0x1ba43a440c7817a))) (q (q (w 0x12ec40f80ff18c2 0x150c11f8591018e 0x26ec1e28b01005e 0x14c405e80130186) (w 0x2400589e90aee 0x1d04183407980f2 0x1e2061c53116ea 0x1fe203cc5290c3e)) (q (w 0x141c0c840c78186 0x1e406385288257 0xf5c00740798c4e 0x31e31288a0801f) (w 0x1e40c8c6251005 0x8ce015888880f3 0x24f211ac919169d 0x30c03c423f8392)))) (q (q (q (w 0x12ac18340798a52 0xc3418985e30ffa 0xe542bd85eb045e 0x20dc44888308187) (w 0x20d441f83dd00f2 0x8ac43743078186 0xd4c5aa84c0862b 0x178c5e144a5801a)) (q (w 0x23c25288c911aa 0xc54006817306a6 0x129443487a2894b 0x20fc03c8837092e) (w 0x15ec313882b106a 0x210c3c044a58186 0x129441987951062 0x1e441b86271056))) (q (q (w 0xc1c061883f106a 0x129650f8420860f 0x12ec62d85751432 0x15d407e45298b26) (w 0x179e23d80fd8b26 0x20dc41885291066 0x30c41f830700f2 0x17dc41943078c3e)) (q (w 0x20ec18384b71062 0x2ebc0618079106e 0x13b423c84ac8187 0x224412a80fd07ba) (w 0x12b606187f6860f 0x25dc38a874d135d 0x343ab45298dd6 0x173c11a82e68dd3))))) (q (q (q (q (w 0x214211ac33f0bae 0x164c2ba83cb0a52 0x164c19f80e1046a 0x164c2528b8c846b) (w 0x1e7c1af87fe894b 0x1d061a982f28a53 0x29ba321c6430a31 0x3f427683dd08f2)) (q (w 0x1ffc40282551122 0x30c03c861f101e 0xf2c5274255895a 0x11e62c9842101fa) (w 0x179c3ff44ad8f1e 0x20044b8880f0eaf 0x30c03c8781900a 0x1d041ab407984aa))) (q (q (w 0x238455d42558196 0x200a1abc59311a6 0x1e6061862500f2 0x2b0a061c22310f1) (w 0x1dba111c7a901f6 0x134c0c64741946a 0xddc0818ab689a7 0x19ec1d38bb3028e)) (q (w 0x1cd4198833b0d92 0xbec03d85c70f96 0x2512198c1bf08d2 0x1c341e286a904ea) (w 0xbc3ac427592ea 0x14c447e8c6509f2 0x2a2c1db433b8aee 0x1dbe1b08a9a89f3)))) (q (q (q (w 0xd0639583410e51 0x1f2e09b84971461 0x1de63d28a770ef1 0xb9a3e5c7cb175d) (w 0x1a9c606830306f2 0xde6165810b0d66 0x8723fec33f1745 0x1ec28c869d06ee)) (q (w 0x163228cc1bf05f6 0xdd428c481f8bc6 0x1b1c2708b211272 0x13860df82fb00f6) (w 0xe8a411c3751609 0xbec03d821d0272 0x1ad433d814509c2 0x6fc41185190e1a))) (q (q (w 0xa4c32b41398216 0x164c2ba8a3c843b 0x1af434b429390fa 0xddc1ba82b3004a) (w 0xe8c1d482e705ca 0x1c0436486a911b6 0xbec03d851d0e1a 0x1132270c4690596)) (q (w 0xacc1cf82b103f2 0x113635a82fb00f6 0xf9608783e50941 0x181c57c85970efd) (w 0xbec03d84a18566 0x195e27784f1067e 0x1a44335800301d5 0x1cbc2d885c68007)))))) (q (q (q (q (q (w 0x6e43a5844d0006 0x1ad42cb89f718c2 0x1aa417382e5004a 0xa075c33f0596) (w 0x1a642088a6b0372 0x1ec27884ef01d6 0x9435a86c905f6 0xb2c35482e705ca)) (q (w 0x17bc4e04003867e 0x16c628689a281d7 0x236c17383e50221 0x1cd439486a90006) (w 0x4464d68293079e 0xd8408780250c7d 0xb4417282e7194e 0x1ad435489d90606))) (q (q (w 0xb4616582fb00f6 0x195c34b83cf0d79 0x278c4d782910566 0x1cd43a782930b96) (w 0x15d416886f90e32 0xbec03d887d0b26 0xa4e2348881067e 0x6ac0d281cb0141)) (q (w 0x18543078987018a 0x2e3c12085d50c26 0xbec10d82930a62 0x2f3c2fe84bb05c2) (w 0x1e2403c862510f6 0x3140d540a18af6 0x1854307898700a6 0x9043558cc70c26)))) (q (q (q (w 0x1e417d8531171e 0x15ec25d862510f6 0x185408d8a1280a7 0x2d342b48cc70c26) (w 0x442168c4bb0af6 0x11a4440833f0596 0x172a088c87d10d2 0x138417e844d0682)) (q (w 0xc0fc82e505ce 0xb2c17d807b0d52 0x21a42c98469067e 0x2afc29d40038aea) (w 0xc36c8719081a 0x15ac1ee88f1079e 0x14b408885ab052a 0x15d43d481c305a2))) (q (q (w 0x21f4149859310d2 0x2f3c23480a100a6 0x220403c82e10a96 0x1e24312887b0bfa) (w 0x92a001cbaf0af6 0x10342e5805d055e 0x7d41ab86d10e56 0x178c52983dd1696)) (q (w 0x23c2c6822b062a 0x15d4434895f0f52 0x190443d84690b26 0x1e2443e857b0026) (w 0x4c2fe85210006 0x187c44340038006 0xe4ce800300a7 0x1fd2050c89b0bee))))) (q (q (q (q (w 0x31ec0d281118236 0x4c06282cb0156 0x148430a86130c1e 0x225c298824106da) (w 0x15ec03c82fb0142 0x17f4444878d0006 0x12f45d740a18c4a 0x31c01587651112)) (q (w 0xfea050c0030142 0x1cc40fe8687180e 0x28a407382fb00f6 0x13c441640ab867e) (w 0x1c0c2b3851506ee 0x16fc2de80ab0d82 0x17bc2cc85930b2e 0x180c57c86070082))) (q (q (w 0xcfc17d807b15da 0x7e62e28c068157 0x11a454b8c7107f6 0x236c2c2893f0082) (w 0x28a405587430e92 0xbec03d82cb067e 0x2ae001847b00f2 0xbd412682d50a45)) (q (w 0x264408a83bd040a 0x1db403b81cb177a 0x23d406580fd09d2 0x1d243a6893f1272) (w 0x24ec1d2422b88f6 0x1d1c1bb87af0372 0x13b42788a6d16d6 0x164c2df85bd07f6)))) (q (q (w 0x180c30380410bda 0x1ec290822b15da 0x17f4313801b05f6 0x2ac009800300f2) (w 0x2d52115c57b0142 0x3f43d78747103e 0xc23d85fd0a42 0x4c115832f068a)) (w 0x55c0a10156 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,32040223829836485148057604),(1,1121523312150347800),(2,7969754636150751002757),(3,1805979735667294212),(6,163),(7,1031444175261311109),(9,1474612),(10,119860593524871),(12,119860593524883),(13,12886237208),(20,51177306289150289321057413483997577222),(21,16979255381),(25,1613965),(27,1044961022799282325),(28,8707908163813707972805),(32,761166618121920597),(35,16643784768),(36,104465886683271),(37,66196437080656958865965203),(41,16711123028),(44,126457663250599),(52,19948161548430509430849540),(53,67706339872994892100804743),(60,16711999542),(61,1491011),(62,1207024624592855044),(68,71334740861516989099909253),(70,6235476935654773530676),(71,815247201408360596),(77,138546787311701),(79,8301967182757513920662),(80,9187518997880365645848),(82,1135012671898681500),(85,5050891984291182819248911944261656),(86,7674638256168252833927),(92,1531270604228059155),(93,999901932352151702),(94,127008962437301),(96,864776898751397949),(97,1121521665903616084),(98,9224389968030521000091),(99,138555176222816),(116,31133049881308641494245398),(117,4612122919274396909628),(118,207993875794555024665588318212),(126,68726255427666),(127,136901479833684),(134,170158797699039872445873782158025629630492),(136,10268893316),(137,6287759928510736227634058669236230),(149,986392782737481878),(153,100615448477828),(156,20771337609743961747483298239158099989),(159,3800277004653611393031),(164,8486502193432945229981),(175,292766962805800977),(180,309517049934616048954136518681),(181,138550612819992),(182,9224227824150620029075),(183,108207052065629594322788422),(187,136904230830144),(191,936835044424687751),(196,995384038536683655),(197,6678505071188846551193),(200,16711483488),(201,103064763508823717417771046),(202,1139514621721690274),(208,7010614031154278482062),(215,37780887443024900887027720),(218,1441220604597608465),(233,1013423728363749521),(241,102767882208768708227801170),(242,548888),(243,623993416772076007855203000468),(244,1040449722765156487),(245,1657393389127606289),(247,123709488152729),(248,8302034751047588880529),(249,2089328375840462830992616904319001),(252,17614238573116594265094239237217361926),(253,1315079681447600132),(254,1315106069726666756),(261,99517413433477),(263,8707908163811694452869),(265,810742502202318980),(266,1477236208819634246),(267,564565946586915683115210031252),(268,1026919682631049348),(270,30830043654138991824936964),(273,815233455163605020),(274,131407076188334),(281,1139533865389129813),(282,4612140928723359014937),(283,591805464999363113123472277638),(284,1035923583082487942),(285,1035927981531652230),(287,5111724359635903807229822470619276),(288,9298203974172413337733),(296,3910993502292410744876),(298,448188097840504141970722693141),(300,1711554783766814797),(302,3800421137435417001991),(303,12101532543344930578500),(304,968361891083747464),(305,102266259734690),(310,762659319474357768217977626628),(312,13577272056596035665965),(313,824242854582845526),(314,3936420487164211529465406105613313745715666964),(316,7084252354570109820981),(319,869298643609600052),(323,14020390286112150470763),(326,1657381842846081063),(331,13208337187766832455727),(334,105016045478050),(336,3579091735399373602836),(337,1035932929870848134),(338,569519520206528565907847037062),(340,549711874340239876355876110484),(341,76473007717344430653874309),(342,16040902799),(349,66498041319243261519470732),(352,33615742043148493237809272231380468896032625139756),(354,864795044183654568),(358,2150158270771006118239079124811820),(367,837769598330101906),(372,11363649242107861958661),(373,4612068857384620294164),(374,96725429056282854917668884),(375,31435871731111196889497625),(386,19647332212727234408218646),(387,7969961782488666480725),(388,8191322751510859112615),(389,56825896815999337094086789),(396,15436669071),(397,846776246755074181),(399,155039394127890),(402,1130507421997170850),(403,549711270947254737214635131022),(404,59244043621148172366184581),(405,860288146155643045),(406,1031424932129874068),(408,18279075704752394810783863120121241620),(409,122113314174702019078783005),(412,208915598368797),(413,1121523316177674409),(421,208915598254109),(423,1031430430090666036),(424,869298643609600157),(425,851279847053607069),(426,32039670540121858879045636),(427,15385147564608570490916),(430,139101174472756),(431,68725181423645),(432,14905446628856175190060),(434,3023169),(437,1135012671898681519),(439,1139510222534189209),(440,8560320698774472663204),(444,8681180827412480528035263201615892),(446,7121298999746992775313),(447,106115691282594),(448,4561042818328967511978927799804418771594035204),(450,1130509071734243476),(451,779215654804922503),(453,100617461874836),(454,29319587432472643373269009),(455,12819202210),(461,4694451154981720122096879808084199672020934678),(462,463924094242054226),(469,196269604249682),(473,1035946675980648595),(475,517287690242321588260864942443869596024861),(476,423386195876323335),(477,1031423831812808851),(478,9798992004),(479,76171514145718918536790185),(480,138005354119360),(481,124804368744580),(489,262474421489161483201370275844),(490,812186592599971418776158175302),(492,13691822212),(493,96718677692073663508422681),(501,3837386685925652897799),(503,8191327264457945718919),(505,16980574304),(506,824254400864469145),(507,126457663250566),(508,3579051200253008257049),(510,702645111263600673),(511,9187519003380944281752),(512,68723839180832),(513,871612556682188534181429190676),(515,117571946960034927953240108),(516,7121289985950399873177),(519,12101532530699741110277),(520,15053020595190753755202),(522,463918596079878212),(524,864775251229179968),(525,932334193106534532),(527,26296350433634148407255060),(528,14020088505353288589397),(529,999917878962077849),(531,126039077015468331470692405),(532,1711436586065436741),(533,37783433354946639397535773),(537,103366240968851),(540,123159866687513),(541,9187519006130193408196),(542,8302034751047588905101),(546,1657381843852976176),(547,761194658957279365),(549,68010194893611054185111712),(552,8486475169637499846790),(553,229256563826773),(554,71335183610391405943095382),(556,68009752131199995640807559),(562,15638257893),(563,15053020599039849799746),(567,53330676531217),(572,68726456885333),(576,436899197473046560),(580,119861130453138),(588,6288121451134050686827150770102322),(590,92368640942129),(592,7707625166437311091206680299929649),(593,1126021966526398639),(594,4612154448319676129305),(595,9224444012877531635902),(596,235851754250265),(598,8412399913481372606488),(612,1531276106215890964),(613,3136315823437887479837),(615,136349105725449),(617,5111721884058499449252898944483468),(618,869287647083921543),(619,120410953269398),(620,1126023616599310493),(621,16778911919),(627,138553499295951),(628,193520556580881),(629,138553499295900),(633,32040076422541273222185026),(635,1391681012521934877),(636,517287690242321588260422166542354946981917),(639,968387732090126486),(647,436896997912608790),(649,32644834412686027782586416),(651,26297272838395678129823769),(652,7139670653093377641737159323254809),(656,9298280536465791688873),(657,837766848812695697),(660,92369446740021),(665,7121294493398921978018),(668,215427259534881771005071794196),(670,136904633532480),(671,1117016417478754461),(672,8560320698775747829966),(678,14942245541958624911366),(679,886432171481282662989499785299),(681,65287897906426778783719557),(682,8191340761509577040022),(683,4612149944718371233828),(686,562997787881807901),(687,619042261483807790925434208406),(688,13208364209916567248966),(689,124825649627337670324174870),(691,11806479192865823432752),(704,981897982155833478),(708,1117016417277452433),(709,8376892688969767052951997208797193),(710,1121523315976298665),(711,138000387637410),(719,1878058225996832804),(722,1139531665762648237),(723,138554371768524),(724,138554371571884),(728,1040450275608117380),(732,131407076245678),(736,1585326998728089632),(738,14647097636781151133702),(746,136904701681871),(748,468427692258361352),(755,68726255444053),(756,999917324843245639),(762,139102919516317),(765,515041091276020755919761637440),(767,7896021699202881994838),(768,186922681139219),(770,15827698275141298602004),(773,33551491928950896100589612),(776,136354475253825),(779,8412526031313100775445),(789,4612068869479248314397),(790,4612172464368661602389),(793,1751936540138848260),(794,8191210140627708854419),(795,1769950938648330244),(796,11363577184513824161817),(797,1531271707766267929),(798,1751958533056086060),(799,1823994134176776196),(801,7139670653093377646226462816124932),(802,7748447747163028619411),(803,1878069768117198868),(804,1004359348262723666),(805,14610298737421724516418),(806,21542740000),(807,1445714860993806384),(808,1477237857079926792),(809,59485062437019035182294596832415137836),(810,59489890207579535826670932935758250000),(812,136903762034840),(815,3481873),(816,202317321011297),(817,999917878962077875),(818,31435023095294520595759112),(819,886461786031288140784654999584),(820,4462608014786254092587878518456456),(822,1441187618913198097),(823,6752314572629116993681),(826,3449113),(828,3514649),(829,3547417),(832,3514653),(833,3547421),(835,3252517),(838,3252519),(839,730469250420861735095045865478),(841,4612235510914549817373),(842,14499618272979467206722),(843,1783483730447679532),(844,14942340130748496445506),(845,4612172462718186045500),(846,1842030525603495980),(848,1589839391965487124),(849,1044962122512515238),(852,3547445),(853,1121523316177813670),(855,1013416028829433988),(858,3547447),(861,3837238055041308459025),(868,3547457),(869,3252549),(870,3318111),(873,1035927981531652233),(874,3481929),(875,2941257),(877,136903896260761),(878,92368775725188),(879,8560329677933764706449),(880,4503172834296305406182343509754001),(881,80273342496852),(883,136349710737540),(884,127008694263961),(886,9298203974172413624452),(888,3121509),(891,2109625640725028670359478737354774),(893,1540287703248683030),(894,864771401797632064),(895,138550613057660),(900,19647258394216945212899348),(901,963850593599782998),(903,208915598712915),(904,15385071003414905397316),(905,3449189),(906,3481957),(907,1044928031409627173),(909,3383655),(911,3481959),(912,7707625167042290613441295746039828),(914,7895967656007152246870),(915,436884899660726289),(918,1022608598670675382811293573145),(919,3481969),(920,1878069768117198884),(923,2150158272886700103058920860459014),(924,684627416702812184),(925,1008886589873487968),(926,99516339626118),(927,972865490711019541),(928,4612077878327904739353),(930,11806479192864883712025),(936,815247201609728157),(938,15089733919008555704326),(939,92367366168663),(940,76171514145718916993065096),(942,1261038133911388167),(943,9335047910077265846336),(945,13208337187768711438383),(951,8377635453899626740896543600377878),(952,1076464776828543126),(956,475416126771611206299850842134),(957,56825896815999337094086801),(959,2150158270771006118245676664365100),(960,15302574248),(962,562164749188525324883156363724867061825540),(963,1031448572636463213),(970,1121523315238051993),(973,126456722956352),(974,111527465611576749402406934),(976,463926293265309781),(986,37782769240641937435271221),(989,12544263398417475207174),(991,3800421139084684238868),(992,37782510914157413711216669),(993,563005485268566048),(994,136354073264332),(995,59485062437019035182344139726851096620),(997,9187518973136522108953),(998,837764099563708551),(999,14020912673430744506413),(1000,123709487784083),(1002,16644866153),(1004,195719848419405),(1006,1031424932129742981),(1007,1589817401732931613),(1008,16644841536),(1009,7637744768020833730696),(1010,119860593524904),(1011,15717068780756244143063044),(1012,37781330218939061262123040),(1013,70126220951326327857029282),(1014,136904499298368),(1016,7969961813278951940243),(1018,84122774061188),(1022,11363757335096324431892),(1029,16913186940),(1032,8560158537849054044296),(1033,562996686692458521),(1034,3136185203104231399446),(1035,1391667815899611156),(1036,180875367579668),(1037,1544941850216539603841002426369198717343475523472167927868),(1038,55011733165660722180833333),(1040,136901479268376),(1041,4611978784842451255318),(1042,32644834507279763107266628),(1044,815249950523097250),(1046,37782953658532082238308398),(1047,824256599887724694),(1064,1531279404348096532),(1068,1044961020249284777),(1070,7159948112750666827515162131636233),(1072,824258248953725061),(1073,12282380454),(1074,272378244514514778272236494870),(1075,3800466180030907809814),(1076,563005485268607005),(1077,623991905946860888497117528197),(1078,1589817402269605913),(1081,136349240836228),(1083,1031427680908943508),(1089,28317776302989068642130713966038496449290116964356),(1102,123622995615119366364069913),(1107,881501563393400308432514744324),(1111,1387177408666705956),(1115,1711436586065338397),(1117,31133418915285253828640790),(1119,1540287703718486098),(1120,12618036870511105556559),(1121,9260828528287299371040),(1122,3579028655863706599444),(1123,104465887043734),(1124,846776247090651269),(1125,1540282755446382614),(1126,445709195115306919975552450692),(1127,14021056788619290386500),(1128,68726255427620),(1129,3416421),(1131,76472675441733133644497041),(1132,11363577188362450542617),(1133,3383639),(1134,6287809439765484010379097906970646),(1135,3383607),(1136,3416445),(1137,1067421837673594912),(1138,4612235516962065334352),(1140,131401304367238),(1141,16980574422),(1142,10330568524683647590420),(1143,3468379716618840866835),(1144,37782769240641938240618564),(1145,1396149973036736534),(1146,186922815889428),(1147,118761685926041),(1148,74961665921328464109158536),(1149,423386199433068564),(1150,8560329707621384003716),(1151,4612235518062315241552),(1152,11363757328498918924313),(1153,11363568183911840456729),(1154,8486502177489288429718),(1155,79170474549257),(1156,4612149944718908203025),(1157,1711436586065338413),(1158,13208337187768913027151),(1159,463926292795531286),(1160,131406807842994),(1161,16711123008),(1162,32040039506532928642973762),(1163,4612122911576070422557),(1165,1855536379099480096),(1166,16980574272),(1167,16644014144),(1168,1015872),(1169,7121267466852751392918),(1170,12282282134),(1171,999920074092650643),(1172,12282380438),(1173,3416405),(1174,960734561463297070718536327172),(1175,128105990357056),(1177,228704928792608),(1178,29319661241973535297241117),(1179,3579091736498885148704),(1180,3514721),(1182,5111711971772587458231506138464396),(1183,3449173),(1184,6678523076788779540581),(1185,12282405014),(1186,1121523316177797284),(1187,16644882537),(1188,1035927981732978822),(1189,707149264204234888),(1190,869296994543542434),(1191,8191061518541202309262),(1192,11363577185613537116185),(1193,3023207),(1194,262470492037476332793191841836),(1195,824256599686299783),(1196,103366241001619),(1197,70126183859670450447646854),(1198,614084758006532751171349880980),(1199,689132662241525788),(1200,103366375415956),(1201,12138426031493557567526),(1202,4612140928723358785553),(1203,3416373),(1204,13134568226422474448981),(1205,2924885),(1206,11363577191111095369757),(1207,3726679198787932004381),(1209,105015642783906),(1210,3579051200253008281620),(1211,3514709),(1212,1391659019605147668),(1213,106115154460822),(1214,927853683961716870),(1215,1067465274826399925),(1216,2941285),(1217,1819512527466643500),(1218,1013428127484100761),(1219,84122774044756),(1220,10939973686),(1221,7084351412871190749207),(1222,12282257558),(1223,4612235486722340921369),(1224,720660062952104071),(1226,3456759802611396243640586916833859183545827332),(1227,61146678563865985865969347980081709100),(1228,9335083949869669720237),(1229,463918596079403028),(1230,16710795328),(1231,1927609364018274324),(1232,14966948008),(1234,591805464999363113123472277637),(1235,1711436586065633340),(1236,3579051193653321211912),(1237,4612235490570833117220),(1240,3449161),(1241,11363577191111229612061),(1243,31435650401713008331194376),(1247,194072191590460),(1249,4612235510913610252320),(1250,1387141674270367780),(1251,13134635782615975370788),(1252,100617461989524),(1254,68007870329103000978653317),(1255,9224407986827143938201),(1256,999917328870719641),(1257,71946615430129342627036802814136549405),(1258,118209647976595),(1259,9335097462319832735908),(1260,1396149973036736550),(1261,1139514621251829917),(1262,436895897662783508),(1263,8117414155484079988869),(1264,2531609),(1265,1711436585125765173),(1266,972865490711134341),(1268,136904701681880),(1269,3514711),(1270,2150175607069896720337866682720260),(1271,137454927200439),(1272,824253301151514774),(1273,3984965147614192730144),(1275,4612172460518827065376),(1276,343039356096065244229504787093834630758533),(1277,1026926273861558336),(1278,1603350193733673028),(1280,31435023104301719850500104),(1281,1540282755446382662),(1282,19647332235247982129446932),(1283,23623114784),(1284,193520556580889),(1285,32039855025580842439712786),(1286,4612235510914549776416),(1287,126458199326803),(1288,1044962122310688903),(1291,3514697),(1292,186923755413524),(1293,186923755413586),(1294,810733705034899477),(1295,3121493),(1296,1013431426018943123),(1297,14021056788617746677780),(1298,563005485268770848),(1299,1787965337157812228),(1300,562996686692458516),(1301,124807187701924),(1302,14647012062339038109700),(1305,3579078225700204052500),(1306,562996687028002841),(1308,3837359660480470450184),(1309,1878069769795043388),(1311,186926976639044),(1312,103366375415972),(1313,139100368904339),(1314,7084360464604760547353),(1315,8191340761509778399374),(1316,1040433780048076967),(1317,7895909108658213396501),(1318,7674552683927042113669),(1320,1031424932129906845),(1321,124806717800596),(1322,27918082080),(1323,881516073602648979636755275844),(1324,8191210148874247389329),(1325,1135012671898640540),(1326,1031423832416747653),(1327,1441220604597878829),(1328,3837386691424822001696),(1329,131403921899695),(1330,454916894383194144),(1331,99517749108884),(1332,5571353603406752325652),(1333,122113314174702019414515744),(1336,3579028655863706583048),(1337,2150158273491163044391430960373764),(1338,1531332180906229780),(1339,864776896871931929),(1340,1031427680908771462),(1341,12819169334),(1342,1787965337627672585),(1343,123159866179671),(1344,3136315805293932101652),(1345,53171269989667405922270528087676682269),(1346,9224407986827613700246),(1347,15973703870),(1348,186930197864530),(1349,208915598630972),(1350,71946493676246669305866396131615981574),(1351,1657385142991847469),(1352,14647106643980540108804),(1353,209464146591841),(1354,7969808684294551576709),(1355,186922681647181),(1356,19647258394216945212899336),(1358,10330415389651463372805),(1359,16711483516),(1360,1612345298226176038),(1361,12618036868861837647879),(1362,13134550210374361849892),(1364,136896379150433),(1365,62870636635070971340005509),(1366,136904768675993),(1367,85772108734599),(1368,62870046267194771252543621),(1369,972861642084778017),(1370,67707446749699107198189704),(1371,262463237744553761984097697801),(1372,186926976639058),(1374,1040457422433755271),(1378,1022627332334852472087108960310),(1379,104465887043719),(1380,8191075030989150511246),(1381,37782658398028115705462816),(1382,12282380441),(1383,12282405017),(1384,1135032458745126981),(1385,69823657410009289765077124),(1386,1396163717401862163),(1387,1396149973036507155),(1388,136354408882380),(1389,8191322747111268819079),(1390,1008890439305035872),(1391,9298122882436387487794),(1392,93702598165046504173256710),(1393,12545173125540996358164),(1394,8191210155471317213326),(1395,138555109933121),(1396,986392782536122518),(1397,10330559516384881221654),(1399,208915598377019),(1400,136353871487108),(1401,11806353092076257116189),(1402,972895727750684808),(1403,16845824150),(1404,208915598417979),(1405,1589817399853654021),(1406,70126147015728496335175842),(1407,13134568226422474448964),(1408,108312969494662),(1409,486445940870750225),(1411,1477237308465479748),(1412,16912449632),(1413,186923084324932),(1415,1139547059999326365),(1416,53330676514833),(1417,84122572824711),(1418,1044962122311327951),(1419,1004420928095387712),(1420,14429905077),(1421,13577366645385034596400),(1422,1581180),(1423,138000857333908),(1425,8486502191785355919566),(1426,122416283404802379166720006),(1427,208915598770267),(1428,3579091735399373209620),(1429,2810232854804609451967149870684467819342700692),(1430,6493974569610130817159),(1431,1261025489527685127),(1432,1531270608053313561),(1433,2150145887743171632728846970822662),(1434,13134644787616005505101),(1435,1657385142991724561),(1436,137454927142975),(1437,120411020517526),(1438,11437445232199360462895),(1441,1013428127752831126),(1443,103374594950219900188172295),(1446,1121527164670107874),(1447,14020088513050138124341),(1448,131407277514886),(1449,23623114846),(1452,92369245626500),(1454,972883632652992660),(1455,3579091736498884837398),(1456,1540298698834763798),(1458,4612122919273859874848),(1459,999917878961578119),(1460,31435650401707508222795784),(1461,4612240021110173220910),(1462,15089819494550180372486),(1463,118757524643975),(1464,196819494387791),(1465,4058752123909030936608),(1466,136904567357609),(1467,940872212810493491212571754525),(1470,29319661241973536102719517),(1471,9187550532977523703905),(1472,1062977070912282788),(1473,5903665252851260727429),(1474,1121526065091354820),(1475,6457112614906776092808),(1476,100616589467780),(1479,1121527164602982497),(1481,3800484189481279455252),(1482,1031423832416821381),(1484,436899197472735254),(1485,563003284903133216),(1488,1126026915805282482),(1491,1585320400517308441),(1493,138554371571901),(1495,136904701575337),(1496,8560113505701406646407),(1497,10330613566177009647636),(1500,2924853),(1503,999917878962176135),(1506,193520556285977),(1507,999917878962151559),(1508,33249445004552116728627268),(1509,8560329705974331129990),(1511,1121515609998917656),(1515,1878069767647412269),(1516,1116979029519540358),(1517,116010624778388),(1519,30830043577577798159613956),(1520,8264843990133075779605),(1524,1747451633954234372),(1532,262470492037476332790507159556),(1534,85765463941141),(1535,71939646596761015184359593),(1537,6247229765882061438279230744051718),(1538,8560329705974398263431),(1539,119687567288493311217205314),(1540,9224444015624163000482),(1545,13208422760010325221414),(1552,67103426665348848495566983),(1553,67103426624814251550908551),(1554,7969961814378463568008),(1563,13577290084189959888913),(1569,12752183459),(1572,56826646992936343495517341979530248214),(1582,12544812874406124208152),(1583,886453928013460644046087569431),(1584,1711436585125814325),(1587,435612606965043340591911241923478046261254),(1588,756690507694350397),(1590,14020912673427993042980),(1591,111225160369684151410352161),(1592,1540278906819895303),(1594,13134550211474074664996),(1597,88520954478620),(1598,92369782513692),(1602,6494042131851214160008),(1604,8264848494286016135264),(1606,4848065414793214095374973951721618),(1607,1031427681043259561),(1614,767611684168092490135570333702),(1615,58035376132518366397120576),(1616,6678405983748827086872),(1618,9335178522163913654445),(1619,11363649248705133297709),(1620,3136189716049103593478),(1624,1008906931979452512),(1625,981897979001675909),(1627,32039855016569794759639046),(1631,46246947236024010383204373),(1633,136351724003460),(1636,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722622 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b40e187c10f49 0x4c0628419034a 0x1854309860f0a42 0x212c2988b8f0482) (w 0x11ec055846901fa 0x189c2bd807905f6 0x2ae05080030bfa 0x902062c33f1621)) (q (w 0x17f407e888b0a62 0x2cac40d843a8457 0x8ac44585310dda 0xb2c56f857b01fa) (w 0x1e451480cb0bfa 0x11a44238013067e 0xc0c38b89c48457 0x28ec3a786ad0d52))) (q (q (w 0xb2c2e7848b0c06 0x54c080822b1452 0x3143b4807703aa 0xcfc56f8a290196) (w 0x15ec03c80130596 0x62a062c8470bfa 0x7d43d587690dbe 0x15d446888691606)) (q (w 0x17f4290888b0b26 0x2ac42380c50af6 0x284313801b0006 0x8402180688157) (w 0x299451c897508fe 0x114089402192de 0x11630f880a8087 0x14441ff40698156)))) (q (q (q (w 0x12b2034c0690142 0x2ab419d878f0aea 0x28600180690af6 0x284055c61f0f31) (w 0x286034857b155a 0xb2c180804305fd 0x1d3c062c6b50087 0x284009833f1452)) (q (w 0x1e40018069092e 0xf145c28c5c8227 0x173c06286ef091a 0x44c63086030b22) (w 0x284009833f1452 0x1e40018069092e 0x173c0f1878e8227 0x318430185910b26))) (q (q (w 0x78e19f86ef0e9e 0x16442c98b810f1d 0x251407e878e8457 0x24fc2e7848d078a) (w 0x7d41158c610e92 0xb2c0f186a905ca 0x15ec03c8003067e 0xa120c0a10026)) (q (w 0x11242e342938796 0x239428f84f5073e 0x1b341498b0b08ce 0x1ec65383610d3a) (w 0xdd41bb879305f6 0x1d2c3978749127e 0x8ac630874d1272 0x78c35482e503ea))))) (q (q (q (q (w 0x125c19f81130596 0x1e3403c800300d2 0x284009857b0c4a 0x994000422b8482) (w 0x25142a184370b52 0x7d4115878f0a62 0xdd40f186a905ca 0x28a4073811306ee)) (q (w 0xb2c2bd85fd067e 0x1e405080130006 0x1a43ca80ab0f26 0xe31387828003) (w 0x603487950002 0x8cc43d40699006 0x2ae000877c8143 0x44e0da836503d5))) (q (q (w 0x78e6108c230d55 0x179456980f9042d 0x1a63128068842f 0x4a115c0010ff1) (w 0x43ff423394ae 0xa4e00088008483 0x902115c6270455 0x17f437642418bce)) (q (w 0x244214ac5770a62 0x1224168c5b51052 0xe6400d80010426 0x1a45c785310456) (w 0x18640f14213882e 0xb7c2448ba10c36 0xbec1098257041a 0x440348b8f00f2)))) (q (q (q (w 0xdc44a241e3882e 0x8dc14a81e30427 0x2ac000807905f6 0x1a45c785770a62) (w 0x14c42bb8b8f134a 0x1a4000807905f6 0x8de179801283c7 0x78e00081e31009)) (q (w 0x150c4b381f51389 0x171c1d485910d82 0x78a14ac49d08d2 0x2d3a0f1c2930482) (w 0xd841804241938e 0xe6400d85b08527 0xbf60f184bb0456 0x12ec08f89e50b61))) (q (q (w 0x8ac1cc801b0156 0x85a055c1ad03c6 0x44f488f70a1a 0x12ec11583990036) (w 0x21f210bc1e3023e 0xdcc5028acb0c2e 0x72c0e1861d093a 0x42f589e50ab2)) (q (w 0x8ac19f80790596 0x12cc47b85dd0026 0x78c08f84bb0a1a 0x72c397829485ff) (w 0xb417281550d4a 0x16ac4a281f5006a 0xbfc2bb8b8f001e 0x14342f084b307da)))))) (q (q (q (q (q (w 0x12ec034800111ee 0xb2c0f1811f0db6 0x4c115833f00f2 0x1df4055821705fa) (w 0x440740698002 0x69a000c61f00d2 0x1dea034c097072e 0x58c034875106a6)) (q (w 0x31a440740ab81e6 0x85e1f8856a83c7 0x16020f1c1e30ff1 0xc1c407422b802a) (w 0x200c30f87ff100a 0x2ebc3c08577175e 0x137411542958aee 0x8aa17ec4e31442))) (q (q (w 0x189414a40198032 0x44e08987a88457 0x25f40c7807f08ed 0x8ac2f5418f8012) (w 0x15dc29882128457 0x409b86588427 0xcec40142958456 0x8ac0098295096e)) (q (w 0x23c10286de852b 0x27540f4873d077a 0x25943b580130af6 0x200c11584b70002) (w 0x31c2ba84a50f5a 0x21ec42488970c3e 0xa541158001096e 0x8ac21c800083d3)))) (q (q (q (w 0x21ea0f4c62503d2 0x12dc42342958c4a 0xb445a642ff9092 0xbe45298bdb06c6) (w 0x7a631381e885a3 0x8ac000813714fd 0x239218ac1e90a22 0x219dc4ef0bde)) (q (w 0x1ec0b443418f96 0x1ffc54f816985f6 0x1e400081e91012 0xdb631383658ff2) (w 0x2dfc1e18231042d 0x301426042178af6 0xb4400943718e7a 0x16d404742d1801a))) (q (q (w 0x157a1f2c3710787 0x1cf42608613025e 0x176c2f185e10786 0x1444115813707ca) (w 0x7a41b6857b0026 0x85c26043c38002 0x409b80fb01e6 0x7a4288822b0026)) (q (w 0x14741ab8702842f 0x222c27684690aea 0xd9c253861d112a 0x96c0fa8bff065e) (w 0x23c5298a6705e6 0x2dfc2ed85e3042e 0x8ac00081bf0786 0x15ec009831503d2))))) (q (q (q (q (w 0x178c602425b86da 0x21541b38c9f05e6 0x4c16881f511a2 0x211c422836d0af6) (w 0x69a168c627062a 0x60c0c48b1708ae 0xd9c30684e50ebe 0x2f242c8859310aa)) (q (w 0x85c2ed852d0b56 0x27ec168873d06e2 0x212c2348575108a 0x409b825b108e) (w 0x189c0f485110456 0xdb42bd8013062a 0x14c41f28b8e8307 0x14441158001026e))) (q (q (w 0xdb42bd801303d2 0xe5c04741838306 0x60c0098615042e 0x4a047c62706ca) (w 0x2b441fc41838a42 0x6262348869110e 0x22ac10bc16910f9 0x60c03c8189114a)) (q (w 0x7a41b6861f0002 0x1ee43d981688313 0x403c81890f52 0x6260f4808f0c3e) (w 0x244c0f4c5750949 0x6243d2884b108a 0x41b6861f0306 0x2e12047c08f0c4e)))) (q (q (q (w 0xe62bb85310072 0x60e26f84e50031 0x1d8407084690719 0x27841744189908a) (w 0x8ae06e8065153a 0x1cb212dca3510f1 0x236434f88df0932 0x263a168c2cb0a2e)) (q (w 0x7c003867f063e 0x5ec0ba8103020e 0x19e434081470282 0x1ec48083490d4e) (w 0x36403c82cb05f6 0x1e00081b3011e 0x19e44bb89390805 0x15ec40842e98002))) (q (q (w 0x174033880f0eea 0x2b42033c61f0002 0x19c4d483c5128a 0x25b44a8885503ea) (w 0x1c44382e90d4e 0x187c03c82cb0366 0x1e047800101b2 0x19e422862f10f5)) (q (w 0x584127831d1939 0x19f4345807d02f2 0xf3451686370cb6 0x12542e7847d0856) (w 0x41c0d880670c56 0x6bc0a181470206 0x36417d807b0a96 0x19e434f88df0692))))))) (q (q (q (q (q (q (w 0x240435389770d02 0xb2c30f8007018e 0x19e0008079011e 0x93c18e8bdf13b1) (w 0x28b40ba867d02c2 0xbec03d81070276 0x1a7c46f834901b2 0xb2c48086a70d02)) (q (w 0xc0c10e88f280fb 0x11f423f802300fa 0x1ec2a5862b092a 0x1a7c46f80d905f6) (w 0xb2c48086a712ee 0xa540008079011e 0x187c00380c700ce 0x19e16e8910800f))) (q (q (w 0x277203ecb8f0a62 0x187c0df8ad101c2 0x187c42a8001011e 0x4ee30f88870c4e) (w 0x80c243807d04c5 0x15dc5c285431602 0x1f6298858d157a 0x2aac13185a30dd9)) (q (w 0xad43ba81c50176 0x1f42c88331055e 0x3843f981010a1a 0x17542a0880f0b1a) (w 0x16ac0008079011e 0x14c445c8887171e 0x15dc30f862710aa 0x282203ec5110276)))) (q (q (q (w 0x1f40a0867b0e1a 0x3843138855037e 0x404787b9110e 0x17ec0c4407d8c3e) (w 0xf14005802f04f6 0xefc37680390b52 0x14c430f808f0002 0x4a405d400b8aee)) (q (w 0x20541de8263035a 0x84c0fa82090406 0x16d43e48abd0016 0x14c42ea8541171e) (w 0x28d428685110aee 0x28d43fc808f0002 0x2ea017c08f0002 0x84c10187eb0a1a))) (q (q (w 0x16cc2a087c90016 0x15dc2988b8f035a 0x147a005c7f90a22 0xbc080800b04ea) (w 0x28d4070807908d2 0x3f2005c08f0002 0x28644bb874d0e1e 0x28d43d2800b1096)) (q (w 0x1f4047800101c2 0x1faa017c8450017 0x1bb42d1891105ba 0x19c13140398a62) (w 0x121c01c85430406 0x16d43e98abd0dc6 0xe630f85310aee 0x6fc10488e30a85))))) (q (q (q (q (w 0x15dc298808f067e 0xbc00580390002 0x2c3ff8b8f00fa 0x1d3c1204039800e) (w 0xb9435286a90e2a 0x2cbc5704067867e 0x170c39a86b50cf6 0x4ee2f6861d0b56)) (q (w 0x2ecc0a280cf14f9 0x4ec4d3874f0cf6 0x7dc34b868d145a 0x11a42ba859300ce) (w 0xdcc1ba83770a1a 0xcfc17d807b0a96 0x220416581bf0456 0x19e03c8001011e))) (q (q (w 0x14744f18b270581 0x11a42c98b9b0a26 0x1b04470833f037e 0x1b1c49c86c50e5e) (w 0x220417d807b07b6 0xb2c0df87e903ee 0x15d4047800100f2 0xbc01c887d00ce)) (q (w 0x189c003807d0016 0x225c11a8000800f 0x21ec30f80c7011e 0x2e31386251092) (w 0xcfc000881310f5 0x31c04786271092 0x12dc4f4402f8c3e 0x1e003800b005e)))) (q (q (q (w 0x23c30f825b1129 0x211a005c0070002 0x1e003800b0c4e 0x170c2e582911305) (w 0x238439787cf13c6 0x164c35686b112ce 0xbe53e81448017 0x23c19f862f109d)) (q (w 0x19e1a080068073 0x1e404787410ffe 0x220203ec001000e 0x1c000803905a2) (w 0x226a01cc08f00f2 0x14c42bb80390f96 0x1c00088a51012 0x236419f87ec8073))) (q (q (w 0x21f407086050d4e 0x1c04780790216 0x18141bc413b8002 0x42c422814381c2) (w 0x23c03c8001000e 0xcfc168829482c3 0x14c42bb862702c2 0x1e401c807d0276)) (q (w 0xe60008007011e 0x1c44d804110f5 0x19c31280390aea 0xe43ab80068083) (w 0x1f2c40740398082 0xe40638001000e 0x4bc37e40018c3e 0x11ec24640078252)))))) (q (q (q (q (q (w 0x1061ba84068073 0xc3c18883910471 0x19e5c486dd05b6 0x1e60e2811d1705) (w 0x1ffc2608b191489 0x9ec107407d8efa 0x4ee1ad8012811f 0x58631f868904d9)) (q (w 0x107424285051645 0x1184278851482f3 0x6be08f8b5c8313 0xe2428681290c69) (w 0x884599420f838e 0x100428c4213843e 0xdd40df867b0e1a 0x8ae1f18ac4843b))) (q (q (w 0x1df40b4807d0fed 0x189c3fc88090976 0x1fda03ec7ff0a22 0x1fe440481691632) (w 0x9064078627148a 0x245c63e424f8ffe 0x2dbc0ad849d08d2 0x1fe400083f716ce)) (q (w 0x143408f84b30c4e 0x1df4407807d0826 0x4044a1407d849e 0xe2c3fb424f8fee) (w 0x1fda136c1010216 0x16e45358a5b12c2 0xe141d183730c3a 0x1fe4000880903c6)))) (q (q (q (w 0x191c33942758c4e 0x24943fb4291867e 0xb8c1378c0304ba 0x23843988a1b0c0e) (w 0x11ec3fd89671256 0x201c19f8a2901aa 0x9be31387f90002 0x301c0d28a9114f5)) (q (w 0x1bcc45f86fb09da 0x6341b5823904de 0x20243fd86dd02c6 0x2140d6847b084a) (w 0x6e43cf81c10eb6 0xcfc51480e705c2 0x203c3ff8001100e 0x189c3fc807d1002))) (q (q (w 0x1d6c0d68b591322 0x8e631387f90382 0x6e43cf81ad1705 0x189c3fc81c10eb6) (w 0x66c162818c84df 0x2ac4058829f04de 0xb8411c807113f2 0x7043ad8085035a)) (q (w 0x189c3fc81b90f3e 0x8e6108803a8337 0x243c0548805085a 0x2e0c3a88101012e) (w 0x2143de80710416 0x1b7432480aa84df 0x440387bd04de 0x4c137cb1308f6))))) (q (q (q (q (w 0x7043cf875b0336 0x189c3fc81ad0372 0x66e3ff807d1002 0xb2c14fc25d0b89) (w 0x4745af87f7180e 0x11ec40487fb0202 0x43412e81f88583 0x24920fcc47b0596)) (q (w 0x17143fb803d054a 0x28a463e81f90582 0x20243fd833f06be 0x189c3fc8001100e) (w 0xa961e6838083f3 0x1ad451d88db04ba 0x1c3438187010ba2 0x301c23584e91386))) (q (q (w 0x11ec49b84f10822 0xa92160c3e30902 0x237c46d8a3b18e2 0x9bc13a86bf0d82) (w 0x104c160875b0396 0x120427884110d32 0x7e40098acf0fee 0x13b440487fb180e)) (q (w 0x24dc31387f9084a 0x203c000880707c6 0x20043ff847b0336 0x24e4274427580fa) (w 0x9bc59e875b0d66 0xbcc0e189550592 0xcbc0f18343066a 0x4c56787f704ea)))) (q (q (q (w 0x13b42788c0703f2 0x66c1f18481126e 0x189c3fc88090ff6 0x11ec0008807084a) (w 0x1f440087ff101e 0x1be433d802e8337 0x3441e98c07093e 0x2a045cc8b5f01be)) (q (w 0x1df40df8a4504da 0x1fe440487fb0336 0x440384250c4e 0x20043ff880f08f6) (w 0x23b4127402f80fa 0x19ec0df8a450282 0x189c3fc88f50dde 0x3dc00940d19002))) (q (q (w 0x13b43cf81f90337 0x28cc59483b70c96 0x1bbc36488090ff6 0x236c46089770e9a) (w 0x4403847b0dca 0x1fe447a892b0e06 0x3443be88010c4e 0xcfc514424f8196)) (q (w 0x1e7c07b801304df 0x3443be824f0372 0x1f43ff802f0196 0x189c3fc880f084a) (w 0x78c0dc84f8805f 0x9bc00980f70f3e 0x236c381874d1182 0x1b9449589770d92)))))))) (q (q (q (q (q (q (q (w 0x1fec23d88f50dde 0x1fe40008807101e 0x1f63ff80cb0c4e 0x2cec3f2850907dd) (w 0x3e407886dd0246 0x12ec3ff826f0026 0x1fe4407807d1002 0x1f6065802f0c4e)) (q (w 0x1ffc03e82410ef9 0x906463801281ef 0x5f60d5817d0351 0x3dc06580d10ffd) (w 0x1f6407807d0efa 0x31f207bc1cb0aa5 0x1c343648157036a 0x1b7407b875b09d2))) (q (q (w 0x1f941d9850b07de 0x1fe400086db023e 0xbc03e880f0c4e 0x4c41c540f78976) (w 0x6ac0b487f68357 0x202407b877d148a 0x1f440786270ff2 0xb5c00940f78ffe)) (q (w 0x93e5b289368357 0x1df40b18b590c89 0xa440a34275837e 0xb3417342a5837e) (w 0xe8c1d4828f05da 0xb162f78a0c8583 0x1b72166c02f1341 0x1d6c0df877d1626)))) (q (q (q (w 0xb4631387f90382 0x179c1e282391009 0x116c13b893d082a 0x1fc4ef8a4d014e) (w 0x139c49382d100e2 0x440380990ffe 0x3dc40082cd0a22 0x1e7c0d6880f00fa)) (q (w 0x1df40e0875b0372 0x26631387f9037e 0x69e0d3829d014d 0x1ef413183210291) (w 0xe8211cc79f0002 0x23040a483730942 0x25dc36086f30e9a 0xec1e280391476))) (q (q (w 0x69c04b823904fa 0x1c403f818d065e 0x201c3de88090ff6 0x1d6c31387f90002) (w 0x11ec3cf8167098e 0x166c60341a79002 0x151c40287a10d36 0x20c0c6828507b2)) (q (w 0xcfc137838f0b8a 0x233416485e304ba 0x9d406487f70026 0x24c26886dd0096) (w 0x2d642aa81a30552 0x1fec3ff847b034e 0x440387bd1012 0x1df40e0875b035a))))) (q (q (q (q (w 0x1e7c3f28167037e 0x200431387f90372 0x1f4017880f0132 0x27b2025c2cd01ee) (w 0x23d454b86fb004e 0x1c0449588db0072 0x155204cc47b0e06 0x2643fb8395023a)) (q (w 0x1fec1f18937140e 0x11ec00088071012 0x2d1a064c8010ffe 0x5142a686b511b6) (w 0x8741b0870d0e02 0x42c20081390a32 0x208c3ff80d1031b 0x1fe440487fb0216))) (q (q (w 0x2004064877d0c4e 0x298c2fc861c8347 0x291416982550722 0x1df431387bd01a2) (w 0x3240d187f70ffe 0x4e43fb40c98fca 0x4e64048373072a 0x25040338b951009)) (q (w 0x440382d3158e 0x1fdc411818c80cf 0x1fec200813900ce 0x291413687f91012) (w 0x20043be80d10c4e 0x11a404c851e80cf 0x1fec56787f7021a 0x201c31387f91012)))) (q (q (q (w 0xb1432540998002 0xcfc5cd81f9180e 0x20243fd80990026 0x110c0b986270ff2) (w 0x12c064880100ce 0xbc03e80f7059a 0x14a4017c7ff101e 0x1dbc35f4067901e)) (q (w 0x301c54186991522 0x26627784f107a6 0x26416283d3049d 0x2e6c20080e301a6) (w 0x1bbc27889d28133 0x2642478b291466 0x1fdc3ff847b1736 0x201c40487fb159e))) (q (q (w 0x200431387f90002 0x170430340998026 0x19cc33d88e10e1a 0x1e12064c7090282) (w 0x181c2cb85bf0b76 0x1c0436488e10752 0x334503870d0e06 0x9b45cc80c901ae)) (q (w 0x19c00980990efa 0x12c017879f03c6 0x202403e80f71002 0x1fe40008807101e) (w 0x24c4be402f8c4e 0x74c0d281a903e2 0x6c406c82ec8097 0x1f62bc885880cf)))))) (q (q (q (q (q (w 0x41c081801f0c7d 0x29ac0a0814702f6 0x6c4364867b0d06 0x1bbc3a78a22803f) (w 0xac418e82508133 0x100400f87450746 0x6c434181750d92 0xd8c009401f868a)) (q (w 0x3460ff80128193 0x4a06bc2e105bd 0xbd400940f785e2 0x4e61058012821b) (w 0x4a0bdc3590025 0xbe4009418d85ee 0x69e46480128347 0x4a07dc0fb0025))) (q (q (w 0x3c400940f381e6 0x3e607c801281e3 0x4a0e9c2050025 0xb5400941e385a6) (w 0x7fe103801283f3 0x4a102c20d0025 0xb8410c42078422 0x29617080a48417)) (q (w 0x4a106c3670025 0xe2c00942119482 0x8763ac80128433 0x4a11cc3530025) (w 0x2b3c009424f9392 0x956533801284a3 0x4a0cac1950025 0x28ac009426d94ba)))) (q (q (q (w 0x9f6529801284eb 0x4a142c9d50025 0x2c6400942c5958e 0xb465288012859b) (w 0x4a169c8770025 0xcb400942d5972a 0xb761dd801285af 0x4a16fc7f10025)) (q (w 0x14cc00942e38fba 0xbb61708a1c85d3 0x4a178cca10025 0x256400942f38ea2) (w 0xbde647801285eb 0x4a0c5c18b0025 0x290c00942f986de 0xc7e170893c862b))) (q (q (w 0xa1a190c97f0025 0xca4009428785c2 0xaae15580128653 0x4a196c8fd0025) (w 0x29e400943318e7a 0xd064cc8012866b 0x79a05ec0bd0025 0x2a5400941e785c2)) (q (w 0xd6657e801286a7 0x4a1adc6ff0025 0x2f6c009435f963e 0xc6e18d801286c7) (w 0x4a1b2c8610025 0x17fc009416b82d6 0x88e111801286cf 0x4a11fc2e1047d))))) (q (q (q (q (w 0x2ac00942e18866 0x4e03e80128157 0x21fa03ec27302a5 0x18721b5c8850002) (w 0x1434211436d8782 0xd1c0fb855686df 0x2bfc378872083ef 0x33606688ee86e3)) (q (w 0x26a1bcc5cf0d25 0x24ac571409b8056 0x187c44a438192ce 0xe2e3128892870b) (w 0xe362b985930c59 0xa740a781a104c5 0x9d413e822904ee 0x934124805500a2))) (q (q (w 0x17ac392895b043a 0x222c2be82dd03fe 0x444687d7071a 0x21e444985fd05f6) (w 0x14bc2b787b4843b 0xb764498001111a 0x1d2c062872f18dd 0xcfc30389f70e9e)) (q (w 0x1045f4439184de 0x1aa406289c50083 0x2dc448a40c581ce 0x14543018a8b0b9a) (w 0x31438687230e9e 0x9bc1c885970b32 0x223c16e84690ae6 0x4446813710b6)))) (q (q (q (w 0x224c43c821d067e 0x316423838b1112 0x225410ec61f1125 0x1cac0f540c5818a) (w 0x222c1c6887885bb 0x224c000888d16ea 0xe121c8c893070a 0xede0dc84690f82)) (q (w 0x8b4188866f0489 0x9cc03e80ef0e16 0x1e40ea80770fae 0x15f41c3820a8777) (w 0xc4416c85231762 0x1f4077870b045a 0x1f5c1dd807904e6 0x1dc1db87ab03aa))) (q (q (w 0x20cc1c88137179e 0xe2c4448847018a 0xf1422a40799126 0x1c0c4958a3b1436) (w 0x27dc27485cf0b22 0x11ac0e0833f1386 0x286c445857d0406 0x173c381892b13e2)) (q (w 0x225419f89c309d2 0x20cc3eb8273043a 0x224c1c88bcf018a 0x11ac42381c1026e) (w 0xe2c44480790ed2 0x1e408e844680f3 0x1eaa03cc0c51066 0xe445e78079076e))))))) (q (q (q (q (q (q (w 0x211c1c58889026e 0x9cc4ab40799126 0x1f60f180f906ce 0x1f41b282730431) (w 0x189c062883300f2 0x6dc3e040799126 0x1e603c880080fb 0x31619f84271475)) (q (w 0x20fa105c19b02b9 0x191a10ec7a30692 0x25cc18942738692 0xd9e5d581a286cb) (w 0x236c38d85610935 0xe1e27885ad07d2 0xba102c2050319 0x1362017c80d0c3e))) (q (q (w 0x170a1c5c5f9090a 0x384021439188be 0xede1468c128087 0xbe406802f0321) (w 0x2620c8c55d0135 0xc640d4401f803e 0xcc21a84d28133 0x17143dd43bb89d6)) (q (w 0xf0651f818c877f 0x14e21e1c0cb12e9 0x27721e9c47b01b6 0x13dc4b643e58372) (w 0x25dc24985d70b9e 0xadc01743e9933e 0x2ff41768788856f 0xfbe0e981a285db)))) (q (q (q (w 0xba1fcc1cb00d5 0x80c01742d785ae 0xbde17b802e8407 0x25a2117c22f005d) (w 0x29241ac43fb8ae2 0x18ca1a7c579069e 0x24b21acc103020e 0x231438683590d52)) (q (w 0x38417d807b0a3e 0x65e1dd819686b3 0xeee49588e1119d 0x1625c81e10009) (w 0x30da03bc077005d 0x3941f443ff88da 0x100e07c81ae87d3 0xba0e9c1d3005d))) (q (q (w 0xfbc017424d849a 0x100c25d889e880f 0x14017440380f2 0x1603c80f90806) (w 0x12e40f082df0d5d 0x105e068802e8807 0x12ec17083af05bd 0x14201873b113e)) (q (w 0x1bc017400580f2 0x48c201c15b00df 0x10762be802e8833 0x106625d81cd0831) (w 0xba118c231005d 0x106444f41ff83fe 0x100a20cc00500f2 0x48c20c81e10972))))) (q (q (q (q (w 0x8da002c079000a 0x6ac08641e18bca 0xeb40d4440381e2 0x982035c09300d6) (w 0x77c03543ad839a 0x77e103831a80d7 0x12d42da85b707ed 0x11ac4e1431b8c3a)) (q (w 0xeb40388773036e 0xf2c235897480e3 0x46409188728833 0x24fc38982328847) (w 0x916122802e8467 0x9b42f2811f0635 0x17b42e780fd1152 0x1edc00480f900e2))) (q (q (w 0x1c6c5b840718c4e 0x27dc2e6870116d6 0x2a1218dc9c30a3e 0x109630e83af0b6a) (w 0x6b40db8a590ee5 0x108c21285ed1386 0x9fc197846900e2 0x1edc3f7817b06fe)) (q (w 0xd6c31388850276 0x1e4002850d06ba 0x2c742c9842080e3 0x1f541e582330e92) (w 0x1ac3b942339152 0x2d4c28f84ed036e 0x1ae3db84690a22 0x2dc44588013005d)))) (q (q (q (w 0x1c6c55c87bb0ba6 0x1ac38187011256 0xf445a80cb0336 0x22140ef82e110e6) (w 0x4c169802e8027 0x221411981df0846 0x1c400280790c4e 0x4e07c8406800b)) (q (w 0x56402681e10961 0x31d2035c0790246 0x85445886d111a6 0xf2c25a83dd07e2) (w 0x22a43ea81f50bca 0x48c16981a3046e 0x22142868469005e 0x1e403584b9113e))) (q (q (w 0x1c62ef823680d7 0x5b2091cb75005d 0x10241de894d0356 0x3441f784d506fe) (w 0xbc0d181ed00e2 0x15cc1a788b082db 0x221445a808d0faa 0x5ec002862f001a)) (q (w 0x2dda0bdc02f02da 0x1fd20d5c6070312 0x5b41d78b5d06a6 0x22d4046416d89aa) (w 0x125c25f816c83bf 0xbc313817b000a 0x236046802e82db 0x22120bdc2e9005d)))))) (q (q (q (q (q (w 0x2320f0c399133a 0x23d4375872f0cc2 0x226c04641ed8ae6 0x784065857303da) (w 0x2360b68629000a 0x15b43ea832d1019 0x2340b680f91162 0x5b40ef802e82db)) (q (w 0x2341b54005800a 0x429e4005800a 0xe64046800502db 0x2363128834800b) (w 0x12ec00081190765 0x77e13987028233 0xba0f0c5cd0ca5 0x3ec0c641ed8492))) (q (q (w 0x3460688210842b 0x8e2119c1b31385 0x78c621830d044e 0x1fc0168b86846f) (w 0x93c12a873905e6 0x90418682f1024e 0xff41ca81e3058a 0x6e40e082510ea6)) (q (w 0x6e1cc801b035a 0x6c3c686250f2d 0x78c494401b84a2 0x200c11b81a6805b) (w 0x49e3d68cb1072a 0xc3411380d105e5 0xe540f182371886 0x18943db40d1805e)))) (q (q (q (w 0x6c4016812701a2 0xea00dc01b037e 0x6fc3b5402d885a 0x7043c640d18ea6) (w 0x8b401741278376 0x2f1a116c3bd034f 0x49c06842378a16 0x49e2b7890c81a3)) (q (w 0x248a120c587050d 0x5c0554249931a 0x2ae000836c802f 0x52213fcab91109) (w 0x15d447841498a0e 0xb4e0e88668850f 0x1dfa0e8c1d10dc1 0xd241f4426b84d6))) (q (q (w 0x954192807085d3 0xaf401740718bbe 0xaf615f802e84ab 0xba100c201005d) (w 0xae401742bf8586 0x1d603a802e8573 0xba039c073005d 0x89c017406d80da)) (q (w 0x8a6114802e844f 0xba104c209005d 0x8f401742438486 0x91e123802e847b) (w 0x1512017c24b005d 0x8bc189424b83fe 0xec411383508587 0x4c41c189890626))))) (q (q (q (q (w 0x16744fb42f185f6 0x8bc492432588c6 0xd3e1a2801e865b 0x2ae1cb85b50155) (w 0xe3c0ce80c90615 0xbca0ccc0fb0332 0x3ec09c835f09b6 0x1534300863e81f7)) (q (w 0x22d400088ac8273 0x177418c89d0833b 0x1434185ca850352 0x31b21a9c1c3023e) (w 0x1bbc4bb86a90e9a 0xdb61e5837086b7 0xdc63b984cf0ca1 0xc4a1bfc5ad0721))) (q (q (w 0x151a1c8c1a71986 0x150a018c43f0062 0xef21d7c53108ca 0x940fe43b380de) (w 0x48408b83bc87d3 0x48620e8aac822f 0xc601882070075 0x225a04cc0990965)) (q (w 0x26c091820781fa 0x7b21f7c87b08f6 0x824203c24d1292 0x107408e811b15ba) (w 0x4040a6890f112e 0xfbc43d80011132 0xc44195802e8813 0x89c131432b8626)))) (q (q (q (w 0x20bc4b982d90626 0x249416d822c8843 0x10dc376422d9252 0x225c20e85430496) (w 0x22642f180d7071a 0x4412b887b0002 0x35e4bc87fc8023 0x3dc2a48cbf078a)) (q (w 0x1074126827704f6 0x2a844c089fc84af 0x4412b88970796 0x226410d823b00de) (w 0x28431388490002 0x21ec23d809b092e 0x4641a82530812 0x22dc19f80270fcd))) (q (q (w 0x2dac5458b0b0992 0xffc22284f30b5e 0x9645018c71166e 0x24ac47088db0e66) (w 0x103436886cf142e 0x1dac05982b508da 0x17403780770e76 0xf8c09b889b10be)) (q (w 0x444c857308f6 0x21ec04d86271092 0x1dac1e58908804f 0x91420e82bd112e) (w 0x20d4008802703da 0x21240008899045a 0x102443d809b0c4e 0x28611383f48023))))))))) (q (q (q (q (q (q (q (q (w 0x14450184ed02f9 0x54c34f8c8911b6 0x32fc3d68c7b0ffa 0x2ce23d809b0996) (w 0x43407b814f0341 0x8a4028826303f2 0x434201873a821b 0x20d41c780270166)) (q (w 0x189c42487db0142 0x21ec000889907c6 0x2ce008840907de 0x1bc0f6841d040d) (w 0x11ec04d8403077a 0x225a086c0b310f6 0x32fc20e87fd102e 0x9c313884903da))) (q (q (w 0x102443d847b0136 0x20d2013c10d0166 0x44059802706ca 0x2e4a008c4090fb6) (w 0x225c01e890f1952 0x78c16d8203077a 0x20d4189831112e6 0x11ec00088990fb6)) (q (w 0x2ee4552402783ea 0x225c172852f0ae2 0x105c101833f0596 0x1f341de40b383ea) (w 0x6940d4816302ca 0x13b40b2c38f021b 0x31ec34f88db1406 0xb2c26582e50f5a)))) (q (q (q (w 0x189c42487db067e 0x11ec000889907c6 0xeac55242078136 0x7fc44b852f0ae2) (w 0x189c42480b3040e 0x26c23d80011132 0x440fa840910f6 0x32fc5c988968167)) (q (w 0x28420b8203040f 0x2cc41a8027047a 0x22643ed801103ea 0x102443d847b0002) (w 0x74c10482068023 0x11ec000889903ea 0x4403a840910f6 0x14b44b18b06804f))) (q (q (w 0x1dac2a183c508da 0x86c15e827b011e 0xf8c20e81ed049a 0x23e00088990ae6) (w 0x7b2059c5e70135 0x225c20e808f0142 0x1d443d87db0166 0x225a047c0270022)) (q (w 0x23c203841d0166 0x440048075004e 0x227c008c00110f6 0x90c20183bc804f) (w 0xb12047c06f00ea 0x74c20b83bd12e6 0x81e0368b2c8143 0xa2211dc32b03d9))))) (q (q (q (q (w 0x8f61018083057a 0x90e2d082030a85 0x95e03780750779 0x96613d82810499) (w 0x9c2013c0271111 0x94020426984d2 0xbc0ff857e84e3 0x105c0c5402f848a)) (q (w 0x1fc03980a884f7 0x4bc2e483bd08b6 0x187454285ab055a 0x14340d68373073e) (w 0x13fc09580188153 0x273c08e8af68257 0x62156c5010503 0x2b40578085012a))) (q (q (w 0x11cc2388018812b 0x2d0a04ac095015b 0x2a140d485dd0632 0x174c5b840af89f6) (w 0xb965b8882c858b 0x23a2156c1cf0559 0x9ec179432b8236 0xd961c4835284f7)) (q (w 0xec412a82b705e5 0xef21d5c389038e 0x81c16983ef80e6 0xec40e88187030a) (w 0xeaa0c2c1db057e 0xe2c00c41878276 0x76e2d0823c83a3 0x150c1e285e30781)))) (q (q (q (w 0x181a11ec5910a92 0xb4e545864b0b2e 0xce41a584290c15 0x12542e7847d0a9e) (w 0x82a19cc0db1662 0x2384511420b83b2 0xafc1be43ab9256 0xf060bd82f686fb)) (q (w 0x1f8c144843108e9 0x1e321fac0830162 0xaf41fa4027804e 0x284402b823a87eb) (w 0x14c423286a31796 0x95c0ad4057845e 0xffe183878e8477 0x68a204c1d70761))) (q (q (w 0x10dc1b344258c12 0x7fc2a18545006e 0x212a1b3c53108ca 0xaf40584427860e) (w 0x982214c1c50106 0xeea0eac07703aa 0x150c1258591078a 0x8be11788628497)) (q (w 0xdc21b83210345 0x11940ff85430a8a 0x1dc460442618a62 0xc22190c2530726) (w 0xc4c187861d044a 0x2efa112c5df0642 0x812184c3bd098a 0x9d401b40c98192)))))) (q (q (q (q (q (w 0x4ec1988334840b 0xc2e08f830a8627 0x2bba19ac395107d 0xcfc4d543bb866e) (w 0x2a40948a848857 0xfba054c1ad06e6 0x105c1fa406d80da 0x341cb838f0472)) (q (w 0x164026802e8253 0x894187402f87ee 0x1e3a026c131001a 0x1663c687990f86) (w 0x95a112c33f04f1 0x92213cc1a502c6 0x4c612a82b70262 0x20fc19a850d0099))) (q (q (w 0x1fc04181648493 0x70c57a4083801a 0x41ca804c82cb 0xacc0128882809b) (w 0x2cf44e287fd06ea 0x1ad435483db0752 0x96165833f0d92 0xd4a055c50d0155)) (q (w 0xda40ed4335872e 0x25403f83bc83b7 0xda603681dd0fc6 0xda405880850031) (w 0x77603681dd0b12 0x12e40f7844b1309 0x32121b4c00d03b2 0x71c17843db8572)))) (q (q (q (w 0x1dcc2678b68838f 0xfbe1e6840e85e3 0x2f621fac4b70245 0x6be0b281af00de) (w 0x29521fbc0750845 0x188c45e827384e6 0x1edc06c889f0366 0x4c40e3440f8f2e)) (q (w 0x2bec1ac4131907a 0xd665938996838f 0x11a451281c7140d 0x6120e3c797110a) (w 0x1dcc2868389041e 0x103c3cb81c7037a 0x3444f8623117a 0x26a2098c40f0262))) (q (q (w 0x2ada032c3cd00ca 0x51c147831d016e 0x19c0ba83a9118a 0x6fc19e80d915e6) (w 0x2e42eb802880cf 0x123c50c8147007e 0x2214070897515d6 0x1c0c33d86a91256)) (q (w 0x6fc2348a090e1a 0x1e5c098889f10a6 0xf3440c83ee8053 0x2e63f08028816f) (w 0x163a098c00d04c5 0x344ed4185801a 0x8e60068238838f 0x25ca131c00d06a1))))) (q (q (q (q (w 0x340ca428f801a 0xc76006841a832b 0xbca154c00d0551 0x340c542f3801a) (w 0xd4600688d68317 0xaea1c7c00d071d 0x3414e42bb801a 0xfbe00685b0853b)) (q (w 0x432038c00d00e1 0x341e0410d801a 0x61e00681868783 0x28213dc00d04f5) (w 0x3407d40a1801a 0x5ee006817a81f7 0x10820ccc00d0331 0x34190440f801a))) (q (q (w 0xa63108028801b 0xa445e8a351109 0x5c2014c7970172 0x156c05f8323150e) (w 0xe2418581a50762 0x9141d6811f09da 0x1dc15f8b53049a 0x1dcc0d6870303ea)) (q (w 0x1f43e083ab05d6 0x214c014888501ca 0x22f43db834908d2 0x147a05cc89f123a) (w 0xcf40dc88850fbe 0x2e43db889f08d2 0xf741e381e08173 0xd2c45b83bb1516)))) (q (q (q (w 0x188445e81ef05d2 0x1a7c354871b0e9e 0xa443888851366 0x22c43f08947067a) (w 0xa205fc7b70172 0x2e405f883d055a 0x2e605c80290dd2 0x1f1205fc45d04bd)) (q (w 0x2c418c842f09ae 0xc644a740b1814e 0x47c2438163096a 0x55c077825681cb) (w 0xd9442940ef82b6 0xaa20b8c0b90052 0x2c40538bd9033e 0x20c15e87e3040e))) (q (q (w 0x39412b846f0ee6 0x47c2868373071e 0x2e401481c306a6 0x2e2058c89f02e2) (w 0x3964298029035e 0x14fc0aa823717b1 0x76425c8369023e 0x95a0b8c0290172)) (q (w 0x7bc0b883191592 0x2e40ec811f09fa 0x1022058c0290162 0x3d40c0810d04aa) (w 0x83c0d28257075a 0x2e40eb850d0712 0x3f445441718052 0x5c60b888528303))))))) (q (q (q (q (q (q (w 0x16d40198263032d 0x1194104856510d6 0x1f5423c41978a62 0x108c25581971152) (w 0x17f40b8814b029a 0x3940eb88851242 0x2c405c802910a6 0x60c2d2801481cb)) (q (w 0x2ec04e81c70262 0xfc426b80ab0a1a 0x53c1f8823100b6 0x561cc815117b2) (w 0x16e05c81c30051 0xaf4053844f0305 0x4c404183510852 0x13944ae40a78176))) (q (q (w 0x29a095c12b09fe 0xdcc237877300ee 0x2ec0e381310256 0x2e401480ab0a1a) (w 0x541cc889f0162 0x16c01480b10172 0x2b9c072401581ca 0x1d40aa4015802a)) (q (w 0x540e183ef01ea 0x47c05880b90052 0xfb429f40158052 0x2e4014836903de) (w 0x19a00ac0150162 0x8ca014c6a90d06 0x1cbc547405b8692 0x191c19f899c80cf)))) (q (q (q (w 0x2672053ca070e06 0x221c05380b1837e 0x7f431c40a78c3e 0x4e413485d70d12) (w 0x24ac1c0872f091e 0x1c1c03084050d52 0xf2c1e6870d0e06 0x25d45038a71076a)) (q (w 0x39605380b988d2 0x432095c61f0029 0x8241018007071e 0x182c2c888fe800f) (w 0xf1c2e7847d0a92 0x4e624a848f078a 0x58408188dd15ad 0x1ad433d86a90eba))) (q (q (w 0xb2c00381390dde 0x212c19b83471056 0x204c02680b7125e 0x143453b879b071a) (w 0x2104427884d10aa 0x2e40d681bf0c4e 0x4ac00a80a70002 0x9ac1d4400788d2)) (q (w 0x270c54585cd16e2 0x211419f8c611736 0x238438d83bb0c4e 0x1c3438187010d92) (w 0x215c000887f140e 0x29e23480e11102 0x38430f88870162 0x1e0a003c015000e))))) (q (q (q (q (w 0x187c3cc862704de 0x3143c140b1802a 0x1e3c381841d0c4e 0x4ac3cc838d0a3e) (w 0x11a400a80010f22 0x4e6020842a8173 0x2a42e585ed0b32 0x1ab43958043073e)) (q (w 0x13440e82cb018a 0x189c3c180d10a1a 0x1e641c6878f083a 0xbb407380b90c3e) (w 0x2f3c2b984690162 0x125c00387930f22 0x1e00a84b70002 0x22843138a3505fd))) (q (q (w 0x1c3c6887b0c3e 0x1e00a84b7092e 0x48a021c8e105a5 0x52026c015000e) (w 0x2cd41ac40a98c4e 0xd1c46988e10e5e 0x1f0c3818707066e 0x164c2978469140e)) (q (w 0x15cc2ba88a28163 0x215421388448173 0x3840538886829b 0x2a40a681bf01ca) (w 0x4ac0038015009a 0x1cc413883a2814f 0x1c3438186c90c8e 0x2a619f84010a3e)))) (q (q (q (w 0x1e6402683ff0f11 0x1e00380a70256 0x21ea026c2370639 0x189c3128849146a) (w 0x29c312878c814f 0x1c00a812b018e 0x2a40658ab2800f 0x22ac43e88a504de)) (q (w 0x44c44340a788d2 0x6b40e58a650ece 0xdbc0b2815b07ba 0x1c0a053c0a7023e) (w 0x32c28f80e58756 0x4946128159035a 0x22ac43e8837067e 0x3fe07f88308227))) (q (q (w 0x44c07f83070491 0x4234814d014e 0x189c08c82570242 0x21ea053c4bb0c3e) (w 0x226444b80c7071a 0x484000861f014e 0x543128007002a 0x13f40e78098800f)) (q (w 0x1b4c1264015823e 0x28d44594099848e 0x23ac45e40a790fe 0x18a444f4113800e) (w 0x42c0a18884824b 0x1c44988b5107a 0x22a2095c1130f2e 0x221423d80fd00ae)))))) (q (q (q (q (q (w 0x44c00388930256 0x6f417840579162 0x13c453940fd8ee6 0x2dc4cd83c709de) (w 0x15cc23484150542 0x2214070812508f6 0x224c45a887100ae 0x15e4298797000e)) (q (w 0x22e04585a30881 0x1843aa82910281 0x12042878a010822 0xa9205bc3e3037e) (w 0x301c2088a7d0eaa 0xf8c0df848109e2 0xe1c230891a8227 0x221451a809a824b))) (q (q (w 0x15c3cb80071126 0xad40ee877280af 0x193c1d4412b855e 0x236c481849a8287) (w 0x536339867112ce 0x58c2d781ab0f6d 0x69447085630e0e 0x45436886cf0daa)) (q (w 0x21c402e8257081a 0x224c1f1846900ae 0x6dc461414f800e 0x58c47487b70c3a) (w 0x4543b981a50352 0x15c12b806f00ee 0x266c0a7873e822b 0x15c44988b1128e)))) (q (q (q (w 0x22142888007097e 0x1f415f8772829f 0x2f6401a87b7049a 0x56c0ae86e70236) (w 0x22a40a78465022a 0x144444284bf0bce 0x15c0e684ed08d2 0x247c00388930712)) (q (w 0x2d84301403590a6 0x1c0c38088e111b6 0x247c01a807d96a6 0xe201ac0071126) (w 0xe665b82d3143e 0xe72077c4bf01dd 0x46e2348515137e 0x404276811511f1))) (q (q (w 0xe2423481cd006a 0x15c2888007123e 0xefc442411590a6 0x165c24d83df0c96) (w 0x236c30186070b9e 0x1c0c380892b11c2 0x11a408a80eb0a2a 0x43c48f88b510e2)) (q (w 0x4560038893006a 0x46c4bd84ed1209 0x15c0e680071126 0x20f41c182c31162) (w 0xd40808853022a 0x13b408d4035923e 0xcac5724115939e 0x22120a7c0bb0c3a))))) (q (q (q (q (w 0x54600388931196 0x236c0a8810101dd 0x53c2768b530e02 0xadc12a81850262) (w 0xcbc1c483b106fa 0xd243db81d70a22 0x1c4298035123e 0xaf41c7403580ae)) (q (w 0x72c04983f90352 0x53e0c8888481df 0x6e423488690151 0x56e64689ee82a3) (w 0x5760dc8379126d 0x18c20b0c00711d5 0x58401a83990a22 0x1eda023c047006b))) (q (q (w 0x53e0038893029e 0x58604d80cb04dd 0x259c56a8c711805 0x1afc36088df11b6) (w 0x58e19f82cb0ace 0xb9c63880d518cd 0x237c4b389eb0d7e 0xb2c18086ad0d66)) (q (w 0x59604d833f08f6 0x2a44546874f05a5 0xcfc1658165021e 0xad42b3410f8136) (w 0x5fc4b387730d82 0x15c0658bd90ffa 0x5c601a889f0a4e 0x27c044800912f9)))) (q (q (q (w 0xe3c0988033021a 0x4ac0b18265047e 0x5c40f382a902ce 0xe640b281010176) (w 0x149c23d88eb03b2 0x15c2808525124e 0x26c01a889f10e2 0x20f402380071126)) (q (w 0x22a0b1c14f110a 0x1a9c3e2897714ea 0x1ff40868ae9013a 0x3d45ec814b02fa) (w 0x11ec02b81d90196 0x140400388930136 0x2a2207ac035113e 0x994020803b06b6))) (q (q (w 0x4c400e8209010e 0xcfc04e809f077a 0x432020c3730a6a 0x35a043c0890116) (w 0x99401e86970b8a 0xcc007831f10e6 0x1043e28087078a 0x11ec05d8ae90352)) (q (w 0xddc280892704ae 0xdcc07a81e706ea 0x21c4293853502c6 0x2214449809b116a) (w 0x149402b81d9107a 0x23ac0a78035113e 0x3e0238399000e 0x1bca019c26f0135)))))))) (q (q (q (q (q (q (w 0x97437d85c50086 0x10604d847b0596 0xcc02083af1161 0xcfc45a88710886) (w 0x11c00388930136 0xeba021c885107a 0x19c34b40878412 0x171437a845f0b5a)) (q (w 0x251c12e86fb0082 0x1b9c01980871162 0x3d40f3800f0202 0x58c1b9837706ea) (w 0x7641cc82cb0a6a 0x1494293847b11d6 0x22d401a889f10e2 0x1c449809b067e))) (q (q (w 0x53c442883d008e 0x11ec0c0400f80ae 0xce00388930136 0x19e00381611125) (w 0x10c0c7843d0059 0x55408086e70412 0x14ac12b806703ce 0x53c0ec8399124e)) (q (w 0x227c02b850111d6 0x2214019800f006a 0x552016c007008e 0x17b409c406784f2) (w 0x16cc2d4861d04ca 0x10410488b10086 0xdcc03381010dce 0x32c06a80e7021e)))) (q (q (q (w 0xbf42718a290886 0xcc29a800f005a 0x23ac04d833f0a02 0x224c45a8871110a) (w 0x1c023883d0596 0xd444f814f03b2 0xcb4156400f80ae 0x3c01a889f023a)) (q (w 0x104c2dc400f80ae 0xce1a489c2805b 0x1c34364867b0051 0x173442e40299412) (w 0x26c432a40358bb2 0x3a020c8db0e36 0x77c5d340438c3e 0x292c3c5889508d2))) (q (q (w 0x2672023c00700f2 0x54202bc469126a 0x202c23480330b0e 0x15e0078057000e) (w 0x6e431381911089 0x3c021804700ae 0x2e9c01a805a80af 0x15cc1f184690366)) (q (w 0x1cbc30585c8806b 0x17c42cc859704d6 0x147c01989f70e0e 0x13c4313882b0372) (w 0x11a42b9811b09de 0x20ec41c883f043a 0x403d804700ae 0xeda023c043001e))))) (q (q (q (q (w 0x1cbc5b8882d0c16 0x17bc2f885990e36 0x2e6c38087070b9a 0xd2428f803313ee) (w 0x225423485730366 0x1e442d888d0f16 0x15e0078001000e 0x1e4445980d904e5)) (q (w 0x210401a405b8002 0x22e4014403590aa 0x2e9a014c46910ea 0xd419e80290d42) (w 0x11a417d80d90c4e 0x1cbc14685508053 0x13c4416860b0e36 0x16642cb87010e0e))) (q (q (w 0x147c08d85cd0be2 0xd24019848113ee 0x15cc01481e50f32 0xa6234805b07c6) (w 0xa40d981b90005 0x10c02b8047001e 0x5b45be80fe8053 0x3fa019c46905f6)) (q (w 0x10c02b8469126a 0x3c02382fb0052 0xd242ef8114806b 0x6b40dc8855159a) (w 0x11c0008033006a 0x3c014862700ae 0x189c3d240298086 0x1ecc3d380b10152)))) (q (q (q (w 0x43d8857308d2 0xd63138a768067 0x4945fc40338066 0x4241168113003a) (w 0x2e6c05b8101020a 0x120431387a5044a 0xf8c23487b30f4e 0x1e8c00087b10ae6)) (q (w 0x3c00387ab0066 0xce3dc800f006a 0x13bc278825d0e6d 0x46c23d841504de) (w 0x11a43d987a70f52 0x1e9400087b10596 0xd63dc8627044a 0xb6416d800d02b5))) (q (q (w 0x2b341ca811d0bbe 0x1e8c08d800109da 0x1ddc3138225006a 0x1eac3d887b90066) (w 0x3c00080070052 0x3a40bb400d8086 0xa600088990216 0x27bc20e802d0b4d)) (q (w 0x2042ef824d0512 0x94c15e820100e6 0x4207822d1252 0x3a435d81010ed6) (w 0x13b43138849014a 0x22642b983e301b2 0x10c01488350002 0x1c01388890f5a)))))) (q (q (q (q (w 0x2402016c00d001e 0x2b1434f830f0592 0x334080868f072a 0x5dc074814d0772) (w 0x22642b983e310be 0xb401488350002 0x22243d68043018e 0x340078007004e)) (q (w 0xa40d881768053 0x1c00680270f5a 0x189c427400d801e 0x34312800e8053) (w 0xb630f80c6801b 0x18da019c0790f15 0x1a2c58384830046 0x236c11589b1117e))) (q (q (w 0x147401f87010e0a 0x11a42b983e3136e 0x1c022800e8047 0x130409180c2806b) (w 0x8e01188668087 0x8a022ca930481 0x190a011c8670216 0x1c3406e80cf1546)) (q (w 0xcfc012841f0df2 0x254c1bf4025837e 0x1a5a023c573024e 0x33c5138113064a) (w 0x4fc0f9882301ba 0xcfc165810b083e 0xeec4aa4057837e 0x1ad44708bd7167a)))) (q (w 0x1b2c1ea86d90da2 0xf8c27884ef180e 0x1043a4405b8596 0x16c2cb8c610e86) (w 0x20c46903ca 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,136899398729752),(2,12953264180),(3,1761333),(5,1000349550337225756706098249781),(6,1278005),(7,2031669),(8,1121519462786007127),(9,103364361756724),(10,8486515702584237867161),(11,8191075030988949168180),(12,14631420108),(13,100609676443681),(15,2535563669436896233407247722684436),(16,1159776240518442114298472364321075334329073680),(17,31133418946813199059779609),(18,170158797820741759823713488285254426206233),(19,123159664394264),(20,16710983744),(21,16979255381),(22,16711123040),(23,9150621001737286582324),(24,567044849865560249573038923828),(25,14362001432),(26,1015861),(27,1044961022799282325),(28,539028040540358938927920807972902224936966),(32,93545788397304067272950334990570442622311741490659344),(33,9187487472683914035284),(34,7084112733088741335093),(35,486445391383552079),(36,104465886683271),(37,557140121031258947366996328593),(38,972895730904744068),(41,16711123028),(43,1393940871747516498951741122182026496276078617),(44,76170739359909133003522072),(50,436895895045480453),(52,999895335282360465),(53,74960337481010839531733044),(54,9799082121),(55,10268778631),(56,138000387440692),(58,10268778629),(59,10268844169),(61,1491011),(62,4612122919274128310294),(65,8191075030989150494861),(70,136901412257846),(71,128103373414452),(74,557138910629564697202163515527),(76,8560325178182897877156),(77,8322211925),(80,100616388100148),(83,9298194897143364755481),(85,1040454673654874287),(86,123709689569425),(87,8486515702032804085910),(89,6778708053),(92,15436906601),(94,127008962437172),(95,12101532543346071429188),(96,864776898751397949),(97,1121521665903616084),(98,126039077015468332544434229),(100,8449410521610939695156),(104,1008889889078911009),(114,1589839393643266068),(117,4612122919274396909628),(118,207993875794555024665588318212),(119,67708036955433625401303175),(120,84122639949876),(121,86321663205428),(123,103366039732276),(124,84122639835188),(125,932335293356351540),(126,74958713946827931051933721),(127,136899466002486),(136,10268893316),(139,100615582834820),(140,136903627317395),(141,4612149942521629958204),(144,136904567349401),(145,16711983320),(148,67706893275317652606222388),(149,74961702832811218357985329),(152,12483674284),(153,100615448477828),(157,106115556941876),(161,32644834412686027648270368),(164,1035948323570450589),(174,37782510954693659789369373),(175,292766962805800977),(180,37782843009596685596155929),(181,138546787024920),(182,16710942784),(183,108207052065629594322788422),(188,126458535805143),(189,106115557154868),(193,139103053660317),(195,12953296948),(196,193520556761167),(197,783716505653289012),(198,846774597487591476),(201,103064763508823717417771046),(202,139100905914420),(204,860273850625073204),(205,86321931657268),(206,876646),(208,7010614031154278482062),(209,103365100077108),(211,12282290311),(218,1441220604597608465),(232,1013428127484444829),(233,11074052148),(234,968360241816305809),(237,1139536611417235601),(241,12282388532),(242,548888),(244,563005484463005721),(245,1657393389127606289),(246,127554490237064),(248,8302034751047588880529),(251,563006585048571949),(252,12550823988),(253,1315079681447600132),(254,1315106069726666756),(255,15369281588),(258,8560320677880999878708),(261,8302007697010741805108),(262,139100905775156),(264,103366375276596),(265,17614360242809067532637432951517421589),(266,6936777502618954014772),(267,564538440757156519435548680217),(268,100615381483572),(273,671110017394835484),(275,12282355879),(276,11745419399),(278,12282151044),(279,15503646898),(282,4612140928723359014937),(283,118761685901447),(284,103915527053364),(285,972865490711134354),(286,841869352861051788079726764084),(289,1139538264443338925),(290,96768164659336),(291,127555161342116),(293,1032512118911171487201105715252),(294,127555161325704),(295,100616321007668),(296,12282175540),(300,130307698565256),(301,7895769460784471908377),(304,127008962519092),(308,1657381842846195757),(310,1031422181135917108),(311,562996687028002836),(314,124807187562548),(317,95668048961588),(318,124805576818740),(319,186933620940882),(320,1035949972368130201),(322,118208037281844),(323,4612140935872332218436),(327,12819292332),(329,1000349247404609903721661693974),(330,16710893652),(331,13208337187766832455727),(334,12819341489),(335,65965028594442885849791366539604541461),(336,3579091735399373602836),(337,1035932929870848134),(341,76473007717344430653481012),(348,11879702673),(349,8117436684477601554572),(352,3568538477255042852988783921808678113652244500),(354,196819494264911),(358,14429904948),(360,1031424931592904756),(362,1031422181739896884),(363,125906363514932),(366,1873566171241390097),(367,7969961801733610037300),(368,103364361871412),(369,1031424930250530868),(370,7261412156064148412021915855044654),(373,4612068857384620294164),(375,31435871731111196889497625),(377,95669055627316),(378,103364630306868),(379,125906699345972),(380,1139500876215558196),(386,19647332212727234408218646),(387,7969961782488666480725),(388,614085967522769793689597395076),(393,1031430428077113396),(394,139098758209588),(396,15436669071),(397,309516143240228819983783018528),(403,549711270947254737214635131022),(404,59243416400315122732539956),(408,86321663098932),(409,122113314174702019078783005),(410,1035946123540537497),(412,34714656182820390759772017784667847259467005796377),(413,4612172460519565484112),(416,9335083949869669654580),(421,208915598254109),(423,309517049491808622240015261716),(426,32039670540121858879045636),(427,15385147564608570490916),(430,139101174472756),(431,137999716352052),(432,14905446628856175190060),(433,116009483796532),(435,138553969123380),(437,835668),(438,309517654655861357336745967636),(439,118761685827737),(440,12102181084232870838297),(450,136903559970902),(453,123709756727453),(454,68726389776469),(455,1564844),(456,1116997173474549892),(461,4694451154981720122096879808084199672020934678),(462,463924094242054226),(469,1878069769794977812),(471,129757876101284),(473,84122438541444),(477,208915598368821),(478,9798992004),(480,125907034890292),(481,5497566629863914766368),(489,3210116310531607601177),(490,812186592599971418776158175302),(492,13691822212),(493,788217905451991176),(498,3579051193655737163796),(500,1315106069726666773),(501,3837386685925652897799),(505,16980574304),(506,136904567431383),(507,1117010915356762249),(509,1603340847884836949),(510,702645111263600673),(512,68723839180832),(513,90170222338100),(515,8560325178182092259462),(520,15053020595190753755202),(522,463918596079878212),(524,3726679198784576192529),(526,16712016101),(530,1139541008859693108),(532,936843840786145416),(552,8486475169637499846790),(553,229256563826773),(556,68009752131199995640807559),(562,15638257893),(593,1126021966526398639),(596,235851754250265),(615,136349105725449),(620,1126023616599310493),(621,16778911919),(628,193520556580881),(709,8376892688969767052951997208797193),(719,1878058225996832804),(724,138554371571884),(738,14647097636781151133702),(748,468427692258361352),(755,68726255444053),(756,999917324843245639),(762,139102919516317),(773,33551491928950896100589612),(776,136354475253825),(797,1531271707766267929),(798,1751958533056086060),(799,1823994134176776196),(805,14610298737421724516418),(806,21542740000),(815,3481873),(816,202317321011297),(817,999917878962077875),(818,31435023095294520595759112),(819,886461786031288140784654999584),(822,1441187618913198097),(826,3449113),(828,3514649),(829,3547417),(833,3547421),(835,3252517),(838,3252519),(842,14499618272979467206722),(844,14942340130748496445506),(852,3547445),(858,3547447),(868,3547457),(869,3252549),(874,3481929),(875,2941257),(891,2109625640725028670359478737354774),(893,1540287703248683030),(904,15385071003414905397316),(905,3449189),(909,3383655),(911,3481959),(915,436884899660726289),(919,3481969),(942,1261038133911388167),(945,13208337187768711438383),(956,475416126771611206299850842134),(963,1031448572636463213),(974,111527465611576749402406934),(989,12544263398417475207174),(991,3800421139084684238868),(993,563005485268566048),(995,59485062437019035182344139726851096620),(1000,123709487784083),(1002,16644866153),(1004,195719848419405),(1008,16644841536),(1014,136904499298368),(1029,16913186940),(1040,136901479268376),(1041,4611978784842451255318),(1042,32644834507279763107266628),(1064,1531279404348096532),(1074,272378244514514778272236494870),(1076,563005485268607005),(1078,1589817402269605913),(1102,123622995615119366364069913),(1107,881501563393400308432514744324),(1111,1387177408666705956),(1115,1711436586065338397),(1117,31133418915285253828640790),(1122,3579028655863706599444),(1129,3416421),(1133,3383639),(1135,3383607),(1136,3416445),(1141,16980574422),(1146,186922815889428),(1149,423386199433068564),(1155,79170474549257),(1156,4612149944718908203025),(1157,1711436586065338413),(1159,463926292795531286),(1161,16711123008),(1162,32040039506532928642973762),(1163,4612122911576070422557),(1168,1015872),(1173,3416405),(1177,228704928792608),(1180,3514721),(1187,16644882537),(1189,707149264204234888),(1199,689132662241525788),(1202,4612140928723358785553),(1205,2924885),(1207,3726679198787932004381),(1211,3514709),(1217,1819512527466643500),(1219,84122774044756),(1221,7084351412871190749207),(1226,3456759802611396243640586916833859183545827332),(1229,463918596079403028),(1230,16710795328),(1240,3449161),(1249,4612235510913610252320),(1254,68007870329103000978653317),(1259,9335097462319832735908),(1273,3984965147614192730144),(1275,4612172460518827065376),(1278,1603350193733673028),(1280,31435023104301719850500104),(1283,23623114784),(1284,193520556580889),(1285,32039855025580842439712786),(1287,126458199326803),(1298,563005485268770848),(1302,14647012062339038109700),(1306,562996687028002841),(1308,3837359660480470450184),(1309,1878069769795043388),(1315,8191340761509778399374),(1325,1135012671898640540),(1327,1441220604597878829),(1328,3837386691424822001696),(1330,454916894383194144),(1332,5571353603406752325652),(1333,122113314174702019414515744),(1336,3579028655863706583048),(1339,864776896871931929),(1346,9224407986827613700246),(1349,208915598630972),(1352,14647106643980540108804),(1355,186922681647181),(1356,19647258394216945212899336),(1364,136896379150433),(1366,136904768675993),(1367,85772108734599),(1370,67707446749699107198189704),(1384,1135032458745126981),(1387,1396149973036507155),(1388,136354408882380),(1389,8191322747111268819079),(1400,136353871487108),(1404,208915598417979),(1405,1589817399853654021),(1412,16912449632),(1413,186923084324932),(1415,1139547059999326365),(1418,1044962122311327951),(1421,13577366645385034596400),(1426,122416283404802379166720006),(1434,13134644787616005505101),(1435,1657385142991724561),(1436,137454927142975),(1448,131407277514886),(1449,23623114846),(1462,15089819494550180372486),(1464,196819494387791),(1465,4058752123909030936608),(1485,563003284903133216),(1497,10330613566177009647636),(1503,999917878962176135),(1506,193520556285977),(1509,8560329705974331129990),(1511,1121515609998917656),(1520,8264843990133075779605),(1539,119687567288493311217205314),(1545,13208422760010325221414),(1572,56826646992936343495517341979530248214),(1583,886453928013460644046087569431),(1584,1711436585125814325),(1592,1540278906819895303),(1618,9335178522163913654445),(1625,981897979001675909),(1636,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722622 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xdec15983e9115d 0xea453582c1052e 0x1b24354871b0746 0xf8c1ea86d90d9e) (w 0x1a5435c8699067e 0x2e6c60386870d96 0x11a419f84f109de 0xe34091888a80b7)) (q (w 0x3c000888d10f2 0x1c09b84c1006a 0x3c09187ec80cf 0x1ce00381370982) (w 0x267203cc5e710fd 0x20c2040c10b121e 0x25ac42840878086 0x21c23d80e107f6))) (q (q (w 0x164c09b80070102 0xd4033807300f2 0x266a033c00f0002 0x11ec1658a91053e) (w 0x1cc140882a80e7 0x301c00186270386 0xe741e383cd09da 0x5b4234847b082a)) (q (w 0x9c019899d0052 0x4003806703ca 0x8a014c00d001e 0x6fc022885700b6) (w 0x8e2b98399146a 0x29c0118123112d 0x92011c0010bfa 0x215c43d808700ae)))) (q (q (q (w 0x130401182351102 0x405383e3026e 0xa412d85fd001e 0xe2011c007006a) (w 0x2d4c0c485c509de 0x354379870318e2 0x9619f826f018a 0x427681c30501)) (q (w 0x236c505849a8073 0x1c0c38080b51476 0x2d4c03e80eb0542 0x107401288390072) (w 0x1e4403c84691146 0x4456887f141e 0xa419f800d001e 0xcc01381e5006a))) (q (q (w 0x102006c0070046 0x15cc0f2805b0382 0xcfc41088310236 0x1d342cc8c60804b) (w 0x23d4175897703fa 0x17343e34039867e 0x318430183bb0b32 0x1bcc37a88e10e3e)) (q (w 0x10541e38573067e 0x11ec1ce84ef08d2 0x180c2e68c5e8083 0x1b4436788e10e36) (w 0x10437d803f081a 0x1a34039803916da 0x13c460384110d0e 0xe741e383cd09de))))) (q (q (q (q (w 0x114012847b082a 0xe642b983e308d2 0xa400781e5067e 0x8c0198027006a) (w 0xa4a012c00d000e 0xb2c548800b03ee 0xf24418864b0d32 0x209419d80c3079e)) (q (w 0xf8c234838d008e 0x164c29a800f000e 0xe642b780450a5e 0xa40068025006a) (w 0x8c019802703ca 0x4cc1164007800e 0x1a005c22d025a 0x102a003c00f0c4a))) (q (q (w 0xf41de400d8b16 0x8e113830c801f 0x150a012c0930779 0xa74024402984ea) (w 0xd60d3824703da 0x296c48b82af0131 0xef403a84068073 0x1c19a818a807f)) (q (w 0x1c6c3b182e48083 0x1c042e685ef0be2 0x6e44fb851f1386 0x251c02087b7068a) (w 0x7fc0b583671162 0x8f2020c00708d2 0xabc11489f3032a 0xfc037824d03da)))) (q (q (q (w 0x1c0c49581ff0806 0xaaa022c0070a3e 0x3e4284850304fa 0x8a415183bd0c3a) (w 0x172c2d582af048a 0x17cc0ff84030b86 0x140c1554047800e 0xef430e852d0a12)) (q (w 0x8a415382a30aa2 0xabc2dd82450436 0x12600385f303fe 0x2dcc1d285ab1671) (w 0xcbc0ca80470092 0x1c3436485f30806 0x1c1c39787010e36 0x11404788b10a3e))) (q (q (w 0x7fc17c87b70372 0x11a024c007110a 0xd042a381310b22 0x7e40658495078a) (w 0x12407b82750346 0x24ac4a38045011e 0x147c383872f0e06 0x7fc17c87b70372)) (q (w 0x1160038469110a 0x11941d780370849 0x20f402080450a62 0x1c01981ff00f6) (w 0x3c3dd40418f2e 0x1c06580f901e2 0x1e5c0028852801f 0x1060038041008b)))))) (q (q (q (q (q (w 0x93413b82590051 0x18c2014c00703fe 0x14441cc849711d6 0x10600380450082) (w 0xc22022c2050345 0xa142f185e1042a 0x128c00c4047800e 0x17cc2fa838f05e6)) (q (w 0x11c4eb8243000e 0x22f4449820d0a1a 0x1c0ff88850136 0x126003824a808f) (w 0xf6c55a807f0099 0xc5c1578131012e 0x9a41b0834d074e 0x76c0e286b714d6))) (q (q (w 0x10140818a2d0c7e 0x1d7424a877300ba 0x22d43938a710282 0x11a42888137098a) (w 0x224c1428173117a 0x6fc4428afb0136 0x24ac386867b0d92 0x2824383872f0e06)) (q (w 0x66430e404d800e 0x198c1848bbf16a2 0x17942868047095e 0x134065818d0bbe) (w 0x20f403d820d050a 0x14440208137098a 0x221404d8893117a 0x11e003885303fe)))) (q (q (q (w 0x1c3431f86c90665 0x231450480610206 0x1edc664806514e2 0x1ec42981bf008e) (w 0x22d44428041026e 0xaea023c469107a 0xf7401780fd010a 0x12c42768ad9161e)) (q (w 0xc4c0978bbf046e 0x224c2888137098a 0x9844a388850136 0x22f41ae80f70bca) (w 0x1142017c00703fe 0x1edc55781b314d2 0x3dc06585e5005e 0x11c1ae82610346))) (q (q (w 0x14440208137098a 0x26c44988bd08d2 0xbe00381ff110a 0xce2023c007030d) (w 0x143449588e10e36 0x1efc38187011126 0x11c3db8cc9178a 0x131413088b1128e)) (q (w 0x5a44298511026e 0xbc0038885116a 0xbe03d8041107a 0x10607784ed02b9) (w 0x11e003861f02d5 0x9ec16380410f51 0x93401481ed0536 0x2403783e3130e))))) (q (q (q (q (w 0x484201803f0066 0x428881ff083a 0x11c4ce839906d6 0x106003802f0f12) (w 0xf0a022c0070089 0x150c2a4827d078a 0x107423480450c12 0x104003816b03fe)) (q (w 0x32c13e404d805e 0x147c38180490756 0x114197805788d2 0x1c01781ff083a) (w 0x112020c041009a 0x11600381ff083a 0x14402a81a10261 0xa40f6829d0536))) (q (q (w 0x100c01f806f049a 0x40ff841d008a 0x104003802f035a 0xa14036824c8053) (w 0x17ac11c84c10572 0x1c0ff841d008a 0xa41fe80d1007f 0x10601785110082)) (q (w 0x32c00782c5091d 0x1040148002801f 0x26c1c24003805e 0x1d9c326866c8053) (w 0x11419781bf007e 0x1ea2020c511026e 0x187c44380410072 0xc1cc800108d2)))) (q (q (q (w 0xbc022841d03fe 0x9f42a14039800e 0x57c0a180cb0b22 0x15cc01f8775056a) (w 0xcbc0df813708d2 0x7fc2888045041a 0x2aa40b48007083a 0xe601c802f0006)) (q (w 0xabc1d484a90d8d 0xe430f8a5b0132 0x7fc20e8045065e 0x6fc1cc802f0002) (w 0x22ca01cc0070006 0x21fc0ce81690c3e 0xc01780390002 0x281c1e2886c8073))) (q (q (w 0x83430487a30a92 0xe44188003037e 0xbc20e81ff008a 0x15c41f4041800e) (w 0x1074022832f0082 0x20c40df802f03fe 0xe600380390006 0x1d82020c4690635)) (q (w 0xa2c02081bd007e 0x4dc288813b0472 0x1060038045065e 0x1e9450380db01c9) (w 0x2484020862714ee 0x5b4022832f133a 0xc03d802f0072 0xbe00381a28007))))))) (q (q (q (q (q (q (w 0x7ea01cc00701f1 0x1c0f14041800e 0x146003820c809b 0x84202ac00712bd) (w 0x1c10c4057800e 0x186003823880b7 0x942032c007049d 0x1c1364067800e)) (q (w 0x1e6003827c80e7 0x3b203ec0070509 0x1c166407f800e 0x21600382d08103) (w 0xb7a043c00705a9 0x1c1714089800e 0x24e00382f28117 0x62a04bc00705e9))) (q (q (w 0x1c17c4099800e 0x27e0038314813b 0x229a052c0070651 0x1c05e40a7800e) (w 0x2c6003835e8153 0x5aa05ac00706c5 0x1c11140b7800e 0x2f600380f28177)) (q (w 0x5a061c0070335 0x1c1984017800e 0x31e00381fe818b 0xb82002c0070009) (w 0x1c03840cd800e 0x33e00381d280e3 0x6a035c00700d5 0x1c201401b800e)))) (q (q (q (w 0x23e003808e81ab 0xbda06bc0070781 0x1c16b40d9800e 0x4e003801281bb) (w 0x282070c0070415 0x1c01840a1800e 0x39600380fa8063 0x662073c00702f5)) (q (w 0x1c1b340e9800e 0x3b6003812881d7 0x48a003c0070191 0x84c3dd40c98982) (w 0x102c2f4849081df 0x23aa06fc3cd01be 0x4f2078c80b0052 0x260c109863f00c6))) (q (q (w 0xc0456b85d11216 0x88446f88e10cea 0x1afc36086c3043e 0x208c15a83a7060a) (w 0xfdc0ab40638376 0x12e406181d901c2 0x73c18c832681c3 0x5e41b78015023e)) (q (w 0x3ac3e884b909f6 0x227c3cb80e10c42 0x24a00ac8930006 0x2b4041842907b6) (w 0x242070c1c900da 0x28b41f082990cba 0x37c1b880a3166e 0x24ac4d8865f0e5e))))) (q (q (q (q (w 0xe9c36086c30d8a 0x133c3b981bb08da 0x13ec080810701c2 0x24603e838b0256) (w 0x2bc404989cd00d1 0x1b405680e10852 0xe2c0e4807d09f6 0x1dcc048806280d3)) (q (w 0x22d44a388b100d2 0xd841aa8b2480c7 0xf1c1f083e71256 0x280400e86730686) (w 0x2bc40a28a990cca 0x18c1b980af0202 0x133c3b981bb08da 0x7241c5812b00d2))) (q (q (w 0x22d44a388b100fa 0x2c5421b81d080c7 0x14c423285430a8a 0x2214063807b00c6) (w 0x188458480151126 0x227c3f08003113e 0xd3c58440638006 0x22d4001807b0c42)) (q (w 0x4dc4428cc90f6e 0x227c00a80630fc2 0x1d401840158006 0x2a1400c811107ae) (w 0x14041cb84db09b2 0x26403c80b50162 0x3ac06380c303b2 0x1e43c340318056)))) (q (q (q (w 0x28ec0078607078a 0x1b0438d892b11c2 0x9fc0a9400f8d7e 0x86c37b81930202) (w 0x18e1d082af048a 0x54c0d480390049 0x23841a58994804b 0x1bcc06982c90d6a)) (q (w 0x7401c80730df2 0x40408886fb1336 0x1dc0318373004a 0x73c00781b50ee6) (w 0xc43db83450a02 0x214c4a388b107c6 0x1ec00280d501d6 0xac04d847b018e))) (q (q (w 0x221400a88b5113e 0xb3c077400f8006 0x219452f83010b5a 0xf8c17783eb0136) (w 0x24ac37c86b50d92 0x42c23d86fb0de6 0x10a422c8092803b 0x291c05680950032)) (q (w 0xdcc0258135009e 0x5c03681f1003a 0x14040e486d506e2 0x22c41f186fb0dea) (w 0x11ec24b807b128e 0x5e3cb810b116a 0x86c18180490d59 0x240038bcb0592)))))) (q (q (q (q (q (w 0x151421b83d90b52 0x14c42328543006e 0x31c1e987b7002e 0x130c44f802b0136) (w 0x3c3cb810b092e 0x1f8400a8003110a 0x1e32003c003113e 0x9a007c3f50242)) (q (w 0x3e001800f0c4a 0x32c2c880790a85 0xad4236815f0286 0xc09b80d10ed6) (w 0x1eb45f0801e802b 0x15cc1978015007e 0x4dc063807b008a 0x212400088991136))) (q (q (w 0x187c450800f0c4e 0xc43d8007083a 0x20f2003c0070c4a 0xe0038003011a) (w 0x31c04580d50779 0x2f41de40078006 0xc06e804d010e 0x123c2e788b6801f)) (q (w 0xa00ac92b11c2 0x3fc02140178102 0xc00b82fb110a 0x743128884803b) (w 0x7400b80f0803b 0x912012c611003f 0x1bc0d38391053a 0x364063808b000e)))) (q (q (q (w 0xa3c1c8402b8006 0x1340428087018a 0x23ea018c00301ba 0x11ec06581011892) (w 0xe942df8c12806f 0xc3c18883730436 0xd2c2cb860b006e 0x2a2c57c86030c0e)) (q (w 0x1b04379871d0e9a 0x1edc31d801512ee 0x22d401587970062 0x144443888b11126) (w 0xcbc054804d004a 0x6c06e80cb01b2 0x7400f80170006 0x1c00b80c8803f))) (q (q (w 0x364063841d006a 0x7c3128003003e 0xc06b8852803f 0x1de44244025803e) (w 0x3c3c1898b0c4a 0x39c01a8847000e 0x5c00e8025083a 0x13406380d9003e)) (q (w 0xecc0a940038006 0x1f406181c3019e 0x29a003c11f013a 0x7543b9400f8d12) (w 0x3a00bc0c30382 0x167c388863f0a6e 0x38c069805f11a6 0x13a420c8a390e06))))) (q (q (q (q (w 0x3e1e581b908d6 0x3141de80cf005d 0x7e3ec8a96803b 0x961e885950e21) (w 0xae00188a5042d 0x2b443dc80db07c9 0xc600180b7110e 0x1e5a01ac0031151)) (q (w 0x22411d4005800a 0xde25c81cf023e 0x102002c00510a5 0x7201cc63d0d0a) (w 0x76028809f00d6 0xf9c381802506a9 0x2994530851f01c6 0xf2c2b7896f07ca))) (q (q (w 0x30c00e402588d2 0x1edc0dc8024803b 0x22d401b8007113e 0x2dc442879701e2) (w 0x2c2c2084007806a 0x24ac469889d003e 0x282438687030cf6 0x2fa00fc1bf0796)) (q (w 0x14bc00f8b710dae 0xfcc1e58571004b 0x1c01a807b110a 0x1e45e883d116a) (w 0xd4003838d1109 0xd601b889e800f 0x8e02683930045 0xbe0628061005d)))) (q (q (q (w 0xde00380811125 0xfe00380670f2d 0x32005c00b000d 0x1b542b883e30796) (w 0x1edc31d86e50dd6 0x2c00480cf005e 0x8c4428037007e 0xbec43888a90a5e)) (q (w 0x24ca003c003000e 0x7400b88bd08a6 0x1c1b584691152 0x2600187971126) (w 0x1edc0dc800f0041 0x11a41b583cb0012 0x1c3ea88a900f6 0x224c3cb80350006))) (q (q (w 0x640c18ca48013 0x2ac2fa84430126 0x22f42f98051003e 0xe6428881bf144a) (w 0x20f445488b500f6 0xdac00488931162 0x1dca005c003000e 0x188445e896500d2)) (q (w 0x22a41b5800b113e 0xc0048893000e 0xf2c1f283f28017 0x22a445e836b1992) (w 0x1edc0048137000e 0xdaa006c0030016 0x2c3db800d03d2 0xc00388a90012)))))))) (q (q (q (q (q (q (w 0x27cc158839a8013 0x11a42c987c30802 0x2e0df8a070e0a 0x22006c5e701e1) (w 0x1c1b588a90166 0x8bc45840098006 0x1e0038009009a 0xdb2004c0c31295)) (q (w 0x133448a400f868a 0x5d45b88b350a36 0x1a0c38d87131272 0x1d3c3a187490e9a) (w 0x11a429785930c0e 0x21ec440887d0182 0x32c061805510fe 0x5642b680b7035a))) (q (q (w 0x2ab430f81190476 0x41cc8033179e 0xc003862500f6 0x21a400487a8802f) (w 0x125c30f880b10fa 0x5c00186250022 0x47c0194017800e 0x544994019802e)) (q (w 0xc44b87af08d2 0xc1c00787ac802b 0x2ab42b684bb0b26 0x6b406580c3002a) (w 0x1894019861f016e 0xc1c44c400f800e 0x32c0618015001e 0x2dc11d8159035a)))) (q (q (q (w 0xcc30f84bb0232 0x5c00386250002 0x6e454888ba801f 0xf341e387af180e) (w 0xe7423484150012 0x1ec45288371146 0x26c2f3800308f6 0x400b800f0022)) (q (w 0x32ca004c0070c4a 0x3a40e1814901ca 0x21a41e287a9014a 0x33c30f80b7050e) (w 0x21f429783e3130e 0x400c887f10f6 0xc00480070c4a 0x4608f8008801f))) (q (q (w 0xa0c301838f02dd 0xec470871f065e 0x32c2768013019e 0x4441e286f30dea) (w 0xf8c37d899b073a 0x2e423488a3082a 0x9c014847b0bce 0x40400780110066)) (q (w 0x1c31280010012 0xd5c16e40098006 0x21fc43e87670ae2 0x7042ec400f8006) (w 0x2e4451876d07c6 0xcbc0fa800f0bce 0x3540198027016e 0xef4556861f019a))))) (q (q (q (q (w 0x1d40378077011e 0x4312800900ba 0x1e24004c003000e 0xe340238006801f) (w 0x243c8878f001e 0x2600180070002 0x1982007c053000d 0xf8c00585830f3a)) (q (w 0x1c00080b900f6 0xc004800f0216 0x19ec03f81468023 0x7ac4848735079e) (w 0x21a40df89070ece 0x2a12009c00310fa 0x20c07683db00e2 0x41c00981c500da))) (q (q (w 0x1434288807b0202 0x3c43487a900fa 0x21f400888790012 0x20c4003800110fe) (w 0x220403d800b0006 0x21f4004800f0ade 0x20c4003800110fe 0x3b456d400b8006)) (q (w 0x4c28681c500da 0x4443c851100f6 0x2f4418800110fe 0x2c05d803d0f52) (w 0x1c004800f10d2 0xe2008c00310fa 0x199c58d83cf04ce 0x1cbc36389fd0a76)))) (q (q (q (w 0x19dc33c88d30e36 0x208c5d986730ce2 0x11a400580cb0022 0x15bc2978881037e) (w 0x24418800110fe 0x1c007887d0b26 0x2e00382950006 0x92007c61f000d)) (q (w 0x22cc45588b915a2 0x430f80030172 0x1c005800900f6 0x44007883e8023) (w 0x6fc512802a801f 0x4451288368023 0x2c00481bf001e 0xb400340098006))) (q (q (w 0x189444b400f8012 0xe3444c40118006 0x4008c0110c4a 0x2c00780070012) (w 0x15c04b80a08013 0x2e004802300c2 0x221c43e80c10f85 0x1c1cc861f0016)) (q (w 0x3e00180090036 0x16c02c80cf022d 0x32c06d834500ca 0x1c0c22980150f5e) (w 0x2c01884690a3e 0x6c288800f0c3e 0x2600180070012 0x2e0048295000d)))))) (q (q (w 0x2c30f80111611 0x1e00380010012 0x131418386231179 0x227c42981371152) (w 0xc4428007000a 0x140068892800b 0x1f8400188851152 0xe344894005800e)) (w 0x4426884b108a 0x60018007000a 0x86270009 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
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
  intro h20 h28 h36 h44 h46 h56 h58 h59 h64 h79 h92 h100 h106 h120 h122 h123 h127 h128 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722622 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4024 u20 20),(R u1 Z6 1),(R u1 Z6 1)⟩,Z921,(R u36 Z1830 36),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z285,(R Z4118 u106 106),Z285,Z285⟩,(R u85 Z1109 85),(R u57 Z2076 57),Z3456⟩,⟨Z512,(R (R Z1364 u28 28) u59 59),(R u127 (R u79 Z2418 79) 127),Z3758⟩,⟨Z703,Z1584,(R u37 (R u21 Z2710 21) 37),Z3924⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4043,(R u1 Z37 1),(R u1 Z37 1)⟩,Z956,(R u101 Z1898 101),(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨(R Z349 u69 69),Z4139,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1159 85),(R (R Z2195 u44 44) u59 59),Z3564⟩,⟨Z546,(R u85 Z1475 85),Z2462,Z3791⟩,⟨(R u79 Z771 79),(R (R Z1628 u28 28) u64 64),Z2797,Z3944⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4065,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1025,Z1957,Z3326⟩,⟨(R u65 Z441 65),Z1222,(R (R Z2271 u100 100) u106 106),Z3615⟩,⟨(R (R Z588 u28 28) u44 44),Z1514,(R Z2588 u122 122),Z3868⟩,⟨Z797,(R u101 (R u65 Z1703 65) 101),(R u56 Z2875 56),Z3984⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4086,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1073 85),(R u56 Z2019 56),Z3410⟩,⟨Z475,Z1288,Z2369,Z3668⟩,⟨(R (R Z644 u5 5) u15 15),Z1542,Z2636,Z3903⟩,⟨Z822,(R u36 Z1771 36),(R u121 Z2942 121),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4028 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,Z925,(R (R u36 Z1840 36) u44 44),(R u128 Z3199 128)⟩,⟨⟨Z291,Z4124,Z291,Z291⟩,Z1128,(R Z2112 u106 106),Z3495⟩,⟨Z521,Z1381,(R u127 Z2425 127),Z3762⟩,⟨Z710,(R u127 (R u79 Z1589 79) 127),(R u101 (R u85 Z2736 85) 101),(R Z3929 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4048,(R u1 Z45 1),(R u1 Z45 1)⟩,Z968,(R u37 Z1911 37),(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z401,(R Z4145 u60 60),Z401,Z401⟩,(R u85 Z1169 85),Z2203,Z3570⟩,⟨(R u79 Z551 79),(R u85 Z1488 85),(R u128 Z2480 128),Z3826⟩,⟨(R u79 Z775 79),(R (R Z1632 u28 28) u64 64),(R Z2803 u120 120),(R Z3950 u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4070,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1039 u92 92),(R u37 Z1972 37),Z3333⟩,⟨Z455,Z1235,(R u37 Z2287 37),Z3619⟩,⟨Z593,Z1519,(R Z2593 u122 122),Z3876⟩,⟨(R u79 Z807 79),(R u36 Z1724 36),(R (R u56 Z2884 56) u64 64),Z3988⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4090,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u21 Z1078 21),(R u56 (R u36 Z2028 36) 56),Z3418⟩,⟨Z480,(R (R Z1312 u28 28) u58 58),(R Z2378 u106 106),Z3710⟩,⟨Z650,Z1546,(R Z2644 u123 123),Z3908⟩,⟨(R u21 (R u1 Z847 1) 21),Z1782,(R u128 Z3095 128),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4034,(R u65 Z25 65),(R u65 Z25 65)⟩,Z929,(R u37 (R Z1888 u5 5) 37),(R u128 (R u127 Z3241 127) 128)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4128,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1133 21),(R (R Z2141 u44 44) u58 58),Z3506⟩,⟨(R Z533 u15 15),(R (R Z1391 u92 92) u123 123),Z2435,Z3776⟩,⟨Z720,(R u79 Z1596 79),Z2753,Z3933⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4054 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,Z972,(R u101 Z1934 101),(R u128 (R Z3316 u120 120) 128)⟩,⟨⟨Z405,(R Z4151 u60 60),Z405,Z405⟩,(R u56 Z1191 56),(R Z2220 u123 123),Z3577⟩,⟨(R u79 Z557 79),Z1501,(R u121 Z2516 121),Z3830⟩,⟨Z789,(R Z1653 u92 92),(R Z2832 u63 63),Z3954⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4074,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),Z3341⟩,⟨Z463,(R u57 Z1251 57),(R u101 Z2307 101),Z3653⟩,⟨Z606,Z1529,(R Z2616 u59 59),Z3881⟩,⟨(R u79 Z811 79),Z1729,(R u57 Z2925 57),(R Z3995 u106 106)⟩⟩,⟨⟨⟨Z178,(R Z4097 u60 60),Z178,Z178⟩,(R u21 Z1085 21),Z2046,Z3432⟩,⟨Z488,(R (R Z1336 u92 92) u122 122),Z2387,Z3716⟩,⟨(R Z669 u69 69),Z1552,(R u36 Z2650 36),Z3913⟩,⟨(R u85 (R u65 Z873 65) 85),Z1811,(R u57 Z3112 57),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4039 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,Z934,(R u101 Z1892 101),(R u127 Z3251 127)⟩,⟨⟨(R u79 Z335 79),Z4134,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1145 21),Z2188,Z3522⟩,⟨Z542,(R u21 Z1449 21),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3783⟩,⟨(R u79 Z756 79),Z1606,(R u56 Z2768 56),Z3938⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4058,(R u65 Z71 65),(R u65 Z71 65)⟩,Z985,(R u101 Z1938 101),Z3321⟩,⟨⟨(R u1 Z421 1),Z4158,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1214,Z2256,Z3608⟩,⟨Z567,Z1510,(R Z2562 u58 58),Z3841⟩,⟨Z793,(R u37 (R u1 Z1677 1) 37),(R Z2855 u120 120),Z3959⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4082 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1065 85),Z2009,Z3372⟩,⟨Z471,(R u121 Z1274 121),Z2325,Z3660⟩,⟨(R Z615 u92 92),Z1537,Z2626,Z3899⟩,⟨Z816,(R (R Z1760 u100 100) u106 106),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3999⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4114 u106 106),(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1105 85),Z2064,Z3437⟩,⟨Z499,(R (R Z1340 u92 92) u122 122),Z2413,Z3724⟩,⟨(R Z696 u46 46),(R (R Z1577 u15 15) u63 63),Z2677,Z3920⟩,⟨Z903,(R Z1815 u100 100),(R u127 (R u121 Z3143 121) 127),(R Z4019 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4025 u20 20),(R u1 Z9 1),(R u1 Z9 1)⟩,Z922,(R u36 Z1831 36),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z287,(R Z4119 u106 106),Z287,Z287⟩,(R u85 Z1110 85),(R u57 Z2080 57),Z3458⟩,⟨Z515,(R (R Z1365 u28 28) u59 59),(R u127 Z2420 127),Z3759⟩,⟨Z704,(R u79 Z1585 79),(R u37 (R u21 Z2716 21) 37),Z3925⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4044,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z957 u20 20),(R u101 (R Z1904 u69 69) 101),(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z378,Z4141,Z378,Z378⟩,(R u85 Z1166 85),Z2198,Z3566⟩,⟨Z547,(R u85 Z1481 85),(R u128 Z2467 128),Z3792⟩,⟨(R u79 Z772 79),(R (R Z1629 u28 28) u64 64),Z2798,Z3945⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4066,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1031,Z1958,Z3327⟩,⟨(R u65 Z447 65),Z1225,(R (R Z2273 u100 100) u106 106),Z3616⟩,⟨(R (R Z589 u28 28) u44 44),Z1515,(R Z2589 u122 122),Z3873⟩,⟨(R u79 Z804 79),(R u101 (R u65 Z1704 65) 101),(R (R u56 Z2880 56) u64 64),Z3985⟩⟩,⟨⟨⟨Z152,Z4087,Z152,Z152⟩,(R u85 (R Z1075 u69 69) 85),(R u36 Z2022 36),Z3412⟩,⟨Z477,Z1296,Z2370,Z3670⟩,⟨(R u79 Z645 79),Z1543,Z2639,Z3904⟩,⟨Z830,(R u36 Z1773 36),(R u121 Z2943 121),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4029 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,Z926,(R (R u36 Z1842 36) u44 44),(R u128 Z3200 128)⟩,⟨⟨Z293,Z4125,Z293,Z293⟩,Z1129,Z2126,Z3500⟩,⟨Z522,Z1384,(R u79 Z2426 79),Z3763⟩,⟨Z711,(R u79 Z1591 79),(R u101 (R u85 Z2742 85) 101),Z3930⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4050,(R u65 Z63 65),(R u65 Z63 65)⟩,Z969,(R u37 Z1915 37),(R u128 Z3302 128)⟩,⟨⟨Z402,Z4146,Z402,Z402⟩,(R u85 Z1170 85),Z2205,Z3572⟩,⟨Z554,(R u85 Z1490 85),Z2483,Z3827⟩,⟨(R u79 Z776 79),(R u128 Z1636 128),Z2806,Z3951⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4071,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1040 u92 92),(R u101 Z1985 101),Z3335⟩,⟨Z459,(R u57 Z1239 57),(R u37 Z2290 37),Z3620⟩,⟨Z595,Z1520,Z2594,Z3877⟩,⟨(R u79 Z808 79),(R u36 Z1726 36),(R (R u56 Z2885 56) u64 64),Z3989⟩⟩,⟨⟨⟨Z172,Z4092,Z172,Z172⟩,(R u21 Z1080 21),(R u36 Z2029 36),Z3420⟩,⟨Z481,(R Z1313 u58 58),(R Z2381 u106 106),Z3712⟩,⟨Z651,Z1548,(R Z2645 u123 123),Z3909⟩,⟨(R u21 (R u1 Z849 1) 21),Z1785,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4035,(R u65 Z26 65),(R u65 Z26 65)⟩,Z930,(R u101 Z1889 101),(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨(R u79 Z331 79),(R Z4130 u60 60),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1140 21),(R (R Z2142 u46 46) u58 58),Z3517⟩,⟨(R Z534 u15 15),(R (R Z1392 u92 92) u123 123),Z2444,Z3778⟩,⟨Z721,(R u127 Z1597 127),(R u56 Z2764 56),Z3934⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4055,(R u65 Z68 65),(R u65 Z68 65)⟩,Z980,(R u101 Z1935 101),Z3317⟩,⟨⟨Z406,Z4152,Z406,Z406⟩,(R u56 Z1197 56),(R Z2221 u123 123),Z3578⟩,⟨Z558,Z1503,Z2537,Z3831⟩,⟨Z790,Z1659,(R u127 Z2849 127),Z3955⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4076 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1060 85),(R u101 Z1996 101),Z3351⟩,⟨Z466,(R u121 Z1265 121),(R u101 Z2311 101),Z3654⟩,⟨(R Z612 u92 92),Z1532,(R Z2618 u59 59),Z3895⟩,⟨(R u79 Z812 79),Z1732,(R u57 Z2926 57),(R Z3996 u106 106)⟩⟩,⟨⟨⟨Z179,(R Z4098 u60 60),Z179,Z179⟩,(R u21 Z1086 21),Z2052,Z3433⟩,⟨Z491,(R (R Z1337 u92 92) u122 122),(R (R Z2406 u15 15) u63 63),Z3718⟩,⟨Z671,Z1553,(R u56 (R u36 Z2653 36) 56),(R Z3915 u60 60)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1812 u100 100),(R u127 (R u121 Z3132 121) 127),Z4014⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4040,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z936,(R u101 Z1894 101),(R u127 Z3252 127)⟩,⟨⟨(R u79 Z343 79),Z4135,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1156 85),(R (R Z2191 u44 44) u59 59),Z3524⟩,⟨(R u79 Z543 79),(R u21 Z1452 21),(R (R Z2459 u46 46) u64 64),Z3784⟩,⟨(R u79 Z761 79),Z1608,Z2770,Z3941⟩⟩,⟨⟨⟨Z87,Z4059,Z87,Z87⟩,Z988,(R u101 Z1939 101),Z3322⟩,⟨⟨Z429,Z4159,Z429,Z429⟩,Z1216,Z2259,Z3610⟩,⟨Z570,Z1511,(R Z2563 u58 58),Z3854⟩,⟨Z794,(R u37 (R u1 Z1678 1) 37),(R u56 Z2863 56),(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z139,Z4083,Z139,Z139⟩,(R u85 Z1066 85),Z2011,Z3375⟩,⟨Z472,(R u121 Z1277 121),Z2358,Z3661⟩,⟨(R Z616 u92 92),Z1538,Z2627,(R Z3900 u20 20)⟩,⟨Z817,(R (R Z1762 u100 100) u106 106),(R u121 Z2939 121),Z4000⟩⟩,⟨⟨⟨Z247,(R Z4115 u106 106),Z247,Z247⟩,(R u85 Z1106 85),(R u57 Z2067 57),Z3439⟩,⟨Z502,Z1341,(R u127 Z2414 127),Z3752⟩,⟨(R Z697 u46 46),(R (R Z1579 u15 15) u63 63),Z2682,Z3921⟩,⟨(R Z904 u20 20),(R u36 Z1821 36),(R u127 (R u121 Z3144 121) 127),(R Z4020 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4026 u20 20),(R u1 Z15 1),(R u1 Z15 1)⟩,Z923,(R u36 Z1834 36),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z288,(R (R Z4121 u60 60) u106 106),Z288,Z288⟩,(R u85 Z1111 85),(R u121 Z2102 121),Z3488⟩,⟨Z516,(R (R Z1366 u28 28) u59 59),(R u79 Z2421 79),Z3760⟩,⟨Z705,(R u127 Z1586 127),(R u37 (R u21 Z2719 21) 37),Z3926⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4045,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z959 u20 20),Z1905,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z391,Z4142,Z391,Z391⟩,(R u85 Z1167 85),Z2200,Z3568⟩,⟨Z548,(R u85 Z1482 85),(R u128 Z2473 128),Z3823⟩,⟨(R u79 Z773 79),(R Z1630 u64 64),Z2799,Z3946⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4068 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1036 u92 92),(R u37 Z1960 37),Z3328⟩,⟨(R u65 Z449 65),(R Z1230 u120 120),(R (R Z2275 u100 100) u106 106),Z3617⟩,⟨(R (R Z590 u28 28) u44 44),Z1516,(R Z2591 u122 122),Z3874⟩,⟨(R u79 Z805 79),Z1712,(R (R u56 Z2881 56) u64 64),Z3986⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4088,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1076,(R u56 (R u36 Z2023 36) 56),Z3415⟩,⟨Z478,(R (R Z1310 u28 28) u58 58),Z2375,Z3707⟩,⟨(R u79 Z647 79),Z1544,(R Z2641 u123 123),Z3905⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1774 36),(R u121 Z2944 121),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4031 u20 20) u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,Z927,(R (R u36 Z1843 36) u44 44),(R Z3209 u122 122)⟩,⟨⟨(R Z296 u69 69),Z4126,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1130 21),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3501⟩,⟨Z528,(R (R Z1389 u92 92) u123 123),(R u127 (R u79 Z2427 79) 127),Z3764⟩,⟨Z718,(R u127 Z1592 127),(R u101 (R u85 Z2745 85) 101),Z3931⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4051,(R u65 Z64 65),(R u65 Z64 65)⟩,Z970,(R u101 Z1932 101),(R u128 Z3303 128)⟩,⟨⟨Z403,Z4148,Z403,Z403⟩,(R u85 Z1171 85),(R Z2217 u123 123),Z3574⟩,⟨(R u79 Z555 79),Z1496,Z2488,Z3828⟩,⟨Z777,(R u128 Z1641 128),(R u56 Z2812 56),Z3952⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4072,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1041 u92 92),(R u101 Z1986 101),Z3337⟩,⟨Z460,(R u57 Z1242 57),(R u37 Z2291 37),Z3635⟩,⟨Z600,Z1525,Z2613,Z3878⟩,⟨(R u79 Z809 79),(R u36 Z1727 36),(R u57 Z2923 57),Z3990⟩⟩,⟨⟨⟨Z173,Z4093,Z173,Z173⟩,(R u21 Z1081 21),(R u56 (R u36 Z2030 36) 56),Z3424⟩,⟨Z484,(R (R Z1314 u28 28) u58 58),Z2382,Z3713⟩,⟨(R u79 Z656 79),Z1549,Z2647,Z3910⟩,⟨(R u85 (R u65 Z862 65) 85),Z1808,Z3105,(R Z4011 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4036,(R u65 Z27 65),(R u65 Z27 65)⟩,Z931,(R u101 Z1890 101),(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨Z333,Z4131,Z333,Z333⟩,(R u21 Z1142 21),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3519⟩,⟨(R u79 Z539 79),(R Z1393 u123 123),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3780⟩,⟨Z722,(R u127 (R u79 Z1598 79) 127),(R u56 Z2765 56),Z3935⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4056,(R u65 Z69 65),(R u65 Z69 65)⟩,Z982,(R u101 Z1936 101),Z3318⟩,⟨⟨(R u1 Z408 1),(R Z4156 u60 60),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u56 Z1202 56),(R Z2222 u123 123),Z3579⟩,⟨Z562,Z1504,Z2541,Z3832⟩,⟨Z791,(R u37 (R u1 Z1666 1) 37),(R u127 Z2850 127),Z3956⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4077,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1061 85),(R u101 Z1997 101),Z3352⟩,⟨Z469,(R u121 Z1268 121),(R u101 Z2317 101),Z3656⟩,⟨Z613,Z1533,(R Z2619 u59 59),Z3896⟩,⟨Z814,Z1737,(R u57 Z2927 57),Z3997⟩⟩,⟨⟨⟨Z181,Z4099,Z181,Z181⟩,(R u85 Z1103 85),(R (R Z2058 u100 100) u120 120),Z3434⟩,⟨Z496,(R (R Z1338 u92 92) u122 122),(R (R Z2408 u15 15) u63 63),Z3721⟩,⟨(R Z694 u46 46),Z1554,(R u56 (R u36 Z2659 36) 56),Z3916⟩,⟨Z883,(R Z1813 u100 100),(R u121 Z3137 121),(R Z4017 u20 20)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4041,Z35,Z35⟩,Z953,(R u101 Z1895 101),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨(R u79 Z344 79),Z4136,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1157 85),(R (R Z2193 u44 44) u59 59),Z3525⟩,⟨(R u79 Z544 79),(R u21 Z1461 21),(R (R Z2460 u44 44) u64 64),Z3786⟩,⟨(R u79 Z762 79),Z1609,Z2773,Z3942⟩⟩,⟨⟨⟨Z88,(R Z4062 u60 60),Z88,Z88⟩,Z1018,(R u101 Z1940 101),Z3323⟩,⟨⟨(R u65 Z434 65),(R Z4165 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1219,Z2268,Z3613⟩,⟨(R Z586 u28 28),Z1512,(R Z2565 u58 58),Z3861⟩,⟨Z795,(R u101 (R u65 Z1692 65) 101),(R u56 Z2871 56),(R Z3982 u20 20)⟩⟩,⟨⟨⟨Z141,Z4084,Z141,Z141⟩,(R u85 Z1068 85),(R u36 Z2016 36),Z3385⟩,⟨Z473,(R u121 Z1280 121),Z2359,Z3663⟩,⟨(R Z617 u92 92),Z1539,Z2630,Z3901⟩,⟨Z818,Z1765,(R u121 Z2940 121),Z4001⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4116 u106 106),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1107 85),(R u57 Z2070 57),Z3445⟩,⟨(R Z507 u106 106),Z1358,(R u79 Z2415 79),Z3755⟩,⟨Z698,Z1580,Z2688,(R Z3922 u20 20)⟩,⟨(R Z906 u20 20),(R u36 Z1822 36),Z3158,(R Z4021 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4027 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z924,(R (R u36 Z1839 36) u44 44),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z290,(R Z4122 u106 106),Z290,Z290⟩,(R u85 Z1112 85),(R u121 Z2106 121),Z3491⟩,⟨Z520,(R Z1367 u59 59),(R u127 (R u79 Z2424 79) 127),Z3761⟩,⟨Z707,(R u127 Z1588 127),(R u37 (R u21 Z2720 21) 37),Z3927⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4047 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,Z967,(R u37 Z1908 37),(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨Z400,Z4143,Z400,Z400⟩,(R u85 Z1168 85),Z2201,Z3569⟩,⟨(R u79 Z550 79),(R u85 Z1487 85),(R u128 Z2478 128),Z3825⟩,⟨(R u79 Z774 79),(R (R Z1631 u28 28) u64 64),(R Z2800 u120 120),Z3947⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4069,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1037 u92 92),(R u37 Z1969 37),Z3331⟩,⟨(R u65 Z450 65),(R Z1232 u120 120),Z2276,Z3618⟩,⟨(R (R Z591 u28 28) u44 44),Z1518,(R Z2592 u122 122),Z3875⟩,⟨(R u79 Z806 79),(R u36 Z1723 36),(R (R u56 Z2883 56) u64 64),Z3987⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4089,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1077 21),(R u56 Z2025 56),Z3417⟩,⟨Z479,(R (R Z1311 u28 28) u58 58),(R Z2376 u106 106),Z3708⟩,⟨(R u79 Z648 79),Z1545,(R Z2642 u123 123),(R Z3907 u106 106)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1775 36),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4032 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,Z928,(R (R u36 Z1844 36) u44 44),(R u128 (R u127 Z3239 127) 128)⟩,⟨⟨(R Z298 u69 69),Z4127,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1131 21),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3505⟩,⟨Z532,(R (R Z1390 u92 92) u123 123),(R u127 (R u79 Z2428 79) 127),Z3775⟩,⟨Z719,(R u127 (R u79 Z1595 79) 127),(R u101 (R u85 Z2746 85) 101),Z3932⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4052,(R u65 Z65 65),(R u65 Z65 65)⟩,Z971,(R u101 Z1933 101),(R u128 Z3309 128)⟩,⟨⟨Z404,Z4149,Z404,Z404⟩,Z1182,(R Z2219 u123 123),Z3575⟩,⟨(R u79 Z556 79),Z1500,(R u57 Z2490 57),Z3829⟩,⟨Z788,(R u128 Z1648 128),(R u56 Z2813 56),Z3953⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4073,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1050 21),(R u101 Z1988 101),Z3339⟩,⟨Z462,(R u57 Z1248 57),(R u37 Z2296 37),Z3652⟩,⟨Z604,Z1527,(R Z2615 u59 59),Z3879⟩,⟨(R u79 Z810 79),(R u36 Z1728 36),(R u57 Z2924 57),Z3991⟩⟩,⟨⟨⟨Z175,Z4094,Z175,Z175⟩,(R u21 Z1083 21),(R u56 Z2031 56),Z3427⟩,⟨Z486,Z1331,Z2383,Z3715⟩,⟨(R u79 Z657 79),Z1550,(R u56 Z2648 56),Z3911⟩,⟨(R u85 (R u65 Z868 65) 85),Z1809,(R u57 Z3111 57),(R Z4012 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4037,(R u65 Z31 65),(R u65 Z31 65)⟩,Z932,(R u101 Z1891 101),(R u128 (R u127 Z3247 127) 128)⟩,⟨⟨(R u79 Z334 79),Z4133,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1144 21),Z2170,Z3521⟩,⟨Z541,Z1447,(R (R Z2457 u44 44) u46 46),Z3782⟩,⟨Z723,(R u127 (R u79 Z1599 79) 127),(R u56 Z2767 56),(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4057,(R u65 Z70 65),(R u65 Z70 65)⟩,Z983,(R u101 Z1937 101),Z3319⟩,⟨⟨(R u1 Z417 1),(R Z4157 u60 60),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1213,Z2255,Z3601⟩,⟨Z565,Z1507,Z2548,Z3833⟩,⟨Z792,(R u37 (R u1 Z1672 1) 37),(R u127 Z2852 127),(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4081 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1062 85),(R u101 Z2000 101),Z3353⟩,⟨Z470,(R u121 Z1271 121),(R u101 Z2320 101),Z3658⟩,⟨(R Z614 u92 92),Z1536,(R Z2620 u59 59),Z3898⟩,⟨Z815,Z1757,(R u57 Z2928 57),Z3998⟩⟩,⟨⟨⟨Z184,Z4100,Z184,Z184⟩,(R u85 Z1104 85),(R (R Z2060 u100 100) u120 120),Z3436⟩,⟨Z497,(R Z1339 u122 122),(R u79 Z2412 79),Z3722⟩,⟨(R Z695 u46 46),Z1558,Z2675,Z3918⟩,⟨Z901,(R Z1814 u100 100),(R u121 Z3138 121),(R Z4018 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4042,(R u1 Z36 1),(R u1 Z36 1)⟩,Z954,(R u101 Z1896 101),(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨(R u79 Z346 79),(R Z4138 u60 60),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1158 85),(R (R Z2194 u44 44) u59 59),Z3563⟩,⟨(R u79 Z545 79),(R u21 Z1467 21),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3789⟩,⟨(R u79 Z764 79),Z1614,Z2796,(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4063,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1019,(R u101 Z1941 101),Z3325⟩,⟨(R u65 Z437 65),Z1220,(R (R Z2270 u100 100) u106 106),Z3614⟩,⟨(R Z587 u44 44),Z1513,(R Z2567 u58 58),Z3866⟩,⟨Z796,(R u101 (R u65 Z1698 65) 101),(R u56 Z2872 56),Z3983⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4085,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1069 85),(R u56 (R u36 Z2017 36) 56),Z3395⟩,⟨Z474,Z1282,Z2365,Z3665⟩,⟨Z618,Z1540,Z2632,Z3902⟩,⟨Z820,(R u36 Z1770 36),(R u121 Z2941 121),Z4002⟩⟩,⟨⟨⟨Z284,(R Z4117 u106 106),Z284,Z284⟩,(R u85 Z1108 85),(R u57 Z2074 57),Z3446⟩,⟨(R Z510 u106 106),(R (R Z1363 u28 28) u59 59),(R u79 Z2417 79),Z3756⟩,⟨Z702,(R u127 Z1583 127),(R (R Z2694 u100 100) u120 120),Z3923⟩,⟨Z920,(R u36 Z1825 36),(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R Z4023 u20 20) u106 106)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
