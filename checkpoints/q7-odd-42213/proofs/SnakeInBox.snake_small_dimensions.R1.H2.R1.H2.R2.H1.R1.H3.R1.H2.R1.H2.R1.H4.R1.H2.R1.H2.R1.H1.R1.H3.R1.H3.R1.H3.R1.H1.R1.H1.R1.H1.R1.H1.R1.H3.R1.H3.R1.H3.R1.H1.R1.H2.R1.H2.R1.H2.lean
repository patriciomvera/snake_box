import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2722098 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139650862661696) (lf 57349) (lf 57349)) (lf 1044931881915957384) (lf 6376005711) (lf 1728691)) (node (lf 9887797121270329483268) (lf 106114751783057) (lf 52232641470487) (lf 3227907)) (node (lf 47832446984211) (lf 12685107381) (lf 6376103969) (lf 3162467)) (node (lf 4362346513) (lf 117111747289221) (lf 136355080093864) (lf 14228414548))) (node (node (node (lf 1089541) (lf 17046683715) (lf 1089541) (lf 1089541)) (lf 1925307) (lf 1712209) (lf 2056315)) (node (lf 7674638247921714299016) (lf 12550824083) (lf 136903762043093) (lf 3178789)) (node (lf 18143619751945) (lf 12953575611) (lf 486445941139456068) (lf 3277179)) (node (lf 811043) (lf 127008023044231) (lf 13429734148749316948012) (lf 17046986878))) (node (node (node (lf 13221798021) (lf 139652339056726) (lf 13221798021) (lf 13221798021)) (lf 15906218149) (lf 6107603027) (lf 15906611389)) (node (lf 1677893651) (lf 103366241058964) (lf 14832853147) (lf 3211569)) (node (lf 1269787) (lf 106115691421857) (lf 495453140528414758) (lf 136349106503696)) (node (lf 125905424130181) (lf 745549) (lf 110621361578709332567638062) (lf 105565196386356))) (node (node (node (lf 7305658333200028598407) (lf 17046683755) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819243183) (lf 46734747664404) (lf 141304358985967)) (node (lf 99516071190675) (lf 12685107379) (lf 6376087639) (lf 3293511)) (node (lf 414364152811913228) (lf 1614019) (lf 62129454243941) (lf 10201464856)) (node (lf 1035923583082487970) (lf 7315529805) (lf 1007715) (lf 15301640246)))) (node (node (node (node (lf 286739) (lf 14362894422) (lf 286739) (lf 286739)) (lf 876589) (lf 5302181903) (lf 16712130775)) (node (lf 9731956871) (lf 106114751733905) (lf 47834259308566) (lf 3326211)) (node (lf 10256777044238822162438) (lf 12685058221) (lf 51683221176352) (lf 3178861)) (node (lf 2214797329) (lf 1630279) (lf 909419) (lf 15302156388))) (node (node (node (lf 4630585349) (lf 126458065109076) (lf 4630585349) (lf 4630585349)) (lf 4094042157) (lf 663629) (lf 2089211)) (node (lf 1204243) (lf 32988906012708) (lf 136354006221012) (lf 3326245)) (node (lf 17593863946248) (lf 17114341567) (lf 130307766132933) (lf 10939924496)) (node (lf 1859747) (lf 5436399685) (lf 15906480301) (lf 1376323))) (node (node (node (lf 4764803079) (lf 15301738596) (lf 4764803079) (lf 4764803079)) (lf 8707709976289488437388) (lf 6107586579) (lf 137454792966332)) (node (lf 5704425491) (lf 34088551858214) (lf 1810525) (lf 3309875)) (node (lf 14698373275) (lf 141300197630113) (lf 131407277777063) (lf 11275534360)) (node (lf 8412490009117514285188) (lf 1679555) (lf 131407143362735) (lf 117659824472116))) (node (node (node (lf 13745036271621) (lf 139654620758136) (lf 13745036271621) (lf 13745036271621)) (lf 16040583343) (lf 117112149942421) (lf 9445881521099733975230)) (node (lf 117108257235077) (lf 9224227824150620029082) (lf 8523604047) (lf 3244363)) (node (lf 14966595727) (lf 1613893) (lf 7584161895) (lf 1376419)) (node (lf 92919941079177) (lf 7315628109) (lf 811059) (lf 917558)))) (node (node (node (node (lf 1335429) (lf 15436636262) (lf 1335429) (lf 1335429)) (lf 1433773) (lf 14027448519) (lf 2039929)) (node (lf 11745222791) (lf 3691421747) (lf 135804250415303) (lf 3178765)) (node (lf 14429659287) (lf 69823350956091) (lf 6913040483) (lf 3211631)) (node (lf 12953329817) (lf 6912925767) (lf 1958123) (lf 1925155))) (node (node (node (lf 9463472261) (lf 136353669906516) (lf 9463472261) (lf 9463472261)) (lf 7315234853) (lf 663569) (lf 17114816699)) (node (lf 3025491222364862709779) (lf 32988905898004) (lf 1794139) (lf 3326247)) (node (lf 119307817394325) (lf 1581121) (lf 1062977070778040484) (lf 105562780467216)) (node (lf 55528357404677) (lf 5436399625) (lf 62129856897103) (lf 15302197348))) (node (node (node (lf 10134560903) (lf 15772467302) (lf 10134560903) (lf 10134560903)) (lf 7449485359) (lf 14295916691) (lf 69827243663423)) (node (lf 5704458261) (lf 1531963) (lf 6241820749) (lf 3309887)) (node (lf 4093911061) (lf 9445602264933595480224) (lf 131407143297191) (lf 10201096216)) (node (lf 56628540137479) (lf 1794255) (lf 1144045712696787118) (lf 15772057652))) (node (node (lf 9739988966106397196292) (lf 62126769446959) (lf 121510330671253) (lf 17249067257)) (node (lf 954846693886673028) (lf 4094124085) (lf 140202699612375) (lf 3162451)) (node (lf 999887088542466190) (lf 5704818693) (lf 8121032805) (lf 1335350)) (node (lf 97318121808009) (lf 14027432077) (lf 2023651) (lf 116561118134336)))) (node (node (node (node (lf 1597575) (lf 917571) (lf 1597575) (lf 1597575)) (lf 1433763) (lf 13893165199) (lf 140754200477928)) (node (lf 26940249612297) (lf 3691405331) (lf 9076798002144061571222) (lf 3277079)) (node (lf 1253401) (lf 69823216705591) (lf 1876069) (lf 3342703)) (node (lf 1335331) (lf 56630687883271) (lf 62129722662989) (lf 1335408))) (node (node (node (lf 11074117765) (lf 14362173526) (lf 11074117765) (lf 11074117765)) (lf 12685025453) (lf 14027440272) (lf 16846266557)) (node (lf 12013723795) (lf 103366241173668) (lf 6376087635) (lf 3260715)) (node (lf 972865490711134356) (lf 35738289143840) (lf 1892455) (lf 125353990062096)) (node (lf 99517413531813) (lf 57179302821896) (lf 69826438291535) (lf 1376368))) (node (node (node (lf 13355835527) (lf 917611) (lf 13355835527) (lf 13355835527)) (lf 4228243471) (lf 1744981) (lf 69827176546366)) (node (lf 3556941829) (lf 4228341787) (lf 14832853205) (lf 3293509)) (node (lf 6241624085) (lf 565315) (lf 9076843046387410583718) (lf 125354526933016)) (node (lf 127005338443943) (lf 1053962173398220994) (lf 508967238281003088) (lf 12885426230))) (node (node (lf 84122371432581) (lf 11215908654132681342992) (lf 990909030104334484) (lf 141304291852480)) (node (lf 47830433718291) (lf 4094074925) (lf 14967038159) (lf 3244383)) (node (lf 1318945) (lf 55530505150469) (lf 136904835915945) (lf 1597475)) (node (lf 792726454291169416) (lf 15906611405) (lf 2056403) (lf 12885778496))))) (node (node (node (node (node (lf 155653) (lf 14227767363) (lf 155653) (lf 155653)) (lf 1044931881915941000) (lf 7449747535) (lf 1126035161941164210)) (node (lf 95117487743109) (lf 106114751766697) (lf 52232641372183) (lf 3252619)) (node (lf 47832446984199) (lf 106115557138605) (lf 6376005665) (lf 3195235)) (node (lf 270353) (lf 125908377182341) (lf 136355080077480) (lf 14362001443))) (node (node (node (lf 872488965) (lf 17047249022) (lf 872488965) (lf 872488965)) (lf 1053944579064430754) (lf 663631) (lf 8523833435)) (node (lf 7674638256168252850316) (lf 837768498751226002) (lf 119311441764505) (lf 3195173)) (node (lf 144128933447761928) (lf 140200686117051) (lf 486445941139456036) (lf 3342715)) (node (lf 1351843) (lf 1035945575865442498) (lf 13429720636300764741676) (lf 12080971828))) (node (node (node (lf 1105927) (lf 126459138850916) (lf 1105927) (lf 1105927)) (lf 12684992653) (lf 5704933395) (lf 140754267504860)) (node (lf 29138736029715) (lf 34638307680279) (lf 14967070931) (lf 3244337)) (node (lf 1270064576834265106) (lf 141300197744817) (lf 468430992672604198) (lf 139647641436176)) (node (lf 125906229502117) (lf 745551) (lf 110621361574202983892762670) (lf 12080144436))) (node (node (node (lf 1122313) (lf 17047576702) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 50583239688212) (lf 141304358953199)) (node (lf 117108257235091) (lf 12819325107) (lf 8523604059) (lf 3342663)) (node (lf 10805797007) (lf 1630403) (lf 66527500755045) (lf 136349643374616)) (node (lf 8486285992611741450374) (lf 6241755205) (lf 1007699) (lf 15435874358)))) (node (node (node (node (lf 9518817198302440767492) (lf 15301640259) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483375) (lf 7449862223) (lf 17114783975)) (node (lf 11745239183) (lf 864788446912544936) (lf 51682885550102) (lf 3350935)) (node (lf 10268893331) (lf 864795044787683500) (lf 6308888608) (lf 3244397)) (node (lf 4362346521) (lf 5839118407) (lf 876643) (lf 15435874339))) (node (node (node (lf 2483200005) (lf 14227955796) (lf 2483200005) (lf 2483200005)) (lf 3288702989) (lf 7583965261) (lf 2056411)) (node (lf 1543675923) (lf 32988906012692) (lf 119311374647448) (lf 3211559)) (node (lf 17593863929864) (lf 17114325179) (lf 130307766132901) (lf 11275468816)) (node (lf 1351717) (lf 7047012421) (lf 1067481769849749676) (lf 1597608))) (node (node (node (lf 2617434119) (lf 136354743648356) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 102157552558725185994768402) (lf 140753327849660)) (node (lf 46732801122323) (lf 34088551858198) (lf 6241869909) (lf 3277117)) (node (lf 119859250946194) (lf 869299194305052832) (lf 128108608413863) (lf 98966247473176)) (node (lf 8412526040113556504708) (lf 1794253) (lf 140203773255855) (lf 125356405981236))) (node (node (lf 1140924421) (lf 16040452239) (lf 121510599237829) (lf 9445881521099197104318)) (node (lf 117110136316053) (lf 1548349) (lf 69825364451415) (lf 3260747)) (node (lf 14966841505) (lf 5704884293) (lf 8121032807) (lf 12080021539)) (node (lf 128104447402149) (lf 3984911095072614285324) (lf 679987) (lf 16643981366)))) (node (node (node (node (lf 1597573) (lf 1925187) (lf 1597573) (lf 1597573)) (lf 1417379) (lf 14966989007) (lf 141303956299993)) (node (lf 13892706439) (lf 3959857203) (lf 135804653068487) (lf 3244301)) (node (lf 118207768879239) (lf 35738356211759) (lf 106993846205060452603936802) (lf 3244399)) (node (lf 12953329809) (lf 5839052807) (lf 1925347) (lf 1335403))) (node (node (node (lf 10000343173) (lf 139652204838996) (lf 10000343173) (lf 10000343173)) (lf 7315365933) (lf 7583965201) (lf 17249034477)) (node (lf 10134659219) (lf 103915996995733) (lf 6376104027) (lf 3162411)) (node (lf 119307280490633) (lf 35738356260913) (lf 1044961022799544484) (lf 13087408144)) (node (lf 55528894275589) (lf 7047012361) (lf 62129856897071) (lf 15436415078))) (node (node (node (lf 11208302727) (lf 15435956326) (lf 11208302727) (lf 11208302727)) (lf 4228243495) (lf 14698602707) (lf 69827243532351)) (node (lf 29138736029701) (lf 4228358203) (lf 761941) (lf 3350935)) (node (lf 6241394709) (lf 1153027620231053472) (lf 9076870068535266394310) (lf 13087473688)) (node (lf 10846928735012479320070) (lf 1925327) (lf 62129856946257) (lf 12080513076))) (node (node (lf 84122371432583) (lf 35737416605713) (lf 990910679573217476) (lf 17249067201)) (node (lf 954862087049461892) (lf 35738221977645) (lf 14967070935) (lf 3277139)) (node (lf 999903581619568790) (lf 6778560517) (lf 8121098345) (lf 12885426211)) (node (lf 128104984289445) (lf 14832738501) (lf 2023635) (lf 117660629778496)))) (node (node (node (node (lf 1335443) (lf 1597552) (lf 1335443) (lf 1335443)) (lf 1532079) (lf 16040845519) (lf 140754200477912)) (node (lf 97316511015049) (lf 92484965266054652776169490) (lf 9076770979996205891734) (lf 3326231)) (node (lf 18143619768341) (lf 69823216672815) (lf 59930162520101) (lf 3252619)) (node (lf 303139) (lf 98531217821735768159698950) (lf 62129722662957) (lf 16643981347))) (node (node (node (lf 13221601413) (lf 15772336214) (lf 13221601413) (lf 13221601413)) (lf 11879686285) (lf 14027423888) (lf 17248919773)) (node (lf 12013756563) (lf 103366241173652) (lf 8255168603) (lf 3309867)) (node (lf 972861642219094152) (lf 35738289045536) (lf 56631493189671) (lf 126453501706256)) (node (lf 125905692598437) (lf 57179973926920) (lf 69826438291503) (lf 16644374648))) (node (node (node (lf 11208417415) (lf 1925232) (lf 11208417415) (lf 11208417415)) (lf 7449600047) (lf 51132995510293) (lf 69827176415294)) (node (lf 5704425477) (lf 8254906427) (lf 14832804045) (lf 3162439)) (node (lf 270233571573268492) (lf 581699) (lf 9076870068535266164902) (lf 126454038577176)) (node (lf 127004935774343) (lf 1679437) (lf 508967238281003056) (lf 1597494))) (node (node (lf 92918464454789) (lf 11216124826914795126800) (lf 990910679573102740) (lf 3162371)) (node (lf 30238247673863) (lf 11658630518499585720364) (lf 17114587351) (lf 3277151)) (node (lf 2214797329) (lf 55531042021381) (lf 136904835899561) (lf 1335363)) (node (lf 1044931881915957412) (lf 15906480269) (lf 2056371) (lf 15772155968))))) (node (node (node (node (node (lf 155655) (lf 14228676692) (lf 155655) (lf 155655)) (lf 385069) (lf 6375989319) (lf 17114800375)) (node (lf 112711552868493) (lf 97318390276241) (lf 51682885648454) (lf 3260675)) (node (lf 10256632912558071889926) (lf 12953559221) (lf 6308986960) (lf 3228003)) (node (lf 532513) (lf 954875284410613892) (lf 1925227) (lf 14362632278))) (node (node (node (lf 1409359877) (lf 117661971955796) (lf 1409359877) (lf 1409359877)) (lf 1417261) (lf 7583965263) (lf 8523833403)) (node (lf 7674638256168252850312) (lf 1482805) (lf 136903762043033) (lf 3227941)) (node (lf 17593863946260) (lf 12953575599) (lf 468429893160960036) (lf 83572547584016)) (node (lf 1368227) (lf 963883583311200390) (lf 15906676941) (lf 1376310))) (node (node (node (lf 1543577607) (lf 15301697636) (lf 1543577607) (lf 1543577607)) (lf 15906349229) (lf 6107619411) (lf 140754267504828)) (node (lf 46730922074131) (lf 30239992635415) (lf 14967070875) (lf 3309873)) (node (lf 12550627475) (lf 106115557105825) (lf 495453140528185382) (lf 10200834072)) (node (lf 125906229436549) (lf 12175328519692063703106) (lf 140203773452495) (lf 13087703092))) (node (node (node (lf 1140924423) (lf 16643981424) (lf 1140924423) (lf 1140924423)) (lf 12819226791) (lf 121510599237843) (lf 9445881521099734106334)) (node (lf 117110136283283) (lf 12819325083) (lf 6376054863) (lf 3162443)) (node (lf 10805764239) (lf 1728707) (lf 7047274597) (lf 139648178307096)) (node (lf 1035923583015338118) (lf 7315497029) (lf 1007667) (lf 876598)))) (node (node (node (node (lf 1106053) (lf 15302418532) (lf 1106053) (lf 1106053)) (lf 876591) (lf 7449731087) (lf 17114783959)) (node (lf 13892722831) (lf 864788446912544912) (lf 119311441748167) (lf 3211529)) (node (lf 118207768879251) (lf 1564735) (lf 6174670880) (lf 3309933)) (node (lf 4362346513) (lf 6912860231) (lf 1007723) (lf 15436374118))) (node (node (node (lf 4630683653) (lf 15772319828) (lf 4630683653) (lf 4630683653)) (lf 7315267629) (lf 7583965261) (lf 2056379)) (node (lf 1812127763) (lf 29140413874196) (lf 136354006220952) (lf 3227943)) (node (lf 88520954929301) (lf 17114325167) (lf 128108474179749) (lf 98965710602256)) (node (lf 29140078338053) (lf 4765294601) (lf 1957999) (lf 14228455508))) (node (node (node (lf 4764917767) (lf 139653278580836) (lf 4764917767) (lf 4764917767)) (lf 3288719399) (lf 14430150867) (lf 2089087)) (node (lf 1677893637) (lf 30239925518358) (lf 761947) (lf 3211583)) (node (lf 2214813717) (lf 1153027620231151792) (lf 131407143526599) (lf 10200989720)) (node (lf 1368103) (lf 1925325) (lf 1144045712696983726) (lf 126455917625396))) (node (node (lf 1677795333) (lf 8781505959783715618958) (lf 121510599237781) (lf 9445881518900173848766)) (node (lf 117110136283269) (lf 35738222026805) (lf 69825364418639) (lf 3293515)) (node (lf 12819030159) (lf 6778626117) (lf 66528037642341) (lf 12080930868)) (node (lf 97318121824393) (lf 14027432133) (lf 67076786634802) (lf 17046683702)))) (node (node (node (node (lf 1204359) (lf 1597547) (lf 1204359) (lf 1204359)) (lf 1532077) (lf 14966972615) (lf 141303956185305)) (node (lf 927837190414786694) (lf 3557187603) (lf 9076798002144061571270) (lf 3211543)) (node (lf 14429642899) (lf 69823350956087) (lf 15504023779) (lf 3260783)) (node (lf 106113677861009) (lf 6912794631) (lf 2056427) (lf 1925283))) (node (node (node (lf 11074084997) (lf 125358687682646) (lf 11074084997) (lf 11074084997)) (lf 7315234829) (lf 7583965201) (lf 17249034461)) (node (lf 10403094675) (lf 99517816152213) (lf 6241869907) (lf 3195179)) (node (lf 720660063086346376) (lf 35738356260897) (lf 1062975421309026468) (lf 116557896908816)) (node (lf 10773132750418740527108) (lf 5436383241) (lf 69826572574799) (lf 1376363))) (node (node (node (lf 13355786375) (lf 136354877866086) (lf 13355786375) (lf 13355786375)) (lf 3154436111) (lf 14430134419) (lf 69826438225983)) (node (lf 46730922074117) (lf 4094124083) (lf 761933) (lf 3178821)) (node (lf 4093911053) (lf 1153027620096835744) (lf 9076870068535266394278) (lf 116558433779736)) (node (lf 10847144907794593103878) (lf 1794243) (lf 62129856716849) (lf 136351522422836))) (node (node (lf 92918464454791) (lf 62126769446957) (lf 990910679573217428) (lf 141304358969537)) (node (lf 1237015) (lf 4362575925) (lf 17114587355) (lf 3342675)) (node (lf 999903581619536014) (lf 55531042086981) (lf 136904835916005) (lf 12886237248)) (node (lf 128104447385737) (lf 15906480325) (lf 2023603) (lf 125357211287616)))) (node (node (node (node (lf 1597587) (lf 16643981379) (lf 1597587) (lf 1597587)) (lf 1925295) (lf 16040714383) (lf 136905708339416)) (node (lf 6493974569610265067656) (lf 12550840499) (lf 9076798002144061472918) (lf 3244315)) (node (lf 13745439023113) (lf 11732417495893935570990) (lf 55531981545509) (lf 3187075)) (node (lf 319523) (lf 127008023109831) (lf 62129722466349) (lf 16644333688))) (node (node (node (lf 11074183301) (lf 14362214486) (lf 11074183301) (lf 11074183301)) (lf 15906250925) (lf 1728595) (lf 17248919741)) (node (lf 7748434236364146507923) (lf 99517749035156) (lf 4501428942933745877018) (lf 3326251)) (node (lf 972865490711134344) (lf 35738154827808) (lf 61029808136231) (lf 15771762704)) (node (lf 99517145063557) (lf 57179973910536) (lf 69826438094895) (lf 17047027838))) (node (node (node (lf 13355901063) (lf 16643981419) (lf 13355901063) (lf 13355901063)) (lf 4058562945784431820814) (lf 50583239802948) (lf 69826371108926)) (node (lf 5704687637) (lf 4501284810151336230938) (lf 121510666338508) (lf 3211591)) (node (lf 414348759649124364) (lf 680003) (lf 9076870067985174806694) (lf 10201423896)) (node (lf 127005338427527) (lf 5436448837) (lf 508967238012370992) (lf 14227767350))) (node (node (lf 92919001325701) (lf 106114751783081) (lf 1761367) (lf 3187075)) (node (lf 47830433718279) (lf 106115557187765) (lf 17114587343) (lf 3293535)) (node (lf 4362346521) (lf 97926681115943859833552900) (lf 136355080093924) (lf 1597603)) (node (lf 8560081976655523119240) (lf 1695823) (lf 1859795) (lf 12885819456))))) (node (node (node (node (node (lf 286727) (lf 14362001475) (lf 286727) (lf 286727)) (lf 483373) (lf 7449731143) (lf 16712130791)) (node (lf 112161729912964) (lf 106114751766673) (lf 51682885648406) (lf 3293443)) (node (lf 10256777027746147745798) (lf 12953559213) (lf 6308986912) (lf 3342691)) (node (lf 35736342700049) (lf 1026932878448541828) (lf 893035) (lf 15301640227))) (node (node (node (lf 2483101701) (lf 125358553464916) (lf 2483101701) (lf 2483101701)) (lf 3288703013) (lf 7583965263) (lf 13946306040904549089338)) (node (lf 7674638256168252833928) (lf 33538661720085) (lf 136903762026649) (lf 3309861)) (node (lf 13745371906056) (lf 140200686117039) (lf 486445941139210276) (lf 9663963152)) (node (lf 1466531) (lf 1035941177349128326) (lf 15906676909) (lf 12886278208))) (node (node (node (lf 2617319431) (lf 15772450916) (lf 2617319431) (lf 2617319431)) (lf 15906218125) (lf 5839151123) (lf 140754267373756)) (node (lf 3556941843) (lf 34638307581975) (lf 9224371956933029675162) (lf 3326257)) (node (lf 14698111123) (lf 141300197728433) (lf 131407277777095) (lf 10939990040)) (node (lf 6641602578041397330052) (lf 1695949) (lf 140203773452463) (lf 116560312827956))) (node (node (node (lf 1677795335) (lf 17046683760) (lf 1677795335) (lf 1677795335)) (lf 16040452263) (lf 119311307530437) (lf 9445881521099734106302)) (node (lf 99516071190661) (lf 12550824091) (lf 8523604055) (lf 3195211)) (node (lf 12819112087) (lf 1859779) (lf 66528037642343) (lf 1376291)) (node (lf 97318121824421) (lf 5167947789) (lf 811091) (lf 1925174)))) (node (node (node (node (lf 1204357) (lf 15435874371) (lf 1204357) (lf 1204357)) (lf 10994736881380318609442) (lf 4058707078566841466894) (lf 16577781975)) (node (lf 113811198713999) (lf 1466419) (lf 122610110881991) (lf 3227913)) (node (lf 10268893319) (lf 35738356244535) (lf 1859683) (lf 3342701)) (node (lf 10805780625) (lf 5302181895) (lf 1941739) (lf 876579))) (node (node (node (lf 4630814725) (lf 14227996756) (lf 4630814725) (lf 4630814725)) (lf 4094009381) (lf 925777) (lf 17114816731)) (node (lf 5570224147) (lf 270245118056103956) (lf 136354006204568) (lf 3309863)) (node (lf 88520954912905) (lf 1144019871287689390) (lf 1062977070778040516) (lf 9664118800)) (node (lf 55528894341157) (lf 7047094343) (lf 69826572574823) (lf 14362673238))) (node (node (node (lf 4765048839) (lf 15435915366) (lf 4765048839) (lf 4765048839)) (lf 4228259887) (lf 14698586323) (lf 69827243663455)) (node (lf 3556974613) (lf 34088551759894) (lf 6241869909) (lf 3277119)) (node (lf 4093911067) (lf 1153027620231151776) (lf 127008828350631) (lf 105563317338136)) (node (lf 56628540203047) (lf 1695939) (lf 1076488969238724782) (lf 12080472116))) (node (node (lf 1677860873) (lf 1450033) (lf 119311307415701) (lf 9408965512754617893054)) (node (lf 810731505810817156) (lf 4362575931) (lf 12913288357382577635406) (lf 3342667)) (node (lf 855771900466610318) (lf 6778691653) (lf 7584161893) (lf 442403)) (node (lf 128104984289447) (lf 15906513101) (lf 2056439) (lf 13087801408)))) (node (node (node (node (lf 1335431) (lf 1925315) (lf 1335431) (lf 1335431)) (lf 1925293) (lf 16040714439) (lf 1153058410315186392)) (node (lf 1187857) (lf 3959873587) (lf 8191327264458147414166) (lf 3227927)) (node (lf 14429642887) (lf 69823350956079) (lf 8634112179769926238370) (lf 3285391)) (node (lf 105563922038928) (lf 56630687948871) (lf 1941613) (lf 917539))) (node (node (node (lf 13221568645) (lf 126458199326806) (lf 13221568645) (lf 13221568645)) (lf 11879686309) (lf 14027440332) (lf 17249034429)) (node (lf 12013707411) (lf 103915996881045) (lf 8255152219) (lf 3244331)) (node (lf 7969714099905612644488) (lf 35738289143856) (lf 1062977070777794724) (lf 117657408552976)) (node (lf 10773348923200854310916) (lf 57179973926980) (lf 69826572574767) (lf 1925288))) (node (node (node (lf 11208351879) (lf 139653412798566) (lf 11208351879) (lf 11208351879)) (lf 7449468967) (lf 8043744303020015894674) (lf 69827176546398)) (node (lf 46732801155093) (lf 8254890043) (lf 6241820749) (lf 3227973)) (node (lf 6241624097) (lf 1597507) (lf 8781695141208057757862) (lf 117657945423896)) (node (lf 96218610196615) (lf 1925339) (lf 62129722499121) (lf 139650057355316))) (node (node (lf 92919001325703) (lf 62126769446929) (lf 972894631594852500) (lf 17249018049)) (node (lf 30238247673875) (lf 4362575917) (lf 140202699579599) (lf 3211615)) (node (lf 999903581216882830) (lf 46734412128261) (lf 128108608659625) (lf 548899)) (node (lf 128104984289417) (lf 13758931085) (lf 2056419) (lf 126456722931776)))) (node (node (node (node (lf 873787397950718084) (lf 16644595832) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532067) (lf 8781650092566125265038) (lf 140754200363224)) (node (lf 7674566190327676371080) (lf 12148170899) (lf 9076798001593970114710) (lf 3277083)) (node (lf 18143619768329) (lf 11732696719620923932718) (lf 59930162274341) (lf 3219847)) (node (lf 417827) (lf 118211393151111) (lf 13429734148749317144652) (lf 17046683683))) (node (node (node (lf 13221666949) (lf 136353804124246) (lf 13221666949) (lf 13221666949)) (lf 12684992677) (lf 5839167571) (lf 17248788669)) (node (lf 1220629) (lf 846776247694688404) (lf 14967087323) (lf 3178801)) (node (lf 972865490711117960) (lf 106115691421873) (lf 495453140528414790) (lf 9664593936)) (node (lf 125906229469349) (lf 647245) (lf 110620845065368920025317422) (lf 12080037940))) (node (node (node (lf 13356032135) (lf 16644923512) (lf 13356032135) (lf 13356032135)) (lf 11879702695) (lf 50583239802900) (lf 572024230268092478)) (node (lf 46732801122309) (lf 12819341499) (lf 1826911) (lf 3227975)) (node (lf 414364153214615564) (lf 811075) (lf 1908841) (lf 15771828248)) (node (lf 783718705347707014) (lf 6241787981) (lf 508966138500743216) (lf 14362001462))) (node (node (lf 92919001391241) (lf 97318524493969) (lf 52232641470535) (lf 3195139)) (node (lf 47832447000599) (lf 12953559227) (lf 1144036915530088654) (lf 3318163)) (node (lf 270361) (lf 125908377247941) (lf 128108541542568) (lf 14227767331)) (node (lf 1044928033423917192) (lf 5436465223) (lf 1859763) (lf 136352327729216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1212313c58d0c4d 0x159c3f4486b8722 0x35c092486d8fc6 0x21c621f848690df) (w 0xc8e19183270445 0xaaa439c5e30cb5 0x21de148887581ae 0x21e630684f70929)) (q (w 0x19ec33e86a1036d 0x17fc2aa487b8016 0x3fc092487d8bea 0x22062d7865890ff) (w 0xafc0df81b90b55 0x11a6300846907ea 0xb2a441c06f0251 0x17ac24348858bca))) (q (q (w 0x190c2fc8474910f 0x222e14882ca9113 0x117a446c6290c85 0x183424c488f887e) (w 0x7a449c1111123 0x7a44ac0e101ce 0x127244bc10b021e 0xaaa24bc4970be6)) (q (w 0x226617a849d819e 0x88a44dc6711119 0x4f244ec321064a 0x144429f489f8322) (w 0x228e44f87c09143 0x229631486730c8d 0x2002453c0eb08e9 0x1b9a454c6710cee)))) (q (q (q (w 0x18a432348ab8e3e 0x22be18288a4915b 0x185a458c43f0909 0x159c2ee48b38ce2) (w 0x21a433987fe916b 0xca43f648b79152 0x22ee2f385249173 0x121445ec5e30cad)) (q (w 0x230621f8460917f 0x88a461c6290c89 0x68c0dc81bf108e 0x231e18a865a918b) (w 0x412464c1db00c1 0x17d415d48cb8d2a 0x233e34a8106919b 0xab2468c2830445))) (q (q (w 0x95416448d38522 0x165c324425584b2 0x182442042598992 0x3ac3d148d58c0a) (w 0x3ac41848d78f5a 0x17ec32248d98faa 0x1f5c075883291b7 0x237e0df82b891bb)) (q (w 0x23863e980eb105d 0xf1435d86ff0dd9 0xa7c15d48e3841e 0x39400f48e581ca) (w 0x102420688be91cf 0x103618286468813 0x22fe0c8832906a5 0x1af6107868b0d79))))) (q (q (q (q (w 0xd32474c44d08e9 0x23ae18281b90646 0x88a476c5e90a49 0x9f414188ef8c5a) (w 0x224e27d889291e3 0x197234bc71b0d2d 0x1a2c34d48f38b5e 0x23d611b82228d37)) (q (w 0x207e3ce881f003d 0x11e247bc28f0559 0x186247cc2bf0c02 0x6940ff48fb8ce2) (w 0xc5419d48fd8346 0x2406311865a91ff 0x4d2481c62b098d 0x17ac23049058322))) (q (q (w 0x1aee35d820e920f 0x1972484c6050c35 0x6e4101490b8b5a 0x202444b490d8506) (w 0x225a487c1110f0a 0x239a44bc8050f02 0xc5416448e781da 0x1fc433a88329223)) (q (w 0x105426284fe9227 0x11d20b7c17502de 0xaaa262c6030c6a 0x22ac38849158bd6) (w 0xda41db4917878a 0x246e2f288c69233 0x247e273891d9222 0x152c490c6070c39)))) (q (q (q (w 0x249631486649247 0x1adc493c71b0d01 0x19dc3a749298016 0x24ae2a586070c32) (w 0x14cc31e846f0581 0x88a496c1bf0a62 0x18fc23c492f8612 0x24c615e82c10c02)) (q (w 0x24ce0e6891f0e99 0x24ba49ac4c908f1 0x24cc495492f8602 0x248e49184a10eae) (w 0xf1400589270dd1 0x24ae0e682cc924f 0x1d92499c2910551 0x181c30c89230ce2))) (q (q (w 0x139c24249238a96 0x24e61b7845c926f 0x61449dc4d30a19 0x1d3c4918755127b) (w 0x248e3b0842f0cee 0x14c249fc29d0445 0x18b430149418b4a 0xb224a2c2a11287)) (q (w 0xa4416449478bd2 0x252e2b783b69293 0x5d40b882e5065d 0x1a263458688929b) (w 0x118a345c29f0179 0x179c290494f817e 0xdbc1db495188ba 0x25561b4852e92a7)))))) (q (q (q (q (q (w 0x180a4abc3151291 0x37422f49598c56 0x12ac30b495b89a6 0x257e303861892bb) (w 0x248e49189618a96 0x19924b1c42f0a15 0xdbc3fa496589f6 0x25a61b183a492cf)) (q (w 0x62c4b5c42f0a19 0x25be250861692db 0x122a4b8c6310445 0x25d6273897381fe) (w 0xcf24bbc91f0f49 0x25cc3ec497984de 0x25ee4ab87dc92e7 0x142a4bec0f50251))) (q (q (w 0xdbc231497f886a 0x9bc0c588fe9303 0x26164c087e09307 0x1a0634186810015) (w 0x117a341c5e308bd 0x14324c3c2ad0bd6 0xdbc3e549898312 0x26361b787e09317)) (q (w 0x263e32c82510675 0x7a4c8c26f0675 0x7641114993853e 0x265e06b88d2932b) (w 0x83a4ccc0d708c5 0x259c23149299252 0x26764b587b89337 0x26224cfc42f0f71)))) (q (q (q (w 0x10c42864989885e 0x6ac1b485329343 0x26961b484629347 0xeda4d3c96b0fa5) (w 0x1adc10749a9885e 0x1ba637483c48d6f 0x10bc4d5c17f0a19 0x88a4d7c849135b)) (q (w 0x10bc4a949b185fa 0x6f44c949b38ade 0x252a4c9c2c10576 0x19c4426494b86de) (w 0x26de3388866936b 0x2fc06b89930fad 0x26dc1c489b29373 0x25124dac961136a))) (q (q (w 0x6ec00f822308aa 0x134c23149458382 0x18f41b489b91377 0x7644a285310a66) (w 0xd8c33888630f7a 0x152c02f81a50c0e 0x152c4af89b50a9e 0x26e6269896a936b)) (q (w 0x134c4dec0d108c5 0x270613b833a937f 0x1e9c4e1c18b1371 0x248c4b08677138b) (w 0x272611f82ba938f 0x88a4e3c9c70f71 0x250e0dc829f1286 0xc544a189490fa5))))) (q (q (q (q (w 0x6943fe885b0fd2 0x1f2a4e5c1d9039a 0x7344a587e112ae 0x27344a587f4939b) (w 0xe1429749cd885e 0x25164a283cd0b1e 0xa7c4a185950c05 0x7c4e58945139a)) (q (w 0x694303838906c6 0x11642a7854b00be 0x265c3e9494583b2 0x6f40e089cd0fd2) (w 0x187424689c7128a 0xe240d589610cee 0x248c4da854b0c0e 0x271e06b82ac928b))) (q (q (w 0x7343fe89570fd1 0x26d63e98923136a 0x180a4e5c6770c31 0xa14111862d053a) (w 0x18c03782030e7e 0x12340c580d10256 0x26d430e87fd10b6 0x2514491854f034a)) (q (w 0x181c2a589cb03b2 0xae431b8602928b 0x26d60bf89b88c6f 0x251205dc0bb0545) (w 0x248a4a2c923136a 0x181c4e58945138a 0x169c29849c58a96 0x25144e287b8939b)))) (q (q (q (w 0x27162f2865a928b 0x11724e7c06d0255 0x19ec00549d189a2 0x2fc15d467b8cfa) (w 0x274e269845e8cfb 0x141a4eac0ff0911 0x139c45849d789a6 0x276e07a848a93b3)) (q (w 0x11724b8c59512e1 0x64c1a549dd86d2 0x139c4b9892293bf 0x19dc4a287f31152) (w 0x247c3df49738712 0x2fc09249e18fae 0x21fc49b87ec93c7 0x62c1c4843f01a2))) (q (q (w 0x2796491867112e6 0x279e49180d113a5 0x279c2f589110fbd 0x19c44208973039a) (w 0x199a4b9c94513ca 0x25cc4ae49e58c52 0x152c3038459128a 0x257614882cc928b)) (q (w 0x18dc4a181bd003d 0x1eb40ec8911051e 0xd8c48f8825091a 0x153c02f81cd034a) (w 0x1fc43388833105a 0x18744a289610cee 0x25143ee854b0c0e 0x18dc4bd87c68c6f))))))) (q (q (q (q (q (q (w 0x25140e687f11066 0x18de4b086710cee 0x1f244a1c9570fbd 0x251627381cd0fe6) (w 0x25ce151822107b1 0x11d41f980b909b2 0x180a262c477098a 0x18d426d84d912e6)) (q (w 0x2cc00f803f08e6 0x12842268499098a 0x6943038363073a 0x2514262c54f00be) (w 0x258a2a7c4df0cee 0x19dc3d346358316 0x1fec48f883a928b 0x175428549738fce))) (q (q (w 0x279e4b187e892f7 0x7342a7817f123a 0x27a44b187fc93d3 0x18dc33b854f02fe) (w 0xb322a7c92312c2 0x131442089e981fe 0x1fb4148863509be 0x1f5c4db8637039a)) (q (w 0x25842a788a90ce2 0x24bc4c944c59246 0x1ef42a7c1a503b2 0x17c473867110c6) (w 0xf624c9c363034a 0x11dc23a83f309b2 0xd8c1d284a1089a 0x77e0d281de93d7)))) (q (q (q (w 0x1ebc4f6c4e70a15 0x62c4f5842f073a 0x239c3d387b70f72 0x27ae1b181a500be) (w 0x153c30e84a112e5 0x1314473899313d6 0xd8c4b086770c6e 0x17c0e681a50c0e)) (q (w 0xb32262c9230a96 0x239e24486378bd6 0x239a491c3830a65 0x25ac41748e781fe) (w 0x25ce069812a92c3 0xcf24c9c4a10c39 0x139c28249eb84ee 0x1ebc27387bc93df))) (q (q (w 0x27ce195866e93e3 0x1f024fac4a70c39 0x1f2433b867113c2 0x181c30e84a5039a) (w 0x1ef24f0c4c50a96 0x19c425287af12ee 0x73433b854f0f4e 0x187425283a507a6)) (q (w 0x69444a854b0c0e 0xe961b184c500be 0x27822a7c1851371 0x152c3038619074a) (w 0x22564ec87dc874b 0x3744bbc4d3111d 0x27de252861c93c3 0x27e6262854b0c0e))))) (q (q (q (q (w 0x29404e83f1086d 0x73448f889493f7 0x27d40e689430712 0xe94262854b0c0e) (w 0x27643f8489593f2 0x27d430c86770fe6 0x152c1c48607112a 0x20ca44ac9f9098a)) (q (w 0x152c30389f513c2 0x19c442083a5098a 0x181c4fc88950c32 0x7344ab43a58a96) (w 0x152e0c7813c898b 0x4fc3a1807f0f79 0x247e05f845e912b 0x1bda4a1c0630269))) (q (q (w 0x22ae27783c51156 0x14324f9c63113e5 0xc0c4d849f9886a 0x27f60c787429363) (w 0x14c24ffc17912d5 0x10fc2444a0187ea 0x28160be887e9407 0x1262503c44d08ed)) (q (w 0xe742554a0989f6 0x28362f3853e9417 0xa044d84a0f8912 0xae2508c353069e) (w 0x17d4509c6450a56 0x285630f861b0bde 0x19141a785a70645 0xae250bc629060a)))) (q (q (q (w 0x8f432285fb046e 0x286621983ba846f 0x195a50dc08b0149 0x14542ac4a1d8b5e) (w 0x88a50fc6070aea 0x14442a04a218b8e 0xa740e482b89447 0x105c2e84a25842a)) (q (w 0x28a62f38542944f 0x14fa515c0530279 0x165c3224a2d8bc2 0x10fc4c58460945f) (w 0x4f401981389463 0x181c2ba861c9467 0x227412f8352946b 0x227251bc3031362))) (q (q (w 0x28e61a78355050e 0x2274140808b04d9 0x28e418189b1146e 0x17ec517852684db) (w 0x28be16082bb0356 0x122a51bca290911 0xda42924a3b8722 0xcc01a82c0947b)) (q (w 0x20bc2d78828947f 0x290e1c8883c9483 0x23d2522c3910911 0x1542ac48f584c2) (w 0xb0414e88f4948f 0x11da47ac3550576 0x17fc15c4a4981d6 0x29361b483bc9497)))))) (q (q (q (q (q (w 0x1572527c5ff0579 0x11345244a518c1e 0x29561fd808694a7 0x5d2344c6890015) (w 0x16bc2ee4a578116 0x272415e4a598866 0x296e2d785da9393 0x150a52ec4330bbd)) (q (w 0x29861c88a5f8a22 0x298e02980570139 0x3c2501c3911405 0x88a532c015001a) (w 0x1572533c30705fe 0xdc23b4a698b5a 0x29b6294864294d7 0x19a2537c5f70a69))) (q (q (w 0x25c64b882230656 0x23d42fd858f0c89 0x23d6182834f0576 0x19ae33585ef0cd9) (w 0xa8a0f0c1a503c1 0x16442e742a3834e 0x17362c885cc8b9f 0xe9a1d1c3630745)) (q (w 0xd9c28b43a786c6 0x115e1b284568a2f 0xe1a1c2c3610709 0x6940f2438786c2) (w 0x78e0d281e283cb 0x16aa2e8c5910ba1 0x68c0e445ab8b1e 0x71e0d181c68393)))) (q (q (q (w 0x25ba0e5c1a30395 0xb9c05d466d8c12 0xb9e30489928177 0x289a4b7c4a314a5) (w 0x161c2cf49938b22 0x168e2c385a28b3f 0x74a2d0c5870b41 0x6740ea41d3833a)) (q (w 0xa6e0cf829a83ab 0xdf2225c35d0895 0xd6c1cd437d86b2 0x6d60cd81b48737) (w 0x170a2e0c5890b81 0x16242df45c38b12 0x144e2c585128b7f 0x29820dbc19b036d))) (q (q (w 0xc2411b4a278aca 0x289610f8a24846f 0x11a251cc1931471 0x13b420444698b1e) (w 0x9b60c9826c8813 0x2962475c1a311d5 0x66c43d4a538ad2 0x1a1e343800a90f7)) (q (w 0x2a33fc67f0015 0x1acc107400b8d0a 0x1ace35a820e8d0b 0xa6a107c6b9041d) (w 0x1b941e2429b8d92 0x1ae637383c48d6b 0xf12364c6eb0789 0x1bbc1e246e58dda))))) (q (q (q (q (w 0x1b9e379844a878b 0x112a375c6f50895 0x1c14289444b8de2 0x1bbe38385128ddb) (w 0x144a378c7030a25 0x1c8431345138e02 0x189e39186268de7 0x1a1236dc71d0db5)) (q (w 0x1c7435a46858e3a 0x112e38e844a8d6b 0x1a8a289c71d0a25 0x1c7c33f46a38e3e) (w 0x1ace38f86b28cff 0x1bc235cc71f0d71 0x1c6c34746f18e3e 0x1a9638d86a48d1f))) (q (q (w 0x1b5a356c71b0d59 0x1c6c36f46d78e36 0x1bb638d86ec8dbf 0x2a37ac7170e29) (w 0x1c5c107400b8e2e 0x1b2638b86c8841f 0x1b8236cc6ff0db1 0x1bfc37e46e18dfe)) (q (w 0x1a1e37f86868dfb 0x1aa2372c6ff0dc9 0x1b4c35846a98da6 0x1b1e36986c68d63) (w 0x7a369c817003d 0xd9400f43cf879e 0xd861b0801e86cb 0x7a37fc779003d)))) (q (q (q (w 0xd5c00f4701902a 0xd8e1b1801e86af 0x7a1b3c367003d 0xf5400f43c98792) (w 0x1c0e3d5801e87ab 0x7a382c80d003d 0x1fbc00f4707900a 0x1c5e411801e8e2b)) (q (w 0x7a38dc81b003d 0x1f6c00f471d9012 0x1c86408801e8e3f 0x7a391c753003d) (w 0x1ccc00f47538f8a 0x7600e83d8803f 0xf62399c77d07b1 0x641ec40138026))) (q (q (w 0xf663ca87328033 0x145a369c7950da5 0x69c05d45178352 0x1bfe0cc86fe8177) (w 0xd5a380c7930e01 0x6a41b343578ef6 0x1bbe0d086ee86cf 0x1bc2289c1a10a25)) (q (w 0x68437646f18342 0x1c0e3b487028ddb 0x1c1a382c7890e09 0x1dd438a47078f02) (w 0x1c5e3d087168e2b 0x1c7238dc7990e35 0x1dc438f471d8f0a 0x1c863c687208e3f)))))))) (q (q (q (q (q (q (q (w 0x1d4a391c7470e45 0x1ca400f47338eda 0x1ca63398a16803f 0x24a23a9c5e90559) (w 0x207a3bcc2950526 0x217c0098019003a 0x1eae12286468efb 0xa4415547c58b56)) (q (w 0x1fbe17a833c8fb7 0x1a02402c3910f99 0x121c24584470726 0x1f4c2d787cc9013) (w 0x20461b7884c901b 0x1fa240ac1bd0579 0x213240bc7e10ada 0x15c4413481b8ae2))) (q (q (w 0x1f163e286429047 0x297250bc47307ea 0xda423c4a598ae6 0x298601e82b894bb) (w 0x88c512ca25053a 0xd541a7823704c2 0x11044934a7191ea 0x10bc1de49278886)) (q (w 0xb040d5852494e7 0x118c22e80bf0bce 0x29de12085aa94eb 0x191c15c8a7987f2) (w 0x29ee2f785f50c8a 0xaaa53ec4df093d 0x8f44774907920e 0x186a477c64b0c8e)))) (q (q (q (w 0x19a253fc6090942 0xc145384a818c52 0xf412081c894e3 0x191c2fd82b90576) (w 0x289415d4a838c96 0xa041114a25853a 0x3dc3404287850e 0x24062718900950b)) (q (w 0x2a1e213842d0789 0x1762544c5fb0c91 0x3340954a8b8b32 0x143412c85de951b) (w 0x16b426f866484b3 0x161c2c485da951f 0x115408a80bc9523 0x42400586989527))) (q (q (w 0x1b9438685a2952b 0x2a661f28462952f 0x3dc54dc2990595 0x2a7e265845c953b) (w 0x132c550c4e30a0d 0x183427d8a809547 0x2a9e3068a80954b 0x16aa554c51d0bd9)) (q (w 0x17ac1654aab87f2 0x2abe3168646955b 0x2a9a558c08d0145 0x2ace33984fb0652) (w 0x21a550c4cd1541 0xda42934ab587ee 0x2ae60208386956f 0x1df255dc3f90c8d))))) (q (q (q (q (w 0x230c32383f909b2 0x3b423a4abd8c52 0x2b060608686957f 0x1444561c5af0a7d) (w 0x6400e8714958b 0x17941644ac78026 0x2b2e3398a809593 0x2b3632484c908bd)) (q (w 0xd42567c5970bb1 0x10b42864ad18652 0x161c2c485d895a7 0x2a1607d8a8495ab) (w 0x2b5e33983291501 0xb4c18f820f0d9d 0x175e2eb850c8d9f 0x125a56cc2970bd9))) (q (q (w 0x18343374adb89f2 0x45408b881e95bb 0x93c128865895bf 0xd741ac845c95c3) (w 0x93c128865c95c7 0x2b9e33988c295cb 0x93c1268ac915c1 0x1644133892e9593)) (q (w 0x1b1c1e24ae9834a 0x93c12682ce8d8f 0x2bb628885ec95d7 0x150a577c4fb1001) (w 0x9345114af1809a 0x14442914af384a2 0x118c1ba892695eb 0x14fa1bacae308be)))) (q (q (q (w 0x2bc2571c4050816 0x14442904af18096 0x2be621186e895ef 0x2bee37480c10d01) (w 0x2bf615f85fb0c8d 0x2bfe2c685890cad 0x2c0618886250cb5 0x2c0e43386730ff9)) (q (w 0x2bc2582c3e90a41 0x113423c4b078a22 0x2c2e17583389613 0x100c32b4b0d861a) (w 0xd82587c4e90a16 0x10c41de4b118082 0x314057845e9627 0x7400c8704962b))) (q (q (w 0x68c5884b178026 0x2c6602f849e9623 0x2b1a58dc4df092d 0xf844a84ac78ff6) (w 0xe2458d4b1d87ba 0x161c2c585209637 0x2c863128658963f 0x7400980190e39)) (q (w 0x113424f4b239076 0x246e48d82ca964b 0x282593c3730771 0xe1a0b2c0a702ca) (w 0x2ca623a847707e6 0xee2595c00f01ca 0x2cbe23b8b2d86d2 0x1b92598c013070d)))))) (q (q (q (q (q (w 0x1ba2599c4e909c6 0x13ba59ac4e909c6 0x110454f4b378966 0x2ce627d8832953f) (w 0x2cee22684a108e9 0x141a59ec6711185 0x104421b4b3f8992 0x284413489b09683)) (q (w 0x9b60c98a3904da 0xae24d8c4310a15 0xaf2508c1a70346 0x1b741cd4b438bf6) (w 0x3d41c4849e968b 0x211c1368738968f 0x2d2e07283629693 0xafa5a6c4f90929))) (q (q (w 0x25641ec4b4f853a 0x2d461b38363034e 0x77a48dc3151235 0x2d4e2ac855304ce) (w 0x12545aac4df0a15 0x145e2c9851696af 0x173a530ca610575 0x2a9c4928b5984d2)) (q (w 0x2d7655d8b3c96b7 0x28a5afc45506c9 0x1bc5894b618116 0xedc202850a96c7) (w 0x19c0944b658846 0x2da60a5817696cf 0x19ba579caf30675 0x1ab40ea4b6b89f6)))) (q (q (q (w 0x2dbe1fa838696db 0xeda5b8cae30a15 0x18c0fe4b73871a 0xc4c0e782c896eb) (w 0x2de60e882cc96ef 0x1aec35b8687150a 0x100c1ff853e96f7 0xeda5b8cb7116fb)) (q (w 0xed40954b7f8712 0x2e0e38885c09703 0x6d25c2c39503a5 0xe942aa4b878462) (w 0x2e2630283a58aa6 0x2e2e2a38417074d 0x2e3630484a50c35 0x26c25c7c42f0a09))) (q (q (w 0xc40434b918312 0x275a018c0a3014a 0x115c3014b93830a 0x2e5e29487c4972b) (w 0xe9a5ccc36f0771 0x14c5234b9b80aa 0x242633a8908948f 0x2e763d8856d0f71)) (q (w 0x4fa5cfc67313c9 0x19dc30d4ba180f2 0x2e9626f85049747 0xe9a5d3c6050f79) (w 0x126c5d4c499082a 0x2eb630484551757 0x1cc0c7810f0279 0x16c41c6853e975f))))) (q (q (q (q (w 0x10429681c89763 0x2ece2b387b88393 0x238a5dac5a70c91 0x196c20385b70c4a) (w 0x258a5dbc4850cba 0x28a44354bb98306 0x27ce2d689f29453 0x250a5ddc5730f71)) (q (w 0xe444ec4bbd817e 0x2f0621f886a977f 0x2f0e2ba85150a5d 0x26f25e2c44d0935) (w 0x10bc2ef49bd86de 0x2f2613785da978f 0x181c2ba85150749 0x181c2ba86189797))) (q (q (w 0x2f3e33b8a7e979b 0x202407c80fd0d11 0x103a5e8c6e9078a 0x10262da838b0812) (w 0x1372207c6a50dd1 0x18145404bd3878e 0x27264e481c897ab 0xd2a5ebc36f0a49)) (q (w 0x19a25ecc193050e 0xdbc2304bdb8cea 0x14442b0852297bb 0x12cc25c845e97bf) (w 0x6740cf82c897c3 0xd7406b846097c7 0x14543014be586b2 0x11cc01f847497cf)))) (q (q (q (w 0x2fae0bf812497d3 0xb0415d829f1621 0x2fb606781249623 0x11e25f7c18b0249) (w 0x34443f4bf19622 0x2fd60c2896a97e7 0x17b25fbc6711041 0x139c5c94bf98522)) (q (w 0x2ff633b840c97f7 0x2ffe335826b02e9 0x3741ac835d08c1 0xd6c2b989a89803) (w 0xbac24e4c0386b2 0x20746018818980b 0x30260df82c0980f 0x302e1ae835b126d))) (q (q (w 0x224a16bc2d715b1 0xaaa449c44d0946 0x303606e8ad985ea 0x183c24d4c0f8522) (w 0x304e12081c69823 0xb0260ac1910271 0x13f43354c17860a 0x18a418386449833)) (q (w 0x1a940db4c1b8b4e 0x1276148849c983b 0xce244cc2911131 0xc5419b4c1f85ea) (w 0x308e037812a9843 0x126a612c191069d 0x1262613c499082a 0x2cea614c6090942))))))) (q (q (q (q (q (q (w 0x1fc09a4c2b89b6 0x2f52617c18f185b 0xc5419c4bd58ce2 0x30ce0bf887e9863) (w 0x30d623a83f308ed 0x220261bc39d10f1 0x17424c4c39862a 0xfd42d54c3b892a)) (q (w 0xd641ad89a8987b 0x45c1cf8496987f 0x310e2af8c3e9883 0x18742528be50ea1) (w 0x15a429f47518c12 0x11342508c3a97cb 0x45c24f4c458c12 0x25041c28532988f))) (q (q (w 0x312e02d849a9893 0x31361ae835b0909 0x313e3328b590cd1 0x18fc15d4c518c0a) (w 0x314e524847b0c02 0x2021cfc39f093d 0x22741a54c558862 0x316617a87da98af)) (q (w 0x4d262dc17d0671 0x6fc15e4c5d821e 0x318628a853298bf 0xa44631c3150595) (w 0x9dc21985dc98cb 0x31a62bc861c98cf 0x16bc1af835b17c9 0x203c302882117cb)))) (q (q (q (w 0x310e62186190c0e 0x2fde6218c0b17ed 0xb02635c2e71005 0x25041c2863d007e) (w 0x6fc17385330a62 0x1f0c3a88c6a98db 0x1ea4405851518da 0x203c61f855f0ade)) (q (w 0x310c338882117ca 0xaf23a8cbf7100e 0x2062405c53308de 0xce23a8cc070ea2) (w 0xe9c24a4bf7830a 0x30fe0ed81fe980f 0x23a2621c0f50599 0x1262635c0eb0946))) (q (q (w 0x1262637c45309e6 0x304c2974c7188a6 0x63419e4c138a66 0x31d612b85c098e7) (w 0x186a63bc6710c35 0x128c5034c79894e 0x31f607582bc98f7 0x31fe01b803f0275)) (q (w 0x1922640c28f0555 0x38415e4c838992 0x5e409e4c85837e 0xd7c1ad8ac2990f) (w 0x32260a282e89587 0xb32645c2310b41 0x39c3834c8d910e 0xe845af4c8f81c2))))) (q (q (q (q (w 0x2d7e30784970932 0x23261d080891191 0xb3418780ab1251 0x1742494c2c916ee) (w 0xa7415c4c9184c6 0x9f44684c93837e 0x3256305855291a3 0x15542ab860f12d1)) (q (w 0xfa425983c4992f 0xc6418d88e29933 0x71e02081c69937 0x8fe298852f047e) (w 0x14fc2a1825703a5 0xeec08f850a993b 0x2ec62b48bb0993f 0x328606580df0d11))) (q (q (w 0x4c00c801d0e45 0x3943454ca38ebe 0xb940a5468b88a2 0x15ac2b9885285cb) (w 0x3fc44382ca994b 0x91416f8222994f 0xaaa654c6470c86 0xb940b847798ef2)) (q (w 0x32ae254813885cb 0x32b624283a90a09 0x189a60ecc1d0d6d 0x10742e74caf8976) (w 0x13c2444cb184d6 0x21c2659c103059a 0x24443b74cb589ce 0x1d9a65bc19f033a)))) (q (q (q (w 0x32e613b872700fe 0x32ee0cf819d0599 0x1e2a65ec3890915 0x6742bc8cbf944e) (w 0x330e2538a489983 0x2f5a40ac0ed1029 0x33163c381a10336 0x331e07080e70dfd)) (q (w 0xce0de803303fd 0x332633784df090d 0x244245ec8bd090d 0xaf2665c19f033a) (w 0x16ac3224ccd8c02 0x33462b98796999f 0x32fe0ce8607197d 0x32fe65f8cc10c31))) (q (q (w 0x17c42fa880b0955 0x15ec0df86190c3e 0x46423e8cbf0f0e 0x1dfc2bd8cc49017) (w 0x1e0c3048a7f0c32 0x202c3c14cc19016 0x33042af86190c12 0x15ec65f87869017)) (q (w 0x202c3a28b8d0f06 0x1e2c5df877e997f 0x181430384a70f3e 0x1e0c65f86190c3e) (w 0x202e4058745171a 0x227265fc1c31399 0x6441aa834f046e 0x330618287910332)))))) (q (q (q (q (q (w 0x2a92405c80b0ecd 0x2f8a662cbe3061a 0x33443cd4cd3861a 0x1dca66ac80b19a3) (w 0x33063b78ccb1982 0x1dcc0c285d70679 0x190c17583050992 0x66c29185971186)) (q (w 0x18a466a87970342 0x30ba2ebccc10f3e 0x7e439381d7198e 0xcf41378cb904ee) (w 0x664175892f030a 0xb3407a87970f22 0x1e1c0df819f033a 0x32e63b787670bae))) (q (q (w 0x3ac264888f0efd 0x32e46048647017e 0x1d9c1868aa50f06 0x2f8c660879f0c52) (w 0x32e62eb87870ede 0xc141a68c9311a1 0x175c3c38cb90ee6 0x6645f1830d0ece)) (q (w 0xd322ebc76f0f22 0x66464988d119a6 0x32e6182876f0f22 0x165c1a688f10c89) (w 0x15b45f18523061a 0x1e440cc8cb90f0e 0x1e5c3b781a10336 0x1d9c182880b0f36)))) (q (q (q (w 0x3fc66287828f0f 0x67448882cd0f3e 0x1d143c38773033e 0x2a1a2ebc76f0bae) (w 0x614083850d0d36 0x134c22f8441111e 0x1c05f80eb0efe 0x1e5c3c787770012)) (q (w 0x19cc3b9876f1976 0x1922003c1190bae 0xcf4264859705d6 0x10d40c6850d0bbe) (w 0x1c617478784ee 0x1c9c3b38cbb01ea 0x1dcc3cb876f0f0e 0x1e2eb86290ce6))) (q (q (w 0xb0415d81b9127d 0xba23cdc7910332 0xad437f8223016a 0x1e440cc81bd0372) (w 0x151c2a8803285d3 0x180414f849f0dfe 0xce3cd82e90572 0xca174c0751191)) (q (w 0x1e2c2e382e9125e 0x13ec33785ad0a82 0x1d1407f87830c1a 0x1e440cc819d000e) (w 0xc3465d80f50342 0x1e1c3938be30ece 0x19cc3b987970ede 0x127a003c5d70c52))))) (q (q (q (q (w 0x1c9a019c6030a9a 0x6441a582891772 0x1b9a2a3c797060a 0x2a841ef854d8d92) (w 0x5fc283850b13ae 0x3fc3c787770012 0x1d9c3b785470e8a 0xc3432a86510bda)) (q (w 0x67c2da8be31976 0x332c3b987970342 0x151e3b780070f3e 0xa242ee84350e4d) (w 0x25fc393465184de 0x1d9a3c1c1790326 0x334c3b746518ca2 0xfa42a685ec8f17))) (q (q (w 0x1764286865309a6 0x139c274843517c6 0x64c3c1872709c6 0x19443c5834b02f2) (w 0x1dcc18287970a8e 0x67c003879f1996 0x1e3c3bb81a10012 0x32dc3cf40078ede)) (q (w 0x175c33b8cd08013 0x243388cd08343 0x175c00381a10ee6 0x261fa8384800f) (w 0x6864fa85f518f9 0x19a22a3c6750c31 0x64462b454d8c16 0xbf617e8c928baf)))) (q (q (q (w 0x17b2328c17b0255 0x105c4b447278882 0x1dc09a47778aaa 0x1e2e06782ac8f07) (w 0x67c003876b0336 0x67c06e82ac8f1f 0x1e5e003876b0336 0x1dcc3cdc2f50551)) (q (w 0xfec12385aa8ee7 0x202e2688ad28f3f 0x1dac0cd819f0559 0x35c22f48c9800e) (w 0x11440a280bc91e3 0x1dc46886ff0542 0x66409a834b00fa 0xbac3b381910f22))) (q (q (w 0x67c46480bf0552 0x1dac3cb877f0336 0x286a05ec745000e 0x2f43b9419984fe) (w 0x2f8c166830d01ea 0x1dac0cd819f033a 0x17b2003c76f000e 0x1e3c00340bd8c46)) (q (w 0xffc2f18936800f 0x62c19e419b961e 0x67e3388a7e833b 0xe1237fc07d027d) (w 0x137c4b147458082 0x1bb61af86ec8ecf 0x144a377c35f0ddd 0xd7c378451386be))))))))) (q (q (q (q (q (q (q (q (w 0x1bc62268c2886bf 0x323a3b5c6731835 0x181463b476f81d6 0x151e30285468ee7) (w 0x288a3bfc56314bd 0x158c583478f8ac6 0xe9630383a48f23 0x2f9a3cbc60517b5)) (q (w 0x45c17448c98c0e 0x24fe2c38c9885d3 0x2bd250dc5611589 0x545d64a5f8ac6) (w 0x2b4e3148b5c958b 0x2a5a475c67311d5 0x18345ad4a978b0e 0x2c3e3c48b4895eb))) (q (q (w 0xca204c4ed0811 0x15ec63640338c1e 0x2d6e0bf89d69693 0x10e621d83c70871) (w 0x10ee2ab85f10ab5 0x2caa2abc29f1909 0x19c4569455b88a2 0x2c761ef8b1c95a7)) (q (w 0x1022595c4e710d5 0x13441e24409884a 0x3345604b5d8996 0x6cc1564ac1800e) (w 0x2f6e21f8938975b 0x31f25f1c0ff10e1 0x17cc2fa8a491392 0x272625380eb0c36)))) (q (q (q (w 0x24e42308ca116b9 0x3e42444c1b800e 0x315e1c88c29888e 0x195c34385b70d75) (w 0xab42f282950526 0x31b6003859b0a3e 0xb5616982d50591 0x94412789470a81)) (q (w 0x1042968386928f 0x32161c8853e98ef 0x10f452e4c8f8a22 0x49a52ec485076e) (w 0x19cc2a64c9981fe 0x211c58b454d8c52 0x32de2f3845e962f 0x1c5a65cc04703a5))) (q (q (w 0x11ea65dc113021a 0x13242864cc19232 0x1482660ccc1198b 0x179c663c36d0b32) (w 0x2d2e0768b4a9997 0x33463068453093d 0x334e08082990599 0x2e8266ac2570b85)) (q (w 0x38409c4ba181ce 0x139c51d4cd7821a 0x60c2864cd99086 0x3ac0de8c1699b7) (w 0x15cc2b8884899bb 0x33861d1806099bf 0x180a482c0eb1209 0x1cfa330c6630cc2))))) (q (q (q (q (w 0x1434331c42f0862 0x33962e3866e99c7 0x284410e827d0bad 0x3ac18282c10372) (w 0x14340bc8c5c99cf 0x1dc21784790992 0xf34369885b070e 0x302466e8ce70446)) (q (w 0xa7414f86011422 0xc1416081b90576 0x16445104cdd81d6 0x1482510c60b0aba) (w 0x322e2f385251916 0x64009801d003d 0x19c44924ce78e7a 0x12d425c850499d3))) (q (q (w 0x93412b85dc99d7 0x17741168a9699db 0x12e43734cef8bb2 0xb2402581068973) (w 0x15424b41078596 0x166c471405180a2 0x1c292852307ca 0x188c27586568dcf)) (q (w 0x2216442865899e3 0x21d2679c571076d 0xf7c28348758526 0x1c33d4cf58a16) (w 0x2e003800a8cf7 0x249a33fc0070cfd 0x1c3444927800e 0x1a0600386808d13)))) (q (q (q (w 0x1aea343c0070d0d 0x1c35e46bb800e 0x1ade00386b68d7b 0x1aca342c0070d09) (w 0x1c10746b3800e 0x20260038808841f 0x2a521bac00706e9 0x1c4714a95800e)) (q (w 0x2bee0038afa91c7 0x2a12367c0070d9d 0x1c5bd4a85800e 0x2ede0038bb696f7) (w 0x24a25e8c00717a1 0x1c64d4929800e 0x1de600387789937 0x3072650c0071941))) (q (q (w 0x128c41f4007800e 0x129c3ab4c1d8ec6 0x210a60ecc1d0942 0x1d5267bc5790af6) (w 0x20ba67cc825094a 0x75267dc761094e 0x1aea67ec6870d5e 0x1a840db4cff8d0e)) (q (w 0x340e13988e29a03 0x33e63088c1d19f1 0x74a682c07f03f1 0x33a2683c6b70d5a) (w 0x10bc2ee4ce98c0a 0x181430388569a13 0x343634483c49a17 0x2a042e284bf1945)))))) (q (q (q (q (q (w 0xfe4339860b173e 0x343e1828ae7115e 0x173c13189ff06a1 0x27fe26483050ec2) (w 0x16ac11182fd0e91 0xd343a3875f047a 0xfe433989ff0b96 0x343c457830515ce)) (q (w 0x12fc27e8ca293ff 0xfe433989ff0cd6 0xca41828ae7115e 0x26560d2899493ff) (w 0x343e5af83a7092d 0xaa4155802b10f5 0x1184153852690f7 0x1212688c36f0ae2))) (q (q (w 0x1bba689c4ed0716 0x32861c883931942 0xc2a465c67f1195 0xaa268ac2110436) (w 0xe842ac4d17835e 0x346e30781db1a33 0x143422f8423124d 0x1ba268ec36b06e2)) (q (w 0x343268fc4e509c2 0x3b423c4d2186d6 0x34962bc87b69a47 0x349e14880ff0595) (w 0x1eda694c32910c5 0x16543224d2b8512 0x1d142984d2d8b1e 0xf34697c52f0e8b)))) (q (q (q (w 0x216a698c5930b1e 0x1544b44d338ae6 0x34de29b88469a6b 0x34b269cc36916fd) (w 0x154a19fc343067e 0x1eda69dc55500be 0x34fe2ae8d3d83de 0x34a2623c3a1188d)) (q (w 0x4fa694c39113b2 0x20ea6a0c13d0166 0x129c252882d1a52 0x34ae695873c9a53) (w 0x301a6a1c2e71a61 0x301e3048c45089a 0x351633a86050ccd 0x19cc33584df1771))) (q (q (w 0xf5c1e9828919ce 0xcfc3db885b079a 0x19cc6964d478b22 0x3744474d49860a) (w 0x339c1378a529a97 0xf341eb83d30512 0x1edc42d8d4710c6 0x351e1c883b694a7)) (q (w 0xe945298d2510a1 0x294c42885930b22 0x353e30586669a9b 0x139c6a8c0ff1919) (w 0x154c0e6860f1076 0x354e2c985910876 0x1edc03782890e79 0x353442f8d330776))))) (q (q (q (q (w 0xe246a987e69a9b 0x218c42d842f1a9a 0xcfc52988511a9e 0xf5c65185950b22) (w 0x34aa6a7c3cd07a6 0x4a26a9c85b0866 0x3fc0bdc06f02f6 0x328c3f38d2b1aab)) (q (w 0x34ae1e683d307ae 0x34ac591860f1a7d 0x164452988510b26 0xf341e983d71a9e) (w 0xe246a98d4c9a57 0xf4c1eb8ca31a56 0x10cc6a64d2b879a 0xf4c1e6828919ce))) (q (q (w 0xfc1c24d3f87ae 0x163c1e682c10a6a 0x139c5c84d4f8b26 0x288430788631076) (w 0x34fc67383890aba 0x216c3db828903de 0x8843ca8591042e 0xf4c1eb8ca30b26)) (q (w 0x34fe5298851079a 0x20ec3e880ff12b9 0x17d430787e70572 0x10ec2a981cd03ce) (w 0x216c2198d4d0712 0x164c2c8828919ce 0x21446958d3f068e 0xf4c1eb8ca314a6)))) (q (q (q (w 0x27521a3c7b7079a 0x14ba695c2cd0bd6 0x190a69fc5930b1e 0x14ba6a6c58f0b2a) (w 0x217a0e3c531038e 0x294c42883a51a66 0x14c26a9c5910b26 0xe2421d8d5783ce)) (q (w 0x34fc1b48433076e 0x21442c9858f0b22 0xf4c1448ce714a6 0x2eb269fc3cd07ae) (w 0x6443438135017e 0x334c08183190d76 0x183c305883b10c6 0x3d416488130b0a))) (q (q (w 0x31ea6acc291059a 0xda4636882d017e 0x252c32a806500d6 0x25a443183bb076e) (w 0x35642a98b9f0712 0x1f9c14882c904b6 0x16140e681ed03b6 0x294c428833f1026)) (q (w 0x17741a385910b26 0x339c21985df0b36 0x34fc58b826f0512 0xf341eb885b1aa6) (w 0x72c0ff406b87a6 0x10ec64b8055001a 0xf4c2c8821700d6 0x34fc52988510b26))))))) (q (q (q (q (q (q (w 0x1edc42d82a51aa6 0x2fc28f82ac80d7 0x3d41c48135076e 0x16446ac82cd0aba) (w 0x14120e5c2910b26 0x3d4165865502b2 0x234c15480bf026a 0x4042434c6d8522)) (q (w 0x20ec22384eb18f7 0x1aac307867f0d72 0x1941c481d50aba 0x6cc28f83bd19e6) (w 0x16dc2da81cb18da 0x204c2c985850b22 0x166c2cc843310a2 0x31b63058b9e8397))) (q (q (w 0xd241a28cc50c95 0xd1c2c781cb02f2 0x15e442f81f703de 0x177c63688630bba) (w 0x157c1448ce70866 0x15dc58b885b04de 0xf341eb806b0f6e 0xcfc529885107a6)) (q (w 0x1b4a035c7e70b22 0x2da20e5c0e101ce 0xd1600a805d00b2 0x4d41a4c0e10295) (w 0x5cc0ba80950136 0xf5c1e98221043a 0x26e1a38191067e 0x123c5198cd706c5)))) (q (q (q (w 0x6443ca81110136 0x26e1e98969068e 0x26e04d806b0fa1 0x88445884df0689) (w 0x20ec1c4833f07ae 0x294c428809b0742 0x1ac48287d0867f 0x26c02e8055068e)) (q (w 0x154a04dc33f105a 0x164419fc55d1a7a 0x26c52988510b26 0x17d418282ba920b) (w 0x1ac3e880eb120a 0x2fc5664347868e 0x20ec21f83050576 0x163c2ca85f50c1e))) (q (q (w 0x165426e8648920b 0x2da62c783d7079a 0xcfa64bc36f108d 0x164403587d1120a) (w 0x26c52988510b26 0x28aa035c347105a 0xdbc69b409b80b6 0x1d7a19fc58f06d2)) (q (w 0x1fec0c7891b01fe 0x2d41b1434780d6 0x3fc48d40b5807e 0xbac696490589ce) (w 0x294e2008d0c9457 0x1ac66bc1850ff5 0x1ac4c887fa99cf 0x182c337830d1a6f))))) (q (q (q (q (w 0x34fe67385910b2a 0x34fc43188ff0fcd 0x1ac3fd826f19ce 0x211c46285309a7f) (w 0x164c2c78221043a 0x35664e282c89aa7 0x356e07f8aad13a9 0x1fec13782f5066d)) (q (w 0x182c3374d5d80d6 0x1654186831510c6 0x21c04f4d5f8b22 0x1d7c0c78d61886e) (w 0xa3424587e701fe 0xf4c1e6821d042e 0x34fc1c484df00d6 0x20ec02c8055001a))) (q (q (w 0x8bc3594d638742 0x188c0ea86e70d56 0x12c2da85b70bc2 0x3084580865d118e) (w 0x161418a8d591236 0x137c29c826f1026 0x15dc423855f1a7e 0x1edc03587fb10b6)) (q (w 0x1b9c27d88628dcf 0x13ec69f4d659a7e 0x247648e88629acf 0x137c03587fb1ace) (w 0x164c2aa81cd1a7e 0x1f9c6b2860f0b22 0x358e1e98d6312d2 0x10ec51086e710c5)))) (q (q (q (w 0x8843ca8591042e 0x2472373c7e70b26 0x1b9c0e681ef192a 0x1fec2c985910fce) (w 0x34fc26f87b700d6 0x2ddc47146e79ac6 0x188c1f0823316fa 0x177459085e50bc2)) (q (w 0x159c2d7888114b6 0x214413788130b0a 0x1ac3fd83150dce 0x1fec1378c2110b6) (w 0xe4450743e180d6 0xf861f087e6923b 0x3ac416843f1599 0x163c2ca82bb017e))) (q (q (w 0x19f40924acd85d6 0xcd4566875f01fe 0x19f603587fb05d6 0x34fe035818b0ff5) (w 0x1b4a51eca3d08f1 0x7c409a810f0216 0x358e63e80eb102a 0x1d7c6b18a031059)) (q (w 0x5e437388511a7e 0x1f9c137867d067a 0x20ec2fa806b0ff6 0x34fe1f088630c1a) (w 0x20ec69f82c7144d 0xf8443187e70c1a 0x34fe37388511aa6 0xcdc566817d0ebd)))))) (q (q (q (q (q (w 0x17d41378d3f0676 0xf84431860d1076 0x1bca69fc06b0ff6 0x111c24385ed0976) (w 0x204c16681d10d02 0x161410786b70a22 0x40c16389289ac7 0xc3c0d781b31ac6)) (q (w 0x161419b82a90556 0xa445bb826f1026 0x1ac3fd86e710a2 0x1ac3fd82f51253) (w 0x14c40d5879a9ac7 0x1f441488d63108e 0x183441d87e71a7e 0x164c2c783e110c6))) (q (q (w 0x1f9a3cdc06b0ff6 0x14c40d582a90522 0x1fec2c9858f05ea 0xbd43fd4d3f80d6) (w 0x2dac4314d6380d6 0x16543f38b6b862a 0x358c19b830d0b22 0x1ac3fd879b04de)) (q (w 0x1fec18a87e69acb 0x24a43f34d6780d6 0x20ec6ae8d671ac6 0x24a669f88471aca) (w 0x34fe08581bd0da5 0x9bc6aec1850679 0x356a6b2c06b0ff6 0x2b3433e875f0722)))) (q (q (q (w 0x7fa33ec6e710a2 0x2d543374acd8356 0xc3418a833510c6 0x7fa19ac5910b2a) (w 0x3fc3af8135056a 0xcec165817901ea 0xa3c03587fb04de 0x20ec6b287e70cfa)) (q (w 0x1d7a15ac9290fa2 0x1b4c05f80771932 0x18c0f88a3f0582 0x1acc5be8b8283e3) (w 0xc5419a82330ba6 0x2b3415a8523061e 0xa7c5bb8c8503e2 0xbac3f3867d051e))) (q (q (w 0x1fec2c2883b1aca 0x158c288879b00d6 0x214449487d11aa6 0xc345b541f18dce) (w 0x4d215ac5910b2a 0x339c19d43358222 0x1ac3fd826f056a 0x7c60f8879b0fce)) (q (w 0xad418a860d10c5 0x174e30288fa856b 0xcea33ec1f110be 0x260c3fd479b8316) (w 0x2efc41d48fb80d6 0x24a63738851094a 0x20b449488fb0ebd 0x217c33e88630fce))))) (q (q (q (q (w 0xbcc35e48fb83e2 0x21cc435492985da 0x1d7c48287e69307 0x23ec25084a71076) (w 0x7c442f806b0ff6 0x20ea47dc67d10c6 0x1fec30e8609120a 0x218c47d87e700d6)) (q (w 0x2b360f8885f0cfa 0x4fc6a0803d0da5 0x7fc2738347175e 0x1f9c304807f1076) (w 0x87410b861d051a 0x1d7c035867d10c6 0x23ec0f8885f159a 0xd1e34486e283e3))) (q (q (w 0x28a233ec67f119d 0x40c51b48cf8722 0x13246a648fb8732 0x7c60f887b69453) (w 0xcdc17a8c7d0fa1 0x3fc163882d0ebe 0xe44467848b1162 0x183426f883b0fce)) (q (w 0x1654333866b0bea 0x1b9c428826f0b22 0xcda51bc06b0ff6 0x9bc51b830d1456) (w 0x7cc2af806b0ff6 0x1922515c1f10f6e 0x14d466082eb08e2 0x18142be84ad067a)))) (q (q (q (w 0xe445f9866f105a 0xad44b1883b09be 0x16442ca875f0fce 0x1fec13785930b1e) (w 0x7cc2af86e710a2 0xa2c66b8d37061a 0x10bc0358217043a 0xb02238c1f110b6)) (q (w 0x1f441758d4f01d6 0x9bc2be87ef067a 0x335c0f986e70ff6 0x7c410b821d0516) (w 0x28ac338847100d6 0x157c1378d088517 0x218c0f8885b0b5e 0x7c637388510516))) (q (q (w 0xae2145c111092d 0x7b40f144718bea 0x17c625405380a6 0x1b9c0f8821d03ca) (w 0x1f9a0f1c44d0c1a 0x1d7c0c5833b056a 0x1fec13781e30946 0x7bc6ab41e380d6)) (q (w 0x289c42381e103db 0x7342c9858f043a 0x786373885103e2 0x7c42c9858f03d9) (w 0x78c0f0883a83db 0x7841f0886283c3 0x78e02f83a683c3 0x7846988d3d03e1)))))))) (q (q (q (q (q (q (q (w 0x28ae2d988e287c3 0x1a340c6818b00e1 0x10a433f833d077a 0x6cc49384431ac6) (w 0xdbc1ca85251836 0x20b413788130b0a 0x288c203851103c2 0x1ac3fd85630efe)) (q (w 0x1b9c42883e1108e 0x26023bfc1f1039a 0x165416080bf1906 0x211c0f0882d0b1e) (w 0x79c3bf87d107c2 0xbac6ae41e183e2 0x1ac3fd826f03c2 0x134c4c041e18f6e))) (q (q (w 0x1b9c10e81e487c3 0x25e43fd477f83e2 0x1fec0c282eb00d6 0x4c46b0497980d6) (w 0x7c402983d3079a 0x874035828d0dce 0x6144c84053842e 0x1d7a146c06b0ff6)) (q (w 0xad441d805310fe 0x25e4238861d051a 0x1ac3fd80bf030a 0x1dfc3f38057001a) (w 0x217c0f881ef03ce 0x9bc0ce405383c2 0xb04175806b0ff6 0xa360f881e700a6)))) (q (q (q (w 0x1d7c2528a271075 0xaf42fa861d051a 0x7344288d5300a6 0x7bc0f0885f0dce) (w 0x218a029c1f103ce 0xcec1758315167a 0x217c137858f067a 0x1ae03587fb03c2)) (q (w 0x184c25384a51729 0xa8c03581790136 0x8742ca81e5002a 0x1b9c2c983d70442) (w 0x14c0f881e110be 0x7b4513884680d7 0x7c40e686e710a2 0x1ae03587e683db))) (q (q (w 0x28a421f833f08b9 0x129c252882d1076 0x78442f806b0c3e 0x1ae0f881e703de) (w 0xcfc02989990fa1 0x7bc0f382e7105a 0x1d7c0f0885f03e2 0xbac483428d80d6)) (q (w 0x165414684c90c92 0x14c3e880d70b1e 0x20b419f806b0ebe 0x7c40f781e705ce) (w 0x20ea029c1e110be 0x14e3db805303da 0xe446a2893710c5 0x20b441d8d29087e))))) (q (q (q (q (w 0xe9425384a510a2 0x187c2c885930b2a 0x16bc07f8a0e80d7 0x15a4431883b0722) (w 0x186442886050c12 0x1ac3af885b12be 0x78606b8bdc80d7 0x218c3028ba50cc9)) (q (w 0x10fc21788511656 0x20b441d83a51452 0x164c2ca84a7094a 0x7b630f859110b6) (w 0x141c43184e71075 0x186426486050c12 0x62c2c785950c86 0x1ac3fd81ed0ebe))) (q (q (w 0x7b61b788c080d7 0x27da035c06b0fcd 0x10bc2ec41f18c12 0x15a464f848a851b) (w 0x1aa19fc42f0722 0x3ac15d46138cee 0x1dfe18a865c8dcf 0x16bc30987fb0fce)) (q (w 0x164c2c883a510a2 0x7c441d84e710b6 0x25e6035867110c6 0x216c4c8c4e712c5) (w 0x1d7c0c5867110c6 0x1ac30987fb12f2 0x184e264896a80d7 0x9d447149998c92)))) (q (q (q (w 0x28a61b789be93ef 0xb9c4168d43108e 0x25e43af806b1076 0x25e61c889da80d7) (w 0x1d7a4edc5af191d 0x374067882d18f2 0x2b36692806a946f 0x13742328c810c05)) (q (w 0x164c1eb83cd0b2a 0x1f44175861b146e 0x163c3218d2d060a 0x1eda232c6770b2a) (w 0xe4450d4a378af6 0x218c566885110b6 0x1194304883b0c0a 0x28de51b806a88cb))) (q (q (w 0x119651b8465108d 0x2e3a51bc36f0a41 0x15e41e98c5109be 0x190c264806b10b6) (w 0x27ba566c5950b1e 0x29fc26e49ef885e 0x2b3443189db1076 0xf5c1e685950c86)) (q (w 0x15e4428855f0b1e 0x1ac42d857b108e 0x276c30a877293b7 0x286a566c06b0f6e) (w 0x44424b8b6b8712 0x301c4168a290ebe 0x211c1e9850b09be 0x264441d842f0af6)))))) (q (q (q (q (q (w 0x11943fd8615030a 0x216c4ed8acd10c6 0x1ac3db857910a2 0x166c2cc88e280d7) (w 0x211e02c83a688cb 0x2dea4edc06d1509 0x3dc0924acd8186 0x14945c38520972b)) (q (w 0x13a42dc8656970f 0x35c1b78906974b 0x2fce3c88686920f 0x301e22284eb0909) (w 0x143260dc2951529 0x312e21483bd07c6 0x1432640c0c10249 0x320e214836d160a))) (q (q (w 0x1b0264fca850249 0x9ec03680670cfe 0x335e1888b209983 0x1a2258acb151529) (w 0x2142673c0f901fa 0x9d419b4d259476 0x34a60bf8962866f 0x1762696c85b0ebe)) (q (w 0x34de2ee8d31845a 0x238a69ec3691181 0xdb41db4d4389a2 0x353618a8c5a9a8b) (w 0x2c8413a82710d75 0x354e268850c9a9f 0x19246abc4c912d9 0xce4175858f0b2a)))) (q (q (q (w 0x2a141654d61856a 0x204c2c28b351936 0x358e69684e90ebe 0x34aa6b2c30516d1) (w 0x34ae07f8049008e 0x1d7c409858515f5 0x9469684e109ca 0x35a626a850c9acf)) (q (w 0x34ac6b34d6b885a 0x1f9c07f81250252 0x216c3af817f1ad6 0x5fc6b0885a9acf) (w 0xc144cc4d618ebe 0x20ec3f38d610ff6 0x216c2c785951ace 0x2fb24ccc75f02fe))) (q (q (w 0x20ec3f38bed81fe 0x359e3e8875f02fe 0x10b417c80271ac5 0x14343ed812b11a6) (w 0x218c26480cf09c6 0x1fec6028ae70c92 0x359c3f38d610522 0x16540bf89990fa2)) (q (w 0x34b442d875f0b1e 0x266635986aa8ebf 0x30162008405076d 0x26640ea4d2d86d2) (w 0xc5c18886ba9333 0x28b651688808623 0x2526b0c14b02e1 0x874617813500ee))))) (q (q (q (q (w 0x5cc1a4875f07a6 0xcbc3af83d7129a 0x11ea04ac21d0442 0x1dc0e54349806e) (w 0x358e3af8139027a 0x27ba6b3c2270551 0x10c439e4d6d8992 0xcec681873c9adf)) (q (w 0x5e40c7840719ea 0x240404a8257126e 0x3d46ac88730cba 0x2c043f3891b062a) (w 0x1d7c40985850662 0x11f41eb83d309fe 0x2563db886309ce 0x2543fd8cdd1ac9))) (q (q (w 0x150204ac75f0f6e 0x16bc50e84ff8bc2 0x35960a987da9a07 0x258c264864905d6) (w 0x139c2c7859513de 0x218c04a87d10fce 0x32f4510409590b6 0x1e5410b81cd058e)) (q (w 0x238a2c9c5930442 0x142c2838427099a 0x109e6b588130b0a 0x109c27284e111c5) (w 0xce41278275061e 0x35ac4098585067a 0x34fc16044278fce 0x29404481cb185e)))) (q (q (q (w 0x1924264850d0842 0x1fc0c2842705d6 0x1e1c3db873d031e 0x1d7c029858f0b2a) (w 0x109e3fd885b0fa2 0x1e5626481850a19 0x109a431c25b0bb9 0x109e04a87d11a92)) (q (w 0x323465ec1030d01 0x164c6924d3f99a6 0x164e3f38095058e 0x1adc13a8231178d) (w 0xc3c18985931a7e 0xaa401588130b0a 0x109c3f382910556 0x4f22c9c85b17ee))) (q (q (w 0xbd42c94d258952 0x14c45f4593884e 0x164c3fd86730ebe 0x2bb40db4593812a) (w 0x1a1c35286f3088e 0x161435d86b7041e 0x140c2ef46f39026 0x2bb613a8231067a)) (q (w 0x1bcc47dc1d111f5 0xc3c1898d5f10a2 0x138426f80950c9a 0x216c57682ab0056) (w 0x164c3fd82910552 0x1fec5fb87e7084e 0x109e21387fb05ea 0x1bce129825b0a81))))))) (q (q (q (q (q (q (w 0x109c19486730cd5 0x164404a859309be 0x41c0058698812b 0x12c055802b084f) (w 0x1f6c44589490552 0xad45fb45918522 0x1fec3f380951076 0x164e01b8384856b)) (q (w 0x60c285843510b5 0x654182834a90a3 0xc3402988510e7a 0x20b2428c2b50ebe) (w 0x5e409c84a301ba 0x30b2576c0bf0ebe 0x142c218873d032a 0x2bb605f875f15da))) (q (q (w 0x1b4c0e6807d03f1 0x3d4089810d059a 0x6ac576875f00a6 0x1f9c14887db0552) (w 0xad43db80951076 0x2312428c8510fa2 0x4cc0fc84d31302 0x14c110821d017e)) (q (w 0x5e44eb48c58ebe 0x155c64b83bc95db 0x1dc39e86d30862 0x1d7c031807d00fe) (w 0x298c0c1873c8da7 0x72c462808713ae 0x358c369813501ce 0x2bb402983cd042e)))) (q (q (q (w 0x4443af8cdd105a 0x25441d875f0f6e 0x16443f34053856a 0x214404a81191026) (w 0x14e3af80530fa2 0x177a10bc2eb16d1 0x13245c742b58466 0x163c2ca864910b6)) (q (w 0x29d2029c05305d6 0xdbc45d43cd86de 0x30342f5895a8b1f 0x6546b7850c8b23) (w 0x14922cac75f02f2 0x24e44c085e7054e 0x118c0218d1c854f 0x204c2c280bf0396))) (q (q (w 0x30bc39e45858ebe 0x1d7c28685850862 0x134c3fd81850f6e 0x16142c887d08b0b) (w 0x7344a445858ff6 0x231402b81708e7b 0x1edc02984df1ac6 0x1d7c070814b0396)) (q (w 0x1d7c0c883d70442 0x1b4c09a40578b0a 0x1d7c2c280570b2a 0xaaa02bc4d30f6e) (w 0x37422c8291042e 0x15e3f380570fa2 0xcba0b8c3d3074d 0x5c403b8345113e))))) (q (q (q (q (w 0x125c24c88910c1e 0x15c416844d0946 0xf5c110821d0f6e 0x137c04a883b0ebe) (w 0x25441d811100a6 0x1ac42f8d330ebe 0x15e26786b880a7 0x1ae20584010bb9)) (q (w 0x122204ac1030d11 0x5c667386890732 0x15320e5cb1d0a19 0x176442c42178652) (w 0x8861378350843b 0x49a197c3150cb1 0x1e921a2c489075a 0x10fc230834501fe))) (q (q (w 0x10fc1a2846087a7 0xf5e13b85de868b 0x15361e283930d11 0xf4a2c2c3dd0a19) (w 0xbd415843d381a2 0xa6e343829a8b2b 0x1b4e1b8838b1a19 0x1d923afc5a30bb1)) (q (w 0x34323dbc74b13fe 0x135e06d84cf09ae 0x1f461ff84070bb1 0x2f23f3c36b0789) (w 0xdbc1b586d31942 0x19723fdc0cb087e 0x169c29a48138b6e 0x20ee0448060905b)))) (q (q (q (w 0x1172428c3e90b45 0xb6c2f647e78fce 0xe4c369485b8592 0xf942ef46d386d6) (w 0x2a5a42fca87078a 0x169c544489187ca 0x2c608080b09177 0x135a462c1010911)) (q (w 0x40454d49ff8192 0x2a6e01283bc94c7 0x88a191c0530645 0x14c44e422380a6) (w 0x23ae02988ea913b 0x28e2394c0530e51 0x14c5334a3980a6 0x24be029892e94cf))) (q (q (w 0x4a4b8c05312e1 0x14c538401380a6 0x23be02988ee94e3 0x62143c053050d) (w 0x14c00e401980a6 0x2cc60298b30803b 0x2f62136c05304d9 0x14c6544b6980a6)) (q (w 0x234602988d097b3 0x26522ebc0530bad 0xa5c42d405380a6 0x177c12885c290b7) (w 0x85c3e649958bb2 0xf12616c7c10fae 0x1d4434481850b0a 0x2ac4654585805a)))))) (q (q (q (q (q (w 0x9bc1a54c978ea2 0x32a600987329943 0x29c268ec3130d75 0x27fc2304a719422) (w 0x4c00e871e9a67 0xf4e1e987489a7f 0x32ca6a4c0bf111d 0xc0c1914cb38522)) (q (w 0xd3a181c35306aa 0xc0c14183050646 0x357e06887608607 0x32a600e80191951) (w 0xd3c1aa82830645 0x19603283ba9ac7 0xaf26b7c0dd0f45 0x1f5a6b8c1a70346))) (q (q (w 0xc941a94d7381ba 0x4400b871e9aeb 0x3743e04d778036 0x37406887b69af3) (w 0xa744684d7b911e 0x284416082bb11d6 0xbfc46848eb860a 0x1db40c888bf1ac6)) (q (w 0x743814d7d8ce6 0x23441a94d7f8026 0xc1c17f83231b03 0x7e26c1c6731ac6) (w 0x6e448685cf0a92 0x16ac33282110506 0x4bc26e83d114f6 0x28445738d6307f2)))) (q (q (q (w 0x18a418288af11d6 0x23d46b7412f8ce6 0x1da40c8845f017e 0x23aa2a4c673087e) (w 0x352c6be46659a92 0x15266bd85490cca 0x1dac46883230699 0xc1409782fd1422)) (q (w 0x6f438b412f8ce6 0x32ac160829f021e 0x11641828d490576 0x6443de861108fa) (w 0x175c0dd82028ccb 0x223c3328d7291eb 0x1d3a2a4cd7b0a92 0x19962a4888f01a2))) (q (q (w 0x63c39889f90ff9 0x2ba40fc4d4b82f2 0x17d41968cc904c6 0x6f416082bd125e) (w 0x42c087871500fa 0x11f46a58cab01ea 0x200431487750c22 0x10fc22c80bf1af2)) (q (w 0x88a664c88f0f4e 0x15246644d4b865a 0xb940ba45498cca 0x1d32049c10f0126) (w 0x3272172c7bf01ae 0x15dc630466595e2 0x332629d81d498c3 0x35be17682f30d75))))) (q (q (q (q (w 0x35ce08183930911 0x1fa22c2c0c90b0a 0x223c22e858517ea 0x152421f84e509c2) (w 0x161628885248a93 0x24bc2fa832d1501 0x35c46048d79857a 0xcb45ff4d7b837e)) (q (w 0x293c31e853497ff 0x35ee0df8c091af6 0x3396305832d19c9 0x15226c2c5ad0cd5) (w 0x6fc630454989a6 0x3626045809c9b0f 0x360a1a2c0ff0689 0x33242f64d8b8322))) (q (q (w 0x36363db874e9993 0x32aa64bc0df192d 0x2fc2838d8f82f2 0x184423e8459111e) (w 0x3646269887101ea 0x134c21f8cad08b9 0x24403045498a92 0x13464b4cad83ae)) (q (w 0x3443a64c97890a 0x365649786469b27 0x1f439c8557003d 0x121239cc07700fe) (w 0x1dc6564d97900a 0xe2c3698d32995b 0x345a267c4cf087e 0x646bf4d3385e6)))) (q (q (q (w 0x34fe00c8d3e9aff 0x366618982710675 0x234c6cdc1ab0a65 0x3d457681389b3b) (w 0x116427384a910e2 0xf4e1e9861108fa 0x298c576c25303a9 0x2fc1e94cd399a6)) (q (w 0x291466943d38a92 0x1e946b986890202 0x13ac37283c50d5e 0x4042674d9f8f52) (w 0x21c4242804d0f4a 0x117c1f183711b3e 0x1ea468983d308c2 0xf121e9c549087e))) (q (q (w 0x2a8c67a8ce707fe 0x139c08d80d50a16 0x25fc3b04aa386b6 0x1d41a5872502f2) (w 0x227404881d700c2 0x6f446882230e46 0xb0414e829f0372 0x1d2c3a783050576)) (q (w 0xf4c05f8aa30e8e 0xe24273887101ea 0x274c21f8549126e 0xc6c6644061887e) (w 0xf4e16582cd0ca6 0x1f9e4ff86890fcd 0x15524ffc3051421 0x1dc62e4aa380a6)))))))))) (q (q (q (q (w 0x36c06487e698bb 0xd54141889c8193 0x139c2a447e7984a 0x75c03b81f8984b) (w 0x30946c880609993 0xddc267845c80c3 0x75435586b90cfe 0xb3c29e8257009e)) (q (w 0x364621f8489110a 0xdc423080250771 0x34861b88d209b3f 0x2a6a6d0c6b103a9) (w 0xddc2df84610856 0x1ac435c867f0e32 0x14f412b81d50d56 0x19746ac8623080e))) (q (q (w 0x13418a88c70202 0x1524438843f090a 0x1ea461287a506ef 0x35434445bf80c2) (w 0x89c19e4719818a 0x2a6e1ac8d20918f 0x1d4427684eb1b21 0x36462a4831514c6)) (q (w 0xee21efc3df076d 0x368e1c98489008a 0x36960ed857703fd 0x1514440831703a5) (w 0xe4464e85af0bc2 0x1dc3f48da50fc6 0x263438f81bf0086 0x2fc23080e701c2)))) (q (q (q (w 0x3242304c9d887e 0xc54531843f1a42 0x364408180610a92 0xd6c06d88ca8193) (w 0x21c40558485009a 0x232e6128119087e 0x11841d48d8f0a15 0x184423e84591196)) (q (w 0x21c407a843f090a 0x15c35548cb984a 0x223c1f18d13193a 0x152421f80bf08c2) (w 0x232c21f848506b6 0x15e2df8061184a 0x118422e80ab09ad 0x12141ad8871009a))) (q (q (w 0x135e2a4843f1a26 0x339c14d86ef0179 0x3e41b8836f0da6 0x2c041c8874d09ae) (w 0x10fc242804d06b6 0x15240308c2510e2 0x12141ad837700ae 0x15e030843f184a)) (w 0xbd8f7e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,32040223829836485148057604),(4,130306356584580),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(24,62871669684270893737582734),(25,619042261483807790925434208406),(40,999917878961578119),(41,1040433780048076967),(43,54708357927066548812030004),(48,4464589495232673349684),(50,468418346409402375),(53,508963938873499696),(73,67103426701361150625464455),(74,123615875086332472095555588),(77,972869339471618183),(88,26297162090371741957390355),(90,7342691439533838475398),(93,12081062043),(94,36573917221508354666840116),(100,164714279787730134302842218592769598218292),(131,84023517582450822507331602),(151,77077212309670572951150745),(178,7674638251220450508936),(183,76774685648313290471948430),(184,1012666085185398941849200246788),(189,1677901841),(204,7674633757517434462344),(205,572004986868326432),(206,35738154827801),(207,140204444410069),(208,9187523500931043066009),(218,1315079681447600132),(219,1315106069726666756),(227,71335183677961894102401192),(228,1049447026616762533),(229,3837377681477190918176),(233,1324087980348203014),(234,1324114368627269638),(239,95668787273862),(240,454910297111961625),(241,126457663250599),(242,126455515504774),(246,55531176370196),(248,136904768675993),(263,1806001728584532012),(267,140203236507841),(270,495455339820154960),(272,9445602264933595349041),(273,102266259734690),(283,140749636509869),(287,71335183677961894706446504),(298,30239925592079),(300,75564800210649976077156384),(310,1153027619626958993),(323,869296994543485073),(325,999917878962077849),(326,62129789829224),(337,102266662445202),(339,31435797966661147397955637),(346,4169432579004164341805),(362,33539064520742),(363,441397847553171511),(370,810731501515096085),(371,136904768676053),(372,1040449722765156487),(382,1031430430090764457),(385,77380661164108104280064160),(392,14905541226988472623148),(401,1148524020670759074),(407,572024230267854903),(410,968361891083747464),(411,508942496182009901),(415,508963389050642457),(418,391859900516605972),(419,1472713363241877508),(420,8117540287059636330629),(427,80273342496835),(431,216060880781411),(432,887298196832829572),(433,896305396087570564),(434,950348591616016516),(435,124804368744580),(442,262473817100029646078455365636),(443,2454434036765720311642013213138999),(446,11953940565911115702276),(450,116561924366468),(451,125358017388676),(461,12027736550504854511622),(463,74357129229057803783684231),(465,126458200178887),(466,1121527164670107874),(467,126457663250566),(482,15053020595190753755202),(484,923326993851793540),(486,6936790980428728860757),(487,932334193106534532),(489,5963342888958583392891660990070790),(490,986377388634980484),(491,4169450606598088564753),(492,119860593524899),(495,468425493705179204),(496,6778691604),(516,69826572378191),(518,1153058958325850293),(519,10810269458237556883522),(531,1744450652739608897723787269685252),(540,1712272),(541,1071984270166769830),(549,14351972260597132320786),(555,981902380739747986),(562,2292182188181463838263381710028846),(564,71636714075510014758789289),(568,135802303979684),(587,999917878962077846),(590,32989040255001),(604,14757823148216879308818),(610,752170961121763381),(615,262471399063922972237806845958),(639,554003234286264358),(649,213861857525859),(651,15436906723),(675,140204444549313),(676,567520080616415317),(677,972861642219069576),(678,2150158273491163044394182490865668),(679,7583998017),(683,1031423831812808851),(685,1026939476591943827),(706,468430992873914404),(711,468429892288667684),(712,5704785973),(713,116561924366473),(714,35737684967444),(719,1639371844329701452),(720,1639371844329504812),(721,1639370194458083372),(725,130307430383788),(736,13503584177088541343790),(737,13503584176538181550126),(742,139654017630382),(743,131407076245678),(744,139654017433774),(745,17114800360),(747,7121289985950399873177),(777,14831984672),(787,1837537925454839866),(794,62128715735065),(795,45633423851542),(808,13745237663752),(816,9482775003198496850098),(817,1179729),(818,88859885128367218314625047),(821,1153061708313116862),(822,1153058409375523029),(829,1751936540138848260),(830,25994340200031293565616132),(831,1769950938648330244),(832,1787965337157812228),(833,67626139820052),(834,1751958533056086060),(835,1823994134176776196),(836,1842008532686258180),(837,959366236768223379),(839,3252489),(843,3252503),(845,3350807),(849,3219749),(850,3252517),(852,3350821),(854,3252519),(856,3350823),(857,1769972931565568044),(858,14352044320389790793794),(859,1783483730447679532),(860,14499618272979467206722),(861,1819512527466643500),(862,1842030525603495980),(867,11252991316006586122306),(868,14794766178158820032578),(871,38085074315869460290191404),(875,3252549),(876,3318085),(877,3187015),(879,3252551),(880,3318087),(882,14942340130748496445506),(883,959370086871089305),(884,14610298737421724516418),(885,15052948535398095282194),(886,218259904036963),(887,224307217989731),(888,1121518367436087446),(889,468430992672546863),(890,3285359),(894,3318111),(895,7969754636150751002757),(896,80273342496875),(897,92368775725188),(898,1026900988382969956),(899,954843394345042004),(906,864771401797632064),(907,1143994578694602878),(908,15089819494548301324294),(909,80273342496880),(910,963850593599782998),(911,80273342496822),(912,1035908187637710950),(913,684627416702812184),(915,549493036716564530),(916,9408870908021559279776),(921,810728206269186100),(924,6678482547141717557264),(926,91813382119477),(930,71335183677961896250147013),(936,67),(937,54429382639636),(943,901254504812913078959046492204),(947,14966202400),(949,140203102052525),(951,815235655193903188),(953,17114800344),(955,609136625549358436973200851078),(956,2150098844208105591415719610859524),(958,1117012568181407864),(959,572017632124346423),(961,6235720156976914792583),(963,1125962036229447697),(965,29140413874201),(967,544996034964398118),(968,544992186538844167),(970,14831714369),(971,9408965514402811355326),(973,35738289045529),(975,15906668685),(981,1153058959466922157),(987,869278299422359576),(994,1153058958862942412),(1000,508966138500735047),(1005,32989040254996),(1011,77378373745318368619266201),(1015,35737685065760),(1021,172881056431560996360063363657586268348422),(1026,1035926876180766772),(1028,14647138180723541983236),(1029,62128111853600),(1030,1035926878865449012),(1032,1144039658134085701),(1033,572019281391763503),(1034,959366238378991749),(1035,125352446599222),(1037,1144039658134380649),(1039,1116972980930379896),(1041,1026937271394050132),(1046,1031448572636536996),(1053,7305658333200229924999),(1059,126457663250575),(1064,1639370194458222636),(1069,441397847418920998),(1071,8275502924779131576834462491099184),(1073,4169432579004298559535),(1077,56631157776466),(1078,126451958226998),(1079,382835107532316694),(1080,51682885672982),(1081,69825297276990),(1082,382838957635182617),(1083,382838957366747161),(1084,9408812373322977894598),(1085,247607957346947703477347958790),(1086,1071984270166614182),(1087,391843406298685460),(1088,572024230469492798),(1089,17593863946257),(1090,572017629976780822),(1091,51682885394454),(1092,9445795936212126179476),(1093,34088551882774),(1094,140754603049180),(1096,32946918338680238968946732),(1097,140202162692249),(1098,76774759259628858072088592),(1099,954847243776589908),(1100,35737819324441),(1101,140204444582108),(1102,106115691282594),(1103,972883632652992648),(1104,495453140528439366),(1105,65288635776189726359814196),(1106,140202498072764),(1107,8117540287063797440665),(1108,141303955308608),(1109,311992929939422362203222278210),(1110,140754602918076),(1111,140202498072757),(1112,51682885673030),(1113,1148554810687815896),(1114,4464621033075656753200),(1115,141295700869184),(1116,106115690905654),(1117,1031445273564831917),(1118,572017632124526614),(1119,1153061705292841113),(1120,47834460618772),(1121,140754603049148),(1122,391858252256043027),(1123,292766964148117536),(1124,9224493560170953719986),(1126,135802303979668),(1127,468430992404308006),(1128,869296994543542434),(1129,30240126828564),(1130,136905774579798),(1131,756688860037677108),(1132,9150274193224595308596),(1133,140753327587507),(1134,9371635122109512581172),(1135,1031427680909017257),(1136,689132664120836148),(1137,262470492037476332793191841836),(1138,117110606307475),(1139,391851654179504153),(1140,990910679707459732),(1141,1148524019999645844),(1142,468429891147554852),(1143,9445723861023284641954),(1144,414377900465627161),(1145,572019281996005438),(1146,4706086062922787807425692590874760),(1147,98409847750676),(1148,66498779274588898083504276),(1149,468430991934283783),(1150,127554691555464),(1151,571992890495336480),(1152,8523571262),(1153,999920078253867162),(1154,572004985794387993),(1155,454910295635566617),(1156,140204444418241),(1157,131400163115070),(1158,8560158544446727987336),(1159,84122774044758),(1160,571992890495352870),(1161,9482747966750613733440),(1162,45633759518740),(1163,13540387581146570522690),(1164,108308875313222),(1165,572008834085085206),(1166,495453140528324630),(1167,81919790981202),(1168,136904768807128),(1169,8560320698775009263749),(1170,1153061708850118878),(1171,262468981064678267941168398340),(1172,15089914069593136472110),(1173,91812912316438),(1174,636371306339849828376350466217),(1175,103915996954786),(1176,9482585828371627016340),(1177,32989040255012),(1178,959382182505381981),(1179,69824827506758),(1180,55531511914578),(1181,5704908832),(1182,5704908865),(1183,15053034108739421585474),(1184,1044961022799618212),(1185,720660063086346249),(1186,141303955652672),(1187,3837386668333064380454),(1188,34088551882790),(1189,508962288934977606),(1190,76774980764684476340158606),(1191,81919790981188),(1192,3984965149814021595204),(1193,468429892288643142),(1194,1062977070778040389),(1195,571992890495377446),(1196,1108009767845642418),(1197,5704925237),(1198,30240126844950),(1199,140754200363239),(1200,116554407247904),(1201,7584071712),(1202,9445881521099734106327),(1203,1026926273861558336),(1204,117661570228358),(1205,7584055328),(1206,62128581517337),(1207,968391031027835033),(1208,77380661402821424854696098),(1209,238708374114467845),(1210,572004986129932313),(1211,5839167508),(1212,83020040880215),(1213,508967787096842272),(1214,83015275585544),(1215,62128715464721),(1216,55531511914516),(1217,572013783833829438),(1218,1026871298280046612),(1219,414377898519330836),(1220,62128581189649),(1221,1026919676791791668),(1222,125350030385206),(1223,4686022469615054348320),(1224,69826572378144),(1225,139654017376430),(1226,906210194089666828644727259214),(1227,382836208453320729),(1228,32040297616812779986280454),(1229,8412580039323250327572),(1230,11275042848),(1231,1376337),(1232,6174277649),(1233,1044961022798503973),(1234,108308070047764),(1235,98962220941344),(1236,62129386864708),(1237,6174670873),(1238,7584055321),(1239,125351037206553),(1240,6308495377),(1241,62129185660998),(1242,7583997977),(1243,141303955308656),(1244,7583997984),(1245,5704810516),(1246,55531511914521),(1247,5704810521),(1248,508942496181780497),(1249,62128111755289),(1250,69825297104947),(1251,382835108740366361),(1252,77380439983340797851664537),(1253,136905708339393),(1254,1044961022799356068),(1255,17593863929861),(1256,46734747738180),(1257,5704925204),(1258,391858252256043033),(1259,6308929568),(1260,69824827531334),(1261,14647012062339038109705),(1262,108308070047826),(1263,869299194305052817),(1264,5839167541),(1265,81915763957782),(1266,1153061708850118846),(1267,6308675616),(1268,391843407506751513),(1269,508942496047562769),(1270,69824827490336),(1271,69826572419159),(1272,139652339400799),(1273,1148553159809392751),(1274,1121531562716471449),(1275,18777495598732707710884520403124232238),(1276,62128581246993),(1277,7600851279873414643848),(1278,1144002826306830352),(1279,12953493667),(1280,8560320698774472663204),(1281,56630687997974),(1282,391848905400328212),(1283,972895731307806868),(1284,9408947481861890392214),(1285,8523373159735077953688),(1286,495453140528291910),(1287,4058752127208035762198),(1288,12617949347),(1289,77380476876837741833658546),(1290,9445854487955084116149),(1291,633900866722624247685914992850),(1292,508963937195270152),(1293,572019281996062790),(1294,572024230469492830),(1295,1121523316177813670),(1296,631419243840446821342454792354),(1297,495453140528439334),(1298,1026924081684324520),(1299,56631627538470),(1300,6778691609),(1301,18777597050402363529304283675741339692),(1302,38387564232378275183771710),(1303,77378189246340885367267396),(1304,8412525993378942713876),(1305,972865490711134341),(1306,136904701681880),(1307,486445941139456085),(1308,1153027620096721041),(1309,56631157776406),(1310,544758000333760900843413717028),(1311,103366240837765),(1312,1035944471051493460),(1313,117655261208647),(1314,56630687973398),(1315,9076843046387410083975),(1316,7969952822025031950489),(1317,124807187701924),(1318,108308875313160),(1319,124806717800596),(1320,8781690634858913120422),(1321,2150170653798360943369593620054020),(1322,130303671771268),(1323,8191210148874247389329),(1324,544997684566949905),(1325,4685981960860727042096),(1326,544757998046166471821327204422),(1327,544994935452770340),(1328,103366241173637),(1329,47832917008403),(1330,116558434312327),(1331,106115557081250),(1332,9076838540037124833391),(1333,7969952822021810364549),(1334,9445858993754607419589),(1335,1130533264211607716),(1336,77379665039931973060329632),(1337,62129386848264),(1338,56826191711672146827321412),(1339,130307430383781),(1340,130307430523045),(1341,1153057309595238581),(1342,9076766473646993752159),(1343,140754200223957),(1344,1153061708849987774),(1345,9445759907413227905192),(1346,14647012062339038109700),(1347,15053052129185043718210),(1348,129757137567923),(1349,4169459613798752714829),(1350,17593863831557),(1351,9445881521099733065823),(1352,62129588469808),(1353,968371786755506323),(1354,25994340335139282386731012),(1355,32946918338680239438708780),(1356,490942942623146004),(1357,32039855016569794759639046),(1358,34088551653395),(1359,6107603012),(1360,8523571232),(1361,609138438975003871658716266665),(1362,140754602877118),(1363,1153061707239317694),(1364,4501460462632102674469),(1365,130307430523052),(1366,45633893752854),(1367,140752253845691),(1368,7674777876553801015436),(1369,17114521793),(1370,108313439215748),(1371,887268507200036900),(1372,125358017388709),(1373,1153058959466799292),(1374,77380661411823678454726776),(1375,8117540287063797440645),(1376,1823994134646661126),(1377,572019282063188035),(1378,9187514495383337353363),(1379,981897982156210240),(1380,69822679752751),(1381,1148553159809441982),(1382,1182079702824601934320332160512943456423944196),(1383,1067415241476603984),(1384,9445881489759759892640),(1385,140204444328124),(1386,62129588469840),(1387,140204243140801),(1388,35737685082132),(1389,972895730905170070),(1390,9408965508355497582782),(1391,1117010915222388856),(1392,69827176046639),(1393,468430992672809039),(1394,69825296998447),(1395,140203571814588),(1396,131404324577447),(1397,30239858483222),(1398,1324114369768120326),(1399,1004420927289540672),(1400,468430992672219143),(1401,31435871794158843363450912),(1402,9445881510103007027406),(1403,486445941273698372),(1404,14610298737421925843010),(1405,2150158270771006118223683948429316),(1406,9445723861023552995476),(1407,8523702366),(1409,141295700803648),(1410,3837377684776262672452),(1411,468430992873545735),(1412,990910129817288852),(1413,103908211408928),(1414,105016044560416),(1415,9445759892569350504464),(1416,887312492832915590),(1417,57179168186376),(1418,1866194634914819644647154707906564),(1419,1026940575633997924),(1420,74357129229057801099329671),(1421,972895727079120967),(1422,468429892288651341),(1423,58830852235332),(1424,69826370846779),(1425,981902380337037398),(1426,9076798001594171441302),(1427,468429891281420293),(1428,8412688192243149996164),(1429,69825901289554),(1430,108308875231240),(1431,65289853518002668291276808),(1432,1026940575633998021),(1433,14942434715137905098818),(1434,14610393321811133169730),(1435,12913288357382778961998),(1436,1004420928631717972),(1437,1121517267924459668),(1438,140204444582076),(1439,14831829024),(1440,14027423943),(1441,138000857333908),(1442,14462706768234515324934),(1443,9076798001593969074199),(1444,77682671420237205743247529),(1445,7859209291242790887558),(1446,9076770979996205965510),(1447,846779546430898324),(1448,609129975534914265385565995140),(1449,74357498236005667501834374),(1450,14965932064),(1451,74356907868128918664511520),(1452,131407076245695),(1453,6308929561),(1454,15053020596840490975298),(1455,69823657410009289765077124),(1456,7674638264415596716172),(1457,57179168251921),(1458,57179906801696),(1459,17593863946247),(1460,7121298999747663904913),(1461,896286152419237989),(1462,1787985130246430726),(1463,130307430326404),(1464,468430992672677920),(1465,468430991464718404),(1466,8560081976655523119113),(1467,463906499438460975),(1468,463901001544548359),(1469,144296838723706290810476723457673614475268),(1470,468430992672694351),(1471,109408386940996),(1472,364829505115856916),(1473,14462814868921438027822),(1474,10847149425139122552871),(1475,88255422209552704338296836),(1476,9408961004756541432034),(1477,131407277514886),(1478,140754200223897),(1479,7584071772),(1480,6308438033),(1481,6308929601),(1482,247715573369307155),(1483,77380476894854341514068165),(1484,468429892288561160),(1485,126457663250569),(1486,125355600846953),(1487,1148553160883183806),(1488,7969808679346279424133),(1489,136905708208321),(1490,69827176489039),(1491,136905774923902),(1492,609136020532996765652402487430),(1493,74357424381469331744276614),(1494,454892702778163205),(1495,118757524643975),(1496,62129319985231),(1497,92367097765991),(1498,1126025815689494701),(1499,172882219891445379294602827415091591757868),(1500,7584071697),(1501,11275280489),(1502,720660063085305865),(1503,69825901289557),(1504,56631157776469),(1505,1121526065091354820),(1506,9076770979996407218326),(1507,62129655578672),(1508,797199263834407016),(1509,136905171460325),(1510,140754200355045),(1511,136903627808961),(1512,2150168177918503742550628370685956),(1513,121510666338511),(1514,140204444467390),(1515,468429893161099300),(1516,9445858986605231325346),(1517,55531511930965),(1518,55531042127892),(1519,508966138433806372),(1520,52232909922324),(1521,423386199433338905),(1522,69826572509251),(1523,9224480049372071608498),(1524,990910679573217413),(1525,1677901844),(1526,391843407708028953),(1527,35735805804564),(1528,66498779337639292866560134),(1529,1002768005627685544232784904196),(1530,7584055361),(1531,4362584124),(1532,549493036112338997),(1533,69824827531329),(1534,1126036810805813429),(1535,9445881505701805949078),(1536,5704802357),(1537,8121098307),(1538,57180980633668),(1539,69825095983174),(1540,1031427680908943508),(1541,8523538499),(1542,46733606690866),(1543,46733606707253),(1544,8523368657784919343254),(1545,70126147164355531113824388),(1546,972883632652992660),(1547,106115020128404),(1548,1153061708312993982),(1549,212945636025596127444004290564),(1550,977398225181523992),(1551,35738289086496),(1552,571992890830938160),(1553,17593863929873),(1554,544993835404157013),(1555,9076770979996205965462),(1556,47833453633555),(1557,1121514519011106964),(1558,8191165085936045785140),(1559,761192459732680849),(1560,571992890830938144),(1561,47832447000596),(1562,972894631594926228),(1563,9408879927867479834831),(1564,4686022496006085025847),(1565,9076798002144061571207),(1566,130307430326444),(1567,8560329674634894049415),(1568,999917878962151559),(1569,83016819294246),(1570,1121518367436087431),(1571,9076838537839242788999),(1572,8560320698774942154884),(1573,57179772289032),(1574,6308945987),(1575,77380661420849021262217422),(1576,77380661420850670529659086),(1577,77681453863054251918565524),(1578,9887819656862531428356),(1579,56630687506451),(1580,35737819324436),(1581,35738289143833),(1582,761196308224704647),(1583,1031423832416919700),(1584,1040457421158686884),(1585,571992890495352854),(1586,571992890495377430),(1587,508967238012248081),(1588,1121531562649387177),(1589,990910129817165977),(1590,1148548762366910654),(1591,1108005919353659542),(1592,9076798003793396162710),(1593,35738154827793),(1594,13503584177088541343783),(1595,128106796458149),(1596,1153058410315030681),(1597,423386199232012307),(1598,959366238378950809),(1599,972885831676248197),(1600,17593863946259),(1601,468429893161033760),(1602,495453140528414807),(1603,972861642218995745),(1604,9224227824150620029075),(1605,110016382124033657992216644),(1606,423386197419933718),(1607,495453140528439383),(1608,139654017433777),(1609,1031427681311695017),(1610,9408911461862038323398),(1611,1906761930002791852081350944415765),(1612,391843405828882440),(1613,2576128490155799620174094440783916),(1615,119988322814685248619708420),(1616,869299194304921649),(1617,981897982155882520),(1618,15436030057),(1619,423386197889835033),(1620,981897982156111924),(1621,74961296977421648721526932),(1622,7305698876042773708935),(1623,1837537925454880826),(1624,16040902799),(1625,391858251249393671),(1626,69824827531286),(1627,54432000286740),(1628,1324087980348203017),(1629,9371914347487110922366),(1630,119989097627488584571437060),(1631,1044961022799421613),(1632,2271793298505211346584496205070345),(1633,9187437930889862357145),(1634,14831714336),(1635,508963939276308557),(1636,6494042136800291659911),(1637,508963939276185677),(1638,116010624778388),(1639,9445858991004150366380),(1640,9408839397120100843670),(1641,10847144930335655092230),(1642,13503584176538181550119),(1643,69826370871355),(1644,8486529164447134179350),(1645,6174670865),(1646,959372835650085017),(1647,15301812329),(1648,569517103203430547493825347719),(1649,9664430112),(1650,1148555359436914863),(1651,15089828501747556081668),(1652,140204444598494),(1653,6107586640),(1654,508963937866604583),(1655,2292184663457042605729569818902594),(1656,69826371084375),(1657,544991085618315332),(1658,6308864032),(1659,1121524411662123108),(1660,1121515609998917656),(1661,1121515611743748120),(1662,30830043577577798159613956),(1663,262463237744553761983627837444),(1664,1747451633954234372),(1665,4685981958661636603942),(1666,6494015113553259995281),(1667,32038674285319895036256262),(1668,62129789796400),(1669,136905774579814),(1670,262470492037476332790507159556),(1671,549710667369995814319500083332),(1672,36573990994972750910038069),(1674,105565801316527),(1675,454896551270432813),(1676,74357498236005668642668679),(1677,8560329705974398263431),(1678,122105418783589787358388268),(1679,14610298740171107565634),(1680,262470492295739758674184388614),(1681,8117526774614708363397),(1682,74961296977421648721526920),(1683,391847256133115929),(1684,7584071705),(1685,391843405828792327),(1686,108308875436111),(1687,8707908163813708038348),(1688,4169459613797343174701),(1689,454899300049502253),(1690,117661570228361),(1691,508967238012370989),(1692,109414628261968),(1693,9076870068535266394247),(1694,108307734503444),(1695,119860593524790),(1696,972865490711109768),(1697,2150165702038351384808285639393324),(1698,468429891953074246),(1699,468430991934488644),(1700,81919790997589),(1701,1148522920823586978),(1702,571992890830938137),(1703,1000293939306819641490637570097),(1704,423386197419933721),(1705,46734613520416),(1706,47832447000593),(1707,121503618703385),(1708,572008833883758630),(1709,391851654649405465),(1710,4362567728),(1711,83570400600085),(1712,67103426606785558249357454),(1713,77380661164111952570761376),(1714,418867754385711137),(1715,270245118056210477),(1716,5369339936),(1717,7583932448),(1718,121504558620759),(1719,14905446628856040955950),(1720,12148039828),(1721,47834259185671),(1722,1153027619291521184),(1723,1335350),(1724,633902377326320781931662557332),(1725,77077470609125250426019988),(1726,9408708771287342981172),(1727,119860593524904),(1728,77378373754334914192621728),(1729,1148524019194282144),(1730,1153061707239112815),(1731,1040457421158785193),(1732,6494042131851214160008),(1733,1148524019194282137),(1734,684616416888258584),(1737,83568588406805),(1738,9445858986604560236706),(1739,8486312973522206081076),(1740,508942495712141344),(1741,1044961022799544357),(1742,70126147164355522724274196),(1743,468421095994212357),(1744,1842028325774876678),(1745,468422195505823751)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722098,get4 s2722098 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722098 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xddc27584ed0191 0x18402b87c3017a 0x250c1de40578a92 0x2f62db85da80c3) (w 0x32635986cd0639 0x23c46128c9710e1 0x15c269843f08be 0xc7611781b68537)) (q (w 0x17b43778d111a2d 0x194c18c86b3127e 0xb2c35586b104a6 0x120c1c883d3059a) (w 0x13b43a88291087e 0x34841ef83c486ef 0x12246cf81010d12 0x1d4421f8cb306ee))) (q (q (w 0x13b427580570536 0x32cc26743778a92 0x4044588751087e 0xddc14d805710e2) (w 0x13ac2768d2086ef 0x1d44659845d0a92 0x10fc1bb845f0196 0x22c21e9c0570536)) (q (w 0x117422f83d30ff6 0x10fc659829106ee 0xa6c02b85490ea2 0xa6e51b884480af) (w 0x213c1b78d871089 0x1ed42c58589190a 0x317a1bbc36900ae 0x2c7c2308845017e)))) (q (q (q (w 0x16342f6828f06ee 0x1f3c21f87b50b16 0xa443f2437780ae 0x162c21f858d0bda) (w 0x156202bc05706ee 0xf4e2bc83778eee 0x1c82267c0d10ec5 0x63428544d7948a)) (q (w 0x2e8a276cc2f0e5a 0x19c445645498956 0x1b3669a82008b7f 0x2732369c57912bd) (w 0x43c40f47778376 0x6344d047fb8216 0x22b6267845e911f 0x1df2458c4d317b5))) (q (q (w 0x134c49c48cb89ea 0x10fc26988ac91e3 0x250e6d08b5c915b 0x137c273812f10d1) (w 0x1d02097c45910e2 0x35ea4d0c86513f2 0x139c43484d313ba 0x1ffc0c2850709be)) (q (w 0x10fc2698d49025e 0x4bc02b88ac825f 0x2682097c0571096 0x22b60c284d3185e) (w 0x22b24d0c9cd0445 0x3d4269843f123e 0xfcc1c248ad80ae 0x17ec2d386490a6a))))) (q (q (q (q (w 0x292c15c85d701ce 0xc1417e88d10582 0x3fc3b188ad0ffe 0x22c442581bf025e) (w 0x15c3ce87eb08b2 0x324c52589a0825f 0x7fc101825f125e 0x22b66bc82c087e7)) (q (w 0x1c5a48fc4df10d5 0x19d458749a180ee 0x27760c281830fea 0x22b24fcc0090a61) (w 0x23441aa48ad9ae2 0x284415c8131053a 0x28de1828ba30cee 0x1fd4580c54f1091))) (q (q (w 0x210a587c2c1060a 0x1fd25edccf7187e 0x134c51b884917ea 0x181449b884c946f) (w 0x1dc5ed8391146e 0x2c3c07080e70e0a 0x2cf251bc43f1162 0x2f52587cad30b56)) (q (w 0x141c49784df065a 0x27bc42689dd161e 0x6e40d184d31092 0x4bc51b88b113bb) (w 0x293c31e85309163 0x23f41f94a378582 0xd9c62443f3837e 0x155c1f9807d00ee)))) (q (q (q (w 0x1164458857b037e 0x10bc6a348b1825e 0x10fc6c98460984b 0x181c6344c3f86de) (w 0x317e07f8cb49893 0x1d82634c75b10ae 0xe444ea836f184a 0x12ac3b98c4918d2)) (q (w 0x10fc23e8459187e 0x176a612c8b1025e 0x33644264c3f844e 0x3fc25587731892) (w 0x116461287e10eb2 0x3096458812f08fa 0x14cc298803f0011 0x17c42fa82bd0013))) (q (q (w 0xfc255861c807f 0x1164612857b037e 0x4be458812f08fa 0x24bc574826303f5) (w 0x17c652782c1074a 0xb0414e81b90445 0x73c2a048b18576 0x291c1e945418b66)) (q (w 0x137c1948796984b 0x28c405f84ec8f2f 0x139c2178cb501ea 0x19dc3e987c1025e) (w 0x139c5e087cd0da6 0x4bc3a580570faa 0x1f4c40289b289db 0x13b43eb86710da6)))))) (q (q (q (q (q (w 0x4bc3e580570faa 0x19dc3bf87c089db 0x20145e586d30b5a 0x15c3ea87bf13b2) (w 0x15ec2e987d709ce 0x4bc02b87d509da 0x32d43b987d689db 0x1f5423e84590956)) (q (w 0x13b407f811900ae 0x33f2276c12f0f7e 0x172c337477f99da 0x6fc01f86189367) (w 0x13f44654a318af6 0x31a625f84dc9197 0x324e6048a4b0011 0x358a64bc1bf08e1))) (q (q (w 0x327618288eb0262 0x19141a785a71139 0x336603b871a9967 0x49a67bc10b0e35) (w 0x16b421d4d1180ce 0x5d4658866e9a27 0x43c08587169a2f 0x34d602385429a43)) (q (w 0x187212fc25f03c9 0x14742304d498af6 0x35e64f084ec9ac7 0x18626bdc18713d5) (w 0x1ab468f4d8f8af6 0xf4e30383d29b23 0x364e1868179069d 0xb34129822f0d9d)))) (q (q (q (w 0x367e6938877132e 0x36861cc83971a19 0x344a6d2c1d119fd 0x3d41654d138712) (w 0x26c26d3c3150522 0x6344e04da9831a 0xa1413f82229383 0x1a8e351868c9b57)) (q (w 0x279268ec30f1a39 0x36b630585c7065a 0xc1c17f889d1b01 0x1faa6c0c1910fce) (w 0x36be2768c0f00ae 0xac26d8c5a71185 0x31243ad4db3804e 0x36d623e84ab1656))) (q (q (w 0x36de085810f0e29 0x31826dcc9931795 0x13f469f4dbb86d2 0x1e346c04dbd89ea) (w 0x25de06b89769b7f 0x21fc1758d931a4d 0x106c20e894c90ff 0x5bc50f441d8b92)) (q (w 0x1744133826904d6 0x1dae3b5832282df 0x12fc628494d8cd2 0x2b4c45284dd07a2) (w 0x106c5404d938c52 0x1e8a6e0c6290cce 0x29ec3d14dc3860a 0x28540988cb29b8b))))) (q (q (q (q (w 0x28be1b78a2e9967 0x236a6e3c7a30f62 0x236e16082bb0a56 0x236c6e4cb2b0f99) (w 0x186421f8dc70aea 0x28bc46d884c9b8f 0x370c30c8dc70fae 0x236c46687a291b7)) (q (w 0x29c43d148db9b86 0x18b414e8a12945f 0x284e50882370446 0x15d45098dc90fad) (w 0xd3c1aa8261145e 0x4c46e18619087e 0x284465942619746 0x9842f78dc50f46))) (q (q (w 0x35e446d87491b86 0xb04616426193c2 0xd5426e8131097e 0x15d4587823d0482) (w 0x2b4c4528d930a72 0x18145d1864d1186 0x365a46dc4590ba6 0xc8c3cb86670b8e)) (q (w 0xc1c182876d14ce 0x18a43028d8d11b6 0x278421f82610c9a 0x5ba130cd790f4e) (w 0x2514130416f883a 0x11642a442619af2 0x1076130811908fa 0x9846bc8c5f0f49)))) (q (q (q (w 0x19dc1828a7a84c3 0x236e25f8d3e8a93 0x9846bc8ba70839 0x24bc6d8897084c3) (w 0x1e9a20eca81065a 0x272a130cd7904c2 0x17c2509c2610abe 0x1fdc0df85150012)) (q (w 0x15bc2b487a70fea 0x28be3ba855f0ffa 0x116451789e10f81 0x1ff2509ca1304c2) (w 0x36043d94a2f8ad2 0x19dc303875b0f1a 0x2e9e2b487b894e3 0x187c23e84590955))) (q (q (w 0x1e646c04cb38cee 0x2e9c65985691b27 0x284c130855f14e2 0x317c6854a718cee) (w 0x2f72659c6070fc6 0x365e538843f01a2 0x35c148887f0555 0x21fc2b487e890ff)) (q (w 0x284c53886771966 0x15243e5487f84c2 0x370e2b487d29b63 0x36c46e1830511bd) (w 0x21fc2fa8261174e 0x284c5388d971966 0x21fc51787f690ff 0x9861308a130c0e))))))) (q (q (q (q (q (q (w 0x1eea43fc59712a9 0x237e13080571af2 0x1e743b18d810f75 0x15bc432495584c2) (w 0x6fc0044a139096 0x1eec42585151812 0x2194517c55f0ade 0x21544f087d5060a)) (q (w 0x29c646f826108b2 0x23f647e88d10401 0x15525d3c5c718d9 0x14c0fd4c6d8b8e) (w 0xbf40df877711a2 0x27843e94cb38a2a 0x337c3dc87991966 0x157c5388573194a))) (q (q (w 0x2cac45b48df91be 0x255646f843f12aa 0x237c4aa856b00ad 0xc1c1918ba691bf) (w 0x1dac540495594ce 0xc7443b4a718c16 0xfe446d4ba7932e 0x229446186691b82)) (q (w 0x205c314860b0ed6 0xd1246dc7ed10da 0x3fc6cf434581ae 0x29c44304d978522) (w 0x30b2538c84f108a 0x237c26f8a711b2e 0x1fac62f88de94e3 0x15cc3f44c5f84c2)))) (q (q (q (w 0x1f4c1a280571b2f 0x237c62f80570ae6 0x367e4f087d4868b 0x2152649c1bf1925) (w 0x2122517ca2f0ad2 0x11643dc8c939926 0x157c2b88573060a 0xd161a28c5f00ae)) (q (w 0x21924bbc9770fa9 0xc143dd8d79145e 0x237c130845912ee 0x1e645388be292ef) (w 0x15cc58185710ad6 0x237c1a2897700ae 0xd14581879911b6 0xd164bb80570ae6))) (q (q (w 0xd1417588770fd1 0x15c2b988df0fa6 0xc14649434592ee 0x15c42af87b9068a) (w 0x11644bb80570ae6 0x88c0298c6c868b 0x15ac3fb48db8c16 0x25de2b987fc91bf)) (q (w 0x9841a287ff00ae 0xd160e68d1284c3 0x352a22bc4c308ad 0x173c4f2432b8656) (w 0x13d627a8d7e8987 0x2f2a4f2c2950555 0x3704261416f82de 0xb7e16f830a8987))))) (q (q (q (q (w 0x34517c3851825 0x2f8e32a85dc94e3 0x1ec2609c4e70c69 0x9c46b74c5f83da) (w 0x27864f087a298db 0x2ad2515c5b11455 0x13c46684ab58076 0x332e2b78cca9927)) (q (w 0x296a1aec35d124d 0xa6405849278ace 0x22c650888b08163 0x1f9a049c0150125) (w 0x161c23247e78322 0xd6e1ad8da088cb 0x28aa52dc5771965 0x73c4a34a2b8b12))) (q (q (w 0x32ce0028cd2928f 0x217a668c3191641 0x1594647435986b2 0x2c622380b090bf) (w 0x3272049c3d10125 0x15e42f84c8f8ce6 0xd6654883588be3 0x7b43d885750ba5)) (q (w 0x137c20e4a918f7a 0x1da40f687b110d6 0x1ef430286710f66 0x2a464f0843f1522) (w 0x1cac0c7816f18bd 0x3d43a487b91382 0xcc423e8cb5140a 0x9843d283150c9a)))) (q (q (q (w 0x317c5df87b298bf 0x15bc6bc4a919522 0x36ec2304c5f90ce 0x174c4ad87d6993b) (w 0x157c6bc4cd3887e 0x334e5488cd31a27 0x27620c3c1871845 0x35e421f84610756)) (q (w 0x1d6c2b487608757 0x1c124ecc4ab1892 0x10fc64e4bdb97b6 0x242e4858bca993b) (w 0xeae54883ab19a5 0x28dc30e81330955 0xfcc0df8a31007e 0x28c662f884c807f))) (q (q (w 0x39c070813317b5 0x210c62489dd0be2 0x27645df81338f12 0x7b46bc87e1140a) (w 0x116423e803f1462 0xeac1308d130ba6 0x15a443243ab9522 0xab40d58c9d10aa)) (q (w 0x212c13082911b5e 0x27843ea81ed0756 0x1eea0f6c3ab0fd6 0x5f43b145f18756) (w 0x9845fd886893b3 0x25042c949dd8756 0x14540df8d8707e6 0x28de1d588648b27)))))) (q (q (q (q (q (w 0x2d3a548cabb1185 0x273400488db0602 0x212c42a81bf0a2a 0x36bc2af856f0ad2) (w 0x1e7422c8a370be2 0x27740f682610756 0x212c2c9885483db 0xeae2af856f0ad2)) (q (w 0x3443b284e713ad 0x164e0f68261030a 0x17c621f88f10f61 0x27040b7818f0e55) (w 0x21ac18a80f50f66 0x17c43dc87a5196a 0x10fc23e87bd09ce 0x1eec2c982610662))) (q (q (w 0x164e1808a2482df 0x88c46182410581 0x1072120cd71125e 0x15fa20ec6710c0a) (w 0x9062c982411b5a 0x1ecc20e84df1781 0x1da430c82410aea 0x7b405f86050ce2)) (q (w 0x26ca0b7c16f13c2 0x1eea120c4fd065a 0x17145c4416f82de 0x1d2220ec5150aea) (w 0x1814459459381a2 0x22ce06e81ec8be3 0x15bc3e6890b0f95 0x1efc18a87d30ad2)))) (q (q (q (w 0x157c2e987d709ce 0x9840b788b309da 0x28c40688db49167 0x1dcc0f6843f007e) (w 0x22cc23e84590956 0x157c09741ed82de 0x4be0b788b303da 0xfc21f88f10265)) (q (w 0x22cc097845908fa 0x28c421f8b2b02de 0x174c22c847d007e 0xa6a01fc16f1166) (w 0xfa097c5870b16 0x1af201fc16f1a26 0x22c2099c27504e2 0xfc6cf41ed925e))) (q (q (w 0x35e422c88650756 0x197201fc03f02de 0x139c49b8d59068a 0x23044d182b082df) (w 0x15c2af80dd05ea 0x5be18a816e8537 0x15a1d5c3150f49 0x15a21fc03f1776)) (q (w 0x158c42b48b39036 0x2abc11148c1909a 0x15c43ac48f1925e 0x24de2fb86469217) (w 0x26ce01f8cdf00ad 0xa6a4eec5730fa5 0xfc13089b30a2a 0x329401f805713ba))))) (q (q (q (q (w 0x361a130c03f00ae 0x10fc4d982611a7a 0x15c2b98d5e8537 0xd824f0c29b007e) (w 0xfcc6b8807d00ee 0xa6c05f89e10aae 0xfc02b855f1b0e 0x329413089b3087e)) (q (w 0xab201fc03f00ae 0x136c6bf4261852a 0x2554452429b89b2 0x26ce01e847a887f) (w 0x23be1a8828111dd 0x1eae31487ab1119 0x108c1d88c0717a1 0xbd43fa49e180da))) (q (q (w 0x28c60cd850a944b 0x135434484e7078a 0x206442c8b03099a 0x2abe4b187b8946f) (w 0x2aee26c84db1945 0x2d3e19c8c6d0675 0x104c0524b898622 0x14d25dfc08d02ea)) (q (w 0x177a5e0c5a506fe 0x1df25e8c231044e 0x1fa25edc4d909b6 0x19c43f684e70c6a) (w 0x1fac3ec86358da6 0x10ac2ec4bfb8f4a 0x317e0368972980f 0x1fac636c6770da5)))) (q (q (q (w 0xc425fdc7a517f6 0x7044914c9d84ea 0xbdc35d4cb58a2a 0x327419e4cd385de) (w 0x10ac1f54c9d8672 0x12f21f5c59906da 0x10ae27584450c46 0xf1425ec599180d)) (q (w 0x1aea689ccf1180f 0x23b269ec2f105f2 0x23b60d98bad06e6 0x1a243bc85b71a25) (w 0xaac1588295035e 0x111466586e89a27 0x1024404c4871012 0x13546864d4b89ce))) (q (q (w 0x3e407e84e509c2 0x36f26cfc96312d6 0x182c21f8acb09b6 0x35ba6d0c7ed1172) (w 0x2e265c48c9d040a 0x27862858cf513c1 0x339c1db83e30789 0x1b4259848309ca)) (q (w 0x15cc4b6842f12c6 0x1f943a887e90316 0x1f640c581250256 0x1dc46d04bfb97f6) (w 0x5fc4f0812a9b43 0x1f745fd8da109ce 0x1d3401f87510fca 0x33f40a780b093c3)))))))) (q (q (q (q (q (q (q (w 0x1f6c129806700da 0x349c1668c99024a 0x2c607f87510522 0x27825fdc44719f9) (w 0xd1445e4c999866 0x349e4ba8c8d068b 0x2fea6d7c3291b81 0x329c64684870636)) (q (w 0xac25fdc0ff0ea2 0x349a463c2f3118e 0x1d3a653c4e701fe 0x1d2c4f087db05ea) (w 0x1ddc5514d279932 0x195c5b785290b5a 0x18843168be908e6 0x192c49b85ef0bf2))) (q (q (w 0x27bc3b049378c8e 0x11f425689370992 0x1d24273803f0eaa 0x32643a587db05d6) (w 0x370455d493793c2 0x182c551c329087e 0x1d543a389370eca 0x24de64c8d27007e)) (q (w 0x139c4f7815712c5 0xb34027848a9577 0x2aec3b24db18206 0x1f6c49b86730ec2) (w 0x278464c874b1a4e 0x349c6368748926f 0x176249bcc99126e 0x33c49b49e18ae6)))) (q (q (q (w 0x6400e83609933 0xdfe1c1837f07b2 0xef41dd836d0a99 0x1b5636a837c8a9b) (w 0x1efa1dcc3dd0771 0x13c4ba4d279932 0x2fee07f8c8d17f6 0x157c5394db589ce)) (q (w 0x36d4653802d004a 0x349c64c87d30a72 0x5fc4c84d27926e 0x1c4449f89949b6b) (w 0x10f46d1867f0d12 0x139423d847506d2 0x10bc4b68963095a 0x24aa4cac47d0ae6))) (q (q (w 0xffc57d4da38522 0x36f636987bc9b77 0x25c63d58b5512e1 0x370e2e284fd19d1) (w 0x14e421f89950f81 0x33406087c3017e 0x349c3eb817f126e 0x1f5401f87c70eda)) (q (w 0x30b24cacc990fa6 0x136c65484fd12da 0x1f4c4ca84c909b2 0x1f1c69387d70a72) (w 0x32a24cacc99007e 0x1db44b84c2d89b6 0x30b24b8c42f0fae 0x5fc4b88c2d89b2))))) (q (q (q (q (w 0x182c6e18dad0fa6 0x1f1c4ca87d70ce2 0x25c601f8d271932 0x121a032c43300c9) (w 0x13ae2758995888a 0x139c4b1815313dd 0x31ee2238c7a9a4f 0x24dc3b28d270ec1)) (q (w 0x2a8457c493792e2 0x238a57cccf50a16 0x1384127830f09aa 0xce4286822709ca) (w 0x6141548963067a 0x349e217829105ea 0x1d2c3a6875d0ea2 0x2a8a6e2c9710ec2))) (q (q (w 0xfc3aa87470ce6 0x37143a74aa38c16 0x2a8e49b89711546 0x34f26e2cc590fd1) (w 0x272430f4dc78d0e 0x2eb606c8bac9393 0x372626c844f08e5 0x1b3a6e5c0e30e35)) (q (w 0x2fb43f44dcd85f2 0x37463b0817f1b9f 0x3fc5f5c0cf17d5 0x5fc5f687ec9ba7) (w 0x10a46a24dd58eca 0x10f42f38a3c9a8b 0x375e0dc82b8947b 0x1f626ecc4a71745)))) (q (q (q (w 0x374c3a44ddb85ea 0x377e6c787a29bbb 0x180c23c80b70545 0x18a41968bd89bc3) (w 0x37960678bee9bc7 0x1d0a6f3c92b0ab1 0x129c4e44de98512 0x186c50a85489393)) (q (w 0x29dc3224549860a 0x11b415d82c10bf6 0x15241828a8309b6 0x88c192834c8a93) (w 0x17ec3168dd711a2 0x29de1828a1117fa 0xaec10885fb199d 0x186c26d846d03da))) (q (q (w 0x29de1828a7b14ee 0x2e7a64bc305192d 0x11e42f9885f0b5a 0x34325cfc7db017e) (w 0x291462b8bb1088a 0x283c1868d84999f 0x11e26ebc0ff1ab6 0x2cc0774deb8be6)) (q (w 0x187e253861e9bdb 0x29b63158a6d1b91 0x37263dc85690f65 0x122a6f7c0ff0251) (w 0x375e07f8dd709be 0x217a27ac4fd09e9 0xb1c4394df18b5a 0x233e4678a3b10d6)))))) (q (q (q (q (q (w 0x141421484230789 0x5340a9842b8856 0xac344868115f2 0x31ec3a887db0552) (w 0x4926f9c2911b62 0x5fc3ad4df5819a 0x21ac12b8b6c9bef 0x21cc32e8d5915f2)) (q (w 0x246c18a81850206 0x11f43da87bd13e2 0x246e2148d688207 0xc25b6c17f0e8d) (w 0x1e926b4c0a30486 0xc8c21f87b3173e 0x1da43d387bd0f46 0x16ac1fa82eb0f62))) (q (q (w 0xa1c5b04b9f848a 0xbfc53381830e56 0x2d860bc87690f4e 0xa1c04581930145) (w 0x25fc17f8a670e56 0x139c3b487b90f4e 0x9142d583fb07de 0xfbc1fd8b61173e)) (q (w 0x25a2051c2450b56 0x160c2aa855303ba 0x1e9c50e8a670f66 0x16b423e87690f72) (w 0x18843de84e70cae 0x223432185ef0bee 0x1e9a051c6110146 0x28e05181dd860a)))) (q (q (q (w 0xa1c04781950061 0x25fc285872b0842 0x154a122c769078e 0x23c01884110b06) (w 0x5e40c1872b050e 0x299c3d98937048a 0x1ee43d38a1d060e 0x16b427383c70ed2)) (q (w 0x18443de84e70cae 0x18b431085f70bde 0x7741e387c50c52 0x172c60c40a38146) (w 0x23c01841dd864e 0x60c210872b050e 0x27c4283850502f2 0xbfc1838a6703ba))) (q (q (w 0x11f43b487a70536 0x28c018c4db0992 0x28e0bc8ad0811f 0x10d439581931561) (w 0x91c051850d0842 0x132414d85ab047a 0x1ee446188a507f2 0xc9e0ca88ee848b)) (q (w 0x1da41938bb90e55 0x2a0c49b43278f72 0x287418687b3064e 0x1ee432386210cb6) (w 0x11f412289f10f7a 0x1e9c12287bd1ada 0x25fc39242458f72 0x60c39243278ec2))))) (q (q (q (q (w 0x23e047824487df 0xf6c3728d1d0f49 0x18a427284e10f8a 0x1ee43de8aaf04ea) (w 0xce419e87a90f6a 0x23c0c2808f05d6 0x238c18787a4848b 0x1ed43dc8275085a)) (q (w 0x13841fdc24f0f52 0xce4283850d09ca 0x13240c282eb067a 0x1b92122c08f048a) (w 0xcf464e85d519e2 0x142c67a819b0f72 0x6142738aff1816 0x66e04782eb048a))) (q (q (w 0xcec19c827119a5 0x10b43d286e51a3a 0x614283850d09c2 0xa6c2d583fd044a) (w 0x230c32383f90992 0x1ee43da87a90c52 0x10460c28962848b 0x11f43dc824513e2)) (q (w 0x21ea047c08f0336 0x16b415480c7187e 0x19ac14887db11f6 0x165c4b184df0f4a) (w 0x1ecc5d98031111a 0xc143b589550f46 0x1da43dc87a70f7a 0x23c17585190f52)))) (q (q (q (w 0x77421b8d688337 0x22c018888d0b4a 0x299c0c1872b050e 0x1da43d387bd05fe) (w 0xc60cd8179011e 0x64c2d68bc906a1 0x10d426f872b0cd6 0x36120cdc50d0a0e)) (q (w 0x28c13785db09fa 0x182c3d98bb30336 0x165c264829b1b82 0x1ef43b588c3114a) (w 0x28e3b487b90f4e 0x28a0cdc42f1499 0x35d2018c08f0062 0x5e40c1872b0502))) (q (q (w 0x1ee43d38a671322 0x178c43540a38ed2 0x28c01841dd943a 0x9162738aae8147) (w 0x227411042818062 0x192c2cb85a70bbe 0x15cc21789ef0992 0x23c3dc81790ed2)) (q (w 0xc614080a30062 0x1e9a047ca110ed9 0x2b3c44640318062 0x1ecc2648bb30147) (w 0xfec30585ad0a1a 0x139427086690cd6 0xce4186896309be 0xc43de8629067a))))))) (q (q (q (q (q (q (w 0x1ee44c887b905d6 0x2fd2110c031030a 0x1ef431486470992 0x8863dc82210062) (w 0x884140c1851321 0x37ca018c0310f72 0x1ef455d82218f6a 0x19cc3d2847d13e2)) (q (w 0xd4601887a70f72 0x192423c8597156d 0xb042fd86010356 0x1e8c18288d70dce) (w 0x5fc12243fb8f4e 0x1d246b683fa848b 0x1ec401f8351048a 0x1ee45ce86730f7a))) (q (q (w 0x3472122c0310f4e 0xd4619e833904ea 0xbac669827104b1 0x13841fdc6e506a2) (w 0x10bc4b1891b09ca 0x1e940c287b50f52 0x18a45ce85838f72 0x40a2e5c2450f7a)) (q (w 0x17563d2864d0f52 0x56a122c2450b96 0x8e066812b0046 0x2bec0248a3d0911) (w 0x6d45f78129017e 0x1a9416c802319ce 0x135468f83c511c6 0x172e27084e5030a)))) (q (q (q (w 0xb640af80230101 0x19ae03981348bef 0x2566268c7b0129 0x1a2404a88871b61) (w 0x141204acc7b189a 0x2182435c42d09aa 0x111c24448d795fe 0x23be17986b28913)) (q (w 0x11f433989f112c5 0x284601887a70f72 0xc14373829d16d1 0xaac51ec30d0f46) (w 0x1e9c3b485eb10e6 0x88451e8d58949b 0x19cc4f887bd0ed2 0x1cac23e80310f4e))) (q (q (w 0x7543d28a110306 0x1abc52684850726 0x33bc372872b0b6e 0x13340c1815702a6) (w 0x2844122851910d6 0x10bc20487b50ea2 0x1ee43de81dd13de 0xc43d3867313e2)) (q (w 0x27cc111403188fa 0x182c2cb85a70bb2 0x1d22110c62919ca 0x2eec0188a1102fe) (w 0x1d4408187a48063 0x18a42c180308207 0x91623e8aaf13e2 0x160e27084cd0a0d))))) (q (q (q (q (w 0x334c47185f718b5 0x1a44372827104ea 0x9122fbcd6b0d6a 0xc65dd8031030a) (w 0x9164808873176d 0x22fa348cd930061 0x1e840c1801f0512 0x360400d8011002e)) (q (w 0x1a464b1869093e7 0x3592508c03113e6 0x10bc2828a3d82ae 0x13345434a4d92c6) (w 0x1f5a541c50b0a0e 0x28443398b03149a 0x28460188cdd0662 0x2a1e0188a4d1b25))) (q (q (w 0x3374543876d1b01 0x3644764a878062 0x141c51b884911db 0x53c2154a3792c6) (w 0x2eb46f9809502ae 0x29341488aff1092 0x31ec1988751146e 0xa446d88a871422)) (q (w 0x2f656480bc829f 0x1f6c0d68d3d152e 0x25406c8bad11a6 0x2bfc5508a830dca) (w 0x6b667a8a310522 0x17842cd8c9b0cb5 0x29cc01385250a4e 0x13341e2809506e6)))) (q (q (q (w 0x21ac57f840913de 0x53c3e587d30857 0xc466e87511422 0x1a444b18b02829f) (w 0x19cc3f646918662 0x27ce018869113e6 0x372a508c7711b01 0x17ac2424a3181d2)) (q (w 0x352c68982ab009a 0x1f84476815702a6 0x412204c40915fe 0x221c34c8485009a) (w 0xaac36485eb052a 0x21ac0ab8153099a 0x10244f741058ea2 0x27cc4f387e90ea2))) (q (q (w 0x33740a787bf029e 0x9ec3f7414f8062 0x1b0c104820d0ff2 0x31ec04a8681078a) (w 0x142c218842319ea 0x141c26682911b62 0x23b451287da8413 0x662104c20901b2)) (q (w 0x614400420d831e 0x36dc0758c2e8813 0x7b234cc7c10e62 0x221e3cc87d311c2) (w 0x1fc0c781990412 0xfc4b184310e7e 0x10840a787510062 0x366466942098a16)))))) (q (q (q (q (q (w 0x289637289f386a2 0x2022104c20913cd 0x8452e80f50716 0x1a6426480eb185e) (w 0x10bc52685050f82 0x1fe43fa87fd0e62 0xc43a881850306 0x1f62404c209029e)) (q (w 0x8240a78809030a 0x23d42bb8852829f 0x8260cc8a67119e 0x1a44144807f032a) (w 0x10c421087fd0e7e 0xc44b187990a16 0x3643ed4691829e 0x2540cc888705ea))) (q (q (w 0x1cfc1e2807f031e 0x10c4266869110b2 0x33d44b184210846 0xc401f850b0a0e) (w 0x82443341998ea2 0x360c144807f0842 0x28f43cc873f0a0a 0x8260c18179149a)) (q (w 0x23d410081d914cd 0x7743e685770d23 0x35f4144807f0fae 0x8243e9876d0e5a) (w 0x60c0a7803119ba 0x180469142098332 0x1a642648383102a 0x10bc52685050f82)))) (q (q (q (w 0x6140c182090ffa 0x6660a780310332 0xe2c67785890209 0x1d4415585eb090a) (w 0x13340ab815310d6 0x1efa082c42f0a0a 0x4143ec803119ba 0x4644f381850fd2)) (q (w 0x4160cc814f0a32 0x1f4a0a7c2250489 0x341400f415399ba 0x4400b81a3034a) (w 0x8945db41998036 0x826186889d10e6 0x1a420a9c1530ff9 0x9162bb807f0512))) (q (q (w 0x1a02080c1011979 0x31c2a68691808e 0xb2c1298dcd0fb6 0x246c68f8101059a) (w 0xa4427084e509ce 0x1ff4217854d91da 0x20265818d928d33 0x139c430854d1099)) (q (w 0x1e4c2a68788902b 0x202421788151b06 0x41427387510322 0x1a643fa48158062) (w 0x4143a888150ff2 0x33746be87d68d33 0xda46f5866e902b 0x14341db85ad0992))))) (q (q (q (q (w 0x1fdc217839110be 0x18a4672832d02a6 0x1fd440080eb03da 0x1a6440a87750f82) (w 0x41427384df0062 0x1b9468e833882a7 0x34cc34cc91b05ea 0x162442f884e91eb)) (q (w 0xc4c1878998946f 0x23d2526c88b059a 0x297614884e109ca 0x1d4452e8d271091) (w 0x87252ec153020a 0x297410ec5870b12 0x212442c88f494bb 0x13943a88a5d085e))) (q (q (w 0xa440a9810509c2 0x1ae412b8b8291eb 0x28de51b885f144e 0x1b9452eccd306a1) (w 0x246c51b4a879236 0xfc4438ce510a6 0xfea51bc6290ea2 0x1d441fdc42f1236)) (q (w 0x2b5427084e5155f 0x139c26f8a37085e 0x1394270815311ea 0x28de3148031020a) (w 0x28dc42283fb1091 0x138427287510c52 0x2a1a51bc153020a 0x219c3d081ed0496)))) (q (q (q (w 0x28dc43087d711ba 0xc401f815311ea 0x138427284e70ea2 0x359c34c4153820a) (w 0x1a6614887ef05ea 0xdf2404c8090ff9 0x23d61dd83b70052 0x120c1c88cd50599)) (q (w 0x1b5c3888cef11ea 0x13942738d1f0d72 0x162451bc42f09c2 0x10bc28684d519de) (w 0x139c3a8803f1012 0x2a1e28c84e109ca 0x1a62558c91b146d 0x1384272869990b2))) (q (q (w 0x1c4418786b2956f 0x120c1c885c31116 0x177c1db827104ea 0x28dc1f483e30bb2) (w 0x2b5414884e509ce 0x2ade28c850d156e 0xfc55b842f0d31 0x2a1c27084e50ea2)) (q (w 0xc408281530522 0xe8c6db8cac950f 0x3394120838306c2 0x22b40f685f51262) (w 0x3ac2ab8629057a 0x1f043ba8801037e 0x24c41c889188747 0x6fc67288ad10a6))))))))) (q (q (q (q (q (q (q (q (w 0xfc3e988e1110e 0x18a45574ab78c52 0x20541d18ab715aa 0x137c2738153150e) (w 0x41427284e108fa 0x1ce41064aaf8062 0x10c43e988870e7e 0xfea106c421085e)) (q (w 0x219c0df82bd0bf6 0x2abc43087d711ba 0x2a1c40a83a3041a 0xfc23e81530a32) (w 0x139c26f87510062 0x54e08284e109ca 0x1fb43ec86731421 0x83608284e70062))) (q (q (w 0xeec6418d911971 0x217c51385110b66 0x17b21fdc42f0722 0x147c28d8cf308fe) (w 0x176416d82930552 0x9d419c85c311c6 0x1c443f782f504e2 0x1d441fd891b0d72)) (q (w 0x41427084e509ce 0x1f842178ad502a6 0x146e0a9820d0fd2 0x1f9467283fb0fc5) (w 0x3ac6b881ed0fc2 0x1fa431487510f7e 0x41426f81530a36 0x41427387ed0062)))) (q (q (q (w 0x1b5c68f451b82a6 0x16ce1db83e311ea 0x154c2d6891b19dd 0x1f8c28a85770c16) (w 0xe4421785190ea2 0x143456a85b30712 0x13842728751007e 0x4143f4842f0a32)) (q (w 0x146e01881530a36 0x1fb239cc5b30a19 0x4140a9851b09ce 0x146e0c287f482a7) (w 0x347c34081010911 0x23ec1db837306da 0x1e346c544898722 0x2a2c35c485f8fee))) (q (q (w 0x75433786ab0b5a 0xb341658253061a 0x2b5426f84830726 0x32cc34882cc910f) (w 0xdb468f86ad0202 0x221c1db83bb06e6 0x2b54244885f0c16 0x139427387511012)) (q (w 0xc40c2862909c2 0xa4408281530a06 0x1e246c5851a8d23 0x146e0a980310d22) (w 0x12240f68ce510bd 0x1f043ba87f901d6 0x140c26f87510fea 0x146c27388150c52))))) (q (q (q (q (w 0x146e018810502a6 0x18de6b980470c6d 0x146e0a981850a35 0x1a3433f84471189) (w 0x177c04c844780e2 0x202456a8a3707ca 0x23ec1db83bb0052 0x1d44018803f0722)) (q (w 0x54c28184e70232 0xa4428d8519020a 0xe242418de68d23 0x14bc0d18220910f) (w 0x221c1db836918c2 0x14542bb860b1012 0x137c018869110be 0x4140a9850309ce))) (q (q (w 0x54c0c282910a36 0xeec01484468443 0x1d441c888fb076e 0x20540c283a2888f) (w 0xc423e851b0442 0x4140a984e709be 0xe8e06387da8443 0xb2c1298cfd1b9a)) (q (w 0xa442418393059a 0x1c402382cc8a37 0xdb468f868f0202 0x23b428d83b70776) (w 0x213424482910306 0x140c273822110c2 0x4643a8810502a6 0x2962080c153030a)))) (q (q (q (w 0xedc1dd809907ca 0x1d0a244c391088e 0x122442b82450306 0x20046c08b03146e) (w 0x4643a88031007e 0x1e8443081530a06 0xa4408284e70442 0x54c0c281010a32)) (q (w 0x40440a84088203 0x41427380310442 0x54c0c2820d02a6 0x4166b58a248203) (w 0xa443a8854d1561 0xfc4b1842f043a 0x37da0a9c1011ba2 0x8360bf8183088e))) (q (q (w 0x54a110c3911bad 0x2a8c6e8842f041a 0x122a0a9c101054a 0x1f3a106c50b0762) (w 0x832204c7f911d6 0x836340891b1a3e 0x1024244c0250182 0x49409480bf1a56)) (q (w 0x36340bf80ff0ea2 0x1934080803102a6 0x10264b1876082a7 0x146e3a885830209) (w 0x1d82204c1010811 0x1d7420484e50a36 0x1222204c10102a6 0x34ac3a8812910b2)))))) (q (q (q (q (q (w 0x102407f8bef0252 0x10bc56a451b82a6 0x34ac28d84890a9b 0x102407f8bef0252) (w 0x54c0c281530ea2 0x1d440d6876082a7 0x4040a9876509ce 0xa24104834a835b)) (q (w 0x2a843b083270326 0x33d40d6874b060a 0x1d1c3a787510062 0x54c3b284e70eba) (w 0x11146dd41ad8202 0x122c243850b19ea 0x2184244420991ae 0x34ac012820909ce))) (q (q (w 0x6b407f81250252 0x1d6a0d6c1530ea2 0x139c1528937119e 0x82608081530eca) (w 0xd2c186814f1139 0x1d841f7886b0512 0xc4104874b060a 0x1d3c0d681790ea2)) (q (w 0x1d94273875d0e8e 0x6b40bf810102a6 0x1d642158760829f 0x14f43ad816f0aee) (w 0x3564439865d090a 0xc43b284e7062a 0x4040a781530ea2 0x2184695848882df)))) (q (q (q (w 0x3fc5f789050252 0x54c0a7816f0316 0x4043a6414f8ea2 0xfec39c4153829e) (w 0x14fa0b7c42f0722 0x37420d6c5e708fe 0x53c3df810112c6 0xc9e4b188528413)) (q (w 0x19920e9c1d30f1d 0x120c67380270ea6 0x33c1fdc1250256 0x139468f83c50d5a) (w 0x1ac41fd440989c2 0x34c061817087f7 0x1354204417187f6 0xfee0a98209029e))) (q (q (w 0x11fc0d68c750a85 0xf1438881710bce 0xfec28684290d72 0x138427284e7029e) (w 0x1f943a881530412 0x53c104816f029e 0x162c642416f807e 0x1d443df816f0b12)) (q (w 0x40455187e3029e 0x53c3f44101829e 0x325c53d416f92c6 0x19cc18288b91502) (w 0x5c626f87ed0fb2 0x17dc13a84c90b95 0x24bc62d833d0496 0x139408082a505d6))))) (q (q (q (q (w 0x1dc43f2815309c2 0xda447c4209829e 0x165c52f85210356 0x34d21fdc5110c92) (w 0x10b4060848906b6 0x941fd84c90a1a 0x13840928129017e 0x1e1c10485110fca)) (q (w 0x404273817102a6 0x8260b78031029e 0x1ae41bc859915ed 0x3e433286ab0cfe) (w 0x1444104848301fa 0x54c0b784e109ca 0x25b207ec14f0fca 0x3f421783910b66))) (q (q (w 0x5c401f87e50fd2 0x53c080816f09ce 0x1fb431481530062 0x1d440a7816f09ce) (w 0x170c6b5891681fb 0x9c432485970bb2 0x10bc4b682590992 0x1fa427084e50fca)) (q (w 0x18a426f8ce5125e 0x1f6408087710fda 0x139c07e87e31b42 0x1d440a9814f02de) (w 0x15ac07ec15302fe 0x1e6459f843e8203 0x2a8c3ad414f90a6 0x3f42b9814e82a7)))) (q (q (q (w 0x85c6df414f8202 0xc4339814f09be 0x1cfa0a7c10102a6 0x10c466f816f848a) (w 0xc4429850b0f32 0x15cc080815301fa 0x15cc433417181fa 0x53c0b884e70413)) (q (w 0x15c43fa414f81fa 0x3f40a7897682e3 0x1f3406780b0829f 0x4644b881010fc6) (w 0x329407e4101829e 0x36404a83c4829f 0x108c2428dc5088a 0x1d4407e8859075e))) (q (q (w 0x142c67a80fd0ae6 0x25607e8d970202 0x1fa210bccdf01f9 0x13842b987510d32) (w 0x40407e809509ca 0x296a04ac0fd13ba 0x32942b987fd0f32 0x155c66c83f28203)) (q (w 0x9162af85730ec2 0xc0414e84690c05 0x219c314860b11b6 0x91465385730f32) (w 0x145465a8cbf0a62 0x85c0df814f1b0e 0x365c07e855f0062 0x5ba04ac0fd012a))))))) (q (q (q (q (q (q (w 0x25dc0c185730f32 0x53c10b81011546 0x61404a80fd0062 0x15ac42b4031812a) (w 0x1f5c0678594812b 0x36cc09540fd8eca 0x53e5608cd28203 0x1db20b7c8dd0ec9)) (q (w 0x2ab4522421793fe 0xc0626f8a3a848b 0x26821adc0ed0e45 0x1b4593437981c6) (w 0x2fbc5608a5c875f 0x2b0c40c43fb82fa 0x283c16385448813 0x10b614489de8857))) (q (q (w 0x111656089cf0d0d 0x14d211fc63d047d 0x7f2234c1c50706 0x7743fe447f84c6) (w 0x146e01887ba8913 0x122627384890fed 0x162e018861f0f75 0x27c43dc81dd0f79)) (q (w 0x19c42d9c47d0f66 0xc42c587bb0b97 0xc544c1458b8afe 0x1e8c2c58ddc8bef) (w 0x27243a4458b8f4a 0x162e2c580310f76 0x33a452285ad0359 0x3fc0d6c48b09be)))) (q (q (q (w 0x162c1c885b30f4a 0x11d22c5cdc90a36 0x18742f988cd0c7e 0x146a2d9c0eb094e) (w 0x162e3d9858b0b96 0x23c22e5cdc30535 0x1ef42e587ab1b5a 0x162c28d8aa30ed2)) (q (w 0x146c3038c788b97 0x172e2ea85cb0b16 0x18045248c351571 0x3ac25382c10576) (w 0x18040e48c7c8bab 0xc2431f88a708f6 0x72625380eb0baa 0x16ca1d5c3ab0f79))) (q (q (w 0x1e467b41c98392 0x2ebc518813f0272 0x63c09c4665831e 0x172c33881028d1f) (w 0x251428d41038a36 0x15243d345cb8206 0x146c2e581031546 0x37643d345498b16)) (q (w 0x162c28d86070a92 0xc6432d41038206 0x139c2fb451b8c4a 0x15362a688588a93) (w 0x2b522c5c67506a5 0x172e42c842f0ade 0x1dca348c5690519 0x10f424f4699894a))))) (q (q (q (q (w 0x1d4e48a845e8e73 0x77a3b8c1cf1445 0x17e2aa855300be 0x1e3e1b7856515ed) (w 0x1eae3f880310fe5 0x20260948b470775 0x11403682911835 0x2056092812b0556)) (q (w 0x217e15582910fbd 0x180a443c3150fbd 0x1f22453c1a70352 0x1eb245cc7c7007e) (w 0x236e01f88c58062 0x1c1a476c06f0e69 0x1eba478c031007e 0x23b409548f991b6))) (q (q (w 0x245601f87ae91db 0xfc3c049178f5a 0x251606e87da926f 0x25c627485b50cb9) (w 0x32524c1c5691a8d 0x239a4d0c5c5073a 0x148a1ccc1d10732 0x12cc45541b18362)) (q (w 0x19243148678939f 0x1b4539464b8c96 0x33bc2ce83e516f6 0x277e271842f0bb2) (w 0x27c631682ff1911 0x117c022802906b9 0x2846092812b08c6 0x4a402380490a85)))) (q (q (q (w 0x2bac19d47918f22 0xa5c0238cfe9463 0xb2c1678df50252 0x125251bca9d1462) (w 0x1f72524c36306ca 0x1fca52cc7df007e 0x16d42324a5b80ae 0x1c3c2d14a878b6e)) (q (w 0x19c436945a38d7a 0x2ab627381dc9517 0x1cd2557c5750a65 0x2a3c2454ab1831e) (w 0xc144584a0f941e 0x234417e857c9163 0x1562547c1f903fe 0x22e255bc1a50352))) (q (q (w 0x1e1255cc7c90062 0x6945284abb807e 0x15bc6334a518352 0x9bc13b81989587) (w 0x2b56299878895a3 0x1e3457bc5790e05 0x2c0e2bd870295ff 0x2c9e00b80110036)) (q (w 0x16bc2bf8ad11a11 0x2bfc2af87990a72 0x1294304861d164e 0x6c00880170f42) (w 0x6946dc8a1e95a3 0x1a645684aff8432 0x5c008801b0e2a 0x2b442a4878495a3)))))) (q (q (q (q (q (w 0x5c3ce87151aee 0x130a2a4c01b0022 0x1c1a593c6050ce2 0x1e1401f867118f2) (w 0x152438b860515a2 0x4400b801b0e8e 0x5c1e945498f3a 0x1e3438181a9034a)) (q (w 0x1d1c3ce8ad10a92 0x152600b80110036 0xe1a568c44d114d 0x2dd43b44b4786fe) (w 0x10bc68483bb04de 0xdda5b0c1a50346 0xdde0d481a5002e 0xf7a5bac5770e05))) (q (q (w 0x18a456843df87c6 0x2e0e314866e95a3 0x1e225cfc3150e3d 0x6c5cf4bb38aee) (w 0x22aa5cfc0170022 0x69c63e4bb7980a 0x6c4784bc98346 0x15262a480170022)) (q (w 0xe1a5b9cb7d16e5 0x18345684b7d986a 0x302e0c28c3095a3 0x1c7c17a88930f42) (w 0x5c00d80110e0e 0x4400d87150e3a 0x2f243b64c19802e 0x4400d87071832)))) (q (q (q (w 0x35c43b64bc9802e 0x229c21e89d29833 0x2f2405f860d0c52 0x5c008801b0e3a) (w 0x9bc0c081989837 0x1e8418a8c210672 0x1da404782eb1836 0x6c00b871f0e2a)) (q (w 0x1d1c2a48c190022 0x60622983d8811f 0xa4406580df084d 0xa446068bc89833) (w 0x1c542a4808f0e3e 0x1d1c00b80110036 0xf641d38c92811f 0x110c0834549802e))) (q (q (w 0x10c403087469793 0x7441ca854480c3 0x306e221845e981b 0x52c0b94c318196) (w 0x87c00d83d109f2 0xc3404787470322 0xbe41b588e2987f 0x37426987db08c6)) (q (w 0x12c43d083190636 0x1dec61f83d90a92 0x238a1ecc5390f26 0x1dec2f384410de6) (w 0xb4c117895b0f26 0x37414887db055a 0x243c1ec83db0ad6 0x6c008871d0e8e))))) (q (q (q (q (w 0x3cc09c43d9802e 0xa941ec879d094a 0x6c38e808f0322 0x1d1c008890f002e) (w 0x15ac1dd43d988b2 0x6c22c80f28a93 0x1a12079c2a50022 0x6dc1ae86a105ae)) (q (w 0x8bc1b8836b06de 0x14ec3ed82ad00c2 0x207c2b584310a92 0x305409a84a500c6) (w 0xa443c9801f01e6 0x64438e81cf03a2 0x443a3890f011e 0x662030c01b002e))) (q (q (w 0x306403080970512 0xf644a4876903a2 0x18604787470ef6 0xe9c1e884191ac1) (w 0x87c00b801b0926 0x3ce0c189b0812f 0x1fc24b801f09be 0x1da409e8bab012e)) (q (w 0x14e4251844d0322 0x6c0088747011e 0x243c0308707002e 0x5c008801b0e3a) (w 0x7dc38140618e8e 0x187c15582eb06aa 0x6c00b82910cee 0x4f409c80bf0022)))) (q (q (q (w 0x1e743a3808f094e 0x23c3a381910062 0x6665568798812f 0x1e842d7855f1239) (w 0x1d1c253808f1212 0x5c008801b0e36 0x7dc018881e83ef 0x3d400b80110036)) (q (w 0x7a04bc061012e 0xa2403187991432 0x1da40fd88fd0722 0x5c008801b0ad6) (w 0x23c10f81a50346 0x24240cc87a083ef 0x25c0fb879d094e 0x25e030808f0e8e))) (q (q (w 0x25c3c0803f00c1 0x25e26f849480c3 0x4400d80610e3d 0x85c0474061802e) (w 0x137c56b406180c2 0x1c142b289528333 0x31e43c087691b1e 0x4400d86050cea)) (q (w 0x1841c68423002e 0x22d20fbc08f0e8e 0x7e413787990b62 0x18c38181a50346) (w 0x6c0fb881f0a92 0xe3421180170022 0x28743cc41f780c2 0x1c6a0fdc53f0bc2)))))))) (q (q (q (q (q (q (w 0x5c008801b0ad2 0x1e842dc84e903f6 0x186030838d03ee 0x7de0d481a31281) (w 0x8645938b0d1679 0x7ee198808f0316 0x173c2e683c70b56 0x864109857b0af2)) (q (w 0x320c45542138ed2 0x17642cb81fa843f 0x7ee29c856f085e 0x2c8435e893f0a19) (w 0x62c3c9877b11e6 0x9d42d78331011e 0x16bc18a8d090bb2 0x28721c6c569085e))) (q (q (w 0xe342748bb10bc2 0x15a42d78d0904e2 0x68c2cb8534871b 0x2b7438e43d98352) (w 0x19543d088f10c52 0x6c008881f0b5a 0x124e18684df002e 0x14ee3c9877b1155)) (q (w 0x173c5b0894b1765 0x1e0429d83fd080a 0x18a43068ad10cde 0x12cc26f82190f42) (w 0x1da4186818b12c6 0x10bc2b985d907d2 0x1c74198808f12da 0x5c00d801111e2)))) (q (q (q (w 0x1dec59983108a77 0x9d41f4853b0f26 0x10bc2498d090bb2 0x23c4b6818b12c6) (w 0x4440f85730662 0x4aa249c0170036 0x334a29dc12513b6 0x15263c9877b0dca)) (q (w 0x2b44382894b0f01 0x17643d0836907b2 0x102c20284e9180a 0x10bc00b80110036) (w 0xf6426a854887b3 0x1e6c13888f10e3a 0xce44b1896d0966 0x5c008801b0ae6))) (q (q (w 0xf66198808f0316 0x15741ce818116a1 0x69400b80110036 0xe3438f41818352) (w 0xe3600b80110036 0x84c07f837709ad 0x33a4453871f087a 0x139c3d086050c52)) (q (w 0x5c008801b08fa 0xdde26f8331011e 0x68c10981fb15a9 0xf1c1c285ad0352) (w 0x19c46748ad115ea 0xddc38e84df0f42 0x6c39083d90f3a 0x1c841c680170022))))) (q (q (q (q (w 0x7ee00b801b0022 0x4400d8af70aa9 0x84e0d481a5002e 0x5c008801b15ed) (w 0x17c424688a6871b 0xe3455b89930c52 0x1c7430481fb0426 0x5c008801b06ee)) (q (w 0x142c1ec879d0432 0xcc4047818b085e 0xe94330866c83f7 0x264c22681a9034e) (w 0x8640d483a5156e 0x13ec5ea41a78c0e 0x124c1868b9f0f42 0xf4c381421383f6))) (q (q (w 0x4400d878d0426 0x124c0d481a5002e 0x2c9c3d0421383f6 0x7ec1868493173e) (w 0x7ee10c82130a72 0x1e72109c103126d 0x6c478810307a6 0x6a40d280170022)) (q (w 0x1c1c1c8878d08fa 0x6c28c88710916 0x25a21bbc0170022 0x5c57f8a1f083a) (w 0x28ec390438d834a 0x5c008801b071a 0xdde1bb878908fa 0xddc1ecc8f1103d)))) (q (q (q (w 0xdde00b80110036 0x1e74636838d0425 0x5c008801b11e2 0x1843c6821388fa) (w 0x7ec3ba837701fe 0x28f439943779aee 0x258c28284c918d6 0x1c743838d77085e)) (q (w 0x5c00d801106ee 0xddc5b6896286ef 0xe2448c853486ef 0x134c282438d8b4a) (w 0xdde21783770927 0x135e35986c104f1 0x1da22a4c09904f1 0x69c1c245b99b1e))) (q (q (w 0x15a40fb85330f1a 0x6a40d180110abe 0x264c5ba8ab6834f 0x2f0410c860f0302) (w 0x139c38e81a90346 0x6c00883770f42 0xb4c35941f7802e 0x85c3ed88850d82)) (q (w 0xef4090811f04f2 0x16741f2896b1312 0x33bc4f0894707d2 0x10bc3c9877b116a) (w 0x14646bb81fb0eea 0x15a41bb84e909c6 0x7dc39085af00c2 0x1e8400b80110036)))))) (q (q (q (q (q (w 0x19dc581866c823f 0x139c38e811f0f3a 0x5c008801b0f42 0x47e1bb81fb0eea) (w 0x84c3ce8329164d 0x86456887850062 0x2784668846483ef 0x16bc5e7881f0a82)) (q (w 0x10bc3bd87210a22 0x1c7427484e31aee 0x1c142b787a109ce 0x1dd41bb81f7023e) (w 0x5c008801b03f6 0xc6418d84648427 0x75210cc65913c2 0x85c3578949008e))) (q (q (w 0xf6c1c48b330776 0x16dc32a81810aba 0x6a40d282190b5a 0x35dc21787930ef6) (w 0x1c142b784e909c6 0x229c3108539023e 0x1c7422682130c1e 0x1dd40fb87a109ce)) (q (w 0x6c008837703f6 0x2f3c3ce411f802e 0x1e84273871d023e 0x5c008801b03ee) (w 0x47e1bb81fb0eea 0x19dc5c689bf0e45 0x1e04382836f0eea 0x5c00d80110e3a)))) (q (q (q (w 0x47c1bb81fb09ce 0x1e845598aba83ef 0x1e040fd877503ee 0x9468641f7823e) (w 0x24e44c084431996 0x301454f87930ef6 0xef44a5804906ee 0x6c382836f0ade)) (q (w 0x47c3c080170022 0x2bec64f4213885e 0x1b7c1cd806100da 0x84c28084d10dd2) (w 0x252c60283bd0092 0x7dc40f8057153e 0x6c382856f06de 0x1e4c3bd80170022))) (q (q (w 0x1e041bb8d77085e 0x18242dc41f7823e 0xe340c042138cee 0x134c3c041818aba) (w 0x68c0c04219823e 0x13ba0c0c1a9034a 0x1bdc0c087210b5e 0x1dec67786b90b5a)) (q (w 0x14641bb842f0f26 0x6c008871d03ee 0x1845a24181802e 0x110c09080250cfe) (w 0xedc22e84630092 0x15c3bd818106d6 0x15cc21782190a1a 0x1e820c0c11f0f02))))) (q (q (q (w 0x1e820ccc4e90332 0x6020d2c4e31566 0x15c38e81a50332 0x4408f87810ae6) (w 0x1dd41bb80170036 0x2a64677418183f6 0x13a42d781210bb2 0x183439087a100c2)) (q (w 0x1dec0d281810c1e 0x14641bb81fb0eea 0x10bc10c850d03ee 0x6c00880570e3a) (w 0x47c3c08573002e 0x5c008801b103e 0x6041098aba8303 0x47c3c081fb0eea))) (w 0x18183ee 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,32040223829836485148057604),(4,8560320698774942154901),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(17,270233571573309445),(24,14295179351),(25,619042261483807790925434208406),(31,712789),(40,999917878961578119),(41,1040433780048076967),(43,66527433515093),(47,74357719601440902301991080),(48,10939588632),(50,508963937195270151),(53,508963938873499696),(71,12886237208),(73,999912927468396679),(74,1144040757646008425),(75,9076770979996205891679),(77,972869339471618183),(81,77380661285667906863824976),(88,3763527634444456501268),(90,7342691439533838475398),(93,12081062043),(94,4685981960860726648879),(100,32038895686787773938122796),(121,770065),(126,9371756720948718870564),(128,2213847997219260760069),(129,125358621130839),(130,279806488733480980127232221216),(131,84023517582450822507331602),(143,14295523441),(151,125351507066965),(153,15089945617330784911409),(167,262463238002875734109953630214),(169,810731502656217112),(178,7674638251220450508936),(183,9371617095063800545304),(184,1026926276277772352),(189,1677901841),(192,10939670537),(195,35735805788177),(205,108309479489544),(206,35738154827801),(207,140204444410069),(208,9187523500931043066009),(210,968380033696260187),(211,9187509991230464204905),(214,77078207947412309178630166),(216,3984965149814423920645),(218,1315079681447600132),(219,1315106069726666756),(227,71335183677961894102401192),(228,77682671415726457008488601),(229,3837377681477190918176),(233,727945317164594566679901880326),(234,1324114368627269638),(238,572019281996005463),(239,95668787273862),(240,454910297111961625),(241,126457663250599),(242,126455515504774),(246,815247201408401556),(248,136904768675993),(251,15302156401),(253,10939670593),(260,139646433435753),(262,2150150839502369435457427888717828),(263,1806001728584532012),(267,12953346100),(270,7181500496),(271,171519927308717828010754015798873943457824),(272,77380660763244850986803225),(273,102266259734690),(283,140749636509869),(287,77682044230938697873653928),(288,1148555360443424943),(290,463918594536169494),(298,30239925592079),(300,75564800210649976077156384),(303,126455716831366),(304,29139474219027),(310,1153027619626958993),(320,69826572378177),(323,869296994543485073),(325,999917878962077849),(326,62129789829224),(333,121510330745000),(337,102266662445202),(339,31435797966661147397955637),(346,4169432579004164341805),(362,33539064520742),(363,441397847553171511),(367,864796144500637868),(370,810731501515096085),(371,136904768676053),(372,1040449722765156487),(382,1031430430090764457),(384,122602459422742),(385,77380661164108104280064160),(392,14905541226988472623148),(398,1315106070867517444),(401,1148524020670759074),(403,126450683068448),(405,140200551743650),(407,572024230267854903),(410,968361891083747464),(411,508942496182009901),(415,508963389050642457),(418,574473998380395573308752715798),(419,1472713363241877508),(420,8117540287059636330629),(424,122105677222655503660146720),(427,80273342496835),(428,123314603033276678683533360),(429,64381978300462753186365464),(430,32039670540121858879045636),(431,216060880781411),(432,887298196832829572),(433,896305396087570564),(434,950348591616016516),(435,124804368744580),(442,262473817100029646078455365636),(443,10939670622),(444,628937921492556288231935606910),(446,11953940565911115702276),(447,1031444175731146949),(450,116561924366468),(451,125358017388676),(460,463918594066161671),(461,12027736550504854511622),(463,74357129229057803783684231),(465,32989040254995),(466,1121527164670107874),(467,126457663250566),(469,139649251549247),(471,468429891281559557),(476,468418896635412488),(482,15053020595190753755202),(484,923326993851793540),(486,6936790980428728860757),(487,932334193106534532),(489,75264155684703894810968198),(490,986377388634980484),(491,4169450606598088564753),(492,1116972980930379863),(495,57180846399558),(496,6778691604),(501,508962289404715020),(503,83572547657752),(505,1044961019779424392),(509,2292174748450641606618551584735238),(516,69825968529475),(518,1153058958325850293),(519,10810269458237556883522),(520,7584071745),(526,1148554809681158351),(531,1744450652739608897723787269685252),(533,33249297426088228964261943),(534,869299194304995473),(540,1712272),(541,1071984270166769830),(543,1148544913338015906),(546,14942159954874007175174),(547,31435871731116694447521808),(549,14351972260597132320786),(555,1004420378876600466),(562,279807395833728110513388732462),(564,8707894651364685815941),(568,135802303979684),(575,72241877799447149084442760),(580,1035933475935019072),(585,6308929616),(587,999917878962077846),(590,32989040255001),(604,14757823148216879308818),(606,508967238012543053),(609,9445881518899636715694),(610,752170961121763381),(615,1116976278525354005),(619,32038895664264827462058000),(629,69825095983126),(630,761165517469425716),(634,140202699489448),(639,554003234286264358),(649,213861857525859),(651,15436906723),(653,69825297080375),(669,14647012062339507888148),(672,4169432591651031146543),(675,140204444549313),(676,91880723694654925561929737),(677,972861642219069576),(678,876648),(679,7583998017),(683,1031423831812808851),(685,1026939476591943827),(705,6107619360),(706,468430992873914404),(709,9408960980014710784160),(711,468429892288667684),(712,5704785973),(713,92369177976853),(714,35737684967444),(719,1639371844329701452),(720,1639371844329504812),(721,32947139744644019507281964),(725,130307430383788),(729,9482747977751569277081),(735,140204444451004),(736,13503584177088541343790),(737,13503584176538181550126),(741,876645),(743,131407076245678),(744,139654017433774),(745,17114800360),(746,9187505486533003485337),(747,7121289985950399873177),(763,4685936917166730780727),(777,14831984672),(783,1153058409375506585),(787,1837537925454839866),(794,75264155427928890082246681),(795,391843405627465735),(805,1117022464725483708),(808,13745237663752),(816,9482775003198496850098),(817,1179729),(818,972894627769229424),(821,5903647236803349586055),(822,1153058409375523029),(829,1751936540138848260),(830,25994340200031293565616132),(831,1769950938648330244),(832,1787965337157812228),(833,67626139820052),(834,1751958533056086060),(835,1823994134176776196),(836,1842008532686258180),(837,959366236768223379),(839,972861642219094161),(840,62129789829223),(843,3252503),(844,140204444410009),(845,3350807),(849,2400521),(850,3252517),(852,3350821),(854,3252519),(856,3350823),(857,1769972931565568044),(858,14352044320389790793794),(859,1783483730447679532),(860,14499618272979467206722),(861,1819512527466643500),(862,1842030525603495980),(867,11252991316006586122306),(868,14794766178158820032578),(870,70125593671962976278880422),(871,38085074315869460290191404),(873,140754200354985),(874,14315123807345938309124),(875,3252549),(876,3318085),(877,3187015),(879,3252551),(880,3318087),(882,14942340130748496445506),(883,959370086871089305),(884,14610298737421724516418),(885,15052948535398095282194),(886,218259904036963),(887,224307217989731),(888,1121518367436087446),(889,468430992672546863),(890,3285359),(894,3318111),(895,7969754636150751002757),(896,80273342496875),(897,92368775725188),(898,1026900988382969956),(899,954843394345042004),(906,864771401797632064),(907,1143994578694602878),(908,15089819494548301324294),(909,80273342496880),(910,963850593599782998),(911,80273342496822),(912,1035908187637710950),(913,684627416702812184),(915,549493036716564530),(916,9408870908021559279776),(921,810728206269186100),(924,9076798001593164415059),(926,91813382119477),(930,71335183677961896250147013),(936,67),(937,414377898989232148),(943,901254504812913078959046492204),(947,14966202400),(949,1148543812014432418),(951,815235655193903188),(952,4058752127208975163439),(953,17114800344),(955,1044961022799356073),(956,2150098844208105591415719610859524),(958,1117012568181407864),(959,2292169807571370293487072987627524),(961,6235720156976914792583),(963,1125962036229447697),(965,29140413874201),(967,59380540940373),(968,299612925378856203508879925255),(970,14831714369),(971,1148555360644636767),(973,35738289045529),(975,15906668685),(981,963875881494413376),(987,869278299422359576),(994,1153058958862942412),(1000,508966138500735047),(1005,32989040254996),(1011,9445602263832808669337),(1015,35737685065760),(1021,1116976830361927800),(1026,1035926876180766772),(1028,4990022472863264538348699038982152),(1029,62128111853600),(1030,1035926878865449012),(1032,1144039658134085701),(1033,572019281391763503),(1034,25994340362177373765050388),(1035,125352446599222),(1037,1144039658134380649),(1039,1116972980930379896),(1041,1026937271394050132),(1046,1031448572636536996),(1053,7305658333200229924999),(1059,126457663250575),(1064,1639370194458222636),(1069,441397847418920998),(1071,963817603284246548),(1073,4169432579004298559535),(1077,7584071757),(1078,126451958226998),(1079,382835107532316694),(1081,69825297276990),(1082,382838957635182617),(1083,382838957366747161),(1084,9408812373322977894598),(1085,247607957346947703477347958790),(1086,1071984270166614182),(1087,1044961022798831685),(1088,572024230469492798),(1089,17593863946257),(1090,572017629976780822),(1091,963840145017544767),(1092,9445795936212126179476),(1093,34088551882774),(1094,140754603049180),(1095,6174547985),(1096,32946918338680238968946732),(1097,140202162692249),(1098,76774759259628858072088592),(1099,954847243776589908),(1100,35737819324441),(1101,140204444582108),(1102,106115691282594),(1103,972883632652992648),(1104,495453140528439366),(1105,65288635776189726359814196),(1106,140202498072764),(1108,141303955308608),(1109,311992929939422362203222278210),(1110,9445881505702208635028),(1111,140202498072757),(1112,869294245563146388),(1113,9371972879436846129237),(1114,4464621033075656753200),(1115,141295700869184),(1116,117661972725812),(1117,1031445273564831917),(1118,572017632124526614),(1119,1153061705292841113),(1120,9371981942711529709673),(1121,140754603049148),(1122,92367097618516),(1123,292763115857379348),(1124,9224493560170953719986),(1125,1148554259388268664),(1126,135802303979668),(1127,4685941425714630418487),(1128,869296994543542434),(1129,30240126828564),(1130,136905774579798),(1131,17046528094),(1132,9150274193224595308596),(1133,11275280471),(1134,9371635122109512581172),(1135,1035933475532513344),(1136,689132664120836148),(1137,262470492037476332793191841836),(1138,117110606307475),(1139,391851654179504153),(1140,990910679707459732),(1141,1148524019999645844),(1142,7822068051780827291668),(1143,118780872779648457616302126),(1145,572019281996005438),(1146,97926828761958442332684358),(1147,98409847750676),(1148,14362673273),(1149,468430991934283783),(1150,8560158547195238596744),(1151,571992890495336480),(1152,8523571262),(1153,999920078253867162),(1154,572004985794387993),(1155,454910295635566617),(1156,140204444418241),(1157,1026904286045216792),(1158,8560158544446727987336),(1159,84122774044758),(1160,571992890495352870),(1161,9482747966750613733440),(1162,14362673237),(1163,14363033768),(1164,108308875313222),(1165,630816),(1167,122602459422802),(1168,136904768807128),(1169,8560320698775009263749),(1170,1153061708850118878),(1171,4686017992406793510960),(1172,15089914069593136472110),(1173,91812912316438),(1174,636371306339849828376350466217),(1175,103915996954786),(1176,9482585828371627016340),(1177,32989040255012),(1178,959382182505381981),(1179,14228414551),(1180,55531511914578),(1181,5704908832),(1182,5704908865),(1183,15053034108739421585474),(1184,1044961022799618212),(1185,2150187985865752886364204899295238),(1186,46733271162933),(1187,468430989786751023),(1188,34088551882790),(1189,508962288934977606),(1190,633902378359595181630329200802),(1191,81919790981188),(1192,3984965149814021595204),(1194,1148544911526043810),(1195,571992890495377446),(1196,1108009767845642418),(1197,5704925237),(1198,30240126844950),(1199,140754200363239),(1200,116554407247904),(1201,7584071712),(1202,9445881521099734106327),(1203,1026926273861558336),(1205,7584055328),(1206,62128581517337),(1207,968391031027835033),(1208,69826572312638),(1209,238708374114467845),(1210,572004986129932313),(1211,105561237299264),(1212,83020040880215),(1213,508967787096842272),(1214,83015275585544),(1215,62128715464721),(1216,55531511914516),(1217,508963388580823108),(1218,1026871298280046612),(1219,414377898519330836),(1220,62128581189649),(1221,1026919676791791668),(1222,125350030385206),(1223,4686022469615054348320),(1224,69826572378144),(1225,139654017376430),(1226,51683154124822),(1227,382836208453320729),(1228,32040297616812779986280454),(1229,8412580039323250327572),(1230,11275042848),(1231,1376337),(1232,9408884439714182652111),(1233,1044961022798503973),(1234,108308070047764),(1235,98962220941344),(1236,62129386864708),(1237,6174670873),(1238,7584055321),(1239,125351037206553),(1241,8117540287062857785477),(1242,7583997977),(1243,141303955308656),(1244,7583997984),(1245,5704810516),(1246,55531511914521),(1247,5704810521),(1248,62126769553425),(1249,62128111755289),(1250,69825297104947),(1251,382835108740366361),(1252,9445854479156642119833),(1253,136905708339393),(1254,1044961022799356068),(1255,311992929939435873002104389698),(1256,46734747738180),(1257,5704925204),(1258,391858252256043033),(1259,6308929568),(1260,1116976278525190177),(1262,98964167532596),(1263,6378228133458794860423872887940689578303918960528242954674194),(1264,544997684701659216),(1265,81915763957782),(1266,32988905766931),(1267,6308675616),(1268,391843407506751513),(1269,508942496047562769),(1270,69824827490336),(1271,69826572419159),(1272,869299194237960339),(1273,14905478176593689370656),(1274,1121531562716471449),(1275,18777495598732707710884520403124232238),(1276,70126147164364328347664516),(1277,7600851279873414643848),(1278,1144002826306830352),(1279,12953493667),(1280,8560320698774472663204),(1281,56630687997974),(1282,391848905400328212),(1283,972895731307806868),(1284,9408947481861890392214),(1285,8523373159735077953688),(1286,495453140528291910),(1287,5192928283521803164900275335512086),(1288,262471096758649569834780794900),(1289,136354743648361),(1290,9445854487955084116149),(1291,633900866722624247685914992850),(1293,572019281996062790),(1294,572024230469492830),(1295,1121523316177813670),(1296,631419243840446821342454792354),(1297,495453140528439334),(1298,2292174755704676234238833056997408),(1299,56631627538470),(1300,6778691609),(1301,279808000370424893023302664236),(1302,38387564232378275183771710),(1303,574473397570472581673432449156),(1304,2398355982998862823446),(1305,972865490711134341),(1306,136904701681880),(1307,2150098845719594947859730302967830),(1308,1153027620096721041),(1309,56631157776406),(1310,51130982113313),(1311,103366240837765),(1312,1035944471051493460),(1313,117655261208647),(1314,56630687973398),(1315,9076843046387410083975),(1316,609133602681357510002217107588),(1317,124807187701924),(1318,2150187977402165231818591191613446),(1319,124806717800596),(1320,1071983719337214115),(1321,2150170653798360943369593620054020),(1322,130303671771268),(1323,8191210148874247389329),(1324,14363033654),(1325,7896071221203576725568),(1326,122105677222655503324528672),(1327,544994935452770340),(1328,103366241173637),(1329,47832917008403),(1330,116558434312327),(1331,106115557081250),(1332,9076838540037124833391),(1333,7969952822021810364549),(1334,77379849669519891477758165),(1335,1130533264211607716),(1336,574473397570472581673432449159),(1337,62129386848264),(1338,56826191711672146827321412),(1339,633900564159060381861682684066),(1340,130307430523045),(1341,1153057309595238581),(1342,9076766473646993752159),(1343,140754200223957),(1344,1153061708849987774),(1345,15053052129185312030752),(1346,14647012062339038109700),(1347,314470926228558835352844386362),(1348,129757137567923),(1349,140204444541097),(1350,17593863831557),(1351,5030607092461034819025519951233160),(1352,1153061709118283964),(1353,968371786755506323),(1354,25994340335139282386731012),(1355,32946918338680239438708780),(1357,32039855016569794759639046),(1358,34088551653395),(1359,6107603012),(1360,8523571232),(1361,127005673848919),(1362,140754602877118),(1363,1153061707239317694),(1364,4501460462632102674469),(1365,130307430523052),(1366,69826572509271),(1367,9187519006130528878756),(1368,954851641956925456),(1369,17114521793),(1370,13221855373),(1372,117659824758836),(1374,77380661411823678454726776),(1375,8117540287063797440645),(1376,1823994134646661126),(1377,508967237810921489),(1378,9187514495383337353363),(1379,981897982156210240),(1380,69822679752751),(1381,1148553159809441982),(1382,1182079702824601934320332160512943456423944196),(1383,1067415241476603984),(1385,140204444328124),(1388,35737685082132),(1389,972895730905170070),(1390,9408965508355497582782),(1391,1117010915222388856),(1392,69827176046639),(1393,468430992672809039),(1394,69825296998447),(1395,140203571814588),(1396,131404324577447),(1397,30239858483222),(1398,1324114369768120326),(1399,1004420927289540672),(1400,468430992672219143),(1401,31435871794158843363450912),(1402,9445881510103007027406),(1404,14610393321811065978912),(1405,2150158270771006118223683948429316),(1406,9445723861023552995476),(1408,125351037149249),(1409,9187528013324414402692),(1410,3837377684776262672452),(1411,468430992873545735),(1412,990910129817288852),(1413,103908211408928),(1415,1148554809479495852),(1416,887312492832915590),(1417,57179168186376),(1418,1866194634914819644647154707906564),(1419,1026940575633997924),(1420,74357129229057801099329671),(1421,972895727079120967),(1422,468429892288651341),(1423,58830852235332),(1424,69826370846779),(1425,981902380337037398),(1426,9076798001594171441302),(1428,8412688192243149996164),(1429,69825901289554),(1430,108308875231240),(1431,65289853518002668291276808),(1432,1026940575633998021),(1433,14942434715137905098818),(1434,14610393321811133169730),(1435,12913288357382778961998),(1436,1004420928631717972),(1437,1121517267924459668),(1439,14831829024),(1440,14027423943),(1441,138000857333908),(1443,8043739796121383903364),(1444,77682671420237205743247529),(1445,7859209291242790887558),(1446,9076770979996205965510),(1447,122105677222655503794348064),(1449,74357498236005667501834374),(1450,14965932064),(1451,74356907868128918664511520),(1452,131407076245695),(1453,6308929561),(1454,15053020596840490975298),(1455,69823657410009289765077124),(1457,57179168251921),(1458,57179906801696),(1459,17593863946247),(1460,7121298999747663904913),(1461,896286152419237989),(1463,130307430326404),(1464,468430992672677920),(1465,468430992672677956),(1467,463906499438460975),(1468,463901001544548359),(1469,144296838723706290810476723457673614475268),(1470,68916741670855888057041028),(1471,109408386940996),(1472,364829505115856916),(1473,1148553160883421374),(1474,10847149425139122552871),(1475,88255422209552704338296836),(1476,122106193763037305243082784),(1477,131407277514886),(1478,140754200223897),(1479,7584071772),(1480,6308438033),(1481,6308929601),(1482,247715573369307155),(1483,77380476894854341514068165),(1484,468429892288561160),(1485,126457663250569),(1486,125355600846953),(1488,7969808679346279424133),(1489,136905708208321),(1490,69827176489039),(1491,88255274563518880117104644),(1492,609136020532996765652402487430),(1494,55528894382085),(1495,118757524643975),(1496,62129319985231),(1498,1126025815689494701),(1499,2555846084784015570761246197710914),(1500,7584071697),(1501,11275280489),(1502,720660063085305865),(1503,62568921720526574835605640),(1504,1031448573777649828),(1505,1121526065091354820),(1506,9076770979996407218326),(1507,62129655578672),(1508,688320656884113472759416635416),(1509,136905171460325),(1510,140754200355045),(1511,136903627808961),(1512,508963937866588197),(1513,121510666338511),(1514,140204444467390),(1515,468429893161099300),(1516,9445858986605231325346),(1517,1117014217918627960),(1518,55531042127892),(1519,508966138433806372),(1520,52232909922324),(1521,38387564205351728073662512),(1522,69826572509251),(1523,9224480049372071608498),(1524,990910679573217413),(1525,3556974614),(1526,391843407708028953),(1527,35735805804564),(1528,66498779337639292866560134),(1529,1002768005627685544232784904196),(1530,7584055361),(1531,4362584124),(1532,549493036112338997),(1533,38387158331941710465277956),(1534,1126036810805813429),(1535,9445881505701805949078),(1536,5704802357),(1537,8121098307),(1538,57180980633668),(1539,8275502925988131246488427080302658),(1540,1031427680908943508),(1541,69823350931511),(1542,495453140528062471),(1543,46733606707253),(1544,8523368657784919343254),(1545,572019280922026009),(1546,972883632652992660),(1547,106115020128404),(1548,1744497695670285838739836003065862),(1549,50583239294995),(1550,977398225181523992),(1551,35738289086496),(1552,571992890830938160),(1553,17593863929873),(1554,5050929127934815293999836757803145),(1555,9076770979996205965462),(1556,47833453633555),(1557,1121514519011106964),(1558,995412629463138356),(1559,761192459732680849),(1560,50583239565331),(1561,47832447000596),(1562,972894631594926228),(1563,9408879927867479834831),(1564,4686022496006085025847),(1565,9076798002144061571207),(1566,130307430326444),(1568,999917878962151559),(1569,83016819294246),(1570,1121518367436087431),(1571,9076838537839242788999),(1572,136904701575337),(1573,57179772289032),(1575,77380661420849021262217422),(1576,77380661420850670529659086),(1577,77681453863054251918565524),(1578,9887819656862531428356),(1579,56630687506451),(1580,35737819324436),(1581,35738289143833),(1582,761196308224704647),(1583,29139205824517),(1585,571992890495352854),(1586,571992890495377430),(1587,508967238012248081),(1588,122610379292876),(1589,990910129817165977),(1590,136904701386921),(1591,1108005919353659542),(1592,9076798003793396162710),(1593,35738154827793),(1595,128106796458149),(1596,1153058410315030681),(1597,51682885427219),(1599,972885831676248197),(1600,17593863946259),(1601,468429893161033760),(1603,972861642218995745),(1604,9224227824150620029075),(1605,110016382124033657992216644),(1606,423386197419933718),(1607,77077027756654845060464793),(1608,139654017433777),(1611,1112515014995386537),(1612,8523206493555462152217),(1613,2576128490155799620174094440783916),(1614,122106193763037305243140128),(1616,869299194304921649),(1617,981897982155882520),(1618,15436030057),(1619,8560329651539981819929),(1620,981897982156111924),(1621,74961296977421648721526932),(1623,1837537925454880826),(1624,16040902799),(1625,1324114371378864147),(1626,8560329707623531487365),(1627,54432000286740),(1629,9371914347487110922366),(1632,2271793298505211346584496205070345),(1633,9187437930889862357145),(1634,14831714336),(1635,508963939276308557),(1636,6494042136800291659911),(1637,62129185644621),(1638,116010624778388),(1639,153825244208539187341524065171864236900356),(1640,69826370822199),(1641,1819512527936528430),(1643,69826370871355),(1645,6174670865),(1646,959372835650085017),(1647,15301812329),(1648,569517103203430547493825347719),(1649,9664430112),(1650,1148555359436914863),(1651,15089828501747556081668),(1652,140204444598494),(1653,6107586640),(1654,508963937866604583),(1655,2292184663457042605729569818902594),(1658,6308864032),(1660,1121515609998917656),(1661,1121515611743748120),(1662,30830043577577798159613956),(1664,1747451633954234372),(1665,4685981958661636603942),(1667,32038674285319895036256262),(1668,62129789796400),(1669,136905774579814),(1671,549710667369995814319500083332),(1672,13745371906055),(1674,105565801316527),(1675,631424986976103888759909777558),(1676,74357498236005668642668679),(1677,8560329705974398263431),(1678,14905446628856175190060),(1679,14610298740171107565634),(1680,1143998428126150782),(1681,8117526774614708363397),(1682,74961296977421648721526920),(1684,7584071705),(1686,108308875436111),(1687,8707908163813708038348),(1688,4169459613797343174701),(1689,454899300049502253),(1691,508967238012370989),(1692,109414628261968),(1693,9076870068535266394247),(1694,1819512527668027438),(1695,119860593524790),(1696,972865490711109768),(1697,2150165702038351384808285639393324),(1698,57181383270470),(1700,1121531562515169449),(1702,571992890830938137),(1703,1000293939306819641490637570097),(1704,423386197419933721),(1705,46734613520416),(1706,47832447000593),(1707,121503618703385),(1708,572008833883758630),(1709,391851654649405465),(1710,4362567728),(1711,83570400600085),(1713,3726688205987186515988),(1717,7583932448),(1719,14905446628856040955950),(1723,1335350),(1724,92915712581717),(1725,508942496047505425),(1727,119860593524904),(1728,1153027618821652633),(1729,1148524019194282144),(1731,1040457421158785193),(1732,6494042131851214160008),(1733,1148524019194282137),(1735,1153058410315161769),(1738,9445858986604560236706),(1739,8121032758),(1740,508942495712141344),(1741,1044961022799544357),(1742,70126147164355522724274196),(1743,279806488622746453795064176644),(1745,91812912341014),(1746,17614360195764928077432756408097587204),(1747,680113367083835445),(1748,6308765713),(1749,837766848812695697),(1751,1153061708849864897),(1754,69826572378137),(1758,1153061159295574142),(1760,1153061708849864894),(1763,262463237855265752722788368388),(1764,15436415081),(1766,38085074315869460290248750),(1767,504450990578335769),(1769,47832447229977),(1770,1143997876692246581),(1773,105557210349621),(1775,9445854497301805301812),(1776,5071211535724672348083226269925556),(1777,1153061707104903330),(1778,35737684877334),(1780,9371815281490656215056),(1782,810731505945059460),(1783,391843406298685448),(1784,131398552559703),(1786,17593863946245),(1787,126454038577185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722098 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x85a0ccc11f126d 0x29443908061174e 0x1ba467786a50b5a 0xdc41c48405034a) (w 0x15cc1de83bb06d6 0x10bc3c9877b103e 0xddc6bb81fb0eea 0x7dc28c811f0f02)) (q (w 0x440cc871d0302 0x66a08fc0170036 0x7dc08f81a70302 0x6c00881990e3a) (w 0x2c0c2994181802e 0x47c0d481a30302 0x5c00d801103ee 0x5e3ed87328023))) (q (q (w 0x16bc0e6855d0e41 0x1c7c44282cf0b5a 0xd8c1b3849f01ea 0x1c8200dc01106ca) (w 0xc5438b411f8c1e 0x127a0c0c60d0e3e 0x66e487819989f6 0x18444b184af012d)) (q (w 0x19c46ab8646812f 0xd8c08c80970efa 0x18a4306818506ca 0xf541e483cf08b2) (w 0x243c24f40978022 0xd8c4b184df034b 0x183423e801106ca 0x69c04b8722834f)))) (q (q (q (w 0x25e0c2833905d6 0x4944b180f514f9 0xd8c1b08b09017e 0x69e6ab801106ca) (w 0x1cca0d4c60d030a 0x1c8a0fbc96f05ea 0x25c38381f70352 0x440c2833906c2)) (q (w 0x7ee338866c812f 0xd941b18767093d 0x159c39042138022 0x9d41198a210bb6) (w 0x1a1c35d8351044a 0x4a40e68047018a 0xd9c1668df517de 0x441b183570e02))) (q (q (w 0x11c0d38706808f 0x207c147829d0b5a 0x18a45ea86030cde 0x127c07a81110e46) (w 0xd9c189830f09f6 0x18340c2836506c6 0x1c7c04b830d0022 0x6a44378706808f)) (q (w 0x3d40238733030a 0x18341b283630332 0xd8c0cd40478022 0x44306847d06ca) (w 0x25c0238722812f 0x138c2748104808f 0x1c5c0c283570e02 0x154a04bc71f008e))))) (q (q (q (q (w 0x23cc2d687210af2 0x441b183670cba 0x1c7c18a8703012e 0x25e02387170c12) (w 0x66626f897b0cb9 0x10144718c8313bd 0x17942f084bb0a7e 0x16bc47988811642)) (q (w 0x127c30787210ace 0x9c451b80f50332 0xc5419d8a9d04ea 0xd941b183570e02) (w 0x11c38b81850022 0x25e38f8097103e 0x1c1a0ccc4df0821 0x7dc13a88e31016))) (q (q (w 0x14fc19c833b080a 0x17942f084bb16ee 0x159c2d788811642 0x6141b083570e02) (w 0xf3c1e480971946 0x1c5c208801107aa 0xd8c0d24047808e 0x1df20cdc47d06ca)) (q (w 0x1c7c39080470c12 0x328c0cc819b0c1e 0xf541e783c9012e 0x66424f40478022) (w 0x328c0238181121e 0xf3c1b183d5012e 0x11f400883650792 0x8b45d888e2808f)))) (q (q (q (w 0x176412985e105b6 0x16bc68188b5143a 0x10bc24940978ae6 0x137c25187070303) (w 0x69e23e890e834b 0x1c1c26884cb012d 0xd5c38084c908e6 0x10bc008836506c2)) (q (w 0x207c390842f0a0a 0xd8c24d86090c1e 0x6940d3801106ca 0x2ec45ae41a589be) (w 0x10bc50e85050bc2 0x118c5de83bc8353 0x13a45998b5d06d6 0x8b435d86bd0352))) (q (q (w 0x16bc0c88d090bb2 0x1c8421783190636 0x207c3838ca50e3e 0x127c25284a30c1e) (w 0x1c040d381a5092e 0x2b1c1b2836306ae 0xf241ea83cf008e 0x262413c41a58022)) (q (w 0x1acc35e86c1127e 0x10bc68485d9045a 0x159c2d783570e02 0x11c274881f0e42) (w 0x1c8c38f831b0632 0x69e304860f034a 0x31606280d50d0d 0x176404b83e90a09)))))) (q (q (q (q (q (w 0x69c50e8623085e 0x207c39085670b5e 0xd5c38086090c1e 0x2624274893e812f) (w 0x1af436082791722 0x34242ec822d0d66 0x6a62d781a7885e 0x1c8c02383570e02)) (q (w 0x7de18d8319034a 0x15642a982670ba1 0x8660ec8702842f 0xb3407a811b0425) (w 0x305c39942138522 0x11c56380bf0426 0x441e483d5079e 0x5e4611801e8427))) (q (q (w 0x5a1b8c34b085a 0x84c1b882eb060a 0x1c7c0ef81eb03de 0xf241ea8047158e) (w 0x85c0d28723061a 0xd8c1e7864d012e 0x8640e683670022 0x77e2508476802f)) (q (w 0x11c1ab8701034d 0x15742e8824b0b5a 0x6943918319002e 0x193404b82170abe) (w 0xd9c0088363079e 0x7dc38f40178e3e 0x8b464d41a78ace 0x22d425983e909d2)))) (q (q (q (w 0x159c4c4897f0bb2 0x7ae21a81890b5e 0x1c1c037836f0779 0x363c53f855f0e0a) (w 0x10d40f5877d0c32 0x1c0438f826d003e 0x1c8c0238ac706ae 0x5c3908097034a)) (q (w 0x441ea83c9079e 0x18b45b441ef8e06 0x1c040f5801f060a 0xc340238ac706ae) (w 0x5c39081a50e46 0x441ea83c9079e 0x19dc56341f78e3e 0xf241ea83cf008e))) (q (q (w 0x7dc3be82138022 0x25c1b283670c06 0x441ea83c9079e 0x84c0f741f783de) (w 0xc145b4801e83df 0xa740f7881f03d6 0xd5c380871f03ee 0x1c8c1868047158e)) (q (w 0xf3c00b8721034a 0x7ae00883d50792 0x69e00b81a70e41 0x19142d58d8f0e05) (w 0x180c151821505fe 0x137c33b8a1d0c42 0x11c563836506ce 0x7ac00b8721012e))))) (q (q (q (q (w 0xf541e781a70efa 0x363a00bc0110792 0x28a438241eb8cee 0x1284383870303d6) (w 0x11c56380171492 0xf3c0d3877d012e 0x1c8c00883c907aa 0x2e8c5634017834a)) (q (w 0xf241e78609008e 0x1c1a04bc01107aa 0x1294250872316b6 0x3c415d4097812e) (w 0x11c56384a1060a 0x441e483d5079e 0xf2426e8bfc834b 0x6942fd801107aa))) (q (q (w 0x3d4250888b0e66 0x137c24f8a490336 0xd8c304871f012e 0xf3c0238ac706ca) (w 0x5c00883c907aa 0x11c1828ac6812f 0x441e483d5079e 0x1c84307801a8337)) (q (w 0x196c32c84df0b5e 0x11945ef41a5802e 0x325c23887050356 0xb2439081cf0e06) (w 0x137c00d871f0c1e 0x66c0238ac706ae 0x179400b890112e2 0xf3c1e481a50c4a)))) (q (q (q (w 0x1c7a00dc01107aa 0x183c2ae81cd1ab2 0x23cc32e87210b5a 0x5c1b183670036) (w 0x85c390401b8022 0xd8c1b3855f0ace 0x159c08f8011079e 0x47e04b881f0c9a)) (q (w 0x1c0425181a90e45 0x1504590804706ae 0xb2c07a84970bc2 0xd8c38f86590bca) (w 0x47c2d788f309be 0x5c30787210022 0x125c08c84ae8337 0x19642f282cb01ea))) (q (q (w 0x23cc26f83630e3e 0x183c39080110b5e 0x25e0cd8097002e 0x1f6c22f822f1a85) (w 0x1c0404b8c1911a6 0x178c590847d06ae 0x25240e885410c46 0x14fc202801b0e66)) (q (w 0x23cc38f86590bc2 0x183c390811f0b5e 0x25e0cd8707002e 0x23cc32e8a690e41) (w 0x73407a849f09be 0x1c7c14889490596 0xd8c1b3801b0e66 0x25c00b801106ca))))))) (q (q (q (q (q (q (w 0x6e37a86fa802f 0x2b1c00b8ab30e2d 0xf241ea83cf008e 0x1b3c3ed40178022) (w 0x2c5c6c38702808f 0xf542b4856f0e42 0x441e483cf06c2 0x1c8c14789e8812f)) (q (w 0x1c7c0e689f50cc2 0x15e42a9821712be 0xd8c1b383d30c0e 0x2c8c276870706ca) (w 0xf541e483cf002e 0x47e04b82a50022 0x18a433884df18a1 0x3fc55687171476))) (q (q (w 0x330c391811f0e42 0x25c15284ed0e0e 0x5c591836106ca 0x441ea83c9079e) (w 0x2c8a04bc7030e3e 0xf241e78017007e 0x27d208fc01107aa 0x66e3038aa30af2)) (q (w 0x18a4338891f18a1 0x66c3908b2b0e2e 0x2c8c04b811f0e0e 0xf541e483cf002e) (w 0xca42c541a58022 0x62c00f8ac70512 0x142a00fc1790312 0x137c00f8a3b0902)))) (q (q (q (w 0x19c463c8c510e46 0x2ab438b86050c52 0x66c39081a5085e 0x2c8c04b811f0e0e) (w 0xf541e483cf002e 0x2c8c1ec87030022 0xf541e783c9002e 0x39c38e40178022)) (q (w 0x1f438e401f81c2 0x1bcc579409780ee 0x31dc23b411f8a22 0x69e16081a5986a) (w 0x17e41fa8b970c2d 0x11d423d88890be6 0x7ae2c7845c8353 0x7be408884d1036))) (q (q (w 0x129430e81f50275 0x134c0f741f791aa 0x210465d81f710d2 0x6fc0de81ab007e) (w 0x7d4690813a83df 0xc443484a70b66 0x7bc4198c6b1082 0x330a0f7c1bd0c7e)) (q (w 0x6a42f984db070e 0x6f42ea81ef18f2 0x7220d4c4a7037e 0x27242d98c530a5a) (w 0x330a0d4c4a70352 0x6a20e4c4a716fa 0x6a63eb883311ba 0x11ec21783691305))))) (q (q (q (q (w 0x113415d88410c7e 0x2ca42f9861b0c02 0x7be624885710ce 0x7de07b844514b9) (w 0x137c6228c331081 0x1fb4217817d0a16 0x186a109c8671152 0xadc38b821314f6)) (q (w 0x6f40f780bf01ca 0xebc10641ef837e 0x159441088610246 0x315c0bf80ff0722) (w 0x185453b41239082 0x10c091420d8f42 0x2002091c4a1109a 0xa7c15d830517de))) (q (q (w 0x3fc091871701ca 0x1f5c25088410eca 0x84e21788668247 0x239c0e6820d11f9) (w 0x1284420839100c6 0xeec05f88b10436 0x15943eb88010426 0x12844208391109a)) (q (w 0x14446638cce841b 0x9443380ff0aca 0x8340c583990252 0x208443080ff0246) (w 0x1284420884d0eca 0x278a091c7ed1066 0x80413f81ed02fe 0x128442080ff0f42)))) (q (q (q (w 0x18c6f78840841b 0xadc0f681d9041a 0x1d940f784a10f42 0x8663a188690af2) (w 0x1c5c03a81db0419 0x6f43a1821911ca 0x21a42bc876503de 0x1fb407f817f1106)) (q (w 0x1284420812310ae 0x20cc0df81bd03de 0x21a40d487650fae 0x1044d941238f7a) (w 0x4f41bc81388353 0x331423a41ef9a42 0x114407181790862 0x1fc38b81ef0e86))) (q (q (w 0xd62538077006a 0x4ec23b80411a41 0x227c2ca8800841b 0x86605f80e91a42) (w 0x6ac4fa85f3041a 0x2102106c035094e 0x10f422680f5148a 0x83410c81a50276)) (q (w 0x129c62488570356 0xd63de8869006a 0x1fb414881ab0f15 0x1394245420d8eca) (w 0xd601a820c8433 0x1c5a0efc44d03bd 0x48a106c115022e 0x165201ac833006a)))))) (q (q (q (q (q (w 0x6fc3de4123817e 0x1f5c46987ec86af 0xd5e05f81ab06ae 0x27f21b3c89f1001) (w 0x4dc0bc850d0862 0x10465d84750992 0xd5c22684a308ee 0x2c4c3a141379066)) (q (w 0x11dc1b487bd00fe 0x20cc1ab844d0946 0xdfa09bc13700c6 0x2d7c24d84bf082a) (w 0x32ec09b80950c1e 0x128c23b84750082 0x20cc22680350f42 0x106c24a413786ae))) (q (q (w 0x234a1abc60f0aa6 0x6fc3eb87ed019e 0x4dc3b281ab0f7a 0x1042268b28826f) (w 0x215c460858486e3 0xe2410983b686ef 0x2840b480a68427 0xde60f9821682d3)) (q (w 0x5a40fa81e90ab1 0x183c109849f06f2 0x143c288874310ae 0x11340d5852516c6) (w 0x8340b4c76506d2 0xe1c1e383f707da 0x21341b884a31036 0x48c1b341e98082)))) (q (q (q (w 0x5bc071871700ee 0x7a423781ab0eca 0x1ef40208833026e 0xddc4264123806a) (w 0xfdc1f681688427 0x2d7c40d838709f2 0x1e8409181190426 0x1041b4884d0356)) (q (w 0x4dc3de81e908de 0x1041068833006a 0x5fc0f787648247 0x1324217850d02f2) (w 0x113423b803d08e6 0x20cc3de812310ce 0x7a64b185a082d3 0xeb41d48b551011))) (q (q (w 0x13244b6886683df 0x1c5c1748742841b 0x2c2405f80e5030e 0x8b419e4187841a) (w 0x12dc286420d8466 0x112409485ed076a 0x1b94343829901ee 0x168425c896286cf)) (q (w 0xce454e82d70016 0xd9c38686bb1a3a 0x1e441b68373041a 0x144408f8a5f16e2) (w 0x6f40c388570426 0x2084430818b01fa 0x128c3b2847d0356 0x48c40d884d02d2))))) (q (q (q (q (w 0x20cc01a81370f7a 0x12d428340fd8fda 0xb142a141878972 0x17b41da83a90252) (w 0x7a449f84bb0a1a 0x2c34486e9030e 0x32020c3cb710d02 0x320c1b9818701ee)) (q (w 0x144452f87910426 0x6ac41088610a72 0x5a4251876508fa 0xd409b881b109a) (w 0x61e38687ed1066 0x1f5c35d824b1161 0x4941488297017e 0x189a0f4c861059a))) (q (q (w 0x12e425985ed10b6 0x1a242d0896312d6 0x7a407b82c30016 0x1c34357882115da) (w 0x19c07d81288017 0x14342648b0883d3 0x33f2106c525076a 0xb3412982138182)) (q (w 0x2fc10685e90a22 0x20846fa81250252 0x5040ad42c583d2 0x10b4040868b05d6) (w 0x1f5c0de891b0e2e 0x2a1415682e90d26 0x1bc036811d0e86 0x3d440081ab1042)))) (q (q (q (w 0xb6462a815e8103 0x1a4c18f86cf0a1a 0x1b44542824b0992 0x2b0406688b108f2) (w 0x200441088610fae 0x4ac62580cf017e 0x113428888570102 0xb14161830d03d2)) (q (w 0x2060d5884d1036 0xdcc34381870015 0x20429185251906 0x6ac41082c501ee) (w 0x7a407e880108fa 0x5a425187650fda 0x20cc3de81231036 0x2e01a8137109a))) (q (q (w 0x206385842f0b41 0x127c1748b4b0fad 0x83426f874311a6 0xeec285806f023a) (w 0x148c29281ef0102 0x3d422681ab0f42 0x61c42b860f150a 0x7a40058a9d0d0e)) (q (w 0x5a425187650fda 0x20cc3de81231036 0x208401a8137109a 0x95c68488668103) (w 0x17a41648cfd049a 0x2a7434381870102 0x1d943f681e90016 0x20cc40d81690946)))))))) (q (q (q (q (q (q (q (w 0x2064108035026e 0xefc1e084ef19e9 0x208454286f90102 0x5a4251876508fa) (w 0x2a32040c7ed1066 0x128c3b2808100da 0x832040c83302d2 0x49409485e9017e)) (q (w 0x6ac00580810596 0x21340b484a30eca 0xd409b81231036 0xb32005c7ed1066) (w 0x8342f485110426 0x37d40928129017e 0x10b2040c1e91042 0x1d0c46987d7060a))) (q (q (w 0x20444e806f023a 0x1e8411281ab040a 0x1d0c0c98a568283 0x1434283843109be) (w 0x1f5c45884790992 0x50409580bf019e 0x81404080f5113a 0x6ac3d0800b044a)) (q (w 0x5a42518765089a 0x1ef4091881b109a 0x1fb44198035026e 0x1d940bf80fd1002) (w 0x2e41981690946 0x20cc00580311081 0x1454557400b806a 0x206279837e806b)))) (q (q (q (w 0x3f622880e508e9 0x48e11482270561 0xf601e80b706c5 0x197426f81150de1) (w 0x1ccc3eb87bf062a 0x1f043e48d1b03f6 0x32d46368aa30b5a 0x1f543e68bcb0a2a)) (q (w 0x15cc2b487cb0f46 0x1cca05bc55f0ade 0x1efa09bc113021a 0x2a8c402848b01fe) (w 0x137c3b984a70e96 0x5060cf87c917aa 0x33a20adc76d1bc5 0x56c61684fd1be2))) (q (q (w 0x19c42538aa30f9a 0x5043e5819f0f92 0x18146ef41418ee6 0x506338814102b7) (w 0x1d2a0adc67102b5 0x1f1c4c58699137e 0x5060a088b902b6 0x66c3e68aad0fa5)) (q (w 0x11f445c81410fae 0x184c5f4415b8f46 0x1bc424a811506c6 0x62c32e84df1876) (w 0x18240a087d70eda 0x56c3e4844d0942 0x137c08886f082bf 0x20340af874b11e6))))) (q (q (q (q (w 0x1f4c29c81410fae 0x18242508ba30f82 0x1efa0afc15b0f92 0x1f040af8169862a) (w 0x5043eb84a11746 0x57e0ad87c90c12 0x5a60a081690fad 0x2ccc2b48d4f1a11)) (q (w 0x1f0c2d7865d09a2 0x5043eb81690f9e 0x1f4c4b5815f0f8e 0x262c4df4141830a) (w 0x19dc5c68d8f0e96 0x57c3e381410f82 0x5060ad87c90c12 0x1f34636854f0f81))) (q (q (w 0xe745a6415f8282 0x12843048473185a 0x2dfc5ab4169889a 0x113405b816906d2) (w 0x4640af87c70942 0x31b43e081850c12 0x56c3e481410f9a 0x129462440b7885e)) (q (w 0x57c05b874a82bf 0x56c3e481410f9a 0x33f416a40b78fa6 0x56e00680ee8283) (w 0x2f7a05bc0b70f45 0x5a62cd8927044e 0x1f520c3c19306a5 0x19c340419b816e)))) (q (q (q (w 0x6143e0419f80da 0x7ee0bf874a83df 0x1252102c36b08c5 0x83630484a1089a) (w 0xa2a109c5af1459 0x2bc45bc428b89be 0x13cc27c8ca88587 0x18343b58dc0858b)) (q (w 0x19cc306894c85af 0xba655987d685b3 0x341a16bc67305ad 0x13ec3eb431f809e) (w 0x444162849686cf 0xdce1b589d086e3 0xedc1de80490735 0x13a4211850486ef))) (q (q (w 0x14542bb8d1a86f3 0x12f466888e2870f 0x16bc28881690a82 0xe361d08c1082d3) (w 0xd221dfc0e914d5 0x1f43d1434981d2 0x38c5974137826e 0xdc402883890e66)) (q (w 0x30b426d83bf09f2 0x128c4ee8063089a 0x1cb414580f280a3 0x38c3998baf00aa) (w 0x128c028834911d2 0x30d425f8b4680a3 0x1ccc0718b3b03be 0xefc24d8c2700aa)))))) (q (q (q (q (q (w 0x1443ea86090de2 0x14609b84a3089a 0x44402884a31145 0xe2448c847280a3) (w 0x258c286828b0992 0x128c2268185085e 0x66c02887d313ba 0x1bc4059836280a3)) (q (w 0xe32059c20d188a 0x66e2268137822e 0x1f4a0a2c1451525 0x1443a589ab085e) (w 0x77e22684750992 0x343c26f89630fa5 0x2fa4077817f002a 0x1443a5844d0eda))) (q (q (w 0x3be26d83c703be 0x4940fdc05103f5 0x1443a580ef01ea 0x56a077c1df017e) (w 0x2a143744015802a 0x32a41fe891b00da 0x56e0bf87cf0f86 0x1efc0ad83d11859)) (q (w 0x77c05f81250256 0x1d2c077817f1542 0x2d4263428b80a2 0x1efc0ad828b08e6) (w 0x1db424b84990bde 0x4ac55080ef089a 0x1d2c0bf812501ea 0x1440ef8015017e)))) (q (q (q (w 0x1efa05ac0ef058a 0x56e03680ef950a 0x246c095850b166a 0x1f3c3e1817f024a) (w 0x1ba20efc0510e96 0x2a84092812b02b6 0x1d2c3e787c302fe 0x77c211842900a2)) (q (w 0x77e114833a82b7 0x62c18a8a371a9a 0xb1659a8af88517 0x19c060891b0d02) (w 0x1f0c0bf8df50252 0x56c028874b0f9e 0x1f0c0778b348693 0x46c08e8c4b0f9e))) (q (q (w 0x56c028874b0692 0x2d425087d513ba 0x1345968b0881df 0x141c57c84c90d02) (w 0x1f544ee87cf0f86 0x33407780b50942 0x46c08e80ab017e 0x56c028874b0692)) (q (w 0x3be0cf8af8816b 0x10bc4b8816919dd 0x1f3c3e187d3101a 0x2a9a08dc9010f9a) (w 0xc1c3e983230ece 0x1f5c3b688a50ce6 0x56e26481fb016a 0x2c220b4c62f189d))))) (q (q (q (q (w 0x2d41b341fb8706 0x2f6413489248647 0x1efa1a4c6290cd2 0x165c2ec840b020a) (w 0xc3462d82eb0c92 0x18a426487cf0f86 0xd8e4b184b3085e 0xcc2a8803d03f9)) (q (w 0x345400a85cf1716 0x2fc09280f5093e 0x273c60283691612 0x17742cb826f0c96) (w 0xd8c33785ad0bb2 0x258c40480630f46 0x1db43e787c3085e 0x1324306844d08fa))) (q (q (w 0xf6c1e383230f82 0x2d43eb87d30c52 0x2774028874b02b6 0x1d2c0c580b70faa) (w 0xce0ad87c100a2 0x12845f480b31675 0x45c1cf403d889a 0xd9e23e88aa86c7)) (q (w 0x90c0508163014d 0x165c0a4864b0616 0x10dc2ec826f098e 0xff4205806b1952) (w 0x2024396806306ce 0x1f4c21789630f0e 0x1f0c26684d50c52 0x1f5c306844d0f9e)))) (q (q (q (w 0xf43ea89dd016a 0xcc3b684c90646 0x1f04028874b02fa 0x1244337403382b6) (w 0x307423a4149891e 0x90e13485d082b7 0x1dda134c1911955 0xe12185c5150aee)) (q (w 0x126a191c03b07ee 0x234a1b3cc271736 0xdc64b980d3004e 0x1f241cfc0cf0ead) (w 0x460088798877f 0xf26299892306c1 0x7141e9c0170e35 0x114c4ac43c98792))) (q (q (w 0xf66191853487ab 0xfb63aa803f0ead 0x14ba1fbc1c31059 0x2eec3dd441586fe) (w 0x20c401f883e885b 0x11de1b789508893 0x11ee07180e9079d 0x207a1adc0e506b5)) (q (w 0x1942240c0e301d2 0x43c3354491819e 0xb2c57682cc8927 0x3142218bdc892b) (w 0x1b435086a70cf6 0x19dc5c644b580ce 0x5161508144896f 0x31721adc0eb06b5))))))) (q (q (q (q (q (q (w 0xc844f844bb8322 0x13b64ff8c8e8643 0x2e62277c4d914d9 0x161c2d144fd8ae2) (w 0xd5e1ce83568a4b 0x722296c2f51b99 0xe2c10c41c981d6 0x7ae1b781ea8433)) (q (w 0x28c2130c0c304c1 0x1d4460c45518626 0x15762b187908ab3 0xf4a2b3c1850209) (w 0x6fc4fc40138026 0x209a2c2c5151b0e 0x3ec38c4587807e 0x354a2c5c12b0252))) (q (q (w 0x2bec5f7458f8852 0x1b40338595950a 0x62c37483c50b16 0x2e522cec4d10996) (w 0x1b403386890e32 0x89c291458b8b16 0x168e07386fe8b43 0x20a22d5c0e70581)) (q (w 0x15122d9c03f0062 0x22f22dcc25304b6 0xb6c657453d8a7a 0x175626981ea8b9b) (w 0x28922f8c1190955 0x143427284e109aa 0x189e0c2842f12c6 0x2a0a31bc0450c6d)))) (q (q (q (w 0x1a0434486519a3e 0x19860bc833c8cb7 0x2a6a249c18f0925 0x118c22f84410886) (w 0x19ae5608b9488bf 0x1a413d89710acd 0x1a1c56086bf0256 0x24045648cd30d0a)) (q (w 0xbdc07d80f711fe 0x62c6a6828b05de 0x9ee3a88069862a 0xf1464d869b020d) (w 0xa2e2f584410886 0xeea336c47d1571 0x1c4c35c819f0772 0x4a21dcc5c10e22))) (q (q (w 0x179c5c345c1833e 0x4ac5ee806d096a 0xc8e1918248896b 0x347a345c4230a15) (w 0x9442a24693833e 0x16e419d869b849a 0x2dc33687d48b73 0x1b4618986848cdb)) (q (w 0x14ba379c5eb1791 0x183c28a85531a72 0xdca37ac5ad101a 0x33bc37bc6590bc6) (w 0x1f1c3e185190dea 0x1f4c2178901016a 0x29cc090828a8deb 0x26042cc89390b36))))) (q (q (q (q (w 0x1f0c3e787cb1316 0xde43e3847d0f7e 0x1f4c217850d13ba 0xa2e05b87d5016a) (w 0x15dc40686f70235 0x1efc4ee828b0dea 0x2d41bc87c70f46 0x46e2cb80b70faa)) (q (w 0xf52145caf11535 0x73465482c9051e 0x154c2aa85a5073a 0x183c28a85770dea) (w 0x11dc2d6880d0f96 0x1f4c4ee842f13c2 0x1f1c3d187bf0236 0x2dc3ea80b506f2))) (q (q (w 0x1b042a48a728237 0x119429286b306d6 0x195468489e1045a 0x10bc286850509c6) (w 0x1f0c3e787d306f2 0xc6c18c80b70faa 0x46c4ee87bf062a 0x2dc3ea80b50f8e)) (q (w 0x2ae405a87c709a6 0x1f1a05ac0b70faa 0x19b43e480511726 0x46c55987c08237) (w 0x19b43e480b50fae 0x1f2405a82e88237 0x108c2ce42e98cda 0x1f0c3e785070a16)))) (q (q (q (w 0x141a23bc18b0f7e 0x62c23b87c70066 0x46c3a582e90f82 0x1f4a08dc66d0f92) (w 0x1f24019874b12da 0xce3e387c10cda 0x102c1b782750ebd 0x10bc2ce8c0500d6)) (q (w 0x1c3c3e989dd12d6 0x62c019858b0b1e 0x1efc3e187cf0f82 0x2dc3ea874b0236) (w 0xe2439c403385d2 0x295205bc94b17ba 0x134c4d3411b848e 0x1f2401980510f8e))) (q (q (w 0x360c0f780338cda 0x2d43eb803302f2 0x3442019c76d0f46 0xf440b4405181f6) (w 0x5a614c8494816b 0x17642ee822d09ad 0x91e20c884683df 0xa6665580e10e39)) (q (w 0x195c17c84031935 0x11041ee87db10e6 0x3744ad84630bc6 0xa62174c4d30a0a) (w 0x12a45d08baf121e 0x5fc0c187570e6e 0x1164308850702f2 0x104c049429989a6)))))) (q (q (q (q (q (w 0x29404e83f1086e 0xca1f8c08900e6 0x15c441a4403860a 0xbf617e80328827) (w 0x227418281c30581 0x106607b8b7a8387 0x189414b831905b9 0x194c35e85cc852f)) (q (w 0xc42c342db85b6 0x11de0c58b0a85bb 0x61a1c6c1130719 0x42c1e94187850e) (w 0x19dc50a8a7a8217 0x2d2143cba3060a 0x9940f240b589e2 0x12561b88a8483cb))) (q (q (w 0x73c12ecac904b9 0x135e18d82550b76 0x1526018803f105d 0x222c16682531b49) (w 0x13c463842538522 0x12ec08545878c1a 0x42e16081bd04d2 0xa41ee80fb14a5)) (q (w 0x143409584430882 0x274c4df89d7024a 0x9a60bf84d301a2 0x281a1eec4010a19) (w 0x29e4160458b9622 0x16761828ae7115e 0xca2e6c6a7170d 0xfc4194653819e)))) (q (q (q (w 0xfc414466d9082 0x16cc41b46f5906e 0xb7616e88348b67 0xcc31988f70c05) (w 0x174c4f687ec8c67 0x1fa4217874d0316 0x28d425384a10fbe 0x272c3ec46f78aea)) (q (w 0x1bde2ba86070dee 0x34fc10d82a307a9 0x345a98a0b1326 0x296428a8a2f001e) (w 0x174410881c6801b 0x341e385a50423 0x1154319400d8a2a 0xd40d581c10e3e))) (q (q (w 0x346c3ee82e51786 0x12945e68671001a 0x14543038a35074a 0x3637b8a590aea) (w 0x1f740068369137d 0x1bdc52c84a50e9a 0x2d243d2400d946a 0x3437b8a590a2a)) (q (w 0x362ba86070c32 0x21ea02ec05d02e9 0x1b4a172c2ab0186 0x35e43ef43a58cea) (w 0x18ce4fa84a50fba 0x31b43ec86350e99 0x1bde5998b888c6b 0x1f7c2508a290fb9))))) (q (q (q (q (w 0x15bc319874d0c6a 0x343f085790c0e 0x363d28c490fd2 0x2102319ca470e2d) (w 0xf1c5384635807e 0x14544c985d116a6 0x270c0af87648df3 0x200231ac7bd0c6a)) (q (w 0x219c3de863518da 0xa7c07282be8c6b 0x1bfe62487bc8df7 0x1c0631a883308de) (w 0x18ca382c2a51545 0x8e40294633806e 0xa7c31981ff0406 0x293c15e82c1053a))) (q (q (w 0x27d400587050066 0x18d441986070af2 0x1c0459d88410f7a 0x265211cc6351066) (w 0x37a4101463389c2 0x1bfa380c06300de 0x13e410647078942 0x11ac37f470b873a)) (q (w 0x8e631a88330472 0x1c4622684a108e5 0x1c1e31a87071065 0xcc49880bf1409) (w 0x36f400582390e0a 0x20cc37f84a70eca 0x3438388410c6a 0x21040bf8dee8473)))) (q (q (q (w 0x1d94380800d0e0e 0x1bfc3de8615094e 0x36f411c88011066 0x20ba11cc6350016) (w 0x31ca31ac76113ea 0x27b411c46ff84ee 0x1d5c2178671030a 0x1d3c369857905ce)) (q (w 0x27d43b0875518da 0x8e41408cf88da7 0x181c5458c490c6a 0x31b43f846358af2) (w 0x15e430386d30c6a 0xf362b783cc8c6b 0x1b4e01f854f1079 0x1fca2acc04b0ab1))) (q (q (w 0xfc63686d38da6 0x2fd43b047018c6a 0x134c380857903e2 0x131450f46358c6a) (w 0xb2c2ac82c8898b 0xb8c5ea45598522 0x2322171c4f107aa 0x1552383c62d0542)) (q (w 0x11fe029822308fe 0x57c31a8c6d0e9d 0x44c1e9415f8e02 0x1c060af87488c6b) (w 0xd8231ac63516bd 0x1c445f480e3071a 0xca389c44d1676 0x4345af458b8b16))))))))) (q (q (q (q (q (q (q (q (w 0x57c3d346358c6a 0x5e07180168e2f 0xe7438cc11115b5 0x1c7e53a80328e37) (w 0x4dc51980170271 0x5e22681910222 0x1c5c09bc6071745 0x4e425387ac8273)) (q (w 0x12dc0af891502be 0x57c3dc41398e2e 0x10742e486f88e2f 0x1d2237cc5750c0e) (w 0x1ec209cc15f0272 0x280401a472182be 0xaee15d80328e47 0x1c842ba81f10e01))) (q (q (w 0x27d40af89168e5b 0x15d438086070e5a 0x129c48b47018e42 0x1cb61b787ac8e43) (w 0x1eb2399c6710691 0x4e438b815f0a9e 0x136438d8b308e2f 0x1c5c50387131856)) (q (w 0x146409c8331011e 0x1cb44dd408f8e02 0x2fc380815f0f5a 0xe341e94139811e) (w 0x4e422680e901c6 0x40c3d7408f811e 0x23c48b85190273 0x1c82047c70102be)))) (q (q (q (w 0x1d240af808f094a 0xd443dc408f82be 0x1c06624870282bf 0x2afc07681a91999) (w 0x1c0607e87010353 0x66c2ba8c490271 0xcc303861d0e02 0x27c11d80868273)) (q (w 0x640094087814a 0x3b427c80b28027 0x18fc3d78013034e 0x312408184d909b6) (w 0x4430d8a350ab6 0x1eba00cc6070c3a 0x312400c8103089a 0x660198a350272))) (q (q (w 0x4a04fc4d30f59 0x1d4425a4013803a 0x1ec4396808f0abe 0x6462487ad0aea) (w 0x23c3d681190b26 0x1e9c0be8c490032 0xa1c4908c49011e 0x145439140198066)) (q (w 0x17c4047401d8aea 0x171427b89248167 0x66e28a892c8273 0x1ec20d3c6771799) (w 0x12840d387ad1452 0x31b400c808f0f5e 0x151c6538238834f 0x8ee006808f034e))))) (q (q (q (q (w 0x23c0d38d550019 0x69c136872a834f 0x6411d86150022 0x17020d3c03318da) (w 0x5fc3a885391966 0x1ab4006808f01fe 0x246c3da87510dd2 0x3407f82190b06)) (q (w 0x8ee3d7808f02fe 0x134c136c17f1339 0x12843d6808f050f 0x1fca25ac0190476) (w 0x67c1de4547994e 0x9c4177836d0d6e 0x23fc5fb8a2504ea 0x25c454e856f0ea2))) (q (q (w 0x160e18a842f1202 0x329c41a8839107a 0x209a2a3c17f0a8e 0x25b4269882b0b06) (w 0x20bc6af83e08b07 0x5fc08c85831092 0x15e411c85470942 0x3404781a7096a)) (q (w 0x259c4df45838032 0x12842c187f10be3 0x64047800d0a8e 0x8e425a8579034e) (w 0x66c5a484aa834f 0x23c08c81a70a2a 0x181c01986190032 0x15e42e984b50af2)))) (q (q (q (w 0x12fc0094019896a 0x18a43388ad30c8e 0x69e63687ae8337 0x32640068c650fe6) (w 0x23c08c8019054a 0xa9464c81a6896b 0x69e04781190032 0x12fe12682571a11)) (q (w 0xce417982ed1332 0xc54488883d0ade 0x3ec0d387f30316 0x20e41488539096a) (w 0xa9464c800d106a 0x69e04781190032 0xa9464c83a50f5d 0x8e404781190032))) (q (q (w 0xefc56c41a7834e 0x69c3f9800d0522 0x46400c82a51932 0x1d145e141a7811e) (w 0x2f321d2c5750a2a 0x2cc2358bc30c76 0x18ac5f343bf834e 0x99c36644b5889e)) (q (w 0x151e2e88c91042e 0x76c1e784510e0d 0x105c2e48a1f0446 0x1ebc18581c10a8e) (w 0x1e143038bcd0ce2 0x69c5e585750a2a 0x641528c990166 0x1eba185c08f0232)))))) (q (q (q (q (q (w 0x88c383836103b6 0x1e1420b85c9143e 0x641528c991796 0x2734491808f0232) (w 0xd423385150aea 0x151e05981a70616 0x86c170819b0ba1 0x14c612847e8af3)) (q (w 0x2ec481823b0af2 0x119c2a38b23096a 0xc2c00e8035139a 0x15d40598bcb077e) (w 0x181c3c281a70a2a 0x46400c82a51932 0x14c50f40b3811e 0xe94517848f0b4e))) (q (q (w 0x2cc25083cb1206 0x2ec30085750a2a 0x6415282a3001e 0x9ac2478176801f) (w 0x226c2e88243042e 0x2e400780130b4a 0xa9430380bb0546 0x15d428a80b30032)) (q (w 0x26fc3f8400f9796 0x2324310832f00a7 0x8e410b8c6d091a 0x2f0c44d821106d2) (w 0x3c1ea80130b4a 0xa94047800d0c0e 0x2f2c2d684a10032 0x3e05985750a2a)))) (q (q (q (w 0x132405cc9ad0ff9 0x85e4b6882e834f 0x346368899034d 0x69e00c808f001e) (w 0x18642e9863b0421 0x145400c82a50c0e 0x2f2c00781a70aea 0x17441718012801f)) (q (w 0x181c0e3805f0b4a 0x15d428a8019054a 0x2f2a0d3c21b042a 0x145430382e30ba2) (w 0x71e059800f0436 0x7041b084550e0d 0x4c2d2801d1786 0x3c0d38387038e))) (q (q (w 0x8e2007c0110166 0x464505800d098a 0x6405984a1011e 0xda4029800f083a) (w 0x11541e981c1006a 0x154c37c8c6d070e 0x181c04781191416 0x2cc25085750a2a)) (q (w 0x760078019054a 0x106c00e8c43093d 0x282c50f8553039a 0x181c28a8575001e) (w 0x3400c82910232 0x3e05984a1011e 0xce435582ed11dd 0x12fc63280fb03aa))))) (q (q (q (q (w 0x1fc40c5831512ae 0x23c00c853918da 0x209c2b7882b001a 0x1eb405984a1001e) (w 0x7605984a1105e 0x3ec340819f12e5 0x14e665835c806b 0x1ba435b85bd0cb9)) (q (w 0x2a142e581a7966a 0x1d444c08c5f09a2 0xbcc176890110de 0x62c06b83150556) (w 0xd40d341c78522 0x3dc18a818b0ea2 0xd42688204806b 0xbb417981c7108a))) (q (q (w 0xc54155886f1202 0x17c406b82910316 0x1ec439689be806b 0x7401a8c6d034f) (w 0x6405984a1001e 0x6200ec00d011e 0xd6047800d10ee 0xbac32384c91301)) (q (w 0x8e43388629006a 0x6404780d7003a 0x2acc44c87f4806b 0x23c0068019006a) (w 0x2cc00e8239001e 0x31b456c87f0801f 0xa4415286530f5a 0x3c047800d003b)))) (q (q (q (w 0x3e00c80b30942 0x4a01ac17f011d 0x4da059c4d909b6 0x2cc21f4137801e) (w 0x84644c87f2838f 0x3404788990031 0x2cc3b3803c842b 0x84410a87fd0e16)) (q (w 0x32640068035026e 0x440478119054a 0x23c006801d0032 0x3c51a400d8032) (w 0x3c62481a68033 0x64047800d08b2 0x3e35a86d4801b 0x6608a81170e29))) (q (q (w 0xfea00ec30f0da1 0xcec167827103a2 0x1ea40c587a50756 0x19dc3d380f50f6a) (w 0x19c400687b30f72 0xd40888748806b 0x23e5f48702806b 0x177209bc37f08e5)) (q (w 0x9b43a441a795c2 0x1ecc55687af094a 0x1eb426987b9001a 0x1ecc55687af0942) (w 0x28a10ac7b9001a 0x199c6e085ad0166 0x1da431481030ed6 0x8543de86050cea))))))) (q (q (q (q (q (q (w 0x12843d7800d1b92 0xfc3d687b9085e 0x85455987bc8147 0x15fa051c0a30f5e) (w 0x28c3048617001a 0xdfc38842158cee 0x13244d5421b8166 0x13bc10d84f9007a)) (q (w 0x1ee421786170ed2 0xa1c3d6421b8c12 0x12dc3a482150436 0x242210ac0a30cee) (w 0x2ab43de40a38146 0x343d980a30437 0x28e10a87af0f72 0x13dc43c84171249))) (q (q (w 0x44460a42158c1a 0x8ee57588628473 0x28c3dd8ab311f1 0x9ae53080328487) (w 0x271a121c2430f79 0x35c2f485e71ac6 0x16dc57285dc84db 0xb3e51e87a4850f)) (q (w 0x14fc18685e10cb1 0x91c3d981750b5e 0x126424b860f0712 0x90c5dd84df0222) (w 0xca171c0a30f76 0x14142648c6b059e 0x113421782e312c6 0x2d9a167c1910946)))) (q (q (q (w 0x14ec0668afb150a 0x5fc6b58b350f4a 0x138c27487b50f52 0x1a6c66942e38486) (w 0x2312185cbf70676 0xe1e3d7836180ae 0x10bc0bf82e30a15 0xbd440a42e38f72)) (q (w 0xe9605f8b4b0066 0xda41dfc99f076d 0x1da43d483a51612 0x1e9c1c484c90316) (w 0x27c1d0847d05c6 0x27e00687bb070e 0x1ee21c3c0d71421 0xb8c3d3809f12da))) (q (q (w 0x26fc5c0850c813f 0xe9608c84d30b26 0x3dc2228cd302bd 0x1e940c587b50f52) (w 0x2c2405f85b9024a 0x19c1da850d0992 0x1eb41c4809f0f66 0xb8c3d3818b074a)) (q (w 0x27e1b483610f5e 0xeea0afc27b0f49 0xefc1c4809f133e 0x343dd409f8712) (w 0x6143d343a58f66 0xa7c01943b58146 0xefe62b819e853f 0xcea0d3c5b7034d))))) (q (q (q (q (w 0xc4415441b97c6 0x5e42648960883b 0xc43c08303115e 0x119e339805706c2) (w 0x1e042338d8b1545 0x119e02b83610062 0x20bc4f78a3d12c5 0x119c41984e70066)) (q (w 0x227a23fc0570062 0x42c44b876f00ee 0x5fc1f6410b8b46 0x20bc4b181790216) (w 0x20cc273847f060a 0x18441b084a908ce 0x42e02b803108fa 0xc160be80cf118d))) (q (q (w 0xa8a0dcc1b90065 0xae401942a3854a 0xaf615e80328573 0xca075c0eb0065) (w 0xb0401942bf857e 0x38607080328583 0xca072c0e50065 0x3b401940e781ce)) (q (w 0x6f60de803281db 0xca159c2b30065 0x6fc019429d853a 0x7160e28032837f) (w 0xca15bc2b70065 0x243401943098612 0x2ee15280ba86c3 0xca233c7290065)))) (q (q (q (w 0x25bc019447f947e 0x8de11b8032891b 0xca247c92f0065 0x293c01944b59496) (w 0x131653d8032897f 0xca26cc55b0065 0x2bf401944ef915e 0x151e57480328a77)) (q (w 0xca2adcbf10065 0x103401945759812 0x15e63b78032881b 0xca2bfcc6b0065) (w 0x233401945578aae 0x6860d080328b07 0xca2d1ccdd0065 0x2d2c01945b99742))) (q (q (w 0x172e69180328b93 0x3452238c4710065 0xc0c01945e1854a 0x17c647580328607) (w 0xca276c4ed0065 0xfcc0194607915a 0x18561528de087e7 0xca16fc2a505bd)) (q (w 0xa940a941ed83da 0x8fe152823e82a7 0xca234c4690065 0x3654019461d951e) (w 0x194e1528dec8c57 0xca33ac6e70065 0x3f401941c98392 0x1b36472803281fb)))))) (q (q (q (q (q (w 0xca1e4c3c90065 0xd6c01945858b0a 0x56152801486b7 0xca152c3f70065) (w 0x333401943f79686 0x16ae2d580328da3 0xca14cc2990065 0x70c019401f803e)) (q (w 0x1b5637d80328387 0xca2cec59d0065 0x6a401943cd879a 0x11842f589c68067) (w 0x20a20d4c029004e 0x1242230c831001a 0x1b9e39b849180de 0x24fa0e7c1cf1221))) (q (q (w 0x182c5c146f99252 0x18c414e86028df7 0x1c063068b248c63 0xd1664683450915) (w 0x36022d0c22d0b41 0xc452c47078cee 0x17d62fa82bc8e17 0x1c4e3f985a30f5d)) (q (w 0x65428684310e6d 0x17d430d471582f2 0x1c5c2f981a48e2f 0x6960758c790c3e) (w 0x260230fc01d1a01 0x3a438e4717817e 0x63c5d78d41027e 0x16bc633873700fe)))) (q (q (q (w 0x20f42b487731082 0x1fcc41f800d106e 0x4643698cf9104a 0x1e1438346d3907e) (w 0x1b4e3d786d3107e 0x95e12b825b1291 0x1ebc42087851b05 0x11a432085ca84b7)) (q (w 0x6fc25f86d10706 0x9bc664848e88d3 0x1c74617873718e6 0x155c1758469121e) (w 0x1e143d781bf0aea 0xaea234c71301d6 0x12a45d74641853e 0x117a383c6d30c22))) (q (q (w 0x177c2d8870f10a2 0x10cc63382770d7a 0xbdc383873716ee 0x10c41b883d05de) (w 0x1f7c147855f0aee 0xae400480bf003e 0x1ebc0df8575096a 0x209428c883905d6)) (q (w 0x9dc41e457588d2 0x1c3e0c783f08e0f 0x357413787070e6e 0x30ba389c575003e) (w 0x7e439b81cd1886 0x155c04b826f0e0e 0x1c4c15e828f0fbe 0x24ac0fc4707837e))))) (q (q (q (q (w 0x31cc39b471b9b56 0x15d43c280f50e36 0xa3c3ef8557012e 0x6fc38982bd053a) (w 0x198409a471b8e0e 0x15d438987070e36 0x25e3d78557012e 0x32ac00f80731a49)) (q (w 0x65436984690c22 0x16e22abc0970fe6 0x1b4c308890f0952 0x25c3f98557032a) (w 0x10d441e409788d2 0x209426981830a1a 0x25e04b873708d2 0x2fea0f0c35d03c1))) (q (q (w 0x3fc6a889750a7a 0x12121aec0d309ce 0x13942d88397141a 0x8e0a18022872f) (w 0x1ef2234c0490d11 0x279454a44859126 0x11e229ec06d00ce 0x2fbc05f8afb1a5a)) (q (w 0x202407a806d00ce 0x135426684df0e02 0x25b44b1809f0992 0x18343dc8bbb085e) (w 0x1ebc22687a90f6a 0xb8c3d3817f11b6 0x1ef43da815e813f 0x27e17187a7013e)))) (q (q (q (w 0xe241d5830b0f65 0x309c38c86e50c1e 0x15fc1b4829b16ca 0x246c251844d091a) (w 0x4440c28aa10c9a 0x27c3a487a90f6a 0xce20afc8db0f5e 0x19340af82f50756)) (q (w 0x236c3d78485030a 0x1ee20afc09f0e92 0x2eec0af87a7059e 0x236c3d7809f0e92) (w 0x45414d808e813f 0x83424d84f9022e 0x1eec30484a1089a 0x286c3d9408f813e))) (q (q (w 0xdfc3d887b9001a 0x13e43de829b08e6 0x128422684fb09e6 0x27c3dd808f0712) (w 0x126401a8a7e811f 0x1824250844d011e 0x1eea01ac09f0f76 0x1d22047c09f0ee6)) (q (w 0x1ee404784a712da 0x181433883490992 0x1eec05187a70ed2 0x2ab43dc408f813e) (w 0x1eec3d7800d0f66 0xd404787bd013e 0x57e3028732811f 0x83604784db09e9)))))))) (q (q (q (q (q (q (w 0x1ecc01a821b0f5d 0x86e04f87bb001a 0x83444d85a509e9 0x23c04f87bb0436) (w 0x1ee401a87af0206 0xaa411885da806b 0x204a047c2f304ea 0x89c499409f862e)) (q (w 0x1eb40c087b8841b 0x10b44d44181806a 0xf6c697421b8f72 0x278467785970537) (w 0x13a43dc842d085e 0x14643d4824309c6 0xb3e01a87bb0302 0x8b42cf85731a11))) (q (q (w 0xf6c35a8a970e12 0x14bc2988041070a 0x2782020c5190b2e 0x1043dc82e3885e) (w 0x1ea43da84e309d2 0x16b401a87bb0302 0x123a020c00d0a2a 0x17642cb864b047e)) (q (w 0xd243dc842d085e 0xb3c02087bd0b8e 0x60426f87690b5a 0x106006860f0a2a) (w 0x1ef437d826500bd 0x14542aa818109be 0x14bc1b4821a80bf 0x10428a85530712)))) (q (q (q (w 0x1e9210dc00d0c1e 0xb8c14786550592 0x16946bf87b907aa 0x73402f821b0b2e) (w 0x1042a98555073a 0x1eec30785150302 0x10942ec4041801a 0xd449d87ac80bf)) (q (w 0x86e0c287b9085e 0x996121823f8f4e 0x1eb43d487b504d1 0x4443a487a5006a) (w 0xd7c39386b8859f 0xb2c02581d50d56 0x100c15d430b8592 0xc5c05f89d2862f))) (q (q (w 0xd43d6828f0bd6 0x250c22f435f847e 0xeae21784e919da 0x1ea43da8317017e) (w 0x8fc3dc85390302 0xd7c16482cb0096 0x1042af87a504ca 0x1c0a164c0350f5a)) (q (w 0x14ac1d084af0b56 0xa7c324849f0932 0x100c16485fb0c02 0x340c084df006a) (w 0x8fc16780410c1e 0xb2606b8558847f 0x252402589490756 0x1ea43da823f1116))))) (q (q (q (q (w 0x1ee429c847d0302 0xd43d680410abe 0xdda11fc7a504ca 0x1acc1b582cf8dba) (w 0xb8c684822d19de 0xc6421784e309d2 0x1e9411f86550636 0x1042af87b904ca)) (q (w 0x1ed400685390f76 0x146401a87ad0f52 0x1c2020c47d0302 0x29cc06280250132) (w 0x163c1b5868d08c6 0x33bc35986bb09a2 0x30341718d09045a 0x15a43d487b50f76))) (q (q (w 0x1eb421787b30b5e 0xed44b54099806a 0x1ea43da86bd16ba 0x3422062c0350f5a) (w 0x16bc2b480c504ea 0x1e9404c80a30f4e 0x60427184e90f66 0x1e9204cc0410a32)) (q (w 0x3163d985af19a2 0x8b60d38ced09fd 0x1ecc2d78569085e 0x8b62d7822c847f) (w 0x104062823f0131 0xdac21483b68133 0x77e0ef8338818b 0x13fa04cc0990f71)))) (q (q (q (w 0x1aa11fcae1049a 0x22aa126c4011a62 0x1ee2132c4cb09a2 0x90c3d3835f97ea) (w 0x1ea43da82650132 0x1eb404c847d0302 0x143c43f4265806a 0x16045d88c050bb2)) (q (w 0x1da40af87b91b92 0x1ef402087b309be 0x108c0c0840b0132 0xd43d6891504ca) (w 0x11041b5840e8083 0x222a04cc02f036e 0xd7a0c0c9490096 0x9963d380410992))) (q (q (w 0xd1a1afc64d0486 0xddc221804901be 0xdcc062846314e6 0x262062c42f06d6) (w 0x8bc4ad846306f2 0x1ed406e89870ea6 0x10426485190f52 0xd7c3de80350f5a)) (q (w 0xb540e8830a8133 0xbec3d2820b05a6 0x1eb43d487b50662 0x263c66940df806a) (w 0x37c3d381850622 0x10b45e340df8f6a 0x8a4119820b8f72 0x117c04c851901be)))))) (q (q (q (w 0x1b2c37285e30bd6 0x1104231836b0d92 0x13241bc87b513a6 0x1ef401a87ad0082) (w 0x82a06fc7a906be 0x50c0b082350456 0x326c3794161840e 0x110435c869504d2)) (q (w 0x82e1888bf6840f 0x37c0b082070f49 0x11041b586c90d3e 0x1ed44e984630886) (w 0x13241bc803f0f52 0x1eb41af87bd0082 0x70c0b940df806a 0x5e40c284c10f4e))) (q (q (w 0xf6c2c78c6909ba 0x10408880990ed2 0xd43d6803f0f5e 0x60c5b4872a8083) (w 0xaec3dc89b9053a 0x2643b484030386 0x2663d380350f5a 0x58619d8ac919a5)) (q (w 0x2e4c18a8c0b1666 0x1e940208099030a 0x1ed406f80bf0b26 0x1eb41af87bd0f52) (w 0x41806a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,32040223829836485148057604),(4,8560320698774942154901),(5,139649050722388),(6,2040039),(7,2150183033198864486649485104529412),(8,163),(9,14631420108),(10,83572884037685),(11,69823436044575708191858801),(12,968379483135443008),(13,3006815),(14,14352044306644888641580),(15,7895895596213285339188),(17,698225385201766319416934547461),(24,14295179351),(25,990910679572586548),(26,1745064),(30,9187478468785342161058),(31,712789),(32,16644874408),(35,2555846072693576625350106126057492),(40,30238247649287),(41,279806489139340884292954800132),(43,66527433515093),(46,8191250689517230866567),(47,508967238281003087),(48,10939588632),(50,508963937195270151),(52,4685950412570973626393),(53,508963938873499696),(64,8449613206687674122437),(67,62871669612198455084646532),(71,34156213156219589218418733),(73,999912927468396679),(74,1144040757646008425),(75,1031441972680376372),(77,972869339471618183),(79,572019281391788079),(81,16711688360),(88,3763527634444456501268),(89,14832804046),(90,9445881518899636953303),(91,4990022472861050969603798968434708),(92,105559290806297),(93,12013756469),(94,4685981960860726648879),(98,18777455063628292959781907323523973173),(100,32038895686787773938122796),(112,84122639949876),(114,117107988783156),(115,84122639835188),(117,117108257234996),(118,117107988668468),(119,314468809980991518524173336585),(121,770065),(126,990910679572701236),(128,2213847997219260760069),(129,125358621130839),(130,279806488733480980127232221216),(131,84023517582450822507331602),(133,8523265023309328867383),(141,15905955972),(143,3837386693622905561120),(145,29140346839060),(151,125351507066965),(153,15089945617330784911409),(155,69219120722233432773116110),(156,9445881518899704029391),(160,2068969206095951766085968437755908),(162,118210050556051),(164,77078245444445487419154622),(167,262463238002875734109953630214),(169,684603224292237336),(173,66498779337617298539855896),(175,1148554809077104802),(176,1000293939048362538285947871264),(178,7674638251220450508936),(180,10847144912741254455302),(183,9371617095063800545304),(184,1026926276277772352),(189,1677901841),(192,34088551882759),(195,9445602264933461147793),(204,14966202433),(205,1148554809144099004),(206,35738154827801),(207,1787965337627672585),(208,9187523500929902125108),(210,9445854480808056922164),(211,4686022496006152257583),(212,3136185197056112009221),(214,77078207947412309178630166),(216,3984965149814423920645),(218,1315079681447600132),(219,1315106069726666756),(220,95119098552372),(222,92919806599220),(223,125905424130100),(226,125905155432500),(227,9408879926217608274082),(228,75264044945690457300566068),(229,3837377681477190918176),(231,4685936901221664571439),(233,727945317164594566679901880326),(234,1324114368627269638),(238,572019281996005463),(239,35738289020960),(240,2150185507567564412943017328033796),(241,126457663250599),(242,126456656355462),(244,30238717452295),(245,468429892758446116),(246,783719254767861812),(247,2292184664061653044444680373518352),(248,136904768675993),(251,18777495539307656041419178430643232774),(253,8449599695888791535749),(258,50583239761940),(259,21103644581454906052675932435790618668),(260,139646433435753),(261,14905541226988472598572),(262,270246217769164845),(263,1806001728584532012),(264,7896071201958834642969),(265,4685981958661636407358),(266,9445881502405955829967),(267,954813704175099929),(268,5839118358),(269,1376321),(270,7181500496),(271,171519927308717828010754015798873943457824),(272,77380660763244850986803225),(273,102266259734690),(278,4685981958661636489263),(283,140749368041524),(284,972895729965277332),(285,34155991687203214269472790),(287,4685968447862754123823),(288,1148555360443424943),(289,12953387134),(290,463918594536169494),(291,15436669071),(294,4169459613798350053421),(297,17614360195764928077464281604348329988),(298,30239925592079),(299,61026586763311),(300,75564800210649976077156384),(301,963876433867817046),(302,38387453335714109019439118),(303,126455716831366),(304,29139474259987),(306,15369502888),(308,477428294175088665),(309,103366039478324),(310,454917993894682649),(317,572015431154851865),(320,69826572378177),(323,4685981958661032509487),(325,17614380569794185185865211228478169106),(326,62129789829224),(331,571990141984759834),(332,7895751450785418485812),(333,8707908163813708038221),(334,12550823988),(335,12013690932),(337,102266595065909),(338,1031448572636536884),(339,31435797966661147397955637),(345,103915862532148),(346,4169432579004164341805),(347,103914923008052),(348,103366039732276),(349,103366039601204),(350,97867541938228),(351,846774597487591476),(352,103365100077108),(353,3837386691972967055367),(354,14610393321809858019360),(356,3173222820734921252885),(359,118478567704415437069074500),(363,9408870920117932269730),(364,77078245403915839551840418),(365,4538376475924081524780),(366,125358687854692),(367,864796144500572213),(369,66528037683308),(370,247607957346947703477348016134),(371,136904768676053),(372,38387305905893201368506421),(382,1031430430090666036),(384,122602459422742),(385,77380661164101506740518964),(386,35737685041177),(388,12684992564),(392,14905541226988472623148),(395,106114818670644),(398,1315106070867517444),(399,32039153918684608174850087),(400,106115422896275),(401,71334445664062866655125668),(403,126450683068448),(405,140200551743650),(407,572024230267854903),(410,968361891083747464),(411,508942496182009901),(415,508963389050642457),(418,70126220505419381507285014),(420,9445881518899100090530),(424,122105677222655503660146720),(427,70126220951342823417462991),(428,123314603033276678683533360),(429,959348643239198744),(430,4685864838129934082069),(432,8560158540048412770356),(433,9076798001593970188423),(434,950348591616016516),(435,74357424381469331744276617),(440,247727118711201797),(442,262473817100029646078455365636),(443,98531291680774055686422596),(444,8523579471),(446,11953940565911115702276),(447,1031444175731146949),(450,116561924366468),(451,262471096758649569836190138393),(454,8523368657784918974599),(459,508963939410436175),(460,463918594066161671),(461,12027736550504854511622),(463,963853888912793621),(465,32989040254995),(466,11275272294),(467,126457663250566),(471,468429891281559557),(476,1405099412452998472800808536914027672087240722),(479,14647178713120188342281),(482,15053020595190753755202),(484,574473397570477062181033656372),(486,6936484734004196188212),(487,932334193106534532),(489,9798992004),(491,4169450606598088564753),(492,8707894651364618567821),(494,52232976982048),(495,57180846399558),(496,6778691604),(501,508962289404715020),(502,117661972496408),(503,83572547657752),(504,792721505616273543),(505,1044961018973847604),(507,137999716352052),(509,2292174748450641606618551584735238),(513,12953559092),(516,69825968529475),(518,1153058958325850164),(520,7584071745),(521,1026938370905677910),(522,71335183677961896652873934),(524,144296838723706290810476723457673614516228),(525,314470925970241356379577516064),(526,66527634841684),(531,1744450652739608897723787269685252),(533,33249297426088228964261943),(540,1712272),(541,1071984270166769830),(543,1148544913338015906),(546,14942159954874007175174),(547,31435871731116694447521808),(548,136353804877944),(549,14351972260597132320786),(555,1004420378876600466),(559,3911124121526621863942),(560,116556286443604),(562,279807395833728110513388732462),(563,9408870908020284194868),(564,15089756444153048276996),(568,135802303840308),(571,103908211408921),(573,7859245309593845407878),(575,103363288014900),(576,9150544411403207360632),(580,1035933475935019072),(582,968391031027605556),(583,103915527094324),(584,3556974609),(585,84122572824711),(586,119988322814696793961603095),(587,999917878962077846),(590,32989040255001),(602,124807187562548),(603,136903627645081),(604,14757823148216879308818),(605,869287647083921543),(606,508967238012543053),(607,124805576818740),(609,9445881518899636715694),(610,1153057309595238452),(615,1116976278525354005),(619,572013781216280623),(620,1026939476591665204),(629,69825095983126),(630,9408816864825225453620),(631,140202498072628),(638,544991085953859592),(639,554003234286264358),(649,213861857525859),(651,15436906723),(653,69825297080375),(658,4021840609816753848364),(662,4649056922774018629678),(669,9445723861022412013620),(670,1744450652135109107939674236813321),(672,4169432591651031146543),(675,131404324462644),(676,8121090135),(677,972861642219069576),(678,876648),(679,7583998017),(680,292764215503224854),(685,66498779337639290651852852),(686,36573806527539157284364295),(691,34156065519223752456937527),(700,689132665597231156),(703,990910129816936500),(705,135802303709236),(706,70126220964851420188672052),(707,1148538315999994006),(709,65289927318511755197464628),(711,5704884256),(712,5704785973),(714,540386012767004436061959545183231520325636),(718,1148543262258266164),(720,468429893160804397),(721,959372834844647476),(725,846766900167876660),(729,126458199482470),(735,140204444451004),(736,14647012049694654382098),(737,13503584176538181550126),(740,7859209280796557885492),(741,8117526774614707970100),(742,122105345158762321230069764),(743,131407076245678),(744,139654017433774),(745,17114800360),(746,57181383335972),(747,7121289985950399873177),(752,105565801275445),(760,1148524019194167348),(762,135800693096500),(763,4685936917166730780727),(771,9445881505701067653172),(777,14831984672),(778,5071211535724672348083226269925429),(782,5030607092460592083655852393824308),(783,262473513872351470606270898180),(787,4169441590052045463607),(789,9445858986604090376244),(792,9408947487359112798260),(793,6107619350),(794,69823657410009289765101700),(795,47832446869511),(800,103364026327092),(805,1117022464725483708),(808,1010278759882453742658697838624),(809,684630166488514613),(813,2292174754797908037496875211866116),(817,1179729),(818,972894627769229424),(821,122406174453914506969112582),(822,139652339761278),(826,959370086669557812),(829,1751936540138848260),(830,25994340200031293565616132),(831,1769950938648330244),(832,1787965337157812228),(833,67626139820052),(834,1751958533056086060),(835,1823994134176776196),(836,1842008532686258180),(837,6308880416),(839,972861642219094161),(840,62129789829223),(841,262472003526792244404217331721),(843,3252503),(844,140204444410009),(845,468430990793383983),(849,2400521),(850,3252517),(852,3350821),(854,3252519),(856,3350823),(859,1783483730447679532),(860,14499618272979467206722),(861,1819512527466643500),(862,1842030525603495980),(867,11252991316006586122306),(868,14794766178158820032578),(870,117110606028852),(871,38085074315869460290191404),(872,116009483796532),(873,117658012811350),(874,959370085729984564),(875,3252549),(876,3318085),(877,3187015),(879,3252551),(880,3318087),(882,14942340130748496445506),(883,963849490866282521),(884,14610298737421724516418),(885,15052948535398095282194),(886,218259904036963),(887,224307217989731),(888,1121518367436087446),(890,126458200227942),(891,2576145826152680083254965986304032),(892,18112881613224183712896950776420016174),(893,1148548762367148222),(894,3318111),(895,62126769537041),(896,9408839394920943370390),(898,127003794268213),(901,117655865057334),(903,96767292088455),(904,1121517267924459716),(906,7896075746796725043286),(907,81920395018325),(911,56823350899569048402034740),(918,116559507660869),(926,91813382119477),(936,67),(937,414377898989232148),(952,4058752127208975163439),(953,17114800344),(956,2150098844208105591415719610859524),(958,1117012568181407864),(959,2292169807571370293487072987627524),(961,6235720156976914792583),(963,1125962036229447697),(967,59380540940373),(970,14831714369),(971,1148555360644636767),(973,35738289045529),(975,15906668685),(981,963875881494413376),(987,869278299422359576),(994,1153058958862942412),(1000,508966138500735047),(1005,32989040254996),(1011,9445602263832808669337),(1015,35737685065760),(1021,1116976830361927800),(1028,4990022472863264538348699038982152),(1029,62128111853600),(1032,1144039658134085701),(1034,25994340362177373765050388),(1035,125352446599222),(1037,1144039658134380649),(1039,1116972980930379896),(1041,1026937271394050132),(1053,7305658333200229924999),(1071,963817603284246548),(1077,7584071757),(1078,126451958226998),(1082,382838957635182617),(1083,382838957366747161),(1084,9408812373322977894598),(1085,247607957346947703477347958790),(1086,1071984270166614182),(1088,572024230469492798),(1091,963840145017544767),(1093,34088551882774),(1094,140754603049180),(1095,6174547985),(1096,32946918338680238968946732),(1097,140202162692249),(1098,76774759259628858072088592),(1099,954847243776589908),(1100,35737819324441),(1101,140204444582108),(1102,106115691282594),(1103,972883632652992648),(1104,495453140528439366),(1106,140202498072764),(1108,141303955308608),(1109,311992929939422362203222278210),(1113,9371972879436846129237),(1115,141295700869184),(1117,1031445273564831917),(1118,572017632124526614),(1119,1153061705292841113),(1121,140754603049148),(1123,292763115857379348),(1125,1148554259388268664),(1127,4685941425714630418487),(1128,869296994543542434),(1129,30240126828564),(1130,136905774579798),(1131,17046528094),(1132,9150274193224595308596),(1135,1035933475532513344),(1136,689132664120836148),(1137,262470492037476332793191841836),(1139,391851654179504153),(1142,7822068051780827291668),(1145,572019281996005438),(1146,97926828761958442332684358),(1149,468430991934283783),(1151,571992890495336480),(1152,8523571262),(1153,999920078253867162),(1154,572004985794387993),(1155,454910295635566617),(1156,140204444418241),(1157,1026904286045216792),(1159,84122774044758),(1160,571992890495352870),(1161,9482747966750613733440),(1165,630816),(1169,8560320698775009263749),(1170,1153061708850118878),(1177,32989040255012),(1178,959382182505381981),(1180,55531511914578),(1181,5704908832),(1182,5704908865),(1183,15053034108739421585474),(1184,1044961022799618212),(1186,46733271162933),(1187,468430989786751023),(1188,34088551882790),(1189,508962288934977606),(1191,81919790981188),(1192,3984965149814021595204),(1194,1148544911526043810),(1195,571992890495377446),(1197,5704925237),(1198,30240126844950),(1201,7584071712),(1202,9445881521099734106327),(1203,1026926273861558336),(1205,7584055328),(1206,62128581517337),(1208,69826572312638),(1210,572004986129932313),(1211,105561237299264),(1212,83020040880215),(1214,83015275585544),(1216,55531511914516),(1217,508963388580823108),(1218,1026871298280046612),(1222,125350030385206),(1224,69826572378144),(1227,382836208453320729),(1228,32040297616812779986280454),(1229,8412580039323250327572),(1231,1376337),(1232,9408884439714182652111),(1233,1044961022798503973),(1234,108308070047764),(1236,62129386864708),(1237,6174670873),(1238,7584055321),(1239,125351037206553),(1242,7583997977),(1243,141303955308656),(1244,7583997984),(1246,55531511914521),(1247,5704810521),(1248,62126769553425),(1250,69825297104947),(1253,136905708339393),(1254,1044961022799356068),(1258,391858252256043033),(1259,6308929568),(1260,1116976278525190177),(1267,6308675616),(1269,508942496047562769),(1270,69824827490336),(1273,14905478176593689370656),(1275,18777495598732707710884520403124232238),(1277,7600851279873414643848),(1281,56630687997974),(1283,972895731307806868),(1284,9408947481861890392214),(1287,5192928283521803164900275335512086),(1289,136354743648361),(1291,633900866722624247685914992850),(1293,572019281996062790),(1294,572024230469492830),(1297,495453140528439334),(1298,2292174755704676234238833056997408),(1299,56631627538470),(1300,6778691609),(1301,279808000370424893023302664236),(1305,972865490711134341),(1307,2150098845719594947859730302967830),(1308,1153027620096721041),(1309,56631157776406),(1310,51130982113313),(1312,1035944471051493460),(1313,117655261208647),(1315,9076843046387410083975),(1318,2150187977402165231818591191613446),(1325,7896071221203576725568),(1326,122105677222655503324528672),(1329,47832917008403),(1330,116558434312327),(1331,106115557081250),(1335,1130533264211607716),(1337,62129386848264),(1343,140754200223957),(1344,1153061708849987774),(1346,14647012062339038109700),(1347,314470926228558835352844386362),(1348,129757137567923),(1352,1153061709118283964),(1354,25994340335139282386731012),(1355,32946918338680239438708780),(1358,34088551653395),(1359,6107603012),(1360,8523571232),(1362,140754602877118),(1364,4501460462632102674469),(1365,130307430523052),(1366,69826572509271),(1368,954851641956925456),(1369,17114521793),(1370,13221855373),(1374,77380661411823678454726776),(1376,1823994134646661126),(1377,508967237810921489),(1378,9187514495383337353363),(1380,69822679752751),(1381,1148553159809441982),(1382,1182079702824601934320332160512943456423944196),(1383,1067415241476603984),(1385,140204444328124),(1388,35737685082132),(1390,9408965508355497582782),(1391,1117010915222388856),(1393,468430992672809039),(1395,140203571814588),(1399,1004420927289540672),(1402,9445881510103007027406),(1408,125351037149249),(1410,3837377684776262672452),(1411,468430992873545735),(1412,990910129817288852),(1413,103908211408928),(1415,1148554809479495852),(1418,1866194634914819644647154707906564),(1420,74357129229057801099329671),(1421,972895727079120967),(1422,468429892288651341),(1423,58830852235332),(1424,69826370846779),(1428,8412688192243149996164),(1433,14942434715137905098818),(1434,14610393321811133169730),(1435,12913288357382778961998),(1436,1004420928631717972),(1437,1121517267924459668),(1439,14831829024),(1440,14027423943),(1447,122105677222655503794348064),(1450,14965932064),(1452,131407076245695),(1454,15053020596840490975298),(1457,57179168251921),(1458,57179906801696),(1460,7121298999747663904913),(1461,896286152419237989),(1463,130307430326404),(1464,468430992672677920),(1465,468430992672677956),(1467,463906499438460975),(1471,109408386940996),(1474,10847149425139122552871),(1475,88255422209552704338296836),(1476,122106193763037305243082784),(1478,140754200223897),(1479,7584071772),(1480,6308438033),(1481,6308929601),(1486,125355600846953),(1489,136905708208321),(1490,69827176489039),(1491,88255274563518880117104644),(1492,609136020532996765652402487430),(1494,55528894382085),(1495,118757524643975),(1496,62129319985231),(1498,1126025815689494701),(1499,2555846084784015570761246197710914),(1500,7584071697),(1503,62568921720526574835605640),(1504,1031448573777649828),(1506,9076770979996407218326),(1511,136903627808961),(1512,508963937866588197),(1513,121510666338511),(1514,140204444467390),(1515,468429893161099300),(1516,9445858986605231325346),(1517,1117014217918627960),(1520,52232909922324),(1522,69826572509251),(1523,9224480049372071608498),(1524,990910679573217413),(1525,3556974614),(1526,391843407708028953),(1527,35735805804564),(1529,1002768005627685544232784904196),(1530,7584055361),(1531,4362584124),(1532,549493036112338997),(1535,9445881505701805949078),(1536,5704802357),(1537,8121098307),(1538,57180980633668),(1539,8275502925988131246488427080302658),(1541,69823350931511),(1542,495453140528062471),(1543,46733606707253),(1545,572019280922026009),(1549,50583239294995),(1550,977398225181523992),(1551,35738289086496),(1552,571992890830938160),(1555,9076770979996205965462),(1556,47833453633555),(1560,50583239565331),(1561,47832447000596),(1563,9408879927867479834831),(1564,4686022496006085025847),(1565,9076798002144061571207),(1566,130307430326444),(1568,999917878962151559),(1570,1121518367436087431),(1571,9076838537839242788999),(1573,57179772289032),(1576,77380661420850670529659086),(1579,56630687506451),(1580,35737819324436),(1581,35738289143833),(1583,29139205824517),(1585,571992890495352854),(1586,571992890495377430),(1587,508967238012248081),(1588,122610379292876),(1591,1108005919353659542),(1592,9076798003793396162710),(1596,1153058410315030681),(1597,51682885427219),(1599,972885831676248197),(1603,972861642218995745),(1604,9224227824150620029075),(1605,110016382124033657992216644),(1606,423386197419933718),(1613,2576128490155799620174094440783916),(1614,122106193763037305243140128),(1616,869299194304921649),(1618,15436030057),(1624,16040902799),(1627,54432000286740),(1629,9371914347487110922366),(1632,2271793298505211346584496205070345),(1634,14831714336),(1637,62129185644621),(1640,69826370822199),(1641,1819512527936528430),(1643,69826370871355),(1645,6174670865),(1647,15301812329),(1648,569517103203430547493825347719),(1649,9664430112),(1650,1148555359436914863),(1651,15089828501747556081668),(1653,6107586640),(1654,508963937866604583),(1655,2292184663457042605729569818902594),(1661,1121515611743748120),(1662,30830043577577798159613956),(1668,62129789796400),(1669,136905774579814),(1675,631424986976103888759909777558),(1676,74357498236005668642668679),(1678,14905446628856175190060),(1679,14610298740171107565634),(1684,7584071705),(1689,454899300049502253),(1691,508967238012370989),(1693,9076870068535266394247),(1694,1819512527668027438),(1698,57181383270470),(1700,1121531562515169449),(1702,571992890830938137),(1707,121503618703385),(1709,391851654649405465),(1710,4362567728),(1717,7583932448),(1719,14905446628856040955950),(1725,508942496047505425),(1728,1153027618821652633),(1729,1148524019194282144),(1732,6494042131851214160008),(1735,1153058410315161769),(1739,8121032758),(1740,508942495712141344),(1741,1044961022799544357),(1742,70126147164355522724274196),(1743,279806488622746453795064176644),(1745,91812912341014),(1747,680113367083835445),(1748,6308765713),(1751,1153061708849864897),(1754,69826572378137),(1760,1153061708849864894),(1763,262463237855265752722788368388),(1767,504450990578335769),(1769,47832447229977),(1770,1143997876692246581),(1773,105557210349621),(1778,35737684877334),(1786,17593863946245),(1787,126454038577185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722098 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10602080a304c9 0x1ec45ce85610749 0xb3a04cc7b90082 0x188432c40a38d72) (w 0x9c1cd84fc81bf 0x1aa436e8b870002 0x2f5c22083c50d72 0xffc27e40018bce)) (q (w 0x2f4c0af4173877a 0x3433880b515ea 0x36c02941c38c12 0x134c1bc898108ba) (w 0x267c1db83bd0092 0x1ec404c80350f5a 0x1e9c12187b50082 0x1ec439687b90436))) (q (q (w 0x9f401ac0350082 0x14e02780648083 0xa9c58f8b0503c1 0x1961b7826d0366) (w 0x26606780dd0ea9 0x4a06dc1bd0581 0x3fc6f241b38b4a 0x8ae44c87568437)) (q (w 0x241c4cb8b7300c9 0xa4428882c306de 0x8d60c0899880cb 0x2932121c18119f9) (w 0x1614880050156 0x18a426185e10c8d 0x40e03f810284cb 0x9b63228aab0c8d)))) (q (q (q (w 0xa9e23e803107d9 0xb0e2d784ff1101 0x1d820ddc1bb0069 0x9423442cf955a) (w 0x1a8216ac3bd076e 0x3ec33d401d803a 0x134c3ee42fb81ee 0x14e426984608617)) (q (w 0xd7e21a8cda868f 0x302a03fc07f0069 0x2a14162437385d6 0x4ac092891b00da) (w 0x1b4c11587de8737 0xe7c3ed422b8c22 0xf4426e43a585d6 0xe7c42f43ab878e))) (q (q (w 0x66c17586110da6 0x19c43028dc117aa 0xcb46ab8bd8876b 0x1b4c3ab8785076a) (w 0x19c4314883d0c22 0x19c43028dae876f 0xed21dec3b70fe6 0xef4628819b0682)) (q (w 0x1e141db87f31b06 0x19c43148035001a 0x16b4567889a8337 0x37041a0c6670166) (w 0x3441b85690c52 0x186c255883d085e 0x184436986050ce2 0x18ac23681ec876b))))) (q (q (q (q (w 0x186c25583b5065a 0x18a430286710336 0xd430886d30f0a 0x1b4c4d687568337) (w 0x7b6264883d0c22 0x7b432185970d21 0x20f40cd88410b5e 0x21021dac00d106e)) (q (w 0x20dc41e819b1102 0xed4310830d001a 0x13140df8470876b 0x13a426a89f6876f) (w 0x188c312896d1a12 0x92c19783150cba 0x20e4201848f0fe6 0x1e143ef85af100e))) (q (q (w 0x20dc2b4819b1082 0x1b4c3ab883d001a 0x37c32343bd8c22 0x66c42085af03da) (w 0xef441e800d106e 0x2344316826c81bf 0xc543f9834d0506 0xef41db8d8f01be)) (q (w 0x21043c283b50fbe 0xe1206fc0350336 0x14cc23f8d4908de 0x11c425a89410582) (w 0x7b62bd81bf07e6 0x17940e784650519 0x19644808b2112e2 0x158444385af100e)))) (q (q (q (w 0x20d441e800d106e 0x66c42087df03da 0x37c33b87f3006a 0x1b4c6a68756839f) (w 0x1fcc0e782eb0c22 0x66c42080df0cee 0x8443ef419b8fbe 0x7b6115819a839f)) (q (w 0x124439b889d030d 0x1e1417f83070cee 0x1d5c0f687f30336 0x1b9a0c3c6110da6) (w 0x1b4c3ab87851472 0x19dc0c3819b0c22 0x1d5c0e7819a830f 0x61e0c386110da6))) (q (q (w 0xd20cdc43307ad 0x24ec41241cf8b46 0x65439b8435039e 0x7b63f9883d02f2) (w 0x8463f9864d04b5 0x20d4369856d1079 0x7b4108422b812e 0x73c41241ed9082)) (q (w 0x2092108c6d30532 0x20d411581cf0baa 0x1c7a0e7c1ab012e 0x10c269837506f6) (w 0x2fc075801f104a 0x8ac41c81cf0582 0x13a42018097106a 0x7e19881ed0422)))))) (q (q (q (q (q (w 0xd20dec1bd0069 0x36c01a41cf8406 0x38414f831683db 0x8460dc80348407) (w 0x4f4115c0770069 0x15ec01a426d8226 0x9b60c8826c851b 0x2b9a14cc1db0069)) (q (w 0xdd620184ef07f2 0xaea1bdc1bf0069 0x1843c643858c02 0x38414f82bc876b) (w 0xcd60c88334876f 0x31c20e2c1c50b55 0x4b41d5801318d2 0x360c27684ef06ea))) (q (q (w 0x4430685a30be2 0x6540bc8ce2825b 0x7c0968034877b 0xf4c0898782825b) (w 0xf1e101840301b6 0x234415c88bb0bad 0x6fe20182fd037e 0xd840fc81db0af9)) (q (w 0x1dc00885d70372 0x177c1688a8683b7 0x76c13788d11a12 0x20cc4178827085e) (w 0x6fc66f84d3099a 0x1d441e380e707a6 0x80c20184c90022 0x6fe0c886110b46)))) (q (q (q (w 0xa241f84361877a 0x12d41ec8248877b 0x175c0ed81b90b4e 0x34220edc4030022) (w 0x926419882f1482 0x118c22f83791021 0x174402c843b0492 0x87426f809302ea)) (q (w 0xae40f381f30a0a 0x9f417e829d19be 0x76c137834311a2 0x44c3f383bd0cc6) (w 0x2fc07383d30086 0x100c1018361078e 0x6fc30880110b46 0x16600f8035025a))) (q (q (w 0x71446881db07a5 0x80c201801105fa 0xf3442540938b46 0x12dc41888650126) (w 0x7c02c85a30806 0x4b626988308127 0x7c04985a3096e 0x384320401f80b2)) (q (w 0x434089881e80b3 0x7e00f80348127 0xd20dfc1f90069 0x39c0f641c583b2) (w 0x1541c2849a83b3 0x141a0edc1130276 0xaea0f3c58f1156 0x352401a41ed8bf6))))) (q (q (q (q (w 0x234414f8c8883e7 0x12ec44e85d707a6 0x68c0f681b901b6 0x36e20180350582) (w 0x2b9a0d1c3030069 0x6ac15b85230b2e 0xd40e680770c3a 0x18429c8511144e)) (q (w 0x23642b5801f0232 0x119a03bc0db0af2 0x209c08c80610322 0x1de03b80db01d6) (w 0x20cc0dccaad11c1 0x7c06d80eb00ee 0x36c0dc801e80ef 0x242409881a28373))) (q (q (w 0x1dc0dc88331226 0x18406d80eb0662 0x18600f803f0232 0x1de434809500ad) (w 0xd4652858519bd 0x157c06d80eb01ce 0x6e601f801e8347 0x7c23081a30215)) (q (w 0x3ac03088290fba 0x2b1200fc1b901b6 0x186252800d021a 0x360206dca170c85) (w 0x19dc08c800d076a 0x7fc01a410d806a 0x6e61698b208347 0x7b6314860d12c9)))) (q (q (q (w 0xce4182824f0ef1 0x4ac092833d008a 0x1a4a0fcc0cf05ea 0x15cc24183bb07be) (w 0x10bc0c5896312da 0x3fc3f2875101f2 0x15a42b9885483ff 0x8763148a908407)) (q (w 0x4a13ec70b0fbd 0x26b215bc4f109ee 0x29bc32442bb8616 0x7f60fe803485a7) (w 0x1eda17ec03f0839 0xa841904303803e 0xc1627c8c408543 0xb6a05ac60d0169))) (q (q (w 0x182c09c42db8b1a 0xc860068c508273 0x18d216cc62905b1 0x16ec3b843438022) (w 0xe1600883c886c3 0x8fa00bc4a3002d 0x15c40b9423f84a2 0x35606a81a882e7)) (q (w 0x15720d4c7510cf9 0xa0c01a42518a22 0xa1614280348507 0xd2144c2890069) (w 0x9fc01a43b58aee 0x1f603e803484ff 0xd203dc07b0069 0x75c01a407580ea))))))) (q (q (q (q (q (q (w 0x7060e0803483af 0xd20fac1f50069 0x16241dc40358402 0xee627d87008403) (w 0x306a1dec37b0a65 0xbec33d812502ae 0x1ec053405180a2 0x7e217dc083050a)) (q (w 0x40606782f50202 0x171c37d41f982fa 0x35c3a943c7865a 0x2cd42de865e8793) (w 0x1a044df83e7070e 0xf463438d3d0636 0x50c1e183c1070d 0x1a7406b83d102ba))) (q (q (w 0x2a1406b868305e2 0x2eb20a1c0f701f6 0x50c1e4415d8522 0x3440ae812502fe) (w 0x13a45ae40d182fe 0x1fda0a1c50d0a16 0x576006875b021a 0x14c202fc5b100bd)) (q (w 0xf4a1c3c515076a 0xc43aa43c18456 0x1c1401886f48787 0xbcc19b43d188fa) (w 0xf5607183d2866f 0xf5e024804d024d 0xb9a1ecc28d03e1 0x2ea45e242e7851a)))) (q (q (q (w 0x14540e0892287cf 0xe0c50341c1876a 0x23cc58d821287db 0xe0e1c1848c87e3) (w 0x6821f9c37b0579 0x2dac5e243f986f6 0x11341f343ff8c12 0x136414f83f287cf)) (q (w 0xfe614683f887e7 0x97e0e7825f0345 0xb6017802d11a5 0x1f40fa83b707a5) (w 0x12bc24b41f58456 0x7f2200c3a70e02 0x6cc44641fd80aa 0xb5c16c80b309e2))) (q (q (w 0xfd417f86148367 0x13bc3e2888d0c8e 0x4e40e342ff8c52 0x2f84571828a8273) (w 0x141465b84631836 0x1fc43fe842f09a6 0xa2e1858bf4838f 0x14c2207c7d90fd2)) (q (w 0xf4a20ec5a70376 0x1d32216c22b00fa 0x2d3a15dc7e90576 0x296c3f844338d0e) (w 0x1f7402b87de8877 0x4ce09983c48883 0xc3413b8ab11a2d 0xbd44178339067a))))) (q (q (q (q (w 0x193459c86290c1a 0xf162c881850222 0x32e065845b05a9 0x1ff2114c2290569) (w 0xb240e342b59372 0x5e468b830d1116 0x1fdc5778111056a 0x193431483c50fe2)) (q (w 0x103c2a6860d08fa 0x164421d41c7994a 0x1be419e43c5994a 0x9dc6d4819b111e) (w 0x2ddc2178447031a 0x20a44178825072e 0x4643a8854d078a 0x71c652843b0522))) (q (q (w 0xdec2be41c7881e 0x2c2a01ac1bf006a 0x165c292864b061e 0x102c126836f0bb2) (w 0x12cc26488ab16ca 0x163c4b18d990a1a 0x10bc02b87510c22 0xf162698ce2849b)) (q (w 0x4443068d17031e 0x1c3c1e2444389f6 0x9bc0ec805907a6 0xc34195833b0612) (w 0x61431480110886 0x1b9401385cc80b3 0x16645d88a9f14e6 0x14443c7836f17ae)))) (q (q (q (w 0x20dc41e8097106a 0x15c2a6875100b2 0xa143874059994a 0x4d468b85790656) (w 0x1e1c39a807f031e 0x20bc65280110c52 0x19343068b390222 0x28aa1e2c1c700b2)) (q (w 0xcf42708233061e 0x66c63389c107ca 0x260c0c682771b52 0x10bc1e28825088e) (w 0x329402c8829105e 0x71c08c840f0ea2 0x2fc4d282a480b3 0xf3416084b50fea))) (q (q (w 0x345c19583090422 0x18a415a84d302f2 0x2bbc30687fd0022 0x1fc421d81110c9a) (w 0x1660e38ca500b2 0x6363a88a9d0865 0x1465d380510d41 0x103c2a6864d0499)) (q (w 0x1d820cdc185194a 0x15343a8819b04d2 0x66e652840f00b2 0x149447184051141) (w 0x16b42ec8d3707d2 0xc3418783130cde 0x71e25984df0ea2 0xe2402f83df1155)))))) (q (q (q (q (q (w 0x3d432484970b2e 0x316c0ef8a3705d6 0x193423e860d038e 0x137c264842f0ea2) (w 0x18a40c589630966 0x23ec2a883fa8467 0x1d44119882503fe 0x20a4417896d0316)) (q (w 0x32942a6819b0eaa 0x184402c84af081e 0x1fc4134874e8337 0x103c3a8819b0ff2) (w 0x231c20c405980b2 0x7fe0c5874c8337 0x3472119c56b0b65 0x2fcc12942b58b42))) (q (q (w 0xf161878d1d0c3e 0x1621a4c4c90691 0x1d4402843cd9566 0x94469405190ee) (w 0x960168a73004e 0x103e12d84d30e29 0x1d5c06b806500a1 0x20dc2208025081e)) (q (w 0x19346528057107a 0x14b2028c3cd00b2 0x2fc12287db0476 0x64444f813f01ea) (w 0x18c415864d0fba 0x15ac1c8842f0776 0x9e4090812280cb 0xd641f1869b12d6)))) (q (q (q (w 0x138434486c31a3e 0x30a403783bf00ce 0xa40328755067e 0x10bc1cb89830776) (w 0xe44401882b0662 0x20a4412882f0ad6 0x16430884a900a2 0x9a42204029879a)) (q (w 0x15c41c88070eae 0xa400f83cd194a 0x19cc110405180b2 0x20943aa856b0fba) (w 0x7c1e680511052 0x492014c0590052 0x2b32028c751092a 0x6743ed830f04ea))) (q (q (w 0xdc46cc829118b6 0x13c400940598316 0x1cdc269835e80cb 0x87400940d7832a) (w 0x4433982d7016a 0x4860bf8d6a816b 0x3742c884d31335 0x1f620cac3b50247)) (q (w 0x31454b42218b22 0x14141b48c05153e 0x17642cb84d30a5e 0xcac37d85ad1a6e) (w 0x145428c8539083a 0x11f43a884fb085e 0x3160148011032a 0x8840628c0f0ff9))))) (q (q (q (q (w 0x3146078976818b 0x1102062c1230442 0x48e0628c0f1b2e 0x6563fe85730875) (w 0x2acc062c0c50246 0x94217877e8247 0x13c426e42218ea2 0x255416c843f043a)) (q (w 0x96a10ec6730022 0x1d5a06bc64d01ae 0x20e43ef80d704d2 0x35e01f883d100e) (w 0x1d82062c123018a 0x18f416041238ae6 0x14541bd85310012 0x9162e38d3a8477))) (q (q (w 0x244a080650c0d 0xed41bd823b1342 0xa7415c40658a2a 0x11745b280008477) (w 0xdbc26981851236 0x1d4423e85391602 0x3140328cdf025e 0x332c45542758052)) (q (w 0x134c2828939180a 0x1fd44b3842f153e 0x11f432682750ffa 0x19466f812f0ea2) (w 0x1c2032c029018a 0x166c56181b50d46 0x252c3e8838f080e 0xdbc0b98425004e)))) (q (q (q (w 0x1c60c5824c804f 0x7ac66580270001 0x61b7896d1272 0x134c5c983dd1449) (w 0x2013c80b0ea2 0x1fcc41c880709a6 0x1d5a000c83d0ae6 0x441a809700e2)) (q (w 0x1fcc41c883d0ae6 0x14e4326827d007e 0x603280c50052 0x196000821d0051) (w 0x1c666f812f04d1 0x1d44326830300ca 0x314000801f0576 0x2420182c080cb))) (q (q (w 0x31628a83b506f6 0x603280d70001 0xa6403a81171075 0xa6c29240658742) (w 0x34242ec82710b2e 0x1bec16885ad011e 0x2ce41e3832b0446 0x1f74148842f0ae6)) (q (w 0x146428a83b5083a 0x20bc01480110c9a 0x3012047c0010fe2 0x22ac35e86eb1552) (w 0xb6c18780c70966 0x3664286891b1266 0xbd45fb8ad912c6 0xa44699842f030a)))))))) (q (q (q (q (q (q (q (w 0x200c415864d0fba 0x208c413847d105e 0x23e00087f1011e 0x200c06bc82b0c4d) (w 0x4be412882f0fba 0x23e000808f0fe2 0x15cc08541739566 0x60c5aa8aca8217)) (q (w 0xa2439a8329086a 0xa43058673117e 0x23e0478001105e 0x23c0b987051049) (w 0x4d2047c0010052 0x4440c780650af2 0x18a43c3873500fe 0x20bc0148573011e))) (q (q (w 0x6c59b40658002 0x176400dc40b0b86 0x96432582710b2e 0x132426f83c7091e) (w 0x10bc2b9896d12c6 0x14e4008864d0c22 0xcc423e882f0052 0x403287550316)) (q (w 0x1fc2032c08f0c52 0x4bc00080651566 0x31a454040658002 0x19cc1ba84ef0652) (w 0xa430580650fe2 0x1b3a000c001011e 0x12d400440658452 0x1f6400f874c8013)))) (q (q (q (w 0x11408e81a8811f 0x1fd400f8758808b 0x18fc0ed858a825f 0x5ce251857f01d6) (w 0x1d320d4c8930001 0x1d443f287d903f2 0x1d6c0e38c1e83b7 0x10bc28689630c52)) (q (w 0x8760c2860d1132 0x87610e88990ec1 0xa445bb819b17dd 0x153410e419b8316) (w 0x251c023421d994a 0x16b46848d37019e 0x3294326830d0cde 0x34f43ed4047885e))) (q (q (w 0x2a7408e8ced0d0e 0x2024023888b1292 0x10bc000844d03d2 0x1ff43fc87f7004a) (w 0x18343a88ca50c52 0x76c10e874f02fe 0x76c10e8aef0352 0xd2023c1a90c9a)) (q (w 0x9bc2cb864b0a8e 0x18442d68d090bb2 0x476264842f194a 0x165c288805f043d) (w 0xc245da864b0fc2 0x18c08e8add0656 0x132425984df1012 0x10bc0ff896d12c6))))) (q (q (q (q (w 0x1f943f187d90e9a 0x11f432686110fd2 0x1d44008844d0c1a 0x43148ca50352) (w 0x17c08241db808e 0xce4175864b0b2e 0x143426484b3038e 0x10bc314861112c6)) (q (w 0x1d6c082c18500bf 0x5a20e3c60d0ec2 0x1adc34386ad150a 0x19bc2d68d371a3a) (w 0x5a6186830f0626 0x1a1c13881410d75 0x2a7462d879b03be 0x2024033806d02d2))) (q (q (w 0x1134306842f00be 0x17e0c586290002 0x173c13182670069 0x18c48d88ab07fa) (w 0x142c28688090966 0x183423e864d0c22 0x15340008751089a 0x16543744141994a)) (q (w 0x8740018022843b 0x1b24471869f05ee 0xf4a001c18b099a 0x2fc0bb81fb022e) (w 0x18c45f7829f0296 0x212428782c70c06 0x1134450853f0a8a 0x1834186866f0b5a)))) (q (q (q (w 0xec44be87008047 0x11ac43c414b8712 0x2cc1bd8535082e 0x8c424850f0c76) (w 0x12c40a588a10a7e 0x108c00185071156 0x32c460681410852 0xc3c189866f0b5a)) (q (w 0x183423e864d061a 0x43148751089a 0x32942a688530316 0x8e0378cc08007) (w 0x3ec011814f0255 0x1e6c0ef8947146e 0x214c0018a9d18b6 0x1d440e3818b00be))) (q (q (w 0x6a42a681db008e 0x9e2001c4fb194a 0x67c12c86c3128e 0xcac54e848f044a) (w 0x47456e830d065a 0x137c404806300de 0x1134306896312d6 0x431487510022)) (q (w 0x10bc3fb81db008e 0x6a4001874f0ffa 0xc3a7817f194a 0x183408240038352) (w 0x1d84652854d0ea2 0x8e0d4874d0eb6 0x11e03a807b07a5 0x258c26f805f03b5)))))) (q (q (q (q (q (w 0x62c652854d0ea2 0x251c669405f8046 0x1e6c6068445020b 0xc342d68a9d18b6) (w 0x13ec0c58a81124a 0x8c02f88530fd2 0x153400187510c1a 0x137c1a44023994a)) (q (w 0x44306896312d6 0x5fc01187fd0006 0xe0d480230e9e 0x8e58483691351) (w 0x66a02fc8190201 0x62c1b887db05da 0x78c02d849e823b 0xe559800280b7))) (q (q (w 0xe9c0f180550069 0x91c02e83a6806b 0xe242e4802280bb 0x2cc5f440238022) (w 0x11342518343186e 0xbd437083508283 0xda40c28b6506ee 0x11f462c80bf1612)) (q (w 0x10bc3ca842f0eba 0x14e43b0874d0e9e 0x4043ec414b8002 0x93c4a4414f8ea2) (w 0x1114110806b1a7a 0x35ac07b87db1156 0x7a42598beb019e 0x5fc326896b12c6)))) (q (q (q (w 0x5dc44c87fc82ef 0x15343a8817f029e 0x5040a5853908fa 0x8820a5c0030002) (w 0x53e54e89490302 0x240c00985a50829 0x18a40598be70176 0x337c28a89a10a2a)) (q (w 0x1134306814b0abe 0x4e205dc0010006 0x2ec09cc0110ce6 0x2eda05dc0010006) (w 0x14346b583690966 0xd6c0c28b0912c6 0x1d743a7842f188e 0x11f40a080b30ec2))) (q (q (w 0xc226860d0c9a 0x5063a880010176 0x123c1ad8211057d 0xa3c1e383630656) (w 0x127c18680f50596 0x5042e2839d0df6 0x113430688930e9a 0x4400080bb0006)) (q (w 0x2ec32683028283 0x9c400d41418282 0x258c21785df0bb2 0x88a00dc18b12da) (w 0x3940a286d50422 0x58c05041458022 0x2d8c39f414b85f6 0x8f4263814b0036))))) (q (q (q (q (w 0xda461e8013086e 0x172c1c0803b006e 0x165c0a283d30382 0xf1c623848f0c96) (w 0x1834326847d0c22 0x2ec0018539089a 0x405986290282 0x594398401b8022)) (q (w 0xdc0bd826f086e 0x177c2e583810076 0x127c2cb83d301ea 0x123c011864b028a) (w 0x1ff421783c7188e 0x183430880b30036 0x50405d8003089a 0xfea00dc0110002))) (q (q (w 0xa1404e402383ee 0xf4c21c807b0106 0x5b41958115083e 0x127c2e2836302ce) (w 0x1bec008860d073a 0xc226801b0b8a 0x400181390002 0xee14c8d188037)) (q (w 0x18bc5f3829f07a6 0x14544d0853306fe 0x157c66f81c106f6 0x183400180bb0036) (w 0x2572001c001089a 0x19ac222401b950a 0xf4a041c1e900f7 0x145c17f409d81d2)))) (q (q (q (w 0x136c33981390366 0x2ee008844d0c1a 0xa074c37f1611 0x2ccc4b1400389f6) (w 0x20042c888328273 0x51626988328283 0x286c5118cd11709 0x24fc54b88e30d62)) (q (w 0x8fc1718d3709aa 0x134c12488291482 0x258c286814509d2 0x1fa20b1c54d085e) (w 0x32dc1d4854303a2 0x14341bc846308be 0x219c42984d301ba 0x58c001854d105e))) (q (q (w 0x14320b2c4b10006 0xb8a0b6c003028a 0x1f6c28f8d3d0b6e 0xcd405f87dd11a6) (w 0x134c47a86f70fe2 0xf7c59a8b330dae 0x127c21683891352 0x240c2a68111028e)) (q (w 0x258c28684df0992 0x183c229842f02da 0x36743f4414782ca 0xda442483b50a2a) (w 0x134c06e84631302 0x51e0b28147105e 0x51c3aa89b90ec1 0xed43f041478ea2))))))) (q (q (q (q (q (q (w 0x16b43278bf90aa6 0x33bc376843d0bfa 0x2cd408880b7093e 0x10bc0a184d10196) (w 0x12cc26f860f0a72 0x1ac40ea8948816f 0xb8c37185b70caa 0x312c1f483770092)) (q (w 0x32e21783e307be 0x219c0a1c14512d5 0x9620b6c00302cb 0x1f6c1758d3d1592) (w 0x1fc42168335017e 0x289437285f908aa 0x2dc08880cb093e 0x137c1fe847d0616))) (q (q (w 0x10bc28689630966 0x2de1ce860f0a72 0x2dc065c4d30ea9 0x258c28684b302c6) (w 0x15343a88003085e 0x1ff414480a4816f 0x2b6403f818f011a 0x14342f584210cc6)) (q (w 0x1d8426980dd12b6 0x4c0b680b7105e 0xc74130408d828e 0x2cd40f086a5033e) (w 0x2de03380d509d2 0x183c1ce8c710025 0x137c2598163092e 0xc601896b12c6)))) (q (q (q (w 0x356067812501ea 0x163c4eb80b71029 0x59406a882f1032 0x12bc2a680cf0256) (w 0x11f4308808d0232 0x147c05e408d8006 0x2de3ed88d31a7a 0x41c15481af1935)) (q (w 0xdf405b80c702b2 0x26e41858291004a 0x1b7c0b1853906ee 0x2ccc27186970dae) (w 0x258c28684e9166a 0x1d44001847d085e 0x22c53385d6816f 0xa2405380a5010a))) (q (q (w 0x2b6403f818f0ffa 0x14342f584210cc6 0x1d8426980dd12b6 0x5b42a680b7105e) (w 0x216008808d07b6 0x258c59a80510575 0x46404683db1806 0x2140b2854d019e)) (q (w 0x134c58a40518006 0x144417881904d2 0x4ac03680670a9a 0x11f404280cf024a) (w 0x2161cd87dc80a3 0x16342c4832f0fc9 0x195465085dc811b 0xb433f40a5861a))))) (q (q (q (q (w 0x41c164869508c6 0x30c414887510302 0x29e19b8998805b 0xa5c44080ad0441) (w 0x12c18a862505da 0x12e1488c6312ae 0x1b84377851d06ed 0x1abc35885ed055a)) (q (w 0x8840ea80af0156 0xa443128cd10b5e 0x16bc0a740ab99da 0x1fb2056ccd10632) (w 0xed46cd40af8006 0x34f43f182af0a2a 0x1fa467781a70b5e 0xda41b5898d1666))) (q (q (w 0x118c4c085eb0bc6 0x13a460080dd12b6 0x2bc280850309c6 0x1fa205bc7e500a2) (w 0x2dc1858505085e 0xc34144834a816f 0x2514016874305d6 0x11f40a281410306)) (q (w 0x2da05ec1790006 0x81a06ac051147a 0x251423182f906d6 0x1d4423e80dd12b6) (w 0x2f406a854d09d2 0xba206ac051016e 0x1d4400180d511ae 0x5fc02880b7017a)))) (q (q (q (w 0x1cf40df40b780a2 0x141417581ab014a 0x1f7451e87db11a6 0xcd405f882f085e) (w 0x1fc439a828900fe 0x5fc0c281830eaa 0x1440bc80b71066 0x2966cb80518006)) (q (w 0x37423189a311a5 0x329466f851509a6 0x29602880a50abe 0x1440528573105d) (w 0x2965f2880e80a3 0x1a1a05bc5690eb5 0xd4462f80f701f6 0x1fac0c282f51bca))) (q (q (w 0x3074432881d10ba 0xb8415140bd88fa 0xfd428b864b0c06 0xf4c3be837f071a) (w 0x24c0718587184e 0x11d45f486290c1a 0x2822049c44d08e6 0x2fa423a80930ca6)) (q (w 0xcc4434860d017a 0x1bdc2084093889a 0x61440e885d017b 0x135441888650126) (w 0xfc2049c4c909a6 0x16a416f40d58222 0x16fc33882b704ca 0x1824006889b02be)))))) (q (q (q (q (q (w 0x135405e40f78022 0x20ac401882f030a 0x132407b814509a6 0xf9a05ec0930662) (w 0x1d0a00ac653002a 0x1fa207dc86713d6 0xffc3f041078fb6 0x3ec0838c590fc6)) (q (w 0x4f45d7817905ea 0x38c21683d30226 0x2fc07b801507b2 0x11342508b3b17d2) (w 0x24c0068609017a 0x170200ac3310992 0xa3430c4093950a 0x20627c8080817b))) (q (q (w 0xfc207bc4fb078d 0x2f12083c3151b4e 0xda4217801916fe 0x1fdc04087f50ac2) (w 0xf4304800d0ffa 0x13242268be90e22 0x12845d180110942 0x7ca00cc609002a)) (q (w 0x9fc6c441418c12 0x33c0bf8084828f 0x64269882b1006 0x58e33b80bc810b) (w 0x6600c80850195 0x444008aef02bd 0x29fc5598144810b 0x5445b84c9010a)))) (q (q (q (w 0x21741cd40198032 0x1fac067817f103a 0x1f12042c0190ec6 0x22dc31481b30176) (w 0x1ffc264808510d2 0x4b40088019002a 0x7041e940198032 0x216226860f188e)) (q (w 0xf5205dc60f188d 0x30740ad8be904da 0x46423e8831089a 0x6426484d30197) (w 0xffa096c0150ffe 0x29fc45b87fd0222 0x1fd425284d30fe2 0x4b40ae810d07b2))) (q (q (w 0x5600a80190232 0xc6c12a8ced04b9 0x4b600a896a8033 0x1d8c432815b82fe) (w 0x2fbc29e812a82cb 0x5b606782f50316 0x88a027c04f0775 0x4444e41778022)) (q (w 0x6a60088a388337 0x123a0d9c01114cd 0x441b241c78022 0x75600883ce83a3) (w 0x175a0edc01116d1 0x4431541df8022 0x78e008832a83c3 0xf20f9c01108f5))))) (q (q (q (q (w 0x440af403d8022 0x4600881c282bf 0x9b405981f30471 0x11f441880cb183a) (w 0x32e0b287ff0232 0x6fc0e783b503c9 0x6ee1a581df0376 0xc940458bbf13f5)) (q (w 0x44438781bb0366 0x60c3a0807f0512 0x59400a896b02f2 0x26020b2c7ff10ca) (w 0x59442580dd002a 0x2cc09b40cb8196 0x4de2268c2718de 0xbe406e820511c5))) (q (q (w 0x59627184e905e2 0x36e06d82150165 0x227c11c80e30859 0x5428641bb8222) (w 0x32c432842f030a 0x70e17a8c0a8197 0xa4406380d9084d 0x77e4d6875481b3)) (q (w 0x77a0f2c9af0eb1 0x3420efc0991302 0x77c3b0882f10b2 0x20ca068c75103ca) (w 0x3443b2884d137a 0x3444c287dc81a3 0x19dc05e84a10132 0x2e43a740998c12)))) (q (q (q (w 0x85c3aa40998132 0x1d8417a83c88173 0x2640c280b912d6 0x26606584a1002a) (w 0x117a05cc9ad105d 0x2a940f68b5907fa 0x2164006867103d2 0x4b40bf80b90fd2)) (q (w 0x34609687608173 0x4b655981850e9d 0x13ec00840d181a2 0x26406584a103bf) (w 0x7962d381e28133 0x26406586091745 0x218461c87f883db 0x5b20f9c58d0fca))) (q (q (w 0x206423e82f51816 0x7b40ad88670ffa 0x5b6146861682b7 0x1d320fbccd7063d) (w 0x2dc3ad8099020e 0x1d3c065800d0ec2 0x2de0ad876503da 0x36e314844d01b5)) (q (w 0x5b406d80cf0171 0x182400a867102fe 0x26605b80990196 0x2e62b4856f1085) (w 0x26604c80d1016d 0x137c09e81790a11 0x2de08884a50de2 0x4441f38baf01f5))))))))) (q (q (q (q (q (q (q (q (w 0x200417a8609001a 0x32c04c84a5021a 0x2640868801030a 0x10bc05b40d18196) (w 0x1fa40e187fc816f 0x10b400a80d1016e 0x32c04c810d00c2 0x3460888c86816f)) (q (w 0x18421684a50a1a 0x32c04c8015085e 0x44438b813a81b7 0x2dc06d882f1092) (w 0x10b41ec84a5002a 0x1dcc065809900c2 0x5604c80cb094a 0x2660ea8113184d))) (q (q (w 0x5441f8dd30fd5 0x339c32840b78ec6 0x3e4095806d033e 0x62c0678de509aa) (w 0x139c077812a8197 0x379407c80cf0316 0x1040d9834e81b7 0x19cc45f81910652)) (q (w 0x3e6273886901df 0x2ab442a83b50689 0x266207dc015107e 0x11942f38cfd0362) (w 0x121c63d851b0b6e 0x284c45e8c8d09d6 0xe2c1c980fb1096 0x2dc07c885d103a)))) (q (q (q (w 0x5441f8869155a 0x2dc07c848b10ca 0x3bc3f58015107e 0x5da07dc7ff016e) (w 0x1040d941078506 0x1d02089c34f06a6 0x5b6144815b9772 0x1fc38784810269)) (q (w 0x11240b6815b0363 0x20fc432819101f2 0x1ffc00a80b701ea 0x1e40e840b781f6) (w 0x38c04e407380e6 0x13840c28a2480f3 0x217440e891b09ca 0x20fc05b87eb030a))) (q (q (w 0x219204ec865002a 0x27605b809d0822 0x1e4216809b037d 0x27b40c3409b81c6) (w 0x61c6ea809d002a 0x5e4331809d002a 0x1cec5568742816f 0x142a071c7370e7e)) (q (w 0x64c05b40f98cc6 0x31643f280da816f 0x1d3206dc751019e 0x36e24480db0386) (w 0x1d94400821b0fd9 0x3400a818701b6 0x25b205bc0b7013a 0x2ab441440cb8196))))) (q (q (q (q (w 0x46400684a719f6 0x63c6d480e281b7 0x1b4c086848909ce 0x2740068015016e) (w 0x63c37f80e281f7 0xbd40068867002a 0x3ec04e810d1002 0x26440c340b7816e)) (q (w 0x1d82071c09d002a 0x61c07180fb9b9e 0x37da071c09d002a 0x61c071817f059e) (w 0x375404e800d002a 0x38e04e8015030e 0x44c0d483070335 0x2ab40e187e28227))) (q (q (w 0x54369809d001a 0x20bc33280f882b7 0x139c06d848902b6 0xfc04e810d001a) (w 0x225206dc0150da6 0x1fbc13782770136 0x2c253810d1002 0x27406d88670cda)) (q (w 0x26e00a86d3007e 0x26a06dc4891001 0x1b4c08680db030a 0x38c04e800d002a) (w 0x18a43cb409b816e 0x54a05bc42f0a16 0x33140af40db97da 0x10443a740e3885e)))) (q (q (q (w 0x38c26f8a3b01fe 0x1f6206dc0b701b6 0x36c3f2874d0196 0x61c07d8751016e) (w 0x2de04d8015013a 0x6141f781130e9d 0x19c405b817902fe 0x6b205bc09b013a)) (q (w 0x1fc2065c5690722 0xfc338860518f2 0x27400a8187021a 0xc8463c83aa81b7) (w 0x18a4338860502be 0x2dc04d80db0332 0x33ec30d40db813a 0x26c338860501b6))) (q (q (w 0x61c05b8119007e 0x283a00ac09d002a 0x1b4c3ab409b81fe 0x2de0868760813b) (w 0x2a443d40db8ffa 0x177c0428049044e 0x165c0408a731352 0x1454299853106d2)) (q (w 0x1d6c3ac842f076a 0x12b406781230ec2 0xa4415587510c22 0x2a600a89330356) (w 0x14541ab80b308e9 0x33c3ad8759076a 0x2fc054839f089a 0x1a054c2910556)))))) (q (q (q (q (q (w 0x13c16640078636 0x1adc542819f0d02 0x2b4217814f0636 0x2a2027c7510522) (w 0x127400a84590786 0x884022895c8153 0x31c53989a90092 0x9e459986c4808b)) (q (w 0x13242db835f171e 0x147c23c82e30bbe 0x1d44022836906da 0x10bc05f802b002a) (w 0xf0c3ab844d035e 0x1d843ae87650152 0x24cc155849d0246 0x12622c80150522))) (q (q (w 0x53c01280ad000d 0x5d40458176800f 0x1cfc08a82a10326 0x2040cd8b63010a) (w 0x1454299841d06d2 0x214c41e87fd076a 0x2160d5854d000e 0x2164045c17f0735)) (q (w 0xab411780850ae6 0x21600a87510522 0x34c2178229009d 0x33c042404f8186) (w 0x8a400382ac810b 0x177a003c42f009e 0x14c40328597049e 0x10bc0a783b50a2a)))) (q (q (q (w 0x219c42b88610016 0x2c2027c0150412 0x13c04280a986ba 0x2114003404f88b2) (w 0x13c66f8849109a 0x22a003c0150522 0x266400d404f8ea2 0x1534067804e8037)) (q (w 0x540038571010b 0x95c1278d088117 0x219c217814f00ca 0x1c2b8854d0116) (w 0x6c35b4007802a 0xf0c1bb401b8ea2 0xda436d82e30b6a 0x14c429986a10b2e))) (q (q (w 0x10bc11481ab036e 0x1d6428a83b5002a 0x54428640658eb6 0x194469808b82b2) (w 0x94217876508b2 0x19600a81230ec2 0x2cca056c91b0271 0x55c0aa8b8f07d6)) (q (w 0x95c00c40b1815a 0x2c469e40198522 0x19400c80b18ea2 0x1d843ae8765085e) (w 0x5402480070246 0x20e41348824800f 0x5402887510152 0x1c00a80510cda))))) (q (q (q (q (w 0x15c02887568093 0x1c02481230eaa 0x7a400d4007802a 0x93c18a830f10c2) (w 0xcf44998339044e 0x2b2411a404986e2 0xc544ab808d11fe 0x366400d40578316)) (q (w 0x15c433886103d2 0xdc402482f305da 0x604053401b8316 0xc5402589570032) (w 0x1d843ae8765085e 0x54003801b0246 0x542b58084800f 0x95c4a38d088037))) (q (q (w 0x371a024c0150ad6 0x8a43678181153a 0x10bc0128049093a 0x15343a8801b10ce) (w 0x219a00dc0150ad6 0x1a1c6b780591a9a 0x62c06980c303d2 0x153400d811d16ee)) (q (w 0x542b587510522 0x2c40db401b800e 0x1a940128291055a 0xe8c045804b8d6e) (w 0x1d74668842f1a6e 0x303466886b70d02 0x942d780491a6e 0x1d843ae8765085e)))) (q (q (q (w 0x1d44003856b0036 0xf5c0844007802a 0x67c27381270776 0x300c1558295138a) (w 0x6e34b8015085e 0x29cc0c4827906b1 0x6c061819f1896 0x1afc48089710dca)) (q (w 0x1aec35e86850192 0x6e00a8c030d6e 0x147c0bd82790bbd 0x1b042178377152a) (w 0x52024c67f0dba 0x124172405787a2 0x30c154802b1806 0x112a024c0150556))) (q (q (w 0x1a8428985ed19d6 0x33ac3634065836e 0x14742ef85ed04f2 0x1340bd836d0a3e) (w 0x1240338a730776 0xac06180651806 0xa4c43a82a90556 0x54217801b0c4a)) (q (w 0x16d427486568093 0x13402b8048809b 0xb92024c01b0c4a 0xaa40158689180e) (w 0x2242026c2ab0186 0x1340338a730a3e 0x138c27485e50552 0x16dc14381a705c6))))))) (q (q (q (q (q (q (w 0x10bc00a8c030092 0x2f4406782b08093 0x2b2024c42f0092 0x19660186bb02fe) (w 0xbe036802f14e5 0x12411482f100c9 0x2162db8015085e 0xf9435086db06ed)) (q (w 0x28a045ca97036e 0xbc04584bd0a3e 0x138c27485e5055a 0x15c0328287034e) (w 0xb8c21782291806 0x12404280150372 0x153400387e9019e 0xbe00a80071b2e))) (q (q (w 0x13a437083e306ed 0x304c4b18b890dee 0x54601842f12da 0x137c40440498316) (w 0x12402f40579722 0x402024c18b0a9a 0x1242b9881910b2 0x1fb400a802f0316)) (q (w 0x19c1dd402f800e 0x138c0264049872a 0x18941498a1d174a 0x16bc69b822d0036) (w 0x542b5842f0092 0x6c0dc80648037 0x10bc2d7822d1a6e 0x15343f480150ad6)))) (q (q (q (w 0x7e400a856b0812 0x542b5854d0812 0x1d34003802f0fda 0x13e41b14007800e) (w 0x5a456587aa8037 0x300c4b181e909be 0x16cc3058629085e 0x53c18680250006)) (q (w 0x9f40bf80150ae6 0xbe00a800308b2 0x1361bb82d50dc5 0x42b9854d005d) (w 0x1b46cf402f802a 0x300c0678beb0256 0xbc003405f802a 0xbc1e8883c805f))) (q (q (w 0xbe00a80070006 0x5400183a51149 0xbac199825880cb 0x1943f98059031a) (w 0xc3ef80250c52 0x15ac21780491806 0x17c00a896b0992 0xbc2b5854d000e)) (q (w 0x20f2017c17f002a 0x401780498062 0xbe00a80070006 0x116401783c30ead) (w 0x5400380010006 0x8a45e882b0800f 0x1060208106805f 0x15e0c4843100ad))))) (q (q (q (q (w 0x16600a80511049 0x17e42b8003106d 0x1fca032c0af0fbd 0x15a033c8010006) (w 0xc430405780de 0x1a2c372406d9072 0x1be48d8aa11666 0xbd41058085830a)) (q (w 0xbcc1068c208117 0x29e12189488147 0x2a614982f10555 0x2b642680031069) (w 0x2be41e800310cd 0x19b2061c2fd1071 0x441940c98002 0x1d4406c8ad8819f))) (q (q (w 0x60414880070232 0xc400a40d3862a 0x38e347872e81b3 0x44424c84df1b52) (w 0x128c226838d00f2 0x36400387df0c1e 0x2bc2b9804481f3 0x6ac015853306d2)) (q (w 0x14e414882a90556 0xbd41da8515002a 0x2aa207dc0d901f2 0x258c02282db0972) (w 0xac00a85710522 0x93c187820f015e 0x140c287ef17ee 0xa4469982a90556)))) (q (q (q (w 0x14e422c80f900da 0x3ec05682f5002a 0x3e2002c01501b2 0x2102002c0050386) (w 0x19c07780af002e 0x5e0038015000a 0x4d40df80f51b45 0x116003807f0512)) (q (w 0x5e00a8031002d 0x309a056c4a30375 0x1e423a80b30222 0x128c226860f071a) (w 0x36400280070fe6 0xda449a835e80f3 0x1fc53984510e6e 0x15cc0038063085a))) (q (q (w 0x14c39b407f802a 0x6ac0d780451332 0xc6441a80b11266 0x243c4ae888b0382) (w 0x20e403f813501ea 0x6442b9842f0032 0x36400a8539002e 0x12a022c079000e)) (q (w 0x2fc155802f0152 0x15cc2178019008a 0x36400b8839107a 0x1e40568291002a) (w 0x3643ef8017800e 0x1400b87d9015a 0x27c0534005800e 0x139c5318573004a)))))) (q (q (q (q (q (w 0xc5400a87510a92 0x134400c88e2802f 0x15cc21789710156 0x5c02c883d005a) (w 0x319448881811202 0x30c33683150146 0x1c08c8751032a 0x1429c82910002)) (q (w 0x540028051002a 0x140648014802f 0xb60858548804b 0xba44a284d302c9) (w 0x15cc21780190ea2 0x30c0168059107a 0x540028017004a 0x9f400a800500a2))) (q (q (w 0x540028051002a 0x5e59b850c800b 0xac5fb80c70789 0x1d4417a82ab1266) (w 0x1402f88390522 0x357200cc0d9002a 0x641798933044e 0x96a00cc0d90fe6)) (q (w 0x1c06c80190322 0x233a00cc0d90fbe 0x34c3f9402589ce 0x1ba016c0d90032) (w 0x34dc35d81ef0306 0x16bc217802f99a2 0x15ac14884d70ea2 0xcc441e8045802a)))) (q (q (q (w 0x20dc41c8019005a 0x5413e80d9000a 0xb603b88328033 0x16cc13e856b0049) (w 0xa4308802d002a 0x9600a80050032 0x25146688d370095 0x20f42d7842f01ba)) (q (w 0xa4426b8839104a 0x1441b80291082 0x8cc00c8015004a 0x5413e8015000a) (w 0x187c58386868033 0xc3c11386bb04a6 0x6145fb80c7067a 0xa445bb88610ea2))) (q (q (w 0x24cc3ed802b10ae 0x14001806705ea 0x5400c847d00ca 0x1fdc02287fc804b) (w 0x943ec87f9000a 0x11f401280d30053 0x2fc071402d8032 0x22c00388c704e6)) (q (w 0x4446ed8185067a 0x1d44014808d005a 0x9400c80070946 0x540288018804b) (w 0x70c4364025804a 0x237c0128005002a 0x2540128015000a 0x640018005004a))))) (q (q (q (q (w 0x2b40284005802a 0x5400380050032 0xfcc2fa8098800b 0x113425180eb06f6) (w 0x15fc05980050706 0x18240b94007800a 0x25a00ac005171a 0x6600280070062)) (q (w 0x21f2012c00507f1 0x21542d683b5038a 0x139c55683150cba 0x14c40fa81be8053) (w 0x19bc31e854704c6 0xdec0f188cb1502 0x21a400281c70612 0x1fac00281c70052))) (q (q (w 0xfdc5e0802510ca 0xaf416085f5097e 0x1b4c00280eb06f6 0x36c55688a8804b) (w 0x1ffc25381a502ba 0x1c00c86d3004a 0x1e0028119003e 0x10ac62b86330401)) (q (w 0x15ac1c88d5b0626 0xcea00cc0ff0432 0x6140428c0b020a 0x25c44808566804b) (w 0xc543b0875d0ea2 0x1d5c00187650e9e 0x8b401740298062 0xea016c42f0b5e)))) (q (q (q (w 0xd6c016875b076a 0x100c16084b508e2 0x1d8409180290662 0x1d943ae875106f6) (w 0x1c01887570006 0xbe003874d000a 0xa7c36a863917cd 0x1d440468068808b)) (q (w 0x11600280448097 0xe1c022803b0709 0x157c652860f0a2a 0xee002844d06f6) (w 0x9c447a86d914b9 0x484512806b080a 0x25b421789630966 0x1d44028c4590316))) (q (q (w 0x12c01880af00da 0x14e017803b0a32 0x304274800f0099 0xb45508963019a) (w 0x10bc0bf8121009e 0x1d4401884590ffa 0xb0405f804e801f 0x14642a6800f0806)) (q (w 0x3e002803b06f6 0xed414c8a470345 0x14c007802e809b 0x3d458c81be801f) (w 0x494144804709be 0x5fc3a183d312c6 0xb0402b80bf01da 0x2bc20186d508e2)))))))) (q (q (q (q (q (w 0xec029800f00ce 0x1134017837b0062 0x3272007c0050006 0x106c138808519a6) (w 0x1d4421781ff0a16 0xc4032803b8fd2 0x137c5a0849e80a7 0x258c02380f5010e)) (q (w 0x4941e981930112 0x2fc076817f0e5e 0x11c41608bc100ae 0x1f6420186d5096a) (w 0x1f943f48d9700a6 0xdec003844d001e 0x142007c005005e 0x14642b98031100e))) (q (q (w 0x13ba023c031107a 0x13c4b588410992 0x100c16080bf02fe 0x116441e80470f56) (w 0x30c017837b0062 0x3c13e8005001e 0xbe0508196801f 0x113423780811875)) (q (w 0x1407280ed07a6 0x2cc2368304808f 0x1407280ed07a6 0xae45678a8880a3) (w 0x14e002837b0806 0x1c3b18c1d0281 0x219202bc47d001e 0x3b41f6405985ce)))) (q (q (q (w 0x1a6002813715be 0x1ae00286130a75 0xdcc03580bf0735 0x193433c818b10ba) (w 0xb9c3f587ff00b2 0x3c1bd875100ae 0x794461406b800a 0x7f41dc40779502)) (q (w 0x2b7c40f805b04c6 0x7ec120866f0a52 0x18ec0bb81e31612 0xb9c1bd844d0b4e) (w 0x16e00286290c1a 0x16c29a846b0c95 0x2f0415b806900ee 0x183415f85ff053a))) (q (q (w 0x14173837b0daa 0x173c131802e80b7 0x91c02a8b4100ba 0x169408d81e30292) (w 0xd8c1698bb50772 0x1a4023805115be 0x16c076881f09f6 0xdec22680070daa)) (q (w 0x1ac43486290c1a 0x11e002800f05ce 0x345c2008055005d 0x2ad456f84370772) (w 0x3a458481fb0796 0x32c4173800f000e 0x13ec30681e30cde 0x6fc03a8740805f))))) (q (q (q (q (w 0x3940768d7b103e 0x2f6c2a38263005e 0x13ec0f182410cde 0x11c1758309038e) (w 0x1ffc02b805906f6 0x1ac43486290c1a 0xbe00282e7001e 0x1140bb8245103d)) (q (w 0xe1c0e08631139a 0x18340178515076a 0x1134007806b10d2 0xbe00282e706f6) (w 0x21a42d7805100a5 0x10bc42a8203016a 0x100c17382c110ca 0x207c026800506f6))) (q (q (w 0x12d423882c101da 0x3c01784030daa 0xbe00282e706f6 0x1c3b189050fd5) (w 0x116007802f107e 0x71a023cd5708e9 0xafc5e0877d0482 0x17cc30085fd089e)) (q (w 0x11e0028629008e 0x13605f8c330fd5 0x14432837b008e 0x20fc0038763095a) (w 0x1ffc0228869005e 0x1341604045801e 0x114002840306f6 0x3c0038763107e)))) (q (q (q (w 0x18c0d1400f805e 0x11647383bb039a 0xa342e982cf0ec9 0x61c003800d0eb6) (w 0x1fa2003c00f005e 0x139c0ee839112ea 0x34273817f064e 0xbc0c38007008f)) (q (w 0x10bc022404d801e 0xa342e988670ad2 0x116002839106f6 0x11414685d30fd9) (w 0xbc0c38007009a 0x19c405e4007801e 0xba022c605005f 0x13400388571a16))) (q (q (w 0x272a003c00f001a 0x3e002840308e2 0xbe1e9807d04bd 0x1d74013c185004d) (w 0x43b283151202 0x1d8c3a687550ec2 0x71c11d8176809b 0x73c0d1823703ae)) (w 0x29c0050456 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17114497145),(1,17114521721),(2,53),(3,1876181),(4,70126147101300737210228788),(5,139649050722388),(6,2040039),(7,136904768495780),(8,1148554809077063892),(9,14631420108),(10,136903627808921),(11,105785658223675876563337248),(12,2555883225403340905782136136982553),(13,1108003719927685255),(14,10810269444492654731308),(15,12953264180),(17,2292174748450641606618552054521862),(18,314468810350093051878959464503),(19,4169441591702587973687),(20,7859177750099728457752),(22,314470926044068877715513016375),(23,8560325168285749493894),(24,14295179351),(25,990910679572586548),(26,9150621001737286582324),(29,5608382213841475870774),(30,1121518367771648213),(31,712789),(32,12953534641),(34,17114800357),(35,136897721196569),(36,117662039351408),(37,69823350890521),(38,1117009266021507096),(39,572015430483517460),(40,121510465020053),(41,1153049058962776199),(47,1035897191648772182),(48,136903627317395),(50,69277353426998),(51,864760405808562240),(54,69277353599062),(55,1824027675187494944),(56,8412260279900141183001),(57,950343643813781641),(61,14942159967518860713990),(62,10268778629),(65,1823994136660017177),(66,1824027675187494977),(70,8523702337),(71,35187996393496),(73,119988322814685248619692036),(75,1031441972680376372),(77,42540468498610611526863055548515278873),(78,117655797940248),(82,126452360945731),(87,69277353640022),(89,14832804046),(91,136902150586392),(92,126459138941033),(93,1040453574143393927),(94,140754200477925),(98,1040457422232625204),(101,9408960936028406472726),(103,116556689252436),(104,972895727280783393),(106,534855082379364270911748104254),(107,64077237795595356117409847),(111,1153058408166506548),(112,84122639949876),(114,117107988783156),(115,84122639835188),(117,117108257234996),(118,117107988668468),(121,770065),(123,140203236450479),(126,990910679572701236),(129,8412674648454556885079),(143,3837386693622905561120),(145,83571004743704),(150,1148536112680280088),(151,1026875694917255192),(153,2292174755704676234238833057022001),(161,1144030862041292832),(162,139652204839005),(163,788217905451991176),(165,515036255462052825211459403909),(176,1000293939048362538285947871264),(177,136905708314817),(183,9371617095063800545304),(184,1026926276277772352),(185,9482734457606838100020),(187,12483674284),(195,16711860310),(205,12953575596),(206,35738154827801),(208,9187523500929902125108),(209,127554490237064),(216,614082641279417669362367209592),(218,1315079681447600132),(222,11074052148),(226,15503581351),(227,12685000756),(228,75264044945690457300566068),(229,3837377681477190918176),(231,127555161325704),(233,727945317164594566679901880326),(235,11745419399),(236,103364361756724),(237,869299194305134737),(239,140204444410068),(240,1153058958325694516),(241,17114325164),(243,2555846081157053626461673446981664),(244,30238717452295),(245,468429892758446116),(248,136904768675993),(249,1144019866052550759),(250,128103373414452),(251,2576138398511558877711584287096871),(264,11611185204),(265,4685981958661636407358),(277,10268778631),(278,4685981958661636489263),(288,1148555360443424943),(296,4464575992126815543303),(308,477428294175088665),(309,103366039478324),(317,572015431154851865),(318,14362288182),(320,69826572378177),(321,12953460909),(323,4685981958661032509487),(324,12953460881),(325,116555816378422),(326,16712016101),(331,571990141984759834),(334,12550823988),(336,12953542803),(338,1031448572636536884),(339,83571004596248),(345,103915862532148),(346,8194355954599401345564717844193329),(348,103366039732276),(349,14228324406),(352,103365100077108),(353,4685981958661636341798),(354,14610393321809858019360),(366,125358687854692),(382,8121049175),(384,122602459422742),(386,118761685901447),(389,14227841078),(392,14905541226988472623148),(395,106114818670644),(400,9445881521099935301838),(401,71334445664062866655125668),(416,348491517940625600189223279344968610414672),(419,127007821070429),(429,959348643239198744),(432,4685941425715099918383),(435,74357424381469331744276617),(444,8523579471),(445,15369281588),(460,463918594066161671),(461,38387305779775916845768724),(467,126457663250566),(469,14832795855),(471,468429891281559557),(474,15638257893),(475,90170222338100),(478,1044961022799544372),(480,84122438541444),(489,9798992004),(492,136904567349401),(496,6778691604),(511,5050854846393859012713111079411813),(513,12953559092),(518,1153058958325850164),(521,1026938370905677910),(548,136353804877944),(555,1004420378876600466),(560,116556286443604),(562,279807395833728110513388732462),(568,135802303840308),(571,103908211408921),(580,1035933475935019072),(582,968391031027605556),(585,84122572824711),(602,124807187562548),(607,124805576818740),(610,1153057309595238452),(615,1116976278525354005),(631,140202498072628),(651,15436906723),(653,69825297080375),(672,4169432591651031146543),(676,8121090135),(677,972861642219069576),(678,876648),(679,7583998017),(680,292764215503224854),(685,66498779337639290651852852),(705,135802303709236),(718,1148543262258266164),(745,17114800360),(762,135800693096500),(763,4685936917166730780727),(771,9445881505701067653172),(787,4169441590052045463607),(795,47832446869511),(813,2292174754797908037496875211866116),(822,139652339761278),(826,959370086669557812),(834,1751958533056086060),(844,140204444410009),(870,117110606028852),(872,116009483796532),(882,14942340130748496445506),(894,3318111),(895,62126769537041),(911,56823350899569048402034740),(936,67),(953,17114800344),(963,1125962036229447697),(975,15906668685),(1021,1116976830361927800),(1032,1144039658134085701),(1035,125352446599222),(1037,1144039658134380649),(1077,7584071757),(1095,6174547985),(1099,954847243776589908),(1108,141303955308608),(1109,311992929939422362203222278210),(1113,9371972879436846129237),(1115,141295700869184),(1130,136905774579798),(1132,9150274193224595308596),(1136,689132664120836148),(1137,262470492037476332793191841836),(1142,7822068051780827291668),(1152,8523571262),(1153,999920078253867162),(1154,572004985794387993),(1156,140204444418241),(1157,1026904286045216792),(1165,630816),(1182,5704908865),(1191,81919790981188),(1192,3984965149814021595204),(1201,7584071712),(1203,1026926273861558336),(1205,7584055328),(1208,69826572312638),(1212,83020040880215),(1216,55531511914516),(1222,125350030385206),(1237,6174670873),(1242,7583997977),(1243,141303955308656),(1244,7583997984),(1247,5704810521),(1248,62126769553425),(1258,391858252256043033),(1260,1116976278525190177),(1267,6308675616),(1273,14905478176593689370656),(1281,56630687997974),(1289,136354743648361),(1298,2292174755704676234238833056997408),(1300,6778691609),(1305,972865490711134341),(1312,1035944471051493460),(1313,117655261208647),(1330,116558434312327),(1343,140754200223957),(1359,6107603012),(1360,8523571232),(1366,69826572509271),(1369,17114521793),(1374,77380661411823678454726776),(1376,1823994134646661126),(1385,140204444328124),(1408,125351037149249),(1415,1148554809479495852),(1422,468429892288651341),(1428,8412688192243149996164),(1433,14942434715137905098818),(1436,1004420928631717972),(1437,1121517267924459668),(1439,14831829024),(1450,14965932064),(1458,57179906801696),(1463,130307430326404),(1464,468430992672677920),(1475,88255422209552704338296836),(1478,140754200223897),(1481,6308929601),(1489,136905708208321),(1496,62129319985231),(1511,136903627808961),(1524,990910679573217413),(1527,35735805804564),(1530,7584055361),(1531,4362584124),(1535,9445881505701805949078),(1566,130307430326444),(1570,1121518367436087431),(1579,56630687506451),(1581,35738289143833),(1588,122610379292876),(1596,1153058410315030681),(1599,972885831676248197),(1605,110016382124033657992216644),(1629,9371914347487110922366),(1641,1819512527936528430),(1647,15301812329),(1648,569517103203430547493825347719),(1650,1148555359436914863),(1655,2292184663457042605729569818902594),(1661,1121515611743748120),(1662,30830043577577798159613956),(1668,62129789796400),(1684,7584071705),(1698,57181383270470),(1751,1153061708849864897),(1754,69826572378137),(1786,17593863946245),(1787,126454038577185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722098 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x7640d181c5038d 0x14c1e9802f00fa 0x4ca017c005076e 0xce427184d505de) (w 0x19744b8850d1a12 0x29042178315030a 0x1d44415882f0fba 0xc54012885280a7)) (q (w 0x9618a8901004e 0x2a8448d842f19dd 0x1fa41bc85af030a 0x234012830b0fc6) (w 0x1d44003851900a6 0x219c0a28bf4804b 0x2192012c007004a 0xed401240278a9e))) (q (q (w 0x19e41bd802f0abe 0x20c2012c0050662 0x21942178007127a 0x13400380250002) (w 0x7c3b24025800e 0x1fca026c00500ce 0x14e0028757003e 0xbc1da802d0fed)) (q (w 0x23c3a8837b0ae6 0x1400f87fd0ff2 0x4026801f0cf2 0xbe0028025000e) (w 0x48c062802d0eb5 0x4026808f0ea2 0x943a787610eba 0xbe0028007005e)))) (q (q (q (w 0xbc3b1801f0ffd 0x1fc2017c005004a 0x14003801f007e 0x13401f8754809b) (w 0x96012802f000e 0x9a2017c31508ed 0x20ac13d404d90c2 0x15600380011066)) (q (w 0x4026808d04d1 0x46415d800700aa 0x13601280070ea2 0x23b202ac7f904d1) (w 0x66c0ed87350312 0xa7416080bf000e 0x15e002837b0572 0x169c14183230549))) (q (q (w 0xdec20184b500ae 0x1c3f88005000e 0x9a202bc025009a 0xda41de855f0a9a) (w 0xb0425a80bf08c6 0xdec26980550806 0x943a88057000a 0x46415d404d809a)) (q (w 0x136003804d004a 0x2192004c0090581 0x134c4d54055809a 0x20c402a842f004a) (w 0x25a012c04d000e 0x1d8441781f1007e 0x940028007051a 0xce41758008809b))))) (q (q (q (q (w 0xa3405e89b7062a 0x61c304800706f6 0x20bc002818b007e 0x58c3fe4055800e) (w 0xfc0c3860900aa 0x1343f48007105e 0xf64412404d804a 0x18440038461155a)) (q (w 0x154022883280ab 0x1340038755000e 0x1c0044045804a 0x134c4a74009800a) (w 0x14c429b84bf06d2 0xa3405e80090c7a 0xfc04e860906f6 0x9402280050c22))) (q (q (w 0xdec1468008808b 0x1cc1b34009800a 0x60c0888731027a 0x1840028179003e) (w 0x1560068609094a 0x50a02bc03f030d 0x2401785d30316 0x1140268025051a)) (q (w 0xc2c4b54009800e 0x24022818b009a 0xa340074009800e 0x1c3f8800506f6) (w 0x940268009136a 0x1415c4007808a 0x3e00282c08013 0x392012c00501c1)))) (q (q (q (w 0x14073402f800a 0x13600280ec808b 0xaca02cc0050369 0x1414e405b800a) (w 0x18e002840280bb 0x2382033c00511b1 0x142464069800a 0x1ce00281c680d7)) (q (w 0x1c7a03ac0050989 0x142774077800a 0x1f6002826a80f3 0x103203fc0050ab5) (w 0x142c14081800a 0x22600281a0810f 0x181a045c00508e1 0x140b74095800a))) (q (q (w 0x26600281e0812f 0x72204fc0050ce9 0x1407e40a1800a 0x29e00286cc8147) (w 0xd6a054c005170d 0x1436840ab800a 0x2c600280ea815b 0x17d2019c0050065)) (q (w 0x1400f40b5800a 0x2f6002859c803f 0x37a061c005062d 0x140de40c5800a) (w 0x3260028210818f 0x4ba069c00503e9 0x1401a40d9800a 0x23e002808e806b)))))) (q (q (q (q (q (w 0x1122002c00502e5 0x33c41840db80ae 0x84c0fb82c2819f 0x5845fb40dd8b5e) (w 0x37e18a8185010a 0x31fc59440e18eba 0x2c403584a30222 0x384035c007089a)) (q (w 0x1ac3a640e18ea2 0x37c3ee40e181c2 0x3863a880e11056 0x37a071c06b0ec5) (w 0x384072c7df1072 0x1ac3a740e18ea2 0x3843f887f301cf 0x12e02587e881c3))) (q (q (w 0x246c06680930589 0x12c0704093809e 0x13c06080928097 0x24e0bf87f9009f) (w 0x1d44070804b0fb2 0xbc02683d28097 0x1ac014874c805f 0x23413d803a8053)) (q (w 0x12c01481190ae6 0x62c04289f28053 0x1fac42e80e30077 0xa602587510052) (w 0x20ac3ee875101bd 0xa63a880e50052 0x1fc43f9809301cd 0xa63a880290fb2)))) (q (q (q (w 0x12e3a8808d01bd 0x1c344c68c8b08b9 0x14342748b1d0dca 0xc2c0c28aa11726) (w 0x23422c804b0fc2 0x21600380290ea2 0x1c042804b102d 0x1164025828a810b)) (q (w 0x72a025c029010a 0x9c014408589a2 0x134c447404b8096 0x1bc0a68296811b) (w 0x92c35086a70d0a 0x8c4175807300b2 0x254403b89810056 0x1fd40b8896703d6))) (q (q (w 0x1d4400384d30ff2 0xa402587ff0fb2 0x89414388e28053 0x10bc43589711202) (w 0xd2c3b0830d0336 0x3cc39281930512 0x7c3ae87510a36 0x31c007402b80c6)) (q (w 0x29c05583d30097 0x137c05d875a8127 0x242c3b0802b005a 0x1d440318093011e) (w 0x7c198844d0eba 0xae00f8755000e 0xb61e9804d0095 0x5fc66f854d009d))))) (q (q (q (q (w 0x1c014802b0ea2 0x8b42d781d28097 0x1f8402180bb0fc6 0x13403f4043800e) (w 0x1bc357804307a6 0x10bc26f850d0992 0x205c3f4817f12c6 0x12c3f28063014e)) (q (w 0xa4015844d0ea2 0x5fc0274043800e 0x20ac40187dd0097 0xae014802b0086) (w 0x1da016c0a70059 0x242c1b7806309a6 0xac00f833101b2 0x1d4403880070052))) (q (q (w 0x7c15d80070056 0xae014802b08b2 0xa84061807d01e1 0x10e031801f00ba) (w 0x14c41c88070095 0x1f7c01483310056 0x21c00d402b8056 0x12e22680510166)) (q (w 0x10400d8035093d 0x119432482d10bde 0x2ec08b80630b2e 0x21542d783610bb2) (w 0x137c27184e90176 0x284c217804b1a52 0x212c40e844d005a 0x219400f876300c6)))) (q (q (q (w 0x20c200dc0070fd6 0x20fc425801b1452 0xac014801f0ec6 0xec424401b800e) (w 0x1d443ac88450fc2 0x45c0554029800e 0xc14016402b9676 0xac025c63f0166)) (q (w 0x343ad876107fe 0xae00a84a114fe 0x45c1ff88590735 0x128459d80bf005e) (w 0x12840258a7e809b 0x213c01d88528097 0x34015804b009a 0x18fc016402b830a))) (q (q (w 0xf653f8c45007a 0xa600380290fe9 0x1d440c2802b13cd 0x6c0c3803d09be) (w 0x1d3c69487fc8057 0xf426f80290056 0x5600d8187002a 0x1c3fa8b01104d)) (q (w 0xae088854a8053 0x7c404680d30e7e 0xf63b0882f094a 0x12e18a856101a9) (w 0x372026c4a501a1 0x2ccc1888d0904e2 0x148428585990b36 0x13402587dd06de))))))) (q (q (q (q (q (q (w 0x1d4425281f101a6 0x10bc2d785610a22 0x26e43aa404b807a 0xf40f9804b030a) (w 0x61c00a80290c9a 0xac39d403d8036 0x12940f8808d01a6 0x3401e875b1052)) (q (w 0xae00d8187002a 0x1f7201eca29105d 0x28a400680a50076 0x1934014803d03e6) (w 0xec51488288077 0x54014800d0056 0x1544b540298036 0x1ff426989bf0e9e))) (q (q (w 0x5401487f112ce 0x56003801b030e 0x20424f83ab074d 0x3c2fd860114ca) (w 0x59c0b580c90012 0x1041a683550336 0x182400f800d0086 0xa65e7867700c6)) (q (w 0x6c0c380150036 0x6e2a48864802b 0x25e409d402b802a 0x28c01983d30456) (w 0x61459f800d10a6 0x1ff43b0806919f6 0x11f4015805709ce 0x24143fe4033802a)))) (q (q (q (w 0x1fc2019c0150066 0x139c01984610bee 0x11f401580570c22 0x1ffa019c7e9002a) (w 0xa9c3b1403b8062 0x10e13e87ea807b 0x2da025c0c9001d 0xcc0158015008e)) (q (w 0x5401d82810057 0xcc06b87f08067 0x5401f802b0ea2 0x1c16e884a8067) (w 0x11f40198042808f 0xa0400a4033802a 0x3400a84890056 0x36d401e40338066))) (q (q (w 0xcc00f802b002a 0x2ab46fb8962809b 0x134006801f09ce 0x56019802b002a) (w 0xae09e8a330781 0x20fa019c7510105 0xc023404d818a 0x54003884b109a)) (q (w 0x1d5c0018764808f 0x2ec400b404f802a 0x27cc37e842f12c6 0x19403680af030a) (w 0x5e00a80470a22 0x5c028c0e30139 0x75c1208ce0802f 0x17406481770122))))) (q (q (q (q (w 0x21c007810f0456 0x1fea029c02d013e 0x6c40a381cf0072 0x9dc3a0818f0206) (w 0xcf4003803104de 0x15f402982eb00e6 0x21a431481850036 0x11f401e803100ce)) (q (w 0x1c29c8459002e 0x204454f4017802a 0x2e4c0428b711156 0x1b42b18001030a) (w 0x33c01f85110ea2 0x1c00a8017008e 0x5400b80cf004e 0x67415a8c5a802f))) (q (q (w 0x47c128807b19a6 0x1b42b185110316 0x543a88065002a 0x62c32d80188037) (w 0xe4462b83af1a8a 0x11f417e80430732 0x11c2b187510036 0x8a00cc015002e)) (q (w 0x62c0f4818b0a82 0x1d4443285610037 0x217400b80470a22 0x2ba00bc0190fd6) (w 0x660c5803313e6 0x33a013c01510c2 0x54027884100d6 0x6145b281e68067)))) (q (q (q (w 0x11644308a9f028a 0xcc40d8811002a 0x9c00380150ea2 0x33a013c0150fda) (w 0x22ca019c0150062 0x9c0198007002a 0x1cc249802c804f 0x1e1c26f873719ca)) (q (w 0x104c0c280af12c6 0x2c400b805f0c52 0x9c00080030eae 0x40188007002a) (w 0x1b400c4033804e 0xcc01380030fbe 0x8c4244019802a 0xecc1d680a9108a))) (q (q (w 0xb342f485eb13aa 0x18dc5608cfd0d4e 0x4a42a88df50182 0x5c07f817d17de) (w 0x1c01980190ea2 0x6601380030086 0x2194028834717e9 0x8e00c801710aa)) (q (w 0x1d0402c801d1381 0x10dc481814b0a4e 0x8f401080370026 0x2dbc1fa83fd044a) (w 0x165c3cf8369187a 0x13343248479144a 0x18a442584c909aa 0x2ec01780f700e6)))))) (q (q (q (q (q (w 0x276450984fb089a 0x1fac01188650232 0x2154434875110ba 0x1c00c883f002e) (w 0x4644ec896b002a 0x4e00c88650046 0x4c23084cf07c1 0x8c08c80171096)) (q (w 0x189a009c0070032 0x4c3a887eb10ba 0x222009c01910ca 0x5e00a84590016) (w 0x4ec0bc89b9012d 0x34c03084a50056 0x54009876503e2 0x5e400281428033))) (q (q (w 0x6465d8045027e 0x7c45c684a501a6 0x4c308809d11aa 0x1600a88670eca) (w 0x25c00cc4a70275 0x15c00a87651066 0x76002847d0026 0x186c050863f17d1)) (q (w 0x129c05680b5001e 0x4c419800b012e 0x280c00a80070eca 0x3442b801d01ea) (w 0x7600a80050026 0x7406980170cd9 0x4c3b2800508fa 0x1a6404e4005802a)))) (q (q (q (w 0x5e00980050c22 0x1bfa00cc0b10031 0x19a200ec00f05d6 0x7406481e316aa) (w 0x181409a818f0e6a 0x19c43148185085e 0x760098019105e 0x2b4c1d58c690641)) (q (w 0x8633886290c8e 0x1cc301845717fd 0x94098802100b6 0x18a43b98671003a) (w 0x145c00b847d0032 0x4c0028605001a 0x129c3b94019800e 0x27200ec013000a))) (q (q (w 0x4c00c86110222 0x6401f80168047 0x19c41808094802f 0x20a444b8045018e) (w 0x4c002800d0046 0x6600b80f5003a 0x6402b8111002d 0x34c2e940178026)) (q (w 0x5e0098005002e 0x66003804b161d 0x181419682410681 0x6200ec6710c52) (w 0x74039809908da 0x18a43b98671085e 0x343ad85610033 0x1c00987590ec2))))) (q (q (q (q (w 0x7600280170eaa 0x1d8402b812d1371 0x1400b801d0026 0x21843a8801a800b) (w 0x215c42685650a22 0x143f68013001a 0x544338007002a 0x314521809a802f)) (q (w 0x19c42b2862914fe 0x3442487e910a6 0x6200dc0070c0a 0x1400b801b0172) (w 0x660038013001a 0x12ac00a8b390021 0x5c3b980050232 0x77a002c0190026))) (q (q (w 0x5c002805708b2 0x10401a40058026 0x1741fe80bb093e 0x210445581170c02) (w 0xc4016808b0012 0x25ac26f84b300c6 0x5fc48d886712c6 0x208443080cf0016)) (q (w 0x14400801f0eca 0x2184134801510d2 0x7c3b287ed1042 0x4600a80051002) (w 0x18c55e80751b5d 0x143ff8011116e 0x122009c015000e 0x5e43280110006)))) (q (q (q (w 0x33c002803b0fe5 0xe00a80110006 0x5fc28684c900f1 0xc018801f009e) (w 0x33c00b842f0022 0x540678013002a 0x455987fe8007 0xc002801108b2)) (q (w 0xc22c800101b6 0x3fc06540018022 0x29fc63c804d0e9e 0x343fb86111152) (w 0x440087fd0c0a 0x143ec8015000a 0x2e34514874e8007 0xc3f888a900ae))) (q (q (w 0x5400280010fea 0x17ec0404003800e 0x3c0048ba308da 0x14454806300ea) (w 0x2c41980030002 0xa002c015000e 0x400280570052 0x1e423680bc800b)) (q (w 0x1c00180011212 0x18c0104007800a 0x1c0008003000a 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h20 h28 h36 h44 h48 h58 h59 h62 h64 h78 h79 h91 h92 h100 h112 h120 h122 h126 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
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
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2722098 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4078,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1040 u92 92),(R u37 Z1960 37),(R u121 Z2944 121)⟩,⟨(R Z270 u5 5),Z1216,Z2183,Z3321⟩,⟨Z528,(R u126 Z1533 126),(R u48 Z2439 48),Z3765⟩,⟨(R u14 Z791 14),Z1756,(R (R Z2698 u100 100) u120 120),Z3996⟩⟩,⟨⟨⟨Z35,Z4101,Z35,Z35⟩,(R u85 Z1073 85),Z2011,Z3105⟩,⟨Z402,(R u121 Z1280 121),Z2252,Z3488⟩,⟨Z576,(R u79 Z1582 79),(R (R Z2562 u58 58) u178 178),Z3870⟩,⟨(R u21 (R u1 Z849 1) 21),Z1811,(R Z2777 u62 62),Z4016⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4132,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1109 85),(R u57 Z2070 57),(R u126 Z3204 126)⟩,⟨(R u14 Z460 14),(R (R Z1340 u92 92) u122 122),(R u101 Z2311 101),Z3546⟩,⟨Z618,Z1635,(R (R Z2616 u59 59) u179 179),Z3915⟩,⟨Z925,(R u37 Z1875 37),Z2830,Z4035⟩⟩,⟨⟨⟨Z139,Z4160,Z139,Z139⟩,(R u85 Z1157 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3239⟩,⟨Z488,(R u85 Z1478 85),(R u48 Z2383 48),Z3649⟩,⟨(R (R u14 Z696 14) u142 142),(R u101 (R u65 Z1692 65) 101),Z2648,(R Z3936 u120 120)⟩,⟨(R Z984 u91 91),(R u37 Z1908 37),(R u57 Z2923 57),(R Z4057 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4084,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1048 21),(R u37 Z1971 37),(R u121 Z3028 121)⟩,⟨(R u79 Z331 79),Z1225,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3327⟩,⟨(R Z538 u15 15),(R u126 Z1544 126),(R (R (R u48 Z2459 48) u64 64) u176 176),Z3810⟩,⟨(R u48 Z795 48),Z1765,(R u37 (R u21 Z2716 21) 37),Z4002⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4117,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1078 21),(R u48 (R u36 Z2022 36) 48),(R u126 (R u121 Z3132 121) 126)⟩,⟨Z406,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2270 u100 100) u112 112),Z3496⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u79 Z1589 79),Z2579,Z3899⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1819 36),(R u126 Z2799 126),(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4144 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1128,(R u57 Z2083 57),(R u126 (R Z3209 u122 122) 126)⟩,⟨(R u14 Z466 14),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2329,Z3560⟩,⟨(R u79 Z660 79),Z1652,Z2627,(R Z3922 u20 20)⟩,⟨Z932,(R u101 Z1890 101),Z2851,Z4040⟩⟩,⟨⟨⟨Z152,Z4166,Z152,Z152⟩,(R u85 Z1170 85),Z2152,Z3260⟩,⟨Z500,Z1496,(R u48 Z2390 48),Z3665⟩,⟨(R u79 Z759 79),Z1712,(R u36 Z2653 36),(R Z3982 u20 20)⟩,⟨Z1018,(R u37 Z1913 37),(R u57 Z2927 57),(R (R Z4061 u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4090,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1060 85),(R u101 Z1985 101),Z3052⟩,⟨(R u79 Z343 79),(R u57 Z1239 57),Z2204,Z3372⟩,⟨(R u79 Z545 79),Z1557,(R u57 Z2490 57),Z3820⟩,⟨(R u79 Z809 79),(R u36 Z1773 36),(R u101 (R u85 Z2742 85) 101),Z4006⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4121,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1083 21),(R u48 (R u36 Z2029 36) 48),(R u121 Z3144 121)⟩,⟨(R Z429 u137 137),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2276,Z3506⟩,⟨Z604,Z1606,(R Z2589 u122 122),Z3903⟩,⟨Z902,(R u36 Z1825 36),Z2812,(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4149,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1133 21),(R u121 Z2100 121),Z3226⟩,⟨(R u14 Z472 14),Z1447,(R u48 Z2340 48),Z3611⟩,⟨(R u14 Z683 14),Z1656,Z2639,Z3926⟩,⟨Z956,(R u101 Z1895 101),(R Z2856 u120 120),Z4045⟩⟩,⟨⟨(R Z162 u20 20),Z1191,Z2161,(R u126 Z3291 126)⟩,⟨(R Z507 u78 78),(R u14 Z1506 14),Z2420,Z3697⟩,⟨(R u79 Z772 79),(R u36 Z1727 36),(R u36 Z2661 36),(R Z3986 u91 91)⟩,⟨Z1027,(R u101 Z1935 101),(R u121 Z2936 121),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4095 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1065 85),(R u101 Z1997 101),(R (R Z3100 u92 92) u122 122)⟩,⟨Z370,(R u57 Z1251 57),Z2219,Z3427⟩,⟨Z565,Z1566,Z2541,Z3825⟩,⟨Z830,Z1785,Z2765,(R Z4010 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4127,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1104 85),(R (R (R Z2062 u100 100) u112 112) u120 120),(R u126 Z3193 126)⟩,⟨(R u65 Z446 65),(R (R Z1336 u92 92) u122 122),(R u37 Z2287 37),Z3522⟩,⟨(R Z614 u92 92),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2594,Z3910⟩,⟨Z920,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2823,(R (R Z4030 u20 20) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4154 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1143 21),Z2117,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z476 14),(R u21 Z1461 21),(R u126 Z2361 126),Z3639⟩,⟨(R u14 Z690 14),(R u37 (R u1 Z1666 1) 37),Z2644,Z3932⟩,⟨Z969,(R u101 (R Z1904 u69 69) 101),(R (R Z2880 u64 64) u184 184),(R Z4050 u91 91)⟩⟩,⟨⟨Z178,(R Z1203 u20 20),(R Z2168 u122 122),(R (R Z3315 u112 112) u120 120)⟩,⟨Z516,(R u14 Z1517 14),(R u79 Z2426 79),Z3753⟩,⟨Z777,Z1731,Z2682,Z3990⟩,⟨(R Z1036 u92 92),(R u101 Z1939 101),(R u121 Z2940 121),Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4081,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1041 u92 92),(R u37 Z1961 37),(R (R u121 Z2945 121) u122 122)⟩,⟨Z285,Z1219,Z2188,Z3322⟩,⟨Z532,Z1537,(R u48 Z2444 48),Z3767⟩,⟨(R u48 (R u14 Z792 14) 48),Z1758,(R (R Z2699 u100 100) u120 120),Z3997⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4102,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u48 (R u36 Z2016 36) 48),(R u57 Z3117 57)⟩,⟨Z403,(R Z1282 u91 91),Z2253,Z3489⟩,⟨(R (R Z587 u44 44) u140 140),Z1583,(R (R Z2563 u58 58) u178 178),Z3872⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1812 u100 100),(R Z2778 u62 62),(R Z4017 u20 20)⟩⟩,⟨⟨⟨Z88,Z4141,Z88,Z88⟩,(R u85 Z1110 85),(R u57 Z2074 57),(R u126 (R Z3205 u122 122) 126)⟩,⟨Z462,Z1353,(R u101 Z2313 101),Z3547⟩,⟨(R (R Z644 u5 5) u15 15),Z1641,(R (R Z2618 u59 59) u179 179),Z3917⟩,⟨Z927,(R u37 Z1879 37),Z2832,Z4036⟩⟩,⟨⟨⟨Z141,Z4161,Z141,Z141⟩,(R u85 Z1159 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3242⟩,⟨Z489,(R u85 Z1484 85),(R u48 Z2385 48),Z3651⟩,⟨(R u79 Z752 79),(R u101 (R u65 Z1698 65) 101),Z2649,Z3937⟩,⟨Z985,(R u37 Z1910 37),(R u57 Z2924 57),(R Z4058 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4087,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1050 21),(R u37 Z1972 37),(R u121 Z3036 121)⟩,⟨(R u79 Z334 79),(R Z1230 u120 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3328⟩,⟨(R u79 Z539 79),(R Z1547 u78 78),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3813⟩,⟨(R u48 Z796 48),(R u36 Z1770 36),(R u37 (R u21 Z2719 21) 37),Z4003⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4118,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1079 21),(R u36 Z2023 36),(R u126 (R u121 Z3137 121) 126)⟩,⟨(R u1 Z408 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2271 u100 100) u112 112),Z3500⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u79 Z1595 79),Z2580,(R Z3900 u20 20)⟩,⟨Z883,(R u36 Z1821 36),(R Z2802 u120 120),(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4145,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,Z2086,(R u126 (R Z3210 u122 122) 126)⟩,⟨Z469,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u48 Z2330 48),Z3602⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1653 u92 92),Z2630,Z3923⟩,⟨Z934,(R u101 Z1891 101),Z2852,Z4042⟩⟩,⟨⟨(R u36 Z154 36),(R u85 Z1171 85),Z2154,Z3261⟩,⟨Z501,Z1500,Z2394,Z3666⟩,⟨(R u79 Z760 79),(R u36 Z1723 36),(R u36 Z2655 36),Z3983⟩,⟨Z1019,(R Z1931 u166 166),(R u57 Z2928 57),(R Z4062 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4092,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1061 85),(R u101 Z1986 101),Z3084⟩,⟨(R u79 Z344 79),(R u57 Z1242 57),Z2213,Z3375⟩,⟨Z547,Z1558,Z2511,Z3821⟩,⟨(R u79 Z811 79),(R u36 Z1774 36),(R u101 (R u85 Z2745 85) 101),Z4007⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4123,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1085 21),(R u36 Z2030 36),(R u126 Z3186 126)⟩,⟨(R u65 Z434 65),Z1320,(R u37 Z2278 37),Z3517⟩,⟨Z606,Z1608,(R Z2591 u122 122),Z3905⟩,⟨Z903,(R u36 Z1828 36),Z2813,(R Z4027 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4150 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1140 21),(R u121 Z2102 121),Z3227⟩,⟨Z473,(R u21 Z1449 21),(R u48 (R u14 Z2342 14) 48),Z3613⟩,⟨(R u14 Z684 14),(R Z1657 u92 92),Z2641,Z3927⟩,⟨(R Z957 u20 20),(R u101 Z1896 101),Z2862,(R Z4046 u120 120)⟩⟩,⟨⟨Z172,Z1196,(R Z2164 u122 122),(R u126 Z3294 126)⟩,⟨(R Z510 u78 78),Z1511,(R u79 Z2421 79),Z3703⟩,⟨(R u79 Z773 79),(R u36 Z1728 36),(R u36 Z2664 36),Z3987⟩,⟨Z1028,(R u101 Z1936 101),(R u121 Z2937 121),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4096 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1066 85),(R u101 Z1998 101),(R (R Z3101 u92 92) u122 122)⟩,⟨Z385,Z1256,Z2220,Z3430⟩,⟨Z566,Z1571,Z2548,Z3854⟩,⟨(R u21 (R u1 Z836 1) 21),Z1791,Z2766,Z4011⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4128,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1105 85),(R (R (R Z2063 u100 100) u112 112) u120 120),(R u126 Z3198 126)⟩,⟨(R u65 Z449 65),(R (R Z1337 u92 92) u122 122),(R u37 Z2290 37),Z3524⟩,⟨(R Z615 u92 92),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2610,Z3911⟩,⟨Z922,(R (R (R u36 Z1843 36) u44 44) u164 164),Z2824,(R Z4031 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4155 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1144 21),Z2135,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z477 14),(R u21 Z1462 21),(R u126 Z2372 126),Z3642⟩,⟨(R (R u14 Z692 14) u142 142),(R u37 (R u1 Z1672 1) 37),Z2645,Z3933⟩,⟨Z972,Z1905,(R (R Z2881 u64 64) u184 184),(R Z4052 u91 91)⟩⟩,⟨⟨Z179,(R Z1205 u20 20),(R Z2169 u122 122),Z3317⟩,⟨Z520,(R Z1522 u62 62),(R u79 Z2427 79),Z3754⟩,⟨(R u14 Z788 14),Z1732,Z2688,Z3991⟩,⟨(R Z1037 u92 92),(R u101 Z1941 101),(R u121 Z2941 121),Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4082,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1044 21),(R u37 Z1969 37),(R u121 Z3026 121)⟩,⟨Z289,Z1220,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3323⟩,⟨(R Z533 u15 15),(R u126 Z1539 126),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3769⟩,⟨(R u48 (R u14 Z793 14) 48),(R Z1760 u100 100),Z2700,Z3998⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4114,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1076,(R u36 Z2017 36),(R u57 Z3118 57)⟩,⟨Z404,Z1288,Z2259,Z3491⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u79 Z1587 79),(R (R Z2565 u58 58) u178 178),Z3895⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1813 u100 100),(R u126 Z2796 126),(R (R Z4018 u20 20) u91 91)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4142,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1111 85),(R u57 Z2076 57),(R u126 (R Z3206 u122 122) 126)⟩,⟨Z463,Z1355,(R u101 Z2317 101),Z3550⟩,⟨(R u79 Z656 79),Z1646,(R (R Z2619 u59 59) u179 179),Z3920⟩,⟨Z929,(R u37 (R Z1888 u5 5) 37),Z2849,Z4037⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4162 u120 120),(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1166 85),Z2144,Z3258⟩,⟨Z495,(R u85 Z1487 85),(R u48 Z2387 48),Z3661⟩,⟨(R u79 Z755 79),(R u101 (R u65 Z1703 65) 101),(R u36 Z2650 36),Z3939⟩,⟨(R Z988 u91 91),(R u37 Z1911 37),(R u57 Z2925 57),(R Z4059 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4088,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1052 21),(R u37 Z1974 37),(R u121 Z3037 121)⟩,⟨(R u79 Z335 79),(R Z1232 u120 120),Z2198,Z3352⟩,⟨Z542,Z1553,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3816⟩,⟨(R u48 Z797 48),(R u36 Z1771 36),(R u37 (R u21 Z2720 21) 37),Z4004⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4119,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1080 21),(R u48 Z2025 48),(R u126 (R u121 Z3138 121) 126)⟩,⟨(R u1 Z417 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2274 u100 100) u112 112),Z3501⟩,⟨Z592,(R u79 Z1599 79),Z2583,Z3901⟩,⟨Z900,(R u36 Z1822 36),Z2806,(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4147,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1130 21),(R u121 Z2093 121),Z3211⟩,⟨(R u14 Z470 14),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u48 (R u14 Z2333 14) 48),Z3608⟩,⟨(R u14 Z672 14),(R Z1654 u92 92),Z2632,(R Z3924 u91 91)⟩,⟨Z936,(R u101 Z1892 101),(R Z2854 u120 120),Z4043⟩⟩,⟨⟨(R u36 Z156 36),Z1180,Z2156,Z3262⟩,⟨Z505,Z1501,Z2399,Z3668⟩,⟨(R u79 Z767 79),(R u36 Z1724 36),Z2658,Z3984⟩,⟨Z1021,(R u101 Z1932 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4093,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1062 85),(R u101 Z1995 101),Z3095⟩,⟨(R Z349 u69 69),(R u57 Z1245 57),Z2217,Z3424⟩,⟨(R u79 Z551 79),Z1560,(R u121 Z2516 121),Z3822⟩,⟨Z820,(R u36 Z1775 36),(R u101 (R u85 Z2746 85) 101),Z4008⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4125,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1086 21),(R u48 Z2031 48),(R u126 Z3187 126)⟩,⟨(R u65 Z437 65),Z1322,(R u37 Z2281 37),Z3519⟩,⟨(R Z612 u92 92),Z1609,(R Z2592 u122 122),Z3907⟩,⟨(R Z904 u20 20),(R u36 Z1831 36),Z2814,(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4151,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1141 21),(R u121 Z2106 121),Z3231⟩,⟨Z474,(R u21 Z1452 21),(R u48 (R u14 Z2344 14) 48),Z3632⟩,⟨(R u14 Z685 14),(R Z1658 u92 92),Z2642,Z3929⟩,⟨(R Z959 u20 20),(R u101 Z1898 101),Z2869,Z4047⟩⟩,⟨⟨Z173,Z1197,(R Z2166 u122 122),Z3297⟩,⟨Z512,(R u14 Z1512 14),(R u79 Z2424 79),Z3706⟩,⟨(R u79 Z775 79),Z1729,Z2675,Z3988⟩,⟨Z1031,(R u101 Z1937 101),(R u121 Z2938 121),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4097,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1068 85),(R u101 Z2000 101),(R (R Z3102 u92 92) u122 122)⟩,⟨Z400,(R u121 Z1268 121),Z2221,Z3445⟩,⟨Z567,(R Z1574 u15 15),Z2551,Z3866⟩,⟨(R u21 (R u1 Z842 1) 21),Z1808,Z2769,Z4012⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4129 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1106 85),Z2064,(R u126 Z3199 126)⟩,⟨Z455,(R (R Z1338 u92 92) u122 122),(R Z2299 u173 173),Z3525⟩,⟨(R Z616 u92 92),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2613,Z3913⟩,⟨Z923,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2826,(R Z4033 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4156,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1154 u151 151),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z478 14),(R Z1470 u157 157),(R (R Z2377 u78 78) u112 112),Z3644⟩,⟨(R (R u14 Z693 14) u142 142),(R u37 (R u1 Z1677 1) 37),Z2646,Z3934⟩,⟨Z981,(R u37 Z1906 37),(R (R Z2884 u64 64) u184 184),(R Z4054 u91 91)⟩⟩,⟨⟨Z181,Z1213,Z2170,Z3318⟩,⟨Z521,Z1527,(R u79 Z2428 79),Z3755⟩,⟨(R u14 Z789 14),Z1737,(R (R Z2694 u100 100) u120 120),Z3992⟩,⟨Z1038,Z1958,(R u121 Z2942 121),(R Z4075 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4083,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1046 21),(R u37 Z1970 37),(R u121 Z3027 121)⟩,⟨(R (R Z298 u69 69) u78 78),Z1222,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3325⟩,⟨(R Z534 u15 15),(R u126 Z1541 126),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3774⟩,⟨Z794,(R Z1761 u100 100),(R u37 (R u21 Z2710 21) 37),Z4001⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4116,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1077 21),(R u48 Z2019 48),(R Z3129 u62 62)⟩,⟨Z405,Z1305,Z2265,Z3495⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1588,(R (R Z2567 u58 58) u178 178),Z3898⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1814 u100 100),(R u126 Z2797 126),(R Z4019 u20 20)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4143,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1112 85),(R u57 Z2080 57),(R u126 (R Z3207 u122 122) 126)⟩,⟨(R u14 Z465 14),Z1358,Z2325,Z3551⟩,⟨(R u79 Z657 79),Z1647,Z2626,Z3921⟩,⟨Z930,(R u101 Z1889 101),Z2850,Z4039⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4164 u120 120),(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1168 85),Z2145,Z3259⟩,⟨Z499,(R u85 Z1490 85),(R u48 Z2388 48),Z3663⟩,⟨(R u79 Z756 79),(R u101 (R u65 Z1704 65) 101),Z2652,(R Z3981 u20 20)⟩,⟨Z1016,(R u37 Z1912 37),(R u57 Z2926 57),(R Z4060 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4089,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1983 u167 167),(R u121 Z3039 121)⟩,⟨Z336,Z1235,Z2201,Z3353⟩,⟨(R u79 Z543 79),Z1554,Z2488,Z3817⟩,⟨(R u79 Z808 79),(R u36 Z1772 36),(R u101 (R u85 Z2736 85) 101),Z4005⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4120 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1081 21),(R u48 (R u36 Z2028 36) 48),(R u121 Z3143 121)⟩,⟨(R u1 Z421 1),(R (R Z1313 u58 58) u154 154),(R (R Z2275 u100 100) u112 112),Z3505⟩,⟨Z602,(R Z1601 u91 91),(R Z2588 u122 122),(R Z3902 u91 91)⟩,⟨Z901,(R u36 Z1824 36),Z2811,(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4148,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1131 21),(R u121 Z2096 121),Z3225⟩,⟨(R u14 Z471 14),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u14 Z2336 14),Z3610⟩,⟨(R u14 Z674 14),(R Z1655 u92 92),Z2636,Z3925⟩,⟨Z954,(R u101 Z1894 101),(R Z2855 u120 120),Z4044⟩⟩,⟨⟨(R u36 Z159 36),Z1182,Z2158,Z3263⟩,⟨(R Z506 u78 78),(R u14 Z1503 14),(R Z2408 u15 15),Z3670⟩,⟨(R u79 Z771 79),(R u36 Z1726 36),(R u36 Z2659 36),(R Z3985 u91 91)⟩,⟨Z1022,(R u101 Z1934 101),(R u121 Z2935 121),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4094,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1064 85),(R u101 Z1996 101),(R Z3099 u122 122)⟩,⟨Z353,(R u57 Z1248 57),Z2218,Z3425⟩,⟨(R u79 Z556 79),Z1562,Z2537,Z3823⟩,⟨(R (R Z829 u78 78) u112 112),Z1782,Z2753,(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4126,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1103 85),(R (R (R Z2058 u100 100) u112 112) u120 120),(R u126 Z3188 126)⟩,⟨(R u65 Z440 65),Z1331,(R u37 Z2284 37),Z3521⟩,⟨Z613,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2593 u122 122),Z3908⟩,⟨(R Z906 u20 20),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2815,(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4153,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1142 21),Z2112,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z475,(R u21 Z1456 21),(R u14 Z2347 14),Z3635⟩,⟨(R u14 Z687 14),Z1659,Z2643,Z3930⟩,⟨Z968,(R u101 Z1901 101),Z2875,Z4049⟩⟩,⟨⟨Z175,Z1202,(R Z2167 u122 122),(R u126 Z3303 126)⟩,⟨Z515,(R u14 Z1514 14),Z2425,Z3752⟩,⟨(R u79 Z776 79),Z1730,Z2677,Z3989⟩,⟨Z1034,(R u101 Z1938 101),(R u121 Z2939 121),Z4072⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4098,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1069 85),Z2009,(R (R Z3104 u92 92) u122 122)⟩,⟨Z401,(R u121 Z1271 121),Z2222,Z3446⟩,⟨Z570,(R Z1577 u15 15),Z2560,Z3868⟩,⟨(R u21 (R u1 Z847 1) 21),Z1809,(R Z2774 u62 62),Z4015⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4130,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1107 85),(R u57 Z2067 57),(R u126 Z3200 126)⟩,⟨Z459,(R Z1339 u122 122),(R u101 Z2304 101),Z3545⟩,⟨(R Z617 u92 92),Z1634,(R (R Z2615 u59 59) u179 179),(R Z3914 u120 120)⟩,⟨Z924,(R u37 Z1873 37),Z2829,(R Z4034 u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4157,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1156 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3237 u59 59) u191 191)⟩,⟨Z479,(R u85 Z1475 85),Z2382,Z3645⟩,⟨(R (R u14 Z695 14) u142 142),(R u37 (R u1 Z1678 1) 37),Z2647,Z3935⟩,⟨(R Z983 u91 91),(R u37 Z1907 37),(R (R Z2885 u64 64) u184 184),(R Z4055 u91 91)⟩⟩,⟨⟨Z184,Z1214,Z2181,Z3319⟩,⟨Z522,(R u126 Z1530 126),(R Z2429 u112 112),Z3756⟩,⟨(R u48 (R u14 Z790 14) 48),Z1755,(R (R Z2696 u100 100) u120 120),Z3995⟩,⟨(R Z1039 u92 92),(R u37 Z1959 37),(R u121 Z2943 121),Z4076⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
