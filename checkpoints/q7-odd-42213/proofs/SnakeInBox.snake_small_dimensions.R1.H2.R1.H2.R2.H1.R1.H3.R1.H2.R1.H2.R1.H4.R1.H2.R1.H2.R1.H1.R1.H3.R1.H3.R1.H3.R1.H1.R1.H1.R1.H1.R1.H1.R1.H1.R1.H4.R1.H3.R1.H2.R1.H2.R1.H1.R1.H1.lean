import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2720510 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 15906250925) (lf 15034163414) (lf 3309935)) (node (lf 5301739535) (lf 1387141674136010772) (lf 13208364209366475784230) (lf 5301739535)) (node (lf 963853893275631750) (lf 11806208975238779502624) (lf 16443547829) (lf 963853893275631750)) (node (lf 53330676293649) (lf 5436465223) (lf 3326251) (lf 53330676293649))) (node (node (lf 7231862348606289805445) (lf 12819226791) (lf 6510338127) (lf 3383707)) (node (lf 7748434236364146507923) (lf 104465887019174) (lf 7315693645) (lf 7748434236364146507923)) (node (lf 972865490711134356) (lf 6778626117) (lf 137454927200446) (lf 972865490711134356)) (node (lf 1315106069726666756) (lf 7583965263) (lf 3440961) (lf 1315106069726666756))) (node (node (lf 13355901063) (lf 16174686383) (lf 193520556703776) (lf 131956831289446)) (node (lf 99516071190675) (lf 4362575925) (lf 132507192058031) (lf 99516071190675)) (node (lf 6936696433977169445004) (lf 127008023109831) (lf 3482023) (lf 6936696433977169445004)) (node (lf 11745419399) (lf 1080978823360118928) (lf 3359055) (lf 11745419399))) (node (node (lf 1155085) (lf 3959857203) (lf 59930162274341) (lf 1155085)) (node (lf 47832447000599) (lf 35738356244535) (lf 1007699) (lf 47832447000599)) (node (lf 4362346525) (lf 1794255) (lf 3522841) (lf 4362346525)) (node (lf 127555161325704) (lf 22817570836) (lf 3473761) (lf 127555161325704)))) (node (node (node (lf 9798992004) (lf 15906349229) (lf 6376087579) (lf 3482023)) (node (lf 82209907429036952849072136) (lf 1098981675319574676) (lf 1044962122311188646) (lf 82209907429036952849072136)) (node (lf 10330320810210796666888) (lf 1441187619047604256) (lf 2056411) (lf 10330320810210796666888)) (node (lf 106113677893777) (lf 7449862223) (lf 3375413) (lf 106113677893777))) (node (node (lf 2617434119) (lf 16040452239) (lf 15101321435) (lf 85772107743256)) (node (lf 1946329107) (lf 12819341499) (lf 132507057823917) (lf 1946329107)) (node (lf 1946378259) (lf 125907840311429) (lf 141303419248833) (lf 1946378259)) (node (lf 12148056197) (lf 62128917192781) (lf 3547567) (lf 12148056197))) (node (node (lf 1677795335) (lf 12953460909) (lf 141302345474265) (lf 1677795335)) (node (lf 99516071190661) (lf 4094074909) (lf 16040911023) (lf 99516071190661)) (node (lf 6375612439) (lf 126457663250566) (lf 3383707) (lf 6375612439)) (node (lf 15503515783) (lf 712787) (lf 3473749) (lf 15503515783))) (node (node (lf 9887797121270329483268) (lf 12282405043) (lf 1603340847750348836) (lf 9887797121270329483268)) (node (lf 3691175943) (lf 4362592303) (lf 679987) (lf 3691175943)) (node (lf 6509830169) (lf 7315497029) (lf 3440925) (lf 6509830169)) (node (lf 1532079) (lf 1540278906820018198) (lf 3375461) (lf 1532079)))) (node (node (node (lf 4630585349) (lf 4228259887) (lf 123160135155916) (lf 3187075)) (node (lf 7674638256168252850312) (lf 1499191) (lf 15638257893) (lf 7674638256168252850312)) (node (lf 88520954929301) (lf 869299194305052832) (lf 25502367804) (lf 88520954929301)) (node (lf 123705863905425) (lf 14027448463) (lf 3522869) (lf 123705863905425))) (node (node (lf 9597689991) (lf 35737416605713) (lf 14967070935) (lf 1474612)) (node (lf 29138736029701) (lf 16845889723) (lf 130307430383788) (lf 29138736029701)) (node (lf 102814874558611) (lf 5839118407) (lf 3195139) (lf 102814874558611)) (node (lf 125906229502117) (lf 62128917192721) (lf 3424585) (lf 125906229502117))) (node (node (lf 84122371432583) (lf 132504104607917) (lf 8302034753247350751392) (lf 84122371432583)) (node (lf 1677910035) (lf 103916399665309) (lf 1657386792661942320) (lf 1677910035)) (node (lf 6375858199) (lf 180324605132808) (lf 3244301) (lf 6375858199)) (node (lf 11879637157) (lf 5839151123) (lf 3408215) (lf 11879637157))) (node (node (lf 95118293082253) (lf 12282388627) (lf 9003056068993060733092) (lf 95118293082253)) (node (lf 100615582834835) (lf 12953575611) (lf 2007219) (lf 100615582834835)) (node (lf 18143888220177) (lf 15906513101) (lf 3227941) (lf 18143888220177)) (node (lf 4094042157) (lf 119311441649815) (lf 3359079) (lf 4094042157)))) (node (node (node (lf 11074084997) (lf 7449468967) (lf 1826911) (lf 3416479)) (node (lf 10134659219) (lf 1396149973036613654) (lf 1941613) (lf 10134659219)) (node (lf 119307817394325) (lf 1153027620231053472) (lf 140754267521246) (lf 119307817394325)) (node (lf 1351717) (lf 14966972559) (lf 3506487) (lf 1351717))) (node (node (lf 10134610055) (lf 11216124835161333678124) (lf 1585320401457250336) (lf 1753174)) (node (lf 1946329093) (lf 4362575931) (lf 61029808201775) (lf 1946329093)) (node (lf 119859250946194) (lf 6912794631) (lf 3326211) (lf 119859250946194)) (node (lf 56628540137479) (lf 123709085556881) (lf 3195211) (lf 56628540137479))) (node (node (lf 9731907717) (lf 16174686353) (lf 9445746396616225063072) (lf 9731907717)) (node (lf 3691192343) (lf 103915996946589) (lf 9445818464107209818288) (lf 3691192343)) (node (lf 10551960982613844475918) (lf 745551) (lf 3408153) (lf 10551960982613844475918)) (node (lf 127555161342116) (lf 22817685572) (lf 3318163) (lf 127555161342116))) (node (node (lf 112711552966797) (lf 1387141674136125476) (lf 1612349146651181126) (lf 112711552966797)) (node (lf 118209782161559) (lf 12819325111) (lf 1859795) (lf 118209782161559)) (node (lf 53330676293661) (lf 15906611405) (lf 3162411) (lf 53330676293661)) (node (lf 7315234829) (lf 972895731106496662) (lf 3178861) (lf 7315234829))))) (node (node (node (node (lf 1106053) (lf 12684992677) (lf 14564376728) (lf 3408241)) (node (lf 5301985295) (lf 99517816152213) (lf 131407143297191) (lf 5301985295)) (node (lf 963870386017198226) (lf 1441187619047702576) (lf 2056315) (lf 963870386017198226)) (node (lf 88521223381137) (lf 6376005711) (lf 3178801) (lf 88521223381137))) (node (node (lf 1105927) (lf 11745419407) (lf 6376087639) (lf 83572547584016)) (node (lf 1220629) (lf 104465887019158) (lf 7315693613) (lf 1220629)) (node (lf 972861642219094152) (lf 827461) (lf 17248952545) (lf 972861642219094152)) (node (lf 12148121765) (lf 62128917192783) (lf 3473729) (lf 12148121765))) (node (node (lf 13356032135) (lf 106114751783057) (lf 123710025212121) (lf 1884262)) (node (lf 99516339626131) (lf 4362575917) (lf 16175194319) (lf 99516339626131)) (node (lf 8117288054694580748428) (lf 118211393151111) (lf 3514795) (lf 8117288054694580748428)) (node (lf 15503581351) (lf 1080987069898670224) (lf 3375445) (lf 15503581351))) (node (node (lf 24740957921293) (lf 3557187603) (lf 1603340847750594628) (lf 24740957921293)) (node (lf 3691175955) (lf 4362592315) (lf 1007667) (lf 3691175955)) (node (lf 6509830173) (lf 14631420108) (lf 3244315) (lf 6509830173)) (node (lf 163831125229612) (lf 1761367) (lf 3490145) (lf 163831125229612)))) (node (node (node (lf 1089541) (lf 15906218125) (lf 14832853147) (lf 3539313)) (node (lf 6493974569610265067656) (lf 1098977826827436180) (lf 1071984270166769830) (lf 6493974569610265067656)) (node (lf 1261025489527685140) (lf 1441187618913386528) (lf 2056379) (lf 1261025489527685140)) (node (lf 123705863938193) (lf 100949364644900102929432590) (lf 3391797) (lf 123705863938193))) (node (node (lf 4764917767) (lf 1450033) (lf 123710025162959) (lf 1245208)) (node (lf 3556941843) (lf 12685107355) (lf 132507057627309) (lf 3556941843)) (node (lf 3959660571) (lf 13691822212) (lf 141303352131776) (lf 3959660571)) (node (lf 15369412773) (lf 7584096337) (lf 3342663) (lf 15369412773))) (node (node (lf 1677795333) (lf 11879686289) (lf 123709622460577) (lf 1677795333)) (node (lf 99516339626117) (lf 4094009373) (lf 1080995317645164718) (lf 99516339626117)) (node (lf 6375858209) (lf 5436399685) (lf 3522823) (lf 6375858209)) (node (lf 127005875364007) (lf 745555) (lf 3490133) (lf 127005875364007))) (node (node (lf 86321394720901) (lf 12550840499) (lf 9003074085041039229124) (lf 86321394720901)) (node (lf 5838659591) (lf 4228341815) (lf 2056437) (lf 5838659591)) (node (lf 4362346513) (lf 7315496973) (lf 3522845) (lf 4362346513)) (node (lf 12483674284) (lf 1540282755446259734) (lf 3391845) (lf 12483674284)))) (node (node (node (lf 2483134469) (lf 7449485359) (lf 123160135155868) (lf 3219847)) (node (lf 7674638256168252833928) (lf 1396149973036711974) (lf 16175145191) (lf 7674638256168252833928)) (node (lf 119307280507029) (lf 1153027620231151792) (lf 208915397443644) (lf 119307280507029)) (node (lf 123708011454617) (lf 14966972615) (lf 3359031) (lf 123708011454617))) (node (node (lf 10134560903) (lf 62126769446957) (lf 14967038159) (lf 1490998)) (node (lf 1677893637) (lf 9224227824150620029082) (lf 1957999) (lf 1677893637)) (node (lf 120407060603027) (lf 6912860231) (lf 3227907) (lf 120407060603027)) (node (lf 125906229436549) (lf 132506252353743) (lf 3457353) (lf 125906229436549))) (node (node (lf 9731907719) (lf 132503030833297) (lf 9445746397716005191840) (lf 9731907719)) (node (lf 30238247673875) (lf 106115557138605) (lf 1657386792527724592) (lf 30238247673875)) (node (lf 6375858191) (lf 180325276237832) (lf 3457297) (lf 6375858191)) (node (lf 11208532105) (lf 14698602707) (lf 3473751) (lf 11208532105))) (node (node (lf 112710479126669) (lf 12550824083) (lf 9003074083391570215076) (lf 112710479126669)) (node (lf 118207768879251) (lf 106115691372719) (lf 2056419) (lf 118207768879251)) (node (lf 35736342732825) (lf 14832738501) (lf 3309861) (lf 35736342732825)) (node (lf 3288702989) (lf 122609976533143) (lf 3408231) (lf 3288702989)))) (node (node (node (lf 13221568645) (lf 4228243471) (lf 53332690034775) (lf 3441021)) (node (lf 14161191059) (lf 11437260579116744491030) (lf 7584194661) (lf 14161191059)) (node (lf 119307280490633) (lf 1153027620096835744) (lf 140754267521214) (lf 119307280490633)) (node (lf 55528894341157) (lf 16040714383) (lf 3522871) (lf 55528894341157))) (node (node (lf 11208351879) (lf 11216124826914795126800) (lf 193520556818464) (lf 131956428636256)) (node (lf 3557007381) (lf 4094124085) (lf 1648379043718479918) (lf 3557007381)) (node (lf 1286173) (lf 56630687948871) (lf 3350935) (lf 1286173)) (node (lf 1324087980348203014) (lf 132505178579089) (lf 3244363) (lf 1324087980348203014))) (node (node (lf 10268778629) (lf 132504104607889) (lf 6913040483) (lf 10268778629)) (node (lf 5838675991) (lf 864795044787617948) (lf 9445818464106941382832) (lf 5838675991)) (node (lf 1318945) (lf 181425459019852) (lf 3424537) (lf 1318945)) (node (lf 1044931881714614408) (lf 22817685524) (lf 3375457) (lf 1044931881714614408))) (node (node (lf 774704907479523460) (lf 1387141674136125460) (lf 1612349146651181094) (lf 774704907479523460)) (node (lf 118209782145171) (lf 12819292335) (lf 1859763) (lf 118209782145171)) (node (lf 35736342700049) (lf 15906480269) (lf 3195179) (lf 35736342700049)) (node (lf 11879686309) (lf 999917878962077846) (lf 3309933) (lf 11879686309))))) (node (node (node (node (lf 1204357) (lf 15906218149) (lf 15034163352) (lf 3441009)) (node (lf 113809185431687) (lf 846776247694688404) (lf 1071984270166999238) (lf 113809185431687)) (node (lf 963870386017198214) (lf 1441187619047702560) (lf 1007707) (lf 963870386017198214)) (node (lf 106113677893785) (lf 7449747535) (lf 3211569) (lf 106113677893785))) (node (node (lf 1543577607) (lf 16040452263) (lf 6376054863) (lf 125353990062096)) (node (lf 29138736029715) (lf 100617260679318) (lf 13429734148748914294828) (lf 29138736029715)) (node (lf 972865490711134344) (lf 565253) (lf 17248952513) (lf 972865490711134344)) (node (lf 11611185285) (lf 6510223437) (lf 3506497) (lf 11611185285))) (node (node (lf 1122313) (lf 132504104607919) (lf 141302345490649) (lf 1966192)) (node (lf 86321931657349) (lf 4362575901) (lf 16175194287) (lf 86321931657349)) (node (lf 8117414157133615939724) (lf 127008023044231) (lf 3547567) (lf 8117414157133615939724)) (node (lf 12282290311) (lf 1080987069898653840) (lf 3391829) (lf 12282290311))) (node (node (lf 42333143965709) (lf 3959873587) (lf 1603340847750594596) (lf 42333143965709)) (node (lf 5838659603) (lf 35738356211759) (lf 811091) (lf 5838659603)) (node (lf 2214797329) (lf 7315529805) (lf 3293467) (lf 2214797329)) (node (lf 1433773) (lf 1540282755446358086) (lf 3514795) (lf 1433773)))) (node (node (node (lf 872488965) (lf 1433647) (lf 123709890977949) (lf 3252619)) (node (lf 7674638247921714299016) (lf 9002857884217955877012) (lf 1071983720075411622) (lf 7674638247921714299016)) (node (lf 1261025489527685128) (lf 106115691421873) (lf 25502367852) (lf 1261025489527685128)) (node (lf 123708011454621) (lf 14027448519) (lf 3424565) (lf 123708011454621))) (node (node (lf 4765048839) (lf 35737416622097) (lf 15101321431) (lf 131951865233436)) (node (lf 29139004497941) (lf 16845873339) (lf 130307497500845) (lf 29139004497941)) (node (lf 6107144219) (lf 15302434948) (lf 3162371) (lf 6107144219)) (node (lf 15369281669) (lf 6510223377) (lf 3375433) (lf 15369281669))) (node (node (lf 1677860873) (lf 16174686381) (lf 141302345441441) (lf 1677860873)) (node (lf 702645114753925252) (lf 106115557187765) (lf 1974385) (lf 702645114753925252)) (node (lf 4228079639) (lf 180325276237892) (lf 3211529) (lf 4228079639)) (node (lf 127005875298439) (lf 679955) (lf 3539285) (lf 127005875298439))) (node (node (lf 95117487743109) (lf 12148170899) (lf 9003074085041039229092) (lf 95117487743109)) (node (lf 5838921751) (lf 4228309039) (lf 2007267) (lf 5838921751)) (node (lf 6509830161) (lf 14027432133) (lf 3522847) (lf 6509830161)) (node (lf 1417261) (lf 122610110882003) (lf 3424613) (lf 1417261)))) (node (node (node (lf 2483200005) (lf 4228243495) (lf 121510666272924) (lf 3375485)) (node (lf 1812127763) (lf 1396149973036711958) (lf 16175145189) (lf 1812127763)) (node (lf 119307280507017) (lf 1153027620231151776) (lf 25502253116) (lf 119307280507017)) (node (lf 123708011454609) (lf 16040714439) (lf 3408183) (lf 123708011454609))) (node (node (lf 11208302727) (lf 62126769446929) (lf 1843297) (lf 131954281152576)) (node (lf 3556974613) (lf 1548349) (lf 62129856897103) (lf 3556974613)) (node (lf 119857237680274) (lf 6912925767) (lf 3252619) (lf 119857237680274)) (node (lf 1368103) (lf 123709085573265) (lf 3539273) (lf 1368103))) (node (node (lf 10268778631) (lf 12953460881) (lf 9445746397716005126304) (lf 10268778631)) (node (lf 47830433718291) (lf 106115557138589) (lf 9445818464107210014928) (lf 47830433718291)) (node (lf 10551816850932691550222) (lf 180325276221448) (lf 3522835) (lf 10551816850932691550222)) (node (lf 15637733513) (lf 14430134419) (lf 3490135) (lf 15637733513))) (node (node (lf 95118293049477) (lf 1482805) (lf 9003074085041038983332) (lf 95118293049477)) (node (lf 100615582834823) (lf 12953575607) (lf 2056403) (lf 100615582834823)) (node (lf 53328528777241) (lf 15906480325) (lf 3211559) (lf 53328528777241)) (node (lf 7315267629) (lf 999917878962176198) (lf 3457383) (lf 7315267629)))) (node (node (node (lf 13221601413) (lf 11879702695) (lf 6510338139) (lf 3506557)) (node (lf 10403111059) (lf 100617327796375) (lf 7584194637) (lf 10403111059)) (node (lf 720660063086346376) (lf 1613893) (lf 140754267390142) (lf 720660063086346376)) (node (lf 55528894275589) (lf 1712209) (lf 3375425) (lf 55528894275589))) (node (node (lf 13355835527) (lf 12953460911) (lf 1585320401457250336) (lf 1835104)) (node (lf 3556941829) (lf 35738221977645) (lf 1648378493358686254) (lf 3556941829)) (node (lf 10478020867438799962132) (lf 56630687883271) (lf 3416479) (lf 10478020867438799962132)) (node (lf 1324114368627269638) (lf 132506252353681) (lf 3293515) (lf 1324114368627269638))) (node (node (lf 10268844169) (lf 1466419) (lf 15504023779) (lf 10268844169)) (node (lf 30238247673863) (lf 851282596235411612) (lf 9445818463007429755056) (lf 30238247673863)) (node (lf 2214830105) (lf 1695949) (lf 3473689) (lf 2214830105)) (node (lf 127554490237064) (lf 186922480205844) (lf 3408225) (lf 127554490237064))) (node (node (lf 1171471) (lf 1387137825643986964) (lf 1612345298024710182) (lf 1171471)) (node (lf 118209782145159) (lf 864796144299327662) (lf 1728691) (lf 118209782145159)) (node (lf 53328528744465) (lf 8707854109071898083468) (lf 3244331) (lf 53328528744465)) (node (lf 12685025453) (lf 999917328870719638) (lf 3342701) (lf 12685025453))))) (node (node (node (node (lf 1204359) (lf 12684992653) (lf 6376087635) (lf 3457393)) (node (lf 113261375774854) (lf 1098981675319574692) (lf 1071984270166999206) (lf 113261375774854)) (node (lf 1253401) (lf 11806208975238779502624) (lf 1007675) (lf 1253401)) (node (lf 123705863938201) (lf 7449731143) (lf 3309873) (lf 123705863938201))) (node (node (lf 4764803079) (lf 16040583343) (lf 123710025195735) (lf 1179664)) (node (lf 1677893651) (lf 104465886920854) (lf 132507057823949) (lf 1677893651)) (node (lf 972865490711117960) (lf 6778626117) (lf 17248821441) (lf 972865490711117960)) (node (lf 15369347237) (lf 7583965261) (lf 3522881) (lf 15369347237))) (node (node (lf 1140924423) (lf 132503030849681) (lf 123710025179297) (lf 1140924423)) (node (lf 99516339658901) (lf 4094074925) (lf 16040911055) (lf 99516339658901)) (node (lf 8117414157133615890572) (lf 117661570228358) (lf 3358983) (lf 8117414157133615890572)) (node (lf 15503646887) (lf 1728595) (lf 3424597) (lf 15503646887))) (node (node (lf 42333143932933) (lf 3691405331) (lf 1603336999258325028) (lf 42333143932933)) (node (lf 47832446984211) (lf 4362592311) (lf 811059) (lf 47832446984211)) (node (lf 4362346521) (lf 5436448781) (lf 3391773) (lf 4362346521)) (node (lf 1532077) (lf 1540282755446358038) (lf 3539297) (lf 1532077)))) (node (node (node (lf 1409359877) (lf 3288719399) (lf 123709890863261) (lf 3449251)) (node (lf 7674638256168252850316) (lf 1098981675319459988) (lf 132506789404901) (lf 7674638256168252850316)) (node (lf 1261025489527668744) (lf 141300197728433) (lf 208915397443644) (lf 1261025489527668744)) (node (lf 106113677861009) (lf 16040730831) (lf 3506485) (lf 106113677861009))) (node (node (lf 79187223900077411688054791) (lf 62126769446959) (lf 15101321423) (lf 1277980)) (node (lf 1946361877) (lf 12819325083) (lf 131957301805228) (lf 1946361877)) (node (lf 10404369013426366930962) (lf 1630279) (lf 3187075) (lf 10404369013426366930962)) (node (lf 99517413499013) (lf 7583965201) (lf 3408201) (lf 99517413499013))) (node (node (lf 9739988966106397196292) (lf 106114751766673) (lf 9445746397716005191888) (lf 9739988966106397196292)) (node (lf 1237015) (lf 106115557187741) (lf 1657386792662171728) (lf 1237015)) (node (lf 6375563287) (lf 1477224662940811272) (lf 3178765) (lf 6375563287)) (node (lf 1035927981531652230) (lf 6107619411) (lf 3359063) (lf 1035927981531652230))) (node (node (lf 112709673787525) (lf 12550856883) (lf 8707908163813707907236) (lf 112709673787525)) (node (lf 47832446984199) (lf 106115691405495) (lf 2007251) (lf 47832446984199)) (node (lf 6510092321) (lf 14832771277) (lf 3178789) (lf 6510092321)) (node (lf 3288703013) (lf 122610110881943) (lf 3457381) (lf 3288703013)))) (node (node (node (lf 10000343173) (lf 3154436111) (lf 123160135041180) (lf 3391869)) (node (lf 82814444134824463330082835) (lf 1396146124410372118) (lf 131957033582820) (lf 82814444134824463330082835)) (node (lf 88520954912905) (lf 9445602264933595480224) (lf 17248805055) (lf 88520954912905)) (node (lf 1008894837687255184) (lf 13893165199) (lf 3424567) (lf 1008894837687255184))) (node (node (lf 13355786375) (lf 11215908654132681342992) (lf 193520556818512) (lf 1572928)) (node (lf 29139004465157) (lf 35738222026805) (lf 62129856897071) (lf 29139004465157)) (node (lf 119859250954395) (lf 5839052807) (lf 3293443) (lf 119859250954395)) (node (lf 56628540203047) (lf 132506252353741) (lf 3162443) (lf 56628540203047))) (node (node (lf 84122371432581) (lf 16174817457) (lf 9445746397715736690848) (lf 84122371432581)) (node (lf 1677910023) (lf 106115557073053) (lf 9445818464107210014896) (lf 1677910023)) (node (lf 10551960982613844508686) (lf 647245) (lf 3375385) (lf 10551960982613844508686)) (node (lf 96768164659336) (lf 14698569875) (lf 3539287) (lf 96768164659336))) (node (node (lf 112710479093893) (lf 33538661720085) (lf 1892455) (lf 112710479093893)) (node (lf 118207768879239) (lf 12953575599) (lf 2056371) (lf 118207768879239)) (node (lf 35736342732817) (lf 13758931085) (lf 3309863) (lf 35736342732817)) (node (lf 7315234853) (lf 999917878962176150) (lf 3539303) (lf 7315234853)))) (node (node (node (lf 13221666949) (lf 12819243183) (lf 6510338135) (lf 3539325)) (node (lf 14161207443) (lf 105015642742935) (lf 7584194605) (lf 14161207443)) (node (lf 7969714099905612644488) (lf 630853) (lf 140753462083774) (lf 7969714099905612644488)) (node (lf 1315079681447600132) (lf 6510223439) (lf 3408193) (lf 1315079681447600132))) (node (node (lf 11208417415) (lf 11879702673) (lf 1585320401457250336) (lf 1867876)) (node (lf 86321931657363) (lf 35738221977629) (lf 16175194343) (lf 86321931657363)) (node (lf 10478020867438799912972) (lf 12027736550504854511622) (lf 3449251) (lf 10478020867438799912972)) (node (lf 12282355879) (lf 1080987069898670284) (lf 3342667) (lf 12282355879))) (node (node (lf 684626317392527492) (lf 3691421747) (lf 1876069) (lf 684626317392527492)) (node (lf 47830433718279) (lf 1564735) (lf 1007715) (lf 47830433718279)) (node (lf 2214830097) (lf 1794253) (lf 3490073) (lf 2214830097)) (node (lf 127555161342088) (lf 186922480205844) (lf 3440993) (lf 127555161342088))) (node (node (lf 3154255887) (lf 11363464594523139899412) (lf 1612349146650951718) (lf 3154255887)) (node (lf 819738705199775878) (lf 1581121) (lf 1126034062429536434) (lf 819738705199775878)) (node (lf 53330676293657) (lf 1695823) (lf 3309867) (lf 53330676293657)) (node (lf 11879686285) (lf 123709622509721) (lf 3211631) (lf 11879686285))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x191e0b082e70609 0x177a324c33507c9 0xa3a325c55b0c1e 0xa8a142c28509e2) (w 0x6a4142428f84d2 0xf241f3464d8196 0x143427083d88c9f 0x150430d85c90ca3)) (q (w 0x11a42f685ef0a7e 0x7aa234c49b0646 0x17aa2a0c2f105ee 0x173c1f546538c32) (w 0x195608685570a92 0xfd232bc41f07d5 0x18842e746598866 0x164e31085928cb7))) (q (q (w 0x42c14a865d8aae 0x186430b465f84be 0x11d2331c5dd0cc3 0x682237c46f09da) (w 0x4296852f0ade 0x11d627d84868343 0x1462332c0e10215 0xaac09c466789ea)) (q (w 0x155a0a1c143028e 0x19a61f382ab8cb6 0xf9a335c04d021a 0x97c14a466d89d2) (w 0xf241ed466f81da 0xf2407683e88ce3 0x19d6056827a8ce7 0x11e232bc0db0cad)))) (q (q (q (w 0x18642b3467788b6 0x173c31085c28acf 0x19ee30c859e8cf3 0x114a33ec6210bb5) (w 0x183c2c6467f8a4e 0x14f42ee843c8d03 0x150c2f1843e887b 0x1a1618085a50d07)) (q (w 0x1a1e2fa86090ba5 0x119a2c4c5930b11 0x18642e2468989ca 0x173a346c5dd0d17) (w 0x1774220467d8cfa 0x1a462e2853d0d1f 0x1222349c67d07c9 0x17942f14695838e))) (q (q (w 0x162a34bc5a50bc7 0xc0618086998cf6 0x144221ec43d0b89 0x183c2e3469b8c3a) (w 0x1a7e2c9859c8d3b 0xa4a350c24903d5 0x16f210dc21b042e 0x78c1ad857f0bb2)) (q (w 0x1a960e282a48d47 0xa12353c2570625 0x14ec2c046a98346 0xbd4151458183c6) (w 0x1ab60e282a68d57 0xa22357c2710545 0x7ec0f546b184d2 0x1ad630c858a8d67))))) (q (q (q (q (w 0x172235bc5e50b1d 0xf7435cc5ef0c12 0xa9a35ec4670d77 0xbe40f546bf837e) (w 0x1b0e34883e08d83 0x17c2362c5e50b95 0x13f415246c78c42 0x15fe2bf81e28d93)) (q (w 0xc62365c52909b5 0x31c09346cd84ae 0x81426b46cf830a 0x1b4e34f83048da3) (w 0x186a340c6810c35 0x1a0428846d58c1e 0x1b6624d85148daf 0xc1433dc67b0c2d))) (q (q (w 0x1b7606281268db7 0x177c36fc60f0b61 0x165a370c43f06a6 0x183429945978c1e) (w 0x11c410284ae8dc7 0x1b8c2dd420588d6 0x1442235c35b0002 0x1b9622086e38cc6)) (q (w 0x1b9e2e286190b5d 0x21a374c25f0525 0x14ec29c42238446 0x14ee13680a08a73) (w 0xd6c2a786110b6d 0x1bb627284628dd7 0x14f42e285eb07b2 0x13fa377c5af0bd7)))) (q (q (q (w 0x17942ea46f184de 0x7aa379c5990bab 0x2ec1ed46f584de 0x1be633184408def) (w 0x10ea37dc2ef0629 0x1a3421d46938d26 0x1b6e36d85108dfb 0x1a6613d86990609)) (q (w 0xd8a37fc3ab0881 0x136c26b838d0956 0x1b8e371843a8e03 0x1c0e26d820109a9) (w 0x12c2382c67d0875 0x7aa383c4d50e06 0x19ec28747098a16 0x1c3637982968e17))) (q (q (w 0x135a2b0c5450ac1 0xc8c1f0470f8932 0x1c4e19183d88e23 0xf6a38ac69d0c35) (w 0x172c38bc51109c2 0x163c29f85430c36 0x14cc00045438b1a 0x171c1ed45338a6a)) (q (w 0x9ec30d84e90a7e 0x12c229ac5430a22 0x12c626b84db06e2 0x14fe05a82c10a69) (w 0xa1a2c6c0a307c1 0x15142cd45cb84d2 0x1c660e181ea8b37 0x14322a2c5450b21)))))) (q (q (q (q (q (w 0x6c42e545918932 0x1c762a1827a8e37 0xb0405a871f89c6 0x15f40f1453f8a7e) (w 0x1c8638a83da8afb 0x118a391c4e10a19 0x16ec1ad472589be 0x1c9e16681ea8b77)) (q (w 0x1ca616c82d103d5 0x144233dc67b0a29 0x171430b83d909c2 0x1824303472b8a7a) (w 0x110426985e10c0f 0x1cbe191834c8e5b 0x42a17ec1e705f9 0x18642ac473181b2))) (q (q (w 0x80c14447338b16 0x16ce30485b28e6b 0x36414c47378aba 0x197632e810c8e73) (w 0x239dc68b0ab1 0xfa2296c52f0a5a 0xf2407086650556 0x14be38683e88557)) (q (w 0x1c361ed873b0215 0xfa239ec73b07b5 0xf6c2e185490b9e 0x156e307855a8a93) (w 0xd3a39fc2e70531 0x13a41f4434f863a 0x14f430b850c8e83 0x1d16058810e8e87)))) (q (q (q (w 0x23a369c6d30dd1 0x107c21f474780e2 0x9ec27185108e93 0x14f42c586170e97) (w 0x162e16086d28a7b 0x42c2af86b704f5 0x1ade2ee86fe8c2f 0x1b4e1f5867d087d)) (q (w 0x1d2a3a6c7370219 0xefa3a7c61d0b1e 0x60c045809100e6 0x1a5e34b8440877f) (w 0x16b2369c3ab0da5 0xb9c37447518c42 0xf2434886f68ea7 0xb2405d871c8d23))) (q (q (w 0x1d561d584368e3b 0x14323abc0a307b5 0x8d418347598936 0x1d760b7843a8eb7) (w 0xb6a393c2d30e4d 0x162413d475f8406 0x145438a83d88b13 0x1d8e24d87618646)) (q (w 0x1d9616281730615 0x14422f4c6210bd1 0xb2405d86710e2a 0x136c1b884d68ecf) (w 0x36432e873886e3 0xfa427284788cbb 0xc5412187268e73 0x2bc33847698632))))) (q (q (q (q (w 0xc6c12785408ed7 0xebc1a9476d862a 0x4ac09686a28edf 0x1dce39d81088ee3) (w 0x4023bac45d0911 0x7aa3bbc0050006 0x1b542f647798992 0x3ec1ea83f88dab)) (q (w 0x1df607d80088ef7 0x111e1fe844707f1 0x1dfe327867907b5 0x1e0616782d703d5) (w 0x4223c1c31d08e5 0x1c84288473d8e7a 0xd4c39b81088e43 0x10402182a48e6f))) (q (q (w 0x181630786048f0b 0x15223c3c0350249 0xc622a4c3c9066a 0xbcc3c04789848a) (w 0x1bea3c5c3190636 0x94412281eb0f02 0x1c5428946fb8f16 0x17b23c7c3df0f1b)) (q (w 0x1ae423145ed8c1e 0x1e4e096813c8f23 0xf622fac6090be9 0x18242f747958cf2) (w 0x49400b81208bdf 0xa24154875e8f2f 0x18142d8475f8516 0x181610e83188b63)))) (q (q (q (w 0xa823ccc2ef03d5 0x64142479b85ea 0x17a42e74019802e 0xcd419183e908ce) (w 0x87c35945cf88b6 0x1ace01b84888bd3 0xa1a3cec01b08e1 0xd523cfc4ed09f6)) (q (w 0x13ec14547a1875e 0x14e400047a389da 0x4fc03187708a73 0x1522031c15f027a) (w 0x10b41fd47a581da 0x1ea610084728f4f 0x15a41f2814f0279 0x171c30c860f0ba2))) (q (q (w 0xbec36045698b8a 0x171e36c863e8b8b 0x183e28081b30515 0x171a30cc4b30a35) (w 0x1e541f345c78a02 0xa82360c3c90646 0x116c23d46d9844a 0x1cd639a828a8f2b)) (q (w 0x14823d5c42d07ed 0x16a42d347ad8966 0x134a3d7c3070b4f 0x171414747b1875e) (w 0xcd422d847c8f67 0x1ede17a828e8f6b 0x146a3dcc33506a1 0x1dcc1f047bb8e12))))))) (q (q (q (q (q (q (w 0x41400381028ee7 0x17c43a883508207 0x1c00180cc820b 0x7940f482dc8be3) (w 0x1ef627b851a8ea3 0x1dfa3dfc45d0909 0xcd4321477f8792 0x126c33d83068f83)) (q (w 0x15b62d4856c8f87 0x147c28e84c50e11 0xa5416f851c8f8b 0xc6a3e3c4e30a06) (w 0x11ca3e4c2d304a2 0xec11147cb89e6 0x88e076873e8077 0x229bc5370001))) (q (q (w 0x151c01740018a62 0xbe2a5802e8a63 0x78a04bc555012d 0x15ec0f145478af2) (w 0x152e2db835a83c7 0xd6a2aac5b906b5 0x16fc1ad45798b7a 0xe2e2e0838a86b7)) (q (w 0xe2a298c6210a61 0x18242a9438b8c42 0x157e2f2855e8aa7 0xba2b5c5a90ad5) (w 0x16a404b402f8b52 0x151e3088546812f 0x22a5c6110a95 0x184c0f140018c26)))) (q (q (q (w 0x1556309855483c7 0x15922b8c60d0ae1 0x176429b45658bb2 0x15e62ec85788a6f) (w 0x15ee28a849908e5 0x16a607a80f10011 0x16de17380ed0529 0x11b413584a905b5)) (q (w 0x14043d182850516 0x15222dcc4950356 0x2ec16486f70ad2 0x13522b4c3350792) (w 0xa2226ac4a7076e 0x13dc285873505b6 0x16fe2e282a28b7b 0x170611a849b0f61))) (q (q (w 0x176624984bf09ad 0x16f22f2c25f0b6d 0xecc22745bd89d6 0xbe42f44609885e) (w 0x11d40ef81dd0542 0x18360e384bf0926 0xb9c12f85890cdd 0x12fc0e384868b13)) (q (w 0xc62308c49508ba 0x93c3cc461385ee 0x188618d83150486 0x14323ccc17f0dfd) (w 0x194c330846509be 0x1ec605783e088cb 0x1394142819908cd 0x1f361f083d90146))))) (q (q (q (q (w 0x14d23e7c68b0ca6 0x90c0f545358e3e 0x34c2994243849e 0xe8c1d4835a8e3f) (w 0x1f4620e843a8753 0x1f4e25984190a31 0xa523eac2430c4d 0x1f5e069826784ce)) (q (w 0x1f6605380d10215 0xa523edc43106c5 0x1a2c2c983db09d2 0x36408585590aae) (w 0x16c62d883548fbb 0x4323efc06b0125 0x37438f47e181ae 0x1f8e24d84628e3f))) (q (q (w 0x11923f2c2f50621 0x141c28847e78936 0x1df607e877c8fd3 0x1fae108820f0531) (w 0x128c0f8c1f10a29 0x128419385ea8fdb 0x1fc615c87e88fdf 0x1e52015c02b08f9)) (q (w 0x11e23f9c213041e 0xa401543898712 0x1fd625f84da8057 0x143a3fbc45b08c5) (w 0xb8c18247f98e4a 0xeb41aa47fb8572 0x7c60fa81f08ffb 0x147429084bf0a55)))) (q (q (q (w 0x200625f848a8fff 0x1292401c2e90611 0x14822fdc5790bf6 0x1684182480589e6) (w 0x15043e248078ab6 0x16cc1aa48098a4a 0x15043dd480b8aba 0x1eee2928251048a)) (q (w 0x10e2406c6d508c5 0xe0c21d480f873a 0xc14395859e9023 0x20561ea83fc9027) (w 0x17da40bc4f3090d 0xb1436d45f78b36 0x1c2e38583048db7 0x148232ec2e70cb9))) (q (q (w 0x9140f54819872a 0x13dc145425184a2 0xff427c84889037 0x1f3c15a872a903b) (w 0x17ae24d85ea903f 0xa52410c25b0635 0xc2a411c59d0b26 0x19ee161849f0cf6)) (q (w 0x1c1a412c3d50011 0x131428d47078986 0x1ff602687fc904f 0x118a116c22d1005) (w 0xa52190c3210942 0x1102401c0d905ce 0x6dc14948119022 0xe0423c482985ca)))))) (q (q (q (q (q (w 0x17fc25d4385870a 0x8c6118830a8bff 0xa82415c421087d 0x10c41fa482d837e) (w 0x20c60a8843a905f 0x1cfa419c1f7033d 0xe541a4473f81b2 0xe4c1f98346906b)) (q (w 0xd7c20943f38082 0xeb421f4413882e 0x31c144441782fa 0xe6401c8086887f) (w 0xe6637683de8073 0x16c61d785b10b81 0x1bb626f84e50f1d 0x144c23184e10d75))) (q (q (w 0x3e409046bb8dda 0x1e3e25f87ba8ddb 0x1372359c0350d65 0x196c1f347bb894e) (w 0x13841f348378bb6 0x20de41b843a9073 0xfda349c3350d25 0x1384371483b81f2)) (q (w 0x177434586f70592 0x15c093483d8876 0x3e436483f8907f 0x8d41d8872c9083) (w 0x12d419984788e5b 0x21162a083149087 0xcc09348478f92 0x138441b48498242)))) (q (q (q (w 0x1f4c23c484b8dc6 0x11c23e9c3350c92 0x1be428a484d8f46 0x12a40d8846c8df3) (w 0x214605d877e909f 0x1d22348c1790d21 0x89c36c474982de 0x1b660da87b4844f)) (q (w 0xfaa3d8c3230f61 0x116c3f14853866a 0x2156343847c8fc7 0x1af622d83230d79) (w 0x1ce632d86c70e71 0x183a38dc2d90e35 0x198c28a48578196 0xc2a331c49d0dfe))) (q (q (w 0x216616181f183e2 0x9ea42dc0e107d1 0x16c36e485d84be 0x21860ba844090bf) (w 0xc22431c17f0215 0x131428f486585ce 0x107c0b1883690cf 0x1152435c0ed10d3)) (q (w 0x6ac142486d877a 0x21c625f851890df 0xd4203bc0770285 0x2ec13d4873808a) (w 0xaae05a82aa90eb 0xb04411c8230609 0x21e6259847890ef 0x21ee1fa804107ed))))) (q (q (q (q (w 0xc221a1c34307f5 0x43243ec2e702de 0x13d443d487f809a 0x220e16a886e9103) (w 0x221617381670609 0x30413683d50141 0x10b4227488781e6 0xd0e07b83429113)) (q (w 0x1342445c20b095d 0x12ba446c235075e 0xf4c43d488f8412 0xeec03980929123) (w 0x22560cc846e9127 0x136a44bc1790609 0x107c21d48998986 0x22761a483f49137))) (q (q (w 0xa9244fc3d307ed 0xb0418248a184e2 0x22960e381dc9147 0xbd415348a7835a) (w 0x22ae0e382a49153 0x210601a80371081 0x22b613485010515 0x14040d580c10515)) (q (w 0xf5c09980a0915f 0x12060da848087af 0x1c1a456c1ab1159 0x1c1e291835d0766) (w 0x2092458c66d052d 0x20961fd83f7068a 0xa1e0d5826b050d 0x1bf2350c23d0d41)))) (q (q (q (w 0x6ea37ec6f702c6 0x6ee23c847d0432 0x14e2459c45d0d29 0x20ba45ac0ab017a) (w 0x1004090482f87a6 0x3e41ff83fa916f 0x22ce24888b29173 0xb1c13c81f70a29)) (q (w 0x193a0fbc6610d6a 0x19bc07685990baa 0x5bc1e488369177 0xf242e748bd883e) (w 0x22fe0e382a08b9f 0x42a460c0c90c1d 0xbcc4164807900e 0x231607e86a49187))) (q (q (w 0x1afa463c42d1171 0x210409246bf85e6 0x23261ba832a9083 0x1102465c1930631) (w 0xb3414348cd875a 0x15043c442878a02 0x1e2642387c90e4e 0xd1a366c2f50d99)) (q (w 0x4723e4c487072a 0x226a423c0f500aa 0x9bc150489b82d2 0x23461608514919f) (w 0x115a469c05b024d 0x222a46ac191077a 0x148c304437b86f6 0x1c6e280871a8c13)))))))) (q (q (q (q (q (q (q (w 0x1b6a116c16b0459 0x14943c446db82f2 0x19ee119867a8f13 0xf0e1e2835d0785) (w 0x1f4a1e2c26d115d 0x1f4e2f985d109d6 0x21b213ec19d04f9 0x196c458486d8a46)) (q (w 0x3842a4488b8b26 0x138c2748720915f 0xeac24d86f88e43 0x11e619a84789163) (w 0xffc46a48d788b6 0x7140ee48d5885a 0x11942ee48d980aa 0x11aa232c49b0dfe))) (q (q (w 0x193c1f280d50676 0x237619a83e891b7 0x12f246fc3d307f9 0x32441f48e18432) (w 0x3cc0608120907f 0x239633e83ea91c7 0x193a246c7790919 0xff233ec4370cfa)) (q (w 0x103c22a48e7885a 0x8642684455876e 0x71c3cd420f841e 0x8c60bd823091d3) (w 0x23ae019803707f5 0x36c476c1670219 0x1540e281de91df 0x2fc062800891e3)))) (q (q (q (w 0x14dc2bb81bc91e7 0x23de29b857e91eb 0x191247cc4750549 0x14dc2b948fb8756) (w 0x23fe02e812491fb 0x18bc31586270306 0x240e1d584d09203 0x24482c0550249)) (q (w 0xd32483c85f0b52 0xc5a484c39f0662 0x3ec1fb43178312 0x8240a3490b87aa) (w 0x540d0420b8416 0x22a0d0c27904f6 0x90e02b824300da 0xa9c2df81bf0de9))) (q (q (w 0x1ad405d874a8b7f 0x1714290474b8cc2 0xa5434f8646921b 0xafc43a469f85ce) (w 0x243e18f846a90eb 0x121a488c59b0cdd 0x3e41524913891e 0x245e0b2810e922b)) (q (w 0xd3248cc49f0d45 0x31408e491b866a 0x1e1e01f8786923b 0x247e11582c10605) (w 0x67a364c6c907ed 0xaf42c04015802a 0x13c4150419f856e 0x248e0bf83089243))))) (q (q (q (q (w 0x1a8a492c0430691 0x164c3a94927896e 0xc8c37749298b3a 0x2372377c72f0936) (w 0x17ac2ee472f8cb6 0x15de29b85769257 0xeac191892b086d 0xc8c2f5868e9257)) (q (w 0x24b638a87128d1f 0xd22028c0510249 0xc8c1ee492f807a 0x24ce069810a9263) (w 0x20ce233883308c5 0x16122fcc5470bf1 0x8ec02580490002 0x24de1198302926b))) (q (q (w 0x5fc45149398586 0xb601685389277 0x11a249ec5270a3d 0xef426c493f8332) (w 0x250e26f847a9283 0x16da4a2c05b1239 0x196c20f80ed0cda 0x1a261918688928f)) (q (w 0x14ca466c1811199 0xb1428840bd817a 0x236c19d83889293 0x196c1e485330b76) (w 0x128c28743898d8e 0x236e1e489308a1f 0x134a498c1b50911 0xb0c28744d3846a)))) (q (q (q (w 0xc94198846a8a1f 0xbbc17981ea88d7 0xa924a5c2a305e7 0xe1c267494d84d2) (w 0x12fc3df43818702 0xba42be4387891e 0xcdc23547bf85c6 0x3ac45a446b863e)) (q (w 0xc7c235835b07d2 0x51a4a7c0ab0792 0x3ac1f4495180f2 0x117425f891292a7) (w 0x255617a851c9227 0x99a4a9c33712a5 0x1c9c14240e781ce 0x255e172857e84cf))) (q (q (w 0x25a133c1a904cd 0x1a2c38940978252 0x256e345875692b3 0xc6c4aec2d30a81) (w 0x1c9c422495f8632 0x21164af823d0492 0x21324afc67911b9 0x21360d584950a02)) (q (w 0x15024b0c0450e79 0xc5418d89638492 0x259e023835292cb 0x11ba4a7c94f07b1) (w 0x25a624a81a70952 0xa143d182b50af5 0x16c0f0457b8a02 0x1a8418c496b8656)))))) (q (q (q (q (q (w 0xbbc350496d8a82 0x6ea177c31b062a 0x2a429c402b8056 0x25be27182788377) (w 0x88c073802d07d1 0x108c1ad82e701da 0x7bc181402d884a 0x15fa073c2790342)) (q (w 0x14420d0c2b7057a 0xcdc1f4422392de 0xc0e22d846684f3 0x2112077c0ef04f1) (w 0x211213cc527031a 0x1ca435444678a4e 0x25b2354c2fb0b8a 0x149c4b282cf05ae))) (q (q (w 0xb5e34587d2859f 0x7aa356c0f50d59 0xb3a3e9c241049a 0x6ac2e54845831a) (w 0x68c4a5496d8a02 0xe5428c496f850a 0x16fe2e285be92e3 0x119a4b9c0bf0241)) (q (w 0x32c00449758326 0x25e631489778186 0x224bdc2690d49 0x17402d8625078a) (w 0x98c04b462580aa 0xbd41248318812f 0xb9437442638a4e 0x135a25ec4bd11c2)))) (q (q (q (w 0x135e24984bf049a 0x6f2374c2691155 0xc9448741bd842a 0x29c0598538842b) (w 0x72424881dc91c3 0x1bee29486fa921f 0x1e022bbc0110aed 0x1e2e177878b047a)) (q (w 0x1e3637b82c90f19 0x1a1e46e86870f69 0x18aa3e4c7c90911 0xaca4bec62f015e) (w 0x68c00481eb013a 0x1ac4142864d09d6 0xa840df81c50e52 0x25fe13486a9051e))) (q (q (w 0x18c24c0c7850911 0xdec010498392fe 0x7f42e2498588de 0x171a4c3c2a103ae) (w 0x11ec32285f30cc2 0x148422d85230966 0x71c14f86430a3a 0xa2c1428987036a)) (q (w 0x9a42d4805b0352 0x17ca2e3c8ad0c7e 0x6d43da83230e56 0x171c37482a50c86) (w 0x18fc4be85bd058a 0x22b413482ff0c5e 0x107c31e45c78146 0x260c31884190b8e))))) (q (q (q (q (w 0x22dc31549838146 0x71c34386429313 0x6a41428987036a 0x9a406785a900b6) (w 0x1c4a4c5c8ad0c7e 0x190c28b845b05ae 0x16fc37482a30e6a 0xf2431f897d1316)) (q (w 0xb5e05188ad04d2 0x171a28bc5a90f65 0x25642ee42d785ae 0x18bc31e81790876) (w 0x28c45683c90c7e 0xb5e051897f05ae 0x18c22e3c16f106d 0x99a16bc98305ae))) (q (q (w 0x1edc3cd85a9037e 0x28c4bf863712fa 0x230c393426784d2 0xb5c13386308e6b) (w 0xc8c02685b084cf 0x92c32282d78c4e 0x1c6c0eb863f0fa6 0xcc17c85c50346)) (q (w 0x240e282a50542 0x31c06180cb0c56 0x1eb2065c26912fe 0x1b1c3bf87950832) (w 0x71c14f85c30c86 0x6a44c383db036a 0xf2406785a900b6 0xcec3b848c384d2)))) (q (q (q (w 0x11f428a821306d6 0xc1c09e813f0f2a 0x169c2b586c70c3a 0xf6c2e685c30d8a) (w 0x190c0da82df08b6 0x1ba415282a303da 0xf2415a88c30b7e 0x22b431f816104d2)) (q (w 0x68c0d485168427 0x16f410982848677 0x84e19d862f05fe 0x3042d486a50011) (w 0x84e13482130192 0xdac006833d0711 0x4fc1f485150252 0x15ac32d861d027a))) (q (q (w 0x17342e186c50846 0xf241ed873d0efe 0x18fc321845b001b 0x261a19dc0cf115a) (w 0xa842e281a312c2 0xf24067833b038e 0x3219ec2b504d2 0x1ba4321845b01b6)) (q (w 0x22b431f82b5067a 0x171445f833a867b 0xa140d182c50f66 0x18bc0b98269067a) (w 0x2643bb80cc8677 0x137c34d433d87c6 0xad41ed800d0d8a 0x321c4c0db0792))))))) (q (q (q (q (q (q (w 0x25b431f845b058a 0x1ba432180db0712 0x18ac0b9833b067a 0x99c065862f0426) (w 0x32e0648776801b 0x26400180f50199 0x240e2879a819b 0x1934134897f0186)) (q (w 0x9a44b7421385aa 0x34109863684cf 0xcee13487348427 0x24159809d04cd) (w 0xa840df81c503d6 0x13ac0d181a905e6 0x9a419d86b1050a 0x334065800884cf))) (q (q (w 0x18dc13383e30132 0x3410986370f6e 0x1a2c2ee889a801b 0x3431840cb87b6) (w 0x3362608486801b 0xecc109c40d06c5 0x148c22b845308aa 0xed41dc836284cf)) (q (w 0x75c2d98872867b 0x23740cc81b50ba6 0x190c19a85cf0d0e 0x131412084b10926) (w 0xc8c22f83c90a46 0xe243b186448713 0xf2415a872905b2 0x7441f9848a876b)))) (q (q (q (w 0x124c38484b110e2 0x117c2918389097e 0x33c0cc85cf0c86 0x744234864483a3) (w 0xed414281990346 0x33c1f18103018e 0x4c40f541d1801a 0x13bc0d1853b0712)) (q (w 0xed421f8645050a 0x189c076826d0b62 0x16c02a805d0012 0x31c0c3811d008a) (w 0xe2619182790c6e 0x196c1ee80b30059 0x155c34587ef0b26 0x13433588ef0ab2))) (q (q (w 0x59c07083230792 0x10a42078362805b 0xef41338459085e 0x1d82133c18b0a46) (w 0x19921dac3c9056a 0xf241ee83f38e76 0x28c49f8284887f 0x191424d83b5087e)) (q (w 0x59c016862704ce 0xc8c1c4862b0806 0x74413c863707c6 0x216a016c00d0c66) (w 0x107c2e341d190aa 0x33c45e863c84cf 0x19143f385d08713 0xa143c4864f0332))))) (q (q (q (q (w 0x40c0638185083e 0x33c1c4863705aa 0x99a081c63d07c6 0x5a44c4438981da) (w 0x1dfc41b80a302b6 0x18f408180ed083e 0xf8c31983c9005a 0x5cc1f9402d801a)) (q (w 0x1764321410387b6 0xc1c46e85230456 0x126c2cf85d10c8a 0xc8c3b0881f0932) (w 0x3b417381610792 0x1cf21dac62f058a 0x18ac1f9c627009a 0x64c0ca80ed12fa))) (q (q (w 0xed431b846702b6 0xb400686330792 0xed4435863c876b 0x18cc1e4802d0c5e) (w 0x257c389402d801a 0x5a441b43b58792 0x107c31583c9087f 0xdd4120896a88a7)) (q (w 0x1e8c426872908da 0x6ac28080c7050a 0x70c2464455892a 0x19cc46e832f0c86) (w 0x8fc0eb44698792 0x18fc0d586270c4a 0x122c0b5875a8917 0x166c173829b036a)))) (q (q (q (w 0x11a623485d70b4e 0x196c48787c107d1 0x1d5c00485c300aa 0xf2422a85b90192) (w 0x11a21f4c3c50356 0xb6414587a304ba 0x1404063872905a2 0xbfc1f486450356)) (q (w 0x237222ac2b50c7e 0xc74321872b0ba2 0x82423684730922 0xa2c3d1826b05b6) (w 0xad40d585010792 0x8bc1b5877085b7 0x4fc09e85150466 0x169c2b5861d060e))) (q (q (w 0x1dfc2e686c5084a 0x58416d80a30eae 0xad422a862f05ce 0xfa432286330792) (w 0x190a16dc63f05fe 0x15448783e98a92 0x21bc05180c90012 0x18fc0d583c505b6)) (q (w 0x1cac18e857a85b7 0x201c2cf80a30cc2 0xad41738167110a 0xf16319862b0356) (w 0xa1405181670e19 0xf2416d862b078a 0x18cc076863f0356 0xf1607688bc85b7)))))) (q (q (q (q (q (w 0xb6e016800d05b5 0x18ba22ac0c71105 0x25d431e845510d2 0x13431344558792) (w 0x56c0ca83f288d3 0xf2413c897d08ce 0x114c31e42798c56 0xb431f845504f2)) (q (w 0x18cc07682db0c6e 0x8d43e1400d801a 0x9e60c48310805b 0x1d6216dc92d0a21) (w 0x1b142f7861d0e4a 0xfce389849b0b92 0xa12229c0cf04cd 0x182a22ac0c70e52))) (q (q (w 0x7c46444678b4e 0x11ea00fc47108da 0x246223dc4b7036e 0x34318448b893a) (w 0x13063c883d8801b 0x10fa233c4670611 0x19e4077443f883e 0x1432077c3c90e26)) (q (w 0x130436284df0c3a 0xc9e250832707b2 0x43228bc22f0611 0xcac102453b9016) (w 0x15ee0c6878a840b 0x84a2d8c6c70ced 0x10bc1b14213881e 0x1e7c00f45b98852)))) (q (q (q (w 0xc8c26045bd90de 0x126c1e487608983 0x171e322800d0582 0x15f22e7c1670215) (w 0x148c2e345d9845e 0xb04288460b8c7e 0xf2446e85d10cc2 0x1d40fe81468c4b)) (q (w 0x12cc0da890d03ae 0x140c26f847908fa 0x11242228511066a 0x18bc0c380c5120e) (w 0x1a2c33085f50dee 0x16c0d685d10ba6 0x33c2d480f111ba 0x190c00682c10792))) (q (q (w 0x7544508008888b 0x474423805b0c9f 0x4e41af832a8ccb 0x13c427d814508e6) (w 0xa9410081fd03fe 0x2fc00481c503ae 0x15a20a2c1a703ce 0x3140a241ff82c2)) (q (w 0x1124332811b028b 0x25cc483411b889a 0x7fc317811b030e 0x124432184450b7e) (w 0x16c453411b801a 0x111608d85a9088a 0x16d20a2c1450239 0xa8c1a982df0f5e))))) (q (q (q (q (w 0x9c40b58235075e 0x16c02e80090c4e 0x11240a2444d808a 0x18bc0c3844d024a) (w 0x1126160833503fe 0x22cc452832f0899 0x69c46c84490c86 0xb0408d84450b7e)) (q (w 0x46e2918645001a 0x182c08d853f0c55 0x19b413d411b801a 0x16744a980e6888b) (w 0x16642c986b50baa 0x16dc17380ab0b2a 0x39e12f83c90b12 0x3431982c108be))) (q (q (w 0xd6a08dc60b0236 0x141445a85af1212 0xc8c16d80ef0e56 0x114a077c3c9064e) (w 0x1ed432142db8792 0x1d72193c1b5038e 0x1cac2ee8449883e 0xb0431f84538646)) (q (w 0x15a608d863d001a 0x1cac02285af0f71 0x25a40d3831d03c2 0x18442df8643049a) (w 0xe2431945b5892a 0x15a416d85b50713 0xf24295863d0582 0x46e08d82ff001a)))) (q (q (q (w 0x1cb2295c0a30a69 0x8740e745698302 0x21d434088d08c17 0xfce19183f28c23) (w 0x149c31b46658c7e 0x2292335c11b0c7a 0xeac33e466d8922 0x149432280cf083e)) (q (w 0x19e6335811b0c6e 0x1dfc0ad80a3116d 0xf241f1841f106e 0x18ac33c866b086a) (w 0x251413880088d03 0xbd435586ad030a 0x3b437e86330c5e 0xf243158681083e))) (q (q (w 0x46c31b866b001a 0x2d4065411b8cf2 0x34335811b0792 0x17e62fc84a48237) (w 0x93423f87090c31 0x7840da81bf053e 0x18fc24a81ad03ba 0x23742e985f5076a)) (q (w 0xf243068643066a 0x1d40a1447f819e 0x14642e284290886 0x12cc23c41438a36) (w 0x189428184df0286 0x61c062885f0bea 0x7fc46e862f0ba6 0x18fc0d6866d0c86))))))))) (q (q (q (q (q (q (q (q (w 0x341e4847f0b8e 0x16a402d80f1019e 0x18dc315863d0236 0x66435e863e8287) (w 0x71447881d7092a 0x47405180bf0012 0x7fc3178187128a 0xf2430686430887)) (q (w 0xc9a23fc5bf049a 0xcaa082c323020a 0x12a44b484dd076e 0x75419a81050c7e) (w 0x9c445582a50c86 0x11402d80550012 0x4162df824d08fe 0x75c27884fb0f51))) (q (q (w 0x2419581c5054a 0x4740a280bf081e 0x7fc3178187128a 0x5160d3866d0c86) (w 0x9c419a88ab0c85 0x16c02a8009089a 0x171c31f814503ab 0x19142df800d0582)) (q (w 0x18f431b800d020a 0x41631581430236 0x108c34585d5129d 0x22ec2ca8599084a) (w 0xf242c482e70cde 0x18dc00681438582 0x18fa082c1050c66 0x39a0a2c4530b6a)))) (q (q (q (w 0x514319853501de 0x39e16d800d0582 0xc94077c5330f7d 0x1cac34280e501d6) (w 0x11042ee841f04ce 0x24040f68181046a 0x10d420083c90b7e 0xe2432283ab07c6)) (q (w 0x39c32283ab0d22 0x3416083c905b6 0x18dc29f8637020a 0x135c1f440e5801a) (w 0x18bc10480ed0176 0x1b3416785410c66 0x18ac0c9831b0632 0xeb421e40e784ae))) (q (q (w 0x63c31786270dee 0x18ba082c15b030a 0x18cc3c080ed10a2 0xc6c18c86cd05ee) (w 0x39c31e841f020a 0x39e12b862b0792 0x146c474842f0995 0xb74384826f12aa)) (q (w 0xbbc3a882f504c6 0x14720a2c2750af6 0x98e124830d0e12 0x11402e87a10c4d) (w 0xb7c14d81b503ae 0x108c23582630632 0x19cc04b877f0832 0x16cc13f819901da))))) (q (q (q (q (w 0x17242cd85450cb6 0x2ec37b85cd0b86 0x25943178751056a 0x514319825f059e) (w 0x18ac13a83c90326 0x46c07280e70c8a 0x1e2c3174097801a 0xf2420f86fd020a)) (q (w 0x1a3421b41058c56 0x3b433e414587b6 0xeac0828633083e 0x39c32280970c7a) (w 0x25e006811b01ca 0x39e317815d0e19 0x2442065c0cb0c79 0x1dfc38685cd0296))) (q (q (w 0x36c05a83c907b6 0xf2442280e6820b 0x25c07280db016a 0x25c05a80cb001a) (w 0xfca006c00d0792 0x3b41da40978792 0x19cc37985b68197 0x39e3c0896481cb)) (q (w 0x46e0c287810635 0xc62073c18501cd 0x39e07382f7047a 0x39a0a5c0db0a91) (w 0x8d418440e7830a 0x8cc18542638302 0xb3e170895684cf 0x42a16dc5db0e91)))) (q (q (q (w 0x36c2e742ef8aae 0xc9e04c82a4861b 0x121a1c4c225054d 0x19403143e98992) (w 0x6ac2de4063827e 0x7ac38c83e880cb 0x100612f887487d3 0x249a211c22f0341)) (q (w 0x10c446f443d896a 0x114e13488c0889b 0x1bea235c52311a9 0x1404032447f831a) (w 0x90e0c7824280cb 0x10fa26bc2c90e95 0xcac237443f81b6 0x14d60b3862a8a37))) (q (q (w 0x42a23ec5f708f9 0x139c297457b82e6 0x98a0e8c0e103a2 0x6060c083b10d2e) (w 0x8bc2c044e78c4e 0x1c041f445898466 0x19a408543e98fa6 0x42a06ac3d101aa)) (q (w 0x108c18445b58c96 0x87c0f54423860a 0xc361868636843f 0xaf414081ef0615) (w 0x12419b865483df 0x5ec43f40df81be 0xa061d7896682f7 0x217219bc3cf07cd)))))) (q (q (q (q (q (w 0x11121e7c10b0e66 0x15642ab86b50cb6 0x164c4a344458216 0xbf60f282fc8b6f) (w 0xd4a177c88b05dd 0x139423e45bd8e9a 0x744274852f052e 0x11f6214887083a3)) (q (w 0x23da297c0e1079d 0x3840e845c784ca 0x173e1d2844083a3 0xb3a123c24703d5) (w 0x8ce18583050466 0x1ed42aa82190bfd 0x154004421991ae 0x8ec2a385828bab))) (q (q (w 0x132e1ca84ca8bff 0x10422f5c3230bd5 0x13bc1fa44118816 0xc4c15982508c1b) (w 0xdae1b5806884a3 0x144a1b4c3690949 0x88430244a58e1e 0x181643d83488a27)) (q (w 0x1fda30cc6530fed 0xe5426c46258646 0x43c00883e0872b 0x1a2c2f385610166) (w 0xd0424240118bba 0x3c0854341898e 0x1fc42be44c7821a 0x10c48944d990b2)))) (q (q (q (w 0x13f41fa4669870e 0x141c282848a8cd7 0x19be19a86d28cdb 0xc8446e84070431) (w 0xe0c329865b0d8e 0x4342de85590aae 0x86619a845b0caa 0xc560c687810629)) (q (w 0x1752080c0990201 0xa1c24b432180b6 0x75c0ee82570d42 0x101e1ff8456850f) (w 0xe1424bc3330699 0x2ae05580bc870b 0x130c05ec34907f9 0x16f628e851f09ea))) (q (q (w 0x10da33cc38d0691 0x10b420344378842 0x119c48144078a4e 0x78c2c2823688cf) (w 0xc7c24e865083c7 0x186c2f68624846f 0x8cc16182ce8b0b 0xb3e12f88768467)) (q (w 0x171a1a5c34b08c5 0x131c3eb82950092 0x118e2ad8597021a 0x14da263c8430d45) (w 0x1bba2cbc0a70166 0x7ec3d445c78756 0x18960c9867e83f7 0x142428583e90909))))) (q (q (q (q (w 0x21c425f849309e6 0x1b9c48d43e98a46 0x19fe0e281d68cfb 0x130627084df0981) (w 0x3d44bd46818a1a 0x605280008d0b 0x150e2a1872104fd 0x88e35a86610445)) (q (w 0x1a2c329868907b1 0x24c1c8808a8d0f 0x1a3617688f48d13 0x1f82348c6f51295) (w 0xa408646978092 0x2740a040298092 0x102c09c469b8132 0xb2c24f85148273))) (q (q (w 0x102e29187f48597 0x1de1af840f00ed 0x208a114c229010d 0x20821afc70b09c6) (w 0xd2c33b41898312 0x185430d86c70bda 0x12c1aa434b88b6 0x10fe1e4843e8c2b)) (q (w 0x46a33bc5030dc5 0x1a0208dc1850c26 0x139440645858b0a 0x9ce13980a08c27) (w 0xd222dac5b50881 0x8a2350c82f1122 0x12429942298736 0x19a41a3439b8096)))) (q (q (q (w 0x14944384669870e 0xce419982148d4b 0xe3433386588d5b 0xa741fe438f871e) (w 0x96c18b429d89fa 0xf6618f83d8862f 0xd341aa8027067d 0x9c407d82a4804f)) (q (w 0x96c2948940867f 0xcbc20c86e086ab 0x180a32cc3f907ee 0x17062e0849b0c32) (w 0x96e0c7825b0125 0x11420bec17d10fd 0x19843fc44518316 0x31403b46198ca6))) (q (q (w 0xcaa03bc187000a 0xe6200ec01d06ee 0x194c34583230936 0x60588000818b) (w 0x87e15481fd043d 0xfac1f284e50055 0x2062015c6c70cb6 0x3ba1a3c3470726)) (q (w 0x14ca077c0d101ae 0x1ac21bbc0d101ae 0x27c14743998552 0x26e280809b0732) (w 0xac43588099051d 0x117404d84ff055a 0x172a04cc50104d2 0x7ac0d8846d0412))))))) (q (q (q (q (q (q (w 0x264280845d0396 0x26c13483268137 0x11b4104828c813f 0x7aa0e5c5010362) (w 0x121c04f81cb044e 0x9a422e80990136 0x6cc00f860e8133 0x7344c0409b8a02)) (q (w 0x264004826908ba 0x266134845d0136 0x11ca04dc501109d 0x27e28081b30652) (w 0x1c8204cc4910131 0x233a0e5c71d0176 0x1c7431741cd8b8a 0xab613785e8844f))) (q (q (w 0x145410883650d45 0x21643f8830b060a 0xac60c5886c8423 0xa5a193c5cf0d45) (w 0x14820dec295037a 0xca628184df10f2 0x90a0fcc1f906d5 0x64c203424383ce)) (q (w 0xdae219838e86cb 0x72a1c7c0f51081 0xc8c34341cb8592 0xbbe07082ee8733) (w 0x2252031c15f00c5 0xc7446882230932 0x11f20afc2c10cc2 0xf5a1f2c5230a12)))) (q (q (q (w 0x17143e243d784e2 0x8c61618230880f 0x13cc384821d090d 0x11ce2828510843b) (w 0x43c08680dd11c1 0x14e4470893281bb 0x37606e804b0092 0x2f223ec4ab06f9)) (q (w 0x19d205ec00701f6 0x32414240fb8592 0x172e216887a8957 0x1a622f4c6050c19) (w 0x14943fa460584be 0x19d6275881a8ca7 0xf6c1e583cd0429 0xf543d5421587c2))) (q (q (w 0x1102343c3ff01e6 0xec61d886b182da 0x11e624e843d08f1 0x208a35ac17f0881) (w 0xa52132c2b904ca 0x1af62c9865b0e82 0x17a2123c253048d 0x165c2bf425389de)) (q (w 0x136411985168b2f 0x29c024839b0a6e 0x15843308863021a 0x1bfc2f385dd0b4e) (w 0x1064197860c8467 0x112226cc92b0b8e 0x173a224c41f11ca 0xb9449145178bba))))) (q (q (q (q (w 0x8cc38f857d045e 0x179c2d3867b0022 0x1bfc2ee86610fe2 0x1fbc28b401182fe) (w 0x7ac38486f08467 0xff424185208a2f 0x43406b88e08907 0xd6c2dd839b021e)) (q (w 0x1f442e788110fb2 0x112619784488bd3 0x17a2366c0db07d5 0x149407345e982d2) (w 0x1b4e2f185e881cf 0x2052131c2e704c5 0xd40e746e7865e 0x13440fa81e28dd3))) (q (q (w 0xe5c49741e3899e 0xe5e3c4863083eb 0x9ea267c7270c61 0x2ec12f82bf0602) (w 0x1174247809a84f7 0x1346284851c8603 0x1b92377c4330fb5 0x1a2c16486f709c2)) (q (w 0x73a378c4410bba 0x10c444f42218442 0x1b5e16486d68de7 0x101a37ac8490011) (w 0xcc15346fb885a 0x6bc25546fd806a 0x9161228312835f 0x1a02189c0b50ce1)))) (q (q (q (w 0xf1c1fa470b8e2a 0x24ac1f9832f0832 0xee422c45c78b8e 0x17bc30e87f888b3) (w 0xc8c46d85c90d8a 0xb0c2c0470f8936 0x126c38587b08b03 0xfcc19186128e17)) (q (w 0x502309c49b0d02 0x1b4425841398272 0x50620881408963 0x7c219bc41b066d) (w 0x15642af86610b4a 0xb8413241f18586 0xeac2db82da8823 0x126c260878c85b7))) (q (q (w 0x13061d686f08837 0x18622dbc0f70011 0x209230cc49b0646 0x3cc41246d18b6e) (w 0x1f3431846d18da2 0x238c00c86f48e33 0x61436780c705aa 0x1db44ae87688033)) (q (w 0x11660c584588d9f 0xd321dcc3b908a1 0x180c2d783a10702 0xe061e583f2869b) (w 0x1f72228c0d911d9 0x1ccc13e460385ce 0x9f6058804b0e8a 0x1cc237ac2b70d31)))))) (q (q (q (q (q (w 0x3ee07d858f0abe 0x1c7608680a50735 0x43238fc2e7059d 0x25c412947218736) (w 0x94e21684eb0c1a 0x135e26b859f0c8d 0x113c22b81870829 0x11621aec36106ba)) (q (w 0xb54318444f881e 0x1166367863085ab 0x57405682c9079d 0x1b3e05187dc8c1b) (w 0x1c9627288430429 0x1ac2393c1630dfd 0xccc1c546b1875a 0x1aae13886aa8e5b))) (q (q (w 0x165e0db81b90b2d 0x19e2050c4f10141 0x1c43a3808b006e 0x11cc10841f583ea) (w 0xae19a802a8423 0x1cc6330868b0e2d 0xb9c3ee85970e7d 0x1cd61cd87448e67)) (q (w 0x18c2063c0c70c61 0x164c399428f851e 0xb9c132855703e2 0x2164399473b81b2) (w 0x17742d3859b0cc2 0x99439d85e90bce 0x1a82132c2e701b2 0x18c21b0c3610862)))) (q (q (q (w 0x13ac3e5426d84da 0x19624880648d43 0xdae1b2852706d5 0x187e2e6861f0e2d) (w 0x169c182814d0af5 0x5cc2b5813d0ac2 0x15ac09f414d858a 0xb64318457b8c3e)) (q (w 0x68e0d1863085b3 0x18c2145c28b0c61 0xb3431842898512 0xb4e1698630859b) (w 0x18c2146c28d0c61 0x19343184285850a 0x30e06186308c9b 0x18c2060c0c10c61))) (q (q (w 0x140431840c98192 0x6a60d486308a03 0xb72134c2690c61 0xa0c31842dd84ea) (w 0x9ae13586308507 0x18c2168c2d10c61 0x6c431841ab8356 0x6ce0d986308363)) (q (w 0x18c238bc7290c61 0x183c31847298ebe 0x1cce3cf86308c1f 0x18c213ac2750ea1) (w 0x1c6c318473b8f9e 0x1d0643786308e37 0x18c23a2c8870c61 0x22b4318474790ae))))) (q (q (q (q (w 0x1d3647186308e97 0x18c23a8c83f0c61 0x2534318445388a6 0xcee19d86308ebf) (w 0x18c23b0c9790c61 0x1aa4318476392da 0x115622a86308d53 0x18c2143c2870c61)) (q (w 0x27c31846858d0a 0x26e04d8630813f 0x18c23b4c9770c61 0x19d431840998132) (w 0x12ae25586308ceb 0x18c20d7c1af0c61 0x6431843018602 0x1dde40f86308033))) (q (q (w 0xd82032c0650c61 0x3b438f463187fe 0x13741b6846e8e3f 0x13f4144436d894e) (w 0x142c13584fe8eff 0x9ac168828c89ff 0x15bc094852c85a3 0x160615c85808a17)) (q (w 0xac6214840d0561 0x10363fb86d50d75 0x1462214c18f072d 0x1d4228cc5090862) (w 0x23cc08e46bb8322 0x3e435580088dab 0x1e260e288a88ea3 0x51a3a8c0f90ea2)))) (q (q (q (w 0x1afc34841398272 0x149447d86f08d23 0x58c0fe82f50632 0x1f9426087d483fb) (w 0x58c34881e703fa 0xffc31e89450c5e 0x7f63a880f90f2e 0x614317815b0de1)) (q (w 0x18f40c78627075a 0x18cc31c81fd0326 0xdbc31241fd801a 0x9121b7c42d06ca) (w 0x10742bc42458a4a 0x1306220843b074a 0x16122bcc9290c8d 0x17bc18145858936))) (q (q (w 0xb040af872a8607 0x1896136828882bf 0x14f2093c0c7024d 0x149441346918592) (w 0x1d4620f86388d7f 0x115a3c5c88f0509 0xa323c6c5b90a4e 0xffc41d47918362)) (q (w 0x83e10789428f2b 0x8520a6c14d0c3d 0xdcc0a0479f8046 0x8520a0c413003a) (w 0xb0410843738156 0x163414642118706 0x1cac2308222851b 0x88e33082c111a2)))))))) (q (q (q (q (q (q (q (w 0x2be1e480af0205 0x13a427086d710e9 0x40e3a786c507be 0xd8a230c8530c71) (w 0x6a41424427884e 0xc8c18185c88b1b 0x1aa415043038e22 0x204426046d784d2)) (q (w 0xfa621683e88983 0x19420a0c141028d 0x234a0a3c68b0cc2 0x134a328c3ff0326) (w 0x2ec08144d3875e 0x1d3e11281d68207 0x18e406486510c79 0x64c3a680088ca3))) (q (q (w 0x18e4328863d07fe 0x13b427d82888ca3 0x64c1ff890489db 0x18e432880f70c7a) (w 0x1dfe277877e8ca3 0x9b6060826d0515 0x12aa0d7c2d3035d 0x30431241b38366)) (q (w 0x16de07985b68c4b 0x17b634e85ed0e31 0x1b92159c26b0565 0x1b1c421469d82c6) (w 0x1be426f85db0cda 0x58c336c6e50882 0xad429084c90c86 0x1c6632283ab041a)))) (q (q (q (w 0xeac38c85030d39 0x133c15a88090c8a 0xb5431782d30a82 0x58c20c86768a07) (w 0xc9405485328cef 0x127c39581450afa 0x1be42ee84e10a0e 0x19141d587550dc6)) (q (w 0x83401186770d7e 0x27a054c1630832 0x18fc24c860f09f6 0x27e1d5892b0df2) (w 0x191435f81a90ce9 0x2a400480c9013e 0x1bbc09b81630e8a 0x150428184190862))) (q (q (w 0xb4c16684cf0c5e 0x18e432882b505aa 0x4dc17886a6813f 0x7aa054c5250e8a) (w 0x6c427f8541048a 0x17741cc863f0a02 0x56c20c83ed0872 0xa140cc83ad09da)) (q (w 0xe5c08c84290c4e 0x4dc0d18808826f 0x4661cb8119050a 0x17b430d849b0d01) (w 0x4de322863f0646 0x18bc05181630d85 0x1c8c3ab4145818e 0x1912166c68b0cc2))))) (q (q (q (q (w 0x190a169c62f0e4e 0x854272884300ca 0x176c34586c70eae 0x28c06382d30bba) (w 0x140431280090046 0x4dc3a086450366 0x27c32886390232 0x1ccc3c1814480cb)) (q (w 0x18fc0d884ad050a 0x46632283ab0b8e 0x4641b141378dde 0x18940d780090686) (w 0x6bc2db86f3026e 0x27c328863900ca 0x1460c780508233 0x19141d581450e81))) (q (q (w 0x11427e8658826f 0x126416681230512 0x1ec09b831d06fa 0x18fc2ee80510786) (w 0x3dc1d585c705a6 0x10d432284130006 0x18bc0b186ef0232 0x194404f80650032)) (q (w 0x3242c640518c72 0x1894028800900f7 0x256c2ee4051813e 0xf1c16981230233) (w 0x14400483f711d6 0x1ec2db80190c4a 0x18e4328809f00ca 0x140426c863e80a3)))) (q (q (q (w 0x1944032864500a2 0x1bcc05440518c72 0x163400c85b70012 0x32406080088153) (w 0x46421c40a98152 0xfec1fc8419078e 0x91438482508233 0xc0c31f81b10a82)) (q (w 0xeb408c83450c86 0x56c29281990506 0x1bcc09a84290c4e 0x2a4003801901ee) (w 0x28c328809f00ca 0x1e31c8051072e 0x4641a28043050d 0x45c00380f7075a))) (q (q (w 0x2a4214862702b6 0xe5c328809f00ca 0xfe2003c63900a2 0x6609180370efe) (w 0x14405480f7000e 0x1e31c809f00ca 0x6631c80f70031 0x6643ae83990bb9)) (q (w 0x1463a082850c7e 0xe62032c6370832 0x1d04142863f0332 0x14431b409f8bba) (w 0x2334007804e80a3 0x1774181854d06a2 0xe6432185550b5e 0xcbc1a282330646)))))) (q (q (q (q (q (w 0x13bc28083fd0c7e 0x2e40dd400f8046 0x23416280610af6 0x189c0c182470c5e) (w 0x1104466835b073a 0xf408e809f0b9e 0x13f413583fd006e 0xa140cc800f0512)) (q (w 0x107407b8023020e 0x18dc0b780510842 0x641ff863d00ca 0x1102007c0070c72) (w 0x5bc32283ab013e 0xffc007863d0c6e 0x3e00386390032 0x6627584f70511))) (q (q (w 0x1a4a003c00d000d 0x10941f3400d883e 0x24c1c880868047 0x63c0f2824f0486) (w 0xe3426d403780ae 0xe1c25f86690f1e 0x1a9201ec48f0a4a 0x13e219834109e6)) (q (w 0x1c5a028c3ff06d5 0x15e13482a1037e 0xb64038869b0271 0x274159406183ce) (w 0x193400c81eb0012 0xa3c02b81bf00c2 0x18a43b086a90dae 0x92c0d1867e8033)))) (q (q (q (w 0x71402982a10b8a 0x5840b586230032 0x18ba00cc15b04d2 0x4744c3829f00ae) (w 0x3240d4805b0956 0x18ba029c15b04d2 0x3c4060828f0d52 0x58434280530012)) (q (w 0x11f200cc1670032 0x2312029c079076e 0x5cc315405784d2 0xea441540618c5e) (w 0x5bc15e819f0d46 0x1e6291888880cb 0xdba04ec40f0771 0xbdc122409f87fe))) (q (q (w 0x2e61ea80bc8153 0x219205ec5230df5 0xc01b40f782ce 0x45e2a084d0806f) (w 0x11c2081c2c90205 0xa8208cc5010356 0x71c15341238f7a 0x16c19f8008826b)) (q (w 0x4e6162814c826f 0x516317897d0f25 0x53602d80550c9d 0x1b320b9c3230819) (w 0x109a0cfc639066a 0x125426e41af8856 0x1dba0d8c2570a52 0x6c20d9c62708d2))))) (q (q (q (q (w 0xa820d8c3b7094e 0xc404741bb838a 0x2fc00440318126 0x24e3768797071e) (w 0xa9a0d2c1a503ad 0x24da07ec1c501fa 0xbd418c41e7857a 0x4c60988272842b)) (q (w 0x232119c2e70c09 0x3d43c442438776 0x77c13787d281eb 0xe4c4924245922a) (w 0x4de0e38136848f 0x93e0f0860b03b9 0xa9c15282ad03bd 0x9be12681e084a3))) (q (q (w 0x9ce0e3849303bd 0x69201bc06d006d 0x145c004824900b6 0x13c427d84fd04e2) (w 0x1b647480f5038e 0x13dc27d83470919 0x3d40e381e503d2 0x1b617a806d11d2)) (q (w 0x7720d2c0f10d55 0x87c0ec41e984a2 0xe341ca42518542 0xa1e17a86a68507) (w 0x3f2144c4c50a31 0x68c0f040fd85ea 0x7060e0803503d6 0x48a156c1a303b1)))) (q (q (q (w 0x2a2091c4c5037e 0x91c48540a984ea 0x70c06642478ef6 0x93426e40cd8926) (w 0x7e2159c4950952 0x4fc09680130dd6 0xecc1ae413f827a 0x10b42e5889c859b)) (q (w 0xbc624784d485a7 0x12fc20587030439 0xf0401b8116843b 0xd9404f86d106c6) (w 0xde216805107fe 0xc6a08bc19508b1 0x18c41b141938326 0x762028c09f00a2))) (q (q (w 0xecc1b1409f8382 0x95c32983710383 0xbde25f83e50926 0x22a18dc05b0011) (w 0xc82045c6890076 0x14dc211434784e2 0x16241ad435181de 0xd9625a872c86bb)) (q (w 0x13d4440883507e9 0x5021b5c51d0a3e 0x1cac1f082b50146 0xdbe345831d003a) (w 0x90404f831b03c1 0x1254063845505a2 0x27e0d5850104da 0x17e218dc39f086d))))))) (q (q (q (q (q (q (w 0x2141b1431f863e 0xcf4018809100e6 0x216421848a80e7 0xb3427e87850691) (w 0x2262048c7951172 0x6ac1b683630766 0x247219ec523092a 0x69407c80090642)) (q (w 0x15f21a4c18501fa 0x48c3c0437d86e6 0x146a091c2f5050e 0x1c243d643878952) (w 0x8ac124823d1206 0x61436e42498622 0xe361d1882a8623 0x5640aa841d025d))) (q (q (w 0x9be0d1826e82ab 0x11b418e84fb0519 0x49a146c50108de 0x87c0eb4127830e) (w 0x93a1c8c29f071f 0x9e2021c1dd0086 0xcec3b1427984aa 0xc6411e83148727)) (q (w 0xd14114423d831a 0xee01d84870912 0x1f24359804103d1 0x71c22e84910eea) (w 0xffc07c86c8862b 0xc843e98272872b 0x23e415080f105f2 0x12fc24981c708ea)))) (q (q (q (w 0x23a427d869484e7 0xea402087c88753 0x13ec0e382f5054e 0x13c1b1404191d2) (w 0x13e25f85250a32 0xde29382f7006d 0x11c400f83750f15 0x12440d5850108da)) (q (w 0x9ac14543a988ba 0x1404066801f03d6 0x124c22e83010356 0x126418e81468603) (w 0x466280846d0232 0x124c12081c303bd 0x90613488e8828f 0x12fc2498371009d))) (q (q (w 0xe52027c2570a4a 0x1aec3684371885a 0x1f4c156439587fe 0x71c15082f90b8a) (w 0x2432156c49304d2 0x7960f282fb0712 0xa8c29084cb0539 0x79627b81e5054e)) (q (w 0x1e4201dc03b077d 0x7a14ec50105b2 0x3e414742d98e66 0x1cac1b48514851f) (w 0x1fc418f42f98cc2 0xb0433088d10e56 0xda615d87e8863f 0x148c1f282f106c5))))) (q (q (q (q (w 0x13449a42f1897e 0xd4606883508713 0x1c220f2c1e50545 0x12fc3ff8805019a) (w 0x85629282148773 0x221e0c0590119 0x20021e1c77d0d5e 0x12543dd43ed838e)) (q (w 0x55c04a812e87eb 0xc8204ac07d02b2 0x124c0e38245067e 0x55e07c811c825f) (w 0x1bd20acc1ad08dd 0x156c369424584c2 0x252130c5a10b4a 0x179c2b283bf0ada))) (q (q (w 0x15fc1bf842100ba 0x8bc1ae862700ca 0x4ec21a822b046a 0x12f2032c2bd02de) (w 0x178c260838d0c02 0x16742d2843d0b26 0xaf4032887d08ce 0x5bc12f82450d32)) (q (w 0x169c2a281ee80cb 0x7be38e8806812b 0x7bc068873506ed 0x156c2f188110b76) (w 0xb0449d85a10b4a 0x1ac00440d182fe 0x1ce0c5868900e6 0x23fa049c0f90125)))) (q (q (q (w 0xf941b041ef8322 0x1e430483b706c6 0x3f417a83c280f3 0x9161928614846b) (w 0x1ada15ec05b0b6d 0x18f40ba86450d22 0xc96315862f015a 0x210c21e820f0d45)) (q (w 0x141c24f86c70c0e 0x176c2f084df0a0a 0x1bfc33186e50df2 0x85c0aa420f8756) (w 0x158c2be82ed0532 0x7dc08683690736 0x166c2b0856d0cc2 0x16d42f385dd014a))) (q (q (w 0x36412f83ab0dfe 0x5a4315813b0c8a 0x4ee31e83250c56 0x6cc1e683cb0d59) (w 0x1a2c36f827907b6 0x83c2ee85df056a 0x190c1d586ff0d86 0x5a432280b505ea)) (q (w 0x119413b85b482ab 0x83e31f83ab1162 0x12440d6879d03b9 0xa9c27d80cf041e) (w 0x8d417a88e91242 0x5540e381690c8a 0x18ac192813b0c66 0xfd431f413b8c7a)))))) (q (q (q (q (q (w 0x2b40ba80fa82ab 0xf0207dc25f0c5e 0x10cc00483bb010e 0x16f413882070dde) (w 0x232043c2a30b7e 0x1bbc01c83bb00de 0x8a412183628073 0x147c28482070986)) (q (w 0x16401c89551012 0x2a40cb80870efa 0x85414380fd05ea 0x3ec31982570a4a) (w 0x13c09d862b0c7a 0x54c21c40398276 0x5a423483ad0112 0x151c2c182390c4e))) (q (q (w 0xbb42a985e7062e 0xb1c2ae856105be 0x42c32f82b50576 0x5a426682ff079e) (w 0x18ac05a852501b2 0x16601c813b0c7a 0x16431985250245 0xd4201cc13b0072)) (q (w 0x25408780250096 0x169c2b0817f0b6a 0x19141d587990bce 0x99a012c63d0c6e) (w 0x108c17487bf0342 0x29434b85370a66 0x15840bf80250162 0x19143cc85e70b4e)))) (q (q (q (w 0x18ac01c863d0c6e 0x10ec1088440804b 0x158433085a50bce 0x24ea02cc5590abe) (w 0x42c2cf85dd1062 0x5fc02c82c10a7a 0x16ec0a8872080df 0x173c18d87d101a2)) (q (w 0x21e0bf80590876 0xba41c480ef0219 0x198449d830b10b2 0x21c2f385dd0b4e) (w 0x16403780b1014a 0x18f431b817f0582 0x18ac01c8025099a 0xe60e5862e804b))) (q (q (w 0x1663138469122d 0x9431b88450071 0xe639283da804b 0xd52037c25f044d) (w 0x824018808f0452 0x188418c82f3040e 0xc629483bd032a 0x96315853f0049)) (q (w 0x94043c29103f9 0xeac0b186f08113 0x236322863d0c5e 0x75a047c0510049) (w 0xdc012409584aa 0x135a01bc637011e 0x18bc0468037057e 0x18c25b888c811f))))) (q (q (q (q (w 0x167c2d185670c0e 0xb7c1bf80bb0eb6 0x231c1b881e5124a 0x5dc32182bf085a) (w 0x3e40f78627006e 0x18cc322802507fe 0x18e317808d011e 0x126431f849102b1)) (q (w 0x40c308831d0646 0x941ff842d0da2 0xde01b863304be 0x18c01b81c706e1) (w 0xde317808d004a 0x7640f08055039d 0x178c40783f480c7 0x20242c784190dde))) (q (q (w 0x18c0cc81a704fe 0x18cc12f8025092a 0xba046c2570a4a 0x6dc0748339008e) (w 0x1dc409f853900fe 0xe14096812906b6 0x1b1c2d984a1027a 0x170c2e4840d0ad6)) (q (w 0xc8c0ce819b0b9a 0x18fc181845b0e22 0x58c05482c9011a 0x18dc01b86330c86) (w 0xbe31e862f0176 0xbc31b804f006d 0x9402886370112 0xdc31b804f0c6e)))) (q (q (q (w 0x141c0fb88f6805f 0x38c0db859f016e 0x191c11986db01d2 0xafc173869f0af2) (w 0xbc317817904be 0x8ac1918154808f 0xedc1e3827b07be 0x105416982df02ee)) (q (w 0x1e4166836b0c4e 0x10b4291846b0c62 0x2ec200858f0d8a 0xffc01780370c5e) (w 0x9432180470c7a 0x1461cf8496808f 0x4f42a784090a95 0xeb4009856b00d2))) (q (q (w 0x20f430f83a5073e 0x7b4378857b0a86 0x2ec0bc82bf0b7e 0x11c31980f90c7a) (w 0x4e012862f005e 0xdc21685230121 0x4c1ff80470c66 0x4bc319402f804a)) (q (w 0x4c01b802500de 0x4c1f4802e8027 0x6dc1be4013806e 0xa54149836901d2) (w 0x166c345866103ee 0xbe12f85e70bba 0xde051879f11e5 0x1742ca811d0d16)))))))))) (q (q (q (q (q (w 0xec40a48627052a 0xeac01787550882 0x2040f1402f84be 0xd9430383690436) (w 0x176c2f0859b0cc2 0x108418d85e70bba 0x11e12f83ab096a 0x15f41b983390501)) (q (w 0x177c34581f70dbe 0x14aa034c3b10bba 0x17413c811d056a 0xbac17680690c4e) (w 0x614023802f05be 0xd4a017c25f0c6e 0x47402283210dce 0x4c1bf8433006e))) (q (q (w 0x1b7c2ee868b004a 0x2041b240478bbe 0xd92034c3ab0842 0xefc01b807d0842) (w 0x17742ed80470d16 0x18f432283ab0026 0xde012805d023a 0x18cc322802f0c79)) (q (w 0x9400986370692 0xc3c3a78780805f 0x150428e82490a42 0x841bd80750d42) (w 0x17742f0836f0c0e 0x22c0eb4021835a 0xec4313825500d6 0x16dc1f781ad0042)))) (q (q (q (w 0x18fc0178113022a 0x4c31b81850b0a 0x86322863d004a 0x49409080bf0641) (w 0x16dc1908310805f 0x84017c02f01e6 0x940098637030a 0xd6403240218c86)) (q (w 0x15f41b980ab06ae 0xc1441481b9056e 0x97c173875303ce 0x1a2c2f3859b0b4e) (w 0xeac0b784410bba 0x92c01b40478c8a 0xde01280130306 0xb043f884730915))) (q (q (w 0x22342b48069096e 0x3e42df80370c4e 0x198430380470c66 0x11042ee85db0bc2) (w 0xeac3218013004a 0x8431e816f0c8a 0x4c0c2802e8043 0x39c012402f804a)) (q (w 0xc7a01bc6370026 0x167c0db81f70446 0x97c17383050b16 0xe2a023c2c102de) (w 0x1fc25c83330842 0xf64389831f0bf6 0x176c27085050d16 0x233437286f90bba))))) (q (w 0x196160816f075a 0x224c226868906c5 0x1740c181f500e2 0x7b412680650c4e) (w 0x11c31980f90b7e 0xdc26686430026 0x8631e8021004a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769943792292634630),(3,12953264180),(6,463924093772251168),(7,6936664903830699950132),(8,508960088569339929),(9,14429683765),(10,1315079681447600149),(12,100609676443681),(14,1613965),(15,9003056068993060470933),(16,126458871341109),(17,1540278906820091926),(18,14429650997),(19,99143944944950097314693188),(20,1261029338288168967),(21,15238334719805694337078),(22,34155880939184228181213201),(23,118761685786677),(24,8892344059559316684945),(27,132505580077109),(28,13209400042778664271878),(29,2676405244246220165400376275472668703635677320),(30,1085494519158980801),(32,1044962121505841335),(33,8560325187529149284488),(39,132506655056065),(40,1477237309136560196),(41,72846082657519208192385181),(43,118209782014004),(44,153941291769876),(48,85772108046369),(49,70126183859674299409662105),(54,1040449174620266649),(57,557138911773334887366260826248),(59,1013422626637553797),(61,103364361756724),(66,886399224304590522814369841198),(67,106115154255925),(73,7969961814378463600793),(74,869285998554652808),(75,7584129111),(76,127008962437172),(77,8892375604550803234868),(78,8302034751047588880529),(79,1085493414815014964),(80,9039850436711890976915),(87,391848905400360985),(92,8486502191234995904659),(94,1085491219684319404),(96,84122639949876),(97,86321663205428),(98,229255758520340),(99,86321931657268),(100,84122639835188),(101,56631627538487),(102,132506655146159),(106,3468379716618840866835),(110,1842126182913671193),(111,423386195876323335),(114,391851654850732082),(115,132504104444057),(122,106115154256007),(123,1441187618577842201),(128,963853893275656326),(130,47832447229977),(139,1153045212618170420),(140,15385629518496565329972),(141,1153027619291373721),(147,8302007697010741805108),(151,1085494518219202713),(152,7748474770410060284051),(154,127006345191574),(155,8523364136589280223366),(156,35736074264596),(160,67707114762348976760062092),(161,47833118335029),(162,10478453278977886224416),(163,132506654728328),(165,56630687506452),(166,1049439328760152201),(171,7932924198398115086472),(175,1878128603330781237),(185,486445391383330836),(189,1261043631469543441),(190,1261061223655587857),(192,508960088569397265),(196,9445818439364976550033),(201,9445746381770938777753),(207,1540348727217864729),(209,11611185204),(210,106115154256019),(212,11074052148),(213,15369281588),(215,123710025162956),(216,1085493419378843841),(217,1477259850198597657),(221,104465887019143),(222,93702598165046504173256710),(224,1085491219885859020),(230,102816619528358),(232,3800421130838347137049),(234,453132301325689717569073193020),(244,1044935730005196936),(248,154485746147360),(252,1207024624592855044),(253,9003042556542897758381),(254,106113140178997),(255,463918594737479709),(258,73753330478608783041462404),(261,8744747577974843482260),(265,123709890871453),(268,277329702366414391929427116040),(270,77380513806356338425209040),(271,12819341489),(272,1035932929870848134),(273,229254952919093),(278,175926222905361),(280,1441187617906565137),(281,2398346975800010735636),(283,208930027216973),(286,1153045212618539165),(288,127006546518068),(290,180325275869189),(291,8486475169635688046739),(295,8560325178182092259462),(296,8560140531148065652900),(297,9445836474106934657239),(301,72845455346594921403482248),(304,21542739993),(305,11806425167262682374161),(306,3800466164085841723417),(308,12282388532),(309,12550823988),(310,1098968479300739124),(311,1085495065156059188),(313,132506654793881),(314,103915594154037),(316,869299194304897169),(318,3726481021159518445573),(321,9445818463005751959728),(322,103365100077108),(323,1153054008711545015),(324,1153054010456596655),(325,1098976176620339252),(326,102767402575407291007533108),(327,968378385771470900),(334,8449410521610939695156),(341,3210048751039504711705),(342,132506654793780),(344,1085491219952541841),(345,1153054011127627949),(350,118207768879241),(357,208914792947741),(358,77380144799411771631329433),(359,2398355982999265476630),(360,9002853371271070253108),(361,8486515702584238031054),(362,106115556941876),(363,648580475526848537),(364,73753035317170260656955444),(365,508960090045816887),(366,851282595698409525),(375,28412966742131483441569812),(376,1085494519159070926),(379,1153054011261984961),(380,15386223929317491441708),(382,105565935550637),(384,132506655170612),(390,1261113454618681364),(393,186922815627289),(394,127008962691255),(400,10268852361),(403,871539107428798614214048841760),(404,13208868660355175080006),(411,1540284404982276118),(413,106115557154868),(414,8892362091552361021492),(416,1044962122311327951),(417,8191327264457945718919),(419,100617327681673),(421,14056914439506230026321),(422,1873559574641500228),(423,1477288985042141192),(430,34155475169369098644045873),(431,32643395485580735895830550),(437,9445768915713873600702),(438,77380144830940816575168676),(439,1878124203137564829),(443,218254736023556),(448,7584129115),(451,72846340952468085473050756),(452,33851730937318614220554249),(455,860291443818004616),(456,7047507517102942773384),(457,125907034890292),(458,69823768117495329182588980),(459,132504104468532),(460,27985223716),(461,218254735982601),(468,131956899356724),(474,56631627538454),(476,72846304036471836797026476),(482,53332152950839),(491,8080498149338322731155),(498,132506655138011),(500,132506655138007),(502,1085495069048881335),(505,7584129106),(515,1153054010657661100),(520,292766415063351318),(523,1585320401456799761),(525,508962288733429789),(542,34156250045217882449068076),(543,6510272537),(545,2687546080962829419697356133210236731060133941),(546,232759023736076107084845989908),(547,8302003222551192674454),(548,896269657999679510),(551,9445746394416463192209),(552,1261043633482833928),(553,1031424930250530868),(554,783716505653289012),(560,1540348727217864726),(561,1042364253457843256099583762454),(564,9663881225),(567,1062977070777794724),(569,25502113852),(572,7261382445503205562895319685349420),(573,13208377720165357772847),(575,1085491218207924381),(576,13208620918393862373446),(577,619039843300095640392799936662),(581,4169455102501000265774),(594,940911810001746972984994644028),(600,77380144857964065150337189),(608,222674727739424),(611,7261382443689632329996143281160236),(615,106115557081140),(617,1657386792527601681),(627,648580475258413118),(630,124807187431476),(640,16443547700),(645,1319570635550146564),(647,1711434935388610605),(649,1153027619224346784),(662,213856219611140),(663,26296350433634148407255060),(664,124824173590529663033212935),(666,10201079841),(669,2951785314162053398536),(672,12953575596),(676,56630687481876),(677,213861052039244),(685,3449113),(687,3514649),(688,3547417),(693,3547421),(696,3252517),(699,1328599824433487878),(701,270233571774595084),(702,217707194990636),(704,224854490456110),(706,7584145509),(712,25503309946),(713,3383607),(715,31131979925111422935310357),(717,3547447),(723,3547457),(724,100615582834820),(728,1860047126156582982),(729,3481929),(730,3579028655863706599444),(731,118207768879236),(732,15101321420),(733,217709342736460),(735,12282331286),(736,4169428086949878964241),(738,12819292332),(739,972895724596142177),(743,193520556679200),(746,84122438541444),(748,14610330248873878364204),(754,1396163717603188789),(756,193532837765145),(757,27985322085),(759,3481957),(760,85772108734599),(762,3481959),(763,2941239),(767,4132331908230449299472),(769,292764214496534548),(771,3481969),(774,247727118509875222),(775,1031422181135917108),(777,925797),(779,18135842874288826065534996),(780,229255758520380),(783,28991520788),(792,1035951624051941529),(803,1441187618913443869),(804,1540287703718486098),(805,2892057),(809,8892375605649107067056),(810,28412966809682178847457288),(811,1540284404713701401),(813,3383639),(814,2398324448454615703560),(815,18740379584583234373206036),(816,3416445),(818,15301746770),(819,140753462083795),(821,999917878962077875),(822,34155954870285606700040224),(823,34155954870293305093259286),(824,22817726484),(825,188022327394359),(828,126457864577158),(829,62126769414176),(830,1535784103621296196),(833,1932097572764778528),(835,123709487784083),(837,3416405),(838,30829932937645752548638724),(839,508962289740283936),(849,3320765255823988736044),(856,23623114769),(858,1585320400517603353),(860,2924885),(862,15237402456538739040278),(864,55531646148630),(865,436893148883714068),(866,3514709),(867,3383655),(869,72846562326919316090921136),(871,671070433029914649),(872,8523395679932774555780),(874,5903665252851260653702),(876,1612380482732597335),(878,7969714102104837128325),(879,3449161),(880,3579091732649788833800),(882,549492486222348320),(884,1035927981531652233),(887,14967038156),(891,186922480082973),(892,486442091439161376),(894,104465886683271),(896,633898146676441616215547707565),(898,188572754493472),(899,1085495068847775951),(901,62129185202201),(902,369312763308326932),(903,508962289069031444),(904,22817841172),(905,22817841234),(906,3121493),(907,103915527053364),(909,1031424931592904756),(911,391848905400557600),(912,14647975820014911668242),(916,73751559406502079957729332),(917,27984953404),(919,1860043276791988246),(920,27984887828),(923,24181099080591836279111688),(924,15237506057473788264470),(925,1878104405485060148),(926,3025410157021814226952),(927,1396151622304055321),(929,27985395820),(930,968358592548855860),(931,1031422181739896884),(932,1585320400987488321),(933,125906363514932),(934,7969961801733610037300),(936,14362091615),(938,193521630584926),(940,208915397484645),(941,96718234826099057001496593),(943,100616455241780),(945,125906699345972),(946,1441187618107924505),(947,67076048199709),(948,86321663098932),(949,186922815430681),(950,1153027620096704657),(953,2508901322957946781704),(955,229254952943668),(956,131407143190700),(958,118209782145156),(960,106115557081245),(963,972869339471618183),(966,8302007725051711332512),(971,972865490711134341),(973,106115154460838),(978,56630687752212),(979,1013428677844189334),(984,186923754954777),(995,11438134369258574372886),(996,8560329705974331129990),(1000,193520556793888),(1001,16174760113),(1004,153933775577107),(1006,279253415614423060),(1007,62870636594536924620849285),(1009,1603343596663906372),(1013,1396146124343336982),(1014,208913987674157),(1015,27985223757),(1016,25501900859),(1017,1612345298225864751),(1021,175926223003680),(1022,1477234008655077393),(1024,1085495069048881318),(1025,1396151622304153625),(1033,306280512950337568),(1035,1130534363924848806),(1038,70126220933327874010955926),(1044,11437445232199360462895),(1046,104465887019183),(1049,107605171299158485925003268),(1052,1540298698834763798),(1058,15101075613),(1061,3579091736497408442390),(1068,1711543784623677472),(1072,1585320400517308441),(1075,1153054010657718447),(1080,1153058959735447774),(1086,1441205211435032624),(1090,1441187618913443865),(1094,1657386792661819409),(1097,72845344589573134576918664),(1099,11806353092076257116189),(1105,1441187619047645216),(1111,463918594066161684),(1125,9445746381771072995481),(1126,193520556580881),(1128,208914457567285),(1129,972865490711117957),(1134,1540287703248683030),(1139,1013428127752831126),(1143,1261055728781828104),(1145,86321931657350),(1150,161079661477892),(1165,1477237308465479748),(1167,1441249191900201013),(1173,62129185759326),(1176,1044962122311188519),(1180,1441214007528112173),(1182,1071980421272051902),(1185,1612356293946564646),(1188,208915397091357),(1192,66498484090646673965162644),(1194,1153058958460068023),(1201,12953575601),(1214,10470227989),(1218,594281345004011761899538546821)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720510,get4 s2720510 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720510 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x189a017c02f0c6d 0xd0c1b1816b013a 0xbc05188f30466 0x61c1ff80930c66) (w 0x1ca023c013004a 0xd8c313859d123e 0xa5403b816b0b26 0x47c06785b7059e)) (q (w 0xc8416082e7008e 0x97c3188687085a 0xffc0498633005e 0x4c0128021030e) (w 0xf1c24886648043 0x7241a283fd103a 0x11742488488808f 0x106449580658c7e))) (q (q (w 0x11e1a281c9008e 0xd8c10281330141 0x7ac105846e80d3 0x1ae24881c303a6) (w 0x13243c0895103d5 0x124422e806b090e 0x69c3bc848680d7 0x1ac1bc846f03a6)) (q (w 0x1174248834100d2 0x17742f5836f0c7e 0xf5409886270d62 0x474190805b00ba) (w 0x614010804711e6 0x18f401280130c6e 0x1e040a040478c8a 0x12144c284c9003a)))) (q (q (q (w 0x7622e8491035a 0xfc400e86130c7d 0x11c08981150b6e 0x9431b802f030a) (w 0x7632280210026 0x5bc361832300c9 0x28c47983450392 0xbe31e86450756)) (q (w 0x4c012818309cd 0xb9c09a8632808f 0x11e010804705be 0x117424883410075) (w 0x1c4413b83988077 0x8ac313803b0c7e 0xb9c43e8181060a 0x179c2d381570c66))) (q (q (w 0x5bc22085dd0d16 0x940098021005e 0x19141d5801d008e 0x98c319402f8c7a) (w 0x15402e81370c4e 0x11042f385a7005e 0x941d5802102de 0xbe31e8645003a)) (q (w 0x11042f385a71145 0x3e4319816f05ce 0x19141d5801d005e 0x18fa00ec63d004a) (w 0xc142cf822302be 0x124c160816f05ce 0x4bc319863d006e 0x760108025003a))))) (q (q (q (q (w 0x10b419086dd0da1 0x61c1ff80210d0e 0x4e00e80250026 0xce406b80490e6d) (w 0xf8435c87e2803b 0x1ba40f040218646 0x5c4084402583b2 0x1d42017c62708d2)) (q (w 0x41431940378026 0xee31580130c72 0xf241f983150c7d 0x191431c803b008f) (w 0x52a01dc6430026 0x4c31c803b016a 0xb24222403b8c56 0x155c274872e80cb))) (q (q (w 0xb0417f830d0c2e 0x1a6009863901b6 0x1ae0be864b082d 0x67c2e8868b0625) (w 0x18e420f862b0c86 0x354346406f8026 0x5a406d865f05de 0x1a0c2cc4071883e)) (q (w 0x1c40008575037a 0x194c31f839d04fa 0x18cc12f80df007a 0x107c315816901b6) (w 0x95c009863908ee 0x1bc01d84930c6e 0x18dc01d84930082 0xaaa000c01300de)))) (q (q (q (w 0x18ac0098639066a 0x100c227878c8083 0x1040b28627077a 0x36c306862f031a) (w 0x18f401d85290c56 0x4c31c86370002 0x12cc240879a8083 0xbd44aa851f09ee)) (q (w 0x237423084e50832 0xbc2ab865b0d8e 0x11fc018862f015a 0x190c19a80410c66) (w 0x18ac009863901b6 0x95c000863d0a52 0x14a417b803b0c6e 0x18dc000863d0076))) (q (q (w 0x2b40ae80648003 0x1c1432b402f81b6 0x18e43218335083e 0x431e817f0026) (w 0x38442540318c56 0xb040bf86390c66 0x10631580130002 0x1040e384491001)) (q (w 0xc424980db083e 0x18f4009803b0c72 0x205a018c62b0002 0x148c4388493038e) (w 0x18cc0348643097e 0x18bc03080ad0a5e 0x18ac009803b0c72 0x106400082c10062)))))) (q (q (q (q (q (w 0x11bc1ce834e8083 0x125415984a9034e 0x133419a82190c7e 0xf94380880080cb) (w 0x190c24981c7097e 0x18cc203824d00ca 0x15742c985b30bca 0x148c06d88ef0aae)) (q (w 0x4c31c80010c56 0x115a032c0310076 0xef40c580698806 0x14d4291806508d2) (w 0x18ac01d80130082 0x10620c80010062 0x179424983ed0c65 0xcbc19a85930c86))) (q (q (w 0x36c47786550aae 0x4c01d86390a6a 0x602080010c56 0x4c31c802f0c5d) (w 0x1a2017c62b0082 0xbc0c588930b72 0x11a41de82590a46 0x4c0188001008a)) (q (w 0x1442000c03b0c56 0x176c330865b1072 0x191401b87550bba 0x782017c0130c72) (w 0x124c25f803d0962 0x1502018c52504ae 0x1db412d8319040e 0xe741d68627031e)))) (q (q (q (w 0x118432d85db0872 0x149412b80310c86 0x124c25f84a48063 0x11841f3864309c2) (w 0x17742ed86610cb6 0x17431383ad0872 0x40b185250062 0x4c31c841f04ae)) (q (w 0xc4073862e8063 0xbe31b802f0002 0x4c31c80ed03f9 0xbe000802f0c6e) (w 0xa6a018c1850da9 0xbb4248845d1262 0x1d64245863f006f 0x138419783310a1a))) (q (q (w 0xcdc1f383eb0c86 0x166c330865b08c2 0x1d542f385dd0bb6 0xaec319825f01da) (w 0x18e4322841f005e 0x5b4337403b8026 0xc43218627019e 0x3d4036832104f2)) (q (w 0x107c01d81a505ea 0x18bc15a86370002 0x18e4322802f0592 0xb2431780e70026) (w 0xbe01786370002 0x71c152834703d1 0x3ac2bb40318926 0x246c01586e107a2))))) (q (q (q (q (w 0x107c19a864908c2 0xae32d83ab0c72 0x18e401782db0c65 0x190a01dc6450026) (w 0x177c36f802b008e 0xa440b787490bb6 0x4c31c802f0076 0x18e2015c6450756)) (q (w 0x18cc01780130e3e 0x190a01dc02f02de 0xac0008273001a 0x4c31c83c90076) (w 0x122a006c02f02de 0x8c1978643006e 0x187428a86730a92 0x170c362859b0cb6))) (q (q (w 0x187c31f85050a0e 0x97c20d87670ce2 0x3b405d83c90592 0x18bc00986390c66) (w 0x258c11e40238c8a 0x8c015c5270236 0x4006863d0c6e 0x3b41da863e8047)) (q (w 0xbdc3218063092a 0x18e413a82dd0406 0x232c15486330026 0x8c29482570326) (w 0x18dc006863d0002 0x18f400086370056 0x50c31c4023801a 0x8e31980230026)))) (q (q (q (w 0x190a015c001010e 0xc5416588d108f2 0x1b1431f86c70c3a 0x137c28285070b86) (w 0x8c3b386f70836 0xac31b83c90c8a 0xf72017c0130c72 0x189c18e83af0cfa)) (q (w 0x190c0eb824b03f6 0x18e41e48315034e 0xdc387863e806f 0x71415284f109f6) (w 0x18e408e80a311e6 0x18e416081d50b7e 0x3431e81870026 0x144201bc0230002))) (q (q (w 0x10f201dc29f0652 0x22343ad849f05c6 0x7aa01ec16b09a6 0x189c125823f039a) (w 0x11cc01d81d7007a 0x19842fa8607046e 0x17442e985a70d16 0x190c19a88dd0bae)) (q (w 0x18e41e48315035a 0x1dc2dc8665019e 0x18bc01b85a900b6 0xac31b82c1005e) (w 0x18f400986390792 0x19140008023001a 0x16fc1268442805f 0x3431e80310c86))))))) (q (q (q (q (q (q (w 0x18dc01780010046 0x4c31c83c90056 0x16e41268406806f 0x12540d6807703c2) (w 0xed40ff863f0c5e 0x16a429182730c86 0x3431e8037019e 0x18dc01780010046)) (q (w 0xde00986390056 0xd8a01dc36d070d 0xcb4383821300a6 0x18bc47983d70076) (w 0xa9412681d303fe 0x190c29185bf029a 0x16c07882710062 0x18dc01b832100aa))) (q (q (w 0x18f400986390056 0xbc0008023001a 0x361d0835c8003 0x1b2a009c3b70381) (w 0x874438402384ae 0x148c17883b3085e 0xbe29381168057 0x4340d980450129)) (q (w 0x24f2018c5570b5a 0x118416f84b30832 0xc432d86bd0e72 0x190c19a81d1036a) (w 0xba018c0e107c6 0x87c37e402f8002 0xde0e281d903ba 0xee004805b049d)))) (q (q (q (w 0xa2c2ee80a30e61 0x1f4c313826b119a 0xec02a81e104b2 0x9b431782c50602) (w 0x140424a862b013e 0x19b201ec0010356 0xa1410682b502de 0x19141d580c708aa)) (q (w 0x212020c0010c86 0x141428386c708f6 0x110437285db09be 0x18bc16281790df2) (w 0x6ac1d486430082 0x18cc00086450756 0x18da01ec62b007a 0x401e862b000e))) (q (q (w 0x1061e28632807b 0x404d84fb0539 0x19842c8828c808f 0x1a8a029c0010d16) (w 0x7c43fd85930fd6 0x9843e883090aae 0xe0c06c82e70bd2 0x5fc2e7843b0d6a)) (q (w 0x14c271880280c7 0x3742fe82f9056a 0x166c2b0866110b2 0x18c2f385dd0b4e) (w 0x12540d5845f02fe 0xa12029c0010c8a 0x6ac28082d505b2 0x18da032c001092a))))) (q (q (q (q (w 0xf4322806500a6 0x34c1c440538c66 0x42c08782e503e6 0x167c2ac88970eca) (w 0x5d416287310af6 0x219c377863880d3 0x190c0128221115e 0x7840ec80350602)) (q (w 0x6ac24a825706da 0x191400085250c66 0x41c4be80690c6e 0xf431980530c5e) (w 0xe8c245874280a7 0xbac2ac84e10796 0x42c38685b505da 0x1a60b480d90fba))) (q (q (w 0x1a2036c0010231 0x416a82850146 0x1bc4be806880df 0x4431b81070356) (w 0xf431980530002 0x168424f84628023 0x364173888506be 0x14e1308884807b)) (q (w 0xa12034c0010515 0x4060406f8002 0x1ce00080c880e3 0x9a203ac0010a01) (w 0x413540778002 0x1f6000871680f3 0x1ca203fc001099d 0x430740818002)))) (q (q (q (w 0x21e000873a810b 0x1c6a044c001072d 0x43a2408b8002 0x23e0008746811b) (w 0x114a048c0010e99 0x43af40938002 0x26e0008832812b 0x30a04cc0010131)) (q (w 0x43bb409d8002 0x28600080c6813f 0x1da2052c00105a9 0x416840a98002) (w 0x2b600081aa8157 0x13b2003c001000d 0x40d440b18002 0x3e000800e816b))) (q (q (w 0x68a00cc0010031 0x413640b78002 0x2fe000833c8177 0x1d8a060c0010725) (w 0x43a540c38002 0x1ee000807a818f 0x9ba064c001024d 0x400a40d18002)) (q (w 0x15e0008056802b 0xea2069c0010675 0x412040d58002 0x376000839481b7) (w 0xa7206fc0010601 0x415640e38002 0x6000828e81cf 0x1e1c00f84f9088d)))))) (q (q (q (q (q (w 0x77401f804307fe 0x1d405d803b00aa 0x1e9431c403f815a 0x1a4051863d007e) (w 0x1540f087d300f2 0x4403a80bb0076 0x18ac24a80ad08ee 0x4431e403b8c8a)) (q (w 0x10e06f8642807f 0xec321848f0055 0x354320402b807e 0x165a015c03b0056) (w 0x1f7422887fb03e2 0x2fa01dc1070a6a 0x2ac3e981eb0512 0x12540568075008e))) (q (q (w 0xb9c36740478a46 0x11e0838535008e 0x11c4be80610c05 0x11e01f802b020e) (w 0x2fa030c5970e19 0x5ec31382590562 0x18bc46e85d70ac2 0xf2406f80af0c86)) (q (w 0xac023863901c2 0x8940ec4047807e 0x8e12b8023004a 0x112c33580170109) (w 0x144c1de867900be 0x940d78023006a 0x6c423b81d903c2 0x18dc021852904ae)))) (q (q (q (w 0xac08380ad092a 0x1cf2011c03f008e 0x25f41e4804502ba 0x18e407681e10c5e) (w 0x2b424a825700ca 0x11c0118637020e 0x17a011c6450056 0x18ca00bc017077a)) (q (w 0xaf409040238046 0xffc05081870192 0x127441484c6804b 0x1fc423984e309be) (w 0x1b1c33089490a2a 0x16742cf867b0b26 0xae162864702c2 0x18bc00386370c86))) (q (q (w 0x1334315802501aa 0x18e4008863d0046 0xf41618060806b 0x1cfc40181b709d2) (w 0xf60b380d90822 0x24e407b839b0bb1 0x157c2ce87d908a2 0x104401e85990b26)) (q (w 0x190c06c816705ce 0x3fc24181da807b 0xf4c284820105fa 0x12bc00280030036) (w 0xd041ba820506c6 0x1174248846d08e2 0x133403a82ff007a 0x18e421680ad0046))))) (q (q (q (q (w 0x4431e8035020e 0x144228636800b 0x18ba002c0110c7a 0x6e083897d0272) (w 0x7434586c70071 0x5741d785590aae 0xbc321862700b2 0x25f400d863701aa)) (q (w 0xd408380050c5e 0x8c26680110c7a 0x1a412e80e4800b 0x18dc05680750142) (w 0x3543218335000e 0x6c015862e8037 0x1c06a86370c86 0x6e0028023099a))) (q (q (w 0x165200ec03d0c55 0x9740da829700da 0x12bc00180e30f92 0x7c23883750656) (w 0x7422e849108da 0x133403a80af0c5e 0x3841f180ad0046 0xe002801b0c56)) (q (w 0xc401781650c4d 0x18ac001863701aa 0x44002863d0036 0x18cc0568023099a) (w 0x1624a80368007 0x1d404980bb0011 0x18ac008c003015a 0x4200dc00300ae)))) (q (q (q (w 0x2b43158645000a 0x1c82002c0030186 0x10242dd814f0252 0x10ec09e838306ce) (w 0x15642ee856b10c2 0x1cc400ec57b0c3e 0x28c15a863d0c5e 0x1f40028019018e)) (q (w 0x2b424a8251037e 0x7e00180c300ee 0x2a4398801d0c59 0x30c15a801f0c76) (w 0x1400c80c70146 0x34200ec00300ae 0x148c05e82b3002e 0x15c00e8645092a))) (q (q (w 0x140838003018e 0x23c04e8008802f 0x7600180c700ee 0x4f42a4814f0c91) (w 0x17342e1856b0cb6 0xdc00e862f0ed6 0x191432183c9092a 0xad405680990c72)) (q (w 0x6406380a30186 0x1600280170006 0x95c03f81bf03b1 0x2b406184950c6e) (w 0x18d200bc0050006 0x1400180170182 0xf6c2708948800b 0x3200bc68b0cc2)))))))) (q (q (q (q (q (q (w 0x4241bb824500ce 0xc1c117857d0736 0xa8c2df82df03da 0xe2006c01900ee) (w 0x15440fc85150e2a 0x2c02680490736 0x34067877d021a 0x4f40a2812b0252)) (q (w 0x15642d785f30ad6 0x15ec00b861f0b3e 0x7400d86430c5e 0xad404c80570022) (w 0x1406380a30186 0x6ea006c0030032 0x4402a81c5071e 0xc06180ad00ee))) (q (q (w 0x2a42e281ba8023 0xc06380770116 0xa940da89428037 0xb2c24e843d0202) (w 0x11cc3f885110a2a 0x5c36285f30c3a 0x6c31785f10ed6 0x190c31c80110c56)) (q (w 0x30c15a809900ee 0x3400180c70146 0x30431b4005800a 0x7aa001c0050006) (w 0x23403782af016e 0x1603d800900e2 0x3609287970ba9 0x41c4be83230ee5)))) (q (q (q (w 0x18dc003862a8023 0x16dc03988d2800f 0x18ba006c091001a 0xc31f40178e16) (w 0xe743ef85b68037 0x2840c18441023a 0xd2c3f6401d82de 0x1fcc11d84bb0946)) (q (w 0x130418385870c02 0xb140bc844105ce 0x96402e801d0c5e 0x17cc02888cd0c4e) (w 0x27c2cf85af0bba 0x6c2c283230c8a 0x7631986390c56 0x1e9c2e1832f0b61))) (q (q (w 0x12cc051811107be 0x13f41e386670102 0x94c166836b05a6 0xc8c2e086450a46) (w 0xffc00681910c4e 0x7431e8025085a 0x11dc17f862b0c72 0xb84182400d8036)) (q (w 0x17dc3f5401d8572 0x18ca00fc5ff0fe6 0x8e006817f04ca 0x59c026803b0cb9) (w 0x2214161801f05ce 0x364208801b01ee 0x7e319800d02ce 0x1f1c274850f00c1))))) (q (q (q (q (w 0x164c33088030e7e 0x104400f859d0b3e 0x10b431980d902ce 0x148c00d800d0c72) (w 0xf4011863d0c8a 0x3600684770c66 0x18cc00680cb0035 0x1dc17d882c801b)) (q (w 0xad419188128037 0x18ac000800505be 0x6c02b863f0032 0x16fa000c003001a) (w 0x7e05b80b50efa 0x8e054807d00dd 0x148c12682830171 0x1264322842d11ce))) (q (q (w 0x91c0b98021080a 0x2404a85bf07aa 0x41c4be863f0efa 0x8c31782c50002) (w 0x6c31c8057003e 0x860018477001a 0xccc06b80490a61 0x15f42a5852d0106)) (q (w 0x4a4095856f0ae2 0x17bc0a2813d0136 0x170c2e484a10ad6 0xc8c3d881730b9a) (w 0x2542df81b503da 0x25f431f845b0032 0x18bc1628001020e 0x18e402b801f0046)))) (q (q (q (w 0x84005800d0036 0x142c04d402b8006 0x1242b585ef027a 0x1ec400885cd0b92) (w 0x2c01580cf0646 0x18bc4be82c50042 0x4083801f0046 0x116c00c863900ae)) (q (w 0xc31f800d0036 0x25436386d88003 0xed438980cf0b86 0x3400083c90c7e) (w 0x4c40f540018006 0x2405b80cd07aa 0x1ec03780b10b6e 0x18ac0508639001e))) (q (q (w 0x17446686268013 0x1f439581470bba 0x18fc1918009056a 0x18e41f4863d0c56) (w 0x2600180010c86 0xee40e482a90009 0x51c06881df03d6 0x189c20c805d04b2)) (q (w 0x1cac2ee88cd0876 0x18bc16281790646 0x124c1f4863d0012 0x4321863f05fe) (w 0x16001862b0c72 0xeac31f816f0d1d 0x2600180050c8a 0xb9c0b082c50059)))))) (q (q (q (q (q (w 0x10b431780dd0c4e 0x1914004863d004a 0x18cc31f862b000a 0xc31c80010c86) (w 0x741188326800b 0x15842d285e7045a 0x5ec20e84210abe 0x2606c817f00d6)) (q (w 0x3dc2cd87eb0bfd 0x2415c82c30bce 0x364029806304c2 0x18f400284cd0c66) (w 0x18e4000864307d2 0xe9c2d780268013 0x2e19183570fde 0xe6a006c38106b9))) (q (q (w 0xd3429d80c5014e 0x16ac005800d0742 0x24e411785810afa 0x126c00e888501ee) (w 0x2e17380d90646 0x29c00a802911f9 0x156c39f82c30166 0x164c30c80c50732)) (q (w 0x2c2ce859f0b42 0x4319863f0a6a 0x243228005020e 0x2602080058006) (w 0x3b443884190d81 0x148c1f28013043a 0x18cc321863f0926 0x1400080090c7a)))) (q (q (q (w 0x25c32240098006 0xc31f8009000a 0x16c1c8807a800b 0x8c00b40098b52) (w 0x191400d863f00ae 0x2dc004862b01ce 0x71c15282a10b8a 0x2e00180770c86)) (q (w 0xcc0eb824b05ad 0x191431f806f0202 0x24005862b01ce 0xa9415085c5016e) (w 0x1403b8643038e 0x5a005c0030002 0x24315800b00fa 0xa9415085c5016e))) (q (q (w 0x6c07381c70c8a 0x1403b863f0c86 0x1ff2000c0030002 0x62404386270b5e) (w 0x18fc191863d014a 0x13042b940058006 0x1a2c2f785dd0136 0x44388804b0b92)) (q (w 0x116c06c800512fa 0x1494027815b0c86 0x18f431b81070112 0x18fc1918001000e) (w 0x171c32240058006 0x41c31f8405000a 0x4003863d0c66 0x10fc31c40058006))))) (q (q (w 0x4003863d000a 0x3642348010800b 0x189c0b886330c7e 0x21143178007005e) (w 0xc0008637000a 0x1e2928286800b 0x190c00385850c89 0x431b80d301b6)) (w 0x1863f000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h20 h28 h36 h42 h44 h46 h52 h58 h59 h62 h64 h79 h92 h106 h123 h124 h127 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u84 := (R (R (R Z4031 u20 20) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2720510 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1106 85),(R (R (R Z2270 u100 100) u106 106) u124 124),Z3824⟩,⟨(R u15 Z309 15),(R (R Z1314 u28 28) u58 58),(R Z2620 u59 59),(R u15 Z309 15)⟩,⟨(R Z560 u79 79),(R Z1627 u28 28),(R u121 Z2981 121),(R Z560 u79 79)⟩,⟨Z797,(R u37 Z1959 37),Z3525,Z797⟩⟩,⟨⟨Z87,(R u85 Z1166 85),(R u15 Z2391 15),Z3881⟩,⟨Z455,(R (R Z1389 u92 92) u123 123),(R u62 Z2770 62),Z455⟩,⟨(R Z614 u92 92),(R u36 Z1724 36),(R u127 (R Z3263 u123 123) 127),(R Z614 u92 92)⟩,⟨(R (R Z906 u17 17) u20 20),(R u36 Z2017 36),Z3616,(R (R Z906 u17 17) u20 20)⟩⟩,⟨⟨(R u65 Z129 65),(R u84 Z1215 84),(R (R (R Z2461 u44 44) u46 46) u64 64),Z4150⟩,⟨Z488,(R u62 Z1513 62),Z2839,Z488⟩,⟨Z718,Z1808,Z3335,Z718⟩,⟨(R u84 Z968 84),(R Z2060 u100 100),Z3680,(R u84 Z968 84)⟩⟩,⟨⟨Z247,(R u57 Z1242 57),Z2560,Z247⟩,⟨Z522,Z1554,(R u57 Z2924 57),Z522⟩,⟨(R u15 Z780 15),(R u101 Z1895 101),Z3439,(R u15 Z780 15)⟩,⟨(R (R u84 Z1041 84) u92 92),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3761,(R (R u84 Z1041 84) u92 92)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1111 85),(R u37 Z2291 37),Z3830⟩,⟨Z378,(R Z1337 u92 92),(R Z2644 u123 123),Z378⟩,⟨(R Z587 u44 44),(R (R Z1631 u28 28) u64 64),(R u127 (R u121 Z3143 121) 127),(R Z587 u44 44)⟩,⟨Z817,(R u37 Z1972 37),Z3563,Z817⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1171 85),(R u127 Z2411 127),Z3918⟩,⟨(R u42 Z466 42),(R u85 Z1475 85),Z2792,(R u42 Z466 42)⟩,⟨(R u15 Z619 15),Z1757,Z3310,(R u15 Z619 15)⟩,⟨(R u84 Z923 84),Z2025,Z3620,(R u84 Z923 84)⟩⟩,⟨⟨(R u36 Z150 36),(R u84 Z1219 84),Z2473,(R u36 Z150 36)⟩,⟨Z499,(R u62 Z1519 62),(R u127 Z2850 127),Z499⟩,⟨(R u15 Z731 15),(R (R Z1814 u97 97) u100 100),Z3341,(R u15 Z731 15)⟩,⟨(R u84 Z972 84),(R u57 (R u42 Z2067 42) 57),Z3712,(R u84 Z972 84)⟩⟩,⟨⟨(R Z270 u5 5),(R u121 Z1265 121),(R (R Z2567 u52 52) u58 58),(R Z270 u5 5)⟩,⟨(R u15 Z529 15),(R u15 Z1561 15),(R u57 Z2928 57),(R u15 Z529 15)⟩,⟨(R u15 Z784 15),(R u37 Z1911 37),Z3454,(R u15 Z784 15)⟩,⟨(R u85 Z1066 85),(R (R Z2194 u44 44) u59 59),Z3775,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1131 21),(R (R Z2376 u106 106) u126 126),Z3866⟩,⟨Z404,Z1341,(R u84 Z2677 84),Z404⟩,⟨Z592,(R Z1653 u92 92),(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64),Z592⟩,⟨Z821,(R u101 Z1988 101),Z3570,Z821⟩⟩,⟨⟨(R u65 Z115 65),Z1196,(R u127 Z2420 127),(R (R Z4047 u60 60) u124 124)⟩,⟨Z473,(R u85 Z1488 85),(R (R Z2804 u117 117) u126 126),Z473⟩,⟨Z650,(R u36 Z1770 36),Z3319,Z650⟩,⟨Z927,Z2031,Z3654,Z927⟩⟩,⟨⟨Z172,Z1223,Z2483,Z172⟩,⟨(R u15 Z513 15),Z1532,(R (R Z2884 u52 52) u64 64),(R u15 Z513 15)⟩,⟨(R u15 Z743 15),(R (R (R u36 Z1842 36) u44 44) u52 52),Z3375,(R u15 Z743 15)⟩,⟨(R u84 Z1016 84),(R u57 Z2080 57),Z3718,(R u84 Z1016 84)⟩⟩,⟨⟨Z287,(R u121 Z1277 121),Z2591,Z287⟩,⟨Z541,(R u127 Z1583 127),(R u121 Z2934 121),Z541⟩,⟨Z788,(R u101 Z1934 101),Z3491,Z788⟩,⟨(R u21 Z1078 21),Z2205,Z3784,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1142 21),Z2382,Z3875⟩,⟨(R u65 Z434 65),(R (R Z1366 u28 28) u59 59),Z2753,(R u65 Z434 65)⟩,⟨Z604,(R Z1657 u92 92),(R u127 (R Z3258 u123 123) 127),Z604⟩,⟨Z883,(R u101 Z1999 101),Z3578,Z883⟩⟩,⟨⟨(R u65 Z125 65),(R Z1204 u20 20),(R (R Z2457 u44 44) u46 46),(R (R Z4130 u60 60) u124 124)⟩,⟨(R u42 Z477 42),(R u62 Z1504 62),Z2825,(R u42 Z477 42)⟩,⟨(R (R Z670 u69 69) u79 79),(R u36 Z1775 36),Z3327,(R (R Z670 u69 69) u79 79)⟩,⟨Z956,Z2052,Z3663,Z956⟩⟩,⟨⟨(R u84 Z179 84),(R u84 Z1227 84),Z2487,(R u84 Z179 84)⟩,⟨(R u15 Z518 15),Z1543,Z2909,(R u15 Z518 15)⟩,⟨(R u15 Z749 15),(R u37 Z1879 37),Z3433,(R u15 Z749 15)⟩,⟨(R (R u84 Z1037 84) u92 92),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3756,(R (R u84 Z1037 84) u92 92)⟩⟩,⟨⟨Z293,(R (R Z1310 u28 28) u58 58),(R (R Z2615 u52 52) u59 59),Z293⟩,⟨Z548,(R u127 Z1592 127),(R u121 Z2942 121),Z548⟩,⟨Z793,(R u101 Z1939 101),Z3517,Z793⟩,⟨(R u21 Z1086 21),(R Z2220 u123 123),Z3810,(R u21 Z1086 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1107 85),(R (R (R Z2273 u100 100) u106 106) u124 124),Z3827⟩,⟨(R u15 Z320 15),Z1322,Z2639,(R u15 Z320 15)⟩,⟨(R Z561 u79 79),(R (R Z1628 u28 28) u64 64),Z3105,(R Z561 u79 79)⟩,⟨Z814,(R u37 Z1960 37),Z3545,Z814⟩⟩,⟨⟨Z88,(R u85 Z1167 85),(R u15 Z2395 15),Z3895⟩,⟨Z459,(R (R Z1390 u92 92) u123 123),(R u62 Z2771 62),Z459⟩,⟨(R Z615 u92 92),(R u42 (R u36 Z1726 36) 42),(R u127 Z3298 127),(R Z615 u92 92)⟩,⟨(R u84 Z920 84),Z2019,Z3617,(R u84 Z920 84)⟩⟩,⟨⟨(R u65 Z130 65),Z1216,Z2462,(R (R Z4151 u60 60) u124 124)⟩,⟨Z491,(R u62 Z1515 62),(R u127 Z2840 127),Z491⟩,⟨Z719,Z1809,Z3337,Z719⟩,⟨(R u84 Z969 84),(R Z2062 u100 100),Z3707,(R u84 Z969 84)⟩⟩,⟨⟨Z261,(R u57 Z1245 57),(R (R Z2562 u52 52) u58 58),Z261⟩,⟨(R u15 Z524 15),(R u15 Z1556 15),(R u57 Z2925 57),(R u15 Z524 15)⟩,⟨(R u15 Z781 15),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3445,(R u15 Z781 15)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2170,Z3762,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1112 85),(R u101 Z2311 101),Z3832⟩,⟨Z400,(R Z1338 u92 92),(R Z2645 u123 123),Z400⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z1632 u28 28) u64 64),(R u127 (R u121 Z3144 121) 127),(R (R Z588 u28 28) u44 44)⟩,⟨Z818,Z1983,Z3564,Z818⟩⟩,⟨⟨(R u1 Z103 1),Z1182,Z2413,(R (R Z3937 u60 60) u124 124)⟩,⟨(R u42 Z469 42),(R u85 Z1481 85),Z2795,(R u42 Z469 42)⟩,⟨(R u15 Z621 15),(R (R (R Z1760 u97 97) u100 100) u106 106),(R (R Z3316 u124 124) u126 126),(R u15 Z621 15)⟩,⟨(R u84 Z924 84),(R u36 Z2028 36),Z3651,(R u84 Z924 84)⟩⟩,⟨⟨(R u36 Z156 36),(R u84 Z1220 84),Z2479,(R u36 Z156 36)⟩,⟨Z502,(R u62 Z1520 62),(R Z2855 u117 117),Z502⟩,⟨(R u15 Z734 15),(R u36 Z1819 36),Z3349,(R u15 Z734 15)⟩,⟨Z980,(R u57 (R u42 Z2070 42) 57),Z3713,Z980⟩⟩,⟨⟨Z284,(R u121 Z1268 121),Z2588,Z284⟩,⟨(R u15 Z530 15),(R u15 Z1565 15),(R u121 Z2931 121),(R u15 Z530 15)⟩,⟨(R u15 Z785 15),(R u37 Z1915 37),Z3458,(R u15 Z785 15)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2195 u44 44) u59 59),Z3776,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u21 Z1133 21),(R (R Z2378 u106 106) u126 126),Z3868⟩,⟨Z405,(R (R Z1363 u28 28) u59 59),(R u84 Z2680 84),Z405⟩,⟨Z595,(R Z1654 u92 92),(R u62 (R (R Z3183 u46 46) u58 58) 62),Z595⟩,⟨Z822,(R u101 Z1995 101),Z3572,Z822⟩⟩,⟨⟨(R u65 Z116 65),Z1197,(R u127 Z2425 127),(R (R Z4062 u60 60) u124 124)⟩,⟨(R u42 Z474 42),Z1496,Z2806,(R u42 Z474 42)⟩,⟨Z651,(R u36 Z1771 36),Z3321,Z651⟩,⟨Z929,Z2045,Z3656,Z929⟩⟩,⟨⟨(R u84 Z173 84),Z1224,Z2484,(R u84 Z173 84)⟩,⟨Z515,Z1537,(R (R Z2885 u52 52) u64 64),Z515⟩,⟨(R u15 Z744 15),(R (R (R u36 Z1843 36) u44 44) u52 52),Z3395,(R u15 Z744 15)⟩,⟨(R u84 Z1018 84),(R u121 Z2102 121),Z3721,(R u84 Z1018 84)⟩⟩,⟨⟨Z288,(R u121 Z1280 121),Z2592,Z288⟩,⟨Z542,Z1584,(R u121 Z2939 121),Z542⟩,⟨Z789,(R u101 Z1936 101),Z3495,Z789⟩,⟨(R u21 Z1079 21),Z2214,Z3786,(R u21 Z1079 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u21 Z1143 21),Z2383,Z3876⟩,⟨(R u65 Z441 65),(R Z1367 u59 59),(R u62 Z2764 62),(R u65 Z441 65)⟩,⟨Z606,(R Z1658 u92 92),(R u127 (R Z3259 u123 123) 127),Z606⟩,⟨Z901,(R u101 Z2000 101),Z3579,Z901⟩⟩,⟨⟨(R u65 Z126 65),(R Z1205 u20 20),(R (R (R Z2458 u44 44) u46 46) u64 64),Z4137⟩,⟨(R u42 Z478 42),(R u62 Z1507 62),(R (R Z2830 u53 53) u63 63),(R u42 Z478 42)⟩,⟨Z671,Z1782,Z3328,Z671⟩,⟨(R (R Z957 u17 17) u20 20),Z2053,Z3665,(R (R Z957 u17 17) u20 20)⟩⟩,⟨⟨(R u84 Z181 84),Z1228,(R u57 Z2490 57),(R u84 Z181 84)⟩,⟨(R u15 Z519 15),(R Z1550 u126 126),Z2910,(R u15 Z519 15)⟩,⟨Z777,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3434,Z777⟩,⟨(R u84 Z1038 84),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3758,(R u84 Z1038 84)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z1311 u28 28) u58 58),(R (R Z2616 u52 52) u59 59),(R Z294 u69 69)⟩,⟨Z554,(R u127 Z1597 127),(R u121 Z2943 121),Z554⟩,⟨Z794,(R u101 Z1941 101),Z3519,Z794⟩,⟨(R u85 Z1103 85),(R Z2221 u123 123),Z3816,(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1109 85),(R (R (R Z2275 u100 100) u106 106) u124 124),Z3828⟩,⟨Z333,(R Z1335 u92 92),(R Z2641 u123 123),Z333⟩,⟨(R Z563 u79 79),(R (R Z1629 u28 28) u64 64),(R u62 (R u57 Z3111 57) 62),(R Z563 u79 79)⟩,⟨Z815,(R u37 Z1961 37),Z3546,Z815⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1168 85),(R u15 Z2400 15),Z3910⟩,⟨Z462,(R (R Z1391 u92 92) u123 123),(R Z2776 u53 53),Z462⟩,⟨(R Z616 u92 92),(R u42 (R u36 Z1727 36) 42),(R u127 Z3299 127),(R Z616 u92 92)⟩,⟨(R u84 Z921 84),(R u36 Z2022 36),Z3618,(R u84 Z921 84)⟩⟩,⟨⟨Z141,Z1217,Z2467,(R (R Z4162 u60 60) u124 124)⟩,⟨Z496,(R u62 Z1516 62),(R u127 Z2841 127),Z496⟩,⟨Z721,Z1811,Z3339,Z721⟩,⟨(R u84 Z970 84),(R Z2063 u100 100),Z3708,(R u84 Z970 84)⟩⟩,⟨⟨Z262,(R u57 Z1248 57),(R (R Z2563 u52 52) u58 58),Z262⟩,⟨(R u15 Z525 15),Z1558,(R u57 Z2926 57),(R u15 Z525 15)⟩,⟨(R u15 Z782 15),(R u37 Z1908 37),Z3447,(R u15 Z782 15)⟩,⟨(R u85 Z1060 85),(R (R Z2191 u44 44) u59 59),Z3763,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1129,Z2359,Z3854⟩,⟨Z402,Z1339,(R Z2646 u123 123),Z402⟩,⟨(R (R Z590 u28 28) u44 44),Z1634,(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64),(R (R Z590 u28 28) u44 44)⟩,⟨Z819,(R u101 Z1985 101),Z3566,Z819⟩⟩,⟨⟨(R u1 Z104 1),Z1190,(R u127 Z2414 127),Z3957⟩,⟨Z471,(R u85 Z1482 85),Z2798,Z471⟩,⟨(R u15 Z622 15),(R (R (R Z1762 u97 97) u100 100) u106 106),Z3317,(R u15 Z622 15)⟩,⟨(R u84 Z925 84),(R u36 Z2029 36),Z3652,(R u84 Z925 84)⟩⟩,⟨⟨(R u36 Z159 36),(R u84 Z1221 84),Z2480,(R u36 Z159 36)⟩,⟨(R Z507 u106 106),Z1527,Z2859,(R Z507 u106 106)⟩,⟨(R u15 Z736 15),(R (R (R u36 Z1839 36) u44 44) u52 52),Z3352,(R u15 Z736 15)⟩,⟨Z982,(R u57 (R u42 Z2074 42) 57),Z3715,Z982⟩⟩,⟨⟨Z285,(R u121 Z1271 121),Z2589,Z285⟩,⟨(R u15 Z531 15),(R u15 Z1570 15),(R u121 Z2932 121),(R u15 Z531 15)⟩,⟨(R u15 Z786 15),(R u101 Z1932 101),Z3467,(R u15 Z786 15)⟩,⟨Z1076,Z2197,Z3778,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1140 21),(R (R Z2380 u106 106) u126 126),Z3873⟩,⟨(R u1 Z417 1),(R (R Z1364 u28 28) u59 59),(R u84 Z2686 84),(R u1 Z417 1)⟩,⟨Z600,(R Z1655 u92 92),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),Z600⟩,⟨Z823,(R u101 Z1996 101),Z3574,Z823⟩⟩,⟨⟨(R u65 Z117 65),Z1202,Z2435,Z4075⟩,⟨(R u42 Z475 42),Z1500,Z2812,(R u42 Z475 42)⟩,⟨(R (R Z666 u69 69) u79 79),(R u36 Z1773 36),Z3322,(R (R Z666 u69 69) u79 79)⟩,⟨Z936,Z2046,Z3660,Z936⟩⟩,⟨⟨(R u84 Z175 84),(R u84 Z1225 84),Z2485,(R u84 Z175 84)⟩,⟨Z516,Z1538,Z2906,Z516⟩,⟨(R u15 Z745 15),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3410,(R u15 Z745 15)⟩,⟨(R u84 Z1025 84),(R u121 Z2106 121),Z3722,(R u84 Z1025 84)⟩⟩,⟨⟨Z290,Z1288,Z2593,Z290⟩,⟨Z546,(R u127 Z1586 127),(R u121 Z2940 121),Z546⟩,⟨Z790,(R u101 Z1937 101),Z3500,Z790⟩,⟨(R u21 Z1080 21),(R Z2217 u123 123),Z3789,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u85 Z1156 85),(R u15 Z2386 15),Z3878⟩,⟨(R u65 Z443 65),Z1381,(R u62 Z2767 62),(R u65 Z443 65)⟩,⟨(R Z612 u92 92),Z1712,(R u127 (R Z3260 u123 123) 127),(R Z612 u92 92)⟩,⟨Z903,Z2011,Z3614,Z903⟩⟩,⟨⟨(R u65 Z127 65),(R u84 Z1213 84),(R (R Z2459 u46 46) u64 64),(R (R Z4138 u60 60) u124 124)⟩,⟨(R u42 Z479 42),Z1511,(R (R Z2832 u53 53) u63 63),(R u42 Z479 42)⟩,⟨(R Z694 u46 46),Z1785,Z3331,(R Z694 u46 46)⟩,⟨(R (R Z959 u17 17) u20 20),Z2057,Z3668,(R (R Z959 u17 17) u20 20)⟩⟩,⟨⟨(R u84 Z184 84),Z1235,(R u121 Z2516 121),(R u84 Z184 84)⟩,⟨Z520,(R Z1551 u126 126),Z2911,Z520⟩,⟨(R u15 Z778 15),(R u101 Z1889 101),Z3436,(R u15 Z778 15)⟩,⟨(R (R u84 Z1039 84) u92 92),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3759,(R (R u84 Z1039 84) u92 92)⟩⟩,⟨⟨Z300,(R (R Z1312 u28 28) u58 58),(R (R Z2618 u52 52) u59 59),Z300⟩,⟨Z558,(R Z1600 u79 79),(R u121 Z2944 121),Z558⟩,⟨Z795,Z1957,Z3521,Z795⟩,⟨(R u85 Z1104 85),(R Z2222 u123 123),Z3817,(R u85 Z1104 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u85 Z1110 85),(R u37 Z2287 37),Z3829⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1336 u92 92),(R Z2642 u123 123),(R (R Z352 u69 69) u79 79)⟩,⟨Z565,(R Z1630 u64 64),(R u62 (R u57 Z3112 57) 62),Z565⟩,⟨Z816,(R u37 Z1970 37),Z3550,Z816⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1170 85),Z2409,(R (R Z3915 u60 60) u124 124)⟩,⟨(R u42 Z463 42),(R (R Z1392 u92 92) u123 123),Z2791,(R u42 Z463 42)⟩,⟨(R Z617 u92 92),(R u42 Z1729 42),(R u127 Z3300 127),(R Z617 u92 92)⟩,⟨(R u84 Z922 84),(R u36 Z2023 36),Z3619,(R u84 Z922 84)⟩⟩,⟨⟨(R u36 Z148 36),Z1218,Z2468,(R u36 Z148 36)⟩,⟨Z497,(R u62 Z1518 62),(R u127 Z2849 127),Z497⟩,⟨Z723,(R (R Z1813 u97 97) u100 100),Z3340,Z723⟩,⟨(R u84 Z971 84),Z2064,Z3710,(R u84 Z971 84)⟩⟩,⟨⟨Z265,(R u57 Z1251 57),(R (R Z2565 u52 52) u58 58),Z265⟩,⟨Z528,(R u15 Z1559 15),(R u57 Z2927 57),Z528⟩,⟨(R u15 Z783 15),(R u37 Z1909 37),Z3452,(R u15 Z783 15)⟩,⟨(R u85 Z1062 85),(R (R Z2193 u44 44) u59 59),Z3764,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1130 21),Z2370,Z3861⟩,⟨Z403,(R Z1340 u92 92),Z2674,Z403⟩,⟨(R (R Z591 u28 28) u44 44),Z1647,(R (R u62 (R Z3180 u58 58) 62) u64 64),(R (R Z591 u28 28) u44 44)⟩,⟨Z820,(R u101 Z1987 101),Z3569,Z820⟩⟩,⟨⟨Z113,Z1191,(R u127 Z2416 127),(R (R Z3958 u60 60) u124 124)⟩,⟨(R u42 Z472 42),(R u85 Z1487 85),(R (R Z2803 u117 117) u126 126),(R u42 Z472 42)⟩,⟨(R Z643 u5 5),Z1765,Z3318,(R Z643 u5 5)⟩,⟨Z926,(R u36 Z2030 36),Z3653,Z926⟩⟩,⟨⟨(R Z162 u20 20),Z1222,Z2482,(R Z162 u20 20)⟩,⟨Z512,Z1529,(R (R Z2880 u52 52) u64 64),Z512⟩,⟨(R u15 Z737 15),(R (R u36 Z1840 36) u44 44),Z3372,(R u15 Z737 15)⟩,⟨(R Z988 u81 81),(R u57 Z2076 57),Z3716,(R Z988 u81 81)⟩⟩,⟨⟨Z286,(R u121 Z1274 121),Z2590,Z286⟩,⟨Z532,Z1580,(R u121 Z2933 121),Z532⟩,⟨(R u15 Z787 15),(R u101 Z1933 101),Z3488,(R u15 Z787 15)⟩,⟨(R u21 Z1077 21),Z2203,Z3780,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1141 21),(R (R Z2381 u106 106) u126 126),Z3874⟩,⟨Z429,(R (R Z1365 u28 28) u59 59),(R (R Z2694 u100 100) u124 124),Z429⟩,⟨Z602,Z1656,(R u127 Z3247 127),Z602⟩,⟨(R Z825 u79 79),(R u101 Z1997 101),Z3575,(R Z825 u79 79)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1203 u20 20),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R Z4076 u60 60) u124 124)⟩,⟨Z476,Z1501,Z2813,Z476⟩,⟨(R (R Z668 u69 69) u79 79),(R u36 Z1774 36),Z3325,(R (R Z668 u69 69) u79 79)⟩,⟨Z954,Z2051,Z3661,Z954⟩⟩,⟨⟨Z178,(R u84 Z1226 84),Z2486,Z178⟩,⟨(R u15 Z517 15),Z1540,Z2907,(R u15 Z517 15)⟩,⟨(R u15 Z748 15),(R u37 Z1873 37),Z3432,(R u15 Z748 15)⟩,⟨(R (R u84 Z1036 84) u92 92),(R u121 Z2109 121),Z3724,(R (R u84 Z1036 84) u92 92)⟩⟩,⟨⟨Z291,Z1305,Z2594,Z291⟩,⟨Z547,(R u127 Z1588 127),(R u121 Z2941 121),Z547⟩,⟨Z791,(R u101 Z1938 101),Z3505,Z791⟩,⟨(R u21 Z1083 21),(R Z2219 u123 123),Z3792,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u85 Z1157 85),(R u15 Z2389 15),Z3879⟩,⟨(R u65 Z447 65),Z1384,(R u62 Z2768 62),(R u65 Z447 65)⟩,⟨Z613,(R u42 (R u36 Z1723 36) 42),(R u127 (R Z3262 u123 123) 127),Z613⟩,⟨(R (R Z904 u17 17) u20 20),(R u36 Z2016 36),Z3615,(R (R Z904 u17 17) u20 20)⟩⟩,⟨⟨(R u65 Z128 65),(R u84 Z1214 84),(R (R Z2460 u44 44) u64 64),(R (R Z4145 u60 60) u124 124)⟩,⟨Z486,Z1512,(R u127 Z2837 127),Z486⟩,⟨(R Z697 u46 46),(R Z1791 u33 33),Z3333,(R Z697 u46 46)⟩,⟨(R u84 Z967 84),(R Z2058 u100 100),Z3670,(R u84 Z967 84)⟩⟩,⟨⟨(R Z189 u100 100),(R u57 Z1239 57),Z2541,(R Z189 u100 100)⟩,⟨Z521,Z1553,(R u57 Z2923 57),Z521⟩,⟨(R u15 Z779 15),(R u101 Z1891 101),Z3437,(R u15 Z779 15)⟩,⟨(R (R u84 Z1040 84) u92 92),(R (R (R u42 Z2142 42) u46 46) u58 58),Z3760,(R (R u84 Z1040 84) u92 92)⟩⟩,⟨⟨(R u15 Z308 15),(R Z1313 u58 58),(R (R Z2619 u52 52) u59 59),(R u15 Z308 15)⟩,⟨(R Z559 u79 79),Z1606,(R (R u121 Z2945 121) u123 123),(R Z559 u79 79)⟩,⟨Z796,Z1958,Z3524,Z796⟩,⟨(R u85 Z1105 85),Z2256,Z3820,(R u85 Z1105 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
