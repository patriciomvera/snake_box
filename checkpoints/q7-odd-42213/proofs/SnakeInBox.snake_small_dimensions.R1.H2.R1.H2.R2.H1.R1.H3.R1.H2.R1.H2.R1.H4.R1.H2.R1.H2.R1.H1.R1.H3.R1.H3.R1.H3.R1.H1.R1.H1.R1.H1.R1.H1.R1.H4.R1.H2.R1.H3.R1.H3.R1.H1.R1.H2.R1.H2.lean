import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2695797 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362673238) (lf 57349) (lf 57349)) (lf 10994736881380318609442) (lf 6375989319) (lf 131407344681134)) (node (node (lf 9731940485) (lf 125359358771296) (lf 9731940485) (lf 9731940485)) (lf 3959857203) (lf 9003002017000365523092) (lf 1007707)) (node (lf 14295408773) (lf 139101174472877) (lf 139103322218715) (lf 3162395)) (node (lf 15100813457) (lf 56630687948871) (lf 486444291670442020) (lf 3211615))) (node (node (node (lf 2483134469) (lf 12080472116) (lf 2483134469) (lf 2483134469)) (lf 12685025453) (lf 8781650092566125265038) (lf 811091)) (node (node (lf 44533509398537) (lf 16644923512) (lf 44533509398537) (lf 44533509398537)) (lf 32988906012692) (lf 1108007568553951430) (lf 141304224653501)) (node (lf 87971199090824) (lf 1564859) (lf 1826911) (lf 3244331)) (node (lf 55528894341157) (lf 14027382981) (lf 495453140528185382) (lf 11275468816))) (node (node (node (lf 1543577607) (lf 14228676692) (lf 1543577607) (lf 1543577607)) (lf 7449468967) (lf 1008921229322190992) (lf 1859795)) (node (lf 5570207763) (lf 135252682358950) (lf 136903762026649) (lf 141304224751841)) (node (lf 14832328845) (lf 141300197630113) (lf 1008928926708973774) (lf 3326269)) (node (lf 1026919682362613892) (lf 12175328519692063703106) (lf 1007723) (lf 98966247473176))) (node (node (node (lf 1188959098322862084) (lf 16913031292) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 3288719377) (lf 51132995624981) (lf 16712130775)) (node (lf 46732801122309) (lf 68723570860085) (lf 14698569883) (lf 3318163)) (node (lf 122058542678158) (lf 1613893) (lf 9445746397716005126304) (lf 3342663)) (node (lf 97318121824421) (lf 7315497029) (lf 139104127590573) (lf 548899)))) (node (node (node (node (lf 548883) (lf 1376363) (lf 548883) (lf 548883)) (lf 1532079) (lf 7449731087) (lf 7449944145)) (node (node (lf 13758472325) (lf 136354475212896) (lf 13758472325) (lf 13758472325)) (lf 1482931) (lf 52232641372183) (lf 16846119099)) (node (lf 47830433718291) (lf 16980091061) (lf 16980353243) (lf 3326241)) (node (lf 15100813465) (lf 12027736546106338197510) (lf 1099008066820260036) (lf 3162467))) (node (node (node (lf 4630814725) (lf 12885450816) (lf 4630814725) (lf 4630814725)) (lf 11611185293) (lf 6510223437) (lf 2023669)) (node (lf 2951695242168969052168) (lf 846776247694688404) (lf 119311441764505) (lf 9445872513900345000124)) (node (lf 118757994471560) (lf 35738356260897) (lf 6510338135) (lf 3178801)) (node (lf 99517413531813) (lf 14564253833) (lf 1108016365720846502) (lf 13087408144))) (node (node (node (lf 2617434119) (lf 15033983072) (lf 2617434119) (lf 2617434119)) (lf 11879702695) (lf 5704933395) (lf 16980582645)) (node (lf 3025491222364862709779) (lf 4094124059) (lf 16711884953) (lf 141304157634784)) (node (lf 846764701211852940) (lf 9445602264933595480224) (lf 53332689952801) (lf 3277119)) (node (lf 1324083581831888902) (lf 1925325) (lf 2056427) (lf 116558433779736))) (node (node (node (lf 10268778631) (lf 126458065109076) (lf 10268778631) (lf 10268778631)) (lf 4362477585) (lf 50583239802900) (lf 2023639)) (node (lf 99516071190675) (lf 68723570810925) (lf 68725987057755) (lf 3211529)) (node (lf 53330676293657) (lf 11953868503918561476612) (lf 6913040483) (lf 3260747)) (node (lf 96768366002340) (lf 15906513101) (lf 1135037413930401964) (lf 15033172003)))) (node (node (node (node (lf 1204359) (lf 105565196386356) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 16040730831) (lf 60480388137040)) (node (node (lf 96216999387271) (lf 15772450916) (lf 96216999387271) (lf 96216999387271)) (lf 1466515) (lf 51682885550102) (lf 68727731888189)) (node (lf 1253401) (lf 4362592315) (lf 139103322218701) (lf 3309861)) (node (lf 106113677861009) (lf 15503909063) (lf 9003074083391570215076) (lf 3309933))) (node (node (node (lf 11074117765) (lf 123158187999296) (lf 11074117765) (lf 11074117765)) (lf 15906218125) (lf 12396644407632502292496) (lf 2007219)) (node (lf 6493974569610265067656) (lf 9002857884217955877012) (lf 16711885015) (lf 8255299679)) (node (lf 1269907) (lf 35738289143840) (lf 12913153249393756520526) (lf 3195187)) (node (lf 125906229469349) (lf 972891882010476680) (lf 7047274597) (lf 125353990062096))) (node (node (node (lf 11208302727) (lf 15436636262) (lf 11208302727) (lf 11208302727)) (lf 11745419407) (lf 14430150867) (lf 16980549861)) (node (lf 945853788618653843) (lf 12819341499) (lf 8255152219) (lf 141303889002688)) (node (lf 990895282853150860) (lf 565315) (lf 53332622835744) (lf 3178821)) (node (lf 11342766215) (lf 1794243) (lf 7315693613) (lf 126454038577176))) (node (node (node (lf 92919001325701) (lf 138552693194836) (lf 92919001325701) (lf 92919001325701)) (lf 106114751783057) (lf 121510599237829) (lf 1153058410315284696)) (node (lf 117110136283283) (lf 139101174472891) (lf 68725987057741) (lf 3293453)) (node (lf 1319065) (lf 13758931077) (lf 59930162520133) (lf 3211601)) (node (lf 96768365985928) (lf 15906611405) (lf 7449927727) (lf 1925155)))) (node (node (node (node (lf 1089541) (lf 117659824472116) (lf 1089541) (lf 1089541)) (lf 4094009381) (lf 13893165199) (lf 59380607877168)) (node (node (lf 13892968591) (lf 15772467302) (lf 13892968591) (lf 13892968591)) (lf 33538661834773) (lf 999917878962176198) (lf 68727664771132)) (node (lf 17593863946260) (lf 12953575611) (lf 14832804045) (lf 3260711)) (node (lf 417827) (lf 118211393151111) (lf 61029808365639) (lf 3187075))) (node (node (node (lf 13221798021) (lf 15772155968) (lf 13221798021) (lf 13221798021)) (lf 4228259887) (lf 15101206733) (lf 2023603)) (node (lf 7674638256168252833928) (lf 135252682358950) (lf 136904298930389) (lf 8188182622)) (node (lf 10805797013) (lf 106115691421857) (lf 15101321431) (lf 3326259)) (node (lf 125905692565637) (lf 118761216049288) (lf 1925227) (lf 136349106503696))) (node (node (node (lf 891803995215036551) (lf 1925315) (lf 891803995215036551) (lf 891803995215036551)) (lf 16040452239) (lf 14430134419) (lf 16443547829)) (node (lf 46732801122323) (lf 9224227824150620029082) (lf 14967087323) (lf 3227907)) (node (lf 104464343318670) (lf 1614019) (lf 141302345474257) (lf 3162439)) (node (lf 15503581351) (lf 5436448837) (lf 68726792429645) (lf 138548666662936))) (node (node (node (lf 10268844169) (lf 14362173526) (lf 10268844169) (lf 10268844169)) (lf 106114751733905) (lf 9003002018649834406084) (lf 2056315)) (node (lf 99516071190661) (lf 106115557138605) (lf 12839492374438441861196) (lf 3227927)) (node (lf 10805780625) (lf 125908377247941) (lf 59930162274341) (lf 3178845)) (node (lf 385059) (lf 1695823) (lf 7449927727) (lf 12886278208))))) (node (node (node (node (node (lf 155653) (lf 15033761888) (lf 155653) (lf 155653)) (lf 1433773) (lf 7449731143) (lf 7449976937)) (node (node (lf 11611021453) (lf 126458870415456) (lf 11611021453) (lf 11611021453)) (lf 3557187603) (lf 9003002018649834291348) (lf 1007675)) (node (lf 14295670933) (lf 16980123837) (lf 15101305051) (lf 3195163)) (node (lf 15101075617) (lf 56630687883271) (lf 486445941139210276) (lf 3244383))) (node (node (node (lf 4630618117) (lf 15772057652) (lf 4630618117) (lf 4630618117)) (lf 11879686285) (lf 1712209) (lf 811059)) (node (node (lf 44533509529617) (lf 16912449643) (lf 44533509529617) (lf 44533509529617)) (lf 29140413874196) (lf 123709622509781) (lf 139104127525053)) (node (lf 972865490711117960) (lf 1564847) (lf 53332690034775) (lf 3260715)) (node (lf 55528894275589) (lf 14564253893) (lf 495452590436827174) (lf 98965710602256))) (node (node (node (lf 2617319431) (lf 14362001475) (lf 2617319431) (lf 2617319431)) (lf 4228243471) (lf 1728595) (lf 1859763)) (node (lf 1812127763) (lf 1531963) (lf 16711950553) (lf 141304224751809)) (node (lf 12684894357) (lf 869299194305052832) (lf 1843297) (lf 3162431)) (node (lf 1026919682631049348) (lf 1695949) (lf 1941739) (lf 105563317338136))) (node (node (node (lf 92918464454791) (lf 117661971955796) (lf 92918464454791) (lf 92918464454791)) (lf 35737416605713) (lf 46734814781461) (lf 2040055)) (node (lf 10182836929063844724740) (lf 35738221977645) (lf 9224371956933029675162) (lf 3326211)) (node (lf 1318945) (lf 55531042086981) (lf 9445746397715736690848) (lf 3162443)) (node (lf 97318121824393) (lf 7315628109) (lf 130307497500845) (lf 1597475)))) (node (node (node (node (lf 9518817198302440767492) (lf 1925288) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925295) (lf 4058707078566841466894) (lf 7449747505)) (node (node (lf 918828891648401540) (lf 138553498501216) (lf 918828891648401540) (lf 918828891648401540)) (lf 12550840499) (lf 51682885648454) (lf 1135045110511911098)) (node (lf 47830433718279) (lf 16980091053) (lf 123709890928845) (lf 3178789)) (node (lf 12953329809) (lf 14430101703) (lf 1099008066820260004) (lf 3228003))) (node (node (node (lf 9463472261) (lf 13087801408) (lf 9463472261) (lf 9463472261)) (lf 15906218149) (lf 53331750395921) (lf 2056437)) (node (lf 97316511015053) (lf 1098981675319574692) (lf 15101272279) (lf 9445872513899808129212)) (node (lf 972865490711117960) (lf 35738356162593) (lf 6510338127) (lf 3211569)) (node (lf 95119098552453) (lf 14027366537) (lf 1108012517094375590) (lf 116557896908816))) (node (node (node (lf 4764917767) (lf 15301640259) (lf 4764917767) (lf 4764917767)) (lf 12819243183) (lf 6107619411) (lf 16712114405)) (node (lf 10403094675) (lf 4228341811) (lf 9150593986187843240088) (lf 141304157634752)) (node (lf 990879889287708812) (lf 1153027620231053472) (lf 53332555735073) (lf 3309887)) (node (lf 11745435815) (lf 1695939) (lf 1941613) (lf 117657945423896))) (node (node (node (lf 11342520455) (lf 14227955796) (lf 11342520455) (lf 11342520455)) (lf 11215908654132681342992) (lf 46734747664404) (lf 2039929)) (node (lf 117108257235091) (lf 11658900736126696767532) (lf 68725718605909) (lf 3227913)) (node (lf 53330676293649) (lf 11953940561512599404548) (lf 106993846205060452603936802) (lf 3293515)) (node (lf 792726454291169416) (lf 14832738501) (lf 1957999) (lf 15301640227)))) (node (node (node (node (lf 1597575) (lf 12080144436) (lf 1597575) (lf 1597575)) (lf 3288703013) (lf 14027448463) (lf 60480388137008)) (node (node (lf 11745239183) (lf 136354743648356) (lf 11745239183) (lf 11745239183)) (lf 12550824083) (lf 122610110882003) (lf 68726792364093)) (node (lf 18143619768341) (lf 4362592303) (lf 15101305037) (lf 3326245)) (node (lf 123708011454617) (lf 14430036103) (lf 1099008066820014244) (lf 3342701))) (node (node (node (lf 13221601413) (lf 125357211287616) (lf 13221601413) (lf 13221601413)) (lf 8707709976289488437388) (lf 15101206735) (lf 2056439)) (node (lf 7674566190327676371080) (lf 1098981675319459988) (lf 14564384921) (lf 8255299647)) (node (lf 1532059) (lf 292768064666468384) (lf 123710025195735) (lf 3227955)) (node (lf 125905424130181) (lf 114362498449544) (lf 66527500755045) (lf 126453501706256))) (node (node (node (lf 13355786375) (lf 876611) (lf 13355786375) (lf 13355786375)) (lf 16040452263) (lf 14698586323) (lf 16980549845)) (node (lf 1220629) (lf 12685107355) (lf 6376087635) (lf 3162371)) (node (lf 14966841505) (lf 581699) (lf 53332488618016) (lf 3227973)) (node (lf 15503532199) (lf 1925339) (lf 8389501005) (lf 10201423896))) (node (node (node (lf 10268778629) (lf 123159664394326) (lf 10268778629) (lf 10268778629)) (lf 106114751766697) (lf 121510599237781) (lf 136905708437720)) (node (lf 10268876933) (lf 12685107381) (lf 68725718556749) (lf 3293455)) (node (lf 1319057) (lf 15369674949) (lf 59930162520101) (lf 3342673)) (node (lf 385069) (lf 14832738445) (lf 909391) (lf 16643981347)))) (node (node (node (node (lf 1409359877) (lf 123157382692916) (lf 1409359877) (lf 1409359877)) (lf 7315234853) (lf 16040845519) (lf 1007715)) (node (node (lf 927837190414786694) (lf 136354877866086) (lf 927837190414786694) (lf 927837190414786694)) (lf 29140480991253) (lf 1108007568621101266) (lf 68726725247036)) (node (lf 13745371906056) (lf 12953575599) (lf 16980353237) (lf 3326247)) (node (lf 811043) (lf 127007486173319) (lf 495453140528414790) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 136352327729216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719375) (lf 14027432081) (lf 2056419)) (node (lf 1204243) (lf 16510337202) (lf 123709622493337) (lf 8188182590)) (node (lf 10403094669) (lf 141300197744817) (lf 15101321423) (lf 3178813)) (node (lf 125906229436549) (lf 647245) (lf 893035) (lf 138548129792016))) (node (node (node (lf 1122313) (lf 16643981379) (lf 1122313) (lf 1122313)) (lf 8781505959783715618958) (lf 14698569875) (lf 16443416757)) (node (lf 29138736029701) (lf 1548349) (lf 14832853203) (lf 3252619)) (node (lf 122056529363086) (lf 1630403) (lf 9445746397716005191888) (lf 3211591)) (node (lf 127005338427527) (lf 6241787981) (lf 68726792429613) (lf 1376291))) (node (node (node (lf 11342585993) (lf 15772336214) (lf 11342585993) (lf 11342585993)) (lf 864788446912544936) (lf 8117540287063797563540) (lf 1024123)) (node (lf 117108257235077) (lf 12953559221) (lf 12839492372788973043788) (lf 3277079)) (node (lf 12953329817) (lf 125908377182341) (lf 486445941139456068) (lf 3277149)) (node (lf 483375) (lf 5436465223) (lf 131407143362735) (lf 1376323))))) (node (node (node (node (node (lf 155655) (lf 15302197348) (lf 155655) (lf 155655)) (lf 1532077) (lf 5302181903) (lf 7449976913)) (node (node (lf 13758505101) (lf 15033262176) (lf 13758505101) (lf 13758505101)) (lf 3959840787) (lf 1761367) (lf 16980599003)) (node (lf 117110136283269) (lf 12685058221) (lf 139103053766869) (lf 3244315)) (node (lf 10805780625) (lf 12027736550504854511682) (lf 130307497681061) (lf 3318163))) (node (node (node (lf 2483200005) (lf 136351522422836) (lf 2483200005) (lf 2483200005)) (lf 15906250925) (lf 6510223439) (lf 679987)) (node (node (lf 1771031555610981269512) (lf 16913358972) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 32988905898004) (lf 14564384981) (lf 9445872513900345131228)) (node (lf 118757994471572) (lf 1581121) (lf 6510338139) (lf 3309867)) (node (lf 10773132750418740527108) (lf 14564335815) (lf 131407143297191) (lf 105562780467216))) (node (node (node (lf 4764803079) (lf 14362894422) (lf 4764803079) (lf 4764803079)) (lf 7449600047) (lf 5839167571) (lf 1728691)) (node (lf 3422740499) (lf 4228358203) (lf 15101272217) (lf 141304224555201)) (node (lf 14832279693) (lf 1153027620231151792) (lf 53332690051153) (lf 3211583)) (node (lf 1368103) (lf 1679555) (lf 1958123) (lf 10201096216))) (node (node (node (lf 9731907719) (lf 123159530176596) (lf 9731907719) (lf 9731907719)) (lf 4362477613) (lf 51132995510293) (lf 16577781975)) (node (lf 10182981044251920580612) (lf 68723839311925) (lf 1810525) (lf 3350935)) (node (lf 35736342700049) (lf 46734412128261) (lf 9445746396616225063072) (lf 3195211)) (node (lf 97318121808009) (lf 14027432133) (lf 139104127393965) (lf 14227767331)))) (node (node (node (node (lf 1106053) (lf 16644374648) (lf 1106053) (lf 1106053)) (lf 1925307) (lf 14027448519) (lf 7315529777)) (node (node (lf 1216014783430647814) (lf 126459138850916) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12148170899) (lf 51682885648406) (lf 2072701)) (node (lf 1252013892092182534) (lf 9298023808194401697964) (lf 139103322218709) (lf 3195173)) (node (lf 15100813457) (lf 15503843527) (lf 1062975421309026468) (lf 3309923))) (node (node (node (lf 11074084997) (lf 116561118134336) (lf 11074084997) (lf 11074084997)) (lf 12684992653) (lf 5436448785) (lf 2007267)) (node (lf 97316510998665) (lf 1098981675319574676) (lf 136904298930391) (lf 9335178535360133824700)) (node (lf 155037179535378) (lf 35738221944865) (lf 6376087639) (lf 3309873)) (node (lf 125905692598437) (lf 14564237449) (lf 1108016365720617126) (lf 117657408552976))) (node (node (node (lf 4765048839) (lf 15302418532) (lf 4765048839) (lf 4765048839)) (lf 16040468655) (lf 5839151123) (lf 16712114389)) (node (lf 14161191059) (lf 8254906427) (lf 6376104027) (lf 1157563659344150720)) (node (lf 990895282853200020) (lf 1153027620096835744) (lf 53332622934096) (lf 3326271)) (node (lf 96218610196615) (lf 1794255) (lf 8389501029) (lf 123155503644696))) (node (node (node (lf 92918464454789) (lf 15772319828) (lf 92918464454789) (lf 92918464454789)) (lf 106114751783081) (lf 414377900465750036) (lf 1153058410315284696)) (node (lf 12147925139) (lf 106115557187765) (lf 53332555767885) (lf 3293449)) (node (lf 1297089471455625232) (lf 14295867589) (lf 15504023779) (lf 3342667)) (node (lf 92919873962120) (lf 15906480325) (lf 909415) (lf 15435874339)))) (node (node (node (node (lf 1597587) (lf 13087703092) (lf 1597587) (lf 1597587)) (lf 4094042157) (lf 14966972615) (lf 60480387940400)) (node (node (lf 13892722831) (lf 138553766936676) (lf 13892722831) (lf 13892722831)) (lf 1482805) (lf 119311441748167) (lf 68727664902236)) (node (lf 13745439023113) (lf 1432179870104240174) (lf 16980386013) (lf 3211559)) (node (lf 303139) (lf 15503777927) (lf 1892455) (lf 3285391))) (node (node (node (lf 11074183301) (lf 126456722931776) (lf 11074183301) (lf 11074183301)) (lf 1433647) (lf 14027448465) (lf 2023651)) (node (lf 7674638256168252850316) (lf 16577454247) (lf 136903762043033) (lf 8255168575)) (node (lf 1794203) (lf 35738289045536) (lf 15101321435) (lf 3277107)) (node (lf 99517413499013) (lf 118760544960648) (lf 8121032807) (lf 9664552976))) (node (node (node (lf 11208351879) (lf 1925187) (lf 11208351879) (lf 11208351879)) (lf 12819226767) (lf 14295916691) (lf 16980549813)) (node (lf 29138736029715) (lf 12819325083) (lf 8255168603) (lf 3187075)) (node (lf 14966546575) (lf 680003) (lf 141302345490649) (lf 3293509)) (node (lf 127004935774343) (lf 1053962173398220994) (lf 8389500973) (lf 15771828248))) (node (node (node (lf 11342520453) (lf 125358687682646) (lf 11342520453) (lf 11342520453)) (lf 97318390276241) (lf 119311307415701) (lf 140754200477912)) (node (lf 12147957909) (lf 139100906021045) (lf 12839366271999406669900) (lf 3178773)) (node (lf 1581217) (lf 14295801989) (lf 55531981545509) (lf 3162451)) (node (lf 368675) (lf 15906480269) (lf 909359) (lf 16912449571)))) (node (node (node (node (lf 2483101701) (lf 125356405981236) (lf 2483101701) (lf 2483101701)) (lf 7315365933) (lf 14966972559) (lf 1007699)) (node (node (lf 1187857) (lf 138553901154406) (lf 1187857) (lf 1187857)) (lf 33538661720085) (lf 1108004270019068102) (lf 141304224768237)) (node (lf 17593863946248) (lf 1581247) (lf 16980353229) (lf 3162411)) (node (lf 1351717) (lf 127008023044231) (lf 495453140528414758) (lf 83572547584016))) (node (node (node (lf 1105927) (lf 138551351017536) (lf 1105927) (lf 1105927)) (lf 7449485359) (lf 123709085556881) (lf 2056403)) (node (lf 1543675923) (lf 16510238886) (lf 16711885013) (lf 8188051518)) (node (lf 12684845205) (lf 141300197744801) (lf 14967070935) (lf 3277117)) (node (lf 810742502202318980) (lf 745549) (lf 909419) (lf 10200834072))) (node (node (node (lf 13745036271623) (lf 16644595832) (lf 13745036271623) (lf 13745036271623)) (lf 1450033) (lf 8043744303020015894674) (lf 9298276040562678857908)) (node (lf 46730922074117) (lf 35738222026805) (lf 14832853147) (lf 3260675)) (node (lf 122058542678170) (lf 1728707) (lf 8302034753247350751392) (lf 3227975)) (node (lf 15503515783) (lf 7315529805) (lf 110016824868412175078228012) (lf 12080021539))) (node (node (node (lf 11342651529) (lf 136353804124246) (lf 11342651529) (lf 11342651529)) (lf 864788446912544912) (lf 9003002018649834406036) (lf 8389615707)) (node (lf 117110136316053) (lf 139101174472885) (lf 12839492374438441812044) (lf 3293463)) (node (lf 15100813465) (lf 8412670172895966150788) (lf 486445941139456036) (lf 3293533)) (node (lf 483363) (lf 6376005711) (lf 131407344877774) (lf 1597608))))) (node (node (node (node (node (lf 548871) (lf 15436415078) (lf 548871) (lf 548871)) (lf 1925293) (lf 7449862223) (lf 7449976881)) (node (node (lf 11610988677) (lf 15772418144) (lf 11610988677) (lf 11610988677)) (lf 11289668610479358230546) (lf 52232641470535) (lf 16980598971)) (node (lf 7822230218758660702340) (lf 139100905971885) (lf 14832853205) (lf 3244321)) (node (lf 12953329817) (lf 12027664488512300269574) (lf 130307497435301) (lf 3342687))) (node (node (node (lf 4630683653) (lf 138550545711156) (lf 4630683653) (lf 4630683653)) (lf 12684992677) (lf 5436465169) (lf 67076786634802)) (node (node (lf 2951695233922430500872) (lf 138555109113976) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 103915996881045) (lf 136903762043093) (lf 9445872513900345131196)) (node (lf 118757524668552) (lf 35738356260913) (lf 53332690001999) (lf 3326251)) (node (lf 10773348923200854310916) (lf 14027382921) (lf 1108016365720846534) (lf 9664225296))) (node (node (node (lf 1543626759) (lf 15033172035) (lf 1543626759) (lf 1543626759)) (lf 4058562945784431820814) (lf 6107603027) (lf 9224480056518695862450)) (node (lf 5570224147) (lf 4094124083) (lf 136904298930329) (lf 141303956119745)) (node (lf 14832607373) (lf 1153027620231151776) (lf 53332690051105) (lf 3244351)) (node (lf 56628003266567) (lf 1794253) (lf 1925347) (lf 13087473688))) (node (node (node (lf 92919001325703) (lf 125358553464916) (lf 92919001325703) (lf 92919001325703)) (lf 3288702993) (lf 50583239802948) (lf 2023655)) (node (lf 10268876947) (lf 68723839311917) (lf 53332555817045) (lf 3178761)) (node (lf 53328528744465) (lf 55531042021381) (lf 1859683) (lf 3244363)) (node (lf 792726454291169416) (lf 14832771277) (lf 1067481769849749676) (lf 14362001443)))) (node (node (node (node (lf 1597573) (lf 16912810108) (lf 1597573) (lf 1597573)) (lf 128655344124076) (lf 14966989007) (lf 7047094321)) (node (node (lf 9731956871) (lf 15301697636) (lf 9731956871) (lf 9731956871)) (lf 1532083) (lf 47834259308566) (lf 68727732019293)) (node (lf 1252047976952643590) (lf 1564735) (lf 15101305045) (lf 3227941)) (node (lf 15101075617) (lf 13893165191) (lf 1099004218327990436) (lf 3178861))) (node (node (node (lf 13221568645) (lf 117660629778496) (lf 13221568645) (lf 13221568645)) (lf 15906349229) (lf 6510223377) (lf 2007251)) (node (lf 114910844559501) (lf 1098977826827436180) (lf 123709622509721) (lf 9445872510601273245884)) (node (lf 155037179789339) (lf 35738289143856) (lf 6376054863) (lf 3326257)) (node (lf 99517145063557) (lf 118761216065732) (lf 9076870067985174806694) (lf 123154966773776))) (node (node (node (lf 2582715319200744800263) (lf 15435874371) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 12819226791) (lf 102157552558725185994768402) (lf 16712114357)) (node (lf 14161240211) (lf 4501284810151336230938) (lf 6241869907) (lf 141304157438144)) (node (lf 990895282853200012) (lf 1597507) (lf 53332622934048) (lf 3350935)) (node (lf 127005338443943) (lf 1925327) (lf 7315693645) (lf 125354526933016))) (node (node (node (lf 9731907717) (lf 136353669906516) (lf 9731907717) (lf 9731907717)) (lf 97318524493969) (lf 50583239688212) (lf 140754200477940)) (node (lf 14295408787) (lf 12953559227) (lf 68725987057749) (lf 3326217)) (node (lf 1297089473536073744) (lf 15369609413) (lf 1876069) (lf 3178833)) (node (lf 96768366002312) (lf 13758931085) (lf 7449927759) (lf 876579)))) (node (node (node (node (lf 106662426886276) (lf 116560312827956) (lf 106662426886276) (lf 106662426886276)) (lf 7315267629) (lf 16040714439) (lf 60480119504944)) (node (node (lf 11745222791) (lf 15435915366) (lf 11745222791) (lf 11745222791)) (lf 33538661834789) (lf 9076798002144061571270) (lf 68727664902204)) (node (lf 18143619751945) (lf 12953575611) (lf 139103053717709) (lf 3227943)) (node (lf 319523) (lf 127008023109831) (lf 61029942616135) (lf 3252619))) (node (node (node (lf 13221666949) (lf 12885778496) (lf 13221666949) (lf 13221666949)) (lf 3288719399) (lf 123709085573265) (lf 2023635)) (node (lf 7674638256168252850312) (lf 12752142502) (lf 15101272277) (lf 7449862207)) (node (lf 12550627475) (lf 35738154827808) (lf 123710025162959) (lf 3309875)) (node (lf 125906229502117) (lf 118761216065672) (lf 8121032805) (lf 15771762704))) (node (node (node (lf 13356032135) (lf 1597547) (lf 13356032135) (lf 13356032135)) (lf 16040583343) (lf 14698602707) (lf 16443547861)) (node (lf 46730922074131) (lf 16845889723) (lf 4501428942933745877018) (lf 3195139)) (node (lf 14966841499) (lf 811075) (lf 123710025113761) (lf 3342661)) (node (lf 11745419399) (lf 1679437) (lf 7315497005) (lf 136349643374616))) (node (node (node (lf 92919001391241) (lf 126458199326806) (lf 92919001391241) (lf 92919001391241)) (lf 106114751766673) (lf 134705007206549) (lf 140754200461528)) (node (lf 14295441557) (lf 16980091067) (lf 12839492374438441861204) (lf 3211543)) (node (lf 1843361) (lf 15369543813) (lf 57731139018789) (lf 3227987)) (node (lf 483373) (lf 8707854109071898083468) (lf 7449927759) (lf 12080971828)))) (node (node (node (node (lf 4630585349) (lf 126455917625396) (lf 4630585349) (lf 4630585349)) (lf 11879686309) (lf 16040714383) (lf 1007667)) (node (node (lf 26940249612297) (lf 16643981419) (lf 26940249612297) (lf 26940249612297)) (lf 32988906012708) (lf 1108007568621101254) (lf 141304224653533)) (node (lf 17593863929864) (lf 12953575599) (lf 9298167940976811344076) (lf 3195179)) (node (lf 29140078338053) (lf 8486466157489704943750) (lf 468430992672604198) (lf 9663963152))) (node (node (node (lf 1006706695) (lf 14227767363) (lf 1006706695) (lf 1006706695)) (lf 4228243495) (lf 15101206673) (lf 2056371)) (node (lf 3422724115) (lf 16510337190) (lf 14564368537) (lf 7382745150)) (node (lf 12684845197) (lf 141300197728433) (lf 14967038159) (lf 3309885)) (node (lf 1026915284316102788) (lf 745551) (lf 876643) (lf 11275534360))) (node (node (node (lf 13745036271621) (lf 16912449603) (lf 13745036271621) (lf 13745036271621)) (lf 4362477615) (lf 1744981) (lf 16712130791)) (node (lf 46732801155093) (lf 68723839311931) (lf 14967070875) (lf 3293443)) (node (lf 999903581619568782) (lf 1859779) (lf 9445746397716005191840) (lf 3293511)) (node (lf 1035923583082487942) (lf 6241755205) (lf 139104127590605) (lf 12885426211))) (node (node (node (lf 1207006484530044932) (lf 138552827412566) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 1466419) (lf 9002984002601856041108) (lf 8389615675)) (node (lf 12147925125) (lf 12953559213) (lf 123709890978005) (lf 3326231)) (node (lf 12953329809) (lf 1630279) (lf 468429893160960036) (lf 3342685)) (node (lf 876603) (lf 7449747535) (lf 131407344877742) (lf 14228455508))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22a61c085270915 0xafa455c51b0d59 0xaca15bc2b70c72 0xc14154c2a90c62) (w 0xaea0dac0ff036a 0x6bc15442b38512 0x19ec35e42bf81fe 0x22be222848c915b)) (q (w 0x22c634a861d08cd 0x22a459c61d0d79 0x196c1be43ef87de 0x18ac35548b58cb2) (w 0x37c15046ab8d5e 0x22de17d82ac8d5f 0x16362c6862d0b25 0x1b4c36a870b034d))) (q (q (w 0x78c1a145938016 0x18e432185a883c7 0x22ee2f686ba9173 0x22f629d853507a9) (w 0x11ea45fc6250919 0x11f223dc4830c5e 0x194c35284838c7a 0x230e22284689183)) (q (w 0x231609880ed0291 0x126624c8637093d 0xab224fc5370716 0xdd423f48c78c52) (w 0x1e5438c48c9820a 0x1b0c36088308e33 0x222c363883c9197 0x5f409448cb9196)))) (q (q (q (w 0xc6418f820e919b 0x23460bd8128919f 0x205a469c5690b35 0x21ba46ac825097a) (w 0x1f2246bc4c9097e 0x236646b87d7097a 0x236e26484c51111 0x236c3eb84c30f99)) (q (w 0x19dc314867491bb 0x19de3cd87648ceb 0x19b246fc4450915 0x12fc43248e18c92) (w 0x16d430b48e3898a 0x1314259887291cb 0x5f4468883091cf 0x74c2d548e98252))) (q (q (w 0x1fe441a83910cca 0xe442d548eb905e 0x23be33482ba91db 0x1ae2478c3910939) (w 0x14e424d48f38cf6 0x23de30e86b891eb 0xdb423c48f98916 0x23f6222846a91f7)) (q (w 0x1aea47fc4c51061 0x224410749018cf6 0x1262481c1a90362 0x1a1c16c49058726) (w 0x24262d98880920f 0x4a2381c79b0e05 0x1bdc086490b82e2 0x243e0b88158921b))))) (q (q (q (q (w 0x83a488c1710241 0x1324412491384e6 0x245e1b6847a922b 0x1ab248cc17102b5) (w 0x172c356491b87ea 0x187c35c491d89ca 0x193c3248826923f 0x248e33186729243)) (q (w 0x1b8437e49259242 0x1bf6115820e8dc3 0x249e324865310dd 0x24a632a8653102d) (w 0x1daa495c5b70c31 0x8041e087250f0a 0x24be0e882bc925b 0x3c4498c28d0559))) (q (q (w 0x101420488f89267 0x102618782ba880b 0x1c9a49ac2fd0d51 0x11f2393c2010dca) (w 0x74415b493788a2 0x1aa249dc31d1273 0x83a49ec3090caa 0x5c4091493f8d0e)) (q (w 0x1be63cb86f89283 0x250e07a80f7102d 0xaf24a2c5ed0d7d 0x194c23e49478c62) (w 0xeda4a5c51b1293 0x1bfa4a6c3b507ca 0x253e08686ff8dca 0x5a4a8c21f041d)))) (q (q (q (w 0x132443e485d90ba 0xe4c24e49538966 0x255e2db87ce92ab 0x3424acc131002d) (w 0x3bc4adc2910262 0x257e33385ac92bb 0xada4b0c3090559 0x13bc3ec49638396)) (q (w 0x259e18e82ba92cb 0x25a640d81931021 0x1ffa4b5c6450939 0x14e424c496d81ee) (w 0x25c634086bc92df 0x25ce31b86450579 0x8024bac62508d5 0x7540f747258e4a))) (q (q (w 0x25e631886a492ef 0xaf24bdc8b30919 0x19544b0497d8cd2 0x146448b49618512) (w 0x260603c812292ff 0xee24c1c1d31001 0x4aa4c2c42300b6 0x74c3ff498781e6)) (q (w 0x105426f85409313 0x163a26fc16102b2 0x1894150498b86e6 0x263e3cb86d8931b) (w 0x17a24c8c00b0e42 0x264e2c4858f0456 0x17a4112822b03e1 0xbd4183820e932b)))))) (q (q (q (q (q (w 0x2c4c7876685eb 0x1e5c3b3498f8782 0x266630d857c932f 0x122a4cdc2db0d2d) (w 0x1424271499d8a52 0x177c2c4499f826a 0xa4c34386469343 0x268e04280b28527)) (q (w 0xbde17b830b041d 0x1b8a4d2c03707ed 0xa3406846e38dca 0x119c310857a8dcb) (w 0xc84113820e934f 0xa2415982af055a 0x26ae14786469353 0x24c24d6c3610b11))) (q (q (w 0x3b44b0493181da 0x26c6147820e935f 0x1a524d9c0ff12c1 0x19ec34c49b58cf6) (w 0x26e60ce82a2936f 0x19b24ddc1690a9d 0x26fe32689bd897a 0x1a5a4e0c2e5066d)) (q (w 0xbfc46749c38baa 0x27160ba834d0696 0x19ba4e3c42f0aa1 0x1b6400549c98c9e) (w 0x192c2c446d98db6 0xa8c31284688db7 0x93c12483489397 0x273e099815c939b)))) (q (q (q (w 0x1a624e8c52911bd 0xf8434a49d385ca 0x7644d882ba93ab 0x276614482aa93af) (w 0x53a0e7c1cf041d 0x264410049db8266 0x27760db89d89323 0x37c4efc61f0541)) (q (w 0x1fdc4e9c9d305ca 0x1c8410049e18ff2 0x11a430e86948e43 0x279630d857a93c7) (w 0x83a3b3c7670781 0xbcc10749e785da 0x27a641c82f3860a 0x27ae233861d0d31))) (q (q (w 0xa4a4f6c13509c5 0xd4156429388b2 0x27c611382ac93df 0xb624f9c0df0545) (w 0x17842c549f58266 0x27e61b0846a93ef 0x2a4fdc61f0d79 0xd0a369c6d50da6)) (q (w 0x37c46146d5863a 0x27ca4ffc4ef13fb 0x153a500c1950332 0xd842334a038a42) (w 0x281e0bf8342940b 0x2742504c1d30ff1 0x4d41ea4a0b86fe 0x283e14782d8941b))))) (q (q (q (q (w 0x260e1c88a0b1305 0x19ba505c65f0cdd 0x260c4c44a118c92 0x262625e86729307) (w 0xaea509c37b0b1d 0x36c08f4a158c62 0x2866098814c942f 0x1a6250dc0830169)) (q (w 0x1c0250ec2a10c3e 0x2044ac47018f32 0x11d42388151029a 0x193432f898888e3) (w 0x25661bd847a88eb 0x191a50fc5291001 0x2572510c4550522 0x11d44c1495d88aa))) (q (q (w 0x288e26486729307 0x1306260864d0ce5 0x19d2512c51b08f9 0x5c40924a278992) (w 0x28ae065815a9453 0x288a516c5cd0d29 0x114424d4a2f8cbe 0x175417486969463)) (q (w 0xf0433b87809467 0xb4e169830c8cef 0x4aa51ac2510135 0x28e62648a3780fa) (w 0x193c3394a3b82e2 0xbe617c89e6947b 0x28324f3c4c31005 0x22f40b0815d0832)))) (q (q (q (w 0x14e42ae4a0d86b6 0x29062e58612947f 0x2622521c6230af9 0x129c33949898c9a) (w 0x18842cd4a458c9a 0xaaa524c48f148f 0x894353863f043e 0x293604980b69497)) (q (w 0x16aa527c5ed0d71 0x2762528c65f0ada 0x14cc24b49ef93de 0x116424e4a5388ae) (w 0xbe252bc66914ab 0x83a52cc2fd114a 0x167252dc2ef05fe 0x130c3394a5d8ad2))) (q (q (w 0x298602b82bc94bf 0x1802531c19d0551 0x17e44964a65882e 0x13942ad4a678bee) (w 0x29ae2b685a894d3 0x25cc15d824f03bd 0x17b452e4a6d8c8a 0x29c62f6859c94df)) (q (w 0x1592539c61b0b35 0x29de2888a758872 0x22f2236c36308d9 0x164245ec8151046) (w 0x14e42b14a79854e 0x29f6289856494f7 0x29fe29985030abd 0x1a5a540c073130d))))))) (q (q (q (q (q (q (w 0xdfc2d74a838b9a 0x2a1e272847a950b 0x197c544c64b0ce5 0xd3413b88ce9517) (w 0x24c12d4a8d868e 0x2a3e0ec82b884b7 0x28c2548c5150d51 0x17ac2d34a318946)) (q (w 0x2a56099814c9527 0x21a254bc6a71149 0x92c4a84a998bda 0x2a6e02985aa92a3) (w 0xaaa531ca630b05 0x162c54ec62d0c86 0x1b8e371800a953f 0xaf2550c0510579))) (q (q (w 0x24c0b04aa383ba 0x2a9e04780b6954b 0x2aa632c81bb055d 0xaf2555c2530571) (w 0x93e14482b3049e 0xaca556c667151d 0xe541db4aaf8cce 0x27c64f882ae9563)) (q (w 0x714559c30f056d 0x184a55bc6bf156b 0x9440b04ab98bda 0x54255dc323056e) (w 0x15a42cf4abd8062 0x172c33c86ac957f 0x2b0e10f827a9583 0x10824d4c24f1351)))) (q (q (q (w 0xdcc0df4ac5812a 0x2c2563c2af08fe 0xd2a564c05100aa 0x11f2565c183119e) (w 0xbc41074acd8a1a 0xdfc5494acf8602 0x2b4618e82b69527 0x1d4a569c4c30ce9)) (q (w 0x265e1b583c1132e 0x6fa56ac5cd0ba6 0xfba56bc0310452 0x15451a43ef8066) (w 0x1a2e2e4868a946b 0xe7a2fec5c50bf9 0x17142ff439f86b6 0x11761ae845c8bff))) (q (q (w 0x22d21bec35906f9 0x12ac24f48b586b2 0x18062e28600893f 0x17a22f3c5c30bcd) (w 0x193c4ec45e98b86 0x2b6e33182b295b3 0x291256ec6631391 0x17145324a458cc2)) (q (w 0x2b7e07a88b694cb 0x231a2eec5bb0bb9 0x65c0e448c78c72 0xa1e0cc82868393) (w 0xdaa227c355089d 0xd4c1c3436b86a2 0xe161a98384870f 0x6921c4c3530711))))) (q (q (q (q (w 0xd441b441a5832a 0x15ae2df856a86d3 0x25da0d3c195034d 0x195c4c5497780d6) (w 0x27de32889f69317 0x2852509c6571425 0x197c52f4a158cc6 0x2b8e314894695c3)) (q (w 0x275a525c3071495 0x170c4ca49d78cce 0x28360bb8a0c932b 0x29ba546c17f1519) (w 0x18dc5364ae58b62 0x11b6279846c94db 0x2b52202c52f0809 0x16f45334ad58b76))) (q (q (w 0x11c61ac847094cf 0x2a2c9c1950b25 0x1b5c00546df8dbe 0x2e36e800a8daf) (w 0x80236ec71d0401 0x1c8c100471d8e3e 0x1c7e39982868403 0xa1a391c735050d)) (q (w 0x1cdc14347318e62 0xa1e39c82868e67 0xf0239ac7630781 0x1da41e047378eca) (w 0x1d8e3b583c08e73 0x113a1e0c76d0781 0x1dd422747658eee 0x1da63c5856a889f)))) (q (q (q (w 0x15aa3b5c78d0ad5 0x1e643a1456b8f12 0x1d663cc87588e87 0x1cd236ec7990db9) (w 0x1e6422747358f32 0x15ae3cc856a889f 0x1b5a386c79b0e19 0x1e6c38e46d78f36)) (q (w 0x1cc63cd87308e3b 0x1baa39bc79b0e6d 0x1e5c38746eb8f2e 0x1c5e3cb87168e1f) (w 0x1d723a9c7970ea5 0x1e5c38f475d8f2e 0x1d963cb87648e3f 0x2a3b4c7970ed1))) (q (q (w 0x1e54100400b8f2a 0x1ce63ca87388403 0x1bc2376c7850dd9 0x1e1437946f18f0a) (w 0x1d563c287548de7 0x1df23afc7850ebd 0x1e1436f476d8f0a 0x1d8e3c287628dbf)) (q (w 0x1c4a3a6c74f0e99 0x1d3c38d47138e9e 0x1bbe3a786ee8e37 0x1c223a0c74f0e81) (w 0x1d3c39747098e9e 0xa1e3a782868e5f 0x5a3a7c859002d 0xd7400b43cb8796)))))) (q (q (q (q (q (w 0xd661ac801686bb 0x5a3bac7e3002d 0xd3c00b477790ae 0xd6e1ad8016869f) (w 0x5a1afc35f002d 0xf4400b43c5878a 0x1df63fe801687a3 0x5a3c2c84d002d)) (q (w 0x20ac00b47899082 0x1e3643080168f17 0x5a3cac845002d 0x1f1c00b479790a2) (w 0x1e6e42480168f33 0x5a3e3c815002d 0x541ea40178f52 0x3e00783d4802b))) (q (q (w 0x1daa009c01307a9 0x66c2b543d58336 0x1da60cd87688ad7 0xada3b5c6551495) (w 0xd4456a47a993ae 0x11c60b984708fc7 0xd723fec6230545 0x11f423d845506ea)) (q (w 0x264240ac6530a1a 0x2172415c2830502 0x22840078013002a 0x211633385aa9083) (w 0x2adc52e484983a6 0x8bc354484d8bda 0xfb431e88518bce 0x2304329847d08f6)))) (q (q (q (w 0x70a42cc50d10af 0x7544bb81ed043e 0x23062f6881e90c3 0xaba4ebc2690669) (w 0x16dc40e4a4b835e 0x2b562db8894956f 0xd72573c5b710cd 0x1a92574c97303a2)) (q (w 0x74c2d4485190a2 0x2bb618d834a95d7 0x2bbe3348ac90579 0x19e42d785eb0d75) (w 0x1d441b44af18c76 0x2b5e56b815095e7 0x186c34a4af58552 0x111c4c74af78afa))) (q (q (w 0x6742bf4af98892 0xfc411585e695f7 0x18e435386a90556 0x25d41504afd8c66) (w 0x1aa4112893e95ff 0x9c4107493f8d56 0x14944b84b0184ee 0x109421483c092e3)) (q (w 0x2c162e783c09607 0x1ae2583c0ed0f11 0x2c2e5818b098d02 0x2c22586c5cf0c21) (w 0x247430c4b098a4a 0x16f4309491d8aa6 0x115c4cf4b0f8b76 0x3424cfc6850a7a))))) (q (q (q (q (w 0x3b4098828d08b2 0x228458087b89623 0x43c00586fa9627 0x1d8c3c885dc962b) (w 0x2c5e14489668f23 0x34c2354b198cd2 0x2c7627384669637 0x2c7e27385250a9d)) (q (w 0x1aa2590c5710c4d 0x25405a4b238d0e 0x6fe10f81be964b 0x11f2593c1730f49) (w 0x2cae0818b29894a 0x166a596c51711f5 0x2cc62b48b2f8bda 0x3c00980150f15))) (q (q (w 0x2cd62bc86189667 0x2b063088ac10d71 0x2cde040806f0171 0x11a2553c065154d) (w 0x172c3084b3989ca 0x2cf634183149677 0x10d405c4b3f8e9a 0x204037800f1683)) (q (w 0x2d1604180b09687 0x10a42a94b47811e 0x16ec2de86109693 0x66c2be87ea9697) (w 0x17b43084b4d832a 0x217c2e6857a969f 0x2d461a883571096 0x228a5a9c4ef0aa5)))) (q (q (q (w 0x2d562dd85c10d2e 0x219c5abc67b1505 0x13bc57b4b5990e2 0xfc41194b5b8b9a) (w 0x2d7e2e0869496bb 0x2cae228865b1655 0x12625b0c2c50d75 0x19fc34c4b638a7e)) (q (w 0x2cdc553885c96cb 0x232632d88c896cf 0x2da611c823d0d75 0x2dae1aa835108cd) (w 0x2db611c823d0d7d 0x1dba5b7c2890561 0xe4424b476f8e6a 0x1b8c3ab4b718cca))) (q (q (w 0x2dce1a8802706d2 0x126a5bac2890559 0x96a5bbc451094a 0x16fc2be425b8646) (w 0x1c7e38f872096f3 0x16ec5af4b7b8596 0x17641b189a696bf 0x2dfe16f8b6496fb)) (q (w 0x17641ec89e50d29 0x2e0e025859e9703 0x2e1611e823714b9 0x11a4237836315f1) (w 0x101c2cd4b8796d6 0x2dd25c5c4011713 0x2e0a5c6c65505fa 0xbf44ec4b838092)))))))) (q (q (q (q (q (q (q (w 0xf8c2c14b8f8caa 0x35c27d4b9187be 0x1d9c39c86d90ef6 0x133c060844e9727) (w 0x1144594444f88c2 0xac431f86a89653 0x17042de86b8972b 0xc4434186bc972f)) (q (w 0x2e6e1f1857a9733 0x21c25cac6551729 0xe442d34b9d8cb6 0x2e862b48b82973f) (w 0x1aa418782db0661 0x2e962e586a49747 0x14ac2a883ff0d71 0x2de62dd8b78974f))) (q (q (w 0x2ea62ed82150d2d 0x189a5d5c3110661 0x2eb634785738ae6 0xd624f2c9e50d2d) (w 0x26645d44baf8072 0x3c43c24ba98bb6 0x35c06384689763 0x5400987849767)) (q (w 0xf642334bb5801e 0x114425288f0976f 0x2e7632a8b9c9773 0x12025ddc6690565) (w 0x2b5c5b74bbd8206 0x2efe18786bc95af 0x126a599c8391665 0xf744d34bc18c8a)))) (q (q (q (w 0x2340524bc387b2 0x2f1617d8b74811b 0x1aea5e3c52b0d79 0x50405a4bc98d06) (w 0x2f3600a835a9797 0x2eaa4c8c2e71321 0x4c3ca4bab85be 0x2f3e43d8015001e)) (q (w 0x2b1a5b3c17316cd 0x196c14680f113e2 0x19a44aa48c99192 0x2f465cc892c958f) (w 0x1ab25e9c44708cd 0x40c5ba4bd58d0e 0x2dc25ebc65b05f6 0xeda5b8c4a508a2))) (q (q (w 0xff42a74bd98722 0x14ac292876297b7 0x14ac292876697bb 0x2c762238b1c97bf) (w 0x2f8622884a708f9 0x154a5f1c4ef0a9d 0xdfc250442b8856 0x128432085aa97cb)) (q (w 0x13bc2e689a697cf 0xe2c1c98bcc934f 0x2fa61ec857a979b 0x1a525f5c3710771) (w 0x14fc24b4bed8cfa 0xdf41da4bef8716 0xbc1d74bf1929a 0xdf41d74bf3876e))))) (q (q (q (q (w 0xdc421d83b097eb 0x19ec45d437180de 0x2fe622c835c97ef 0x173435c85470d29) (w 0xc8c5474bfb8cf6 0x40c17982ac97fb 0x3006208860097ff 0xcd2601c4230aa5)) (q (w 0x2dac41f4c05970a 0x2e2e5c58550980f 0xd72604c04d070d 0xd8c4584c0b8726) (w 0x2f6c2a945d98bb2 0x2f6e02d81ea9163 0x30361ff83fb0b35 0xac05a4b8b9716))) (q (q (w 0x98c19b402b816e 0x303e0e582b884c7 0x11ba608c21b0349 0x1a5a609c36701ba) (w 0x12d43384c1585ca 0xbf415646718cc2 0x2c37d810c982f 0x306e07a82ac9833)) (q (w 0x14ec2b1c4330ac5 0x307e2f688f2983b 0x2ca610c6c111c1 0x10541cf4145828a) (w 0x30962e686129847 0x3a4613c0690ef9 0x309a614c1250252 0x2a04092812901ce)))) (q (q (q (w 0x30b61c88a569857 0x30be03980f90255 0x2a8a618c50d08f5 0x17344f24aa38cce) (w 0x30ce2e5858c93cb 0x279254dc0511535 0x173434d49e585ca 0x16dc4024c3585ca)) (q (w 0x75e0eb82b6986f 0x15c12985a503bd 0x21c07981508b4b 0x30e64b9849c810f) (w 0x30ae61581850f41 0xd7261dc42f0c31 0x10bc2a94c3d80d2 0x3106146877c987f))) (q (q (w 0xeca621c5211209 0x1d441b54c458846 0x16d44034c478da6 0x312e2f086ac9893) (w 0x100c2fa86831259 0x313624586bf0d7a 0xab204dc09b02c1 0xbfc1a14c4f8cb6)) (q (w 0x314e45c82b898a3 0x315607380f30ef9 0x315e2d389830b51 0x1df2555c2571555) (w 0x3c43be4c5981da 0x7745284c5b820a 0xbbc58089c494a3 0x317e06f846898bb)))))) (q (q (q (q (q (w 0x102a630c5f30d71 0x114423c4405880a 0x318e25886728817 0xd0a546cc5d1519) (w 0x287a62ec17f1602 0xdcc23c4c659632 0x24da634c4b718cf 0x9240ef49378946)) (q (w 0xadc02a816098d7 0x277618289dc98db 0x15f2554c0ff1551 0x3162637c5690b62) (w 0x134c2344c5981fe 0x16dc5a844d3899a 0x37c2354b519096 0x189a638c35106aa))) (q (q (w 0xdc23e4c738cf6 0x1c44c34c7588f2 0x31de2778b6a930f 0x1aa263cc1690231) (w 0x9640b04c7b8606 0x4041ba847a98fb 0xd442db857a98ff 0x6042ae4c8186ae)) (q (w 0x321621f855c9907 0x321e29b84330ab9 0x1fea644c665173d 0x3c1a74c8b80fa) (w 0xdcc23f4c8d802a 0x324611581bc991f 0x492649c3030d55 0x1f40934c9582f6)))) (q (q (q (w 0x23c633288f0992f 0x120264cc1b10551 0xe441da4c9b8b0e 0x22ae32988aa993b) (w 0x69a5facbf317e9 0x15b44c54c9f8e1e 0x328e1b9858c9943 0xd1a652c6531599)) (q (w 0x129c24d4ca782f6 0x26060bc89809953 0x23d2548c6c11521 0x197c33648f5895a) (w 0x192425c8acc9957 0x11f41f5847e995b 0x32c65808348995f 0x2552659c5391085))) (q (q (w 0x179a65ac4510cc2 0x11446544cb787da 0x106c3004ca98cc2 0x32ee0bb855e9973) (w 0x19b265ec53b0ab5 0xdcc2c44cbf8c6e 0x323e32b8c8e9983 0x1294596c6531659)) (q (w 0x59c4e34cc388a2 0x194c07b8a24998b 0x331e4678342944b 0x217a664c0690245) (w 0x14fc4824c7798ee 0x14e425589049997 0x333e21c855c999b 0x301e272850f180d))))) (q (q (q (q (w 0x3f4668c37308f5 0x335622a847c99a7 0x323642a80131919 0x323a66bc2310bd1) (w 0x15b42c74cd988aa 0x337629d855c99b7 0x24d266fc3090299 0x122c65949358d8a)) (q (w 0x32ce1aa83530a42 0xfa423c863d0d49 0x16b2670c65307ca 0x15922d6c6650722) (w 0xb9c4e14ce382ee 0x33960bb855c9387 0x138a673c22f0bd1 0x3dc5f04ce98a06))) (q (q (w 0x26142a94ceb8c9a 0xdcc1d74985823e 0x33be0ce858c99db 0xd3a678c40f0761) (w 0x12fc6694cf380d2 0x102e1b9840a99a7 0x126a679c07319e5 0x4a267ac4570a7a)) (q (w 0x19a424d82bb02a6 0x33de18782c082a7 0xd3c148845902a5 0x54e64583b50726) (w 0x49a645c4570935 0x54e0a9807301e6 0x19042c78c910b11 0xd4c4ce4c918c5e)))) (q (q (q (w 0x33ee4218cf986aa 0x33ca0a9c84702a6 0x23340a94cf381d6 0x11ac679883e99fb) (w 0xd440be812501a6 0x54e67e835502a6 0x3362679c1d303d9 0x1a40944cfd81d6)) (q (w 0x34060c4812499ff 0x210a681c1d30ff5 0x34160a98cf90966 0x54c68284c5108d) (w 0x341633482c082a7 0x19ca683c6490ce5 0x1f44664d098c62 0x343603e83b89a17))) (q (q (w 0x343e286865308f1 0x49a688c1d30579 0x30e2689c02f006e 0x3456334805100a6) (w 0x54a260c6630981 0x130442d4d1786e6 0x345e68b868d16a2 0x346615d827f0541)) (q (w 0x5f42ae83ab0251 0x32cc28684bf02a6 0x3232659cd1710be 0x126c29e853f06da) (w 0x2674421866908a2 0x211c0a9835506a6 0x297a659c4bf1966 0x198c5444d178c96))))))) (q (q (q (q (q (q (w 0xaba68ec4c91a37 0x48268fc2890cb2 0x54c690c125075a 0xd5423580d302e2) (w 0x54e659883f06a2 0x1314659c07d0251 0x34960c481209a47 0x2cbe1ab8353165d)) (q (w 0x211a693c2290379 0x33ee67d8d29896e 0x54c3e28c71107e 0x34b64ce88469a57) (w 0x2dec19882c70e3d 0x1c7e00488530fc2 0x7dc39187190391 0x90400480070e3e))) (q (q (w 0x11ac25b883e800f 0x1c0b48113108e 0x166c2cf86b10c4e 0xd5c1a8835506a6) (w 0x20fa003c1530f8a 0x34c23585291a52 0x1fec42581b11a3e 0x123c24580070b66)) (q (w 0x210c1a8835506a6 0xaf2003cd2b1026 0x34ac40980098512 0x340c003884f0cce) (w 0x1294003c007109e 0x214e0d88d1e8e3f 0x12ac423896118ed 0x34c6388813000e)))) (q (q (q (w 0x1f141aa835108d6 0x1e38f883f02a6 0x22da38fc4a519f5 0x11ac45bc28901a6) (w 0x20fc63888130cb2 0x1f141a883550e3e 0x1c7e003882902a6 0x16dc5a88afb171d)) (q (w 0xd5c1a88c711026 0x212e42581530f8a 0x129425b8d2d1085 0x20a438f884b107e) (w 0x1e1aa8353000e 0xcc238fc07503d9 0x1bc1d8484b85ca 0x2fcc1f6837c95f7))) (q (q (w 0x543c44b7b875e 0x31de4368013001e 0x126424d839d17f1 0x3cc3c44bf98cca) (w 0x2140a54cfb81ce 0x9343004d038a26 0x6c414582aa9a53 0x34b61c089d09a57)) (q (w 0xae2489c26d1225 0x13246834d2f8cce 0x123a699c65f1a63 0x13341e04d35888a) (w 0x19945dc4d3787c6 0x26ae33389aa9773 0x72269cc0390379 0x34ee2cd859f0482))))) (q (q (q (q (w 0x2b1269ec56d1091 0xbdc5ea4ac5886a 0x3843714bd5841e 0x13bc4f54d3f81b2) (w 0x4c00a87989a83 0x83a6a1c7d5001e 0xc8c19082f51896 0x10cc21c80129a8b)) (q (w 0x18f453c86ac9a8f 0x83a53cc6410c5e 0x1a941178d4985a2 0x20ac1504d4b8d52) (w 0x102e32b840a9057 0x4aa6a6c2e90d31 0x482095c07d097e 0xa460c4d4f80f2))) (q (q (w 0x119415082a50506 0x6ac13a81ea9833 0x142c47d4d5180da 0x354e64f872091f7) (w 0x1dd26aac3fb0711 0x355e0928a8101ce 0x34c093807d0fb5 0x3fc3ba4d598992)) (q (w 0x357618783309ab7 0x292a6afc31b181d 0x2ff2525c65b020a 0xbcc1544bfd8cce) (w 0x358e31780d09ac3 0xaf40e880ed1ab5 0x173457b4d5b8512 0x359e3f882f29acb)))) (q (q (q (w 0xa246ad86290556 0x35ae12581e89ad3 0x35a66b481cb056e 0x72c6b6c323056d) (w 0x74406587749adf 0x83c19082b705b2 0xd415381a91ade 0x1fc46ad86331ad2)) (q (w 0x111463942a78512 0x196c32a87e50fea 0x359a6adc19b0332 0xa246ad82ad1ade) (w 0x6bc6b04d5b854e 0x35a6334824e9acf 0x35a415387f11acd 0x35826b3cd5b0fce))) (q (q (w 0x34416a820f0352 0xacc6b3877508b2 0x1f9c334892f1ad2 0xa9c14487f11ab6) (w 0xb560ec8a6a854f 0x1232153c2a70fb5 0x179c3534a6b91ee 0x543ba4d5b8a22)) (q (w 0x27da6b0c00f0026 0x12946474d67836e 0x19044c54d6988a2 0x172c16d86ac9ae3) (w 0x186419b84e51ae7 0x9a4217816b0aa6 0x2a7e0d88a9e9aeb 0x15325cfc56d173d)))))) (q (q (q (q (q (w 0x6a40f44d7789ca 0x35ee0ba83429af3 0x19c26bec66118c5 0x18f425046718c9e) (w 0x36062908a4e9aff 0x66c0cc84450c4d 0x19ec2948a4e9b07 0x66c0cb8a709b0b)) (q (w 0x19ec29486b894e3 0x362625e87e49b0f 0x24426c5c4ef1185 0x12ac24d4d8d80fa) (w 0x232622a88c89b1f 0x2d363f585cd1699 0x34aa663c17b198d 0x482176c65905da))) (q (q (w 0x198c4c44d9180ce 0x36560b3854e9b27 0x1fc428c85071ac1 0x1814243854c9b2f) (w 0x1fb42da859d0b3e 0x195c1b985890ada 0x1fa42e585cd0fd6 0x65c272850f0d2a)) (q (w 0xdcc24041978336 0x16dc5a64d998cae 0x65c6cc8b4d8fd6 0x34c0cd86270886) (w 0x1f946c987f30546 0xa9c3ee81950332 0xfa41dc41978cf6 0x36761f485889b37)))) (q (q (q (w 0x65e0cb867b1b05 0x1f726c1c4c70ce9 0x11a26cfc2a71402 0x13945024da189de) (w 0xfd411885e6940b 0x28de2628a369b47 0x1f6c6d2c07d0241 0x2d262768b489b4f)) (q (w 0x369e6cf8da70f79 0x1f740ca81990545 0x369c0698da9854e 0x369e6cf87bd02e2) (w 0x19ba6d5c423075d 0x35643de4dad8cc6 0x6540cc8a010546 0x288a6acc2a70fba))) (q (q (w 0x18f42404daf8cc6 0x248c6d38d889b63 0x1fd46d387e50ca6 0x9bc5264d89832e) (w 0x18f425f8a24949b 0x36ce2078564944b 0x1f9409581710f79 0x1ef46d480d31b4e)) (q (w 0x36de34086269b6b 0x36e60cd81990896 0x1f6a6ddc3db09f5 0x14a44dd4db59b6a) (w 0x110c25b8acc9b7b 0x369c3f28653159b 0x29c26dfc1970fea 0x34f43f68a718b6a))))) (q (q (q (q (w 0xfd411885e70fb6 0x122c33c837f1156 0x5440cd8dbf0c4e 0x369c3f2851b02ee) (w 0xb6c06981970fea 0x36a40cc8195053e 0x36243f982a70fba 0xc8c552879e9b7f)) (q (w 0xcd4118820f04d2 0x1fc433c86b51156 0x5dc0a6813302a2 0xb6c6d480d30a36) (w 0x65415387dd053e 0x189a6e0c5210332 0x194c0cd8dc1159a 0x65c3fa8da70fca))) (q (q (w 0x36fc6d4819901a6 0x37061918160959b 0x20c3ba820f0122 0x2b340b2879f0102) (w 0x4c40998dbf0a42 0x1fa40bb8151029a 0x146c14f82db1b7a 0x1fc40cc8da901a6)) (q (w 0x1f940cb87f5032a 0x36d415387dd1b4e 0x120465883ee8123 0x4cc31e8231063a) (w 0x5440a686a90d56 0x1fc46d480d30606 0x1f9428686c50ca6 0x60c0cb87f51b4e)))) (q (q (q (w 0x1d0c18a88b28eeb 0xbac089873b091a 0x14a46d4829f0a9e 0x2443ef87750fd2) (w 0x7e40fa81950332 0xa9c3ee819703fa 0xc544bd40919b6a 0x1db46dd85510226)) (q (w 0xbac39d873f0e86 0x65c0fe81f903ea 0x26720fac5291b4e 0x7e65d383fb0c3a) (w 0x36ec1ed87790e6a 0xa7c0fa81690aa2 0x6642948da91b72 0x65c3f787e1032a))) (q (q (w 0x36d415387dd1b4e 0x199c16a41f58122 0x1fac3f6820f03fb 0x16d42f580830266) (w 0x18540a8814d1256 0xcb41f183db0c32 0x1de414f873505b6 0x59406984f70f3e)) (q (w 0x36a4297852d02c6 0x1dd43ef8dbf159a 0x24427281f50fd2 0x1f840ca87f10332) (w 0x1f746d381970fde 0x36243f98db5054e 0x65e16d829e8123 0x15420fac28f13e9))))))))) (q (q (q (q (q (q (q (q (w 0x12c433a42d58846 0x1d0e1bf83b48e77 0x1f9a3bac64d1245 0x28723cfc091148a) (w 0x192c63147df89de 0x1e7c6ac87e48fc3 0x1fa63f88d608f3f 0x1fbe3cf8a710fe5)) (q (w 0x36a4495c0d30249 0x14743524a7182e2 0x1f9c2598a70959b 0x28043f24a718122) (w 0xa9c3ee851b1403 0x6540cc81969963 0x169a0cbc2a70fba 0x83c3f483970bf6))) (q (q (w 0x65c35585e10bbe 0x1a1c34287ef0fda 0x1f9c3f886330c76 0x29c43de8cb10122) (w 0x6640cb86a88333 0x29c43de8cb10ca2 0x12041b085808333 0x37c3f284510ca6)) (q (w 0x66c0ca8da901a6 0xa9c3ee80910fce 0x1fac0cb86ab0b96 0x29c43de8cb10332) (w 0x65e25988f0832b 0x34f20cac1950fe9 0x66604887e70722 0x1f6c0cc87ef0fd9)))) (q (q (q (w 0x1e7c3f98195169a 0x129450087bc832b 0x1f7404887e70966 0x34546ab4199854e) (w 0x1f9c0cc817b0252 0x195c23e419b8122 0x1fd43648b4d0a1e 0x367c3f284510332)) (q (w 0x36a406980910fce 0x1fcc0cd87bd032a 0x32c44a442a78f3e 0x11446d480d3054e) (w 0x66c3de8d9f0fca 0x66e0cc80910fce 0x1b32153c199192d 0x365c23e86530a72))) (q (q (w 0x19a424d849d082a 0x1f942288199032a 0x2443f3879f1b3e 0x66c06982a70f7a) (w 0x1f12048c7db1b52 0xd5c1ea415382a6 0x6661ab8768832b 0x335a0cdc3570ad5)) (q (w 0x19345f042a787ea 0xe5e638815286af 0x33f21eac4a50815 0x12cc616440b897e) (w 0x16062d98abe8ad7 0x2e82366c5b314b9 0x197c62b47698b66 0x1ef632f8c628f3f))))) (q (q (q (q (w 0x31a23e2c65913b9 0xf9c67047db8cae 0x1f9633088f48fbb 0x24d23f3c4ab190d) (w 0x19a449747e98caa 0x1fb60c68d028fd7 0x34aa3f7c5bb1a6d 0x12dc40a47f18cb2)) (q (w 0x1fd62d88b308fe7 0x30e22ecc4f30bb1 0x196454f48158cd2 0x2186006886091eb) (w 0x1e4249ac62915f9 0x196c5ff47918b76 0x27763198af09293 0x2182500c2131751))) (q (q (w 0x13cc5be486180d6 0x2a7e1ed8bc294e3 0x1ee255fc3db1701 0x1e82578c80d00f6) (w 0x217257ecc5900ca 0x2e3a598c80d00d6 0x13b41e04b4d8352 0x18f464d4b8189ce)) (q (w 0x2e8635486ab172a 0x2ea608183090a36 0x18f41158cb70901 0xc2449e8b950d56) (w 0x2e56329851b0206 0x1aac5e1cda302a1 0x2ffe0d182a297c3 0x159261cc091188d)))) (q (q (q (w 0x4242474c47887e 0x17d435c4c57889a 0xa840d0861f1056 0x1c92634c091054a) (w 0xa0435c86df0bea 0x15e4151861f0506 0x2ed2638c0910ba2 0x2f45b94bb59122)) (q (w 0x2dce048811f023a 0x7b2643c1090919 0x263a64dc06703a2 0x22bc24581090702) (w 0x173c2bd498f8122 0xf0427584669963 0x335e04886e31872 0x338627989d508cd))) (q (q (w 0x119c34c80271321 0x38a4c8c09108d2 0x38e04886d30dea 0x31ba67ec0e90249) (w 0x26645414d038b9a 0x5ec09549998b9a 0x3c00a80168257 0x157a68ac7b70026)) (q (w 0x13bc2a64d2b9b66 0x355e28a86ac9a6f 0x90611b82410c2d 0x343a630c61d18c1) (w 0x85c3c84d598946 0x98a6b0c6110c2e 0x8b46a4426382ca 0x24640a5814d04aa)))))) (q (q (q (q (q (w 0x1744496422d82ba 0x2442bf857d07c2 0x19941c88a5284ab 0x294e1ba8afa9233) (w 0x2bee340852d0d71 0xe226a4c18102b5 0x14bc4964d898ec2 0x1aba6cbc0910a5a)) (q (w 0x19042404d9f8502 0xf6c2a74da78c5a 0x2445334da98aa2 0x1b4e04886d294cf) (w 0x1b5a005c0910015 0x24457c46d78122 0x1b8e04886e295f3 0x1b7a36cc0910db1))) (q (q (w 0x24439246df8122 0x1c9e04887268e4b 0x1b72390c0910e41 0x24438e46dd8122) (w 0x80604882008e3b 0x2c525c3c091170d 0x2445e84b158122 0x24b6048892c97a3)) (q (w 0x31325c9c0911725 0x24460c4c4d8122 0x20ae048882a9833 0x354a69fc0911a7d) (w 0x4c3be40918122 0x36ce077877c9aa7 0x21726dac2e5136d 0x7440f74db981ce)))) (q (q (q (w 0x3cc42e4dbf80ce 0x1ce43bd4dc381ce 0x21da6ddcdbb1b8b 0x1c926e3c8751942) (w 0x1c2c0d34dc98dbe 0x373645c82bc9b97 0xaf26e7c56d15d5 0x18cc31f8dd18396)) (q (w 0x83a6e9c6ad17aa 0x18fc34382bd0396 0x1b4c3734dd58c66 0x1c5c0e446e780c2) (w 0x14bc35f4dd78e42 0x376e2568c209bb3 0x153a6eec5290a9d 0x1afa6efc52309ce))) (q (q (w 0x4c3cd4de18a52 0x378e4438015001e 0x379628e85091a85 0x126a6f3c6230b39) (w 0x37ae22c8de98cd2 0x37b60f7802d03d1 0x5424bcc63f12f1 0xaea6f7c231045e)) (q (w 0x13d26f8c6450c6e 0x164a6f9c7350ef2 0x37d614f82a1004a 0x17cc35c83fd0c21) (w 0x243636b890c9bef 0x42c00e82131055 0x37e608c811f054a 0x19940ea839d0b55))))) (q (q (q (q (w 0x38e05e80e29bf7 0x37f629385230ecd 0xadc15d81cb1361 0x199c68849b18cc6) (w 0x37fe25f847a9a23 0x221a700c37501f6 0x74c2d74e038986 0x381e3338dce9c0b)) (q (w 0x139427786ab1149 0x195c6604e098b86 0x2244705c5c70b86 0x191c066874e9c1b) (w 0x171c2e489ef055a 0x38460e9880a9c1f 0x384e3b3875d0711 0x170c2e486550d4d))) (q (q (w 0x4a4033880a9c2b 0x386607381249c2f 0x309270dc6490d4d 0x172470d4c258bda) (w 0x37c08d4e1b8b86 0x1dbe3b784309c3b 0x2bec294852f07ba 0x17b455c8a6b0c2e)) (q (w 0x1f8270fc8550b72 0x13944db47e18cc2 0x3886452834705b6 0x24b2711cd8710f5) (w 0x1b0c70d4e258baa 0x21ec06f88fc9c37 0x1a9a713c36110da 0x34c6cc4e298606)))) (q (q (q (w 0x170c2e48e289c57 0x10bc4724e29914a 0x345412e86c51bc6 0xf241e983cf04f2) (w 0xae2716c80b0bda 0x19445da8a5d038a 0x38b471486290c62 0xf241e983cf063a)) (q (w 0x38a62da88a50bda 0x38a445083031c35 0x388c6f14e1b914a 0xf2433a84c30962) (w 0x388e2f683d3079e 0x221c0c18e210ac1 0x23942908423085e 0x19ec34685ed149e))) (q (q (w 0x9e468a8e231142 0x202c1e483d3079e 0x388670d825d063a 0x388e03e84c90251) (w 0x1b22714c4c50251 0x202c3468e231a46 0xd0671083411c36 0x378c27785291b29)) (q (w 0x1f84363886d10f6 0x16d444888a11c16 0xf4c1e783c90b62 0x388e21786169b2b) (w 0xf3c1e486c71bc6 0x38b66ca85ed07a6 0x1a4c4cb80290549 0x1e0429888c311fa))))))) (q (q (q (q (q (q (w 0x208c06f84d30e6e 0x224470588f510da 0x23942e685d3084e 0x1b242a18a4f1572) (w 0x16e46ca8e2d1142 0x1a342f688550b86 0xcfc1a08d430cf6 0x9e468a8e1b1c42)) (q (w 0xf3c1e4825d1016 0x1b1c569434187a6 0x199c70885a8879f 0x22643c0c5c50b8e) (w 0x1b8c6c443418682 0x345645588a491eb 0x2bae2e285c715d5 0x19243524d958cce))) (q (q (w 0x3852708c5c30b92 0x3856452820b14b2 0x34e62c58d390b11 0x154a70dc0f30241) (w 0x32c1ad4e2189ca 0x1a92717c0371c5b 0x38c62e185c90ca6 0x82c44889030b15)) (q (w 0x38ce2e385c3041a 0x31d26acc4511ab1 0x38d6286865308a2 0x171c2e286671c09) (w 0x1f426288cc9c6f 0x1b445fb8a969c73 0x19ac1a085c30b92 0x208a54bc7811132)))) (q (q (q (w 0x355c60d88a505ca 0x170c2e481650faa 0x306e16d86390c52 0x186c2cd84891c3d) (w 0x16d42f688bb0d7e 0x387e3c0889904ba 0x20e412e8c1b0669 0x18a416d8a970682)) (q (w 0x20e412e8e1f065e 0x2acc334887b0682 0x1f407a8120952f 0xb6c1728d149837) (w 0x1ab268ac5c30b92 0x19442228589140a 0xb9468a88a510da 0x171c2e185c905b6))) (q (q (w 0x38ee13f82b8940b 0x48a71ec19d053e 0x5441f78077098a 0x34c27288870faa) (w 0x23f44f58d4101be 0xd8443688a5061a 0x162c2c686570ca2 0xcdc18781631c7a)) (q (w 0x8341038a05065e 0x2a5c12e85c70b86 0x1de1a08839052a 0x2bc502c6cb0ac9) (w 0x1f540a884af07de 0x37c27280d3110e 0xc344f58aff1a82 0x19441b0886d114a))))) (q (q (q (q (w 0x38f42c5858d0cae 0xcbc19b830f02c6 0x171c2e1820d040e 0xa541a0883904ba) (w 0x1f542598126815f 0x139423780d301be 0x162435681e506c2 0x229443686510b16)) (q (w 0x2bc16d82e51a2a 0x170c2e4807710f6 0x20e454b866b0b8e 0x135412a40778682) (w 0x166c2a685ef0be2 0xed41dc837f0846 0x189c3ea84b300fa 0xa6414e846301be))) (q (q (w 0x22642b488550b72 0x345443682dd0f02 0x355c44386ad09ca 0xb6c2e182e5114a) (w 0xd841a088390b92 0x9742118618815f 0x1f540b4898483cb 0x2be2186c3b900fa)) (q (w 0x5a408c8b8b0ed2 0x79418684b30faa 0x2bc23489cb0af2 0x16e41b0836706c6) (w 0x22642b485b310aa 0x139468a886d0f02 0x22946ab88870d5a 0x172416d85c305ca)))) (q (q (q (w 0x11ba057c3411072 0x1394057857f053a 0x16cc2e185c90d5a 0x1e0444c88910ad2) (w 0x21b417288a505b6 0x2be1a088391a2a 0x20e45c58329178d 0x7963c088990682)) (q (w 0x2be42f881c714b9 0x111c42a85b9125a 0x1b7418988ba838f 0x71c0f284f90ef2) (w 0x11bc30e844707c6 0x15ec14e81a308d6 0x15a42d985b90afe 0xb7417187811132))) (q (q (w 0x20e468a886d05ca 0x1ec1dc41c78682 0x81c255827d087e 0x1fd20f2c3410416) (w 0x1ec1da830d86fe 0x2264105820704fa 0xfbe1b083410f02 0x1f540b48cf70669)) (q (w 0x79444383ef0966 0x2bc31881c706c2 0xd0441c8a9704ba 0x363a03bc0771122) (w 0x2acc19740af8c8a 0xd0441c825d00ee 0x9f404e8e1e80ef 0xd0410582071566)))))) (q (q (q (q (q (w 0xae203bc07710f6 0x196471941c78512 0x2a5c00441e59122 0x15f203bc0771046) (w 0x276213ec219043a 0x16cc70643ef85b6 0x26160ab814c8be3 0x224f5c2451259)) (q (w 0x130c45040098cc6 0xb8c3934a9780ee 0x17e42fb8b8105ba 0x9fc35f854f0542) (w 0x37c15b82bd061e 0x21ec00485291046 0x21542dc81690962 0x20e444387811132))) (q (q (w 0x2a5c331886d0682 0x1f5254bc0771142 0x1dc4508a970992 0x2a5e03b88a1097a) (w 0x251e33189471245 0x30925e3ce111149 0x2a5c4a34c258b62 0xeda03bc0771142)) (q (w 0x13bc4e9494780f2 0x37c45a8822952f 0x21b41be88fd0b16 0xd842e385c30792) (w 0x22d625989468793 0x251e27284ef178d 0xcd203bc0771015 0x39c3a74bc782d2)))) (q (q (q (w 0x19f4275869499ef 0x383612e83349a2b 0x384631486390555 0x171c2e181e10b15) (w 0x38f632b8e1f80ee 0x38f42f88a6f1121 0x226403b81c51016 0x7842c645f18f02)) (q (w 0x1b2c53484669c7b 0x293c32883610a42 0x18842118e1f1c7a 0x167430b88910c36) (w 0x81c13d85ed14ba 0x71412e85c30416 0x1e0444c866b00ee 0x16d41a085f110da))) (q (q (w 0x1f52103c7811132 0x13141bb887b0792 0x22440f08e3d0956 0x22642e185b31016) (w 0x81c2f880770f02 0xb94204832e840f 0x18a43188651114a 0x22440f28e1f1046)) (q (w 0x29bc1a0883904ba 0x22641038077038a 0x81e443880b0f02 0xd8445282e51a81) (w 0x387c71e88230ca2 0x170c2b7880b03ca 0x81c2f8886d00ee 0x29ba103c3411072))))) (q (q (q (q (w 0x22640e2827b8b66 0x1dc10388910f02 0xd065728890840f 0x81c450864b1c3d) (w 0x7143c088990682 0x1a5a03bc80b00ee 0x251c34a42078cf6 0x19ec32588910b9a)) (q (w 0x19344368649114a 0x19d470186630cde 0x1e7c6c288988683 0x1b1c44385c70b8a) (w 0xf261a086c3114a 0x17c62e684ef0d29 0x13bc3f08a2d1121 0xf2443d8a4510da))) (q (q (w 0x221c36188a50cf6 0x36ba1e4c3410d8e 0x2b9471949478c92 0x71422e801103be) (w 0x172414480090c8e 0x226432483d30416 0xd0436088870f3e 0x2633185c70b8a)) (q (w 0x263a1e9c5b11099 0x14a41e94a4586ce 0x22444fc86da87a7 0x2441180df07a6) (w 0x198c4c4886d088a 0x1e7c44c85c3090a 0x251c3ea85c70b8a 0x261a086c1110e)))) (q (q (q (w 0x19240048d7d10f5 0xd042a186ce8013 0x19cc70180090792 0xb945ab43418cc6) (w 0x192c4118891128f 0xf2441c83410c9e 0x299a004c009114a 0x674152434189d2)) (q (w 0x29a61878bf68793 0x24b2537c5290a99 0xd2a701c5d10b9e 0x19a45bb4e1f863a) (w 0x38f6140829e9c67 0x38fe29585f70d71 0x15a43b484891a75 0x42406b811a9c83))) (q (q (w 0x391629783c09c87 0x2bfa594c6531651 0xc445e44e4781be 0x173c54f86189c93) (w 0x28fe2558a3e9c97 0x39361fd8c610915 0x172432a83091aad 0x17cc30b4e4f8b86)) (q (w 0x12dc6424e5187fa 0x395672788229ca7 0x395e33e84cd0d29 0x153c2a884e91605) (w 0x42408586e29cb3 0x19fc17086969cb7 0x397e6ca88989cbb 0x202c30b8e618bda)))))))) (q (q (q (q (q (q (q (w 0x22641bf8e369cc7 0x293c733c48b1ccb 0x39a640586810896 0x39ae42a85b90edd) (w 0x39b61ee8ab91cbd 0x5947318e4d1cd6 0x39ae3ea8e691016 0x173c3338dcf1121)) (q (w 0x17b42f9892d1132 0x171430c8617043a 0x39be40588550b72 0x24b2738c2e31ca9) (w 0x39bc7268e711cda 0x16e47348e6b066e 0xc4c443880b10aa 0x16d472f4e6b8622))) (q (q (w 0x244508e6b1cdb 0x17b47334e6b9016 0x39ac40586bf1166 0x38c62868e309cd7) (w 0x25e418e86290575 0x37c23484e50d4a 0x208c718886d088a 0x39be41c86c51c2a)) (q (w 0x1f542e185c91cd6 0x2e2735c8a5110e 0x1d3c0368081087e 0x5843db8131011e) (w 0x1dc0b1816502ba 0x1d3e3ea85391016 0x172416086311aad 0xb6c18786690b86)))) (q (q (q (w 0x39d61ee85dc9ce7 0x22642f68ab90d9a 0x398c73981c503a6 0xcdc73887270f26) (w 0x229440585b90e9e 0x228418783110626 0x39b4450474f8012 0x1d3c739c80b0012)) (q (w 0x1dc18183448e9f 0x1d3c41c86c5068b 0x363a3a7c8a5061e 0x355c29c8d8f8c5e) (w 0x1724334832f05b6 0xb6c3554e778b86 0x27ec23482a109ca 0x208c43680df1166))) (q (q (w 0x20e43628e151c62 0x39ac43d874f1cee 0x229444387d50b86 0x39de6eb859c9cd7) (w 0x293c535861b0216 0xc4472f8e798bda 0x39cc3ea880b0b72 0x22cc73c8e669cf7)) (q (w 0x202c73985b91732 0x99412f8e7b0faa 0x1f542e185c91cde 0x31a464f4e67914a) (w 0x47c152801f0082 0x16e406f8e470232 0x28c443687d510aa 0x1c8429c82b31046))))) (q (q (q (q (w 0xcac19386690622 0x97c13285b9061e 0x202c73086be9463 0xd12518ca3118d3) (w 0x24b2730c6c5061e 0x17cc1ef8e6f842a 0x11a434086830542 0x1af44fd86bf08d6)) (q (w 0x37c5b68e611166 0x3854718882310da 0x21ec51888390d8a 0x21542dc8e6b1cce) (w 0x28c645288870faa 0x202c6ca8c1f1131 0x19945754a319462 0x399e575880a9c2b))) (q (q (w 0x224448186590b21 0xb9c132832e9cd7 0x16d464488989cf3 0x2445085c70b8a) (w 0x39ee58185508b8b 0x72441c871b02d2 0x42c0e2823f15a2 0x17b430d8a6b0b3a)) (q (w 0x39a43c08899149e 0x1f5473988550b72 0x85c30847819462 0x1c6c58186171cd3) (w 0x8fc0268dd70392 0x1a04341859d0b36 0x226452785ed0c36 0x1e0443d86691cce)))) (q (q (q (w 0x28c473988550b72 0x28c61b088fc8f03 0xb8c35686551045 0x1724132833705b6) (w 0x13b44964e738b86 0x39fe18186ac9cfb 0x21ea3c0c78118d1 0x212a634c8991c2a)) (q (w 0x37c72a484b82d2 0x1ce43bd84f89c2b 0x21542dc852f0ef7 0x23f446183df0f02) (w 0x221c29687d51c2a 0x185a740c781114a 0x16e41958df307b6 0xf8c3084e8390aa))) (q (q (w 0xcdc1328d9707b6 0x1adc18983111d06 0x14b429788550b72 0x12dc2ae4e838f02) (w 0xcac30b84231d0b 0x14343c0852102c6 0x3a1e71886c51072 0x1b64744c03d0fe5)) (q (w 0x37e406980db01aa 0x1ab416d88550b72 0x172428685c30ca6 0xcdc13287211caa) (w 0x1adc18983111d0e 0xb6c3c087d50b72 0x14342e186530d5a 0x38c436288390b92)))))) (q (q (q (q (q (w 0x1a0c14082ce9cab 0x1b643828721025a 0x34c06d80d51d12 0x1e0429688550b72) (w 0x170c32986ad05b6 0x393c41185c90a1a 0x22ec72f412d8faa 0x208c09682a10c3e)) (q (w 0xcbc132825f1c9e 0x1b1416d88391caa 0x14343298e310d5a 0x170c2e48e8110da) (w 0x4b644388a51016 0x20e2167c3df0ef5 0x22943a7832b1cc2 0x18641968e468e0b))) (q (q (w 0x38c61ed83e307be 0x2f24132825f0e49 0x1db439a85f31ca2 0x16e471884f90ef2) (w 0x38543c084d310aa 0x22943ea8e4f1046 0xf644964e31910e 0xb742fa85f31cc6)) (q (w 0xa8435d8e71065a 0x11a423786250c3a 0x16e472788231c62 0x38543c084d310aa) (w 0x221c3ea88a50e0a 0x20e43628e1e8e0b 0x229403b81630e0a 0xa44154705910e)))) (q (q (q (w 0x9944118aff054a 0x1d3c18982b3064e 0x385442a85b9061e 0x1d3e33487d5114a) (w 0x195414487eb1c1d 0x363c6ab4e0f8cd2 0x17243a7833105b6 0x19a43c085210b86)) (q (w 0x385408c811f0082 0xd122e4c7d5114a 0x172441c86c5063a 0x2294096887b0e0a) (w 0x11446f44345910e 0xd1443685c98946 0x1e04290812d10f6 0xc24707412d910e))) (q (q (w 0x1e04294887b1016 0x97c6cf8724868b 0x39cc30b8bdd05b6 0x13942a284ed1c12) (w 0x5a43c088550b72 0xc9400486d10faa 0xa457c47058a86 0x11a423789cb0852)) (q (w 0x14ac2f687050aa6 0x399c44c88550b72 0x1e04294887b0cd2 0x37c08c811f0082) (w 0x1f540b483451046 0x19145f285a0868b 0x2b442f682bb038a 0x19a47338899063a))))) (q (q (q (q (w 0x1e04290852910f6 0x4b445283451072 0x1e04294887a868b 0x1e042908e328e0b) (w 0x4b41a2886d0e0a 0x208c2e28e26825b 0x7943288e0b0b12 0x229409685b71122)) (q (w 0x2445085c70b86 0x2262096c80b0faa 0x1b8c1bf83831c6e 0x44c06b80dd1a6a) (w 0xd1640587d510aa 0x1394382c43f0ac1 0x33841e083451186 0x1b2c33d852f0a5a))) (q (q (w 0x16e419281650f6e 0x1a343c0852110aa 0x1114004812d0faa 0x1b521a2c16310f6) (w 0x1dc1a2883905f6 0xd84735474f82c6 0x133472b8bd30b9a 0x171c2e1820d0416)) (q (w 0x82e09687811016 0x160a106c74f110d 0xf042328713034a 0x19ec29789c30d2a) (w 0x3743c088550b72 0x82c09685cd0faa 0x34c429889114e2 0x1d3e09688231016)))) (q (q (q (w 0x20e417d818f0da9 0x1d3e41180770e9e 0x7c36c852f0ecd 0x47c27981090216) (w 0x1d3c47e88c30232 0x21542dc820b041a 0x1f5443d88870f02 0x2662105c823025a)) (q (w 0xabc16d8891033a 0x202c1448b7510a6 0xf6c30c420d825a 0x196c081820c8e9f) (w 0x1ede2968780841b 0x82c411820d10d9 0x1a5c2e98df28417 0x19ec297852d136e))) (q (q (w 0x1e0442a85b9068a 0x4b4172887b110e 0x17540d3420d8416 0xa9454186970052) (w 0xc741a182db068b 0x19ec29783c10e26 0x1e0403b88550b72 0x37cc06f8e47025a)) (q (w 0xb6c34b89b70ba6 0x14bc452c31d0686 0x21542dc87b70cf6 0x1f5443d878100ee) (w 0x20e40b1820b025a 0xf6c308420d841a 0x26da3dbc5d30d2a 0x37e406f812d1d06))))))) (q (q (q (q (q (q (w 0xb9419b833104be 0x1f5443d88550b72 0x836106820b025a 0x14bc29681831149) (w 0x16e410688390cf6 0x221c3c0807710aa 0x82c09687d510f6 0xacc53488988417)) (q (w 0x202c14486691a22 0x2296105820d825a 0x26dc27284ab0abd 0x148419282e50d96) (w 0x82c443868d0f02 0x2409688a51046 0xd0c16d8d189333 0x221c0bb899897cb))) (q (q (w 0x2f9603b8be49333 0xc3c5fb8aeb1131 0x82c405866917ca 0x266441c818f01be) (w 0x4b445288230faa 0x14842e448a5910e 0x229443688870f02 0x83443d420b8416)) (q (w 0x83610587810a52 0x229618983110e49 0x229441c81750695 0x1b2451987b717ba) (w 0x21542dc867b0d6e 0x4b4346878100ee 0x82c18785430012 0x31a2106c20d1046)))) (q (q (q (w 0x1e04405852917ee 0x4b6105812d041a 0x2bac47e86291359 0x382c43d886d01be) (w 0x22440f288230b8a 0x4b42da85b71132 0x202c3ea85c70b86 0x22ea096c0091142)) (q (w 0x1da469a41e594e6 0x8362228ce08417 0x4b22dcc4c50249 0x33dc09245c3898a) (w 0x171609685c31502 0x4b42e285c31c2d 0x5f409645c3910e 0xf022e1c8870b86))) (q (q (w 0x145464945c58806 0x4044ac45c78d8a 0x1f560e285a08f03 0x20e6390867f1505) (w 0x293c42ac61b0b39 0x71444c886d8bda 0x170c29482b71b2a 0x2514732899c910f)) (q (w 0x14a4443830f1166 0x24b22e1c80b0b86 0x1c470d488789d2 0x10ae278842a9123) (w 0x226611f82450b39 0x26e24acc4b3192d 0x7443f581e704fe 0x1de096806700ee))))) (q (q (q (q (w 0x266609680f319ed 0x21ec09680f512b1 0x26624d6c80b0b86 0x4b44ac80d300ee) (w 0x208c40585c310f6 0x244508e6d135a 0x100c66b40099016 0xe24201861680ef)) (q (w 0x42c36b875b1aaa 0x1114457848b0212 0x170e0b289d6825b 0x1efc2e1808f0f41) (w 0x7741608059061e 0xa243338c59072a 0x122c1a9812c9017 0x12c0714823888a))) (q (q (w 0x2a7c2e88d9690f7 0xc4c35b86170c26 0x1b92450cb0f0622 0x21400a813108b6) (w 0x2dc05c80950efa 0x1e8401e843f166e 0xf042e181770dc6 0x20243fd852d1142)) (q (w 0x244118e511c96 0xc8416c46e59006 0x83c00a81310d12 0x24c04a877d05e6) (w 0x1a260048289011e 0x2cdc05b8083010a 0x1e8421f818d0172 0x35c37288a184d2)))) (q (q (q (w 0x16543df880301ba 0x384c2474999900a 0x1408484d31ca2 0xf7c1a886e51046) (w 0x1114235836708d2 0x1efc40188a11012 0x202c2ca8999100a 0x202e0ee8c588dcb)) (q (w 0x119a411c2190e49 0xe0c24748a19872 0x2f4a4ccce5b0dc6 0x1d5c1e0836b099a) (w 0x26e64528dd8935b 0x275e1b18b9b08cd 0x17040ff87230c4d 0x263c1c08b8883ff))) (q (q (w 0x2bae20188f28e47 0x182105c3830415 0x1c8c3b34b8982ca 0x111400586d903fe) (w 0x1064047839e8e47 0x13e220cc3b3016e 0x396c2698b9b8efe 0xf7c1a8848f0916)) (q (w 0x2f4e222846908d6 0xe225f2c3bf09f1 0x1dfc5e984f9077e 0x46c0858e5b0ec2) (w 0x11a423583df06a2 0x6042b24c69888a 0x335e6aa848a9927 0x1bbc0304ce18aa2)))))) (q (q (q (q (q (w 0x2bec2e6877a99ef 0x1fd42f68ab90702 0x11a41ef83511a33 0x363e222846b1012) (w 0x123c08d80450711 0xf043b38e5b0eba 0x363c09684d31ca2 0xd9c23483df06a2)) (q (w 0x4b6404844508d6 0x1c8c19584cd1289 0x106402d8e43023e 0x12142ca85690416) (w 0x11a41ef835106c2 0x11ac21f825d06ce 0x9a43d08181088a 0xcb436c88388833))) (q (q (w 0x46c08f8c690216 0x201c372805b1c86 0x974132825f0832 0xa540888803025a) (w 0x20241b383510ade 0x3382096c44508d6 0x1d841e08dfd1152 0x4240858e5b0db2)) (q (w 0x4b40b484e70232 0xd441ef83671012 0x4b6222846908d6 0x2dfa0ffc5bf03fd) (w 0x10663b3872109d6 0x19f6275867d0d31 0x153c1fd84e70ecd 0x11142a8848b1b52)))) (q (q (q (w 0x2e0454f85528dcb 0x7fc37285271bfa 0x42c72d86d90016 0x189a0ffc169088a) (w 0x39045cc86810e66 0x1b5c36f87230e2a 0x15a44eb87fb0216 0x14b41e04839888a)) (q (w 0x20e4457848f0702 0x11142b4899913ae 0x2b5a41cc8090ff6 0x2a7e32a83090a2a) (w 0xcd419b82e71149 0x2bac6c44ad79012 0x1062634c4450916 0x14bc40487fb04be))) (q (q (w 0x29c456b8a0118d2 0x1b7c0bb8a9f101e 0x44c0858e5b0db2 0x20e43fd80d30ade) (w 0xa5409680dd01ae 0x2a7e0bb8a9e8833 0x173430c8e570edd 0x2b5e2ed86968edf)) (q (w 0x1dbe40487fb0edd 0x34404a845b0029 0x1df409887ed02b6 0x10fc3b7825d166e) (w 0x4740b181650f42 0x29c447a803d008a 0x14842008a9f101e 0x20e420c88af091e))))) (q (q (q (q (w 0x15bc14a84451006 0x1fec06b80dd01a6 0x10660048289025a 0x2e041e0836308cd) (w 0x11429385230dc6 0x7fc08e88af091e 0x1fec404841902d2 0x111409680dd01ae)) (q (w 0xb2c399412d852a 0x20f43338b168833 0x100439a445b913a 0x134c27c8bd30ef2) (w 0x1114234846b07be 0x1fb672d8b808edf 0x11a42a385270232 0x1fa44074839888a))) (q (q (w 0x1c8c5c084eb1006 0x11ac27283671cb6 0x1fec14a844508d2 0x18cc08581091012) (w 0xacc33388070ad2 0xe044eb88b7063a 0x18a433388070ad2 0x22bc245831d0566)) (q (w 0x1c8e09687f9088a 0x2bd462c831d18d9 0x1fe42b782fb031e 0x11a42728521025a) (w 0x11ac1b388391006 0x1fec3918809088a 0x2bd42728d648e47 0xbec154819d031e)))) (q (q (q (w 0x2d6c40147e98ade 0xbec154819d0fd2 0x1c8c0698b8d101e 0x2f82096c12d0ff2) (w 0x1c8e0c786c50a2a 0x1fa635686790d71 0x1b5233fc67f0d2d 0x4d466f48b785fa)) (q (w 0x10e42198c8d0d96 0x19ac003855f0aba 0x29c65c68894800f 0x42454fc3df1871) (w 0x268c0094af58216 0x1e8462c8afd011e 0x2146a949a38012 0x268c0a681510262))) (q (q (w 0x10fc0bb85350a76 0x2ca4d1c0090f42 0x2bf4047815b0276 0x370257ec7a118b2) (w 0x4cc042820f0d12 0xac40a68151036e 0x10fc4d18afd0d13 0x7c08f81650f42)) (q (w 0x203c1848af50032 0x139440286590ff6 0x2440181770512 0x2bd64e1892c9347) (w 0x23cc4568403048a 0x2e644d1867b09d6 0xf7c40487fb025a 0x1114245846908d6)))))))))) (q (q (q (q (w 0x7c61c49a3915e 0x47c0b489a2962f 0x22bc084810b162e 0x11ac1ef87fb025a) (w 0x30e24d1c44508d2 0x11ac1ef87fb025a 0x42c084844508d2 0xa2432c868896b7)) (q (w 0xc8c55246898012 0x10fc57e868905e6 0x7c08f81650f42 0x4b44028b5b0032) (w 0x111423484e508d6 0x240bb89a30a42 0x100400f899695fb 0x47a5adc48f0236))) (q (q (w 0x20e42a38bd3803e 0x20e6222846b08d2 0x2d6c41c8afd1005 0x1fec09689a309a6) (w 0x11a423583df1012 0x4cc0ac49a3888a 0x92402a820f15fb 0x1b5415b87c518b2)) (q (w 0xbec32c8b75063a 0x134c5ad4c698012 0x11a423583df115e 0x5d46344c6d888a) (w 0x4b440289a30ff2 0x31a65a788f49347 0xeec646c3d907c2 0x122c3ab87fb06d6)))) (q (w 0x293c47a4cdf888a 0x1fec27c83bf09a2 0x338403b88f299c3 0x122c40487fb088a) (w 0xf8c6344077888a 0x1fec03b83bb07b6 0x337c23384450916 0x3bc77f088a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,4564091872697072997998599244554307),(4,235),(5,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,657604719426961424),(21,7674638256168252850309),(59,555368738712501271410877189919261188997124),(67,8117414164280642838661),(70,5476443726140886613743508215889926),(72,32040223829836485148057604),(77,67102983902949884982067334),(87,1108009218291196083),(113,19949194593124084025966596),(149,959372834844647572),(150,448185073570311969668955021337),(162,66800826099900788803485832),(169,548888),(202,222108194734179),(203,127008023134361),(204,218259904036963),(205,213861857525859),(210,1315079681447600132),(211,1315106069726666756),(218,12148121733),(223,1026918033095172228),(227,135252682383526),(228,161631296610310),(231,8634116660276118233255),(235,12752117895),(241,58337681405923517195878537),(242,495453140528185406),(250,137451705696443),(252,436896998047211552),(254,130857387729071),(255,1159776240518482691496475560653879871967215620),(256,1806001728584532012),(259,8389492796),(261,4464575992130507022343),(262,563017029469773901),(278,70730351792704423048978580),(288,57179973738535),(295,16510263471),(298,17614380564842425028692158333682303012),(301,1071953480082833553),(305,292766964148019217),(317,66527366520870),(318,468429893160902701),(323,1842004136921817106),(329,76473634987712128721838227),(339,16913375373),(340,103366241058964),(345,16510337205),(347,1556646),(351,103366241099909),(359,307041169819187842248950194242),(361,9298023808193998979227),(362,114905475432480),(374,1031430430090764457),(377,128655545508014),(378,1139539361270243502),(379,139103925936302),(380,1053948428361834670),(390,13355507813),(416,2535576054278599099717986134999084),(418,88256197067363448858779668),(423,80273342496835),(427,1121517267924459668),(428,108311694327940),(429,109411205955716),(430,116008275722372),(431,124804368744580),(436,1459212463857246212),(437,1459221259950268420),(440,972890232742617221),(446,1026937276964839556),(450,1468229559387799623),(451,1468220762757849094),(452,1468229558850871302),(459,5704802357),(463,1035945575865442438),(480,15053020595190753755202),(482,112709740839044),(484,90713736257556),(485,113809252466820),(487,16711950529),(488,120406322233476),(489,56631627620439),(490,125908847091925),(503,134152566636605),(514,4058707082415199346758),(516,16510238783),(517,125908376821907),(524,1819488887564034066),(533,563003284902903825),(551,1751951388109856789),(557,1135006620222013504),(558,981902380739747986),(566,4612140928724500062228),(568,8006846303025088307334),(570,16711999701),(573,990910679573102740),(577,9261364524272049627284),(588,122060287959238),(591,15101255887),(608,16711852185),(617,52232909922324),(623,8265105224756295368846),(689,9445746397715736682656),(693,127008022667411),(697,4501496501875354517541),(704,544992186539229222),(710,129757741613220),(713,30225580658762184805892100),(722,131404995559591),(726,130857387614374),(732,123705796796564),(737,35738288857105),(738,123314529255307582965866562),(739,139104060448961),(740,123709958054101),(748,68726255427661),(750,13429788191944442740780),(755,130307430383788),(756,138554371571884),(760,563017030409396309),(766,16040902862),(767,16040902830),(768,16040706222),(824,1153058408234393753),(826,17181909208),(827,12950091770787864870978),(830,68725584339004),(831,68726724984891),(836,38053654619025671010272849308255658116),(837,138555311210682),(853,1153060608667254972),(855,382838957232504857),(870,544996034964398118),(873,1751936540138848260),(874,106115489988768),(875,1769950938648330244),(876,1787965337157812228),(877,1121526064957112516),(878,1751958533056086060),(879,1823994134176776196),(880,3318039),(881,1842008532686258180),(882,980480551227332701892322541600),(883,2435051291319650533380),(885,3252489),(886,3318025),(887,3350793),(888,3318029),(889,3318031),(892,3252503),(894,1067481767030931621),(895,3350807),(896,3186971),(897,3219739),(898,9445746397716004733073),(900,3350817),(902,3219749),(903,3252517),(905,3350821),(907,3252519),(908,3285287),(909,3350823),(910,1769972931565568044),(911,92919873962117),(912,1783483730447679532),(913,9335079445720085266580),(914,1819512527466643500),(915,1842030525603495980),(919,3350833),(920,1769946542883889170),(921,1819486138784964626),(922,14352044320389790793794),(923,14499618272979467206722),(924,14794766178158820032578),(925,17181909207),(928,3350845),(929,118760410251335),(934,3350847),(935,486445940602413104),(937,3252549),(938,3318085),(940,3187015),(942,3252551),(943,3318087),(945,14942340130748496445506),(946,14647120165776485146642),(947,14610298737421724516418),(948,544992186538844167),(949,1153060604975915181),(950,3318109),(951,20605184107797385848199119145862856708),(954,16711876821),(955,80273342496875),(957,307041169819187842248950251586),(958,92368775725188),(960,1031445275444158597),(962,1026900988382969956),(964,954843394345042004),(965,864771401797632064),(966,1134987379439861884),(968,307042076661112988414421516332),(970,963850593599782998),(971,1035908187637710950),(972,684627416702812184),(973,1008886589873487968),(975,1121527164602957921),(980,128658364154028),(987,563017031013433421),(990,136905574113495),(994,15369412781),(995,810728206269186100),(1002,752161617890566214),(1005,1031448024491663570),(1006,9445872495206566863053),(1007,4612122914324513988628),(1008,16711983319),(1009,4612176960270029594628),(1010,136904298914002),(1011,1013430876867518624),(1012,76473561164703736517214302),(1013,118209446748295),(1014,17614238568164834107961725334996574212),(1015,15053034108739421585474),(1016,1031427681311695017),(1017,1139534415078260870),(1018,6913040454),(1022,54429382639636),(1029,1040431031000555669),(1034,118761685827750),(1041,14905446626656816316453),(1045,2150098844208105591415719610859524),(1052,262472608284899506942170570772),(1056,1117012568181407864),(1058,127008761233574),(1060,127008761233577),(1061,4612122903329531928601),(1062,57181517684830),(1064,77380587633871626778149068),(1065,125906229469332),(1066,554003234286264358),(1067,77380587534779240031101076),(1068,77380587534781988810170516),(1070,1116972980930379896),(1072,1040456870329131143),(1078,57181517627430),(1085,21460868502577773818322948),(1091,20771337609745775615891122542405337132),(1096,92919471218821),(1100,468430992672546863),(1104,2028468767025094827514121668313092),(1106,1819512527936544812),(1108,463924093772251215),(1109,1139548160517644476),(1110,8389378110),(1111,51682885672982),(1112,53332488609824),(1113,6308913214),(1114,968388282382753937),(1115,1139516820744962208),(1116,130857387319462),(1117,8188125246),(1118,1013432525396541492),(1119,51682885394454),(1120,126455917699124),(1121,50583374045204),(1122,846776246486589580),(1123,135802303979668),(1124,972894629648466067),(1125,1157562001754161216),(1126,123709554892936),(1127,128655814025388),(1128,118760209064072),(1129,495453140528439366),(1130,977380083239649332),(1131,119307280253012),(1132,119305065365528),(1133,119307280253024),(1134,119305065463832),(1135,51682885673030),(1136,1153060609539883224),(1137,119307280056404),(1138,544996034964226096),(1139,119307280056406),(1140,972861641279144000),(1141,1017919075747807296),(1142,1108012517094514854),(1143,14429962418),(1144,127008090284242),(1145,8389509214),(1146,30830486412040401280090116),(1147,7382745171),(1148,60479448473670),(1149,9003024536647971258573),(1150,47834460618772),(1151,977386682524106816),(1152,8389509182),(1153,6863004042621361627236),(1154,122060287959175),(1155,9334908288592877338778),(1156,8412724170455587283040),(1157,14496768136),(1158,2435078316766309433348),(1159,104463940657294),(1160,10268868744),(1161,1053948428160475305),(1162,977380085454536756),(1163,990910679573176468),(1164,1040455223679320279),(1165,76473782561661419192287373),(1166,5132068673494926748087891515539488),(1167,7382745139),(1168,136905640345652),(1169,16712106200),(1170,136903694188596),(1171,139104663568468),(1172,139104663273524),(1173,118757994471445),(1174,262470492037476332793191841836),(1175,135251876978823),(1176,134153036538003),(1177,1098995419684708499),(1178,9445872512250003554485),(1179,9003024538847128756372),(1180,12752068743),(1181,12953395335),(1182,1153060609606779061),(1183,633901773675270397285614624942),(1184,118757524668552),(1185,84122639433780),(1186,6912983102),(1187,68726255263797),(1188,1053959422941216942),(1189,1139529467276443796),(1190,118761014739080),(1191,1841985443277717510),(1192,1053947328648847525),(1193,119307280253014),(1194,1108004270019068039),(1195,1026904286045216792),(1196,118208842637460),(1197,14094074003),(1198,1745043),(1199,130857387475110),(1200,16980025492),(1201,12752117929),(1202,9297843613625530097688),(1203,16510361778),(1204,6641553030194527731764),(1205,1108004270018969779),(1206,92369245610068),(1207,123709555400902),(1208,6510305342),(1209,1728678),(1210,46733808001044),(1211,127005405552775),(1212,1153060608667254963),(1213,51682885484566),(1214,14429864102),(1215,118761551667348),(1216,118757524668561),(1217,1121523314164293729),(1218,8228238753808459759764),(1219,972870438983245957),(1220,16712122581),(1221,125909249728676),(1222,45633759518740),(1223,1182079707477549035912689670677829907248103428),(1224,1393962650317358500624415881583126218140696582),(1225,76171329700797830322028740),(1226,1135037411916849288),(1227,262473514794756239832709087236),(1228,1012666085185398941849200246788),(1229,103912238432364),(1230,53332153090118),(1231,16980336855),(1232,9335151505515361181892),(1233,448185073570311961972238917652),(1234,71334740861516985945653381),(1235,4612154448320481894468),(1236,1108019664456687764),(1237,9224471042172615540923),(1238,8275485591804860788177345702281220),(1239,16980025491),(1240,1121524962827796649),(1241,16980025477),(1242,8389492828),(1243,8389361724),(1244,122105566542203157305892908),(1245,436900847075991577),(1246,1153058410315284693),(1247,140754200477909),(1248,562985691106377760),(1249,68727664549933),(1250,140753193410736),(1251,53332622442513),(1252,140754200477877),(1253,414377898519330836),(1254,9445602263833211363488),(1255,122058542899360),(1256,53332153114694),(1257,4612100396326712680473),(1258,563017029805252677),(1259,3837377684775725842509),(1260,134153036538020),(1261,990895284665188492),(1262,1130530513351917630),(1263,67623992074260),(1264,58035080926042198874169369),(1265,563009333223923732),(1266,4612154448318535573557),(1267,136903761657952),(1268,864795044452089920),(1269,2251609936497372893390938420232236),(1270,1126021967399051474),(1271,1098981675319574661),(1272,1098977826827509908),(1273,382835108740366361),(1274,1126004373065261234),(1275,1139536614974136484),(1276,108307600261140),(1277,6308741171),(1278,414379000178581529),(1279,4612122915425703338009),(1280,563007134804353069),(1281,122602056810528),(1282,623996741502673509406526144672),(1283,869299194305052817),(1284,127006479278144),(1285,140754200461543),(1286,1053966021554659518),(1287,1126004373065261210),(1288,140754468937974),(1289,1031448573777313925),(1290,16712114366),(1291,238708374114467845),(1292,990895282853150867),(1293,7674638263316085088398),(1294,563000534983155732),(1295,117659019255903),(1296,9224480056518695886995),(1297,136905708437657),(1298,139105066983577),(1299,17181909145),(1300,14496768148),(1301,999887088206897294),(1302,68727664844892),(1303,136905574113433),(1304,108307734503444),(1305,68727664451629),(1306,113260906021007),(1307,1013402835629580436),(1308,1121489226686472340),(1309,136900540309652),(1310,136905708208309),(1311,1013430876867526816),(1312,130299510718512),(1313,486445941139071012),(1314,9683596973184652650833104695131647004783415599110),(1315,495453140528291910),(1316,4058752127208035762198),(1317,959366238378991749),(1318,7674633757517434462344),(1319,8188125278),(1320,1121523316177813639),(1321,7969952820925654245509),(1322,1108004270018969747),(1323,118761685827731),(1324,869298644079460476),(1325,128655814009006),(1326,495453140528439334),(1327,136905708437729),(1328,135253286338695),(1329,56826191909834379527757892),(1330,16040648878),(1331,33551491928950896100589612),(1332,12818817127),(1333,60479448473622),(1334,126457998540934),(1335,53332488675408),(1336,8412584591855373484132),(1337,554003234286264390),(1338,9445746396616225038496),(1339,9445872500154570481824),(1340,626468994951359375908892221589),(1341,9445746394417134698656),(1342,9445746394416664912032),(1343,9445746396066469306528),(1344,118757994471557),(1345,68727664844860),(1346,9076870067985174544455),(1347,972894630654935133),(1348,136905708314840),(1349,136904701681880),(1350,140753193410705),(1351,1108012514678292655),(1352,9335178538109449806012),(1353,1108012517093662791),(1354,990895284665188500),(1355,4612122914324849532953),(1356,126458065182804),(1357,1108012517093875847),(1358,124807187701924),(1359,30226576895548098724544516),(1360,135251876716679),(1361,15503605895),(1362,999903582626250897),(1363,936845490254913671),(1364,125906229543045),(1365,135255970693295),(1366,127006345150639),(1367,15503704245),(1368,1040450275138142343),(1369,1359935),(1370,516135),(1371,1026919679208005684),(1372,59380608065584),(1373,14899601568),(1374,8117414159882596286597),(1375,563007134804615245),(1376,626471412470813041120881918032),(1377,864788446912512165),(1378,1071978770998018193),(1379,118761685926023),(1380,6494006103054195196039),(1381,9445786931760106700972),(1382,9445872513900345131213),(1383,1139539361538744494),(1384,1581222),(1385,17181909217),(1386,1135032458745421929),(1387,563017030409093165),(1388,136901815607460),(1389,16711663797),(1390,17181909173),(1391,1098984424098644121),(1392,136905574113505),(1393,2007206),(1394,6913040422),(1395,1026937271394050132),(1396,116009819324548),(1397,68725785616455),(1398,1153027619291521184),(1399,64986330637898063820193927),(1400,136348636741648),(1401,1747442840008957956),(1402,20771662150581448055390039675198980142),(1403,4612172464368527310884),(1404,262468981064678267941168398340),(1405,7382720599),(1406,104466155307150),(1407,382843355748802580),(1408,1053948428160475281),(1409,15053020599039849799746),(1410,123314455468337336381194306),(1411,7822234720708013883476),(1412,7382769755),(1413,123314492361823285045502018),(1414,495453140394049613),(1415,7181500464),(1416,14429888659),(1417,9150454357554480742416),(1418,3173137230899041058820),(1419,30225949706249592599814150),(1420,14429986997),(1421,81919321194564),(1422,53332421550148),(1423,53332421550112),(1424,4501496501875354673202),(1425,9445872510600199241915),(1426,7674777876553801015436),(1427,105563921317904),(1428,1139531666433941652),(1429,120960709206197),(1430,1139529467276443853),(1431,6980165699),(1432,1116972981131706488),(1433,981897982156210240),(1434,3837377674879047172133),(1435,936845490254913669),(1436,121501739794452),(1437,130299510718544),(1438,1432212305764409390),(1439,1842039871855124526),(1440,7637744768020833730696),(1441,70730204146703035830247557),(1442,6494033124651959435400),(1443,6494033124651959386247),(1444,53332018831392),(1445,7181500496),(1446,1139516820744937641),(1447,59380608065616),(1448,138553766912067),(1449,563003285440167968),(1450,16912310332),(1451,8389435452),(1452,1135032464650698812),(1453,1182075624255299484123335678538351554777497620),(1454,66800715545551981398753420),(1455,8389484636),(1456,67077591769147),(1457,118761685901510),(1458,68725651243067),(1459,9150521906049252991096),(1460,8187682863),(1461,6174711875),(1462,6308634671),(1463,1098981675319459988),(1464,127008492937429),(1465,25390246427772384673071110),(1466,134153036538004),(1467,135254830145749),(1468,58830852235300),(1469,8744783630414852522182),(1470,4612154448320146350157),(1471,68725651284027),(1472,123314344747336099095494722),(1473,468430992672219143),(1474,468430992873758767),(1475,262473817100029646078455365636),(1476,79791502319927639974920196),(1477,3837386691975785865248),(1478,139101174407316),(1479,139101174407332),(1480,468429892825489444),(1481,168797668150216573936684183442075429158916),(1482,1153060608130326709),(1483,876638),(1484,6308765755),(1485,15053101663283588055116),(1486,134702322122836),(1487,1108016365720871127),(1488,5192923329947630627136762545610900),(1489,633901773896676362166603358240),(1490,9445872513900345000045),(1491,67076719501344),(1492,9445872510600803426485),(1493,68723839295520),(1494,37782953708079925550268453),(1495,108312969494662),(1496,68916630846242718391238756),(1497,414377896640176147),(1498,1026940575633997924),(1499,414377900465856589),(1500,15503909077),(1501,14429962421),(1502,9003002017000365523125),(1503,12818792542),(1504,1108007568621101235),(1505,8744783632612264771732),(1506,134153372082324),(1507,436884902143983641),(1508,7382483003),(1509,66800826171964430826479758),(1510,8634058129426028748932),(1511,981902380337037398),(1512,2150168177918171692144604718940204),(1513,310765968152494085),(1514,76473561164711435246616748),(1515,14295769269),(1516,1040450275608494216),(1517,792726454291169289),(1518,14942340134597927993410),(1519,14610298741271156064322),(1520,77380587534779238151618708),(1521,563003286044188704),(1522,12839492374438441771084),(1523,9076838537839242690726),(1524,3984965149814424215629),(1525,972891882479747205),(1526,68726725247067),(1527,1108004270019068111),(1528,8412688191692588777604),(1529,118761216065669),(1530,8412688191693260423366),(1531,8389451838),(1532,1040453574210543748),(1533,563010433339629601),(1534,15503605935),(1535,454892702778163205),(1536,16040730798),(1537,114905475416096),(1538,31435871794158843363450912),(1539,15101304899),(1540,1468220762757849127),(1541,968389931717247108),(1542,468430992672694351),(1543,1107989973884592297),(1544,1315111018065862660),(1545,454914145603756037),(1546,563017030878896181),(1547,9335151485721131761812),(1548,1886474563802689492889026456379398),(1549,99517145022617),(1550,1153045214162182304),(1551,8389451870),(1552,1139547611433017560),(1553,1035950524204638342),(1554,68726389776432),(1555,756688859836784772),(1556,7969808683744795762820),(1557,118758531342352),(1558,127008090284179),(1559,972877036053012613),(1560,9335065929974743072916),(1561,125907236061293),(1562,563005484933062709),(1563,125355600846953),(1564,30225949706249592599789572),(1565,486445940870610961),(1566,950343643813716100),(1567,53332488224785),(1568,815249950120132740),(1569,118761685311583),(1570,108864805601361),(1571,9445746396616224669841),(1572,126455112474729),(1573,76473782561666368001245357),(1574,2150168177918503760565026880471084),(1575,959370086871089300),(1576,869299193499721888),(1577,1108016365720551590),(1578,92369245610118),(1579,47833453633555),(1580,99517077823622),(1581,959366237707739270),(1582,8633945525690375291025),(1583,414377900465627161),(1584,6308913231),(1585,136905708437719),(1586,869294245159903327),(1587,9003042553245705347282),(1589,1035925232349929606),(1590,262473514684107295087332081684),(1591,59380540940324),(1592,18112881628079766083735017805909639172),(1593,68726054076466),(1594,9003002018649834406021),(1595,981901280825409620),(1596,436884899660742676),(1597,9445872513900345000129),(1598,1076482369484349600),(1599,120960776315013),(1600,66527702065219),(1601,8302034753247350751377),(1602,8302034753247350358161),(1603,423386199231766547),(1604,130857387704535),(1605,1108007568822436055),(1606,2109563740700344019438136146837508),(1607,1031443076219551892),(1608,8449559153044570308740),(1609,9445746396616225063057),(1610,118760209064084),(1611,118758598451348),(1612,1031427680908943508),(1613,92919739654279),(1614,1040450275608395912),(1615,1787984030600568836),(1616,127008962683044),(1617,129757741752484),(1618,9335065929974743187604),(1619,1153027620231151769),(1620,136904097587413),(1621,1153058410180960472),(1622,9335174021313602404500),(1623,9002984002601856114836),(1624,468429893161033796),(1625,118758598508697),(1626,1121515068901204103),(1627,130307430326444),(1628,16040845486),(1629,1153045214564942040),(1630,9445746396616225063119),(1631,1153058410180837587),(1632,1099008066820260053),(1633,139102651064525),(1634,53332622385169),(1635,8633945524590058242201),(1636,972865490711117959),(1637,118761685901447),(1638,15101255815),(1639,8302034753247350726816),(1640,1031445275444158612),(1641,1031445275242569881),(1642,9003002018649833898131),(1643,98531217857769513719308294),(1644,1031443076219043987),(1645,1099005318040944804),(1646,8302025743848535875744),(1649,1153045214430691536),(1650,1013431976714764496),(1651,138554371571901),(1652,9224385468831423414426),(1653,1121517267924459673),(1654,1031443076219535558),(1655,129757741613093),(1656,8228220748206714683528),(1657,127004935749768),(1658,135254628827351),(1659,1841981044291584004),(1660,6510272579),(1661,954847243642388564),(1662,972877036053012627),(1663,118757994471559),(1664,123709554892948),(1665,68726389776420),(1666,118210252128422),(1667,139104933036248),(1668,136905708208307),(1669,123709555024025),(1670,972891881876037785),(1671,9335065929974743187652),(1672,15503605929),(1673,118760477499525),(1674,68726725238869),(1675,136905708314849),(1676,17614380569795092101626884830165221424),(1677,16711983320),(1678,16711983257),(1679,125906229428372),(1680,108312634007700),(1681,123706400833689),(1682,123705326993544),(1683,810740302977540228),(1684,16040706225),(1685,9445746396616225054880),(1686,463924093772275791),(1687,127006345150630),(1688,139104933036185),(1689,139104932913305),(1690,47834460635158),(1691,563003286044188752),(1692,73753182891143742128226472),(1693,10847153946333888954374),(1694,127008962560169),(1695,15089819494550180372486),(1696,563003285440069692),(1697,981897982155882520),(1698,626473226745193409614288773301),(1699,1053966022494265479),(1700,1013431972284997774),(1701,633901773896676369865131942062),(1702,563017029805056045),(1703,87971199090833),(1704,779215655408902277),(1706,1468229559052197894),(1707,9335178535360133865660),(1708,1139534415213011140),(1709,5192923331761572794916313897599148),(1710,105007723020320),(1711,1107991623152033961),(1712,2515291169097210980392989583048770),(1713,1103479775576621203),(1715,1139536614974202029),(1716,125908511531156),(1717,860283747437953188),(1718,1433766),(1719,1433769),(1720,125908377297060),(1721,9335178535359059173437),(1722,76473782561597640269111313),(1723,121502545199184),(1724,815248301188522150),(1725,106115624304816),(1726,16712106199),(1727,1130538761300140230),(1728,14966276199),(1729,140754200305817),(1730,68726389743703),(1731,68726859505751),(1733,563003285574426644),(1734,11342651540),(1736,761196308224704647),(1737,2040021),(1739,262472003526792244406432153644),(1740,1031445275242807444),(1741,1067471872701530248),(1742,9003042556543770403012),(1743,382838957635182617),(1744,563003285440184340),(1745,15906668685),(1746,92919471218836),(1747,1022438075987951764),(1748,53332622811168),(1749,118760544960593),(1750,17181909236),(1751,16712106137),(1752,9261364524271848161428),(1753,959359089606967428),(1754,68725651284021),(1755,53882177339442),(1756,9150274193225535225976),(1757,2515281262251981731508037960171586),(1758,436899747228819481),(1759,96768365895815),(1761,1116976830227726456),(1762,12876304794493026664514),(1763,7896165820435117408342),(1764,262463237744553761983627837444),(1765,1747451633954234372),(1766,135255904018598),(1767,1108016365720871081),(1768,135251877028009),(1769,626471413061316077541223923881),(1770,1139548710138904745),(1771,3910970977696532979718),(1772,60478978646078),(1773,1139547611433017559),(1774,53332488675360),(1775,436899197473169440),(1776,60479649800254),(1777,1008926177124515936),(1778,1139532215585275928),(1779,495453140528029734),(1780,122060287959250),(1781,122060287959187),(1782,96768366002309),(1783,1067474069577007252),(1784,1728702),(1785,262472305979671137239970709570),(1786,247607957346947703477347958790),(1787,67077457903695),(1789,1040455773166313607),(1790,119687567288493311217205314),(1791,990909029164458132),(1792,120960574496901),(1793,269902968825080357342314709038),(1794,9076870067985174806697),(1795,130857387729065),(1798,97311141642272),(1800,135802303979684),(1801,262474119257666047147430658054),(1804,118757994471571),(1805,87971198992517),(1806,382835107062530056),(1807,140750441808032),(1808,121502545084448),(1809,495453140125351953),(1810,2535571103424878000936832075251758),(1812,123705796796552),(1813,1031445275242807317),(1814,896301547998199940),(1815,896324638145159302),(1818,9335065929974877429893),(1820,15100879001),(1821,135252682260531),(1822,32989308690468),(1823,67077122302031),(1824,727945316943233637798139060247),(1826,123314344738327250707513410),(1827,382843355748802585),(1828,7382507579),(1830,51682885640271),(1832,57180980633648),(1833,8302034753247149031569),(1835,68726725271643),(1836,123315045764145496331927584),(1837,15089828501747556081668),(1838,68726724976693),(1844,495453138984509485),(1847,2150158270771006118243477641109550),(1850,13429788191944442781740),(1851,2231327531125884027896671372673030),(1852,68723839320109),(1853,123314344747336649186754592),(1854,17614238568165740802326436309092384812),(1855,9335178535360133824705),(1858,8302034753247149424800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695797,get4 s2695797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ec0db86890115 0x1a2618482b102a2 0xf844da880f0a2a 0x5dc144865907ae) (w 0x30e4634c5211006 0x1fec069880508ca 0x1fec29789ac99bf 0x1a244074ce19012)) (q (w 0x139467083d709e6 0x1dc2908cdf08ce 0x1964222880302ee 0x1de14480d3100a) (w 0x1a265c08bb70aa5 0x1dc37285271bfa 0x42c0898e5b0db2 0x4b440487fb088a))) (q (q (w 0x1de4d180d701ba 0x163c16181d90df9 0x15b414385ab0b12 0x66c40386270cce) (w 0x265c3a8838309aa 0x11141b58c39135a 0xdfc40288090ff6 0xa5400483610802)) (q (w 0x201463488050cb2 0x1194222848f115e 0x35c06e80d3025a 0x15820cdc0771346) (w 0x1e84161c43f0d96 0x1a3408e816302ca 0x1de437184f9008a 0x1fec33587350782)))) (q (q (q (w 0x123c20085211012 0x133427288030ff2 0x4c21b84208dfb 0x1df410785eb012e) (w 0x4c4099808b0c22 0x5dc0a68151026a 0xc245b781bb036e 0x13cc1ed83e3101e)) (q (w 0x119c27286fd07ae 0x201432c88030336 0x35c06e80d3025a 0xdfc45785211346) (w 0x242228077091e 0x108634483c08337 0x148c08e80450dc6 0x1fec3fc819b02d2))) (q (q (w 0x268c06b80dd1012 0x22bc222848f0802 0x268c0698bc500ee 0x1de09688050cb2) (w 0x1cf2096c6930549 0xf020cdc2eb0402 0x20841a984eb15d6 0x1a2612283148403)) (q (w 0x26dc47988ad058a 0x2e5c201892c8dfb 0x39123a8c35311e6 0x1cca4d1c8211cb6) (w 0xc0c39149ad8dbe 0x19ec10683c08e47 0x22a5dbc52d0a5e 0x1a14219843f001e))))) (q (q (q (q (w 0x15840a882310bbe 0x171c18186510d52 0x240c786c50a2a 0x42c0848c38978b) (w 0x5a42a94c6986a6 0xb8c0d082a499bf 0x1afc26885c499c3 0x396c36f88a50d7a)) (q (w 0xf7c06f836719c2 0x31a22e2c10b0212 0xca44fd4d5387be 0x354c01489f3054a) (w 0x1fe42e28b17023e 0x11ac1ef88090ff6 0x122c3fb80df08d2 0x22bc0858109088a))) (q (q (w 0x97455c4d6580ee 0x171c18183490b96 0x13ac47a880f0d8a 0x122c23487fb077e) (w 0xc740c1810b0212 0x11ac1b388af1aca 0x1dc22287f701be 0x100c47984f89b13)) (q (w 0xf7c4048d890782 0x1dfc401848b08d2 0x37c23583671cb6 0x1dc45784450fee) (w 0x27341604d898ff6 0x1aa41a48633127e 0x273600486510d8a 0x23cc45682450ea1)))) (q (q (q (w 0x273440784eb05d2 0xa9413f828105b6 0x20146a9802913e6 0x35940c1831d1b12) (w 0xf7c27288af0916 0x1fdc06f846908d6 0x1d464018077088a 0x46c08c80451711)) (q (w 0x1bbe3778e5b091e 0x20243fd83671c8a 0x1114234846b07be 0x37c3fc875109a6) (w 0x13e24e6c0770fee 0x1de401482a505ca 0x14bc1e087351cb6 0x1fec3fc89cd18da))) (q (q (w 0x11a423583df1012 0x37c3a884d3088a 0x1dba4e6c0770fee 0xe24141856918e6) (w 0x123c08d80450dc6 0xf043b38e5b0eba 0x134c23483df0a5e 0x111406f846b06ce)) (q (w 0x1fdc40487fb0edf 0xb025c4c75100ee 0x4c4333877d00aa 0x9fc3118d3b100e) (w 0x396c00c802913e6 0x391408587fb0e36 0x60c18e815d02c2 0x27345c48c6d0912)))))) (q (q (q (q (q (w 0x200c3a8852109a6 0x11ac1ef88090ff6 0x11143fb80df08d2 0x5a4372475180ee) (w 0xa840f982ea8dcb 0x376430f8683062a 0x1cfc20186e50d72 0x1b7c36c8b810e8a)) (q (w 0x11ac1b38e5b0dae 0x111423484ef0916 0x20e4457810b0212 0x20243fb80df0ea2) (w 0xc52372c0770ff6 0x1d3612283c10e9a 0xa0435c89fb0806 0xa40b489f30c3e))) (q (q (w 0x1b9458b8c69023e 0x22bc24581090216 0xf7c3a8883909ce 0x202406f846908d6) (w 0x111403b87f70ff6 0x1b961738ad680ef 0x2bec1c485990c4d 0x25823a8c3bf09a2)) (q (w 0xb7c33f483981ea 0x2b5e2628980939b 0x2e2617e86c50699 0x150c27286d11279) (w 0x43249ec4ef0fb2 0x2e044cb86ff0006 0x19e435c840318d3 0x12c1ef8153127a)))) (q (q (q (w 0x54c6344c7389ce 0x384a634c4e707be 0x2ad44a24d538806 0x7742d54ab590da) (w 0x19e45df82ba9acb 0x233c15d4d898c66 0x100c3084d8f8012 0x1a041e04d9587f6)) (q (w 0x370635f86bd0806 0xe042f68afb132d 0x1a04201877a9bf3 0xd1a704c6bd0d7e) (w 0x17d435f4e0b863a 0x385604780589c1f 0x1d8a70bcb8d0f81 0x27ec35c84190806))) (q (q (w 0x1af2713cb970c3e 0x1542718c683058a 0x13ac3b34e3387f6 0x14544184e3789e6) (w 0x38f61708e3c9c87 0x11aa5f2c3bb17c9 0x228254fc469153e 0x1b8c3bf83bb17ca)) (q (w 0x122c013887a9143 0x54c22288af08ce 0x391616d83c890f7 0x1d3e3bd83e30e9d) (w 0x1d3a693c0311a4d 0x123a3a7ce51099a 0xf0437d8401021a 0x54c2228d3f0016))))) (q (q (q (q (w 0x206a005c0d901c2 0x1bee4458831171e 0x392e1b587550e21 0x6f2727c63b0b11) (w 0x241074e558bc2 0x233e00488ce841f 0x26a23d4c0090f51 0x244e249a98012)) (q (w 0xbde00482f6938b 0x264a179c00905e5 0x2417c49938012 0x296e0048a5a85f3) (w 0x2542506c0091419 0x2456549518012 0x2b3e0048ace9597 0x3a17ac00905e9))) (q (q (w 0x2449f400f8012 0x2c060048b00927f 0x52009c0090025 0x245a140158012) (w 0x252600489489687 0x31725e6c0091799 0x245464c5d8012 0x35160048d44951b)) (q (w 0x244a6a5c0091a95 0x246a349138012 0x2f560048bd49a8f 0x331a116c0090459) (w 0x244d84cc78012 0x374e0048dd29363 0x37520e7c009039d 0x2f448640098012)))) (q (q (q (w 0x60c3e64dd582a6 0x9741a14e5f82f6 0x398e00787c69cc3 0xa1e4da82871641) (w 0x179a347c68f1641 0x54435683f51bde 0x54009879687eb 0x1dc3df4b21801e)) (q (w 0xd8c4cc83c09ccb 0x11a42338b6b01ae 0x2c9a5b5c4451826 0xdfc2474b2782ea) (w 0x39ae0698d8c9ccf 0x398e00a80131cc5 0x39b61a189cf1225 0x206a738c193146d))) (q (q (w 0xd0a391c0d30e46 0x3a064678e739226 0x3a0e00780150ef9 0x331e66381ad03e1) (w 0x24fc17686871ab5 0x2e24136876b1226 0x244a5c4c65505fa 0xd341a38d5b862e)) (q (w 0x2b3c4898aec9d0f 0x2582576ce8705e2 0x35c4cc4e8981a6 0x3a2e22287c1103e) (w 0x1a6a746c0810075 0x1142474e8f85ca 0x35c72d811d0dc6 0xa7a748c44502d2))))))) (q (q (q (q (q (q (w 0x1ec1d94e938c3e 0x3a5e0be8a369d2b 0x3a6616e82e30e49 0x3a6e3e680df1035) (w 0x1a6430f8cef053d 0x392c0d34cef8b96 0x3a7e0e681ec9d3b 0x3a8640e80df0f9d)) (q (w 0x1ab404180850bcd 0xb8c4964ea382a2 0x3a4606e8e909d4b 0x28da753c1d10571) (w 0x36944014ea981ea 0x351c039877c9d57 0x4d4262855d0246 0x160a756c22d0262))) (q (q (w 0x6242dc4eaf8b9a 0x2c2759c0f51d63 0x17408e4eb58126 0x39c079879a9d6f) (w 0x20c099820e9d73 0x3aee17b8151029a 0x1b4c2bc821b1b95 0xa9430f80290d2e)) (q (w 0x42c0848e470542 0x23fc6594dcb81be 0x19640d889d891ff 0x231c0d48d8e9d7b) (w 0xc841074ebf8552 0x15a469d4ec18646 0x3aa60c48ea89d87 0x2bb2762c07d1215)))) (q (q (q (w 0xf7c2354ec7831e 0x4cc7394ec98ef6 0x18fc0d88ea29ce7 0x195418482ad0552) (w 0x396c5e9846a9d97 0x3142748c4451d22 0x3846ea4c5184e6 0x122c02588c31d9b)) (q (w 0x27d2767c8af088a 0x21ec2344ed18c62 0x58c6d24ed3888a 0x3b5646180d30a9e) (w 0x3b4a60dc1711835 0x20e43fb4ecf9d9e 0x3b4e0d489d89073 0x3b5e0e6809700b1))) (q (q (w 0x3b3276cc16b138d 0xbda76dc48b0096 0x21405c815104de 0x89c3554edd8876) (w 0x206c42988809dbf 0x8b6098822c9dc3 0x1e62771c3e90765 0x3a52772c0ed01fe)) (q (w 0xa454f4e95887e 0x220c69e88809dcf 0x3bae75c8da49dd3 0x2a7a776c1111d99) (w 0xa0c01486970af2 0xa84152846b0c3e 0xb947768eef888a 0x3bc606f8ecc9ddb))))) (q (q (q (q (w 0x12c08881531dd9 0x3a0e0098e829ddb 0x164e01482e30b25 0x2b440ba81e30769) (w 0x153c7488b8083c7 0xa246884e9182d2 0xbdc54a820e9de7 0x34443218848952b)) (q (w 0x21ee277887a9deb 0x21ec4078655182d 0x1cc034877d051a 0x1dc294817b0242) (w 0x305e06987f71cca 0x305c40181930b71 0x31022dcce6501a6 0x48456f807300d2))) (q (q (w 0x203c32a80f5030e 0x30a256fce651b16 0x200c0c984c5185e 0x1fdc73285b915be) (w 0x385c3ec45b98ff2 0xfec1e04adf8f86 0x154458f8da91cb6 0xd4c294811301ba)) (q (w 0x21ee294887a982f 0xd0c3ce8163138d 0x25c0e6805900c6 0x244c1078799119e) (w 0xa2c14681a9035e 0x195417e82ad0552 0x1f043e1887b0fb2 0x22bc2dc80d3182e)))) (q (q (q (w 0x11144ce837f0a52 0x263c5c6845a812f 0xbec64c8a7106ce 0x258441e41cd888a) (w 0x73656f81cd10f7 0x15a40ce85cb0af9 0x19545c78b4d1ba6 0x3bcc3ec87d10f9e)) (q (w 0x2252538c2fb1d7a 0x2916222845b148a 0x1ab42f383e916f5 0x29c45228655169a) (w 0xbec1448ebd1b12 0x1ac3c545e788be 0x26cc07683b5148b 0x7341b085e7107a))) (q (q (w 0x19ac24285430996 0x12c1bf835308be 0x362c29488af133a 0x139c272846b07be) (w 0x16e4222809708d2 0xc0c18e81e2839b 0x16e40e68811104e 0x19ac24285430996)) (q (w 0x362c4ce837f08be 0x111404b846b06c2 0x22c31f891a812f 0x5441568ecb0352) (w 0x73615f86550552 0x28b416d846514c5 0x214c3e785cd1506 0x21243cb41e381a6)))))) (q (q (q (q (q (w 0xa2417d8ebe8bcf 0x298e0e98d2e9237 0x16e4538c0d31235 0x2dee72d8bb695bf) (w 0x3744cc8ef31069 0x20a43e18bb701ae 0x2b7e2dc844515be 0x5320f1c67b03c5)) (q (w 0x244c36a4c299ce6 0xbec0a682fb0266 0x111423484e50b72 0x298c3cb4c4182ea) (w 0x1b543c2825d1a32 0x3af4144893b063a 0x16e417d80ed01fe 0x5d433d820d06a2))) (q (q (w 0x111423584691882 0x3a02620cadf012e 0x233c0ae4c998266 0x93c1074d199932) (w 0x231c0a681a90266 0xa144cc4dd38552 0x1a3c2ed8d97106a 0x27a434b823517fa)) (q (w 0x20cc1b38dd305b6 0xd4433d844510a6 0x3842142c28909ca 0x27a41078dd38352) (w 0xaf415b83230642 0x3b407f878b03a2 0x1f0c0bb8289050a 0xd445db8c411062)))) (q (q (q (w 0x111456f846b08d2 0x19ec10680970b72 0x2b7e64c814c850b 0x296c620c1cb15a1) (w 0x60c18e8e179cda 0x16e4142881b1022 0x22a142c521012e 0x5241a183f304f2)) (q (w 0x6bc64c88cf15be 0xfce0ba82a90352 0xc2472181770399 0x34c5388831107a) (w 0x29c63628b88839b 0xfcc52ccc4114b1 0x244c065890695bf 0x22dc17e81af0f36))) (q (q (w 0x1bec49d831d0512 0x9743a746fb9116 0x29c442f86d51186 0x2b7c0ba86fb14b2) (w 0x16e404b8285039a 0x22de6b782f4839b 0x572483c65516ea 0x3b0449c878b0196)) (q (w 0xa244ec89ef0352 0x195448381770612 0x16e40e68831107a 0x7361428521012e) (w 0x206c0698bc50e45 0x29663628ec68e47 0x206c4088b89904e 0xa1404b85b9039a))))) (q (q (q (q (w 0x1d1c71b86fc839b 0x2f40f180dd0db2 0x100c457804b06a6 0x1114245867b0d72) (w 0x78c0698ade83c7 0x6520f1c5b9039a 0xb2c34786270b32 0x19ec35c8e310cfe)) (q (w 0x100c1a8874c832b 0x654222848b0d72 0x1ae41a884030ec6 0x13cc275846b0916) (w 0x111433d88ad1186 0x2b440e2886c850b 0x5d437d8a7108b6 0xa142dc809715be))) (q (q (w 0x231a0f1c1cd03c6 0xadc15981cb13d2 0x34c43d88ad061e 0x32c16c820e88b7) (w 0x24e415b878b0396 0x27bc0d48ec10012 0x241c32a828913b2 0x1bee76089628d1f)) (q (w 0x22dc347474d85ea 0x78c22d8285107a 0x1bf20f1c1cd0b72 0x1b6424587470402) (w 0x22bc0858e5b041a 0x2e2440984450cf6 0x1f0440880d701ba 0x8041428b888403)))) (q (q (q (w 0x7340f1881b1022 0x3aaa04bc5b9012e 0x3d4294817b1ce2 0x19c26288e8839b) (w 0x25c0e685b883c7 0x8060be88fe839b 0x25c2dc81cd1062 0x28dc40d41cd8a52)) (q (w 0x14a404b89690b72 0x356c1a6445b839a 0x244c565468f994e 0x1b14347830105e2) (w 0x39c0f187c685e3 0x73440d845b01e6 0x73604b85b90a52 0x78e04b8c1b0b71))) (q (q (w 0x369422dc1871021 0x1bf60f185b9012e 0x3bd41878945103d 0x172c5ea487b9272) (w 0x26741bf887a916f 0x206c07980e70f8e 0x1bf42dc8097088a 0x209c17881e3039a)) (q (w 0x116c37e80d3050a 0x25c0e681e31022 0x3ac473240978b72 0x33fa0e6c5291006) (w 0x3e43be81e3898a 0x39940be81cd01d2 0x33220e6c5291006 0x14541164285898a)))))))) (q (q (q (q (q (q (q (w 0x48c039877d02fa 0x203a116c4c5050a 0x1dc76784ef1072 0x3acc40142859cca) (w 0x73673281cd050a 0xbcc7608629181d 0x6bc15f81b5055e 0xd9c37742858512)) (q (w 0x692178c44508ca 0x15ec2bf80dd0bb6 0x2dac2b482f108d6 0x2edc3898ef31106) (w 0x14bc2968097088a 0x14a40e68ee1108e 0x2dd44f8874c88b7 0x116c44545b98caa))) (q (q (w 0x1f3429481cd120e 0x374371445b8a52 0xbc45ad46fd81ae 0x2edc29688c305e3) (w 0x834222848f06a6 0x2dfc143474d8cf6 0x35c06e8465132e 0x2edc297852d0e9a)) (q (w 0x834222848f06a6 0x1cca143c67b012e 0x26d42b88627017e 0x9c232899716fe) (w 0x1e6205fc7630cf6 0xd7c2f34733850a 0x3744cc82850bcf 0xd4c222873301ae)))) (q (q (q (w 0x94608428586fe 0x1f442b4857f0af6 0x2aec17948398f9e 0xa140988177029a) (w 0x139441c86fd007a 0x148422280bf08ce 0x83422d852f0a5a 0xd4c5db87130cf6)) (q (w 0x7347798853012e 0x1ccc463892e850b 0x1b8c55d80bb05e6 0x1f441b381770706) (w 0x214c14483530f9e 0xa1423582871de6 0x2edc22d8521039a 0xa16222848f06a6))) (q (q (w 0xa1e14485b90fb1 0x3bcc2dcc9611139 0x35c22289990e67 0x23a64b0889490f7) (w 0xf044eb85690e65 0xa1c47480dd10f6 0xd4c297852d088a 0xbc41e0487b90a6)) (q (w 0x14b423588c307be 0x111424783530a5e 0xbc443d81cc85e3 0x11142478285050e) (w 0x20e2142c1cd012e 0x54c5db80bf0e26 0x834297852d088a 0x1a178c67b012e))))) (q (q (q (q (w 0x3745bd8c0702ee 0x148404b832505e2 0xa14779885308b6 0x1da47614007839a) (w 0x240a178c7cf0fa2 0xbcc0a682a90266 0x2dec1b381771576 0xd445db871b05e2)) (q (w 0x1c461846b09ca 0x122422d8521088a 0x7341428ef310a6 0xcc41638730800f) (w 0x1c5435b86b10c4e 0x16e472088d30ad2 0x1224222811311d2 0xd4416742c78212))) (q (q (w 0xa1c16388c308d6 0xa144298ef3000e 0x14a40e68097088a 0x374a003c52f0a5a) (w 0x2aec76082bd05e6 0xa2449c81d102ee 0x11aa142c7cd1dca 0x1ec2143c4450e9a)) (q (w 0xb1e1b388810586 0x3af416d8c330d2d 0x58c0b282c70362 0xa1c72d801f023e) (w 0x19ac346867b050a 0x13942948521064a 0x230c1ef83c106c2 0x11ac1a8852f0a5a)))) (q (q (q (w 0x14a43bd844501a6 0x14bc29688c307be 0x1114069846b06a2 0x1e0e68097000e) (w 0x2fa142c5f50d75 0x2fe33d820d088a 0x1c143cd8d0399 0xbc676082b6858f)) (q (w 0x223444e82f51d79 0x1cc60d48ec088b7 0xb1a3a6c2f513b2 0x2642003c00701ea) (w 0x43418986f91c6e 0xd4c5cc867b115a 0x22bc222848b0096 0xb1e4a78b80821b))) (q (q (w 0x396a143c0f5050d 0x43427583c101ba 0x122c1a9867b041a 0x111423580bd08ce) (w 0x3bcc3e8410d915e 0x23cc201810c9073 0x23a2086c4450916 0x214c77985b9109a)) (q (w 0x734222846b01a6 0x16e604b8007021a 0x21ee05e84651321 0x166431380c51c4d) (w 0x21ec46184eb1c26 0x23cc10683130806 0xd4c5cc867b115a 0x22bc222848b0096)))))) (q (q (q (q (q (w 0x36dc5b540c5812e 0x1ccc47483810ad2 0x12c6ea844510a6 0x122c013846501a6) (w 0x9c4d688af088a 0xd4c5cc81cd017a 0x22bc222848b0096 0x1c2dc80c5012e)) (q (w 0x19646a289628b33 0x3bcc446889d08b6 0x1cce1848ebc88b7 0x1dec43dc681149d) (w 0xd9c22d88e98702 0x36241ef84e506a6 0x1d4427c445b8512 0x1b8c4d687610efe))) (q (q (w 0x122c02583531732 0x116c0e648ff888a 0xf7c47f84450916 0x22bc06285991186) (w 0x116e2dc8097000e 0x42441c884d1bf1 0xd4c0e6845b0006 0xa1c45784450916)) (q (w 0x166446183df000e 0x7fc48641cd8b72 0x47a0ffc445153e 0xd9c639845b82d2) (w 0x20e6192866b003e 0xc941448d891279 0x20e40ff49038cd6 0x230c0e689030212)))) (q (q (q (w 0xd4c14385b90b32 0x22bc222848b0096 0x2402003c097000e 0x159c2f586270832) (w 0x74c1bf884912be 0x2dec3b18e8b091e 0x111433d820d176e 0x35c297852d1026)) (q (w 0x70a0e6c7c101ba 0x7ac59b80b90452 0x74c03d843f1b9e 0x17ac46087a30cce) (w 0x1d3c308825d04d2 0x7343bd83e307b6 0x119c0698e9702ee 0x204c04b844508d6))) (q (q (w 0x206c297852d0fee 0x373a0e6c0070a52 0x7fe3338d3d14ca 0x14a440d8e390fed) (w 0xb0c3d14287800e 0x7c0bb811f02ca 0x2fc46186ef09ca 0x19ac222868d176e)) (q (w 0x206c2908813064a 0x73414387c10a52 0x1c04b852d0a5e 0x59474a87a2817f) (w 0x384c022811d0587 0xd84409836316d6 0x184220cc37f0f82 0x34f41ec83e11182))))) (q (q (q (q (w 0x122420c881d132e 0x14a440d881306fe 0x1c3fb852d0a5e 0x381c4604419812e) (w 0xf8440e86110bd6 0x123c4d1836307b2 0x111401384650832 0x73429687f71026)) (q (w 0xa1e00382870f82 0x2fc14382cf1185 0x14a4296852f039a 0xb1a05fc0071026) (w 0x3a5c40f881b1a5a 0x1fdc40981111dea 0x34c245804b06fe 0x119c457846b017a))) (q (q (w 0x73600380bf088a 0x263c1f183db169d 0x1dfc5f288f50ea2 0x37437e89ad0ec2) (w 0x2f40e687c1182e 0x204c2358467021a 0x122c0258b99000e 0x25c05f88af088a)) (q (w 0x3a5c76a881a817b 0x4363fb80d308ca 0x213457d84231ac1 0x204c26288c10762) (w 0x73677a881f00fa 0xdfc77a884d103d 0x2fc3fb84450916 0x206c6348287800e)))) (q (q (q (w 0x43446183df039a 0x44477a881f0702 0xd84457804b06fe 0x1fdc222848b018a) (w 0x43605f80bd000e 0x23fc00f82c3023d 0x122c1b0837f1036 0x119408487f7088a)) (q (w 0x5a471941cd87be 0xb0e222848b1d22 0xa1c4508c8d06d5 0x11a401386fd0eae) (w 0x1f0408482c3039a 0x12c05e80c5021a 0x111405f88af0916 0x1e0038813012e))) (q (q (w 0x1f423580d31221 0x86c14f4097888a 0x1aec303832e817b 0x1a5c51988a5017f) (w 0x1d8c062c67b05ca 0x1c1cb852d0a5e 0x30a44b18a5a821b 0x5dc08687c3063a)) (q (w 0x13cc23580d301be 0x139404b8007088a 0x3a842b389d6821b 0x199c0e98e070b52) (w 0x18442f585ed0fa2 0x37c3bd83e307b6 0xa54222839708d6 0x14bc2968529000e))))))) (q (q (q (q (q (q (w 0x11aa086c097021a 0x119a0e6c2951d36 0x111404b81cd021a 0x3ab204bc529000e) (w 0x11ac23380d309ca 0x25c732880302fa 0x25e2948521088a 0x43676089cf041d)) (q (w 0x73618e8a5b1cd9 0x24e2143ca5b1ce5 0x2da419742c7861e 0x20c41728eee8833) (w 0x34c75c803d1276 0xd4400381711b4a 0x16662948e39012e 0xd44297852d059d))) (q (q (w 0x39ac46145b98a52 0x166604b85990b72 0x1f0a1a2c2e50689 0x184a0e6cabb039a) (w 0x1bbe5b486078bea 0xba417086931b2e 0x7343b78c6d1b96 0xd1410685290a42)) (q (w 0xd445db871308ca 0x1c04b85990cf6 0x5d470b41cd82ee 0xd140e68831063a) (w 0x19ec294852108ca 0xd445db8713000e 0x3843f141cd812e 0x14b40e688c3136a)))) (q (q (q (w 0x73600380970a5e 0x7360e685b9012d 0x344477a8a651171 0x82c3e881d31576) (w 0x14bc296800b132e 0x5dc070809706a2 0x111462f87cd1186 0x14842948599039a)) (q (w 0x381c3e8400b800e 0x3a8430885eb0bda 0x2c1b183d907c2 0x317c04b82951186) (w 0x16642228007039a 0x29941918c7c8017 0x83a0e6c8490b52 0x4cc098877d010e))) (q (q (w 0xadc0b0815d00aa 0x1fe455d831d14b6 0x1562728465068a 0x3843138571132d) (w 0x26dc4da84690532 0x8345db871300aa 0x148400384450cf6 0x25c1a8852f0a5a)) (q (w 0x14a44018e6502fa 0x34c11640558016 0x15440785b908d2 0x2c732880302fa) (w 0x11142908529012e 0x38436c8e368017 0x156235846701b2 0x1d140ca83450629))))) (q (q (q (q (w 0x38dc39b87630e1e 0x19ec106846509d6 0x23cc2018055048a 0x11141cb848b0096) (w 0x3640708dc880ab 0x26dc2348d4d1c62 0x23cc025824500aa 0x22b41cb88af0916)) (q (w 0x2c00384450cf6 0x20d452c889c80ab 0x12c486408783a6 0x122c06f80d901c2) (w 0x11141cb88af08d6 0xa9204bc00b000e 0x2a7c08f80290652 0x11142e28109162e))) (q (q (w 0x12c1ef846506a2 0x82e5f28388832b 0x375c3af876d10da 0x65460c82e3114a) (w 0x1c5cc8e090626 0x12c2a183df06a2 0x2c45784450916 0x31c46ca88f4845b)) (q (w 0x20d469e883306ce 0xd4400387c30212 0x1114245804b06fe 0x8443934299915e) (w 0x370410785f50d06 0xc5c18d86bf0d7a 0x21c14c82b7061e 0xf7c232835111d2)))) (q (q (q (w 0x21e222848b0a86 0x293c1e0823f167d 0xa644a2838110da 0x25c1ef846506a2) (w 0xa6600584450916 0xd1638e87450629 0x154005822d010d 0x7a2043ce39012e)) (q (w 0xa8a116cded0386 0x15444414571834e 0x229453386be8b33 0x16e41718c188b73) (w 0x16e61ef83510ec6 0xc3c0b889391dd5 0x16e22e2c4e71c12 0x16622dcc04b0702))) (q (q (w 0xa8415b832903a6 0x1ae435f861f061e 0x16e470983fb0806 0x11941a88b990b8a) (w 0x1666025811107be 0x36fc2e2c32112a1 0x1e3237ec9391936 0xb1c3cb471381ce)) (q (w 0x100c07980e70d7e 0x139c0c38e131b4a 0xdfc77a88351106 0x122c0258599156a) (w 0x2c0038445115e 0x25c1ef835100aa 0x65470442c7810e 0x6561ef83510f9a)))))) (q (q (q (q (q (w 0x154435f83291831 0x16e470983fb0806 0x65427382c30b33 0x12c1ef83511732) (w 0x65645784450916 0xb0e77a8ab51105 0xd2c1a18acf0d91 0x58c187825d12c6)) (q (w 0x100c2a886bf0c2e 0xa6455a8e1307f6 0x19ac0ca82c309ce 0xdfc1ef835100aa) (w 0x22bc222848b0096 0x25c04382c7000e 0x1c5c3b340558016 0x1d0c24540878392))) (q (q (w 0xd445cc8598832b 0xa6602584e707be 0x317c0058edb115d 0x1c02a844508d2) (w 0xb0e766846a80ab 0x23a43af876d0415 0x382460c82e3114a 0x1c77682c307be)) (q (w 0x12c73287fb00ee 0x2c45784450916 0x1df2105c0550a86 0x78c0928a8101ce) (w 0x131410587f90326 0x11a2105c0551cca 0x1c10582c39d9a 0x1114245804b00ee)))) (q (q (q (w 0x82e0058055115e 0xb1e1508219034d 0x185c1a5c30f1cc1 0x384c1fd84030d7e) (w 0x1fe40c38303156a 0x139c04b880f0532 0x1fec03b84ef09da 0x22bc245804b1cca)) (q (w 0x111410588030016 0x1c1618055000e 0x1114245804b00ee 0x1e0058055115e) (w 0x225a005c5351a85 0x16f40e281d30b3a 0x2acc35d40558b7e 0x202402a85bd0b82))) (q (q (w 0x9b452d4007800e 0x303a03bce871c3e 0x27c417980979d82 0xa24331864f055a) (w 0x231c76082b28417 0x2aec17982a90352 0xb0e3318d168533 0x20742ccc8c114b9)) (q (w 0xaf440f81c51a2e 0xa6441286631a22 0x1c069852102ee 0x1d0e53285a88b73) (w 0x198c2dc863114bd 0x14840bb8299104a 0x206a2dcc00701a6 0x34c2dc88890416))))) (q (q (q (q (w 0x4922dcc529000e 0xeca3a8c189098e 0xa9c01d476f86c2 0x1f8e1bb81b30b1a) (w 0xa6241cc2691c45 0xbcc4c2429982ee 0xbca426c24f0566 0x18a446389f10df6)) (q (w 0x14d44208513109a 0xa240bb82990a76 0x5a46d287d68533 0xa644448be302c6) (w 0x16e40698961114e 0x34c10546fb800e 0x228619182b8909b 0x1bea461cdd105e9))) (q (q (w 0x2b9440f46fb909a 0x2b8c688881d038a 0x1b7a426c6310c96 0x213452f48e98216) (w 0x1c37d88250cc6 0x5a451c87c0909b 0x23fe0698be302c6 0x240e0038daf1049)) (q (w 0xadc483c25714c9 0x74c77a8d111172 0x22bc60b848a9223 0x240c3e0892f888a) (w 0x213440d88ff1242 0x1c37d88250b72 0x1bee0b48be28b73 0x2136331864f1351)))) (q (q (q (w 0x2134069891b1075 0x1b1c03b48ff81a6 0x14a440d890382ea 0x253e0c38a38927b) (w 0x209c36189211b59 0x240c497881a9243 0x34c49e894f0f82 0x23fe47f88251022)) (q (w 0x1da49ecd5f05f1 0x16e447f494f82ea 0x13bc6ee45b9800e 0x22244b4c16911ff) (w 0x229c6c687d70532 0x3b4a14cc00712c2 0x25861918ec105e6 0x74415e82b70c52))) (q (q (w 0xa6407680ff10ba 0x2b6a14cc0070512 0xa6614c864f12c2 0x38444b0c1a9119d) (w 0x21740e882bd056e 0xbec15f83f301da 0xafe14480071076 0x74456c89610f15)) (q (w 0x2b6c12782bd05e6 0x198c10580ed01fe 0x82e14c8289057e 0x206a14cc2891279) (w 0x6ac38f42bf94be 0x1c7e01a871e87e7 0x212249ec1711b21 0x190c15b88b9120e))))))))) (q (q (q (q (q (q (q (q (w 0xafa483c663057a 0x24f415fc7c112d2 0x82c4128ae30cc6 0xfcc3e3493d800e) (w 0xaf41488ec1127a 0x82c41282b70cc6 0x14a44a243f3800e 0x14541918d4a927b)) (q (w 0xc3c49e881b0d82 0x1c7c511810692c3 0x207c4b0882707e6 0x18fc571845f120e) (w 0x209433182bd0522 0xfce15b80070416 0x192c40e8599103d 0xafa2ccc007104a))) (q (q (w 0x1c41286631446 0x84449642bf8416 0xc4c18884ed1362 0x24f42a78ddf061e) (w 0x1f0440d81690a52 0x36b448a83810d82 0x198c40985a10ce6 0xafc41388c1103e)) (q (w 0x1c41281c50b32 0xafe10583f303a6 0x240c40d8da11241 0x209415f8811088a) (w 0x82e00385b90416 0xafe45387331125 0x21021f9c1ad13ed 0x10f442045998a06)))) (q (q (q (w 0x358c15645b9886e 0x1c7e14680ed0262 0x1dea399c53b1081 0x9d405b477b86c6) (w 0x59c3dc4903841e 0x24f60318b469243 0x83a4b0c5ed14e5 0x27dc10749858bc2)) (q (w 0x92417a87f1153a 0x1f44c8c1ed03e2 0x2cc474f49a38362 0xa3401b8359041e) (w 0x2a74155858f13ee 0x1fc60d887f10552 0x1e32466c0671199 0xaa24d6c07100ce))) (q (q (w 0xee24e7c0f505e6 0x2fc41e1840d06fa 0x28e669485a693d3 0x3224c8c1b11321) (w 0x197c3394a71825e 0x2b2e109861294e7 0xeca56fc06b1d3d 0x34a460083c306fa)) (q (w 0x25dc1ca895f049a 0x83a4bbc06b03aa 0xab4154828b0352 0x2cfe13a893c95c7) (w 0x57a5a3c3810921 0xd9c235413f827e 0x14a4276898f169f 0x263e0b484451bbe))))) (q (q (q (q (w 0x163c2c5836f19cd 0x193c52f86351c22 0x174c7124b5b8362 0x2dee3608ad296d7) (w 0x2dfe28185130029 0x21025c4c3031021 0x145465d4bb7826a 0x16825f2c6c1178b)) (q (w 0x63c03b4c078706 0x166628985989823 0x398a60bcb310771 0x15fa60cc5010a22) (w 0xc4c20c429b8536 0x150c46d8d0a8833 0x306e1728a8291b7 0x1abc3eb4c298416))) (q (q (w 0xb9461488db0c3e 0x3052357c0070416 0x37c46dc2e513be 0x229c35788929867) (w 0x97c30346af800e 0x30a633d8c2898d3 0x1d0a638c37f0915 0x74c639c84917fa)) (q (w 0xee4206839e98fb 0x74c4834c8d876a 0x2d1e2978b46920f 0xaf42f681c514b9) (w 0x297c4888631113a 0x30a63578c290cc6 0x31f44468a691429 0x198c52f862d0c62)))) (q (q (q (w 0x29a450a8a5e9937 0x30a464d889494bf 0xc9436546af8d5e 0x326e21c88409853) (w 0x2bfa653c9f90b1d 0x130c4914cc98052 0x26c676089b09a17 0x1aba696c4890b35)) (q (w 0x375a161cc290586 0x18d42c746af8626 0x13247624c298c52 0x352e2778db49a8b) (w 0x29726a6c3250d9d 0x714760821114ce 0x9fc14082bd0576 0x19ec44185690c4e))) (q (q (w 0x356e3318847120e 0x47a530ca6106b5 0x42c4c74d5f80b6 0x5a410580df0232) (w 0x27e42c6498f8a9e 0xb0e1618d4c9ac7 0x34626a6c1711121 0x53a68cc273067e)) (q (w 0xcfe139833f1932 0x36de27984eb1259 0x56413c853b1469 0x296c143834302ba) (w 0x63c18e8ad112c6 0x15d62ba846a946b 0x37060038a351075 0x241c41a866314bd)))))) (q (q (q (q (q (w 0x297e1618dc10d8e 0x314618e8c511361 0x22244188dc182ea 0x297e161800714be) (w 0x1c52f88cb114d 0x34c2344a5f8586 0x13bc0c384451b4a 0x20ec52f87d7114e)) (q (w 0x317a6e4c0070586 0x372422288a709de 0x3726003820b14be 0xb0c6e48d450f85) (w 0x13bc4fe820a9b97 0xb0c6e58a5f107a 0x297e0bd8c508587 0xb0a61fc167187d))) (q (q (w 0x2222161cdc91b82 0x1c3eb80071c72 0x335e66b854c98a3 0x229c41d8d4b18a1) (w 0x3052628c20b000e 0x18d46534dc18b96 0x22840ff4dc98c52 0x301c36c4dcb83a6)) (q (w 0x2d1c1608e37038a 0x372c44d85ed14d2 0x332413f82831b92 0x216c15282a1033a) (w 0x82c4e980df05ca 0x2d1e0038893088a 0xa4465381b310b9 0x15b46e583950c62)))) (q (q (q (w 0x293a603c6671a7a 0x17b415086231a5a 0xb945a38c071136 0x82c222867b01be) (w 0x82c4a380071126 0x1c41d8c51114e 0x22240c98d22968f 0x10bc69b4c078fae)) (q (w 0x14a44e282790f72 0x1c45382c3180e 0xb0c60849c5968e 0x36844444b47968e) (w 0x11144e280df168e 0x271600388a70416 0x2b4e4e282c315a5 0x52a5a3c64b1b59))) (q (q (w 0x352c46e4c07826a 0xb0c10580070cea 0x289c3e14c11938a 0x304616189c51822) (w 0x11b44e984eb1ab5 0x82c54b80df088a 0x82c54b8881138a 0x11b616189c5168e)) (q (w 0x37c2368da11061 0x2b4c10584451822 0x19be325866e88db 0x1f62505c64b1415) (w 0x11b44e282c3144e 0x5a4294898e9823 0x304442f8ad31116 0x7ba4c7c46d107a))))) (q (q (q (q (w 0xae41d48cf30b8a 0x263c44e81d31092 0x19d46d6862d0c62 0x271423682c30cc6) (w 0x263c5a38894931f 0x11b64e282c308da 0x74c42483a903dd 0x11b4161894e931f)) (q (w 0x11b632185ae8587 0x381c0ff8257056d 0x1bf442e49c583a6 0x5c46d2889101ce) (w 0x11aa569c0070dfb 0x30461518a9f0052 0x314649c833b1b7d 0xf1c284808b067d))) (q (q (w 0x3264487841d0a82 0x9cc13c833b1a32 0x61c4488303198e 0x1c04385408b890a) (w 0x2b4c3eb412f825e 0xb8c0d3433f800e 0x11a2380c2a10546 0x83a3bdc46b0ef6)) (q (w 0x240a487c27504de 0x377c73d4903949a 0x2b4e17183290e4e 0x20ec36285291111) (w 0x1c0c53886d69933 0x1dea381c0610dd2 0x37c161868d088a 0x14bc19f885b0416)))) (q (q (q (w 0xb3c2344a718a5a 0x1a342228ca788d6 0x82c19f80df10b6 0x1c161852d0a5e) (w 0xa842c989f2998f 0x199c6e5459381be 0x348e06f81189a33 0xd9c3f64d2d82d2)) (q (w 0x1fb6222846b08d2 0x26e2663c529198d 0xb3c27c85f30eda 0xd9c72d8b9a859f) (w 0x37c222846b08d2 0x37c457877b0776 0x111410582c30d1a 0x338445286bc8ef7))) (q (q (w 0x111423583670dbe 0x1a04085810901be 0x1c944528e0e9373 0x22bc4dc877a9737) (w 0x164c235477b8416 0x1dec10580df088a 0xb0c44486c51076 0x42c084885b198e)) (q (w 0x226a2c9c007067e 0x187c68c89b9949e 0x224c457859304fe 0x2224362883b0ef6) (w 0x216c19f8cc70586 0x37c3f64593800e 0x356e21285509a6f 0x34de08c81691a6e))))))) (q (q (q (q (q (q (w 0x37c003885b02d2 0xcfc2c98cc70416 0xa1c0048a0e9b7f 0xd0c4b182731226) (w 0x20ec181831d02ea 0x1c1618dbf050f 0x1b5613c86d4941f 0x36fe0b181670f72)) (q (w 0x47c0858109162d 0x11a46e4c3df10b6 0x111406f816908d6 0x283c14388af1b97) (w 0x82c19f8cc70b26 0x29da143c0070586 0x21022c9c88911ba 0x164c5e28c1d0a6a))) (q (q (w 0x22243eb817d11ba 0x283e1348c3a8b27 0x1a3e0c383030d1d 0x36e2663c51d1db9) (w 0x21866d28d4d10c2 0x216c3bd800714e1 0x34da538c007067e 0x34de06f81690a52)) (q (w 0x1c538820b10b6 0x17b430b4a71867e 0xe941348d3d1136 0x1c142b087b90846) (w 0x36e60bb8515178a 0xc2c17b8633012d 0x177c35589790d4a 0x36e429d85351082)))) (q (q (q (w 0x29c44498651050e 0x1c44482c30a2a 0x2bfc77382a4812f 0xdbc72786a49b73) (w 0x11aa6e7c6510bbe 0x372c6964dc99b92 0xcfc0038a71012e 0x8640cd40978416)) (q (w 0x29c60ba8aec867f 0x1c14380971076 0x111476442878586 0x3a6c296852f108e) (w 0x1b043248daf052a 0x82c161868d050e 0xa5474d844508d2 0x1b0410586491b5e))) (q (q (w 0x358a696c2870586 0x16726b1c1ad0bc2 0x190c2b382bd038a 0x220c0d685ed13ee) (w 0x1dec44089071362 0x19243318daf0f9a 0x1b04423868d1196 0x1dee69682870586)) (q (w 0x36bc3e148cb8a52 0x198c69882c29a5b 0x4c40a74daf850e 0x6ac21a87991bca) (w 0x9d449e81f10172 0x1e740b9807b0106 0x36bc4d8830b1db2 0x1dec46582870586))))) (q (q (q (q (w 0xa1c36186491a5a 0x13942a7493d8586 0x11ac5e98a9e9a5b 0x42408584451a6e) (w 0x24f406f81690232 0x82c1cb820b0ef6 0x241c55a88348ef7 0x1dec16186c31196)) (q (w 0x19246d6477b850e 0x24f631c80d09197 0x1dec14388cb0585 0x232e3bd88ca8587) (w 0x2922655c4c31955 0x375a6d7c10b0706 0xbdc3544dcb84ca 0xd1e46783469ba3))) (q (q (w 0x1fda6e9c1751d0d 0x5d47054dd585fa 0xa926f2c6c30606 0x1b0c5084ded85b6) (w 0x232c6f287f89423 0x232c6f288369197 0x284469887c29197 0x37e64fa820e9a63)) (q (w 0x1fe2704c57708d5 0x382e5088835120e 0x358e2228d631361 0x20cc3fc8d3101be) (w 0x28444658e0b0b62 0x16343508a9c9a63 0x264433983ad0b1e 0x1fe441989c90362)))) (q (q (q (w 0x34c44088e0b0b62 0x232e50888cb0c92 0x1efa4e4c68f100d 0x198c4654a9d8992) (w 0xc434f81509197 0x386a018c58f0b12 0x3cc0184d3180e6 0x482018c65106ee)) (q (w 0xa1c4064e0b80d2 0x385e46580071c23 0x386e2c48e550b1d 0x232c3eb868f1019) (w 0x15bc0bd88609c3f 0x218644d880d052a 0x203270dc6511c35 0x150c0454e239196))) (q (q (w 0x21844498e2300fa 0x21864658e1f0fae 0x218444486c50b25 0x6ec2c745939196) (w 0x25dc42e486186ee 0x268c5c680f901d2 0x209444d845f101a 0x3a646587d70b26)) (q (w 0x1d822c9ca710f7d 0x11142348cd71a7e 0x18a43168a3892ef 0x19e40b186a90692) (w 0x376435c8551061e 0x384c1fc840307f6 0x25dc27284ed09ce 0x2674457837f0096)))))) (q (q (q (q (q (w 0x1aa24d1c4450a52 0x307474186850a02 0x194440184c514ee 0x54c4d18e5f186e) (w 0xc0c70b80e90b26 0x7ba4d1c5930d1e 0x268c4e44a399226 0x16dc44045938b26)) (q (w 0x15b46b383469347 0x1efc3fb8c3702f6 0x37542c980e91c2e 0x1a3c3e0417b8b26) (w 0x244c0e781e8868f 0x15b417681b107e6 0xbb4347895685db 0x5ec2c980e9068e))) (q (q (w 0x27243e8417b9c2e 0x2c6c690417b82f6 0x61c0188e1b06c2 0xc661b8445052a) (w 0x3d44988e0b0ef9 0xc43fb8861030e 0xc661b86510ada 0xc0417e86a11a71)) (q (w 0x1944403856d0062 0x3a470b8c370f7e 0x6cc66d403182f6 0x244401840e986ee) (w 0xd1e0738da485db 0xd1c628835b1a79 0x164e0c3865101d2 0x31441a388910f2d)))) (q (q (q (w 0xc417687d1030e 0x1a3c404403182f6 0x223a0bdc0310fa6 0x5ec2db88090b26) (w 0x227c00388970fa6 0x3842018c0311196 0x18ec70d417b913e 0x11ac27283610d5a)) (q (w 0x194406980f308d2 0x1f4362808a85db 0x5ec2d8880d1126 0xc446587d71c3e) (w 0x22c2da80068117 0x9340fe40318062 0x5ee3a185aa8117 0xd1e4658a711019))) (q (q (w 0x34ba2c9c0950165 0xa240e98b4d119e 0xb040ec8df89393 0x36fc08c4b1b8cce) (w 0x2d3606f86c51112 0x226c46589111019 0x186c5274c519196 0x36fc6e4854e9a7f)) (q (w 0x20341438b4d0b62 0xc4222882501be 0x1b144448c99113e 0xd1e4658c51068e) (w 0xa1c3f885b11125 0x227c1a38655101a 0xd1e18188cb18a2 0x1fc61cb8283153d))))) (q (q (q (q (w 0xd942738d530d71 0x2a7c234861f133a 0x11141cb88fd1822 0x237e1a988de86cb) (w 0x42c08480191871 0x11a44578e1b07be 0x37c2b688fd06c2 0x1fec3fb8805100e)) (q (w 0x2f4c61c4a9f888a 0x42c0848b4d91fa 0x16d45388a9e97a7 0x363a628c0070b6e) (w 0x15b433382891ace 0x223264cc805100e 0x314464c8ebd1392 0x314600385b70b6a))) (q (q (w 0x1c8a6a9c5b3100d 0x2ce449f472381be 0x60c18e83490116 0x201440388030ca2) (w 0x2ce652c88808117 0x11143918a710115 0x16d462885290a42 0x2ce2045c0070b6e)) (q (w 0x16dc0458c991d7a 0x314429480070b6a 0x1a045c031068e 0x2ce61a387238b6e) (w 0x2a7a045c3030115 0x200c2b785b50a52 0xada54fc007186e 0xae2628c31d03a6)))) (q (q (q (w 0xe541ad8dbf8522 0x34f433381d30636 0x194440f80e903fe 0x37c7508dc98b6a) (w 0xd947744dd58222 0x304430f86b90b2e 0x2e5c085810906fe 0x1c22288af0916)) (q (w 0x24444414365872e 0x1c1b285290b6a 0xd946e48ab686cb 0x1c8c54f80071baa) (w 0x22c36283470062 0x22e2da8c988063 0x27241b2c5b51119 0xc459c808b1d7a))) (q (q (w 0xc417e8347000e 0x232c391883a8063 0xd1e1b789a08117 0x119a045c0310115) (w 0xfcc0044723888a 0x36fc3c540098c76 0x7fc333839504ae 0x3a45048d3d1c0e)) (q (w 0x1c3fc85b5106a 0x22c41986511076 0x2c6a018c8cb0062 0x199c6e6408b9d82) (w 0x26860fa820e9197 0x130c54fc6630cd9 0x2ce621a80b29637 0x192469b8a9d153d)))))))) (q (q (q (q (q (q (w 0xc440287fb1012 0x326629a8e82953f 0x5dc5e28a771a56 0x32f26dfc4c30a2a) (w 0x36fc4014cbd8866 0x20c2c94a9f953e 0x5cc600820f0c02 0x36fe76087a88b27)) (q (w 0x32c09a8b43020d 0x17941128231029e 0x396c73d45e582e6 0x2d3c0b481191bbe) (w 0x202469b4b43888a 0xc440188050ff6 0x2a7476c8c2a969f 0x121450f8b4f0f7e))) (q (q (w 0x2a7c36080311006 0xfe411a892c953f 0x1a1c4c24b4f841e 0x178476089a0930b) (w 0x177c56649a18d5a 0x17845a78e82959b 0x1aa435586850d0e 0x202416d82e305ba)) (q (w 0x42c0848dcf1b72 0x4646ef84e509da 0x15bc22281691376 0x2d3e1cb80310a52) (w 0x2d3c615cd1d0f7d 0x4244574b4f8c92 0x2d3c58d88029a6f 0x30aa58dca9f0c92)))) (q (q (q (w 0x2a7c58d8b4f81be 0x14a41898ad29637 0x2b4e01882dd072e 0x31344fd82e30541) (w 0x31345698db8989b 0x464276810b0212 0x11140b489bb1bbe 0x26ee1cb85290062)) (q (w 0x2b4e2b788091856 0x200a615c3dd0f21 0x2c6c5a786c115a6 0x29dc45e4a9f953e) (w 0x2b4e60e8c190abe 0x1fda0c2c1850251 0xb6c5f04a9f953e 0x2d3e1f488509637))) (q (q (w 0xbdc35489850d55 0x2d3e5a786a4930b 0x30662f08edf13ed 0x3a62626c6b70c2d) (w 0x14544c24dc984be 0x10ec04283f69b9b 0xfde2ef836f0a3a 0x36fa6eac16b066d)) (q (w 0x2f526efc56d1832 0x2a3e3338ec1151e 0x5440a78131020d 0xc2c4fb81b90452) (w 0x27de54f880c8373 0xb6406784e108b9 0x33ea067c28f1356 0x12ac48c445d81ee))))) (q (q (q (q (w 0x24661448a4a89c3 0x2e7a4d5c6611bb5 0x128c71a4a4b8cca 0x2ea632c8ba8973f) (w 0x2182548c6491521 0x194456648618cb2 0x2be61aa8af8959b 0x30e255cc5b51571)) (q (w 0x19945f34bd586a2 0x24360a9890c97cf 0x23d2071c15301c5 0xd4c58b48f586a6) (w 0x2d6e5bd8b5a962f 0x26123f1c0750fc5 0x19446e649858ca2 0x265e1a889969873))) (q (q (w 0x2daa67dc3531c25 0x16ec7014b6b8b76 0x362631f8d889b9b 0x3932663c07b198d) (w 0x19444d04ddb87fa 0x1d3e587874e9343 0x32da12acb7904a9 0x191424085870456)) (q (w 0x146c156863f0d5a 0xc2408182a90caa 0x2e565d48b948b0f 0x2cfa58bc045162d) (w 0xbdc4d04b3f82e6 0x19243608caa9343 0x2b9440588069753 0x3b044ec81b7100a)))) (q (q (q (w 0xaf456d82f5038a 0x198c144824f1352 0x185a405ca9f0c92 0x97c5e34c2b9856) (w 0xc45a189ba9957 0x244d049bb8a52 0x32de1cb89ba9687 0x32de65b8529172d)) (q (w 0x329e296852f194d 0x220c2d88d631101 0x32dc44282c31222 0x37e63608dac996f) (w 0x13945a182031361 0x207c2d8854f103a 0x14a40b4820b1222 0x2dec65b881b1042))) (q (q (w 0x358c3e74cb78062 0xb0c48887d10b62 0x19243318a230fa6 0x23744914cb7996e) (w 0x32de65b880a91bb 0xc244ec81a91361 0x202e4058cb70c92 0x2f146958a770015)) (q (w 0x26ea005c51502ee 0x2224405889f10b6 0x7324d8c80b0fae 0x1afa0e6c1d30cce) (w 0x190c2f582c1061e 0x24444fb49bb92be 0x18cc31f82c0996f 0x1cce29a87329ac7)))))) (q (q (q (q (q (w 0x5840ae8099176d 0x358c6ab85df0e66 0x5dc5a181cb0646 0x42c6dc82db0a2a) (w 0x216c22288af1a6e 0x227c04b85b11126 0x1a34653880b0062 0x227c2a1885b088a)) (q (w 0x26c465b889b1016 0x202c41287d713ee 0x16c463e889a9363 0x202c44f8031012e) (w 0x31f67338848976f 0x18c43288bb71125 0x27dc4d886290c5a 0x202c37e49b19016))) (q (q (w 0x18024d8c9b113ee 0x3b5c1db895f0826 0x104e1ca81d500b2 0x13941b08e4f0d59) (w 0x2ede405880c93ef 0x329e2f985ed11e9 0x25c2d88ef31135 0x26c4018889f176e)) (q (w 0x1a1c06740979016 0x33e17a8ec1041e 0x4325dbc21d0c25 0x2032552cec1154a) (w 0x25c4d8868d057e 0x10cc00740979016 0x1b7c41142bf8872 0x25c7448a9e9017)))) (q (q (q (w 0x26c61bb83b49047 0xeca411c8231019 0x2ce254fc11d00b6 0x14a44974b39812a) (w 0x32de04b80df1042 0x267445783831219 0x243a486c529088a 0x243e15c81ef051e)) (q (w 0x384488890d0fa1 0x25c65b87c101b2 0x243604b8e9b1046 0x37c261817715a5) (w 0x2b4e48686c1012e 0x2b4c36084c30015 0x28ec411400b921a 0x2e005809701a6))) (q (q (w 0x198c5ba82891185 0x2c04b80d30c92 0x3a2404b400b9046 0x1f5c37e88229187) (w 0x2c04b882501be 0xbd4571400b9186 0x1bf66a98804812f 0x111447e89f708d1)) (q (w 0x14a45cb892e9047 0x243619489de9187 0x154435c86bf1de2 0x267402583fb0806) (w 0x24be2228529091a 0x25dc27684e719f5 0x24bc222848d0096 0x2e5c2228529133a))))) (q (q (q (q (w 0x31c42d5492f8a52 0x140429a855e92ef 0x27de2198cdc93bf 0x28ee31a86430575) (w 0x1ea2569c397125d 0x30640fec1fd04ae 0x2b4c40185151872 0x1fdc2da88070ada)) (q (w 0x2c0038031186e 0x1a740fe89a095c7 0x2b4c40185150bc2 0x201c61b8ae30fee) (w 0x2c00380310b6a 0x6e417681508d3b 0x162c69c82270452 0x111422f81770d3a))) (q (q (w 0x15b456988030a2a 0x19443fb85b5100e 0x2c0038031186e 0xbb61ca835a8373) (w 0x117c24281fd019d 0x15b40dc8d670ca2 0x1c61b85b5100e 0x242444140cf8016)) (q (w 0xdfc4dd85aa8373 0x1a762948667133a 0x42c08482db1b71 0x111406f8c6d1046) (w 0x208e1cb86510ade 0x1f4204bc655012d 0x462484c7cf0b66 0xfec3f649bb82ca)))) (q (w 0x26745cb8551162e 0x153c08484ed023e 0x11140b488fd0232 0x83a3f6c52911be) (w 0x237e32a82f51646 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,66527433515093),(4,139105067114665),(5,139096274690133),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,657604719426961424),(21,7674638256168252850309),(24,139094060081216),(42,92919940604008),(59,140750441750688),(67,262470492037476332792386478086),(69,1126026913053556908),(70,5476443726140886613743508215889926),(72,32040223829836485148057604),(75,1139510223205376148),(77,67102983902949884982067334),(87,1108009218291196083),(94,490925348289396781),(95,549499082285498428),(98,1819522976048488501),(103,139099495915605),(113,1918569482702643314692),(116,1099005318040723589),(134,122057469034656),(149,959372834844647572),(150,4612176961917619044372),(151,161084493742107),(159,8191210156570828718221),(162,66800826099900788803485832),(169,548888),(189,1108012517094178982),(194,118757524643976),(202,7969876220142590550098),(203,127008023134361),(204,218259904036963),(205,37480611406061045989883948),(210,1315079681447600132),(211,1315106069726666756),(218,12148121733),(220,8486529217774857560160),(223,1026918033095172228),(227,135252682383526),(228,161631296610310),(230,1040455773636075680),(231,1040433780048076967),(235,12752117895),(241,123705796796551),(242,495453140528185406),(250,137451705696443),(252,436896998047211552),(254,127008962371756),(255,127008962363561),(256,8301899617216754352192),(259,8389492796),(261,6235476935654773530676),(262,563017029469773901),(263,12483674284),(278,8412526042313049579686),(288,57179973738535),(295,16510263471),(298,2109620692289712716714784967737380),(301,1071953480082833553),(305,292766964148019217),(317,66527366520870),(318,468429893160902701),(322,8187789359),(323,9150346227178059522133),(329,76473634987712128721838227),(332,1107991623890280617),(333,31435797993673398306627605),(339,16913375373),(340,103366241058964),(345,16510337205),(347,1556646),(351,123709689569413),(353,761166618121920597),(355,88255274419400942188396548),(359,168797668211071234015058239269264261914668),(361,9298023808193998979227),(362,114905475432480),(374,127006948868228),(376,1409190),(377,12685058222),(378,139100905971886),(379,16980091054),(380,106115557138606),(390,13355507813),(415,37480611406061045989883941),(416,2535576054278599099717986134999084),(418,3910998008641085620268),(419,1139544861513105613),(421,869298092913451057),(423,80273342496835),(427,1121517267924459668),(428,108311694327940),(429,109411205955716),(430,116008275722372),(431,124804368744580),(434,1035953266741813348),(436,1459212463857246212),(437,1459221259950268420),(440,972890232742617221),(446,1026937276964839556),(450,1468229559387799623),(451,1468220762757849094),(452,1468229558850871302),(459,5704802357),(463,1035945575865442438),(480,15053020595190753755202),(482,112709740839044),(484,90713736257556),(485,113809252466820),(487,16711950529),(488,120406322233476),(489,56631627620439),(490,125908847091925),(503,134152566636605),(505,1139536614974136489),(506,626473226745166383066574487700),(507,139103590523025),(514,4058707082415199346758),(516,16510238783),(517,125908376821907),(521,1040450272520896647),(524,67074571862063),(528,8275485590897981956027835883208736),(533,563003284902903825),(551,1751951388109856789),(557,436884899660726280),(558,84122639843412),(566,9076870067983295602854),(568,8006846303025088307334),(570,16711999701),(573,990910679573102740),(577,9261364524272049627284),(588,122060287959238),(591,15101255887),(608,16711852185),(617,52232909922324),(623,8265105224756295368846),(624,127008694296791),(689,9445746397715736682656),(693,127008022667411),(696,88255274419400942658158596),(697,4501496501875354517541),(698,3726688205987186515988),(704,544992186539229222),(707,16980287669),(710,129757741613220),(713,1076462577201062024),(716,1117016417478754424),(722,131404995559591),(726,130857387614374),(732,9150598490336890331256),(737,35738288857105),(738,12819243173),(739,139104060448961),(740,123709958054101),(748,68726255427661),(750,13429788191944442740780),(754,42041642842531727217266784847470436497),(755,7305671841799350550630),(756,138554371571884),(760,563017030409396309),(766,16040902862),(767,16040902830),(768,16040706222),(771,59380607615023),(823,140754200477925),(824,1153058408234393753),(826,17181909208),(827,12950091770787864870978),(830,68725584339004),(831,68726724984891),(836,1432205708694642746),(837,138555311210682),(839,1153060605781155993),(846,1040422779897962578),(853,1153060608667254972),(855,32038932580275920686080006),(870,544996034964398118),(873,1751936540138848260),(874,869298093518225553),(875,1769950938648330244),(876,1787965337157812228),(877,1121526064957112516),(878,1751958533056086060),(879,1823994134176776196),(880,3318039),(881,1842008532686258180),(882,563017030409134125),(883,2435051291319650533380),(885,3252489),(886,3318025),(887,67077457903663),(888,3318029),(889,3318031),(892,3252503),(893,4612122919273994133529),(894,1035953269896061033),(895,3350807),(896,88255274473445787856699396),(897,122515278017277292232463966793108461502468),(898,9445746397716004733073),(900,3350817),(902,3219749),(903,3252517),(905,9297848145815211638908),(907,3252519),(908,3285287),(909,3350823),(910,1769972931565568044),(911,12617949331),(912,1783483730447679532),(913,50583374045252),(914,1819512527466643500),(915,1842030525603495980),(919,3350833),(920,105015508541605),(921,1117016417612955768),(922,14352044320389790793794),(923,14499618272979467206722),(924,14794766178158820032578),(925,17181909207),(928,3350845),(929,9076838540037192007846),(934,9335151484621620101289),(935,37480537763218633274179632),(936,136904298406036),(937,3252549),(938,3318085),(940,3187015),(942,3252551),(943,3318087),(945,14942340130748496445506),(946,14647120165776485146642),(947,14610298737421724516418),(948,544992186538844167),(949,1153060604975915181),(950,3318109),(951,114362497957957),(954,16711876821),(955,80273342496875),(957,9482387620504831451221),(958,92368775725188),(960,1031445275444158597),(962,1026900988382969956),(964,954843394345042004),(965,864771401797632064),(966,1134987379439861884),(968,307042076661112988414421516332),(970,963850593599782998),(971,1035908187637710950),(972,684627416702812184),(973,1008886589873487968),(975,1121527164602957921),(980,15503704236),(987,563017031013433421),(990,136905574113495),(994,15369412781),(995,810728206269186100),(1002,752161617890566214),(1005,1031448024491663570),(1006,9445872495206566863053),(1007,4612122914324513988628),(1008,16711983319),(1009,1135033011521355909),(1010,136904298914002),(1011,1013430876867518624),(1012,76473561164703736517214302),(1013,118209446748295),(1014,3579060210200840708116),(1015,15053034108739421585474),(1016,247613700556247612757293187076),(1017,1139534415078260870),(1018,6913040454),(1022,54429382639636),(1029,2150098844510521513756265575137284),(1034,118761685827750),(1041,626468994950845897374200930329),(1045,2150098844208105591415719610859524),(1052,495453140125491217),(1056,1117012568181407864),(1058,127008761233574),(1060,127008761233577),(1061,4612122903329531928601),(1062,16711590036),(1064,77380587633871626778149068),(1065,125906229469332),(1066,554003234286264358),(1067,77380587534779240031101076),(1068,77380587534781988810170516),(1070,1116972980930379896),(1072,125909249466501),(1078,57181517627430),(1085,6912983131),(1091,20771337609745775615891122542405337132),(1096,92919471218821),(1100,468430992672546863),(1104,135251877028006),(1106,1819512527936544812),(1108,463924093772251215),(1109,1139548160517644476),(1110,8389378110),(1111,51682885672982),(1112,53332488609824),(1113,6308913214),(1114,968388282382753937),(1115,9335151500564068925549),(1116,130857387319462),(1117,8188125246),(1118,1013432525396541492),(1119,51682885394454),(1120,126455917699124),(1121,436896998315204629),(1122,846776246486589580),(1123,135802303979668),(1124,972894629648466067),(1125,15973802150),(1126,1013428674756812935),(1127,12953575596),(1128,118760209064072),(1129,495453140528439366),(1130,977380083239649332),(1131,119307280253012),(1132,119305065365528),(1133,563009331411722260),(1134,1121530455687692312),(1135,9445872497403442348204),(1136,1153060609539883224),(1137,119307280056404),(1138,544996034964226096),(1139,119307280056406),(1140,122406949266701350246432772),(1141,1017919075747807296),(1142,1108012517094514854),(1143,14429962418),(1144,127008090284242),(1145,8389509214),(1146,3763487110841554223108),(1147,7382745171),(1148,60479448473670),(1149,9003024536647971258573),(1150,47834460618772),(1151,563003285574426656),(1152,8389509182),(1153,62871005569952444725706888),(1154,122060287959175),(1155,16711999657),(1156,8486529178192438960152),(1157,14496768136),(1158,4538191810746502094868),(1159,9076653861114173595784),(1160,1892521),(1161,106115355779241),(1162,977380085454536756),(1163,990910679573176468),(1164,117110136447109),(1165,106115020169364),(1166,5132068673494926748087891515539488),(1167,7382745139),(1168,9150233644883486449689),(1169,16712106200),(1170,136903694188596),(1171,139104663568468),(1172,139104663273524),(1173,118757994471445),(1174,262470492037476332793191841836),(1175,30831187460383244863152181),(1176,134153036538003),(1177,1098995419684708499),(1178,9445872512250003554485),(1179,9003024538847128756372),(1180,12752068743),(1181,12953395335),(1182,1112504567017406611),(1183,77380587606836832189685934),(1184,118757524668552),(1185,84122639433780),(1186,6912983102),(1187,68726255263797),(1188,117110136520878),(1189,1139529467276443796),(1190,118761014739080),(1191,17181450409),(1192,105015844151461),(1193,119307280253014),(1194,1108004270019068039),(1195,1026904286045216792),(1196,118208842637460),(1197,14094074003),(1198,1745043),(1199,130857387475110),(1200,67626945273926),(1201,12752117929),(1202,9297843613625530097688),(1203,16510361778),(1204,4612122915425703436313),(1205,1108004270018969779),(1206,92369245610068),(1207,123709555400902),(1208,6510305342),(1209,1728678),(1210,46733808001044),(1211,74357461319966529617059922),(1212,1153060608667254963),(1213,51682885484566),(1214,14429864102),(1215,118761551667348),(1216,118757524668561),(1217,1121523314164293729),(1218,1153060608197492910),(1219,972870438983245957),(1220,16712122581),(1221,125909249728676),(1222,45633759518740),(1223,1040455773300588713),(1224,1139536611954204808),(1225,9298258017367942070468),(1226,1135037411916849288),(1227,32040223973969267557703684),(1228,1012666085185398941849200246788),(1229,103912238432364),(1230,53332153090118),(1231,16980336855),(1232,1139548160047939758),(1233,1026943868463816800),(1234,71334740861516985945653381),(1235,4612154448320481894468),(1236,135256306262164),(1237,139104932864215),(1238,9297920205609078169724),(1239,16980025491),(1240,1031443075212312709),(1241,16980025477),(1242,8389492828),(1243,8389361724),(1244,1117019159613341790),(1245,292747721150988305),(1246,1153058410315284693),(1247,140754200477909),(1248,562985691106377760),(1249,68727664549933),(1250,15504023721),(1251,53332622442513),(1252,1139537712271237289),(1253,414377898519330836),(1254,68726725025851),(1255,99517480599705),(1256,53332153114694),(1257,4612100396326712680473),(1258,563017029805252677),(1259,3837377684775725842509),(1260,134153036538020),(1261,990895284665188492),(1262,1130530513351917630),(1263,9445872500154771898528),(1264,58035080926042198874169369),(1265,563009333223923732),(1266,4612154448318535573557),(1267,136903761657952),(1268,8412688191693192757380),(1269,2251609936497372893390938420232236),(1270,1126021967399051474),(1271,1098981675319574661),(1272,1098977826827509908),(1273,382835108740366361),(1274,1126004373065261234),(1275,1013430876934627488),(1276,108307600261140),(1277,6308741171),(1278,414379000178581529),(1279,4612122915425703338009),(1280,563007134804353069),(1281,122602056810528),(1282,623996741502673509406526144672),(1283,869299194305052817),(1284,127006479278144),(1285,140754200355045),(1286,123708749963454),(1287,486445940870750225),(1288,139104933036225),(1289,1031448573777313925),(1290,16712114366),(1291,238708374114467845),(1292,990895282853150867),(1293,7674638263316085088398),(1294,563000534983155732),(1295,117659019255903),(1296,9224480056518695886995),(1297,136905708437657),(1298,139105066983577),(1299,17181909145),(1300,14496768148),(1301,999887088206897294),(1302,68727664844892),(1303,136905574113433),(1304,108307734503444),(1305,68727664451629),(1306,15101075625),(1307,1013402835629580436),(1308,869296994006646920),(1309,1859774),(1310,136905708208309),(1311,1013430876867526816),(1312,130299510718512),(1313,486445941139071012),(1314,7084310912915037257792),(1315,495453140528291910),(1316,4058752127208035762198),(1317,130857387729111),(1318,7674633757517434462344),(1319,8188125278),(1320,1121523316177813639),(1321,7969952820925654245509),(1322,1108004270018969747),(1323,118761685827731),(1324,139103321989289),(1325,12953559214),(1326,495453140528439334),(1327,136902151053465),(1328,1107994921686679684),(1329,127006345150633),(1330,16040648878),(1331,33551491928950896100589612),(1332,12818817127),(1333,60479448473622),(1334,126457998540934),(1335,53332488675408),(1336,140754468479145),(1337,136905574113496),(1338,9445746396616225038496),(1339,9445872500154570481824),(1340,626468994951359375908892221589),(1341,9445746394417134698656),(1342,9445746394416664912032),(1343,9445746396066469306528),(1344,118757994471557),(1345,68727664844860),(1346,9076870067985174544455),(1347,972894630654935133),(1348,136905708314840),(1349,136904701681880),(1350,17181450385),(1351,76473561164709785979207852),(1352,1139548161390158012),(1353,1108012517093662791),(1354,9335043388884110278804),(1355,4612122914324849532953),(1356,126458065182804),(1357,1108012517093875847),(1358,136903761657880),(1359,7674737355143680040982),(1360,135251876716679),(1361,15503605895),(1362,122057334718609),(1363,936845490254913671),(1364,125906229543045),(1365,135255970693295),(1366,127006345150639),(1367,15503704245),(1368,1040450275138142343),(1369,1359935),(1370,6980165726),(1371,1026919679208005684),(1372,66527702081584),(1373,14899601568),(1374,8117414159882596286597),(1375,563007134804615245),(1376,626471412470813041120881918032),(1377,864788446912512165),(1378,1071978770998018193),(1379,118761685926023),(1380,6494006103054195196039),(1381,495455339618344997),(1382,1153060609606852813),(1383,139101174472878),(1384,1581222),(1386,1135032458745421929),(1387,123705326993553),(1388,136901815607460),(1389,16711663797),(1390,17181909173),(1391,96218610172039),(1392,136905574113505),(1394,6913040422),(1395,1026937271394050132),(1396,116009819324548),(1397,68725785616455),(1398,1153060605781156000),(1399,64986330637898063820193927),(1400,136348636741648),(1401,1747442840008957956),(1402,20771662150581448055390039675198980142),(1403,4612172464368527310884),(1404,32039670540121858879045636),(1405,7382720599),(1406,104466155307150),(1407,382843355748802580),(1408,106115355779217),(1409,15053020599039849799746),(1410,123314455468337336381194306),(1411,7822234720708013883476),(1412,7382769755),(1413,123314492361823285045502018),(1414,495453140394049613),(1415,7181500464),(1416,14429888659),(1417,9150454357554480742416),(1418,3173137230899041058820),(1419,3689691127350883926025),(1420,14429986997),(1421,77380587534779236272472125),(1422,53332421550148),(1423,53332421550112),(1424,1035947774888738918),(1426,7674777876553801015436),(1427,10805051408),(1428,1139531666433941652),(1429,120960709206197),(1430,1139529467276443853),(1431,6980165699),(1432,1116972981131706488),(1433,981897982156210240),(1434,3837377674879047172133),(1435,936845490254913669),(1436,932333093527847048),(1437,130299510718544),(1438,1432212305764409390),(1439,95119098388615),(1440,7637744768020833730696),(1441,1139536614571491497),(1442,6494033124651959435400),(1443,17181909221),(1444,53332018831392),(1445,7181500496),(1446,16617114727419744810826143014511067142),(1447,77380587633871626778149073),(1448,138553766912067),(1449,563003285440167968),(1450,16912310332),(1451,8389435452),(1452,1135032464650698812),(1453,1121522216397611177),(1454,66800715545551981398753420),(1455,8389484636),(1456,67077591769147),(1457,118761685901510),(1458,68725651243067),(1459,9150521906049252991096),(1460,8187682863),(1461,37782953658532082238308398),(1462,6308634671),(1463,1098981675319459988),(1464,127008492937429),(1465,25390246427772384673071110),(1466,134153036538004),(1467,135254830145749),(1468,58830852235300),(1469,16980582625),(1470,4612154448320146350157),(1471,123709890871443),(1472,123314344747336099095494722),(1473,468430992672219143),(1474,468430992873758767),(1475,262473817100029646078455365636),(1476,1139514621653680180),(1477,3837386691975785865248),(1478,139101174407316),(1479,139101174407332),(1480,468429892825489444),(1481,168797668150216573936684183442075429158916),(1482,140754468642997),(1483,876638),(1484,6308765755),(1485,14905446644799228035116),(1486,134702322122836),(1487,1139534415213011077),(1488,5192923329947630627136762545610900),(1489,633901773896676362166603358240),(1490,9445872513900345000045),(1491,67076719501344),(1492,139104932913377),(1493,68723839295520),(1494,37782953708079925550268453),(1495,108312969494662),(1496,68916630846242718391238756),(1497,414377896640176147),(1498,1026940575633997924),(1499,495453137709432877),(1500,15503909077),(1501,14429962421),(1502,9003002017000365523125),(1503,12818792542),(1504,1108007568621101235),(1505,8744783632612264771732),(1506,1153060607929073880),(1507,436884902143983641),(1508,7382483003),(1509,66800826171964430826479758),(1510,981902929958592644),(1511,981902380337037398),(1512,2150168177918171692144604718940204),(1513,2028456387624480567727800660975636),(1514,3689691126247949647876),(1515,14295769269),(1516,1040450275608494216),(1517,792726454291169289),(1518,14942340134597927993410),(1519,14610298741271156064322),(1520,77380587534779238151618708),(1521,563003286044188704),(1522,1139547610023706840),(1523,1040453574143295654),(1524,3984965149814424215629),(1525,972891882479747205),(1526,68726725247067),(1527,1108004270019068111),(1528,8412688191692588777604),(1529,118761216065669),(1530,8412688191693260423366),(1531,8389451838),(1532,1040453574210543748),(1533,563010433339629601),(1534,15503605935),(1535,454892702778163205),(1536,16040730798),(1537,114905475416096),(1538,31435871794158843363450912),(1539,990912325283381388),(1540,1468220762757849127),(1541,968389931717247108),(1542,468430992672694351),(1543,1107989973884592297),(1544,2028451434957260068077355105665030),(1545,454914145603756037),(1546,563017030878896181),(1547,74961370746403335789641848),(1549,563017030409134133),(1550,1153045214162182304),(1551,8389451870),(1552,1139547611433017560),(1553,1035950524204638342),(1554,68726389776432),(1555,756688859836784772),(1556,135805055565988),(1557,20605265269624962039032705512294973484),(1558,127008090284179),(1559,972877036053012613),(1560,9335065929974743072916),(1561,4612172453920750608409),(1562,563005484933062709),(1563,125355600846953),(1565,486445940870610961),(1566,950343643813716100),(1567,53332488167441),(1568,12953444521),(1569,118761685311583),(1570,108864805601361),(1571,9445746396616224669841),(1572,126455112474729),(1573,76473782561666368001245357),(1574,468426593418076208),(1575,959370086871089300),(1576,15503728809),(1577,1108016365720551590),(1578,92369245610118),(1579,47833453633555),(1580,99517077823622),(1581,959366237707739270),(1582,869299194305134737),(1583,414377900465627161),(1584,6308913231),(1585,136905708437719),(1586,869294245159903327),(1587,9003042553245705347282),(1588,59380607754287),(1589,1035925232349929606),(1590,262473514684107295087332081684),(1591,59380540940324),(1592,109407715909714),(1593,9076838540035782680742),(1594,9003002018649834406021),(1595,981901280825409620),(1596,436884899660742676),(1597,9445872513900345000129),(1598,8523413668484170268694),(1599,120960776315013),(1600,66527702065219),(1601,8302034753247350751377),(1602,8302034753247350358161),(1603,423386199231766547),(1604,130857387704535),(1605,1108007568822436055),(1606,8486475169086804394118),(1607,1031443076219551892),(1608,8449559153044570308740),(1609,9445746396616225063057),(1610,118760209064084),(1611,118758598451348),(1612,1013432525530955944),(1613,9150598490336890830968),(1614,1040450275608395912),(1615,1787984030600568836),(1616,127008962683044),(1617,129757741752484),(1618,9335065929974743187604),(1619,499938592508919812),(1620,136904097587413),(1621,436884902143975449),(1622,9335174021313602404500),(1623,9002984002601856114836),(1624,468429893161033796),(1625,118758598508697),(1626,1121515068901204103),(1628,16040845486),(1629,1153045214564942040),(1630,1153045214430691535),(1631,1153058410180837587),(1632,1099008066820260053),(1633,139102651064525),(1634,53332622385169),(1635,9334975832140115247249),(1636,3136216737647807332357),(1637,118761685901447),(1638,15101255815),(1639,8302034753247350726816),(1640,1031445275444158612),(1641,1031445275242569881),(1642,9003002018649833898131),(1643,807167736801559851526183862278),(1644,1031443076219043987),(1645,1099005318040944804),(1647,436899746759057433),(1648,454899300049461268),(1649,1153045214430691536),(1650,1013431976714764496),(1651,138554371571901),(1652,9224385468831423414426),(1653,1121517267924459673),(1654,1031443076219535558),(1655,69218234859624297375694901),(1656,8228220748206714683528),(1657,127004935749768),(1658,135254628827351),(1659,1841981044291584004),(1660,6510272579),(1661,32040297760945562395926534),(1662,972877036053012627),(1663,118757994471559),(1664,123709554892948),(1665,68726389776420),(1666,118210252128422),(1667,139104933036248),(1668,136905708208307),(1669,16712106209),(1670,972891881876037785),(1671,9335065929974743187652),(1672,15503605929),(1673,118760477499525),(1674,68726725238869),(1675,136905708314849),(1676,127008962396329),(1677,16711983320),(1678,16711983257),(1679,125906229428372),(1680,108312634007700),(1681,382835107532316694),(1682,123705326993544),(1683,98967322140813),(1684,16040706225),(1685,9445746396616225054880),(1686,121502545199136),(1687,127006345150630),(1688,10738671749),(1689,139104932913305),(1690,47834460635158),(1692,73753182891143742128226472),(1693,10847153946333888954374),(1694,127008962560169),(1695,6913024094),(1696,563003285440069692),(1697,981897982155882520),(1698,16711491737),(1699,123709689569415),(1700,1013431972284997774),(1701,563003285440045109),(1702,11342651525),(1703,87971199090833),(1704,779215655408902277),(1706,1468229559052197894),(1707,9335178535360133865660),(1708,1139534415213011140),(1709,53332622827552),(1710,105007723020320),(1711,75318694191124),(1712,2515291169097210980392989583048770),(1713,16845881510),(1714,1108012517094375559),(1715,1139536614974202029),(1716,125908511531156),(1717,860283747437953188),(1718,1433766),(1719,1433769),(1720,125908377297060),(1721,9335178535359059173437),(1722,76473782561597640269111313),(1723,121502545199184),(1724,815248301188522150),(1725,106115624304816),(1726,16712106199),(1727,1130538761300140230),(1728,14966276199),(1729,140754200305817),(1730,68726389743703),(1731,68726859505751),(1732,2056286),(1733,563003285574426644),(1734,11342651540),(1735,135252883685548),(1736,761196308224704647),(1737,2040021),(1738,59380607868999),(1739,262472003526792244406432153644),(1740,1031445275242807444),(1741,1067471872701530248),(1742,9003042556543770403012),(1743,382838957635182617),(1744,563003285440184340),(1745,15906668685),(1746,92919471218836),(1747,1022438075987951764),(1748,53332622811168),(1749,118760544960593),(1750,17181909236),(1751,4058752127208035393543),(1752,9261364524271848161428),(1753,959359089606967428),(1754,68725651284021),(1755,2535563671855448907461402672087084),(1756,2028451434957260099604201764700166),(1757,2515281262251981731508037960171586),(1758,436899747228819481),(1759,1892524),(1760,1067421839351357493),(1761,1116976830227726456),(1762,12876304794493026664514),(1763,7896165820435117408342),(1764,14905446628856040955953),(1765,32038932557752974881120262),(1766,32946955232168386186657838),(1767,1153060608197492941),(1768,9445872513900345000110),(1769,140750441906345),(1770,436884902009765905),(1771,3910970977696532979718),(1772,60478978646078),(1773,5839134799),(1774,53332488675360),(1775,1153060608331784412),(1776,60479649800254),(1777,1008926177124515936),(1778,16980582593),(1779,495453140528029734),(1780,122060287959250),(1781,122060287959187),(1782,103907405889556),(1783,1067474069577007252),(1784,1728702),(1785,262472305979671137239970709570),(1786,247607957346947703477347958790),(1787,67077457903695),(1788,139104933019873),(1789,1040455773166313607),(1790,119687567288493311217205314),(1791,990909029164458132),(1792,120960574496901),(1794,9076870067985174806697),(1795,130857387729065),(1796,3874271165776117669908),(1798,97311141642272),(1799,6308741167),(1802,891803995416363143),(1804,118757994471571),(1805,76473007717332334281031812),(1806,382835107062530056),(1808,121502545084448),(1812,123705796796552),(1813,1031445275242807317),(1814,896301547998199940),(1815,896324638145159302),(1816,6308732987),(1819,119688268305299409180672066),(1820,15100879001),(1821,135252682260531),(1822,68723436593188),(1823,67077122302031),(1826,103914922221588),(1827,382843355748802585),(1828,7382507579),(1829,1319609671501783044),(1832,57180980633648),(1833,8302034753247149031569),(1835,68726725271643),(1836,123315045764145496331927584),(1837,15089828501747556081668),(1838,68726724976693),(1841,981897982156111924),(1844,495453138984509485),(1847,2150158270771006118243477641109550),(1850,13429788191944442781740),(1851,2231327531125884027896671372673030),(1852,68723839320109),(1854,17614238568165740802326436309092384812),(1855,9335178535360133824705),(1857,119860593524904),(1858,8302034753247149424800),(1860,16980025365),(1862,7231862348606625349765),(1863,563009333223759925),(1865,67623992074276),(1867,123706400776340),(1868,14905446628856040955950),(1869,8264952076524132671509),(1870,3689691126249694732292),(1873,5132068673496403010081378203238545),(1874,17614096554156082120668584884350394414),(1875,1107989973884543111),(1876,123707206213785),(1879,563007134804508708),(1882,6494042131851214160008),(1883,144128933447737351),(1885,9335043388883304874129),(1886,125906699329705),(1888,1564844),(1889,10847153946334090280966),(1890,14496899225),(1896,1126034609769251003),(1900,53332622712849),(1905,1067465824917815432),(1906,815235105438089240),(1913,15503630505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695797 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b4e06f8e89156d 0x1c4ab80310fda 0x16dc1b247ed8016 0x18ec31686a886cb) (w 0x2c8e29689fa95c7 0x30441718329059e 0x42c0848db9169a 0xd4444782cf98da)) (q (w 0x1114235846907be 0xc3c59184f8969b 0x9fc72d82c10efe 0x11429788f49647) (w 0x2c8c08d848d1a6a 0x15dc1b389f30506 0x1fb42ca868d169a 0x33c1b281d30cce))) (q (q (w 0x11ac23483df06a2 0x1114018800712ae 0x3bcc55b47ed8016 0x1c1b280cf0fda) (w 0x2b4c4ab47ed8016 0x1fb600580070fda 0x33cc0f7821f05e1 0xd9410fc1d300fa)) (q (w 0x33c00580070fda 0x1fb612b81fe85e3 0x33c0e984450d39 0x1c2da892e95a7) (w 0x31b40b48bd2925f 0xf7c1a888970fa2 0x16d447e844508d2 0xbc42b7800715a6)))) (q (q (q (w 0xb02591c00b0062 0x74c13f8b4d9d82 0x220c2f08c110cce 0x208c636810b0212) (w 0x206c44287cd0b6a 0x111447e83511646 0xbc42b780cf000e 0x37c3e848238016)) (q (w 0x3a6c2da8ad3103e 0x208e00580071046 0x24be0888153125d 0x7fa569c5b5103d) (w 0xbc42b683f303fa 0xc3c70641fd819e 0x7f44978ad29647 0x2c01880071046))) (q (q (w 0x208c2da88829047 0x208e005800703fa 0x7de0fb82dd1be9 0xbc42b7868d059d) (w 0x11a41ef83970a86 0x225c01888fd088a 0xc600580070b6a 0x16d40188e390fa1)) (q (w 0x7f45698823019e 0x1f42018c00b000e 0x34c06f85b51d2e 0x1c0fe8ad30062) (w 0xc641180cf0016 0x237c0e58d6b0571 0x163461486a10d46 0x3af418382890362))))) (q (q (q (q (w 0x33c22289f903fb 0x214a167c03105e2 0xbc401882cf01a6 0x33e3ff8031819e) (w 0x462167c2830545 0xb8c5cd42f18212 0x68c415482385ba 0x122a497cce1054a)) (q (w 0x1d7c3b18d55099e 0x133c085848c93f3 0x2032267c76313f2 0x10942674bd388ea) (w 0x2f4e5e980ce9833 0x30c261cc68510a1 0x262c25b8e1b006a 0x1572636c56d06e6))) (q (q (w 0x145c7414cb7886e 0x11544a54cdd8a0a 0x19470a4cf381de 0x2af269bc1dd072a) (w 0xdcc4c58e1b006a 0x11ea55ec56d0a36 0x9c449f4035806a 0x355616d8d538692)) (q (w 0x1a926b5c5291b11 0x13946b586a9045e 0x1ffc3298dbf1b7a 0x1b8c5814d6b8062) (w 0x23d44ce83550896 0x14a45cb8551084a 0x382e225899c9c07 0x740bf8d550549)))) (q (q (q (w 0x13942178e030f42 0x4642a785510082 0x287c18e82f1023e 0x1ffc3fb87f90ca6) (w 0x35ac2ca8031090a 0x146c1818d529aab 0x1fe43d08653063a 0x5a40b180310ffe)) (q (w 0x1b426aacd5502ce 0x35542a18d6b8cd6 0x7e42a84d5597a6 0x27ec34486b89c1b) (w 0xa941518e310c3e 0x380c4fc801d0e96 0x36a42a88041084a 0xbc408f81190a9e))) (q (q (w 0x1fec40487f7143e 0x16542428d55064a 0x1a2658080b485e3 0x153466b844b1605) (w 0x15ec1ef84fa99af 0x329c4ce86210896 0x3556018868d0c22 0x1fa427d8ca71c15)) (q (w 0x152c6aa85cb0b9e 0x1b8c3ad877919ae 0xc434686d70da6 0x329c53547798032) (w 0x572653c5290922 0x1de43be4cd78a42 0x2af469b8805186e 0x20243fd81630b2a)))))) (q (q (q (q (q (w 0x1ffc4ae851b0ca6 0x287c084810b0062 0xc0c0b387a1090a 0x202a3bcc1690ff2) (w 0xa842fa82c5003a 0x11422688b30546 0x123424888bf14d6 0x1fdc50f87790236)) (q (w 0x2f4c24287fb1012 0x100c4f542f185e2 0x1244535844b1166 0x14a45cc8da9091a) (w 0x233c0ec8e3a8ef3 0xb6c1808acf0542 0x18143f443018cce 0xbc43df480b8b96))) (q (q (w 0x22fe0bb8e5285e3 0x22941988dc90669 0x201461b857e93d7 0x7c00e87fd18da) (w 0x36fc10889eb0dbe 0x20243ff87f91006 0xbc4018811f0ff6 0x1fdc5e9810b0212)) (q (w 0x12dc62347fd8232 0x311e5fe82f697a7 0x25408389a518ed 0x2cc09a81310bca) (w 0xc2c041814f02a2 0x20408081508bcb 0x40469b877c934b 0x2574185808302a2)))) (q (q (q (w 0x5943d0850d1b7e 0xbc43ff87f91006 0x1ff63fe81630062 0x14ec6aac09502c1) (w 0x14042888c769b93 0x58420780b68a23 0x7646b14e0b812a 0x38461a486a9127e)) (q (w 0x3842178c2f11005 0x23d2180c31d0602 0x1b1418048f5808a 0x60c3fb86530a1a) (w 0x1efc3fe80cf05e2 0xc4483886e85e3 0x1aa431f8d108603 0x1b4401889270ffb))) (q (q (w 0xbc4180851b08ea 0x141428b88409c23 0x9fc6ae82c09c27 0x34a40f54d5d8542) (w 0x387e125820e9c2f 0x5a40e986671ab9 0x384416d84751076 0x29326aec2f10602)) (q (w 0x26244444e1182e6 0xbc433383011aba 0x209446a89228603 0xc0601889270602) (w 0x21026aec25f125d 0x388e31e8685165a 0x1aa4571863f18e5 0x217459884129c4b))))) (q (q (q (q (w 0x388c6ab8bc30202 0x37e40bb895d13ee 0xbb26abc4b70a1a 0x1914148884918ea) (w 0x34646ab42ed8c86 0x21bc28684b705da 0x355e01889271bf2 0x311a711cc010b51)) (q (w 0x355c28684b705da 0xc44938df910de 0x355e7608d6285db 0x54435680331b61) (w 0x14340bb81011786 0xbc417683008067 0x3a92176c2f118a2 0x22cc1508ba70626))) (q (q (w 0x36a4312861d0896 0xc06294869d1732 0x205c432882d02d2 0x389e018883f10d6) (w 0xcdc08f825d17b5 0x20c44c6869c97b7 0x146c7124e339022 0x74c71381d30cce)) (q (w 0xa8413f8c469c4b 0x1ff2623ce2505b6 0x2292712cdbd09ca 0xcc42678e2784ca) (w 0x15446d48425066e 0x5a42ca85291b7a 0x204c40d8e2505b6 0x2b8a267cc471042)))) (q (q (q (w 0x1c9c2d48b031aee 0x1ae410c85eb0bea 0x189430e844b0546 0x38cc294869d1c62) (w 0x20c441b88290cce 0xb6c7194c479022 0x133e0e984cf188e 0x2e5c34e83550601)) (q (w 0xf245ed43018a52 0xbb46b584ce8793 0x17ac62944cf85e2 0x22cc35c830f17b7) (w 0x199c294869d0c3a 0x20b40b483008d3b 0x133c329892910ca 0xc0617881d30062))) (q (q (w 0x10fc13f85e51699 0x7402f82a30f56 0x21ac0bb89eb0dbe 0x16c28a8667107e) (w 0x55c31d81cc899f 0x8ac0abc14f0d5a 0x9740f581c30452 0x34641878033066a)) (q (w 0x5dc0e986670582 0x67420b8e169253 0x190c45c82a31092 0x133a5a6c1d304fe) (w 0x2d3428a81d31252 0xf2416d82e300b6 0x46408f81090216 0x365a267c1d30062))))))) (q (q (q (q (q (q (w 0xa142bf857d07c2 0x187c311829713f6 0x376457d8b049253 0x1b6439085f518d2) (w 0xb744948bff1cb6 0x2c16085810919c2 0x42c5828d5d065d 0x544716814e865f)) (q (w 0x20c6a88b3f12be 0x46c02d8ec10b26 0xc844338ae7065e 0xb045fe8d19061e) (w 0x199c0e9886b107e 0x2a6c036835a8b27 0x190c1488b4d1092 0x164e33387ab0b26))) (q (q (w 0x7344af839506bd 0x27ec35d85210bd6 0xcba582c1d30c3e 0x1ec43da87a70b6e) (w 0x2e431d8e228f4f 0x7ac11582290d5a 0x1ec13a81d30cce 0xc3c5fe87a71d82)) (q (w 0x74c33382c11a32 0x89411181568f4f 0x67458282a282af 0x2574019815703d6) (w 0x16c76081d3061e 0xb0468c87a70236 0x199c0e985150b26 0x1d41ad41578062)))) (q (q (q (w 0xa445a688491536 0x55a111c6670c86 0x55e1118bfd05ee 0x164e1af835b1091) (w 0x55a3d3c7ed1c0d 0x55e267816302ca 0x5641f6813d0901 0x25e44248259141a)) (q (w 0x2ff432186451172 0x5dc18582f71d82 0x14343fe850d03a6 0x1f1c59f87a2899f) (w 0xc3c76080330b86 0x74c33382c11a32 0xfb468747b592ba 0x1ab40e68555117a))) (q (q (w 0x1ed431f86430c8a 0x32923dac1770a1a 0x9642aa8159027a 0x190c32288b9039a) (w 0xc2c17b8ec1151e 0x74c0bb87b50d42 0x55c40b84cf0a1a 0x1d0c4ee413d8062)) (q (w 0xa8c140892882af 0x18ec0ab41cd854a 0x25740198a4482af 0x74c356822503d6) (w 0x133e018882d0a1a 0xa1408d810b1055 0xa840f5861f00b6 0x55c26782db0442))))) (q (q (q (q (w 0x8440e6819d0346 0x20cc1878ec10b6e 0x199c68c82c117fa 0x88c41b882903a6) (w 0xbc4176813d1022 0x18c4639413d8602 0x199c09e81578c5a 0x24ba09ec2f103a6)) (q (w 0x23a20e6c3130652 0x2ffc19481190212 0x389c19b42ed8542 0x88c15e43018662) (w 0x206a111c1d30cce 0x29640e982230d3a 0x15fa09ec2f1027a 0x188c14b8223803e))) (q (q (w 0x24bc17686df023e 0xa5e18988a5039a 0x27ac18081f31d31 0x104a267c6df05db) (w 0x33cc2c9441380d6 0x12dc20987f30202 0xbc409e80310f92 0x1a860e9869c8aff)) (q (w 0x1f323a1c2810541 0x4f4178857f0d42 0x17ac542848a827b 0x31ea178c6bf1166) (w 0x1b1428687db0c7a 0x1ed607787c68aff 0x21723f6c0ef1431 0x10dc63b47fd81de)))) (q (q (q (w 0xa941098336886f 0x197c4de48b985c6 0x194c28d8dd0917b 0x24a625b885891d3) (w 0x24a4497c4b719a1 0x24a609e80d30a1a 0x120242bc51b10ad 0x18ec31e88490746)) (q (w 0x396c2218c7c9093 0xdb41e084811b4e 0x215c424885107ae 0x146c6ef851b0ca6) (w 0x14bc4948847110a 0x4f406d80d30a5a 0x215e31f8d2e9093 0x215a4bcc269066d))) (q (q (w 0x23e242bc679177e 0x34f4703837f0bd6 0x369c221897691f3 0x1a9442883ed0902) (w 0x215c47c86530a36 0x4f4069866703a6 0x541ac48499092 0xde61bd83790026)) (q (w 0x212642489291005 0x9a469e8b1b066d 0x15843d583a502ca 0xe960bb8705178a) (w 0x1eac382c16512f1 0x2b345f082db198e 0x14ec29a885718ee 0xc40bb83a50a42)))))) (q (q (q (q (q (w 0x20b428a87ff03a6 0x34c018884910ca 0x306417643a5827a 0x14a40b48da9172e) (w 0xadc19188e89093 0x23a247cc52910ae 0x14a447c81d91b12 0x36f4424855091d3)) (q (w 0xe92424c1690a52 0x212441648e991d2 0xc41d288e9107e 0x104c3f943a58b2a) (w 0x44c2674413896e 0x23a606a80db0216 0xd4e1a983550915 0x25ca1aac0d30825))) (q (q (w 0x34c3f9441383ba 0x34c25b8ca50826 0x104e1d2813d0da2 0x10fc2f28a4d1529) (w 0x1b7c02e87ab0bcb 0x34c02d811705da 0x20fc28a80d501b6 0x179247cc17710d6)) (q (w 0x4740b287ab00f6 0x5dc28a80d311f2 0xc4435883f11d2 0x104c41687ff027a) (w 0xe961d280310da2 0x1244535840311e9 0x14a406a80db022a 0x12dc6368858822b)))) (q (q (q (w 0x4f40698a711006 0xe8c2d34403874a 0x12044a586b90bd6 0x380a209c63d0cf2) (w 0x35406d810b0226 0x2b8c20986a88bcb 0x34c33383030a36 0xe9420185290ca6)) (q (w 0x374c3ff4403827a 0xe9401884030606 0x1b1462888028807 0x37ba209c3a50806) (w 0xadc45588cf067a 0xc0c29481d310ae 0x11c43d0433d8a36 0x110c0b384811296))) (q (q (w 0x329c246811d007a 0x36c06985e5022a 0x146c329852901aa 0xc0c0698595067a) (w 0x2040988788822b 0x1ffa19ec14d02a2 0xc4209811518a2 0x4561d28403027a)) (q (w 0x1fdc0188355102d 0x1fda1aac115027a 0x4541aa881b0d42 0x1a1422989ec822b) (w 0x11d408a43558a36 0x74c34e8864874b 0x192401883a51bf2 0xe943ff4115822a))))) (q (q (q (q (w 0x249208ac1150062 0xc7c6a943a591aa 0x104e1018dbe8807 0x1234247852711e9) (w 0x17961b6848088e3 0x1a7628285171cc5 0x215e296844b0919 0x4c42cc17713ed)) (q (w 0x11f4618845306da 0x4f406984b70fe6 0x1f243e6850d0ca6 0x392474c031022a) (w 0x1a843df40e58dea 0x3aea37ac11511d2 0x3dc37a48e982e6 0x23e613487a091eb))) (q (q (w 0x1bd226fc4df1c29 0xc447188f51a02 0x244440148f58dea 0x3ec3cd48f591ea) (w 0x24443fb40eb81d6 0x24a604780b281f7 0xf961f284110025 0x1ffa3d4c8cf0f51)) (q (w 0x23d647a80311222 0x2f820b6c70902d9 0x11e2384c0f70a36 0x2446329850508a6) (w 0x11e2010c021034d 0x145c6f149778c7a 0x12fc59649798a0a 0x76c1cd85ae93bb)))) (q (q (q (w 0x10cc2ad41db8bf6 0x194c65f8cac8737 0x4c1ae45af8972 0x1e0431e8acd0bf7) (w 0x14341bc8d0f19e6 0x48c22a8c3c86f3 0x27ae25f8e0108fa 0x27aa4f6cb950fed)) (q (w 0x1fe2506c0f70a36 0x6446a94a198606 0x271c0b187088323 0x64632981910f42) (w 0x201c0c88b950de9 0x19e435e8a4f061e 0x121450f86530d52 0x64650c87f90a36))) (q (q (w 0x1e42218c710761 0x1d8a522c9dd097e 0xc043058a7195f6 0x15446d481f9066e) (w 0x182e2948b9719f2 0x58c3298a0d0f7d 0xb6c3058a8582d2 0x12c4ce460b8322)) (q (w 0x229449689f90896 0x76410782110ef2 0x293c18788071a5e 0x18fc33c86870d7a) (w 0x202c0fc86a918d2 0x153c2a88da909ca 0x7e65cc88090ff6 0x58c0b487090f7d)))))))) (q (q (q (q (q (q (q (w 0x194c2428a1f03f2 0x6460c8860b186e 0x293a305c3091711 0x2e92384c945167a) (w 0x4f440347798cf2 0x11e452780d3097e 0x1aa431e86791b32 0x194c14a854f09ca)) (q (w 0x27b409ec52906e6 0x2612405ca190322 0x1aa2201c51b0806 0x26724bbc65312ee) (w 0x5141bf8c8f0886 0x1e8403c80950762 0x33742a68423085e 0xdcc25f897709ca))) (q (q (w 0x1e820a2c1630a52 0x194c3df81670806 0x76c009440382c6 0x6440a2840293db) (w 0x5163fc880b1432 0x1df41d8838f1d05 0x380403c8a451222 0x108c1b984bf0816)) (q (w 0x100e2a7855109ca 0xb6c294833711f2 0x21b41888dd69017 0xcc46d7825f04ca) (w 0x212419b85b50bda 0x14a440487fb0fee 0x6444058b950f7e 0x185a405c2db028a)))) (q (q (q (w 0x27e62f68ab91cea 0x202e0a28a851015 0x2af250cc4bf191d 0x194c5d04a45972a) (w 0x14a432981f8951f 0x76c74141f9950a 0x237c319868518b6 0x15b432986a9151e)) (q (w 0x14a409e87f71a5a 0x1624650822b068e 0x4f61b986530ada 0x201c09e81631489) (w 0x51440581f90b6a 0x1de455c413d8322 0xe3c1da4145949e 0x4f609e88028323))) (q (q (w 0x61c5e18a251155 0x76e181851b01ee 0x1c240e487190e91 0x1b344a28383047e) (w 0x1bd20fcc5ed0fea 0x76c0fc88070b0e 0x201424287f9143e 0x2cdc553877c83b7)) (q (w 0xc94368471982e6 0x150c09e866b0e93 0x19ac3a481da8ef3 0x13ea0edc543027a) (w 0x2f0c45544fb9b8a 0xe0446947498a36 0x14a4706480b8bde 0x251411f8708944b))))) (q (q (q (q (w 0x380470d470990da 0x1bd2522c37319a6 0x1a04527880717ae 0x15443d08dbb0806) (w 0x1a3470689c70a9e 0x20243fd81db0062 0x36a43fc8485143e 0x33ea201c485143e)) (q (w 0x2a16245848d0096 0x2dc126c24d1589 0x34c02d837f11d2 0x25408c811d091e) (w 0x2a9e07b847a951f 0x2912547c435151d 0xdcc2b685890d3e 0x3a0a522c653100e))) (q (q (w 0x283255ec43b086a 0x100c0b18a0d8ca6 0x9c47058012959b 0x12044748453063e) (w 0x137a18fc51b0ca6 0x21b44a281c5061e 0xc7c08186f5100e 0x26943be8065011e)) (q (w 0xc0c3d087ed07ee 0x150c24287bf02ce 0x2b340ed837302c6 0x1fe4294851b0806) (w 0x114c4f6835c863f 0x40c2408a950c6e 0x359c430869f0fda 0x1bd42c4834705fa)))) (q (q (q (w 0x291440383730ada 0x150c09e86530b6a 0x100c18f87f902c6 0x122454f413d83b6) (w 0x1de409e41db86fe 0xc7e1b98dfe827b 0x32ca201c5ed15f5 0x12fc1dc44df897e)) (q (w 0x12fc686469f86e6 0x12fc64b477986e6 0x2916320834693db 0x137a506c1711419) (w 0x2b3a26fc13d02e2 0x3543714a95949a 0x40c48d4a9f81b6 0x2b3655a87d09237))) (q (q (w 0x137c29482950dea 0x1f044e48acc95c7 0x137c09e87c30a52 0xdcc1d949c995c6) (w 0xbb42f68a70959b 0x1bd43e88da91c1a 0x137c3e98153052a 0x3c43cc4a719392)) (q (w 0xadc4b181d1012e 0x161c3e04ae39232 0x166a538c4df14e2 0x29c2582c621090e) (w 0xcac0a24a718a52 0x1bd43e886d1128a 0xc942a1866b0ca6 0x137c4e48a710a36)))))) (q (q (q (q (q (w 0x1cda0a2c5870a52 0x1c242f6874515f6 0x2e5c2a88da9084a 0x2a541a1470986a6) (w 0x9e403d831d02fe 0x154421189c70f66 0x1bd409e8709106a 0x3c2fd470989be)) (q (w 0x112c5c58dba8bf7 0x68c11149c98c42 0x13445274223942e 0x1a344e488a91b76) (w 0x15446d483530062 0x207a268cb970a9e 0x1c241a984d11092 0x14a426f86f5028a))) (q (q (w 0x7c2c143538b0e 0xc0c36a44d1803a 0x14a455a88350f66 0x58c26f813d0dea) (w 0x5141a9816702d2 0x165c4ce41458b0e 0x1f421a9c44b15f6 0x29144ee44df8b6a)) (q (w 0xed4206839f0026 0x12fc03e87791222 0x137c2c1c3730ca6 0x36a427d46d586ca) (w 0x3c1ae47098a9e 0x7445d880969093 0x37b204bc9190396 0x194c6d386ad01a6)))) (q (q (q (w 0x267628d88a98c76 0x36624e4c5b51069 0x363c16c86370272 0x83c0f0828f0686) (w 0x258c15b80091316 0xc0c28d88cf1476 0x4f40a283650bc2 0x16340ce899c8013)) (q (w 0x7f456986530b12 0x514004836506e6 0x4046d34009827a 0xdcc0d9898b0a36) (w 0x4e609e814506ca 0x9fc3228e2b0545 0x18f45d182c083c3 0x355c35442d98c6e))) (q (q (w 0x366406983c905b6 0x7840b4865305b2 0xb0459181ea83c3 0x47c1af805b03a2) (w 0x16146d380d301de 0x7820f5c6350c86 0x19ac36889850396 0x262c0ce85e10a86)) (q (w 0x5a409c851b03d6 0x7f456980091392 0xd9424286d506e6 0x22a2004c13d028a) (w 0x242c4858d033a 0xdcc0fe8ad30a36 0x51409e865306ca 0x4e62db88328013))))) (q (q (q (q (w 0x27640f4824b05e9 0x1bd41448d2f0e62 0x240e98653141a 0x12fc5534009827a) (w 0x5160c187f8827b 0x157a0f0c7f51009 0x20140fc8521028a 0x200c3fc86c50a1a)) (q (w 0x32f41bc41eb8012 0x1b140f583731222 0x200c25b850d0ff2 0x170c21841eb8012) (w 0x1d8c39b88a50ee2 0x184c30b85d10b9e 0x27dc1b68c9883fb 0x10fc0c083af0aba))) (q (q (w 0xdfc57d81fd11f2 0x201440581e10bda 0x12dc28688090ff6 0x16d43df80091006) (w 0x1fda0f0ca0d03d6 0x29e42c886ad1c8a 0x92e06986410c7a 0x3a0c47c818113ed)) (q (w 0x92c2e585df1572 0xdcc3ed892f1222 0x143425b81eb03c2 0x78600486531006) (w 0x14e1dc8053075d 0x303a0f0c1e1100d 0x191431b8acf0672 0x71456841eb92ee)))) (q (q (q (w 0x2444085ed14ba 0x14840fc424b86ca 0x12dc28681830abe 0x29dc5da42d98d8a) (w 0xb640c18cbd13be 0x92c28686c5096e 0x9042e780868497 0x108c67240878c22)) (q (w 0x14841c184b7010e 0x7e43fa8a5d15f6 0x20cc286880b0bda 0x92c4188829106e) (w 0x1f320fcc00906ca 0x1f02125c009141a 0x2b8c6eb82550342 0x54c18783110626))) (q (q (w 0x35cc55c42d98fa6 0x6043ce82690666 0x19e4290855d02c6 0x108c16c88bb128a) (w 0x297457d8383010e 0x54c32987f51016 0x17b42b487d30a1a 0xb661328ab8810f)) (q (w 0x2bec1c18dd71b9a 0x17b43fa880b14ba 0x21a199c3130622 0x78471c87cf096e) (w 0x21e1b2824b03f2 0x1242125c3230e99 0x321a19cc10b0706 0x6346424379889a))))))) (q (q (q (q (q (q (w 0xccc02a82b68793 0x372a02acb2f061e 0xe0c2e081fd170a 0x22ec57d8a5d1792) (w 0x1542f6880b0fea 0x17f202acb2f0012 0x18842908489151e 0x16742d0886d04b6)) (q (w 0x9941348dd70f62 0xd94447833704ba 0x7f618983110bda 0x17f405a841b027d) (w 0x9bc12d80930846 0x59419587b10c2e 0xb6c17b81cb03fa 0x4fe18785ed06ca))) (q (q (w 0xa9408f801d1055 0x2ae4193832b04ca 0x1d2445580d30b96 0x1e140e88d630626) (w 0x194c09f80330fda 0x5dc286888f165e 0x21c1b280551102 0xc3c00481e103f2)) (q (w 0x148472987b08067 0x5dc01989450b86 0x36bc00488810a1a 0x7e40f080550bda) (w 0xada019c08706ca 0xcc40e80970496 0x7e4043836500aa 0x1f32019c1e10ca6)))) (q (q (q (w 0xcc00484850b06 0x12142c1405583c2 0x2ae2043c1e10066 0x1c5413287370bae) (w 0x350a04bc1c91bae 0x2444320834710b2 0x194c25b83730fb6 0xcc02a80870a1a)) (q (w 0x21e6b887da80ab 0x1f54568413f8362 0x28ec2c441f98912 0x1ec05187ae83fb) (w 0x18442118acd03b6 0xdfc0fe85cb1572 0xc741b981f91492 0x20c432985ed156a))) (q (q (w 0x1ec70840a38012 0x184413484230f5e 0x7f42e585ed1572 0x146c1b98b430646) (w 0x16d405180090ca6 0x1f6c0f5855e8147 0x2ad429084b706e6 0x3a9a0edc50d0d8a)) (q (w 0x6b40d9878b1d82 0x21c31b864508aa 0x28c28681db0fb6 0x76e0f0803300aa) (w 0x194c0ed857f1391 0x78401980550146 0x7ae14081f683b7 0x37d43c7832713f1))))) (q (q (q (q (w 0x2ae20fbc1eb0dba 0x2f613282e3017a 0x188c30d88bb03ee 0x17b40f580970b3a) (w 0x1c04164812e83ef 0xa0c06a80c90542 0x30ac63440c98006 0x33b2097c1f304be)) (q (w 0x7dc5a58423096e 0xe0424380c9025e 0x15bc5248a6b06fe 0x3262f68afb1b5e) (w 0x12240978b9703ed 0x7de2f68afb0702 0x14bc0fcc313012d 0x186c2df8d3f1176))) (q (q (w 0x7ac0fb85a10b36 0x36bc57d80c90212 0x15bc3468b2f0bda 0x76c0f080330146) (w 0x10fc56640c980aa 0x16c0b2813f0f46 0x292408d811906fe 0x2e6404b413f81a6)) (q (w 0x1224097886d172e 0x4be2f68afb0702 0x22ec297831103f1 0x166c30d85bf1a7e) (w 0x24bc09f812f0b42 0x2cbc2f68daf15f6 0x14342b7868d0192 0x76c0f080330146)))) (q (q (q (w 0x351c1dc403380aa 0xce2da803280ab 0x28e0198a0d0fa1 0x244418a5903c1) (w 0xdb400940c98066 0x1fcc4a58c3108a6 0x14844bd412f896e 0x1ecc59f8aa5039a)) (q (w 0x225c42781191376 0x42414b413f807a 0x1e5c01e813f065e 0x4bc069810119c2) (w 0x5dc25b89f719e6 0x143444b884f03c2 0x20d444680091106 0x28e01980a30192))) (q (q (w 0x40c0bb89f7025d 0x1434051881f096e 0x28e00480331106 0x19041ae83470025) (w 0x27dc3c08cf31222 0x5dc25b83730fb6 0x24441850d0ca6 0x2c82051c0330146)) (q (w 0xd9405140c98a6a 0x1e5c03580548147 0x21c48884550366 0x28c25b83730fb6) (w 0x78401988830a1a 0x9e450340098012 0x2450686f48067 0x77416040098b0e)))))) (q (q (q (q (q (w 0x74c33381c680ab 0x28e1878d2e810f 0x20da097c4ef0d31 0x125a09fc821182a) (w 0x102435d41c78c5e 0x73633485bd0b82 0x128444b837f0b45 0xadc32281c503a6)) (q (w 0x19a42df8809039a 0x16f42e086bb061e 0x73643c8b970a42 0x259a0edc98d08d1) (w 0x198c4b341e19a12 0x7de1c8881e83d7 0x3b420fcc53b196d 0x18d44c9424b8c56))) (q (q (w 0x140465d42978c52 0x20b4004882e8593 0xcce1348618865f 0x113631282831b71) (w 0x14cc36284ab0591 0x205c0188818890f 0x21f400589268a03 0x15fe00487fe8017)) (q (w 0xc43c445838062 0x2bb440045858012 0x121e0c184870d8a 0x1ffa2c8caed1019) (w 0x308425c85a395da 0x164636285910cc6 0x16fe24380310306 0x121c2df8aed0b05)))) (q (q (q (w 0x168a243c6c50306 0x242c845838d8a 0x125a2c1c1830b06 0x295c1ac45918716) (w 0x2e7c6618ac7179a 0x121c22884a31ab2 0x128e2c187ff1002 0x128a1cdc5370735)) (q (w 0xc440044a394b2 0x128e52c84a30b07 0x164629b84ab0b21 0x168e52c83250289) (w 0x158e25585370ac5 0x1b142d18a771d06 0x121e2558a59090e 0x160c3ff44a38946))) (q (q (w 0x2f3c0188c768b07 0x30a432084968b47 0xb222dfc6510b1e 0x18a40e346d58a66) (w 0x14ac2f986be838f 0x47400d81188e63 0xb9c16f8d968037 0x47c0208b868e93)) (q (w 0x1aaa3b8cc130232 0xc7447747818da2 0x36a427483c08f1f 0x19ec5d385291b7a) (w 0x2be2405c1690e4e 0x11bc2348041003e 0x167a415c119023e 0x1da408e8043008a))))) (q (q (q (q (w 0x196c081893690b3 0x19545fe874c9153 0x17723a6c0870512 0x2c322eec7270f26) (w 0x3b143ff47938852 0x22ae088866b11b2 0x265246cc52111e5 0x37042c6402f805e)) (q (w 0xa94150819d0c3e 0x2443248ef85ca 0x2428049378062 0x1d74390497b9032) (w 0x2ae46ca8213070e 0x19dc298498d98de 0x26762898cce8cef 0xbaa224c44908d1))) (q (q (w 0x18bc3f249bb8e82 0x27762858a748fcb 0x277e38e872b04d5 0xb8430c8611047a) (w 0x30242cd49f98b9a 0x13a45f64a0d8b3a 0x187c34882a0942f 0x68c5218bfe8d23)) (q (w 0x2916330866c9487 0x157a524c18314f5 0x143c4544a5989fe 0x29c6021811a9153) (w 0x125a53ac43f147d 0x128253bc661095a 0x25ba53cc35d06b6 0x12cc24e496f895e)))) (q (q (q (w 0x19a453dc35d06b6 0x5a42598d42951f 0x128424e85391bc6 0xf141e5835b07a2) (w 0x179a54ac66906ba 0x129424e4aa78b6a 0x1272571c35d06b6 0x19841ae835b0962)) (q (w 0x1e5c2f58e0495db 0xd6c1af89450d7e 0x14842504b0d8efa 0x19a41ae835b1637) (w 0x2ae45fe87969647 0x1f1c10e828911be 0x84413282ed0602 0x1094272892d0ec6))) (q (q (w 0x15442a78b1f0f1a 0x2b8c3c48be31692 0x128429c8de30da2 0x2c8c58683130622) (w 0xd6c1e8834f0eee 0xc941ae83c50796 0x19a4576885d152a 0x2834310846691bf)) (q (w 0x37436f43e187c2 0x94c3004a9581ae 0x19a4571c5ab0b4e 0x2bb61af835b0796) (w 0x12ac3c688d9092d 0x2c6459948d9890e 0xf441e283cb11be 0xd6c58d88f2961b))))))))) (q (q (q (q (q (q (q (q (w 0x1e5c2f6866906ba 0x1d745064b1b95da 0x293c71f8bdf1647 0x17b4242834f0eee) (w 0x263259ecaed0f2e 0xb34151846b0af2 0x13459e861f0c3a 0x1fd43c980df1132)) (q (w 0x1e143c485690d9a 0x2c6c3c686510ca6 0x1e6424287770b6a 0x2bb43cb85ed151e) (w 0x1d9a166cb0d0f8e 0x19ec2f8498d9646 0x1e343c487850be3 0x2104324864d0c96))) (q (q (w 0xf141e583d1059a 0xb3446c8de2859b 0x237c599835d06b6 0x19a41e283d10796) (w 0xb3657687970bda 0x2ccc1ae835b11b1 0xf141e883cb11be 0x2bb43cb85ed0cd2)) (q (w 0x2a3e3348a7891b3 0xf2c46f8ad11665 0x21b40e283c507a2 0x1e5c2da8a8f0a42) (w 0xb346be48df95da 0xf441e588df1082 0x24c52d42cd878a 0x2bb632d847891bf)))) (q (q (q (w 0x2c6e2db89931769 0x16dc58d86591769 0x2cf657187969647 0x27cc15082191cf9) (w 0x27ec34184690bea 0x148435e88b30d7e 0xd3c3bb80df151e 0x25c43988b0d0f8e)) (q (w 0xf141e588d91bc6 0x350a46cc2cd07a2 0xf2c1e888d914f6 0x1e5a46cc669078a) (w 0x1e2429089451772 0x19a453c82cd11b2 0x23660698a86859b 0x21724fdc64b1325))) (q (q (w 0x11e44c984bd0b0a 0xeca53cc35f0cae 0x5c22081671abe 0x1cac405826a94f7) (w 0x1864500823d0e3a 0x1ec1d984230c22 0xd3c3bb8a7b013a 0x378c3be835b06b2)) (q (w 0x1e342e685b71cba 0xf2c1668bcf0b0a 0x29ee42e83d1078a 0x99c543c5271259) (w 0x18642a884e904c2 0x59c2178c3f0856 0x13c42748a8684cf 0x18642a98551047a))))) (q (q (q (q (w 0xd64622442b8c22 0x99c00b807b06b6 0x16143c685cd1cba 0xd3c1668bcf0b6e) (w 0xf141e583d10eee 0x28042154a878efa 0xd3c3bb8a870c32 0x1e342e685b71cba)) (q (w 0xf2c1668bcf0b0a 0x3a4a215c3d1078a 0x280651982e90342 0x152c31189f9053d) (w 0x28042e68af70afa 0x151c089848c93f3 0x2a0c34d861d0d22 0xa7453d46918b9a))) (q (q (w 0x10ac0b489f90d22 0x1e342e68e5d04ce 0x378c3cc85850b6e 0x12f425b84bf10ba) (w 0xb345e7834f0eee 0x99e1e283cb07a2 0xd3e1ad83591b55 0xd3c30885ed1679)) (q (w 0x17341ad83cb06be 0x194c3c6885d0b6e 0x99c23c86290c9a 0xd741ac8a790f0a) (w 0xf2c1e882cd179e 0x4ac6a1434f878a 0x3a3c14e8a7b1666 0x17342878af70d36)))) (q (q (q (w 0x21743c2878d0b6e 0x193432b865308ee 0x1df41e283cb07a2 0x1102095c34f09ca) (w 0xa761d783b500f6 0xf141e5835b06b2 0xd3e1a7850f0efa 0x21745da85851325)) (q (w 0x4ac1a784bd04ce 0xb345e7835906be 0x4ae1e283cb07a2 0x27ec42e8aa7050d) (w 0xd643bb835f176a 0x2f3c3c4877d06b6 0xf44166812b0b46 0x2c6a133c3cb078a))) (q (q (w 0xd7c42e82870cba 0x1e245e783590eee 0xf141e882cd0b46 0x13bc4da42878796) (w 0x173414384c31bc6 0x1df414a82670ade 0x4ac2d1878d0f12 0xf2c1e283d1059a)) (q (w 0xd6c553800684cf 0xf2c1e882cd179e 0x4ac3c4877d078a 0x1e2c1728704850f) (w 0x1ec1e78799002e 0x21041da829d00fa 0x168c3c68267050e 0xd6c1ac877d0256)))))) (q (q (q (q (q (w 0xf141e583d1059a 0x99e2d882c28257 0x2d6c57687850f12 0xebc14e85590f2e) (w 0xd643bb867514e6 0xb345e7835d06b6 0x193c1e283cb07a2 0x179a143c12b0f8e)) (q (w 0x82c4fd87850b62 0xa1c25e87890b46 0xd6c1ac877706be 0xf2c1e882cd179e) (w 0x2ef2143c12b078a 0xfba14ec65b09ca 0x173457b869b033a 0xa7432d89930f0a))) (q (q (w 0x1ddc105878906ba 0xd6409587c71646 0x2f3c2c2878d06be 0xf44143885d059a) (w 0x11e2095c3c50796 0x4ac3be4287897a 0xb3616b82ba8257 0xd3e1d78d9d1325)) (q (w 0xfa40de802d0765 0x8ae4c985890456 0xd6e72885f311e5 0x34921afc0fd189d) (w 0x1c43ca43c581ea 0x35436b43d180ce 0x15a444c8c0487df 0x11de007812a8857)))) (q (q (q (w 0x156621c8d47002a 0x2fd22c2c0651251 0x13c42a945a3871a 0x31d41b981c08bcf) (w 0xe401a465d88f2 0x19741b98c90806b 0xd601a81c10c9a 0x26f201cc18b1681)) (q (w 0x1dd232ec64d0cc6 0xa3c10746918972 0x33c424c469b9b1e 0x141c01c800e8daf) (w 0x141c00740398a32 0x96430047778a32 0x87410b833684b3 0x1e2e2b688448f0b))) (q (q (w 0x1e5e1ca80650765 0x542420c6371351 0x322a0a5c14b05a6 0x192c66d42d38a66) (w 0x27e62878e84937b 0x196c22a80f108f9 0x85410982a493f7 0x26b64d6880e9403)) (q (w 0x1e8a53cc0690f8d 0xe2c0074a7b80f6 0x29ec1dc400f979a 0x1f1c14981ce94f7) (w 0x37ec33283f311da 0x2b4c328856d01d2 0x168a0e7cab70fee 0x169c57183c30822))))) (q (q (q (q (w 0xfce25889248527 0x136420783e71cc5 0x9744cd834c8b47 0xd3633d85cd184a) (w 0x1d42492c5f31b6d 0x2f7c43d499b81ce 0x21ee3ad875d0e6e 0x7141bf896b0581)) (q (w 0x26324b5c59d0b36 0x14024c6cb491716 0xfce413845f07e6 0x2ddc29e800f0939) (w 0xe92280c4511986 0x232a1d2c66b07e6 0x398a1f9c41314ca 0x193422888fb0b22))) (q (q (w 0x2b8a209c6610986 0xe44330856d093e 0xa4c32088f08b23 0x13841c884130b22) (w 0xd32209c6610986 0x1de440e434d8306 0x185c30984230b9a 0x28ec660459184ba)) (q (w 0x1a5c40e85cb0cae 0x16441a182db1506 0x16460c1830f0cf6 0xdfc2b38373069d) (w 0x2da40e485a10b3a 0x19ec2ae84230c2e 0x207c60f85211182 0x139425b8657104e)))) (q (q (q (w 0x205c54189b7103a 0x14bc3b38717000e 0x204c57d8821183e 0x2b4c460881f0f6e) (w 0x12144bd88270cf6 0x195c2b385888393 0x2dac40e889906e6 0x97430985cb0b9a)) (q (w 0x72416d82c50686 0x60c2c887c11b5e 0x1aec60f830f0a5e 0x19ec40f881315f6) (w 0x2304242897b104e 0x20945698007102e 0x398a0e4c7f7079e 0x84c637439b8736))) (q (q (w 0xba2c8c5d11572 0x6cc2c5858f07da 0xe443fa881e805f 0x193445e469786fe) (w 0x1e7c31686728ef3 0x346c41248bd8cbe 0x34a4101822c9197 0xa4c4c1838d14ca)) (q (w 0x29cc23a88bd0c5a 0x20742d8881f0cbe 0x8b63fb88251196 0x205a465c87b1419) (w 0xe9440e85f10eea 0xfc414348fb904a 0x205c1b98589052e 0x18dc33088190416))))))) (q (q (q (q (q (q (w 0x23ec32586730c6a 0xe943468821045a 0x22b2116c7f7104a 0xe9425888190a52) (w 0x317214bc22d104a 0xaec3d4828f05fe 0x1e8c14b830f0cc6 0x235427787c1187e)) (q (w 0x8b441283a5122a 0xa5c60f881e852f 0x8b425888190a52 0x206a116c825074a) (w 0x8b6412822d079e 0xa5e4798a930915 0x47a17fc1330291 0x19a425047a982ce))) (q (q (w 0x1f04259849891f7 0x1e8c710891582ce 0x108c21984351036 0x260e206897b0b46) (w 0xf9c4c185091cc5 0x29ce0ba815c9307 0x206c541c4e51805 0xd0c46f815e950f)) (q (w 0x5a44088279063a 0x58c3e081670f46 0xf9c28f84dd150e 0x1fdc40d89830b46) (w 0x2a1e2598de891bf 0x22bc013804b01c5 0x65c56940e38916 0x13942118a6f1032)))) (q (q (q (w 0x147c26d88df1036 0x398a46fc98307ce 0xf9c547c4330a06 0x138473148df91be) (w 0x10cc7314a938866 0x195c2b68992954f 0x237c5698ab706e6 0x206a46fc98307ce)) (q (w 0x108c731843314de 0x2dc440c83e709ca 0x23ea576c5070b46 0x147c2d1839109b6) (w 0x1c40c8a931306 0xf9c46f8aed102e 0x2a4e66f881089b7 0x172c2c485cd1039))) (q (q (w 0x322c3148635136a 0x139400783a10966 0x260c41383e70b46 0xe862d184b30932) (w 0x13745fb830f14e5 0x30fc3d184351cc6 0x168c27284231526 0x209c1d087c107ce)) (q (w 0xe8626d881f1306 0xf9c1d08a8f1035 0x29bc287881a8743 0xe8440c8007102e) (w 0xe86272842311be 0xf9c55385031035 0x114424b44db9036 0x57a2d1c661094e))))) (q (q (q (q (w 0x5a4541463582e6 0xe84116881109b6 0xf34260851e91bf 0x150c1d2868d07ce) (w 0x209446f87c109b6 0x1e40c249838742 0x150c1f384410992 0x260c1d0882509b6)) (q (w 0x147a0c2c8df0f82 0xf9c1e6840d0b46 0x1e8c2e6833287cf 0x108c3ed843f103a) (w 0x792199c5b5030a 0x148424c41e58bda 0x1cc42fa8dcc89b7 0x267c4bd48df8af6))) (q (q (w 0x260e34683a5104a 0x398a541c3eb0765 0x25ea547c53d0a7e 0x1a341d28825039e) (w 0x2a9e22188fa839f 0x1ab2576c027132d 0x6143428af78c16 0x139c4608d60961b)) (q (w 0x206c48a855309da 0x10d42198a4b0f46 0x3c1fc840f0822 0x15bc0e788131cc6) (w 0x6141ea88170846 0x1a341d2882512f6 0xd1c31d8af69637 0x6143288b0d1636)))) (q (q (q (w 0x17ac52588c095ef 0xfa44c18b1a961b 0x373c1cd4af795ee 0x25ec25586c50daa) (w 0xe6e34683a5104a 0x24545a48b1f1ac1 0x73c409842f151e 0x20944bd8b0d0ade)) (q (w 0x35fa36ac68d074a 0x2c6e32886ad0c66 0x2c6c2f088cf02c1 0x2a3c0bf80950606) (w 0x1a341d2882512f6 0x206c1fc86d50f46 0xf5440b88110736 0x1a341d2882512f6))) (q (q (w 0x20944bd8e63001e 0x39fa1cdc68d074a 0x19442ef83470c76 0x2c6c4c1839a9637) (w 0x260e284839b9022 0x330c1b9800f075d 0x12644bd4b1b894a 0x2c8e34683a5104a)) (q (w 0x4c4515864301a1 0x1940958c911c36 0xeb61d6806f00f6 0x50404188cf02bd) (w 0x62c04a83ad0166 0xfe436a87a31646 0x205c28e8e63001e 0xe94412897b1636)))))) (q (q (q (q (q (w 0x2bb423441418d1a 0x18743408a2b88ce 0x153435c8429084a 0x208458681410a42) (w 0x2c6c40b84e50ade 0x1a341d2882512f6 0xe6c57b88111306 0x12ac3628a488283)) (q (w 0x25ec57b81411036 0x204434683a5104a 0x25ec34e83d48283 0xe6e34683a5104a) (w 0x358431085451455 0x2e9c35c8b49131a 0x1a7658f898d0c36 0x13941d6876f08cd))) (q (q (w 0x2a9c3d1898502e6 0x14fc208841f0daa 0x2b8c1a3825307f2 0xe44525856d0b56) (w 0x1b4434e881f0cca 0x15bc24288211026 0x5a40e783250ca2 0x205c0a084b30f82)) (q (w 0x25ec255881b094a 0xeb634683a5104a 0xeb220fc6450941 0xe94412897b161a) (w 0x2c344bd43ad8d1a 0x1b5634683a5104a 0x188424b837f0b35 0x94c2d5476f8886)))) (q (q (q (w 0x180433283910ada 0x22d43d145fd8bfa 0x20944bd84db1db2 0xeb40a0868d074a) (w 0x186c2a48a4e916b 0x166c34e832b0c2e 0xe6c40f881703ca 0x204c1bf838b0722)) (q (w 0x73c4bd84851042 0x209436a81410ade 0x1a921cdc68d074a 0x10ec73186851676) (w 0x108c0c287a3086a 0x25ec26d88b51db2 0x1b541d68651039e 0x50419286d1104a))) (q (q (w 0x206c1cd868d074a 0x14ac1f18d608d3b 0x2a4c2a886110a4a 0x136c4bd48b59026) (w 0x136e34683a5104a 0x1aa43b182db0601 0x1ae427286790d02 0x10a421284db0a9e)) (q (w 0x1a743e08169116a 0x204c40d86d10736 0x19442b781cf1042 0x1b541d68141064a) (w 0x12620a0c68d074a 0x14e4334896b03ee 0x1afc35c830f0c36 0x19a45e082c083ef))))) (q (q (q (q (w 0x7942d0830f038a 0x12641bf8391103e 0x1b540a081f70a42 0xe94412897b075a) (w 0x2c920a0c1cf0d1a 0x2a947318231044a 0x1e8c1f883a102e6 0x18bc6ba86a70d52)) (q (w 0x25ec4cf88fb0c7a 0xb6c34683a5104a 0x5a45a48bdd0602 0x206c36888170f82) (w 0x2c8c25584a50966 0x73c4bd88211026 0x1a341d28825064a 0x20744bd86970a42))) (q (q (w 0x1a341d288250282 0x207434b897a83ef 0x1a341d288250282 0x1e8c1b8812a8463) (w 0x19141608ed903ba 0x127440d8a8f103e 0x25bc5918a5712d6 0x186c18786690966)) (q (w 0x73c11886bf0d72 0xe94412897b03ee 0x1904571439b8d1a 0x19a4591849d0a7e) (w 0xe94412897b0462 0x9f418043a18d1a 0x2c0c21287270ec6 0x12ac40d81690aa2)))) (q (q (q (w 0x2ee440b89d70742 0x2e6440e88211026 0x1a0430e861b0626 0x5040e786bf0d72) (w 0xe94412897b03ee 0xc061cd87c10d1a 0x16441cdc04d1bad 0xc0440f86cd0b36)) (q (w 0x1ae45cc83130c36 0x20740e788210d7e 0x1a341d288250282 0x3ec46041f783ee) (w 0xdfc46941f783ee 0x6160c28b4e8603 0x2a3a1d0c0731879 0x1a5c24c83b107d2))) (q (q (w 0x13941b0860b0d5a 0x48c069846908d6 0x7dc0a0881d0742 0x1164221862f0c7a) (w 0x20944bd8451102e 0xeb60b1868d074a 0x10ec1b8858506b9 0x1a5c24c8a8f010a)) (q (w 0xeb43e081670f46 0x25ec22c8141103a 0x58c34683a5104a 0x41c5808b3686e3) (w 0x10ec0a78ea30266 0x286a1d6c0850a3a 0x58409988cf1602 0x56e21a809502b6)))))))) (q (q (q (q (q (q (w 0x1e8c30583ad1cc6 0x12cc24a8493122a 0x7dc408814106e2 0x115c22c862f0c7a) (w 0xe94412897b08a2 0x2ce21b8c1630d1a 0x2a041be43ad8102 0x124e0c384350762)) (q (w 0x18f40a08e2107e9 0xdf436b43f58c5e 0x1e8c21783f501e6 0x504731800f0926) (w 0x12cc1b8845108ae 0x20944bd84590742 0x61c181868d074a 0xec21bec1f71022))) (q (q (w 0xfb41f480f31816 0xdf428e86ad1786 0x20440a08303030e 0x12cc317863d03ee) (w 0x20944bd84590742 0x20421bec68d074a 0x1474731852102b6 0x153c0c580d31d46)) (q (w 0x154c21787a308d2 0xc0c22b84430c7a 0x7dc31783711022 0x25ec22888170282) (w 0x56e34683a5104a 0x18442f58c891181 0x1ab42e586410a8a 0x56c27283030c7a)))) (q (q (q (w 0x73c0fb862f1022 0x1a341d2882512f6 0x2cdc19d82ba87eb 0x108c0c58ea3020e) (w 0xfd44e385510f46 0xc0c0ad84e50d52 0x20440a0837106fa 0x18bc31e863703ee)) (q (w 0x25ec22884590c8a 0x41e34683a5104a 0x12ac36281851491 0x18f431781071036) (w 0xe94412814112f6 0x41e0fb88110d1a 0xe94412848712f5 0x56e0fb88110d1a))) (q (q (w 0x2b020c2cb1f1319 0x232c21283030a3a 0x207c46083d70ad2 0x23c42908a8f0c52) (w 0x20844098499093a 0x8c4083897b090a 0x20740e7815b1036 0x20940fb88110282)) (q (w 0x277a118c68d074a 0x59c30b82410d06 0x232c0c284251c7e 0x23042c8859d0f26) (w 0x7dc24288211026 0x12cc3e084a5102e 0x206c40f856912f6 0x50440e81cf02b6))))) (q (q (q (q (w 0x8c434683a5104a 0x55409986888283 0x182c28e8085029e 0x33143d1817f0876) (w 0x12cc3e08521151e 0x206c0fb881112f6 0x1a341d2882502b6 0x199408384a10462)) (q (w 0xe94412897b0282 0x25ec0a083910d1a 0x41e34683a5104a 0xcda0a0c45911f5) (w 0x5cc552415582d2 0x19a414882bc82b7 0x7de1c78acc839f 0xdcc22a80ef0901))) (q (q (w 0x146423c42318cae 0x12643148a8f06da 0x11442528393093a 0xdc608388268677) (w 0x1ed21bec9431281 0x2a3a1fac33b0202 0x245c54744878a32 0x137449e4487890e)) (q (w 0x1f1c24c800f0936 0x121c228833b06ea 0x124e314849a8677 0x121c228833b08fa) (w 0xcec249847e8677 0x124a19dc48708a2 0x114419d8caf090e 0x24b417383148677)))) (q (q (q (w 0x1af447982451c62 0x11fe3b1874b0cf6 0x121e23c8e2f09c5 0x301a19dc3f50675) (w 0x296c1a143f58a0e 0x2c0452d89da8927 0x129419d449584e2 0xa1e32682868677)) (q (w 0x1fa26dc2570c01 0x1fe05480a5085a 0x387a052c0db07dd 0x1612054c2d10442) (w 0xc6457e42218876 0xb021f7c1731602 0x1264322837f0faa 0x7c1b444dd8936))) (q (q (w 0x6342878bd28c17 0x11a41ef8bd48d13 0x1894151469788d6 0xef427b469d88d6) (w 0x2441f43bd89fa 0xe546b244f790be 0xb445ba44fd8cce 0x33632c80cd155e)) (q (w 0x33432382d7155d 0x1964144856d0cce 0x8bc07682b0819b 0x76410781b70b16) (w 0x33432c82890ada 0xa2426d82c0819b 0x3342d48845082e 0x13f2066c6670ada)))))) (q (q (q (q (w 0x164c3be41b78ada 0x15b443080cd036e 0x199c1ce8d64819b 0x76618e8d2e836f) (w 0x8be09a85351a91 0x4aa02ac66700a9 0x1f2a160c0ed01fe 0x1ffa168c7c90062)) (q (w 0x206216bc801000e 0xe7640b8825000e 0x105e437803110f9 0x82653282090d15) (w 0xb9433d80bf1829 0x13fc2858e82817f 0x191e14789508b27 0x15061e183c70a81))) (q (q (w 0x1a2e456824511e5 0x2e2354c13302bd 0x192400546d5892a 0x144628685108017) (w 0x24ca36bc50d12f1 0x14e42e4474b8cb6 0xd1e32883468b93 0x29d23d1c1811b91)) (q (w 0x1b042d747b58302 0x17762dd85dc8b5f 0xb3201ac4bd0069 0xc7453942cd851e) (w 0xf9e20783e68fab 0xb3a24ac18b0929 0x5cc19e42cf81aa 0xa4e32f8292867b)))) (q (q (w 0x216245ac66912d5 0x2e5c23f48598b66 0x234e077891688ff 0xc5c46789131af1) (w 0x38a2043c1d3010e 0x386409543178326 0x131418b807300d2 0x21c1b240738326)) (w 0xc5e2da889c810f 0xf7c08d8b171a69 0x23c647e844508d2 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,66527433515093),(4,139102516093015),(5,139104664338552),(7,119861197504711),(9,119860593524871),(10,119860593524883),(11,657604719426961424),(13,17593863946245),(16,1315106069726666765),(21,7674638256168252850309),(23,9298258017367941783685),(24,16979255381),(25,869299194304995473),(26,9187469457735447543973),(28,547233879785268486219259510917),(41,118761216049287),(42,127006345150599),(57,15101075609),(59,140750441750688),(63,663550369790256805917331881988),(67,8412584591856782745705),(69,1126026913053556908),(70,5476443726140886613743508215889926),(72,32040223829836485148057604),(75,164714279949989408411271453025436524929030),(77,67102983902949884982067334),(81,127005539745855),(82,14499438108649850052614),(84,12819341489),(87,1108009218291196083),(94,4464575972337015734317),(95,68723839320117),(98,1819522976048488501),(100,8486515706431924699238),(102,15504023733),(103,139102449369175),(113,232759024658543935502294384661),(114,14315051716762860142596),(116,1099005318040723589),(117,8265100695865148883040),(125,15503622196),(131,16980017204),(134,122057469034656),(138,9335092931777203462169),(149,9798992004),(150,4612176961917619044372),(151,563017030140862524),(156,1026926276277772352),(158,120960574849177),(159,7084360440965059412075),(160,122060220711059),(162,123706333732928),(165,623988277804270929959900577932),(169,548888),(170,436884902009765913),(171,1108020214011076774),(173,14899576977),(182,1842025026367455248),(189,1108012517094178982),(194,18279035134983241956705194263389421600),(200,972891332119953543),(202,7969876220142590550098),(203,127008023134361),(204,218259904036963),(205,37480611406061045989883948),(210,1315079681447600132),(211,1315106069726666756),(218,12148121733),(219,127008761372807),(220,8486529217774857560160),(223,1026918033095172228),(227,1103503968993730758),(228,8486515689937504493620),(230,876630),(231,14429765779),(235,12752117895),(236,127006546477222),(237,414377898989232148),(240,136905708208321),(241,123705796796551),(242,57181517430846),(245,16711688370),(250,137451705696443),(251,8449568166842706493575),(252,8302025743848468381841),(254,1099008066820014270),(255,127008962363561),(256,8301899617216754352192),(259,8389492796),(260,1135045110847455431),(261,6235476935654773530676),(262,563017029469773901),(263,12483674284),(271,15503532185),(272,923325894273106055),(273,31435797993665150559920133),(277,5111771404078734205488185505808549),(278,106114952658996),(279,123709756153998),(280,125908847075475),(288,57179973738535),(293,134702926627003),(294,8191286722713437462673),(295,16510263471),(298,2109620692289712716714784967737380),(300,16040706191),(301,1071953480082833553),(305,292766964148019217),(307,6235476935105957257301),(317,66527366520870),(318,468429893160902701),(322,8187789359),(323,1121517267790217412),(329,75264155693717694289969350),(331,74357461319943989628690514),(332,1107991623890280617),(333,31435797993673398306627605),(334,959382182505652317),(339,16913375373),(340,103366241058964),(345,16510337205),(347,1556646),(351,123709689569413),(352,12147925126),(353,761166618121920597),(355,88255274419400942188396548),(356,9445872500154973249752),(358,16846340283),(359,29139474259987),(360,1139528367697231896),(361,1108009218089877719),(362,114905475432480),(363,963886879765110888),(364,544994935452475437),(374,1819512527936462880),(376,74357461319966529617059902),(377,12685058222),(378,139100905971886),(379,16980091054),(380,106115557138606),(383,846779545021481100),(384,896276805966422117),(390,13355507813),(395,1135033558257049705),(399,1031445275242340500),(407,9335016377178527531072),(409,37388858054694326246545337183145304116),(412,463922444504342535),(413,118211795648564),(414,66498742345049960996716628),(415,37480611406061045989883941),(416,2535576054278599099717986134999084),(418,3910998008641085620268),(419,139103590695117),(421,869298092913451057),(422,9445746381766710321253),(423,76171329678278182246596804),(425,472934592233037911),(426,139103120875733),(427,1121517267924459668),(428,108311694327940),(429,68726456705072),(430,116008275722372),(431,959370086871089305),(434,126459139006569),(436,1459212463857246212),(437,1459221259950268420),(440,12080611380),(444,51682885181459),(446,972861641279045684),(450,1468229559387799623),(451,1468220762757849094),(452,1468229558850871302),(459,5704802357),(461,3911029531088892821543),(462,9150548947440507879476),(463,1035945575865442438),(464,116008745582729),(466,136901278269492),(470,932333093527814277),(478,1567320846489067604),(480,15053020595190753755202),(482,123707206082696),(484,1013431976714764433),(485,113809252466820),(487,16711950529),(488,7895967656007152246870),(489,56631627620439),(490,125908847091925),(496,54168272163194087940543309825207550029),(498,1076480171736342663),(499,76171514123198172359172303),(503,106114751537294),(505,15503777958),(506,986405427121127564),(507,139103590523025),(513,6912958551),(514,4058707082415199346758),(516,16510238783),(517,125908376821907),(521,9187519003930767294516),(523,1139547059529613432),(524,67074571862063),(527,1108007568553853107),(528,8275485590897981956027835883208736),(533,3837386693622905561120),(539,68010121088617062100770900),(548,50583239294995),(550,247613699965983328697571246086),(551,1751951388109856789),(557,436884899660726280),(558,84122639843412),(566,9076870067983295602854),(568,252569087675446006927650267140),(570,16711999701),(571,981897982155833478),(573,990910679573102740),(575,37782400256209871622914109),(577,9261364524272049627284),(579,340322912878049595222113151707324710297734),(585,869299193499730080),(586,990898032773046412),(588,122060287959238),(591,15101255887),(593,16980385985),(608,16711852185),(615,262463238002839697615883386884),(616,486445941138726917),(617,52232909922324),(621,16040706239),(622,609133602681357525392963731559),(623,1035911485299957784),(624,127008694296791),(635,558512880086581315),(637,307041169708493863709275947074),(638,15503999111),(640,1139545960152228053),(648,1139534415615606868),(672,123160269340877),(684,123709689569486),(689,1153045214095073440),(693,127008022667411),(696,88255274419400942658158596),(697,4501496501875354517541),(698,3726688205987186515988),(703,1139503072822354004),(704,544992186539229222),(705,139102583947432),(706,936836693155217543),(707,16980287669),(710,129757741613220),(712,66527366520877),(713,1013431426489106600),(716,1117016417478754424),(721,1121518367436087494),(722,131404995559591),(726,130857387614374),(727,1139547610023633044),(732,9150598490336890331256),(735,626466879072902621076550877348),(737,35738288857105),(738,12819243173),(739,139104060448961),(740,15101255893),(748,68726255427661),(750,37480722248663321169739820),(754,9003002017000365596820),(755,563003285104599072),(756,138554371571884),(760,68726255525973),(765,981900731069595794),(766,131407009210574),(767,16040902830),(768,16040706222),(771,59380607615023),(773,1459212463857246217),(794,999903581216841870),(803,105015374389413),(814,17181909205),(823,140754200477925),(824,1153058408234393753),(826,17181909208),(827,262472306053458114634320543810),(830,68725584339004),(831,68726724984891),(836,140752589594769),(837,8389378095),(839,1153060605781155993),(840,16711950549),(843,30226281806164425760096260),(845,135252883652780),(846,382843355278901268),(847,1031441426616098952),(848,127004935200855),(852,999903583431557262),(853,1153060608667254972),(855,32038932580275920686080006),(870,544996034964398118),(873,1751936540138848260),(874,66498594793621966526972040),(875,1139532216055480416),(876,1787965337157812228),(877,1121526064957112516),(878,1751958533056086060),(879,1823994134176776196),(880,3318039),(881,1842008532686258180),(882,563017030409134125),(883,2435051291319650533380),(885,3252489),(886,3318025),(887,67077457903663),(888,3318029),(889,3318031),(890,1139537711398584407),(892,3252503),(893,4612122919273994133529),(894,1035953269896061033),(895,3350807),(896,88255274473445787856699396),(897,122515278017277292232463966793108461502468),(898,35738154639377),(900,2515281263461055152098503842873376),(902,3219749),(903,3252517),(905,9297848145815211638908),(907,3252519),(908,936845490791792785),(909,3350823),(910,1769972931565568044),(911,12617949331),(912,1783483730447679532),(913,50583374045252),(914,1819512527466643500),(915,1842030525603495980),(919,3350833),(920,6510207038),(921,1117016417612955768),(922,14352044320389790793794),(923,14499618272979467206722),(924,14794766178158820032578),(925,17181909207),(928,3350845),(929,32989308690452),(932,2535563672459985595237813312790574),(933,117110606307475),(934,139103724544169),(935,37480537763218633274179632),(936,136904298406036),(937,3252549),(938,3318085),(940,3187015),(942,3252551),(943,3318087),(945,14942340130748496445506),(946,14647120165776485146642),(947,14610298737421724516418),(948,544992186538844167),(949,1153060604975915181),(950,3318109),(951,609133602681357481412095959123),(952,262473817100029646079260827668),(954,16711876821),(955,121510330744965),(956,140754200355029),(957,9482387620504831451221),(958,92368775725188),(960,76473708738658527365038268),(962,59927746158624),(964,954843394345042004),(965,127008962560166),(966,1134987379439861884),(967,14429986994),(968,307042076661112988414421516332),(969,495453140394188877),(970,963850593599782998),(971,1040445876286398599),(972,684627416702812184),(973,1008886589873487968),(975,1121527164602957921),(977,123708951216273),(979,127008962502825),(980,436862909092601864),(986,123709823836305),(987,563017031013433421),(990,136905574113495),(994,15369412781),(995,810728206269186100),(1002,14899749018),(1005,1031448024491663570),(1006,9445872495206566863053),(1007,4612122914324513988628),(1008,16711983319),(1009,1135033011521355909),(1010,136905641173207),(1011,1013430876867518624),(1012,76473561164703736517214302),(1013,118209446748295),(1014,990909028627644563),(1015,15053034108739421585474),(1016,247613700556247612757293187076),(1017,1139534415078260870),(1018,6913040454),(1022,9150544409203177455736),(1029,20771337609743961784390298834861129753),(1034,118761685827750),(1041,14905446644799228059701),(1045,262471096758649569834780794900),(1052,495453140125491217),(1056,134154580041876),(1058,127008761233574),(1060,8043730788922128744582),(1061,4612122903329531928601),(1062,16711590036),(1064,77380587633871626778149068),(1065,125906229469332),(1066,554003234286264358),(1067,6107619350),(1068,36573806527539157284364295),(1070,1116972980930379896),(1072,125909249466501),(1078,57181517627430),(1085,98833596927163654625394754),(1091,20771337609745775615891122542405337132),(1096,92919471218821),(1100,468430992672546863),(1104,135251877028006),(1106,1819512527936544812),(1108,123709488275637),(1109,136903425990740),(1110,8389378110),(1111,51682885672982),(1112,53332488609824),(1113,6308913214),(1114,65289927214886079861416034),(1115,9335151500564068925549),(1116,292763115857379348),(1117,8188125246),(1118,1121527164602876001),(1119,1013431976714739857),(1120,126455917699124),(1121,436896998315204629),(1122,846776246486589580),(1123,135802303979668),(1124,972894629648466067),(1125,18279035134983241956705194262919741506),(1126,1013428674756812935),(1127,12953575596),(1128,118760209064072),(1129,990910679573176467),(1130,977380083239649332),(1131,119307280253012),(1132,972894630654484501),(1133,563009331411722260),(1134,1121530455687692312),(1135,18445148062207997707565499073868316730),(1136,1153060609539883224),(1137,119307280056404),(1138,544996034964226096),(1139,119307280056406),(1140,1139531663681945745),(1141,1017919075747807296),(1142,1108012517094514854),(1143,8449491560009778503700),(1144,30226355606654268528033810),(1145,8389509214),(1146,1139537711398125655),(1147,7382745171),(1148,92368640942129),(1149,122060220809414),(1150,47834460618772),(1151,563003285574426656),(1152,8389509182),(1153,62871005569952444725706888),(1154,122060287959175),(1155,16711999657),(1156,8486529178192438960152),(1157,14496768136),(1158,4538191810746502094868),(1159,9076653861114173595784),(1160,1139531116745236676),(1161,106115355779241),(1163,990910679573176468),(1164,117110136447109),(1165,117110941851817),(1166,5132068673494926748087891515539488),(1167,7382745139),(1168,9150233644883486449689),(1169,16712106200),(1170,2535576055185145854442073225543724),(1171,139104663568468),(1172,7674566190327542120583),(1173,118757994471445),(1174,262470492037476332793191841836),(1175,1031448024491663508),(1176,134153036538003),(1178,9445872512250003554485),(1179,1139533859148005463),(1180,12752068743),(1181,12953395335),(1183,77380587606836832189685934),(1185,84122639433780),(1186,6912983102),(1187,68726255263797),(1188,117110136520878),(1189,1139529467276443796),(1190,118761014739080),(1191,17181450409),(1192,105015844151461),(1193,119307280253014),(1194,1108004270019068039),(1195,1026904286045216792),(1196,118208842637460),(1197,14094074003),(1198,1745043),(1199,130857387475110),(1200,67626945273926),(1201,12752117929),(1202,9297843613625530097688),(1203,16510361778),(1204,4612122915425703436313),(1206,92369245610068),(1207,123709488152729),(1208,6510305342),(1209,1728678),(1210,46733808001044),(1211,77380587498748243787415740),(1213,1139528365549494324),(1214,14429864102),(1215,118761551667348),(1216,118757524668561),(1218,1153060608197492910),(1219,972870438983245957),(1220,16712122581),(1221,125909249728676),(1223,1040455773300588713),(1224,1139536611954204808),(1225,9298258017367942070468),(1226,1135037411916849288),(1227,32040223973969267557703684),(1228,1012666085185398941849200246788),(1229,136904298406035),(1230,1013431976446238880),(1231,16980336855),(1232,1139548160047939758),(1233,1026943868463816800),(1234,8117526762517664243845),(1235,4612154448320481894468),(1236,135256306262164),(1237,139104932864215),(1238,1134991228535906428),(1239,16980025491),(1240,1031443075212312709),(1241,16980025477),(1242,8389492828),(1243,8389361724),(1244,1117019159613341790),(1245,15089995133836673368108),(1246,1121523316177797284),(1247,140754200477909),(1248,562985691106377760),(1249,68727664549933),(1250,15504023721),(1251,53332622442513),(1252,1035933475532513344),(1253,414377898519330836),(1254,68726725025851),(1255,99517480599705),(1256,53332153114694),(1257,4612100396326712680473),(1258,563017029805252677),(1260,134153036538020),(1262,9445746394417000456352),(1264,58035080926042198874169369),(1265,563009333223923732),(1266,4612154448318535573557),(1267,136903761657952),(1268,8412688191693192757380),(1269,9003002016997009727636),(1270,117109331009684),(1271,1098981675319574661),(1272,1098977826827509908),(1273,382835108740366361),(1274,1126004373065261234),(1275,1013430876934627488),(1276,1013431976244936864),(1277,990910679572979859),(1278,414379000178581529),(1279,4612122915425703338009),(1280,29140346839060),(1281,122602056810528),(1282,623996741502673509406526144672),(1283,869299194305052817),(1284,127006479278144),(1285,140754200355045),(1286,98531513050719486512644174),(1287,486445940870750225),(1288,139104933036225),(1289,1031448573777313925),(1290,16712114366),(1291,68726725288027),(1292,1031441426750316692),(1293,7674638263316085088398),(1294,563000534983155732),(1295,117659019255903),(1296,9224480056518695886995),(1297,136905708437657),(1298,53332153065504),(1299,17181909145),(1300,14496768148),(1302,68727664844892),(1303,136905574113433),(1304,108307734503444),(1305,68727664451629),(1306,15101075625),(1307,1013402835629580436),(1308,869296994006646920),(1309,1859774),(1310,136905708208309),(1311,1013430876867526816),(1312,130299510718512),(1313,3984965149811403816965),(1314,1153058410180837591),(1315,495453140528291910),(1317,130857387729111),(1318,7674633757517434462344),(1319,8188125278),(1320,1121523316177813639),(1321,7969952820925654245509),(1322,1108004270018969747),(1323,118761685827731),(1324,77379554490088964776173728),(1325,12953559214),(1326,495453140528439334),(1327,136902151053465),(1328,1107994921686679684),(1329,127006345150633),(1330,16040648878),(1331,33551491928950896100589612),(1332,12818817127),(1333,60479448473622),(1334,126457998540934),(1335,53332488675408),(1336,175654130839355399),(1339,9187491980683735875782),(1340,6641516997551970091060),(1341,65289668987529132960546832),(1342,9445746394416664912032),(1343,9445746396066469306528),(1344,118757994471557),(1345,995409880617107592),(1346,262474119405294048980687765580),(1347,122060220809369),(1348,136905708314840),(1349,136904701681880),(1350,17181450385),(1352,1139548161390158012),(1354,14942245541958624911366),(1355,4612122914324849532953),(1356,126458065182804),(1357,1108012517093875847),(1358,136903761657880),(1359,15089733919008555704326),(1360,135251876716679),(1361,15503605895),(1364,125906229543045),(1365,135255970693295),(1366,127006345150639),(1367,15503704245),(1368,1040450275138142343),(1369,1359935),(1370,6980165726),(1371,1026919679208005684),(1372,66527702081584),(1373,14899601568),(1374,119860794556561),(1375,563007134804615245),(1377,864788446912512165),(1378,1071978770998018193),(1379,118761685926023),(1380,6494006103054195196039),(1381,495455339618344997),(1382,1031441426616467592),(1383,139101174472878),(1384,1581222),(1385,1035926878462746676),(1386,1135032458745421929),(1387,123705326993553),(1388,136901815607460),(1389,16711663797),(1390,17181909173),(1391,96218610172039),(1392,136905574113505),(1393,1108012517094441158),(1394,6913040422),(1395,1026937271394050132),(1396,116009819324548),(1397,68725785616455),(1398,32040223973969267557703701),(1399,64986330637898063820193927),(1400,136348636741648),(1401,1747442840008957956),(1402,20771662150581448055390039675198980142),(1404,32039670540121858879045636),(1405,7382720599),(1407,382843355748802580),(1408,106115355779217),(1409,15053020599039849799746),(1410,4058752127208572772435),(1411,7822234720708013883476),(1412,7382769755),(1413,123314492361823285045502018),(1415,7181500464),(1416,14429888659),(1417,9150454357554480742416),(1418,3173137230899041058820),(1420,14429986997),(1422,53332421550148),(1423,53332421550112),(1424,1035947774888738918),(1427,10805051408),(1428,1139531666433941652),(1429,120960709206197),(1430,1139529467276443853),(1431,6980165699),(1432,1116972981131706488),(1433,981897982156210240),(1434,3837377674879047172133),(1439,95119098388615),(1441,1139536614571491497),(1442,6494033124651959435400),(1443,17181909221),(1444,53332018831392),(1445,7181500496),(1448,138553766912067),(1449,563003285440167968),(1450,16912310332),(1451,8389435452),(1452,1135032464650698812),(1454,66800715545551981398753420),(1455,8389484636),(1456,67077591769147),(1457,118761685901510),(1458,68725651243067),(1459,9150521906049252991096),(1460,8187682863),(1461,37782953658532082238308398),(1462,6308634671),(1463,1098981675319459988),(1464,127008492937429),(1465,25390246427772384673071110),(1466,134153036538004),(1468,58830852235300),(1469,16980582625),(1470,4612154448320146350157),(1471,123709890871443),(1472,123314344747336099095494722),(1473,468430992672219143),(1477,3837386691975785865248),(1478,139101174407316),(1479,139101174407332),(1480,468429892825489444),(1481,168797668150216573936684183442075429158916),(1482,140754468642997),(1483,876638),(1484,6308765755),(1485,14905446644799228035116),(1486,134702322122836),(1491,67076719501344),(1492,139104932913377),(1493,68723839295520),(1494,37782953708079925550268453),(1495,108312969494662),(1497,414377896640176147),(1499,495453137709432877),(1500,15503909077),(1501,14429962421),(1507,436884902143983641),(1508,7382483003),(1509,66800826171964430826479758),(1512,2150168177918171692144604718940204),(1516,1040450275608494216),(1517,1108012514678194287),(1518,14942340134597927993410),(1519,14610298741271156064322),(1520,77380587534779238151618708),(1521,563003286044188704),(1522,1139547610023706840),(1523,1040453574143295654),(1524,3984965149814424215629),(1525,972891882479747205),(1527,1108004270019068111),(1528,8412688191692588777604),(1529,118761216065669),(1530,8412688191693260423366),(1531,8389451838),(1532,1040453574210543748),(1533,563010433339629601),(1534,15503605935),(1535,454892702778163205),(1536,16040730798),(1540,1468220762757849127),(1542,468430992672694351),(1544,2028451434957260068077355105665030),(1546,563017030878896181),(1547,74961370746403335789641848),(1549,563017030409134133),(1550,1153045214162182304),(1551,8389451870),(1552,1139547611433017560),(1553,1035950524204638342),(1554,68726389776432),(1555,756688859836784772),(1558,127008090284179),(1559,972877036053012613),(1561,4612172453920750608409),(1562,563005484933062709),(1563,125355600846953),(1564,77380587606841232384024780),(1565,486445940870610961),(1567,53332488167441),(1568,12953444521),(1569,118761685311583),(1572,126455112474729),(1573,76473782561666368001245357),(1574,468426593418076208),(1578,92369245610118),(1579,47833453633555),(1580,99517077823622),(1581,959366237707739270),(1582,869299194305134737),(1583,414377900465627161),(1584,6308913231),(1585,136905708437719),(1586,869294245159903327),(1587,9003042553245705347282),(1588,59380607754287),(1589,1035925232349929606),(1591,59380540940324),(1594,9003002018649834406021),(1596,436884899660742676),(1599,120960776315013),(1600,66527702065219),(1601,8302034753247350751377),(1602,8302034753247350358161),(1605,1108007568822436055),(1606,8486475169086804394118),(1609,9445746396616225063057),(1610,118760209064084),(1613,9150598490336890830968),(1614,1040450275608395912),(1615,1787984030600568836),(1616,127008962683044),(1617,129757741752484),(1618,9335065929974743187604),(1620,136904097587413),(1621,436884902143975449),(1624,468429893161033796),(1626,1121515068901204103),(1628,16040845486),(1632,1099008066820260053),(1633,139102651064525),(1634,53332622385169),(1636,3136216737647807332357),(1637,118761685901447),(1638,15101255815),(1642,9003002018649833898131),(1643,104464343318623),(1644,1031443076219043987),(1645,1099005318040944804),(1646,1139532216055480488),(1648,454899300049461268),(1649,1153045214430691536),(1651,138554371571901),(1652,9224385468831423414426),(1653,1121517267924459673),(1655,69218234859624297375694901),(1657,139102718173331),(1658,135254628827351),(1659,1841981044291584004),(1660,6510272579),(1661,32040297760945562395926534),(1662,972877036053012627),(1663,118757994471559),(1664,123709554892948),(1665,68726389776420),(1666,118210252128422),(1667,139104933036248),(1669,16712106209),(1672,15503605929),(1673,118760477499525),(1674,68726725238869),(1675,136905708314849),(1676,127008962396329),(1677,16711983320),(1678,16711983257),(1679,125906229428372),(1680,108312634007700),(1681,382835107532316694),(1683,98967322140813),(1685,9445746396616225054880),(1687,127006345150630),(1688,10738671749),(1689,139104932913305),(1690,47834460635158),(1691,15503335559),(1692,73753182891143742128226472),(1693,10847153946333888954374),(1694,127008962560169),(1695,6913024094),(1696,563003285440069692),(1698,16711491737),(1699,123709689569415),(1701,563003285440045109),(1702,11342651525),(1703,87971199090833),(1706,999912929481719953),(1709,53332622827552),(1712,2515291169097210980392989583048770),(1716,125908511531156),(1718,1433766),(1719,1433769),(1720,125908377297060),(1725,106115624304816),(1726,16712106199),(1728,14966276199),(1729,140754200305817),(1730,68726389743703),(1731,68726859505751),(1733,563003285574426644),(1734,11342651540),(1735,135252883685548),(1736,761196308224704647),(1737,2040021),(1738,59380607868999),(1739,262472003526792244406432153644),(1741,1067471872701530248),(1743,382838957635182617),(1744,563003285440184340),(1745,15906668685),(1746,92919471218836),(1747,1022438075987951764),(1748,53332622811168),(1750,17181909236),(1751,4058752127208035393543),(1752,9261364524271848161428),(1753,959359089606967428),(1754,68725651284021),(1755,2535563671855448907461402672087084),(1758,436899747228819481),(1761,1116976830227726456),(1763,7896165820435117408342),(1766,32946955232168386186657838),(1770,436884902009765905),(1771,3910970977696532979718),(1773,5839134799),(1774,53332488675360),(1776,60479649800254),(1777,1008926177124515936),(1778,16980582593),(1779,495453140528029734),(1780,122060287959250),(1781,122060287959187),(1783,1067474069577007252),(1784,1728702),(1785,262472305979671137239970709570),(1786,247607957346947703477347958790),(1787,67077457903695),(1790,119687567288493311217205314),(1792,120960574496901),(1795,130857387729065),(1796,3874271165776117669908),(1799,6308741167),(1801,9335169515514951745656),(1804,118757994471571),(1806,382835107062530056),(1811,1819512527936544817),(1816,6308732987),(1819,119688268305299409180672066),(1822,68723436593188),(1823,67077122302031),(1827,382843355748802585),(1828,7382507579),(1829,1319609671501783044),(1832,57180980633648),(1835,68726725271643),(1836,123315045764145496331927584),(1837,15089828501747556081668),(1838,68726724976693),(1844,495453138984509485),(1847,2150158270771006118243477641109550),(1851,2231327531125884027896671372673030),(1852,68723839320109),(1855,9335178535360133824705),(1857,119860593524904),(1862,7231862348606625349765),(1863,563009333223759925),(1865,67623992074276),(1868,14905446628856040955950),(1870,3689691126249694732292),(1876,123707206213785),(1879,563007134804508708),(1882,6494042131851214160008),(1883,144128933447737351),(1886,125906699329705),(1888,1564844),(1889,10847153946334090280966),(1900,53332622712849),(1905,1067465824917815432),(1906,815235105438089240),(1913,15503630505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695797 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22bc0018401132d 0x209a478cd3511e2 0xa5a48ac7d901be 0xc74095813119ae) (w 0x42c08486970032 0x11a41ef84eb11e2 0x1fdc06f88fd031e 0x15b4066866709fa)) (q (w 0x312440787bf0ade 0x1cc51a8c371012 0x1ce00384450062 0x37c14bca3111dd) (w 0x24ce06687f68d2f 0x3124018880f0d2e 0x24f600387f9186e 0x1c6248933186d))) (q (q (w 0x11946778e8e9283 0x5424b5c2e506c2 0x89e693814b044e 0x52e1538def0295) (w 0x163450283ab0245 0x119c27282270296 0x62414b80d312d6 0x1efc2628941052a)) (q (w 0x30dc40787f9127a 0xc40398007088a 0x89e51b814b8cd6 0x2b4c1b28297062d) (w 0xd841da83951392 0x39c07988fd0256 0x1c754822701a6 0x1f4262803100e6)))) (q (q (q (w 0xc5a079c17d0296 0x1c0188ad5019a 0x304413f8d1882fb 0x123c113c10b0212) (w 0x209c48a8d3d06fe 0x2b5418b856f02fa 0x111400387d910be 0x89c478417d8062)) (q (w 0xf7c27588370f86 0x111447e8469052e 0x3462113c56f072e 0x15b427e87990522) (w 0x89c06980df0fc6 0x1cc0a580f302fa 0x1a5c26f42278062 0x5f400382271392))) (q (q (w 0x89e039814b01e6 0x15dc226810b11e1 0xa9415088fd07be 0x37c4e9867d16aa) (w 0x89c09c895705ca 0x5f40188007072e 0x1ce039814b01e6 0x1cc55b8ef306c9)) (q (w 0xb02079c0070296 0x3af442982f315be 0x4aa0becad30362 0x5f2074c29101d2) (w 0x1cc0a58007138a 0x2d7c576407381e6 0x4fa079c46708d2 0x4c423b413f8b76))))) (q (q (q (q (w 0xc4433414b826a 0x15f2113c87502fb 0xc240a842138426 0x233c15c42978a2a) (w 0x20b4039882e854f 0x19ec51643ab9076 0x15de1bb858e889b 0x19f6332856d11d9)) (q (w 0x34aa110c0850441 0x3bc66a46978d96 0xc4004886891db 0x24562ee861091e3) (w 0x157a49ec4d30ced 0x12e428a8d2b0192 0x21a4478889b0d82 0x2c82064c8770062))) (q (q (w 0x155c16489418866 0x12e436087dd0192 0xc443488f11136 0x18cc4df40c990ee) (w 0x3242b281431522 0x226c25c85150d82 0x21dc018886911e2 0x23c4434889b0b5e)) (q (w 0x14e4064c8770062 0x267c4a0855c8287 0x155e064851502ee 0x155c29b85331641) (w 0x5dc4ce45378192 0x3220a1c5370286 0x2baa064c1430956 0xff447941438802)))) (q (q (q (w 0x369c2c743ff87fe 0xdee32b81b306f6 0x168229bc57f101d 0x29622abc23f048a) (w 0x228c133457f8a6a 0x1934438864b112a 0x16864f4839e84cf 0x1f9443f8267101d)) (q (w 0x16be483889c84cf 0x99e685880f04ce 0x2fd23eec25d03d1 0x31fa1f5c3af07d6) (w 0x267400747e58a1e 0x25e609a8ce89283 0x13fe22984ff0fb5 0x26024c1c1670f75))) (q (q (w 0x1ac51c49818966 0xa3c017878d03a2 0x192c0f586430522 0x263a017c5b1112a) (w 0x190c14789231226 0x2274688878d8c62 0x1cc453402f805e 0x37f40ca491384ce)) (q (w 0x16c00f84ed0db2 0x47c23481090216 0x228c47e83610232 0x444265844510be) (w 0x244c445848508be 0xfec2738b92832b 0x1544457854f0096 0x217c451848b1b52)))))) (q (q (q (q (q (w 0x374489888b088a 0x2664238811c87f7 0x148c21084451cb6 0x37406b83fb0a4e) (w 0x111442f88a3032a 0x203a06bc9131116 0x5a441e86c900ee 0x244c44580d702c6)) (q (w 0x244c350888a81af 0x1c4c6d24195901e 0xc3c0b88d4d1272 0x222c4e885971bc2) (w 0x229c003880f1226 0x65444e80d70fb2 0x192c3678dac81af 0xbc48980d7112a))) (q (q (w 0x2d1a017c80f01ae 0x228c44a802f0ef6 0x16ba017c80f01ae 0x228c01782c30b62) (w 0x522017c80f01ae 0x35e0568b01026e 0x4de22b853d11f5 0x15b465083730455)) (q (w 0x3b8c2c441958cae 0x23244d642c386de 0x12fc07e812713da 0x10860b1833687f7) (w 0x21c4017895910fd 0x33fa1fdc0f507f6 0xa244be44718966 0xfee1fd880e8997)))) (q (q (q (w 0x179a1c7c38f076d 0x149c29183c11606 0xcec40b45239cb2 0x176c13e82068b2f) (w 0x16be294868a84fb 0x2d4a2f3c73515e5 0x13bc2cb471382d2 0x130c0ab89228e6b)) (q (w 0x20720abc66303a6 0x55c40f85b11a2e 0x198c40b87f70416 0x29f20abc8210d22) (w 0x148460f420b82ee 0x20743fa837f14ee 0x19844918d170c5e 0x104c40f83a5095a))) (q (q (w 0x29ea0abc1571032 0xfa42c644138846 0x22be03a8bea903b 0x20440b48d4d0f81) (w 0x55c40d866b045a 0x206c39a83a49193 0x280c24d473582ae 0x1cd433081571036)) (q (w 0x1cd646489230c5e 0x2854290830f1159 0x18bc56387c71bd6 0x1cd639a83a51246) (w 0x147e1e183cd0a3d 0x35c239ac7350fed 0x104a01ac287006a 0x8b44088713187e))))) (q (q (q (q (w 0x13bc3fb83610cd6 0x206c1d28775102e 0x13bc391428782ae 0x248c32688170827) (w 0x20640ab881b074a 0x1f02143c2870e6a 0xa1e3fb82871a8a 0x204426489690f81)) (q (w 0x55c40d83a5045a 0x12c440c866b11aa 0x1e141034157850e 0x36a440584e908fe) (w 0x2eac2d78ba70a9e 0x8b6294867b02d2 0x312a143c3130db9 0xc3c26e43a58ca2))) (q (q (w 0x2fda391c1e50e27 0xe74334881f0812 0x117c41280fb15a6 0x1026322837102ae) (w 0x126c5ee84ab1035 0x14844e187b7114a 0x230460f867b17ee 0xe7433483710812)) (q (w 0x204c410845f15a6 0x55c41280fb103e 0x5dc199856086e3 0xcec4bd88270a1e) (w 0x36040ab8825102e 0x1b2c413867b103e 0x209440b833b12f6 0x361a199c32502ae)))) (q (q (q (w 0xccc40d44099182 0x25ec41388190812 0x55c41288170676 0x10266eb8a5c8667) (w 0x12fc1be8a8114f1 0x1f044ae8171102e 0x20644108813045a 0x205c19d897b104e)) (q (w 0x8b60ab882506e2 0xcce1b880fb0665 0x29b219dc4b70fc9 0x25ca1bec00d00ea) (w 0x3ec1be87c700a2 0xdc440b833308aa 0x18dc53083b686fb 0x351c1be84b70c8a))) (q (q (w 0xccc22984550f8e 0x323239ac371102e 0xdf439a800d06ea 0xccc22880fb096e) (w 0x206a199c371102e 0x1a52116c333045a 0xcce278854d07ba 0xdc611681751021)) (q (w 0x1da1becdf1150d 0x8b440881570d92 0x150c1b887f7020e 0x23043898bf680ef) (w 0x20442518827103e 0x209407d8ad3045a 0x206c255866902ae 0x117c1ce852100ee))))))) (q (q (q (q (q (q (w 0x55c41280fb15a6 0x128c413881f183e 0x206c07d822d1022 0x2042083c59700ee) (w 0x206407d822d0392 0x1de03b881b020e 0x250207dc02706d5 0x128c43941078956)) (q (w 0x72617c807682af 0x1da116c5b710e9 0xf7c4ea42f985fa 0x15e02b83b485fb) (w 0x315a013c0270bcd 0x2102002c00519f6 0x240be43718c5e 0x296c24a8eb482fb))) (q (q (w 0x101c142892c873b 0x1aa22cbc8ad0d76 0x179e5808277119e 0x21c2389c961149d) (w 0x1f7a39ac87f005e 0x14d44bc477581be 0x1f1e287855e8f83 0x4aa3efc50b122d)) (q (w 0x11c66178cfd08e2 0x5823fbc8b10ee1 0x10d446780130a7a 0xfbc05880b70106) (w 0x2c6032808f0442 0xddc0dd806f1d19 0xfbe58880b10256 0x4aa238c4b308e1)))) (q (q (q (w 0x21c61b480b8522 0x20466248006810f 0xe72280c4a50a01 0x562409c06f0102) (w 0x1f2a0aec15d083a 0x272a20ec7c900e6 0x14415b481781be 0x295c169800e9033)) (q (w 0x1f7a40dc6690956 0x1cc43447df896e 0x2c6403b481f90ee 0x209672e892c9043) (w 0xba4103821b0549 0x21064618d8a904f 0x22c639a891b101d 0x12821fdc3fb0fb1))) (q (q (w 0x23c443b44a1801e 0x230e49b88729183 0x11a2280c6690a01 0x5f443a48c991ee) (w 0xd06278834082fb 0x30b246ac2dd1b3d 0x22ac3e448f18962 0xa8406a8df491ef)) (q (w 0x244e2f48d3891fb 0xc942a186cf1415 0x160c2588c9c922f 0x192c1bb8577005a) (w 0x160a48dc56d122e 0x245c48d812b11e2 0x23c64e2856d09fa 0x346a1f9c5a507e5))))) (q (q (q (q (w 0x1de22d2c8f1097a 0x44437a85430d9e 0x27fc4164779819a 0x44437a883d0ef2) (w 0x1fe23bcc0cd00ee 0x87e3bc87c3043e 0x346c10f84b1105d 0x27cc3ff421f8b4a)) (q (w 0x9fc1f689bd033a 0x80c5558d391226 0x282c361864b0cbe 0x1e7c23a80cd00ee) (w 0xa440f5427f8ada 0x29444c983770796 0x9fc3008a650786 0x1b0c2b6879f0c96))) (q (q (w 0x346213fc21f1416 0xdfc11543cb8f1a 0x1e644e883770aee 0x15b468e84fd0f96) (w 0x1b0c1e5864b019a 0x8ae0f582911416 0xfcc571841b083d 0x9fc0f588f70456)) (q (w 0x1e7c10f83cb08ea 0x2a2a0f5c56d0cbe 0x99c445421f93ce 0x7ae0f5821e8457) (w 0x7ac68c84fd01d1 0x28ba074c64b0ada 0x1fb409541eb8c9e 0x2f74176421f934a)))) (q (q (q (w 0x31fc476812a84ff 0xfb617387268797 0x1fe21f9c9471009 0x3a448383f3079e) (w 0x1dc3278ae087e7 0x2ea413343f387e6 0x1b8c29143f387e6 0x12c41c88292883f)) (q (w 0x15de22f87bd0c5a 0x3a42bb84750ffd 0x34cc37a4577920e 0x299414945a59002) (w 0x22f431686311556 0x27fc3df8a9d145e 0x169440784750ffe 0x3a432f82951002))) (q (q (w 0x203a074c577120e 0x11d42c187ff17c6 0xa4e3df8169143e 0x7ac14989670ff1) (w 0x3a403b82890cbe 0xfcc40189070aee 0x3fc58340e9920e 0xa4e4ae877c83d7)) (q (w 0xfce0188d8b005d 0xac223ac5151925 0x11e2078c28d01e2 0xa363268451094e) (w 0x20922bbc2691ba9 0x266c09545a59466 0x131c0c48987119a 0x197e54d8ab0898f)))))) (q (q (q (q (q (w 0x1b8e2a884cd09f5 0x2cca15fc2bf17e5 0x21223bcc4390866 0x1e3621c84331a8e) (w 0x1e7e1ca8a9b0769 0x140c23bc01308ed 0x11da3dec51316fe 0x1a0433b4015802a)) (q (w 0x20b4018882e88ef 0x209625888008fdb 0x2daa45ec4b10e69 0x12c443148cd8be6) (w 0x12f445e48f1897a 0x142428e8014917b 0x141428b80148a13 0x23de54b88628a2f))) (q (q (w 0xd62483c53d1bc5 0x11e463a84e30196 0x19bc2aa8d1a86b3 0x2d5c44644e38cc6) (w 0x14840748a4f09c6 0x248a271c2670cf6 0x23722aac0770c9e 0xb942aa48dd8cd6)) (q (w 0x138e261826709c6 0x138c1e78c1f1069 0x138e133852101d2 0x184c30c83db14cd) (w 0x138e5bd84e287b7 0x360c336866105a1 0x1f3a336c6490d82 0x193c32580771836)))) (q (q (q (w 0x99c33d854311ba 0x131c2618d930cda 0x150c1e782008cdb 0x8061e7866d0f86) (w 0x23b2164c6c10591 0x7143ee466d8a1e 0x523eecae5184a 0x1f0446ec99d13ee)) (q (w 0xb944db84e502ee 0x99c261862b0c5e 0x2f9426184e31246 0x71a489c4c309c6) (w 0x19d43bd882f0602 0x342c32588330b62 0x3a441a88370bda 0x138c48983cf0986))) (q (q (w 0x1f720e3c4c30aaa 0x2dec1338d03033a 0x219a180c0e910d2 0x71c26183011a36) (w 0xc0622a878c838f 0xdcc27f87db0772 0x71e34881c689c7 0x38fc22684f11195)) (q (w 0x17b433d85b10ad2 0x17440d08c6e8aab 0x10e42998e828d23 0x158c25585650abe) (w 0x194c243847c8a67 0x1da243c6850a0a 0x1ef42af477b85f6 0x1b1c0c184c3183a))))) (q (q (q (q (w 0x3a0c21c820a8abf 0x130c60e855f0a6a 0x30e2105c6c70306 0x3614412455f878e) (w 0x82c40180e9100e 0x209425e80ce8f1b 0x7d2067c78d101e 0x198c18e8c5d059a)) (q (w 0x82c401877505b6 0xc644fa41f58f42 0x19ca145c2fb0516 0x193c6c288010cc2) (w 0x201c0b381f500ee 0x82c40180cf01d2 0x58c0678a8083eb 0x39c67f812a859b))) (q (q (w 0xb340b180cf024a 0x20120fac1f50f7e 0x287c277844d0fc2 0x82c40184ef0a9e) (w 0x179c5e541f583ea 0x3dc64a415f82be 0x82c40181670f7e 0xb360fa87ff019e)) (q (w 0xc660748a69100d 0x17b43bacd871001 0x1ef607488070f1b 0x1ef41f3853f02bd) (w 0xb3474187a1012a 0x82c40185190a0e 0x58c0fa87ff0d1a 0x3dc092415f8632)))) (q (q (q (w 0xd5c3ba42cd8f7e 0xc6607488070bda 0x82c40180b10f19 0x59c3d080e9100e) (w 0x4043be8163059a 0x57c18c864d11da 0x1ffc1058803019e 0x287c527415f83ea)) (q (w 0x287c00785a2859b 0x1464283854f0a42 0x1ffc0af880309ca 0x201a0afc20b03ea) (w 0x82c40180e9059a 0x4043be867b196a 0x57c47688030632 0x7d43ff864d0416))) (q (q (w 0x33c522415f819e 0x57c40786c30c92 0x82e282855e83eb 0x192448883730abd) (w 0xdb41818976859b 0x1b0c28b82cd1d06 0x203c0fa8583019e 0x238440742cd82be)) (q (w 0x18dc63388508633 0x203c32483190c66 0x160c06786c30a36 0xf0c0af880f03ea) (w 0x129446940cf859a 0xa7403b415f8a32 0x1df4098815c83eb 0x25fc54080691d06)))))))) (q (q (q (q (q (q (q (w 0x57607b84bf0246 0x1c6214ec9ef00ed 0x13fc74142cd8846 0x203461b84390866) (w 0xd5e3158db08633 0x12621f3c38b16c5 0x15e42374439894a 0x4d4068877c8a0b)) (q (w 0x3a0c317863100d2 0x3dc1b689eb0246 0x1a625f8e01027a 0x1a1429e890506b1) (w 0x12946618b291d06 0x3374329880108a2 0x3463ff880f0a6e 0x61c741850700d1))) (q (q (w 0x4f625f80f712fe 0x287c456830f02b9 0x61c09e83cd07ce 0xc7426e413d897e) (w 0x312452785ed0a42 0x20343348bb9100e 0xeb43bb415d819e 0x34dc3be806f18fe)) (q (w 0x1e844038b2712ba 0x57450f8cc5183e 0x4f43df867b064a 0x2cc04a877682bb) (w 0x2041fa8abd0daa 0x34dc3be806f0202 0x1e844038b2712ba 0x129450f8cc5183e)))) (q (q (q (w 0xc9409e87bf02ba 0x1540ee846c8167 0x200a02ac667072a 0x37ca09ec0b30676) (w 0x23cc3db844d0a5e 0x17ac4028c3715f6 0xacc1ca8055032a 0x20243fd831d0526)) (q (w 0x2cc33d868d08be 0x33c406813d0cce 0x4f66f9844c80ab 0x12dc3ed83010ab9) (w 0x2014287815d89fe 0x14bc29687b7027a 0x312452785ed0a42 0x1fec0a28055100e))) (q (q (w 0x203422f83251012 0x2cc401867b019e 0x1df40af881a80ab 0x20042288ac70fca) (w 0x2cc40184b700aa 0x1df44fd81bc80ab 0x264c01685e30a16 0x32842b683b90b12)) (q (w 0x312418c865706e6 0x2ce25b880d186e 0x203422f805501a1 0x129466540d1819e) (w 0x203402a85371002 0x3441e5845f019e 0x2004252880f0ca6 0x33c40680550a6e))))) (q (q (q (q (w 0x154407851b08be 0x128422c877c80ab 0x1e8406f87a881a3 0x12cc02d806f0f7e) (w 0xddc5f988030766 0x33403b80d1093e 0x10441e183cd036e 0x292c2b685fd0836)) (q (w 0x30dc62483910cca 0x33c40680550ffe 0x319406f8076827b 0x1e840b38cc5023e) (w 0x1543ff805b00de 0x18745b082ea80df 0x391c235869d0432 0x2e3439e807701be))) (q (q (w 0x269c3c9880f0e72 0xdc1bb8b1d100a 0x1efc03783b306c2 0x3444018bf30966) (w 0x127c2f5841b0822 0x6dc1e183cd07f2 0x20243fd8ae30b4e 0x1543ff813d064a)) (q (w 0x1b5201bc3910cd2 0x14f47418abd1506 0x1e840bf80810a7e 0x23ec290806f198a) (w 0xafa037c6410f7e 0x1bc40184ab09c2 0xdc32081970722 0x53c13b8b5c80df)))) (q (q (q (w 0x3a0c52d80850116 0x70429f813117fa 0x5fc321863b052a 0x23ec2908cc50f42) (w 0x19a424e84ab1006 0x65c3df856d0722 0xbec498408b8c82 0x14f404540d180ee)) (q (w 0x18b4037877d01a2 0xe4401b864111f6 0x257c20d84da80df 0x23ec03781dd1a0a) (w 0xe4401b86430c82 0x18842ba89f2806f 0x15f2037c0df0c46 0x1ffa045c5d11596))) (q (q (w 0x57e23180d180aa 0x181406884610a99 0x1dc150815f0af6 0x189c2518b8f1006) (w 0x1af45ab82cb101e 0xa7c0ce86831c62 0x139c6e68e310502 0x17d42f986050a9a)) (q (w 0x20342db87fb0d72 0x1acc46f415f819e 0x1df20c3c6830d02 0xf40a581310112) (w 0x24b439283f90dbe 0x5340c3861716da 0x68c06980d902a2 0x1fec14f82a10af2)))))) (q (q (q (q (q (w 0x187c2e885cf1012 0x57c18186830d02 0x58c2a684e5101e 0x33c40685b70aa2) (w 0x17d45b686168113 0xc9440480890336 0x16dc0af86830ba2 0x1efa044c0cf101a)) (q (w 0xa8406980df1302 0x2c0c3d0874105d6 0x1a043418089085e 0x20243fd815f0c3e) (w 0x117c2c185d1064a 0x171c4014089901e 0x3442e5880f0112 0x5d40b040898b9a))) (q (q (w 0x267c1fb8e8281a3 0x13bc3db80f281b3 0xf5c2178d608263 0x267c06c8e830f42) (w 0xe2c3ff8131101e 0x287c30d862100aa 0x20142cd85250a56 0x201c3fa85ed0e26)) (q (w 0xb5a06cc37f0ff6 0x33c40680550722 0x37c41540d981b2 0x2c0c2178cf6829b) (w 0x30dc4e0893282bf 0x201c074880c830f 0x3360668076832b 0x3a4406860f030d)))) (q (q (q (w 0x11542f2418782d2 0x16243be8c5b07e2 0xdcc43089930f2e 0x3aba0d1c65b0ada) (w 0x134408f8b73004a 0x285c3b380050db2 0x3a4c60a40058b9a 0x67403b85cb05ca)) (q (w 0x195c65081a30b12 0x14402856d06e6 0x1e840c380070ffe 0x5a4214842f084a) (w 0x108c34688090ff6 0x16074880d0b2a 0x201432b856d1981 0xe1a0c3c5cb0b9a))) (q (q (w 0x22a403b41a387f2 0x40e0818076836f 0x28f20dec7f905ca 0x33c27789e10cc2) (w 0x70640787ff0962 0xb9450e81711255 0x1fe4367867100ee 0x203c2778543019e)) (q (w 0x7043df84b10ffe 0xdb428c828c8383 0x12f44bf41c18382 0x1c6213bc10303bb) (w 0x1b6402f87a1157a 0x5cc494428d8ff6 0x108c05087a1010a 0x9741468dfd0aa2))))) (q (q (q (q (w 0xf1c1eb88090ff6 0xcdc02d8109007a 0x33c3fc82e502d2 0x3bc3be8119023e) (w 0x5a40ee80d30202 0x772050c0cf0ff2 0x200405087bf01ee 0x2860e0880f04ee)) (q (w 0x7760888a9d1451 0x7743df884d13c1 0x1ffc40784ef019e 0xfcc40041dd8142) (w 0xa3607a807684ef 0x1dc149c2e51439 0x34c13b40f581ea 0x70405087ff03ba))) (q (q (w 0x203c27780f48143 0x25b406980cf0ff2 0x2fbc29e8e8281eb 0x12641cc8c588383) (w 0x1dc67a8e830a7e 0x1efc050880f152e 0x198406787f901ea 0x19840e08ca883bb)) (q (w 0x7743ff80a108a2 0x77656d80768383 0xc4445c83411b0d 0x1ffc081884b1bba) (w 0x201c3fd880104ee 0x1fe40b480d301d2 0x20940e04277819e 0x3d43df8277090a)))) (q (q (q (w 0x3c5b140f5901e 0x19840e0ccf51d06 0x3a0a050c0a10962 0xb2e26c82778a7e) (w 0x193423e86370ce5 0x213403b42fb897a 0x1ffc27282fa8603 0xbee40780f509de)) (q (w 0x1e43df84c90245 0x1efc0b587a102c6 0x3d406787f902d2 0x1e450f854e80f3) (w 0x201203cc0a105f6 0x201c3318d17184a 0x17d45b4861681eb 0xa045ab88fc85f7))) (q (q (w 0xd0633d8a3305c2 0x21aa1accc4d0669 0x2ad21b6c8a30012 0x1d3437a43998b6a) (w 0x12141cc88c1075b 0xf1e0f588528773 0x219c1e6c5910811 0xc3c1898939078e)) (q (w 0x22dc63743c78b6a 0x2b140ce81a90a22 0xbd42ff886713b2 0x1ec0c08a4d1322) (w 0x21a42e187ab087e 0x121400484a30fda 0xdfc018868d173a 0x1a341b683c703ca))))))) (q (q (q (q (q (q (w 0x2a646d78e490a42 0x1fb401888690b6a 0x2429488c30946 0x1c0c08d42f5890a) (w 0x2684069886717fe 0x1ec0c08a4d11d2 0x19e43d58515087e 0x22ec2e184890c3e)) (q (w 0xc434684f703ca 0x36bc724852d0012 0x230c2da85ed160a 0xf321e3c4850a52) (w 0x2ae21e6c5b50bda 0xf7455c43f58436 0x365c193832906b2 0x167431180bd11fa))) (q (q (w 0xf1c18983cd012e 0x14b417a8e4900ee 0x16d41dc8daf0a5e 0x1a3427b836d0bda) (w 0xc408883ad10d2 0x36bc6eb40978012 0x23f2088c5b314ba 0xbd66d78dd71bce)) (q (w 0x16d417a83271571 0xc4c1888111107e 0xc9c472411190d6 0x365c6e683dd05ea) (w 0xc442da8afb0a5e 0x4442da8ab50626 0x1d9a088c86b107e 0xe0c36c8afb0bae)))) (q (q (q (w 0x44c246848f0802 0xa94312828301b6 0x20fc3c2821b053e 0xbd616c82e310d6) (w 0x175c6ed816d0781 0xb644728afb05ea 0x23d419b88691532 0xb8c14a886b107e)) (q (w 0x2742a1886304ca 0x1ffa04ec5150f6a 0x150c471841d012e 0x1614160409790c6) (w 0x20b4255809682db 0x25e360886f0d8a 0x3b04474808302d9 0x5b628a81810646))) (q (q (w 0x10da04bc0970ac1 0xb0419e42f5887a 0x1e8c1178014867b 0x23c21f822102da) (w 0x60403b8309067a 0x60404b416d8a2a 0x2ad204bc43f0a2a 0x130c1fb886f06ca)) (q (w 0x5443188f510d2 0x148429d85350a72 0x150c0b68295012e 0x2a640888944812f) (w 0xa543e486f510d2 0x5b622e8ad68223 0xa5a04ec09d0221 0x5b404e80770582))))) (q (q (q (q (w 0x5404285210b0a 0x218c0c0851503f2 0x21bc362882d0a72 0x14d417a84750d82) (w 0x145404b8c85012e 0xc1403b40978302 0x4460d48076813b 0x1da0b6c2ab00ed)) (q (w 0x6d403b4181855e 0x6d615980768353 0x1da14bc2ad00ed 0xac403b40fd81fa) (w 0xaa615480768557 0x1da156c8c500ed 0x3b403b40ff81fe 0x3e607c807681db))) (q (q (w 0x1da082c10500ed 0x195403b42af8c9e 0xace32d80768563 0x1da17ac65900ed) (w 0xa2403b41af835e 0x6c60d880768513 0x70a0ddc1bb00ed 0xc2403b41c3852a)) (q (w 0xc1e1838076860b 0x1da184c9d900ed 0xa544f0433d95b2 0xeb64d480768707) (w 0x1da1dcc9b300ed 0x2b7403b42f385e6 0xf363b58076878f 0x1da204c9f100ed)))) (q (q (q (w 0x2c4403b424f849e 0x117649a8076886f 0x1da230cb9d00ed 0x2e3403b44639776) (w 0x11d65b7807688db 0x1da246cb7500ed 0x2cac03b448f9292 0x128662c8076893b)) (q (w 0x1da26cc7c500ed 0x2aa403b44db98ca 0x144668f80768a17 0x1da28bcb9500ed) (w 0x2abc03b45359232 0xa6614c80768abf 0x1da2b0cee500ed 0x1c7c03b45759de6))) (q (q (w 0x168e75e80768b0b 0x1da2d3c8c700ed 0x24c403b45c7939e 0x161e2c380768bc7) (w 0x4522f2c9af00ed 0xa5437a4115852a 0xf161e280768bff 0x1da1afc35f00ed)) (q (w 0xa5409f460f8e96 0xb061608076827f 0xd2265c4cb00ed 0x11c403b4035852a) (w 0x11c651e8076852b 0x1da1fdc3fb00ed 0x21c03b462d9162 0xfbe1f78076810f)))))) (q (q (q (q (q (w 0x1da1b8c37100ed 0x7ac03b40f181e2 0x1de145807683d7 0xa2e1b3897517fd) (w 0x74235862513e5 0x304072401f803e 0x3a443440c1889e 0x296c06b40e590de)) (q (w 0x38643ca40d784e2 0x64e0c98a8103c6 0x16920abc54302ad 0x17346fb8d150dde) (w 0x21e40f1c5d90cf6 0x55c39a88631086 0x16dc0f142718b6e 0x38466482a483c7))) (q (q (w 0x64e473819286cf 0x113e52d8c411001 0x19dc1a1825d06b5 0x2fdc3db84d3061e) (w 0x21dc2da85ed183e 0x9c433d887503fe 0x150c06f88011882 0x218c0c1884310f2)) (q (w 0x9c622781570e6a 0x150c13881930f95 0x7242d188008327 0x297429088751576) (w 0x21dc2da85ed183e 0xc7415b855f038a 0x64c0c181570e6a 0x141c28c801482af)))) (q (q (q (w 0xb145b48e6e8327 0x81c6fb86131cae 0x19ec3db88f31202 0x9c60e9817a8393) (w 0x113e072803110ed 0x17660328a5310b9 0x24b22acc4330ab1 0x173468a8db716fa)) (q (w 0x18ee2558bd88c63 0x6341248251016d 0x326c2b2424985e6 0x158c255859914fe) (w 0x158e294886c84a3 0x340a1f6c2df07d9 0x31fc3fe45658342 0x84e10b82128b33))) (q (q (w 0x1d9a327c6c30d1d 0x36c08986d91b52 0x24dc251832e8cab 0x172443f4659890a) (w 0xcba32dc8711116 0xcbe251882d0b92 0x21cc338c50110c9 0x14dc197c65b065e)) (q (w 0x298c32182708d0b 0x1e44366889d0cce 0x184c30b8ddb07ba 0x196427b868515f6) (w 0x7fc56a4271865e 0x1964138880f062e 0xc401741ff865e 0x19a4057878e805f))))) (q (q (q (q (w 0x1cd4445883d0a72 0x128c401403188be 0x1a6c1398d7a815f 0x128c4398acf0cd2) (w 0x7fc018802f015e 0x341445781de815f 0x1de442483910c8a 0x322c24c849b06ba)) (q (w 0x12ac666849f1bd6 0x1fb441885390cd2 0x7fc22f8031015e 0xc4c11c823f048a) (w 0xc6187823503e6 0x12ac24b864111d5 0x19942ca84850722 0x18e40c040af8a72))) (q (q (w 0x2c4c5a241818c52 0x24b20ffc2050f72 0x6c42c64205974e 0x21f4263880084e3) (w 0xaf460a8288865f 0x17b433d8a5d038a 0x13bc61a44c78b9a 0x11c4005886310fe)) (q (w 0x3474511898910ea 0x20bc197887312a6 0x1552005c87d0cc6 0x3a443b884310f2) (w 0x21d443e832f10e6 0xcbe4a9887d1512 0x21f4197864f10fd 0x198c43e400b8016)))) (q (q (q (w 0x3502005c8010016 0x13bc14982e512d6 0x155607b8a18865f 0x163620583a10d3d) (w 0xed41f4840d0bf5 0x12fc1b986570b12 0x102c1d084530c82 0x230a205c5550b1a)) (q (w 0x260c3ec440d8a1a 0x1f2c0b387ac8aab 0x17ea2c6c5550012 0x11fa229c45508a6) (w 0xfdc36544558666 0x143c34481f9002a 0x22243dc84b709fe 0x1f5c41d816902ca))) (q (q (w 0x305a0fcc1630816 0xdcc32b87e50cda 0x222427f8559096e 0x17ee0778cd887ef) (w 0x179c20a85d90761 0xec621a809516ce 0x11e41e5822108a5 0x195c2fd83b10326)) (q (w 0x1ee40fc816306e6 0x102c3eb83f702ce 0x4d446781588763 0x884032801503fe) (w 0x1ee40fc8163011e 0x102c3eb83f702ce 0x4ac409821e826b 0x4d421a81f683ff))))))))) (q (q (q (q (q (q (q (q (w 0x7e40b181ff00ca 0x1f5c1fb81670f72 0x2b456641358816 0xbbc09984150292) (w 0x2545b38b010bce 0x4d40c98473086a 0x59c3dc81f902c6 0xec420587d707ee)) (q (w 0x179c20a8acc815b 0x10d40fc8163016e 0x2b41188193012a 0x1f5c1fb81670f72) (w 0x1b241a440b78816 0x2d450d8147119e 0x10d404a80b701ae 0x3bc11881930a36))) (q (q (w 0x150c0b387b9015a 0x1f5c0b181f907ee 0x3459840ad8816 0x1d440640118022) (w 0x2d44ae885c816b 0x15c42e40118022 0x3c40f7810508e6 0x17a467382250556)) (q (w 0x64442e405787e2 0xaac078810508e6 0x190c02b86a31c26 0x195c0d882711316) (w 0x15e406801106e6 0x369c40681b11315 0x15e02b83730206 0x129405ac38b0769)))) (q (q (q (w 0x2b41b98ddd10fa 0x64c27283f70022 0x4041bd880c816f 0xb0c1ca82310256) (w 0xdcc32b856d1326 0x122a06bc0b70022 0x149c2f78381148e 0x40449d812a81df)) (q (w 0x229c477883b0462 0x369c069880d00ae 0x6744c580b706e6 0xfa41cf8acc81e3) (w 0xc740fe89950786 0xf5400883730cae 0x35e40680d7016e 0x34c11887e310b9))) (q (q (w 0x35c41d82e5054a 0x203405b88a700ae 0x389c4e040b781e2 0xa9406d86df0662) (w 0xf449d883b05ca 0x203444f885b016e 0x3c420587d7059e 0x2de0568057114e)) (q (w 0x6e19c801b083d 0x24ec06bc6d11309 0x21741fb85431ade 0x6405b851b0462) (w 0x146c1ea4019901a 0x129405a8e1281e3 0x2dc008837307aa 0x14a42f68a6a816b))))) (q (q (q (q (w 0x5404c89a0826b 0x177c1aa817502c2 0x37843f48679061e 0xc0c29485ed149e) (w 0x226c1fb86570a36 0x1f5c05b8057022a 0x26605a887d0816 0x2dc08a81351135)) (q (w 0x15c1fb80b510fa 0x133a0a4c40b0fae 0x20ec0a4810b0212 0x2b444f885b0132) (w 0x15c05a887d0032 0x20ea04cc40b0fae 0x1b7c056889f05da 0xce442d801906f2))) (q (q (w 0x2dc02b81151136 0x2d443e80990a42 0x1102056c40b0fae 0xecc406840f0066) (w 0xc541bf8235159e 0x1874341830f0916 0x15042f68a4f1bc2 0xc94290887d0a86)) (q (w 0xde436c8747015a 0x4442d83730672 0x45444d83f70032 0x102c3eb80b700ae) (w 0x26429080b510fa 0x6602a87f88023 0x722019c02f0a6d 0x2bec2978c4916d6)))) (q (q (q (w 0xcc3fd880911e6 0x17b418883130b2a 0x1a5a02bc03317ee 0xdcc402409982ee) (w 0x11ec0ce83611d5e 0xb6c0de82b308ea 0x1efc0b287051382 0x262056c7f90066)) (q (w 0x24335850f00aa 0x14a04cc5c91002 0x2cc61b831906e6 0x172440080090cd6) (w 0x11f44f282b280a7 0x24bc2298361100a 0x1fe42c987df08f6 0x307c40340b380aa))) (q (q (w 0x156c0c38521016b 0x2433586cb040e 0x14c05981bd0b26 0x200401980550132) (w 0x3dc05641158b92 0x45421f87a111f2 0x164c02a87f90166 0x200401980530132)) (q (w 0x195c40240538b92 0x14e25b80528133 0x36f45cc84e915e9 0x20240a180550ff2) (w 0x14a419985af0ff6 0xcc33d80531006 0x1544002880680ab 0xcc294816900ae)))))) (q (q (q (q (q (w 0x154248810b0032 0x1602988030a52 0x26dc0fa81711a41 0x3f41af82db06e2) (w 0x143df82890066 0x1b9418f880480ab 0x143df880917a2 0x26dc27484e50666)) (q (w 0x16bc02a867b05ca 0x1fec01980531006 0x15c1fc806880af 0x6417289b709ca) (w 0xcc2428171143e 0x3dc02a80531006 0x812002c0050f7e 0x13c427482171756))) (q (q (w 0x30540b48419066e 0xce33d82e5136e 0x1fec02988030032 0x14f413b40559012) (w 0x11f45d6809880af 0xa8427280250182 0x19fc1408e3d0d32 0x19ec228845f05c2)) (q (w 0x3dc00288010952 0x201a012c0550f7e 0x14844798a67032e 0x1fec10385db1bd2) (w 0x201427484f1004a 0x1144272847d0cae 0x12a4029880301ee 0x1440080550f7e)))) (q (q (q (w 0x661728018804b 0x6434c4025804a 0x127200cc67b004a 0x9600288010a32) (w 0x9402b800f0871 0x9600c80051002 0x200401285070939 0x203a00cc019000a)) (q (w 0x36ca012c0190a36 0x2ca463a8057120a 0x194c2528b2d004a 0x20042288019101e) (w 0x121c24b4005800a 0x2fbc4aa8057002a 0x19842538451165a 0x200a00cc005101a))) (q (q (w 0x203400c80a10b92 0x14e44014019800a 0x14e2978a4e804b 0x1fe44e083c911f1) (w 0x1440684b9019e 0xf243d040558a1e 0x1fe4238805502ca 0x203425c850f019e)) (q (w 0x15633187bf000a 0x15400284c11019 0x156a02ac005101a 0x1b0428682c90ab2) (w 0x203425c805504ce 0x20c4944055800a 0x1940b98abd02b6 0x1fe41aa8ed90f42))))) (q (q (q (q (w 0x12f41e58a1f019e 0x200c03c851b0032 0x14406864d00aa 0x11c428d803480ab) (w 0x203425e83730cc6 0x39243574035800a 0x17b434885630d7e 0x146c1e5803d0b62)) (q (w 0x33c3fc864d1012 0x3a440380191002 0x201425e80550a42 0x161c002880d006a) (w 0x12f43608ce28033 0x15642868005101a 0x6440186c10416 0x14406864d006a))) (q (q (w 0xd607480b48033 0x6440780550a42 0xe1a002c005101a 0x18446ca842910f6) (w 0x39fa00cc5b50bda 0x128c40180190b96 0x293c3898679009a 0x33c40685b510da)) (q (w 0xa2200cc7fb1012 0x1346828dd7017a 0x71411f861f061e 0x2e6452786bf0e26) (w 0x17b440485b510da 0x203441288b4809b 0xc3c527861b009a 0x15640085ed0d7e)))) (q (q (q (w 0x99414f821b0c25 0xb743a1405785c6 0x1343f0880c80cb 0x200432880190ff2) (w 0x1ffc60f802f101e 0x12cc0e04019800a 0x2661898e0e80d3 0x28604080ff02a1)) (q (w 0x2b600286fb0ffd 0x2ce00280370b05 0x203c52585eb11e5 0x180c35c40b58166) (w 0x1cc40184ef136a 0x19ec05a880105ae 0x3a440680b3101e 0x3682059c0050ffe))) (q (q (w 0x2b4197841301c6 0xbc22280731006 0x1ffc074880d1002 0x1b4205ac7f9000a) (w 0x292c129898501d2 0x201c05980b50cfa 0xdbc40d40bd8032 0xafc32f83af0efa)) (q (w 0x15b427084ab0ab2 0x1102060c3910cca 0x2af4208802d103a 0x38e1bb8bf3076a) (w 0x1df43cf83e50cbd 0x19942b68a5701c6 0x38e06083911496 0x1efc05680bd101d))))))) (q (q (q (q (q (q (w 0x200c3fc80e30966 0x201c05980b50182 0x2d41c881370032 0x6600c88070166) (w 0x35a056c391026d 0xdc3fc40b5864a 0x292c12980e9016a 0x33205ac0c10cfa)) (q (w 0x203c27780370706 0x38c25987bf016a 0x1ffc0608803015a 0x4b440b4037800a) (w 0x17b439140ad81be 0xbec1208854816b 0x52c3ea40bd8bda 0x5dc3fc80c1933a))) (q (q (w 0xfe47288269199a 0x148425583c90f42 0x133440186770032 0x1fec40484ef09e6) (w 0x143ff84850032 0xdf462f87be81af 0x22643fc86211042 0xc3c00287ff0626)) (q (w 0x148433484dc81c7 0x2f7440184ab061e 0x2fdc16280e30e4a 0x1fec40485ed0f6e) (w 0x19ec34c821d0a42 0x201c00c80d7136a 0x3c47d40d7806e 0x125c1bf80b481fb)))) (q (q (q (w 0x1e04319863d0956 0x215205ac3250d5a 0x1aec0f2875b1812 0xc9c1fe81158e3a) (w 0x2ae43088c6905b2 0x202472480b50b96 0xb6c33584850a42 0x2f2408a40b58bda)) (q (w 0x2da411b8854822b 0x454162819a825b 0x184410a83fd025a 0x17b424288091572) (w 0x13b4071819a826f 0xb14292852b0f22 0x19e436286bb1006 0x172c10e86ad0d56))) (q (q (w 0x17b405a87f9026e 0x15bc3fd880905b6 0x143ff80190a42 0x203c3288037100e) (w 0x1fbc1f040b581ae 0x1c7439385dd0eb6 0xdf46cf87be81c7 0x4de00287ff1042)) (q (w 0x200c0a2c145147d 0x18441358423085e 0x1c74071872b1572 0x14843fd87f9026e) (w 0x1ffc2f68115061e 0x5264048485000a 0x12ac401842917b9 0x38c33484dd0c22))))) (q (q (q (q (w 0xc3c0a48e49114a 0x14843fd8809022a 0x17b400287ff090a 0x1fe4187813681c7) (w 0x186c2ee88f90d76 0x200c2cd86110f6a 0x14ac20083fd1ca2 0x17b429080e30776)) (q (w 0xff47348e5081c7 0x119c07d8468822b 0x2f7c46587530c42 0x51207dc5ed0a8a) (w 0x3ec4018a3f0842 0x175c10b88e50846 0x45424287fb1012 0x52600287ff0bda))) (q (q (w 0x514401842901f5 0x52430882d90846 0x12143fd8809022a 0x4562f680050ffe) (w 0x3ec26a80310d75 0xff455c83dd0f22 0x45407180bd025a 0x12143fd88090bda)) (q (w 0x15bc05a80050ffe 0x35c01b88070032 0x126a01bc0371892 0x209400c85210c82) (w 0xdc4068661090a 0x64290849a816b 0x20343308485104a 0xb42df40d7806e)))) (q (q (q (w 0xddc32589b1069e 0x3c0168d9a81c7 0xddc36d80e30b1e 0x116422b8c4306ba) (w 0x192c41280b501ae 0x642908037101a 0x14a44014037890a 0xdc400801900e6)) (q (w 0x3d205ac0050ffe 0x130c1e487a104d2 0x35e06787f901d2 0x200c3ff802f0a42) (w 0x160c05a880d00f2 0x6401b8801000a 0xf6406e89968033 0xaaa01bc46708d2))) (q (q (w 0x1df40dd803b028e 0x37c4ad82f50512 0x6400287ff01a6 0x11bc1ec882a8077) (w 0xe4c1d4803a816b 0x19a447d849b0746 0x14ac01b8443016a 0x2c7c2a788010a42)) (q (w 0x15bc4048dbd0aa6 0x1ffc0b4801909ca 0xa341d64037800a 0x203c4db82e505ea) (w 0x12cc33481c10a3a 0x29ba01dc01909ca 0xb5c0178d870c12 0x3474406803b1002)))))) (q (q (q (q (q (w 0x6427280050ffe 0xfba01bc0370f7e 0x1e840bf80b10942 0x1fe400c84e5187e) (w 0x1d64506403b806e 0x201c38585ed1c7e 0x18841b08cdb034e 0x67410c80290c3a)) (q (w 0x205c234846f03b6 0x13942b7803b01be 0x4f400287ff0032 0x194401b87f91002) (w 0x18746c0876e8077 0xf9c28440b58bda 0x6401d87bf0966 0x1884098403b9002))) (q (q (w 0x307c71f88cb0a4a 0x174c52588070bda 0x147c33d89b50bfa 0x200409e803b101e) (w 0x13942b787fb1012 0xdc3fc85430032 0x204201dc0050ffe 0x203401d85290166)) (q (w 0x1ffc01b87f9019e 0xd44064037800a 0xbc01b880300e6 0x3ca01ac0050ffe) (w 0x15bc0178445041a 0xbc33d801909ca 0x1ffc01a852f0a5a 0x140c7414035800a)))) (q (q (q (w 0xdc40180190a26 0x200c01a8801093e 0x10cc1f54019806e 0x144c2818e83001e) (w 0xd62598019000a 0x48c4b783a7147d 0xd40c484b318aa 0x17c44074035999a)) (q (w 0x65c1d0894c806f 0x19941c8856b00d2 0x22414a403b8966 0x14ac6ca804d0ff2) (w 0x17b43fa87931196 0x15a424287fb1012 0xec37e8807100a 0x203401a88030032))) (q (q (w 0x29546138bf0806b 0x19842598019000a 0x6418688048077 0x201c2598a810076) (w 0xd60b8803501d2 0x394412282c51b99 0x2f1c19b86190c2e 0x1b9a01dc1690aa2)) (q (w 0x23e413487190176 0x139c0af803b04ba 0x88c08f87f70082 0x202406f806f1a46) (w 0x1ffc00c88050ff6 0x1cda01dc169000a 0x1ba42a88611080e 0x1344273806102be))))) (q (q (q (q (w 0x46408f87f70082 0x3c126404d9692 0x14742848ac30596 0xac45f0871908ea) (w 0x2af40b98437060a 0x1343d080d301be 0x6461b8805141e 0xc942a1866b0da2)) (q (w 0x1ffc4cf80350f7e 0x1a640487fb000a 0x147431e82cb01f9 0xc1415886ab0d4e) (w 0xc942a1866b0da2 0x9fc16a40b3933e 0x2d243fd88090076 0x2ca01dc0050ffe))) (q (q (w 0x30dc01d80690b96 0xdc01a87bf0032 0x6440280050ffe 0x1fec4048184806f) (w 0x16c42b480050ffe 0x201c2f68019100a 0x121401b880d01d2 0x184c0448820806f)) (q (w 0x1094341892d16da 0x1fec40485510d72 0x20140458b49163e 0xee00287ff0032) (w 0x1e8455e81410e31 0x4da034c25d04c2 0x2ce5e4830f058a 0x1ffc404814d1041)))) (q (q (q (w 0x267c03440bb800a 0x13bc2a2880f0c2e 0x14ac059892d0176 0x2024045803b0a42) (w 0x36400c88050ff6 0x1fe409e8b49163e 0x1efc00287ff006e 0x2be4313403b806a)) (q (w 0x88c08f82810082 0x202441080df1a46 0x143ff8019100a 0x142405584948117) (w 0x1e8456282cd01a2 0x203c61d8619086e 0x9f410981a1119e 0x24b412a8dcd0422))) (q (q (w 0x36429086b10116 0x17d42f58019100a 0x2d24404803b0be6 0x1fe409e8b1f0ff6) (w 0x1efc00287ff006e 0x1194026408b806a 0x153c2a886050af6 0x202401d808b138e)) (q (w 0x4f400c88050ff6 0xd43df80050ffe 0x118a01dc0370ff2 0x186c03786bd061e) (w 0x201401a87bf0076 0x136c00287ff0032 0x64402803b00de 0xd43df80050ffe)))))))) (q (q (q (q (q (q (w 0x9aa01bc0370ff2 0x185c30880690ba2 0x14845ee85490e5a 0x3640b387fb1012) (w 0x2fec407899f0f26 0x20140b487f9027a 0xd43df80370032 0x22421b87188077)) (q (w 0x2af430b861104ba 0x20145fd880f133e 0x186c0b387a10032 0x1fe409e803b0d72) (w 0xd43df803702d2 0x34c06f846c809b 0xec026854b1192 0x644028bfb101e))) (q (q (w 0x5a43fc80050ffe 0xee01a87bf006e 0xb34580868700ed 0x38c419f404d886e) (w 0x13406f881703b6 0x152c30289b5101e 0x1ffc0b387a11012 0xdc0b487f9000a)) (q (w 0xec2fa80350f7e 0x18640d0826a809b 0x201403780890afa 0x1fe400287ff0032) (w 0x10dc050877c80d3 0x203c397830300d2 0x153427284ef1702 0x2c43fd8809009a)))) (q (q (q (w 0x4f40b181670f42 0x5a43fc80050ffe 0x17cc01a87bf006e 0x1c62026c03b0bea) (w 0x5440a784950196 0x142455e8e83010a 0x28b44078303133e 0x14843588547158a)) (q (w 0x36401d85eb009a 0x59c3fc87a1027a 0x201401b816302d2 0xde01a87bf0032) (w 0x139428a844d101d 0x51201dc019100a 0x17b440384e10ab2 0x1b1440785cd0392))) (q (q (w 0x63c09e803b0a66 0x20143fd8809064a 0x13601b88030032 0x17cc4068c370391) (w 0x2e6c403876301d2 0x17343fd8809183e 0x652034c019100a 0x644028c370b62)) (q (w 0x1a41ad867680ef 0x13cc01283c911f2 0x11344e18d15139a 0x143ff87fb1012) (w 0xdc40184ab090a 0x173403b804d0ff2 0x203c33d8019100a 0x9601b88030076))))) (q (q (q (q (w 0x23e4211816506b1 0x14841e4855d0f42 0x156451f403b82ee 0x15440384e100d3) (w 0x9428a81770076 0x12ac02687f900ee 0xd43df80371006 0x37dc3184025890a)) (q (w 0x19ec4e189cd18d2 0x38414540358b9a 0x1a5427280d6806f 0x1cc40685210cf6) (w 0xbc00c88050b9a 0x143ff80251002 0xec60f802e8077 0x1cc40680e9100e))) (q (q (w 0x9440080050ffe 0x203461b82d68077 0x160c01d880300f2 0x160028019004a) (w 0x368c0a7401984da 0x178c14e885c804b 0x6d46b7862905e6 0x2fda01dc9390512)) (q (w 0x14bc3b189c3114a 0x19ec55a87b70a5a 0x15d43df404d8bda 0x1e64191893880ab) (w 0x1429a895d091e 0x14bc20240778512 0x4ba03cc3ff0bee 0x24243e685a305b6)))) (q (q (q (w 0x1f2400380730f7e 0x1f6433d805500ee 0x15400482d080ab 0x215445d4055890a) (w 0x6b400240778bda 0x137c3d387be8113 0x13c43e6408b92ae 0x395c3e481b7125a)) (q (w 0x173401a844d139a 0x33473c87cb0f9e 0x17d405f87d100aa 0x22b448084070bda) (w 0xc3c3e981530116 0xe6a01ac31d0f86 0x22e2ce859b04be 0x12050c5a30009))) (q (q (w 0x13bc4f140ab83a6 0x44476081dc8163 0x2ce1828005067a 0x32ac16e8dd715c9) (w 0x2ec1898e768177 0x16c42b485ed05ba 0xc03040bb8082 0x2ec38280cb821e)) (q (w 0x10417686ed0dc2 0x5a43488d23023e 0x1aa448140bb81be 0x153c21a80950a42) (w 0x72c5a184e50a12 0x5cc03d8663121e 0x6b413a81f0812b 0x3347608094819b)))))) (q (q (q (w 0x2d2413f409580f6 0x2543d6842f0aa2 0x23c405d887502d2 0x71c43986491246) (w 0x140598de5105e 0x21dc335800b0f96 0x25643c884301d2 0x12059ce070009)) (q (w 0x7c400240bb835e 0x33e0888004819b 0x12033c0670009 0x6c400240d183aa) (w 0x3660f3800481af 0x224a070cd8d0009 0xa6400240e38022 0x38614680e081e7))) (q (q (w 0x1207ac94f0009 0x297c00240fb8402 0x4460f6800481fb 0x241a08ac2c51791) (w 0x121c00741238a7e 0x3e1c984511986 0x11da097c0310509 0x3a443b413187ba)) (w 0xae40e582f2826f 0x12dc336413d8512 0x1ee403987aa8283 0x1458f5a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,168),(3,66527433515093),(4,139102516093015),(5,117658012811350),(7,9335052419175995318471),(8,136354811519096),(9,119860593524871),(10,14631420108),(11,657604719426961424),(12,12953460911),(13,170158797820741759823713488267110470828050),(15,3136185197056112009221),(16,1315106069726666765),(18,8744783632612264771738),(19,262470492258846274375257702421),(21,7674638256168252850309),(23,8322211925),(24,558512880690389039),(25,37782843009586240235675673),(26,860271100101074968),(27,55531041890309),(28,547233879785268486219259510917),(29,1116997172534902836),(38,37782843041131780068884545),(41,67077122220111),(42,684613669652693016),(43,4058752106315032969261),(50,35738087759892),(51,10268778631),(52,1013430877068910752),(55,454917993894682649),(57,123703179010133),(59,57181517365286),(60,563006584109260870),(63,663550369790256805917331881988),(67,1026926826033586228),(68,15369347237),(69,2231327531125884027900520468717612),(70,5476443726140886613743508215889926),(72,32040223829836485148057604),(74,139104932773974),(75,1139534415011127380),(76,6308765743),(77,67102983902949884982067334),(78,12684992564),(80,15369470004),(81,127005539745855),(82,14499438108649850052614),(84,12819341489),(85,1892519),(86,4612176957519572533273),(87,1040455223410688064),(88,563009333559468052),(89,15973802213),(90,9076770979989091573843),(91,1135043460908884088),(93,11074052148),(94,57181517512751),(95,68723839320117),(96,68010268680582400281149574),(98,1819522976048488501),(100,139103657795686),(101,84030084731409859696730118),(102,11812503688),(103,11611185204),(104,15503515783),(107,15369281588),(108,96768164659336),(112,1253428),(113,136353737015396),(114,116556286443604),(116,2040039),(117,8265100695865148883040),(118,10000425012),(119,468430992605634639),(120,139103590605013),(121,135252883775540),(122,2097345),(124,84122639835188),(125,16711950360),(126,16711688345),(127,10000310324),(129,14295408692),(130,117107988668468),(131,8302034752147771941024),(134,122057469034656),(136,11141415048),(138,7382474811),(145,1008928926507565152),(149,9798992004),(150,495453140528013359),(151,558513432124194863),(152,2495006284217796097584514317533250),(154,56631359102998),(155,136903559790678),(156,1026926276277772352),(158,1107989974622740532),(159,864759856120029237),(160,134155519828115),(161,8389255239),(162,9150598488138068394000),(165,113263389139078),(169,548888),(170,436884902009765913),(171,8301998720050741059670),(173,14899576977),(174,8449622217735689380000),(182,1098981675118133300),(189,1108012517094178982),(190,1139536064412590180),(192,135800693096500),(204,218259904036963),(205,37480611406061045989883948),(209,1468287283748200454),(210,1315079681447600132),(211,1315106069726666756),(212,11610923060),(218,16510337076),(220,8486529217774857560160),(223,1026918033095172228),(225,1026915284114505781),(228,4612181473767140950082),(230,876630),(231,14429765779),(235,12752117895),(236,127006546477222),(237,414377898989232148),(238,16711663668),(240,136905708208321),(241,37783396452460090964328501),(245,954845043612090420),(259,8389492796),(260,1135045110847455431),(263,12483674284),(272,112710680453255),(273,31435797993665150559920133),(275,1139536064413335652),(277,138555176222816),(278,1026938370905677910),(279,123709756153998),(280,125908847075475),(288,57179973738535),(292,68009752050129702776537140),(293,134702926627003),(295,16510214196),(296,9445849982156366151800),(300,16040706191),(301,1071953480082833553),(305,292766964148019217),(307,138555177050236),(317,66527366520870),(319,262472608284849956900842151968),(322,8187789359),(323,14352044306644888666156),(324,1466420),(326,10268876852),(329,563000535318700052),(331,1098981675118002228),(333,31435797993673398306627605),(339,1107991623152009382),(340,103365100077108),(342,846764700742025268),(343,16712114228),(344,16980549684),(345,16443416628),(347,1556646),(351,1013429777422925957),(352,10000318516),(355,88255274419400942188396548),(359,29139474259987),(360,1139528367697231896),(361,1108009218089877719),(374,1819512527936462880),(376,74357461319966529617059902),(377,12685000756),(379,16980091054),(380,139101174472756),(381,67077189271599),(382,68727664648261),(383,846779545021481100),(384,16711319604),(387,139100905906228),(388,134153036398644),(395,1135033558257049705),(409,563017030140936269),(412,463922444504342535),(413,15101239429),(414,136901815468084),(416,4611983288441944350726),(418,3910998008641085620268),(419,139103590695117),(421,869298092913451057),(422,9445746381766710321253),(425,472934592233037911),(426,139103120875733),(427,1130524467044843668),(428,3837350653281014513696),(434,126459139006569),(435,46733271146501),(436,1459212463857246212),(437,1459221259950268420),(438,558512881428783188),(440,14161182772),(444,51682885181459),(450,1468229559387799623),(451,1468220762757849094),(452,1468229558850871302),(455,972891882613964935),(459,5704802357),(460,8121016414),(461,3911029531088892821543),(462,66498041373285356730941576),(466,9335178527112722612397),(469,9150598488138068787264),(476,16979632180),(478,1567320846489067604),(480,15053020595190753755202),(482,123705326895156),(483,17181909044),(484,1013431976714764433),(485,1098999269854716038),(486,1153060604707446836),(487,16711950529),(488,7895967656007152246870),(489,56631627620439),(493,2190757759855823119718147621781548),(502,15089999660526313381934),(505,53332153114644),(506,544992182982254629),(509,138546787024920),(511,8389271631),(513,6912958551),(516,1098976177224319028),(518,9335047914476721348704),(523,1139547059529613432),(524,67074571862063),(526,8301998720047989596184),(533,3837386693622905561120),(539,14429610036),(548,50583239294995),(550,8389435484),(551,9335088446873300566118),(553,117112150016204),(554,309521885637935053062493716541),(557,436884899660726280),(558,9445872512250003554356),(560,134698496589876),(575,37782400256209871622914109),(577,9261364524272049627284),(582,134153036267572),(583,117109935161396),(585,869299193499730080),(588,122060287959238),(591,15101255887),(593,16980385985),(608,16711852185),(611,9076361091400038391873),(613,14429765684),(616,486445941138726917),(617,52232909922324),(620,15369347124),(623,1035911485299957784),(624,127008694296791),(625,8449622216635909316744),(635,558512880086581315),(637,307041169708493863709275947074),(638,15503999111),(639,125909182669013),(640,16980304085),(642,4021845122214286106644),(645,125906027847732),(648,125905088446516),(651,140754468642868),(657,123315045764145495862165536),(682,9297843639466133823521),(683,468430990793498671),(684,15101280465),(687,15503704116),(688,684629065969598488),(689,468430992605634598),(690,563006585048571949),(696,88255274419400942658158596),(697,4501496501875354517541),(699,53330676514833),(703,9445746396066469290144),(704,544992186539229222),(706,12617670708),(707,16980287540),(710,529902717722496021592265203745),(712,66527366520877),(715,2535603289865899411811282371166252),(716,74961518356394068535197816),(720,4665518774787688751439276456067204),(721,125906699231284),(722,20771662155538044358540889757403488302),(723,135802303709236),(726,130857387614374),(727,68725987008559),(732,9150598490336890331256),(737,35738288857105),(738,12819243173),(739,95668518723636),(740,15101255893),(750,37480722248663321169739820),(754,16979746868),(760,68726255525973),(766,131407009210574),(767,1139537709519003701),(768,16040706222),(771,59380607615023),(773,1459212463857246217),(775,117110606028852),(790,1135024766794563636),(792,20771337627079354275789099880530952236),(794,999903581216841870),(797,1040455223410819208),(803,105015374389413),(810,1182071540700742911100902374766373612128714758),(813,1134975282261442644),(814,17181909205),(815,9076838540038333137031),(823,140754200477925),(824,1139533865456238676),(826,17181909208),(827,262472306053458114634320543810),(837,8389378095),(840,56631627259949),(845,135252883652780),(848,127004935200855),(855,32038932580275920686080006),(873,1751936540138848260),(875,1139532216055480416),(876,1787965337157812228),(878,1751958533056086060),(879,1823994134176776196),(880,3318039),(881,20605184110272661353157096541172285472),(883,2435051291319650533380),(885,3252489),(886,3318025),(887,67077457903663),(888,3318029),(889,3318031),(892,3252503),(894,1035953269896061033),(895,3350807),(896,88255274473445787856699396),(898,35738154639377),(900,2515281263461055152098503842873376),(902,3219749),(903,3252517),(905,57181517627462),(907,3252519),(909,3350823),(910,1769972931565568044),(912,1783483730447679532),(914,1819512527466643500),(915,1842030525603495980),(920,6510207038),(921,1117016417612955768),(922,138552828133500),(923,14499618272979467206722),(925,17181909207),(929,32989308690452),(932,2535563672459985595237813312790574),(935,37480537763218633274179632),(936,136904298406036),(938,3318085),(942,3252551),(943,3318087),(945,14942340130748496445506),(946,14647120165776485146642),(947,14610298737421724516418),(948,544992186538844167),(950,3318109),(952,262473817100029646079260827668),(955,121510330744965),(957,12953559092),(964,954843394345042004),(965,127008962560166),(967,14429986994),(969,495453140394188877),(970,963850593599782998),(972,684627416702812184),(973,1008886589873487968),(977,123708951216273),(987,563017031013433421),(992,137454054760658),(995,9445746397715736731808),(1007,123709353992340),(1011,1013430876867518624),(1012,76473561164703736517214302),(1013,118209446748295),(1016,247613700556247612757293187076),(1017,1139534415078260870),(1018,6913040454),(1029,12013584516),(1034,118761685827750),(1035,414377898519330841),(1036,12751806599),(1039,8486515701484524347494),(1041,14905446644799228059701),(1043,68723033874452),(1052,495453140125491217),(1056,563003285574426649),(1058,127008761233574),(1067,6107619350),(1068,36573806527539157284364295),(1070,1116972980930379896),(1078,57181517627430),(1085,98833596927163654625394754),(1091,20771337609745775615891122542405337132),(1096,92919471218821),(1100,468430992672546863),(1104,135251877028006),(1106,1819512527936544812),(1109,136903425990740),(1110,8389378110),(1113,6308913214),(1116,292763115857379348),(1118,138555176984700),(1119,1013431976714739857),(1120,1139537163924217958),(1121,1139533865389334624),(1126,37783027531083367066320942),(1127,12953575596),(1128,118760209064072),(1130,382841706414252057),(1131,119307280253012),(1132,972894630654484501),(1133,563009331411722260),(1134,8302034753247485034656),(1137,119307280056404),(1140,1139531663681945745),(1141,1017919075747807296),(1145,8389509214),(1147,529902414494705247877689942041),(1149,122060220809414),(1151,563003285574426656),(1152,8389509182),(1157,14496768136),(1158,4538191810746502094868),(1162,2515291169097210935354792943665196),(1166,5132068673494926748087891515539488),(1167,7382745139),(1168,9150233644883486449689),(1170,2535576055185145854442073225543724),(1171,139104663568468),(1172,7674566190327542120583),(1174,262470492037476332793191841836),(1179,1139533859148005463),(1180,12752068743),(1182,2150173131189781296628164591108116),(1183,77380587606836832189685934),(1185,84122639433780),(1186,6912983102),(1189,1139529467276443796),(1192,105015844151461),(1195,1026904286045216792),(1197,14094074003),(1198,1745043),(1199,130857387475110),(1201,12752117929),(1202,9297843613625530097688),(1208,6510305342),(1215,118761551667348),(1220,16712122581),(1227,32040223973969267557703684),(1230,1013431976446238880),(1231,16980336855),(1233,1026943868463816800),(1234,8117526762517664243845),(1237,139104932864215),(1242,8389492828),(1243,8389361724),(1244,1117019159613341790),(1245,15089995133836673368108),(1247,140754200477909),(1249,68727664549933),(1251,53332622442513),(1254,68726725025851),(1257,4612100396326712680473),(1262,9445746394417000456352),(1265,563009333223923732),(1273,382835108740366361),(1275,1013430876934627488),(1276,1013431976244936864),(1278,414379000178581529),(1279,4612122915425703338009),(1280,29140346839060),(1283,869299194305052817),(1284,127006479278144),(1286,98531513050719486512644174),(1288,139104933036225),(1289,1031448573777313925),(1291,68726725288027),(1296,9224480056518695886995),(1298,53332153065504),(1299,17181909145),(1305,68727664451629),(1309,1859774),(1311,1013430876867526816),(1312,130299510718512),(1313,3984965149811403816965),(1317,130857387729111),(1319,8188125278),(1323,118761685827731),(1325,12953559214),(1326,495453140528439334),(1328,1107994921686679684),(1330,16040648878),(1332,12818817127),(1336,175654130839355399),(1346,262474119405294048980687765580),(1350,17181450385),(1354,14942245541958624911366),(1355,4612122914324849532953),(1356,126458065182804),(1359,15089733919008555704326),(1360,135251876716679),(1361,15503605895),(1366,127006345150639),(1369,1359935),(1370,6980165726),(1373,14899601568),(1375,563007134804615245),(1379,118761685926023),(1380,6494006103054195196039),(1383,139101174472878),(1384,1581222),(1394,6913040422),(1395,1026937271394050132),(1396,116009819324548),(1399,64986330637898063820193927),(1400,136348636741648),(1407,382843355748802580),(1409,15053020599039849799746),(1412,7382769755),(1413,123314492361823285045502018),(1415,7181500464),(1418,3173137230899041058820),(1423,53332421550112),(1428,1139531666433941652),(1431,6980165699),(1432,1116972981131706488),(1434,3837377674879047172133),(1439,95119098388615),(1444,53332018831392),(1445,7181500496),(1448,138553766912067),(1451,8389435452),(1452,1135032464650698812),(1455,8389484636),(1458,68725651243067),(1460,8187682863),(1464,127008492937429),(1468,58830852235300),(1469,16980582625),(1472,123314344747336099095494722),(1473,468430992672219143),(1477,3837386691975785865248),(1480,468429892825489444),(1483,876638),(1493,68723839295520),(1495,108312969494662),(1497,414377896640176147),(1499,495453137709432877),(1500,15503909077),(1507,436884902143983641),(1517,1108012514678194287),(1518,14942340134597927993410),(1519,14610298741271156064322),(1521,563003286044188704),(1523,1040453574143295654),(1524,3984965149814424215629),(1527,1108004270019068111),(1528,8412688191692588777604),(1529,118761216065669),(1531,8389451838),(1532,1040453574210543748),(1534,15503605935),(1535,454892702778163205),(1536,16040730798),(1542,468430992672694351),(1551,8389451870),(1552,1139547611433017560),(1553,1035950524204638342),(1554,68726389776432),(1561,4612172453920750608409),(1562,563005484933062709),(1567,53332488167441),(1584,6308913231),(1585,136905708437719),(1588,59380607754287),(1589,1035925232349929606),(1596,436884899660742676),(1599,120960776315013),(1600,66527702065219),(1601,8302034753247350751377),(1606,8486475169086804394118),(1610,118760209064084),(1615,1787984030600568836),(1617,129757741752484),(1618,9335065929974743187604),(1624,468429893161033796),(1628,16040845486),(1633,139102651064525),(1634,53332622385169),(1638,15101255815),(1645,1099005318040944804),(1648,454899300049461268),(1653,1121517267924459673),(1657,139102718173331),(1660,6510272579),(1664,123709554892948),(1665,68726389776420),(1666,118210252128422),(1667,139104933036248),(1673,118760477499525),(1675,136905708314849),(1677,16711983320),(1681,382835107532316694),(1687,127006345150630),(1688,10738671749),(1691,15503335559),(1693,10847153946333888954374),(1695,6913024094),(1701,563003285440045109),(1703,87971199090833),(1706,999912929481719953),(1709,53332622827552),(1716,125908511531156),(1718,1433766),(1719,1433769),(1726,16712106199),(1728,14966276199),(1730,68726389743703),(1731,68726859505751),(1733,563003285574426644),(1735,135252883685548),(1736,761196308224704647),(1737,2040021),(1743,382838957635182617),(1744,563003285440184340),(1751,4058752127208035393543),(1754,68725651284021),(1755,2535563671855448907461402672087084),(1761,1116976830227726456),(1763,7896165820435117408342),(1766,32946955232168386186657838),(1785,262472305979671137239970709570),(1787,67077457903695),(1796,3874271165776117669908),(1806,382835107062530056),(1819,119688268305299409180672066),(1822,68723436593188),(1823,67077122302031),(1827,382843355748802585),(1828,7382507579),(1829,1319609671501783044),(1832,57180980633648),(1837,15089828501747556081668),(1852,68723839320109),(1868,14905446628856040955950),(1870,3689691126249694732292),(1879,563007134804508708),(1882,6494042131851214160008),(1883,144128933447737351),(1888,1564844),(1889,10847153946334090280966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695797 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22440398d910f11 0xf140b1800507a2 0x256c68084af0976 0x10220a3c28d06e2) (w 0x14476082bd0c52 0x6d20a4c2891032 0x6a40168ec10302 0x256c0a3814910ba)) (q (w 0xa343a883c506e2 0x60412785c6828f 0x58c07c8121005a 0x5244ad879a805b) (w 0x3e6146812106e2 0x3e20a6c7eb0009 0x3e6016814702c6 0x353c0a4895b002d))) (q (q (w 0x5ac146812106e2 0xb6016816301f2 0x2eba07cc2890299 0x12040c0832303ae) (w 0x143c081848f12ba 0x51e31b86290512 0xbcc76089630009 0x18a414485a70812)) (q (w 0x7ac03987948293 0x15602a87ca829b 0x4c09d843d1251 0xad402887a302b2) (w 0x23c31b86330f82 0x3b0459f80048027 0x51400982b70277 0x3b40a6805502ca)))) (q (q (q (w 0x19a40a3814901fe 0x51e335802d02c6 0xab43c48aa11251 0xa240d4809d0106) (w 0x52676081b4813b 0x6a40a4409d813a 0x1e5402889288293 0x3b0417980830b0a)) (q (w 0x5240da82bd049e 0x10fc144809d00e6 0x51c3358163028a 0x146016805502ca) (w 0xa5c191813d0009 0x1441598103091e 0x12028c1470512 0x6a453088fb15d2))) (q (q (w 0x14e421b81b51d82 0x146144814700a2 0x2763ce81690f5d 0x4f60b2816b0f99) (w 0x2bbc1fd86d10799 0x19ac1448799006a 0x1bf403b8882828b 0x5a43cd8aa30fd6)) (q (w 0x6a426c8083028a 0x6d40e2830f1d82 0xa2433484370996 0x4f404e8163064a) (w 0x200a0a2c02d00a2 0x6a42c2879b167e 0x6d41278ec105e6 0x2214423804c828f))))) (q (q (q (q (w 0x230c44586671106 0x1540b48873028e 0xb409e809d028a 0xbcc2d1414980a2) (w 0x5240dc88031ade 0x1540b481470cce 0x14409e809d028a 0x25445644051805a)) (q (w 0xbcc041879b067a 0x3b0419080ff01da 0x77418082bd049e 0x15614488890cc6) (w 0x2cfc56481bf0679 0x158417984d90106 0xaf41278ec101fe 0x1f5c33181dd0602))) (q (q (w 0x58c144805502d2 0xb409e809d00a2 0x24c21f802a80ab 0x2760e880048057) (w 0xaf407f80ed002e 0x5943dc86630602 0x158200bc0510512 0x198c18082bd013a)) (q (w 0xb414480170fae 0x274095401780a2 0xc0415e80ed01fe 0x2172016c2890cc6) (w 0x3b0417981a90b0a 0xac42e40ff8646 0x18dc0ef8c6b12b6 0x6d42af82b70076)))) (q (q (q (w 0x169a015c2c101fe 0xadc40c80130492 0x8bc2dc813b036a 0x5c016802b011e) (w 0x4e0b1805100aa 0xc2200bc9390009 0xf8c2a9402b819e 0xee3508004805b)) (q (w 0xdb2028c02f09ed 0x23042274055805e 0x3fe29c8122811f 0x882091c5c1027d) (w 0x27fc017413b82e6 0x4fe47f802e827b 0x336a0a2c4b713b9 0xd4401341478ca2))) (q (q (w 0xe60408038804f 0x2332096c23d0259 0x19ec20c41498bea 0x53e0bf839c829b) (w 0xba03cc38100f1 0x37400f41519082 0x3762d884c6803f 0x120acc56910b1)) (q (w 0x9d4002415f84e6 0x5fe0d5800482c3 0x120c0c2790009 0x1ec002418584de) (w 0x1f603e800480f7 0x12038c0710009 0x18c002406d80da 0x1ae035800480c7)))))) (q (q (q (q (q (w 0x120c3c1cb0009 0x1d400241918366 0x64e0f4800480eb 0x165a002c1ef0009) (w 0x2ac2d541958b76 0x6864678492832f 0x65a0d5c4c917e1 0x2ac15b41978cce)) (q (w 0x6be0c38a5a835b 0x6c618e82b70686 0xa8a0d9c8270689 0x6de06d811b003a) (w 0xdaa0ddc6250fe1 0x4aa0dec46b07be 0x5fc46741bf92ba 0x38720bfc1111a5e))) (q (q (w 0x6c20e0c7690086 0x112436f41c78302 0x24c31a41cb952a 0x151417d892c8127) (w 0x74633d84f10a56 0x3a43e880fd1069 0xe4c04e881483a7 0x1f425981271b86)) (q (w 0x252c5638598824f 0x756228851b094a 0x6820ebc53910c5 0x36405c81870106) (w 0x243e440d98302 0x2404741a18fb2 0xbc20efc4850bfe 0xadc15e830f0c86)))) (q (q (q (w 0x4aa0f2c6670156 0x17f4208865f17e6 0xe443328a4b0ada 0x114025811a83cf) (w 0x7ae3bb8c7e83d3 0x34c06f8d6910c9 0xe54068895e83db 0x15b40c88a1281a3)) (q (w 0x83c147817e83df 0x4440af80190386 0x3aa0bfc0ab000a 0x3ae092812900ce) (w 0xadc15e86470009 0x346898c8c824b 0x132403e80e9090a 0x13042d081aa801b))) (q (q (w 0x1f40748d1b013a 0x1f408881ab8992 0x198c0d581248387 0x121403e800d0386) (w 0x238c0b880ea801b 0x34444800710ca 0x3ae00688890b6a 0x2fa0d5c0d70a21)) (q (w 0x2fe44180ab1566 0x2ac33382890579 0x2b420e1c0eb1106 0x20c444181f18156) (w 0x3ac0e180bf03eb 0x222424288c31116 0xb843a1400d801a 0x3ae055878a817f))))) (q (q (q (q (w 0xce2092c1250221 0x128c41641c38a52 0x7e60af820e83ef 0x7f62bf853b0029) (w 0x8ca0ffc4b70f8d 0x806044808302c2 0x19442f080890b15 0x19c038812a840b)) (q (w 0xac4183802a80e3 0x3600688728057 0x13b40148e4b0e01 0x4a2105c46908d6) (w 0x13140c4c18900fa 0x8062f08200841b 0x15a40ac83871a75 0x84e1b18cb082b3))) (q (q (w 0x6341db8503020d 0x12ac21f807b0792 0x6360c08a06820f 0x1ec0c681af0009) (w 0x343e641af8302 0x82e704820a801b 0x2c210bc0ab0b59 0x1d4095421981be)) (q (w 0x58405c421b80d6 0xd1a041c1730106 0x1414058421d8ada 0x3843e740b189de) (w 0x87e1708b6481c3 0x18e031806d0255 0x64603a81910199 0x233a110c6e30aa5)))) (q (q (q (w 0x3640c680b90452 0x6434d40b98302 0x22406640d982be 0x1ae448686be8113) (w 0x45608a819a819b 0x636334864918c5 0xbb2112c1690aa1 0x12140e684250ec6)) (q (w 0x9fc112422990b6 0x139c0c6885b0452 0x5a424281cd09da 0x63409387d6844b) (w 0xa44cb4225844a 0x8a657f82a519c2 0x21ba117c0ab17cd 0x8960c6822503aa))) (q (q (w 0x38e44d85b101c5 0x129463f8ac7037d 0x13bc437845109ca 0x26fa119c225114e) (w 0x19d211bc6610d9e 0xc9411ec4b10d9e 0x89611282330a86 0x3b04107828f0575)) (q (w 0x32606488828467 0x2202100c30b0401 0xc9436780dd0cde 0x3a4441822b0cc2) (w 0x156206ec225031a 0x14e42ae866105a6 0x139406e8177095a 0x8140c3823281bb))))))) (q (q (q (q (q (q (w 0x2372102ca3b056e 0x91629c8177133e 0x37427282251112 0x21604280148493) (w 0x89444484ab0491 0x5dc128424981ba 0x92436582251112 0x20f206ec32501ba)) (q (w 0x896416883109de 0x892124c1851d69 0x1f2211bc0dd046e 0x71c2aa424d92ca) (w 0x12c40f0424f82c6 0x98430b42518cc2 0x634128823684a7 0x83c56783a4846f))) (q (q (w 0xadc31f828f030e 0x20ec272831d0f1e 0x1ab2128c23701ba 0x1a1c099824b004a) (w 0x9455d81f8804b 0x14840ba831d0362 0x62c05c40258606 0x108c21787b915e2)) (q (w 0x71c3dc40b98aa2 0x9405c816302ce 0x20ec444830309ca 0x8dc3eb825101ba) (w 0x37407a883a804b 0x9611b80250d92 0x2694040806d029d 0x5d40d8406d82ea)))) (q (q (q (w 0x33343f380c08173 0x20ec0c784e50956 0x9429c802501ba 0x4ce2fa89248183) (w 0x126a0a7c6c70e75 0x12b433086730c5e 0x9601280c10a72 0x19c6e140c18966)) (q (w 0x94060890b192a 0x892033c0dd1076 0x19842728ceb1a0e 0x19c07e80dd096a) (w 0x12d40c440c1804a 0x9601280670182 0x19e33480d90171 0x2e617082e90e41))) (q (q (w 0x444538c351125 0x30641d802503aa 0x1043708bb3021d 0x5a408f8d2305da) (w 0x1214060886f01be 0x19c41d889f004a 0x4aa060c8890fae 0x25745638bef03d6)) (q (w 0x36625284510cd2 0x5206ec0671075 0x3f6255849f05a6 0x9120b3c7c10029) (w 0x3040c4c4ab0a2a 0x62c14988a68317 0x21bc06f80dd004a 0x49c3eb80c10b92))))) (q (q (q (q (w 0xbdc17f820e8183 0x63411e40dd8492 0x49e258866103c2 0x53c68b844d1065) (w 0x49c2a18c210456 0x302093c4b10cc2 0x49c192823d031a 0x8aa0a7c0250182)) (q (w 0x53c61085431b6a 0x12c43308025024e 0x2a5c44e40258182 0xf7c2bd40c190d2) (w 0x21f2093c4fb07c6 0x49a0a7c0250806 0x21f4017889f10b6 0x1fd2093c569004a))) (q (q (w 0x53c093418b8702 0x224c012887d0316 0x9445384170022 0x17fc20b889b01c6) (w 0x49e012887d114e 0x21f4294867b1371 0xec43e414f804a 0xf6a0a7c14f004a)) (q (w 0x16940fd81f304c2 0x63627584f30cf6 0x296c1a1815f0219 0x4362908abb063a) (w 0x222441d818f183e 0x227c0868a848363 0x1a3405b886f088a 0x23ca086c02510fa)))) (q (q (q (w 0x4340e3c5f30a5e 0x2dc43784f3031e 0x2224346802510fa 0xa440ec410d829e) (w 0x2ac0bf80751662 0x6c444d810d00eb 0x436093883b029e 0x13ac437801100e9)) (q (w 0x53c0d8889b021a 0x202a03ac1271076 0xc6c00c8aad0322 0x2ac2b684fd02f6) (w 0x2d5c449410d8cce 0x53e172868d016e 0xb945fb82291149 0x21ba0c8c76301be))) (q (q (w 0x6520d8c7d71866 0x66445286270502 0x6440d885cd0baa 0x13cc2758e370ec6) (w 0x216c0a7886f088a 0x9443e867b113e 0x71c03a81270fae 0x1d6012887d024e)) (q (w 0x128c44485291569 0x9443e88a71076 0x17fc44d841701c6 0x49e012887d114e) (w 0x14a4444850d117d 0x1c143dc89450a42 0x227c42d8763114a 0x105c00888930d22)))))) (q (q (q (q (q (w 0x15620a7c02510fa 0x22240bb89f906aa 0x208c0ccc5210a52 0x227c42d8763029e) (w 0x105c00888930316 0x320a0a7c02510fa 0x1c143dc843f0e66 0x1e4c444850d096e)) (q (w 0x4444983d70fae 0x167435786be8317 0xf42f686910ad2 0x1e4c44484b70796) (w 0x62c16e851b0332 0x1f5c071889f029e 0x17b420b80111126 0x9443e85ff1136))) (q (q (w 0x21f4453802f124e 0x226c2018127004a 0x9443e88a70bfe 0x38e4fe886e8023) (w 0x14b4456868b0689 0x224c05b80e2824f 0x4434687d7089a 0x46012887d00ea)) (q (w 0x5fa03ac62b0905 0x38e14880b78436 0x53e2b680ab0b51 0x124a0bfc5cd11b5) (w 0x17c36f418b82ea 0x6c619d81be8333 0x6fe19882631149 0x12fc41d807d11a1)))) (q (q (q (w 0x9445384170022 0x75636480f4838f 0x20ec0e3868d0a86 0x25740388120838f) (w 0x23a2038c0f702e2 0x1c443740f78a36 0x21f40e3816b027e 0x235a038c011004a)) (q (w 0x48409480d307e6 0x21f403887b902f2 0x1c6008807d004a 0x1c4444820d0021) (w 0x229c251883a8023 0x2e00587ca80e3 0x21fa094c3cf0021 0xbdc49f4095812a))) (q (q (w 0x1a043b1413f830a 0x5e621a801482d7 0x3b020c2cd930021 0x89c3d582050402) (w 0x198c29483d3198a 0x219443880e9011e 0x4404a802f030a 0xbc455408f804a)) (q (w 0xb440088025012a 0x9404a802f10e2 0x23e0c2808f0022 0x440478b7b04cd) (w 0x62c0af8232811f 0x57e18e81751576 0x2574095809d15a1 0x1b403180388317))))) (q (q (q (q (w 0x1b40c540398302 0x257401c818a80c7 0x5421a838e8073 0x13c444340158276) (w 0xc4c188839a80db 0x15943fa8bf715ca 0x60647b88728277 0x1eb2060c0c11105)) (q (w 0x13bc18e81af187e 0x940c28863011e 0x6be0128873105e 0x3614074813d10d1) (w 0x6bc04781850022 0x198c290815e827b 0x20c40748883183e 0x4f60478011027a))) (q (q (w 0x940058d8503a5 0x4f40068011011e 0x340c433413d804a 0x1b9c0b0801d0112) (w 0x61c11985770f56 0x42c02d8663024a 0x20fc63c845b0212 0x23c1728185152e)) (q (w 0x14a40c040898022 0x23c09e8185004a 0x148c72d801a824b 0x35406d8169024a) (w 0x304435883f0112 0x940c080e90d1a 0x23c09e8a97030a 0x14c0c8401b8022)))) (q (q (q (w 0x274c27584f30cf6 0x6c423888510ca 0x3a401281810182 0x4f40c2868d0022) (w 0x1b3c513401b811e 0x3a43e883250d1a 0x2c008808f1b0a 0x4f400d8025001a)) (q (w 0x61441681290017 0xedc00a8c22801b 0x13943d2807b0792 0x20a40298695031a) (w 0x20cc2d885cd106e 0x1f042ac867b1a36 0x3a441a808f001a 0x18ac1e78025105e))) (q (q (w 0x198c26186730c5e 0x219a006c00b0022 0x3a44348d1b0276 0x223200ac4c310d6) (w 0x130c0748d1b02fe 0x15646c0855c8037 0x19cc315862f0f82 0x19ec00d81770cc6)) (q (w 0x274c27280df0986 0x61400880fb002a 0x2e047800d0016 0x1ae2006c215176d) (w 0x2272008c5f30a56 0x236410f40159182 0x2bc41a401b817e 0x14e04b87aa804b)))))))) (q (q (q (q (q (q (q (w 0xca4196874f1165 0x37c723846b08de 0x23e251882e8113 0xa9204bc397107d) (w 0x2be0058a0107ea 0xa92060c1f710e1 0x1672048cd9f0122 0xa04074c59b0736)) (q (w 0x3ee08a82a10c46 0x2ba047c08f10fd 0x7e2006c5ed001a 0xae41a1828f0032) (w 0xb6c5ac4019863a 0x209c2ab8344815f 0xd02092c0bf17ee 0x28cc42b81270216))) (q (q (w 0xec00a41298cf6 0x20d209dc00b090a 0x57e43b813d80ce 0x5862de8d871109) (w 0x5fe0968313178d 0x222a0c0c0530cb5 0xa446c74185926e 0x292c3d8418d8cd2)) (q (w 0x57a0c8c7ad0f66 0x44c02741af83e2 0x128c44a41c7822e 0x32444e41d39102) (w 0x7661c880ea8193 0xa94141801d1629 0x6da00ec0410542 0x2c0c30c41e1821e)))) (q (q (q (w 0xf7c61f41eb9b9a 0x37340f5857b04d6 0x1c743958727125a 0x7ac18a897083d7) (w 0x66c3a282a10c46 0x187c14080110e3a 0x10408f419b8542 0x7c62b982a283d7)) (q (w 0x620f5c1eb0231 0xa7a00cc0ab0cce 0x188c14d41f38ae6 0x7e6047887283ef) (w 0x94a100c0c110c9 0xc0874205885e 0x1cfc17582a0841b 0xa144b887630c3e))) (q (q (w 0x88a107c1fb0e62 0x187c31186b90a92 0x7ac030421597fe 0x2f7c2a486eb023e) (w 0xa844dd8b02843f 0x87c35c861f0d02 0x83c11c8617042a 0x17d4102879303f6)) (q (w 0x1240238246842b 0x10c01f82468093 0x8843068049023a 0x185c11d804e807f) (w 0x45c08985490482 0x2a7c3ae8385007e 0x186c1e087670af6 0xa144b886bf004e))))) (q (q (q (q (w 0x37c2fa87930e62 0x1ad40e38708807f 0x7dc175838503e6 0x1cfc54f875d0eca) (w 0x1d8c1e08767004e 0x109458480d501be 0x90c11c86130c2e 0x1e4c10a803f047e)) (q (w 0x1842013c5f503f6 0x2da01fc5cf17d2 0x146c5944043839e 0x13e2b688ea8093) (w 0x17ac08a40b7906a 0x20cc504819b12be 0x20bc41a8391016e 0x37c024882c816f))) (q (q (w 0x20f441780b701a6 0xedc22c821a816f 0x13842ac8539092e 0x44e1c886650956) (w 0x2dc013804f1065 0x20d441781131062 0x10bc1ac4027835e 0x32a027c269138e)) (q (w 0x2de08c811f03d6 0x544468d691531 0x21d406c88668197 0x32e2f580cb0166) (w 0x1842089c6811605 0x1c9c2ee827f1616 0xb430841159c92 0x2c06581150852)))) (q (q (q (w 0x5406c8a98805b 0x3dc09f825a8197 0x21fc3d686530a36 0x32c05585ad10c6) (w 0x44c2a840cb8bd6 0x1e4c393827f0d72 0x37c01680cb1c92 0x1b8402780b701a6)) (q (w 0x5a436882ed0dda 0x2c192866b0a86 0x13842ac863a805b 0x32e05988751102) (w 0xef421684d70ec5 0x189c0f8806f0c32 0x31c06186b70d66 0x43c13485c30506))) (q (q (w 0x17cc37086ed016e 0x16c06581eb0232 0x30e2f580c9023e 0x44e065807b0321) (w 0x21cc3d68d370361 0x45e10b8863022b 0xca41958b350549 0x10c449e86810d7a)) (q (w 0x22403782130ec6 0x30c0b28113022e 0x22606485eb0be6 0x173c0f8842702d5) (w 0x31c30986170e02 0x43c134805f0506 0x46437086ed016e 0x30e38781eb023e)))))) (q (q (q (q (q (w 0x57209fc18110c9 0x2dc443a8873081a 0x24520b5c65b027e 0x134c29883bb07fa) (w 0x5ae290800b02d6 0x45609f8b710229 0x13e4728832d03b5 0x1bc10984d30ec6)) (q (w 0x334290816b022a 0x224061816302ca 0x1c843b9877f0f0e 0x32403287270e4a) (w 0x11c03f406f805a 0x11e134805d023a 0xbb437886df022e 0x35406f802d0192))) (q (q (w 0x45a02ec06f01b6 0xb4064805d02ca 0x1fa202ec06f01be 0x1afc16d83271482) (w 0x1a943f986d080ff 0xfc1b4857b0b96 0x186c03f829f034e 0x1ae436b891f0cf2)) (q (w 0x4fc290841b0ca6 0xc94335865b022a 0x11c01fc5eb0016 0xfa023c03d0e1e) (w 0x1c3c01e804702ca 0x1c843ab86f10dbe 0x17ac72487270e4a 0x37c06d80d500ba)))) (q (q (q (w 0xb4064806f01a6 0xfe00181e0805b 0x11e0f782310255 0x39441428bc70261) (w 0x17d404c83130c2e 0xb402ec25f18d2 0x2ff465c4027804e 0x21144af8be70c86)) (q (w 0x9a016c3910156 0x2ee441f4027839a 0x1be4278843072e 0x2d243b1827f1ab5) (w 0x3c4434807f963e 0x22600582ed06ca 0xa0c16780c70415 0x47c020801f162a))) (q (q (w 0x222061c0df1a46 0x22740af80c902d2 0x10a044c06f004e 0x2c0ec81390156) (w 0x10e044806f004e 0x1fc078c0eb10cd 0x45600585b705da 0x452061c1690185)) (q (w 0x10c0b483911772 0x10e044806f004e 0x12944d18a5703cd 0x4e208ac3910b92) (w 0x2c2db80eb03a6 0xa1c19a41178722 0x6ec38082690e16 0x1bb4020801f00c2))))) (q (q (q (q (w 0x37c1768119023e 0x1484117406191aa 0x59408985eb019a 0x45407880df00c2) (w 0x45c00583910b6e 0x1bc01380890086 0x43443a4043839a 0x1bc013882f0b6e)) (q (w 0x226005804310ee 0x8b42b684fd008d 0x22406188630a36 0x21fc43b806f004e) (w 0x8b2023c00b0086 0x194c0a0821b09c6 0x24a044c515096e 0x3343d685210296))) (q (q (w 0x17ac030825702ca 0x53c27e817b071a 0x15bc2b6821d0f16 0x199c05580df10f2) (w 0x21dc0448863045a 0x11c0fc88730016 0x10c43f806f004e 0x10e510812a804f)) (q (w 0xe54068825900b1 0x6c40bb89f70436 0x12dc055850f12ba 0x5439a813b030a) (w 0x77c023c00b090a 0x21a2013c00b004e 0x12606980df0092 0x4f417181550191)))) (q (q (q (w 0x12644e80491402 0x341202cc16500a5 0x2ac0cb86431d82 0x9c02483910422) (w 0x1860ce8dc68093 0x20bc153810d01c5 0x372044c6670156 0x257409580810202)) (q (w 0x6740a3408182e6 0x3384152836110ea 0x20443180df15fe 0x98c3d6807b1a6e) (w 0x84404482e30422 0x12400a80270bfe 0x11c43f40278016 0x3552013c049004e))) (q (q (w 0x10ec0bc40478a7e 0x16d400680fa8093 0xe1a044c5ed0016 0x83c43d855703d2) (w 0x22405e8429084a 0x73400585b5001a 0x37c033882c8127 0x32601380970126)) (q (w 0x1cdc38d875b02b1 0x2e2c3b884ed1702 0x3362b481cd163e 0x2472064c5010191) (w 0xdd4217825d06ae 0x62c3d6858d0686 0xc0c031831d02ea 0x16d404980d30a36))))))) (q (q (q (q (q (q (w 0x9c32988430016 0x24a031c0c9105e 0x210c031886301be 0xe62031c0270192) (w 0x2c01380630a52 0x24e02a81cc80c7 0x1c042b48b8b02b1 0x2dc087805f0506)) (q (w 0x1b843af870f0e2e 0x7ac39287210dda 0x19445c8119023e 0x21205bc1690016) (w 0x20c76080dd008e 0x267c03d81730092 0x13c05b87ab01a6 0xbb42da805d00fe))) (q (q (w 0x2c04b848502d2 0x17674c81be808f 0x18c0498501008d 0x202023c00b004e) (w 0x1eb401e80f70406 0x210c176804f0dbe 0x36c06a800b0012 0x5a40bf80b701a6)) (q (w 0x2c004895d0436 0x2da027c00b0b6a 0x1c2203fc86301be 0xbc2948a250806) (w 0x25c0b4817f00fe 0x30c431407f809e 0xd4c3844081812e 0x2040178529144a)))) (q (q (q (w 0x5a4027809700fe 0x24c023802700c6 0x15443c40478016 0x3fc0078498809f) (w 0x27ca007ccc3094a 0x18e06f81bb058e 0x6f203fc5b50015 0x1b4c3aa81cb018e)) (q (w 0x37c031870b0e22 0x30341ee893c80c7 0x2f430386bf0c36 0x2240968031025e) (w 0x206242800b0bda 0x37c0f481c10b01 0x1fc04040858016 0x734007820101be))) (q (q (w 0x24060407f890a 0x20646181f900e6 0x3c03f83970401 0xe1a007c00b0102) (w 0x1fe0748d3b0bee 0x408781b70c46 0x1c943af86e10006 0x734032871d0e2a)) (q (w 0x2e0c538859e8127 0xa0c36f80c783d2 0x1c2c04987010c46 0x1940e687250dba) (w 0x2c54373811a8127 0x188c141819f018e 0xb8c0b282a1054a 0x1fa049c0931172))))) (q (q (q (q (w 0x1c7438a87250ebe 0x31e0f6888080ff 0x32602381890ce1 0x2834298875d0f05) (w 0x186c340859b0802 0x17e418986bb0d7e 0x1fe670807e81bb 0x23540498569010a)) (q (w 0x37406480df010b 0x11c0078485039a 0x12dc2714093804e 0x15a4032807e8193) (w 0x114c0d18ec280cb 0x32944bf87150eb6 0x21d403280d3014a 0x86c095803d0192))) (q (q (w 0x145425b8cf30676 0x2c461804f10c6 0x4240cc403d801e 0x19608c811f03d6) (w 0x35436f810b1d6d 0x16402e806501b6 0x3c01e800900a6 0xf600588c3009e)) (q (w 0x37419a800900b1 0x3c01e812d0626 0x21201ec00b1186 0x1cc029c0df01ba) (w 0x24c02788c3007a 0x9c023800f0016 0x7c0208062801f 0xf606f8119023e)))) (q (q (q (w 0x9c00585b5001d 0x210c2e4883e801f 0x2c0288397108e 0x21c2007c047001e) (w 0xe6a023c00f01b2 0x19543418899001a 0x293c4a287131a7e 0x158c09a80ef0806)) (q (w 0x228c42f8595062e 0x2c29483790386 0x9c007804710fe 0xf42d980cc801b) (w 0x54406f883d049e 0x217c006800b004e 0x5fc05b4047801e 0x228c42f80470186))) (q (q (w 0x340a880df001e 0xcec0c5400d804e 0x13e445883d008f 0x12dc0ff814503f9) (w 0x1660bb80518d96 0x222c335804f064a 0x3c00688710016 0xc43a786be809f)) (q (w 0x2d40448469025a 0x217c33485b50bda 0x1cd425580df1146 0xc6005888b08be) (w 0x5943dd8539020d 0xc402985b3007a 0xbc44588a310be 0x13c005845f0e6a)))))) (q (q (q (q (q (w 0x360078027001a 0x1b245dc80f5105d 0x150c346800f8cd6 0x9e006800b02be) (w 0x25c40a481d11369 0x832018c901115a 0x87c0f581190df2 0x23cc102854917be)) (q (w 0xd142fa82fb0f6e 0x209c05f867b0062 0x19c431404f839a 0x14ac6304053905a) (w 0x2c417e8029132e 0x864056844708de 0x9c0298da109de 0x9e006867b039a))) (q (q (w 0x3e0af800f0015 0x1a3401380df00a6 0x6ca013c00d0a86 0x327c71e4029817e) (w 0x11fc1a2876716ae 0x33e451980110252 0xa406d867b0666 0x5842d78529115a)) (q (w 0x9e00680270a86 0x48c0198cf900dd 0x9e0068027064a 0x2c2da8b2f009d) (w 0x472027c00d004e 0x155c2a4804b008a 0x69c71e8345017a 0x2f7c2e687110db2)))) (q (q (q (w 0x2cbc3db81c917ba 0x17b45fb8a4f1466 0x35433d800b0b6a 0x9c0e6804f01b6) (w 0x37c0294045801a 0x25c06c88428097 0x11419281230066 0x13a44db4045801a)) (q (w 0x2a7c36c83c10172 0x22b4199802901b6 0x16bc294803306f2 0x70c67c8e3f02c2) (w 0x9c02285430cf6 0x6c40074027801a 0x14a019c00d0d1a 0x57c06880331b6e))) (q (q (w 0x37dc37781c90bd6 0x209c33d801d0d26 0x3403780410682 0x2ee40648874803b) (w 0xf4029815f001e 0x1bc346801d0b6e 0x3408f805b0232 0x18200ec4e50016)) (q (w 0x57c16780531772 0x1eb2019c06f162a 0x14c5dc882f0072 0xf4019805f02be) (w 0x47c020801d089a 0x76037800d0232 0x20ba019c2bf17f1 0x172401cc33b0316))))) (q (q (q (q (w 0x3e006868d001e 0x185405380210159 0x90c269853107fe 0x17d4142816f11e6) (w 0x1c743c3870716d2 0x1bdc37f86f90e1a 0xdc00f811b021e 0x209c33d80030002)) (q (w 0x13cc2374003817e 0xfe41d9893d06c2 0x8d453286011802 0x17ac48088f30052) (w 0x860f1800a803f 0x7e037801f0195 0x14841fc82350135 0x23cc33b830f0052))) (q (q (w 0x13ac09984f31202 0x1ac03d80bf104e 0x57c0378021003e 0x11bc2e98e9c803f) (w 0x8400f89b5102e 0x1bc00780530006 0x58c013800d104e 0x17244344003803a)) (q (w 0x2ee4432400f90ee 0xca00ec88310e6 0x13841c884ab03ae 0x114c0b3401f8b92) (w 0x12dc3ef89f700ea 0xce0bb80218a1e 0x74007801f10c6 0xc06980df004e)))) (q (q (q (w 0x1bfc01f81a68007 0x1d6c3b082a30e1a 0x7a444c83870c46 0x209c09280290286) (w 0x17b40e485cd17ee 0x3e00585b5165e 0x21ca00ec5c9018d 0x1734025801d0072)) (q (w 0x3c2f68b2f0392 0xc2da800d004e 0x6b444640038016 0x6b4434400f9946) (w 0x19ec0ca830f001e 0x81c2e985cb033a 0x3e05f8827054a 0x46c08581090db1))) (q (q (w 0x18641358065013e 0x1c8436e8abf0e52 0x37dc3778df30e4a 0x17342db844d1486) (w 0x19ec00580bf104e 0xb6c00c8868803b 0x49c00e800f008e 0x2c0398827017e)) (q (w 0x11c04b400f82ea 0x1441d5400f801e 0x19ac0fa800f02ee 0x3e00584850d1a) (w 0x19ac02c81750041 0x434057401d8016 0x21a441681770032 0x34c34681f5003a))))))))) (q (q (q (q (q (q (q (w 0x9c001800f01be 0x6dc2b8400f801a 0x49444c84890c46 0xd043878a9f0e4e) (w 0x36bc2e687670782 0x28cc59781c90f6e 0x2fdc20185ed183e 0x2c03c867b0b6a)) (q (w 0xe0068003001e 0x13845a585b5112d 0x139451f80690846 0x172443580df13c6) (w 0x60c2dd800b10f2 0x16dc5a5400f906e 0x15740ae8423111e 0x2d7c5cb84e50a42))) (q (q (w 0x3c039886b096e 0xc41b88850306 0xe013800d0016 0x215c245810b0711) (w 0x3e1df852d0896 0x13d406f83670121 0x174c3af876d001e 0x2d5c10380c51466)) (q (w 0xb9433d814d136e 0x132007c3250246 0x16d41928123165e 0xca007c00f0016) (w 0x9c007401d81a6 0x3f2007c00d0006 0x12ac3348177133a 0x8643181d7003f)))) (q (q (q (w 0x7600780df003a 0xa643980d910c9 0x3c01380df003a 0x15e40a68090803b) (w 0x73446d8aff054a 0xce1728367104e 0x1a3433580590041 0x3c019800b064a)) (q (w 0xa40068003003a 0x3400180270066 0x20ba001c01d001e 0x14e400f400d82ae) (w 0xe6a007c0030f96 0x293c04c861f00ae 0x56c290886d0e26 0x1e7403d80490106))) (q (q (w 0x137c2f688391c92 0x1f644cf802d0fa2 0x19c3e487c31a96 0x2c3e587d301b2) (w 0x3e001800f0f9a 0x195c27e82090085 0x2cc07581ef09fe 0x72200ec6670ada)) (q (w 0x1f3c4ab85cd17b6 0x243e98153003a 0x68401a8485083a 0xc005800f00e6) (w 0x3a200ec0ab0cce 0x162400d85671132 0x17343e783730cae 0x17b451981c90b96))))) (q (q (q (q (w 0x1f4c0a98bf70cf6 0x684242841d096e 0x7426f87d100e6 0x1f34005800f0006) (w 0xec007401b8006 0x36143e8401d8036 0xc007801b003a 0x6c01781a08037)) (q (w 0xe0058003001e 0xadc08885c50009 0x484073812b013a 0x160b8807d1a62) (w 0x2a440c40038006 0x2e04e81930222 0x5b2007c02f0129 0xc0d4401b8006))) (q (q (w 0x7e00181b4803b 0xaa2010c003052d 0xc08140278006 0xb600181048053) (w 0xaba019c0030349 0xc15940358006 0xe60018288806f 0x250a01dc00305f1)) (q (w 0xc184403d8006 0x106001833c807f 0xee2021c00303b9 0xc17940458006) (w 0x12600183c6808f 0x1172025c003086d 0xc230404d8006 0x146001848c809f)))) (q (q (q (w 0x123a029c0030ef5 0xc28540578006 0x16e001851680b3 0x179202ec0030b4d) (w 0xc2c3405f8006 0x18e001860e80c3 0x18b2032c0030995 0xc04340698006)) (q (w 0x1be00180ec80d7 0x35a03ac0030581 0xc05d40798006 0x4e001801280f7) (w 0x28203ec003019d 0xc0d5407f8006 0xae001802a8107 0x3ca042c00301f1))) (q (q (w 0xc07040878006 0x14e02980208007 0x21f2044c22b114d 0x1bc0954091826e) (w 0x2c041803900b2 0xc2005c07f00f2 0xc62e68e79139a 0x714055807710d1)) (q (w 0x2b9c15d82bd061e 0xe433480d910de 0xc4c03640598016 0x11344e18bab0022) (w 0x18443f867b0062 0x21d443980130b6e 0x20bc431884310fa 0x4600581cd00b2)))))) (q (q (q (q (q (w 0xaec095801d1d81 0x21433480390096 0x17c022812a803b 0xc476080168063) (w 0x17c439a402b8056 0x7443a88730056 0x46005801108be 0x4ac016807b004d)) (q (w 0xc634681d4805b 0x1f403d818d0255 0xa40294045810a 0x18c016404b806e) (w 0x11403a8026805b 0xac0ea8010808b 0xae01a8d7c8023 0x10403e8ec10085))) (q (q (w 0x11c0c388a08083 0x10601c86630082 0x199c15e40118022 0x61c6b640438156) (w 0x16601c805700a7 0x2641d80091079 0x2c449817d1129 0xe640f2801480bf)) (q (w 0x16c24288a700c7 0x16e00886d10a52 0x21bc031c48500c5 0x44294802f00b6) (w 0x2d5c50b845480b7 0x2232036c5b71bee 0xe41cc805717fa 0x1be00585291126)))) (q (q (q (w 0x1a342948b5100d9 0x1b600585cd0cf6 0x307c45680a31135 0x1b401c8057030e) (w 0x16c008852900de 0x1be0098be280af 0x219a03bc83b10de 0x2c294883300de)) (q (w 0x1bc036807680df 0x44294805b00ae 0x1b3c45e867480af 0x15a02dc05700c2) (w 0x16c34686cf0cba 0x3941e9886680b7 0x121402b866b001e 0x3e005805b0022))) (q (q (w 0x1a34367804900ad 0x184034400f801e 0x1260078011090a 0x122025c6390095) (w 0x2622018c00f0062 0xc600780310096 0x2842024c52900c5 0x12443786c3009a)) (q (w 0x121401787350076 0x2c018800f0022 0xc126844c8077 0xe005868d000a) (w 0x224c433806b000d 0x2a3449040058016 0x14036886f17c6 0xc34685290d92))))) (q (q (q (q (w 0x4400780310076 0x446c2803a8007 0x21c0698050800b 0x1407286631b16) (w 0xec00180350cd6 0xe008800f0062 0x219400380430371 0xc01c801100b2)) (q (w 0x10444440058016 0x219a001c003000a 0x16001807300b2 0x30404080690011) (w 0x1e03984850a86 0x7a004c0290041 0x3e00b807500ba 0x3e0078053008d))) (q (q (w 0x10ac2c88e4901d1 0x99a008c5ed0ad2 0x10c43b40179356 0x25443e85b70022) (w 0xe400e887910ea 0x2200fc00b0026 0x18c44318009806e 0x17d416d82df05ce)) (q (w 0x16dc0e482071bee 0x19ec01c88791086 0x7443a801f0b9a 0xb9c04540218016) (w 0xc3c1988c2505be 0x15a452e81c50572 0x24433185ed0b62 0x21d400f802110fa)))) (q (q (q (w 0x4c01c801d10f2 0x74c419401d8016 0xca00fc00b0a86 0x2272010c6dd0e16) (w 0x2ac13d80250946 0x7c0388065038a 0x5c00e8003011e 0x5e001801d011e)) (q (w 0x20ca00fc02b1075 0xa6005801d00ce 0x21402280250005 0x17b42e6820705b6) (w 0x17342db8c810392 0x73400b801d0052 0x74033801e804b 0x344016401f804a))) (q (q (w 0xb6c2f585ed10ee 0x342db82070392 0x7443c88430006 0x5c00f88750b9a) (w 0x1b1c1a6400d8016 0x21f40488875002e 0xc00e882f001a 0x42006c00b003e)) (q (w 0x17c2db80550026 0x1c00684850cd6 0x46335800d0006 0xb6c00d807d1d81) (w 0x34bc009830f0662 0x1cc02780ab000e 0x5401c866b0006 0x1e00684850022))))))) (q (q (q (q (w 0x1600580050019 0x9c01b803d0f91 0x8c046400b807e 0x10c41b4860b0002) (w 0x1bcc45683270c32 0x1c943a487570ee6 0x3abc5bc8b9107da 0xb7c00180730a86)) (q (w 0x173433d86ef05ce 0x62db800d000e 0x21ac08f84d10041 0x9c005803701a6) (w 0x1bbc000819d007e 0x37dc16d82df05ce 0x16dc4da8c81040e 0xc03980050b9a))) (q (q (w 0x4c003867b001a 0x1aec0c1834a8003 0xc2de8837161e 0x22005c0070cf6) (w 0x63c00c40098072 0x17b400483ab103e 0x81c16d800b0392 0x142e685b71902)) (q (w 0x34001866b090a 0x222000c001000e 0x21bc001854300c2 0xe0068001005e) (w 0xe0018a69001d 0x400180431135 0x410072 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  intro h20 h28 h44 h56 h58 h59 h63 h64 h75 h78 h79 h81 h91 h92 h100 h116 h120 h127 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2695797 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4024 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1969 37),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨(R u78 Z284 78),Z4133,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u57 Z1242 57),Z2168,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u78 Z503 78),Z1541,Z2358,Z3441⟩,⟨(R u79 Z812 79),Z1782,(R (R Z2566 u58 58) u178 178),Z3752⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4044,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1104 85),Z2009,(R u57 Z2926 57)⟩,⟨⟨Z372,Z4157,Z372,Z372⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2222 u75 75),Z3199⟩,⟨(R (R Z612 u75 75) u92 92),(R u91 (R u79 Z1591 79) 91),Z2382,Z3521⟩,⟨Z901,(R u100 Z1845 100),(R (R Z2619 u59 59) u179 179),(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4082,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1142 21),(R Z2061 u120 120),(R u121 Z2942 121)⟩,⟨(R u1 Z415 1),(R u91 (R Z1393 u75 75) 91),Z2265,Z3302⟩,⟨(R u78 Z706 78),Z1652,(R Z2429 u127 127),Z3604⟩,⟨(R Z933 u81 81),(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2720 21) 37),Z3923⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4100,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u56 Z1192 56),Z2124,(R u121 Z3028 121)⟩,⟨Z479,Z1507,(R u101 Z2320 101),Z3326⟩,⟨(R u79 (R Z775 u75 75) 79),Z1712,Z2485,Z3651⟩,⟨Z1016,(R u37 Z1911 37),Z2797,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4028 u20 20),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1066 85),(R u37 Z1974 37),(R u56 Z2865 56)⟩,⟨⟨(R u78 Z291 78),Z4138,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u121 (R u91 Z1265 91) 121),Z2188,(R u121 Z3150 121)⟩,⟨Z516,(R u78 Z1545 78),(R u78 Z2365 78),Z3475⟩,⟨(R u78 Z816 78),(R Z1788 u36 36),(R Z2588 u116 116),Z3765⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4065,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1108 85),(R u56 Z2025 56),(R u121 Z2930 121)⟩,⟨(R Z378 u136 136),(R Z1335 u92 92),Z2253,Z3207⟩,⟨(R (R Z616 u75 75) u92 92),Z1609,(R u63 Z2388 63),Z3545⟩,⟨Z920,(R u100 Z1853 100),(R Z2642 u116 116),Z3905⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4086,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1156 85),(R u57 Z2074 57),(R u121 Z2973 121)⟩,⟨(R Z429 u137 137),(R u21 Z1455 21),(R u100 Z2269 100),(R (R Z3311 u120 120) u127 127)⟩,⟨(R u78 Z718 78),Z1656,Z2444,Z3610⟩,⟨(R (R Z957 u20 20) u27 27),(R u101 Z1892 101),(R u101 (R u85 Z2746 85) 101),Z3929⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4117,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u56 Z1202 56),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 (R u91 Z3041 91) 121)⟩,⟨Z488,Z1518,Z2332,Z3352⟩,⟨Z796,(R Z1734 u36 36),(R u57 Z2490 57),Z3666⟩,⟨(R (R Z1037 u92 92) u116 116),(R u101 Z1934 101),(R Z2803 u120 120),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4035,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,(R u101 Z1987 101),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨Z332,Z4143,Z332,Z332⟩,(R u121 (R u91 Z1277 91) 121),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3168⟩,⟨Z565,(R u63 Z1557 63),Z2369,Z3495⟩,⟨Z820,(R u100 Z1799 100),Z2592,Z3816⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4070,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1112 85),(R Z2033 u36 36),(R u121 Z2934 121)⟩,⟨Z400,Z1339,(R u100 Z2257 100),(R u63 Z3225 63)⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2404 u15 15),Z3555⟩,⟨Z924,(R u100 Z1866 100),(R u56 Z2648 56),Z3910⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4090,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1167 85),(R u121 Z2093 121),(R u121 Z2977 121)⟩,⟨(R Z455 u75 75),(R u85 Z1475 85),(R u37 Z2284 37),(R (R Z3315 u120 120) u127 127)⟩,⟨(R u78 Z723 78),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3632⟩,⟨(R u91 Z970 91),(R u101 Z1898 101),(R u56 Z2766 56),Z3933⟩⟩,⟨⟨⟨Z181,Z4122,Z181,Z181⟩,Z1216,Z2154,(R Z3101 u92 92)⟩,⟨Z495,Z1530,Z2343,Z3378⟩,⟨(R u79 (R u78 Z804 78) 79),(R u100 Z1751 100),Z2547,Z3690⟩,⟨(R (R Z1041 u92 92) u116 116),(R u101 Z1939 101),(R u56 Z2813 56),Z4006⟩⟩⟩,⟨⟨⟨⟨Z35,Z4040,Z35,Z35⟩,(R u21 Z1081 21),(R u101 Z1997 101),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨(R u79 Z346 79),Z4149,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1294,(R Z2218 u75 75),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u79 Z1582 79),(R u78 Z2373 78),Z3503⟩,⟨(R u21 (R u1 Z847 1) 21),Z1809,Z2606,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4074,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1131 21),(R u100 Z2048 100),(R u121 Z2938 121)⟩,⟨Z405,(R (R u91 Z1389 91) u92 92),Z2261,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z698 78),Z1635,(R u79 Z2415 79),Z3561⟩,⟨Z928,(R (R u100 Z1870 100) u116 116),Z2700,Z3915⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4094,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1171 85),(R u121 Z2106 121),(R u121 Z2981 121)⟩,⟨Z469,Z1496,(R u101 Z2304 101),Z3321⟩,⟨(R u79 (R Z771 u75 75) 79),(R u101 (R u65 Z1692 65) 101),Z2475,Z3642⟩,⟨(R u91 Z980 91),(R u37 Z1906 37),Z2770,Z3938⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4127,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1225,Z2164,Z3105⟩,⟨Z499,Z1537,(R Z2353 u14 14),Z3425⟩,⟨(R u79 Z808 79),Z1755,Z2560,Z3742⟩,⟨(R u21 Z1049 21),Z1958,(R u63 Z2824 63),(R Z4019 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4025 u20 20),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1060 85),(R u37 Z1970 37),(R u56 Z2860 56)⟩,⟨⟨(R u78 Z287 78),Z4134,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u57 Z1245 57),Z2169,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u78 Z504 78),(R u78 Z1542 78),(R u78 Z2359 78),Z3443⟩,⟨(R u79 Z813 79),Z1785,(R (R Z2567 u58 58) u178 178),Z3753⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4045,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1105 85),Z2011,(R u57 Z2927 57)⟩,⟨⟨Z373,Z4158,Z373,Z373⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2250,Z3204⟩,⟨(R Z613 u75 75),(R u91 (R u79 Z1596 79) 91),Z2383,Z3522⟩,⟨Z903,(R u100 Z1846 100),(R (R Z2620 u59 59) u179 179),Z3901⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4083,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1143 21),Z2064,(R u121 Z2943 121)⟩,⟨(R u1 Z417 1),Z1447,(R u100 Z2266 100),Z3303⟩,⟨(R u78 Z709 78),(R Z1653 u92 92),Z2435,Z3606⟩,⟨(R Z934 u81 81),(R u101 Z1889 101),(R u101 (R u85 Z2736 85) 101),Z3925⟩⟩,⟨⟨⟨Z173,Z4114,Z173,Z173⟩,Z1196,Z2126,(R u121 (R u91 Z3029 91) 121)⟩,⟨(R Z480 u14 14),Z1511,Z2325,Z3327⟩,⟨Z777,Z1729,Z2486,Z3661⟩,⟨Z1021,(R u37 Z1913 37),Z2798,Z3990⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4029 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1068 85),(R Z1983 u167 167),(R u56 Z2869 56)⟩,⟨⟨(R Z296 u69 69),Z4139,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1268 121),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3155 u127 127)⟩,⟨Z521,(R u78 Z1546 78),Z2366,Z3488⟩,⟨(R u78 Z817 78),(R u100 Z1796 100),(R Z2589 u116 116),Z3769⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4066,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1109 85),Z2026,(R u121 Z2931 121)⟩,⟨Z382,(R Z1336 u92 92),(R u100 Z2254 100),Z3208⟩,⟨(R Z617 u92 92),Z1614,(R u63 Z2390 63),Z3546⟩,⟨Z921,(R u100 Z1857 100),(R Z2644 u116 116),Z3907⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4087,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1157 85),(R u57 Z2076 57),(R u121 Z2974 121)⟩,⟨(R u65 Z437 65),(R u21 Z1458 21),Z2272,(R (R Z3312 u120 120) u127 127)⟩,⟨(R u78 Z719 78),(R Z1657 u92 92),Z2450,Z3611⟩,⟨(R u91 Z967 91),(R u101 Z1894 101),Z2753,Z3930⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4118,(R u100 Z177 100),(R u100 Z177 100)⟩,(R Z1203 u20 20),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3052⟩,⟨Z489,(R Z1524 u14 14),Z2335,Z3353⟩,⟨Z797,(R Z1735 u36 36),Z2511,Z3668⟩,⟨(R Z1038 u116 116),(R u101 Z1936 101),Z2806,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4036,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1077 21),(R u101 Z1988 101),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨(R u79 Z334 79),Z4145,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u121 Z1280 121),Z2197,Z3178⟩,⟨Z566,(R u63 Z1562 63),(R u78 Z2370 78),Z3496⟩,⟨Z822,(R u100 Z1800 100),(R Z2593 u116 116),Z3817⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4071,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1128,(R u100 Z2042 100),(R u121 Z2935 121)⟩,⟨Z401,(R Z1340 u92 92),(R u100 Z2258 100),(R u63 Z3226 63)⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R Z1630 u64 64) u160 160),Z2409,Z3557⟩,⟨Z925,(R (R u100 Z1867 100) u116 116),Z2649,Z3911⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4091,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1168 85),(R u121 Z2096 121),(R u121 Z2978 121)⟩,⟨Z459,(R u85 Z1481 85),(R u37 Z2287 37),Z3317⟩,⟨(R u79 Z760 79),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3635⟩,⟨(R u91 Z971 91),(R u101 Z1901 101),(R u56 Z2767 56),Z3934⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4124,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1219,Z2156,(R (R Z3102 u92 92) u116 116)⟩,⟨(R u78 Z496 78),(R u78 Z1532 78),Z2346,Z3388⟩,⟨(R u79 (R u78 Z805 78) 79),(R u100 Z1752 100),Z2548,Z3696⟩,⟨(R u21 Z1044 21),(R u101 Z1940 101),(R u63 (R u56 Z2814 56) 63),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4041,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1083 21),(R u101 Z1998 101),(R u57 Z2923 57)⟩,⟨⟨(R Z349 u69 69),Z4151,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1296,(R Z2219 u75 75),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u91 Z1584 91),(R u78 Z2374 78),Z3506⟩,⟨(R u21 (R u1 Z849 1) 21),Z1810,(R (R Z2615 u59 59) u179 179),Z3868⟩⟩,⟨⟨⟨Z87,Z4076,Z87,Z87⟩,(R u21 Z1132 21),(R u100 Z2050 100),(R u121 Z2939 121)⟩,⟨Z406,(R (R u91 (R Z1390 u75 75) 91) u92 92),Z2262,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z702 78),Z1641,(R u79 Z2417 79),Z3598⟩,⟨Z929,(R u37 Z1873 37),(R u37 (R u21 Z2710 21) 37),Z3916⟩⟩,⟨⟨⟨Z141,Z4097,Z141,Z141⟩,Z1180,(R u121 Z2109 121),(R u121 Z2982 121)⟩,⟨Z473,Z1500,(R u101 Z2307 101),Z3322⟩,⟨(R u79 (R Z772 u75 75) 79),(R u101 (R u65 Z1698 65) 101),Z2482,Z3644⟩,⟨Z981,(R u37 Z1907 37),Z2771,(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4128,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1230 u120 120),Z2165,(R u63 (R u57 Z3106 57) 63)⟩,⟨Z500,(R u78 Z1538 78),(R Z2354 u14 14),Z3427⟩,⟨(R u79 Z809 79),Z1758,(R (R Z2562 u58 58) u178 178),Z3746⟩,⟨(R u21 Z1050 21),(R u37 Z1959 37),Z2851,(R Z4020 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4026 u20 20),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1062 85),(R u37 Z1971 37),(R u56 Z2862 56)⟩,⟨⟨(R u78 Z288 78),Z4135,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u57 Z1254 57),Z2170,(R u121 Z3137 121)⟩,⟨Z505,(R u78 Z1543 78),Z2361,Z3445⟩,⟨(R u78 Z814 78),(R Z1786 u36 36),Z2574,Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4047,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1106 85),(R u56 Z2019 56),(R u57 Z2928 57)⟩,⟨⟨(R Z374 u136 136),Z4159,(R Z374 u136 136),(R Z374 u136 136)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u100 Z2251 100),Z3205⟩,⟨(R (R Z614 u75 75) u92 92),Z1606,(R u63 Z2385 63),Z3524⟩,⟨(R Z904 u20 20),(R u100 Z1849 100),Z2639,Z3903⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4084,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1144 21),(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨(R u1 Z420 1),(R u21 Z1449 21),(R u100 Z2267 100),Z3306⟩,⟨(R u78 Z715 78),(R Z1654 u92 92),Z2437,Z3608⟩,⟨Z936,(R u101 Z1890 101),(R u101 (R u85 Z2742 85) 101),Z3926⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4115,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u56 Z1197 56),Z2135,(R u121 Z3039 121)⟩,⟨(R Z481 u14 14),Z1513,Z2329,Z3328⟩,⟨Z794,Z1730,Z2487,Z3663⟩,⟨Z1027,(R u101 Z1932 101),Z2799,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4031 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1073 85),(R u101 Z1985 101),(R u56 Z2875 56)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4141,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u121 Z1271 121),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3158⟩,⟨(R (R Z533 u15 15) u27 27),Z1548,Z2367,Z3489⟩,⟨(R u78 Z818 78),(R u100 Z1797 100),(R Z2590 u116 116),Z3773⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4068,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1110 85),(R u56 Z2027 56),(R u121 Z2932 121)⟩,⟨Z391,(R Z1337 u92 92),Z2255,Z3209⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1620,(R u63 Z2394 63),Z3550⟩,⟨Z922,(R u100 Z1859 100),(R Z2645 u116 116),Z3908⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4088,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1159 85),(R u57 Z2080 57),(R u121 Z2975 121)⟩,⟨(R u65 Z441 65),(R u21 Z1462 21),(R u37 Z2278 37),(R Z3313 u127 127)⟩,⟨(R u78 Z720 78),(R Z1658 u92 92),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3612⟩,⟨Z968,(R u101 Z1895 101),(R u56 Z2764 56),Z3931⟩⟩,⟨⟨⟨Z179,Z4119,Z179,Z179⟩,Z1213,(R (R Z2142 u58 58) u170 170),(R Z3099 u116 116)⟩,⟨(R u78 Z491 78),Z1527,Z2340,Z3357⟩,⟨(R (R Z799 u14 14) u15 15),(R u100 Z1749 100),(R u121 Z2516 121),Z3670⟩,⟨(R (R Z1039 u92 92) u116 116),(R u101 Z1937 101),(R u63 (R u56 Z2811 56) 63),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4037,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1078 21),(R u101 Z1995 101),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨⟨(R u79 Z335 79),Z4146,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1288,Z2198,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z567,(R (R Z1574 u15 15) u27 27),(R u78 Z2371 78),Z3500⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1801 100),Z2594,Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4072,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1129,(R u100 Z2044 100),(R u121 Z2936 121)⟩,⟨Z403,(R u91 Z1385 91),Z2259,(R u63 Z3227 63)⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u79 Z2412 79),Z3559⟩,⟨Z926,(R (R u100 Z1868 100) u116 116),(R u56 Z2652 56),Z3912⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4092,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1169 85),(R u121 Z2100 121),(R u121 Z2979 121)⟩,⟨Z462,(R u85 Z1487 85),(R u37 Z2290 37),Z3318⟩,⟨(R u79 Z765 79),(R u37 (R u1 Z1677 1) 37),Z2467,Z3639⟩,⟨Z972,(R u101 (R Z1904 u69 69) 101),(R u56 Z2768 56),Z3935⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4125,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1220,Z2158,(R (R Z3103 u92 92) u116 116)⟩,⟨(R u78 Z497 78),Z1533,(R Z2351 u14 14),Z3412⟩,⟨(R u79 (R u78 Z806 78) 79),(R u100 Z1753 100),Z2551,Z3697⟩,⟨(R u21 Z1045 21),(R u101 Z1941 101),(R u63 (R u56 Z2815 56) 63),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4042,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1085 21),(R u101 Z1999 101),(R u57 Z2924 57)⟩,⟨⟨Z353,Z4152,Z353,Z353⟩,Z1305,(R Z2220 u75 75),Z3186⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u91 (R u79 Z1585 79) 91),(R u78 Z2375 78),Z3517⟩,⟨Z883,Z1811,(R (R Z2616 u59 59) u179 179),Z3895⟩⟩,⟨⟨⟨Z88,Z4077,Z88,Z88⟩,(R u21 Z1133 21),Z2052,(R u121 Z2940 121)⟩,⟨(R u1 Z408 1),(R (R u91 (R Z1391 u75 75) 91) u92 92),(R u100 Z2263 100),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z703 78),Z1642,(R u79 Z2421 79),Z3602⟩,⟨(R Z930 u81 81),(R u37 Z1875 37),(R u37 (R u21 Z2716 21) 37),Z3920⟩⟩,⟨⟨⟨Z146,Z4098,Z146,Z146⟩,Z1182,Z2112,Z2998⟩,⟨Z474,Z1501,(R u101 Z2311 101),Z3323⟩,⟨(R u79 (R Z773 u75 75) 79),(R u101 (R u65 Z1703 65) 101),Z2483,Z3645⟩,⟨(R u91 Z982 91),(R u37 Z1908 37),Z2778,Z3983⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4130,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1232 u120 120),Z2166,(R u57 Z3111 57)⟩,⟨Z501,Z1539,(R Z2355 u14 14),Z3428⟩,⟨(R u79 Z810 79),Z1763,(R (R Z2563 u58 58) u178 178),Z3747⟩,⟨(R u21 Z1053 21),(R u37 Z1960 37),(R (R Z2853 u120 120) u127 127),(R Z4021 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4027 u20 20),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1064 85),(R u37 Z1972 37),(R u56 Z2863 56)⟩,⟨⟨(R u78 Z290 78),Z4136,(R u78 Z290 78),(R u78 Z290 78)⟩,(R Z1256 u27 27),Z2181,(R u121 Z3138 121)⟩,⟨Z509,Z1544,(R u78 Z2362 78),Z3471⟩,⟨(R u78 Z815 78),(R Z1787 u36 36),Z2586,Z3757⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4048,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1107 85),(R u56 Z2021 56),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z376 u136 136),Z4165,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1331,Z2252,Z3206⟩,⟨(R (R Z615 u75 75) u92 92),Z1608,Z2387,Z3525⟩,⟨(R Z906 u20 20),(R u100 Z1851 100),(R Z2641 u116 116),Z3904⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4085,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1154 u151 151),(R u57 Z2070 57),(R u121 Z2945 121)⟩,⟨(R u1 Z421 1),(R u21 Z1452 21),Z2268,Z3309⟩,⟨(R u78 Z717 78),(R Z1655 u92 92),Z2439,Z3609⟩,⟨Z955,(R u101 Z1891 101),(R u101 (R u85 Z2745 85) 101),Z3927⟩⟩,⟨⟨⟨Z175,Z4116,Z175,Z175⟩,(R u56 Z1198 56),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u78 Z486 78),Z1515,Z2330,Z3351⟩,⟨Z795,Z1732,Z2488,Z3665⟩,⟨(R Z1036 u92 92),(R u101 Z1933 101),(R Z2802 u120 120),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4032 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1986 101),(R u56 Z2878 56)⟩,⟨⟨(R u79 Z331 79),Z4142,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u121 (R u91 Z1274 91) 121),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3166⟩,⟨(R (R Z538 u15 15) u27 27),Z1553,(R u78 Z2368 78),Z3491⟩,⟨(R u78 Z819 78),(R u100 Z1798 100),(R Z2591 u116 116),Z3810⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4069,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1111 85),(R u56 Z2031 56),(R u121 Z2933 121)⟩,⟨Z395,(R Z1338 u92 92),Z2256,Z3210⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u63 Z2399 63),Z3551⟩,⟨Z923,(R (R u100 Z1865 100) u116 116),Z2646,Z3909⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4089,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u85 Z1166 85),Z2086,(R u121 Z2976 121)⟩,⟨(R u65 Z450 65),(R Z1470 u157 157),(R u37 Z2281 37),(R (R Z3314 u120 120) u127 127)⟩,⟨(R u78 Z721 78),Z1659,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3613⟩,⟨Z969,(R u101 Z1896 101),(R u56 Z2765 56),Z3932⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4121,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1214,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3100 u92 92) u116 116)⟩,⟨(R u78 Z492 78),(R u78 Z1529 78),Z2341,Z3359⟩,⟨(R (R Z801 u14 14) u15 15),(R u100 Z1750 100),Z2541,Z3689⟩,⟨(R (R Z1040 u92 92) u116 116),(R u101 Z1938 101),(R u56 Z2812 56),Z4005⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4039,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1080 21),(R u101 Z1996 101),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨(R u79 Z343 79),Z4148,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1293,Z2217,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z576,(R u91 Z1580 91),Z2372,Z3501⟩,⟨(R u21 (R u1 Z842 1) 21),Z1808,Z2600,Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4073,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1130 21),Z2046,(R u121 Z2937 121)⟩,⟨Z404,(R (R u91 (R Z1388 u75 75) 91) u92 92),(R u100 Z2260 100),(R u63 Z3231 63)⟩,⟨(R u78 Z650 78),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2413,Z3560⟩,⟨Z927,(R (R u100 Z1869 100) u116 116),(R u56 Z2658 56),Z3913⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4093,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1170 85),(R u121 Z2102 121),(R u121 Z2980 121)⟩,⟨Z463,(R u85 Z1488 85),(R Z2299 u173 173),Z3319⟩,⟨(R u79 Z766 79),(R u37 (R u1 Z1678 1) 37),Z2470,Z3641⟩,⟨(R u91 Z979 91),Z1905,(R u56 Z2769 56),Z3937⟩⟩,⟨⟨⟨Z184,Z4126,Z184,Z184⟩,Z1222,Z2162,(R (R Z3104 u92 92) u116 116)⟩,⟨(R u78 Z498 78),(R u78 Z1536 78),(R Z2352 u14 14),Z3424⟩,⟨(R u79 (R u78 Z807 78) 79),(R u100 Z1754 100),Z2557,Z3701⟩,⟨(R u21 Z1046 21),Z1957,(R u63 Z2823 63),(R Z4017 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4043,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1103 85),(R u101 Z2000 101),(R u57 Z2925 57)⟩,⟨⟨Z370,Z4156,Z370,Z370⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2221 u75 75),Z3198⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u79 Z1587 79),Z2376,Z3519⟩,⟨Z900,Z1817,(R (R Z2618 u59 59) u179 179),Z3898⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4081,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1140 21),(R u100 Z2055 100),(R u121 Z2941 121)⟩,⟨(R u1 Z414 1),(R (R u91 (R Z1392 u75 75) 91) u92 92),(R u100 Z2264 100),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z705 78),Z1647,(R u79 Z2426 79),Z3603⟩,⟨(R Z932 u81 81),(R u37 Z1879 37),(R u37 (R u21 Z2719 21) 37),(R Z3922 u20 20)⟩⟩,⟨⟨⟨Z152,Z4099,Z152,Z152⟩,(R u56 Z1191 56),Z2117,(R u121 Z3027 121)⟩,⟨Z475,Z1504,(R u101 Z2317 101),Z3325⟩,⟨(R u79 Z774 79),(R u101 (R u65 Z1704 65) 101),Z2484,Z3649⟩,⟨(R Z985 u81 81),(R u37 Z1910 37),Z2796,Z3987⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z4131,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1235,Z2167,(R u57 Z3112 57)⟩,⟨(R u78 Z502 78),(R u78 Z1540 78),Z2356,Z3430⟩,⟨(R u79 Z811 79),Z1765,(R (R Z2565 u58 58) u178 178),Z3749⟩,⟨(R u21 Z1057 21),(R u37 Z1961 37),(R (R Z2854 u120 120) u127 127),(R Z4023 u20 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
