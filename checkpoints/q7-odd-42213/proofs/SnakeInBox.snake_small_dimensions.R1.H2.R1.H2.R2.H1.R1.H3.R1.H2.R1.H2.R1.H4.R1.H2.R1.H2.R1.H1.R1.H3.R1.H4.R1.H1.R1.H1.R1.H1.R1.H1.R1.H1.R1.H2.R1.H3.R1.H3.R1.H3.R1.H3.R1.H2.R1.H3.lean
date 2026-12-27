import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s2755665 : Store4 := (node (node (node (node (node (lf 57349) (lf 33538661834773) (lf 139103322218715) (lf 3211631)) (node (lf 26939175837705) (lf 17114341567) (lf 59930162274341) (lf 117659824472116)) (node (lf 999903581619568790) (lf 7047012361) (lf 17114718439) (lf 126459138850916)) (node (lf 8560118005452542083208) (lf 15101206673) (lf 3326211) (lf 8560118005452542083208))) (node (node (lf 2483101701) (lf 12953526453) (lf 69825364451415) (lf 125353990062096)) (node (lf 1220629) (lf 35738289143840) (lf 130857454854310) (lf 12885778496)) (node (lf 1335331) (lf 1794253) (lf 679987) (lf 17047576702)) (node (lf 3288703013) (lf 1761367) (lf 3309863) (lf 3288703013))) (node (node (lf 1543626759) (lf 35738222026805) (lf 17114587355) (lf 14228414548)) (node (lf 117110136283283) (lf 1630403) (lf 136904835916005) (lf 1925187)) (node (lf 88255274378863047984037892) (lf 14832771277) (lf 8523849851) (lf 88255274378863047984037892)) (node (lf 4228243495) (lf 136904298930391) (lf 3309887) (lf 4228243495))) (node (node (lf 1140924421) (lf 106115557187765) (lf 123710025179297) (lf 11274838056)) (node (lf 2147663892) (lf 5839118407) (lf 1941613) (lf 139652204838996)) (node (lf 15503532199) (lf 14027448519) (lf 69827176546366) (lf 15503532199)) (node (lf 11879702673) (lf 68725987057755) (lf 3162451) (lf 11879702673)))) (node (node (node (lf 548883) (lf 29140413874196) (lf 139103322218701) (lf 3342703)) (node (lf 7674638247921714299016) (lf 1564859) (lf 486445941139210276) (lf 12080472116)) (node (lf 532513) (lf 57179302821896) (lf 9372022478413690945710) (lf 138553766936676)) (node (lf 876589) (lf 5704933395) (lf 3277079) (lf 876589))) (node (node (lf 4630814725) (lf 16711688377) (lf 12913288357382577635406) (lf 138548129792016)) (node (lf 5704425491) (lf 7121298999747529801888) (lf 1908841) (lf 139650862661696)) (node (lf 811043) (lf 1925327) (lf 2040021) (lf 811043)) (node (lf 3020201997) (lf 51682885648406) (lf 3244331) (lf 3020201997))) (node (node (lf 11208302727) (lf 68723570860085) (lf 17114587343) (lf 15301640227)) (node (lf 5838659591) (lf 6778691653) (lf 136904835915945) (lf 16912449603)) (node (lf 125905692598437) (lf 15906611405) (lf 8523833403) (lf 125905692598437)) (node (lf 11745419407) (lf 136354476007636) (lf 3293509) (lf 11745419407))) (node (node (lf 139273) (lf 139101174472877) (lf 8302034753247350751392) (lf 123156577386536)) (node (lf 1270064576834265106) (lf 6912794631) (lf 13429788191944845393964) (lf 14362173526)) (node (lf 8486285992611741450374) (lf 13893165199) (lf 17114710238) (lf 8486285992611741450374)) (node (lf 106114751766673) (lf 8389369947) (lf 3293535) (lf 106114751766673)))) (node (node (node (lf 1597573) (lf 12819308711) (lf 1135028616763703500) (lf 10939924496)) (node (lf 1543675923) (lf 2089151) (lf 495453140528414790) (lf 139650057355316)) (node (lf 6510092321) (lf 745549) (lf 130857723101360) (lf 136354877866086)) (node (lf 876603) (lf 1744981) (lf 3227941) (lf 876603))) (node (node (lf 11074117765) (lf 1116998273120764072) (lf 123710025162959) (lf 12080021539)) (node (lf 696341) (lf 869299194036617376) (lf 8121032807) (lf 14362894422)) (node (lf 29140078370853) (lf 1679437) (lf 2072757) (lf 29140078370853)) (node (lf 15906250925) (lf 119311441649815) (lf 3178801) (lf 15906250925))) (node (node (lf 11208417415) (lf 68723839311925) (lf 53332689952801) (lf 1335403)) (node (lf 14429642899) (lf 55531042021381) (lf 1117020816129425576) (lf 117661971955796)) (node (lf 8412526040113556504708) (lf 6376005711) (lf 68727664902204) (lf 8412526040113556504708)) (node (lf 35737416605737) (lf 8255152219) (lf 3162443) (lf 35737416605737))) (node (node (lf 92368171745412) (lf 69823350956079) (lf 1013430876934635680) (lf 15771959336)) (node (lf 6241394709) (lf 127008023109831) (lf 16980484301) (lf 139652339056726)) (node (lf 468400752277372964) (lf 5436465169) (lf 140203706269886) (lf 468400752277372964)) (node (lf 12953460905) (lf 68725987057741) (lf 3309923) (lf 12953460905)))) (node (node (node (lf 1597587) (lf 12752191638) (lf 69825498701915) (lf 9664225296)) (node (lf 5570224147) (lf 35738356162593) (lf 495452590436827174) (lf 117660629778496)) (node (lf 12953329809) (lf 876635) (lf 1007699) (lf 16644923512)) (node (lf 1925293) (lf 50583239802900) (lf 3162407) (lf 1925293))) (node (node (lf 1105927) (lf 4228341811) (lf 15101321423) (lf 548899)) (node (lf 3556941829) (lf 581699) (lf 66527500738601) (lf 15302418532)) (node (lf 55528088969221) (lf 6241755205) (lf 2039929) (lf 55528088969221)) (node (lf 1433647) (lf 999917878962077846) (lf 3277107) (lf 1433647))) (node (node (lf 1140924423) (lf 4094074925) (lf 53332622934048) (lf 16912769148)) (node (lf 2214780949) (lf 954875284410613892) (lf 876643) (lf 14227955796)) (node (lf 10846892702916925472774) (lf 5302181903) (lf 2089087) (lf 10846892702916925472774)) (node (lf 11215908654132681342992) (lf 14832853147) (lf 3293515) (lf 11215908654132681342992))) (node (node (lf 9731956871) (lf 12953575611) (lf 59930162520133) (lf 105565196386356)) (node (lf 414348759649124364) (lf 5436399685) (lf 69826438291535) (lf 15772418144)) (node (lf 101716168319113) (lf 15101206735) (lf 3227907) (lf 101716168319113)) (node (lf 3557187603) (lf 6241820749) (lf 3244397) (lf 3557187603))))) (node (node (node (node (lf 286727) (lf 33538661720085) (lf 139103053766869) (lf 3244399)) (node (lf 44533509529617) (lf 12953575599) (lf 486445941139456068) (lf 123157382692916)) (node (lf 999903581619536014) (lf 5436383241) (lf 16040911055) (lf 15301697636)) (node (lf 8560118009301034123400) (lf 1008921229322190992) (lf 3350935) (lf 8560118009301034123400))) (node (node (lf 4630585349) (lf 12416622761) (lf 69825364418639) (lf 126453501706256)) (node (lf 172051) (lf 35738289045536) (lf 127558852591782) (lf 15772155968)) (node (lf 303139) (lf 1925325) (lf 67076786634802) (lf 138555109113976)) (node (lf 4094042157) (lf 47834326425623) (lf 3326247) (lf 4094042157))) (node (node (lf 2617434119) (lf 4362575931) (lf 140202699579599) (lf 14362001443)) (node (lf 98966046916740) (lf 1613893) (lf 128108608659625) (lf 1597547)) (node (lf 88255274414894044026257412) (lf 15906513101) (lf 8389615707) (lf 88255274414894044026257412)) (node (lf 7449468967) (lf 136904298930389) (lf 3326271) (lf 7449468967))) (node (node (lf 2751537157) (lf 139101174472891) (lf 123709890961617) (lf 13087604776)) (node (lf 1476558856) (lf 6912860231) (lf 68726792429645) (lf 123159664394326)) (node (lf 127004935774343) (lf 14966989007) (lf 69827176415294) (lf 127004935774343)) (node (lf 106114751766697) (lf 6510321755) (lf 3227987) (lf 106114751766697)))) (node (node (node (lf 9518817198302440767492) (lf 32988905898004) (lf 139103053717709) (lf 3252619)) (node (lf 7674638256168252850312) (lf 17114325179) (lf 1062977070777794724) (lf 15772057652)) (node (lf 794657) (lf 57179973926920) (lf 130857723298000) (lf 139653278580836)) (node (lf 385059) (lf 6107619411) (lf 3326231) (lf 385059))) (node (node (lf 10000343173) (lf 16711622825) (lf 123710025195735) (lf 139647641436176)) (node (lf 46732801122323) (lf 869299194305118384) (lf 66527500755045) (lf 14227767363)) (node (lf 1351843) (lf 1794243) (lf 2039989) (lf 1351843)) (node (lf 7315234853) (lf 47834259308566) (lf 3260715) (lf 7315234853))) (node (node (lf 13355786375) (lf 8389107771) (lf 1843297) (lf 15302156388)) (node (lf 1252047976952643590) (lf 5704818693) (lf 16712016101) (lf 16913031292)) (node (lf 99517145063557) (lf 14832738445) (lf 2072701) (lf 99517145063557)) (node (lf 1450033) (lf 1794139) (lf 3342661) (lf 1450033))) (node (node (lf 2751602697) (lf 1135011022429913260) (lf 1013431976714764448) (lf 125355600674856)) (node (lf 14698111123) (lf 56630687948871) (lf 16980484325) (lf 15772336214)) (node (lf 1384489) (lf 16040845519) (lf 17114710206) (lf 1384489)) (node (lf 12953460909) (lf 53332555767885) (lf 3318163) (lf 12953460909)))) (node (node (node (lf 1335431) (lf 12416508055) (lf 1135030266232471756) (lf 92368640737296)) (node (lf 5570207763) (lf 1581121) (lf 495453140528414758) (lf 12885450816)) (node (lf 4362346513) (lf 647235) (lf 130857454665904) (lf 138553901154406)) (node (lf 10994736881380318609442) (lf 51132995624981) (lf 3260709) (lf 10994736881380318609442))) (node (node (lf 13221601413) (lf 1531963) (lf 140202833862871) (lf 12080930868)) (node (lf 3556941829) (lf 869298094524989600) (lf 66527500754985) (lf 15033172035)) (node (lf 55528357437477) (lf 5436448837) (lf 1876181) (lf 55528357437477)) (node (lf 12684992677) (lf 122060287959238) (lf 3211569) (lf 12684992677))) (node (node (lf 13355901063) (lf 4362575917) (lf 53332555735073) (lf 16643981347)) (node (lf 1237127) (lf 97926681115943859833552900) (lf 1925227) (lf 123159530176596)) (node (lf 1368103) (lf 7449747535) (lf 68727664771132) (lf 1368103)) (node (lf 26941055115281) (lf 6376087635) (lf 3195211) (lf 26941055115281))) (node (node (lf 1155085) (lf 1432179870104240174) (lf 6913040483) (lf 136350717116456)) (node (lf 6241624097) (lf 127008023044231) (lf 16980484269) (lf 125359358771296)) (node (lf 468396903785332744) (lf 6510223437) (lf 3162371) (lf 468396903785332744)) (node (lf 11879653521) (lf 6510321741) (lf 3342691) (lf 11879653521)))) (node (node (node (lf 873787397950718084) (lf 12349390998) (lf 53332690001999) (lf 13087408144)) (node (lf 10134659219) (lf 35738221944865) (lf 128108608413863) (lf 123158187999296)) (node (lf 15100813457) (lf 12175328519692063703106) (lf 1007667) (lf 16912449643)) (node (lf 1925307) (lf 46734747664404) (lf 3211559) (lf 1925307))) (node (node (lf 1543577607) (lf 8254906427) (lf 17114603743) (lf 1597475)) (node (lf 5704425477) (lf 680003) (lf 7047258153) (lf 15435874371)) (node (lf 55528894341157) (lf 7315497029) (lf 16712016057) (lf 55528894341157)) (node (lf 3288719399) (lf 122060220711062) (lf 3309875) (lf 3288719399))) (node (node (lf 2751537159) (lf 68723570810925) (lf 53332622835744) (lf 17046986878)) (node (lf 1543675913) (lf 1026932878448541828) (lf 1007723) (lf 15772319828)) (node (lf 10847144907794593103878) (lf 7449862223) (lf 69827243663455) (lf 10847144907794593103878)) (node (lf 106114751783081) (lf 122060556427418) (lf 3342667) (lf 106114751783081))) (node (node (lf 11745239183) (lf 140200686117051) (lf 59930162520101) (lf 12080144436)) (node (lf 414364153214615572) (lf 7047012421) (lf 69826438291503) (lf 136354475212896)) (node (lf 6789194545579406164104) (lf 123709085573265) (lf 3252619) (lf 6789194545579406164104)) (node (lf 11289668610479358230546) (lf 8389369941) (lf 3309933) (lf 11289668610479358230546))))) (node (node (node (node (lf 548871) (lf 32988906012708) (lf 123709890928845) (lf 3285391)) (node (lf 2951623176328392572936) (lf 140200686117039) (lf 486445941139456036) (lf 125356405981236)) (node (lf 1318945) (lf 7046995977) (lf 17114718415) (lf 15772450916)) (node (lf 8560118009301034107016) (lf 5839167571) (lf 3244301) (lf 8560118009301034107016))) (node (node (lf 2483200005) (lf 16711622837) (lf 12913153249393756520526) (lf 15771762704)) (node (lf 3556941843) (lf 35738154827808) (lf 1071984270166769830) (lf 136352327729216)) (node (lf 319523) (lf 1695939) (lf 2072825) (lf 139654620758136)) (node (lf 7315267629) (lf 52232641372183) (lf 3162411) (lf 7315267629))) (node (node (lf 4764917767) (lf 68723839311931) (lf 14967038159) (lf 14362632278)) (node (lf 1237015) (lf 5704884293) (lf 16712016103) (lf 16643981379)) (node (lf 99517413531813) (lf 14832738501) (lf 8389615675) (lf 99517413531813)) (node (lf 7449600047) (lf 123159866687700) (lf 3350935) (lf 7449600047))) (node (node (lf 73733) (lf 106115557138605) (lf 123709890896033) (lf 116559507521576)) (node (lf 2147663880) (lf 6912925767) (lf 68726792429613) (lf 125358687682646)) (node (lf 15503581351) (lf 14966972615) (lf 69826371108926) (lf 15503581351)) (node (lf 97318390276241) (lf 68725718605909) (lf 3211615) (lf 97318390276241)))) (node (node (node (lf 1106053) (lf 101716973625493) (lf 1008927827197329612) (lf 3187075)) (node (lf 7674638256168252833928) (lf 1564847) (lf 1892455) (lf 136351522422836)) (node (lf 4362346513) (lf 57179973910536) (lf 130857723297968) (lf 15435915366)) (node (lf 483375) (lf 5839151123) (lf 3244315) (lf 483375))) (node (node (lf 11074084997) (lf 106115288703145) (lf 140202833862875) (lf 11274616867)) (node (lf 172037) (lf 869299194305118368) (lf 7047274597) (lf 14228676692)) (node (lf 1368227) (lf 1925339) (lf 2072805) (lf 1368227)) (node (lf 7315365933) (lf 51682885550102) (lf 3309867) (lf 7315365933))) (node (node (lf 11208351879) (lf 35738221977645) (lf 53332690051153) (lf 15436374118)) (node (lf 1237139) (lf 6778560517) (lf 15638241449) (lf 17046683715)) (node (lf 125906229469349) (lf 1695823) (lf 68726792364093) (lf 125906229469349)) (node (lf 35737416622121) (lf 6376104027) (lf 3211591) (lf 35737416622121))) (node (node (lf 335881) (lf 1564735) (lf 1013431976714698912) (lf 126455112319016)) (node (lf 14698373275) (lf 56630687883271) (lf 15906676941) (lf 136353804124246)) (node (lf 26940786663433) (lf 1712209) (lf 17114579134) (lf 26940786663433)) (node (lf 11879686289) (lf 68725987057749) (lf 3342687) (lf 11879686289)))) (node (node (node (lf 1597575) (lf 12819161239) (lf 1826911) (lf 98965710602256)) (node (lf 1812127763) (lf 35738356260913) (lf 468430992672604198) (lf 13087801408)) (node (lf 6509830161) (lf 876623) (lf 129757943038128) (lf 139653412798566)) (node (lf 1433773) (lf 51132995510293) (lf 3309861) (lf 1433773))) (node (node (lf 11074183301) (lf 4228358203) (lf 15101321431) (lf 12885426211)) (node (lf 5704425477) (lf 1597507) (lf 7047274537) (lf 15033983072)) (node (lf 29139809902597) (lf 6241787981) (lf 1876149) (lf 29139809902597)) (node (lf 12684992653) (lf 122060287959190) (lf 3326257) (lf 12684992653))) (node (node (lf 13356032135) (lf 68723839311917) (lf 53332622934096) (lf 16644333688)) (node (lf 1761431) (lf 125908377247941) (lf 893035) (lf 125358553464916)) (node (lf 56628003282983) (lf 6375989319) (lf 68726725247036) (lf 56628003282983)) (node (lf 35737416572945) (lf 8255168603) (lf 3244363) (lf 35737416572945))) (node (node (lf 9887797121270329483268) (lf 1432213954964701230) (lf 106993846205060452603936802) (lf 138549740404776)) (node (lf 6241296397) (lf 963883583311200390) (lf 9298226494919463764140) (lf 126458870415456)) (node (lf 468400752277372936) (lf 6510223377) (lf 3187075) (lf 468400752277372936)) (node (lf 12953460881) (lf 8389402717) (lf 3178861) (lf 12953460881)))) (node (node (node (lf 1089541) (lf 104465954029718) (lf 69825498701911) (lf 116557896908816)) (node (lf 10403111059) (lf 292768064666468384) (lf 131407143297191) (lf 125357211287616)) (node (lf 15101075617) (lf 1695949) (lf 811091) (lf 16913358972)) (node (lf 1053944579064430754) (lf 50583239688212) (lf 3227943) (lf 1053944579064430754))) (node (node (lf 2617319431) (lf 104466222637210) (lf 140202699612375) (lf 1335363)) (node (lf 5704687637) (lf 811075) (lf 8121032745) (lf 15436636262)) (node (lf 55528894275589) (lf 7315628109) (lf 16711884985) (lf 55528894275589)) (node (lf 4228259887) (lf 123709622509781) (lf 3211583) (lf 4228259887))) (node (node (lf 73735) (lf 8389107765) (lf 53332488618016) (lf 98967321215016)) (node (lf 2214780937) (lf 1026937276495052932) (lf 1941739) (lf 136353669906516)) (node (lf 11745435815) (lf 7449731087) (lf 69827243663423) (lf 11745435815)) (node (lf 106114751783057) (lf 1810525) (lf 3178833) (lf 106114751783057))) (node (node (lf 13892722831) (lf 12953575599) (lf 55531981545509) (lf 13087703092)) (node (lf 10805797015) (lf 4765294601) (lf 13503516619794991923246) (lf 138553498501216)) (node (lf 8560118009301034123428) (lf 15101206733) (lf 3260675) (lf 8560118009301034123428)) (node (lf 1482805) (lf 8389369933) (lf 3342701) (lf 1482805))))) (node (node (node (node (lf 286739) (lf 32988906012692) (lf 139103322218709) (lf 3309935)) (node (lf 114909770817677) (lf 17114341567) (lf 468429893160960036) (lf 126455917625396)) (node (lf 270353) (lf 57179973926980) (lf 17114718383) (lf 136354743648356)) (node (lf 483373) (lf 6107603027) (lf 3162391) (lf 483373))) (node (node (lf 4630683653) (lf 12953526441) (lf 12913288357932669026382) (lf 136349106503696)) (node (lf 5704425491) (lf 106115691421857) (lf 130857387475110) (lf 138551351017536)) (node (lf 417827) (lf 1794255) (lf 2040037) (lf 139654889193596)) (node (lf 4094009381) (lf 51682885648454) (lf 3195179) (lf 4094009381))) (node (node (lf 4765048839) (lf 4094124085) (lf 17114587351) (lf 15033720928)) (node (lf 5838659603) (lf 6778626117) (lf 15638257833) (lf 16644595832)) (node (lf 95119098552453) (lf 13758931085) (lf 8523833435) (lf 95119098552453)) (node (lf 11879702695) (lf 136354006221012) (lf 3227973) (lf 11879702695))) (node (node (lf 2751602697) (lf 139101174472885) (lf 1013431976714764496) (lf 117659019165736)) (node (lf 2147647496) (lf 5839052807) (lf 13429720636300764741676) (lf 126458199326806)) (node (lf 15503515783) (lf 16040714439) (lf 572024230268092478) (lf 15503515783)) (node (lf 11879686313) (lf 6241869909) (lf 3277151) (lf 11879686313)))) (node (node (node (lf 1335429) (lf 846777897163456660) (lf 1135030266232520916) (lf 3219847)) (node (lf 1204243) (lf 17114325167) (lf 61029808136231) (lf 138550545711156)) (node (lf 6509830161) (lf 630851) (lf 1071986469257216176) (lf 15772467302)) (node (lf 876591) (lf 102157552558725185994768402) (lf 3178789) (lf 876591))) (node (node (lf 13221568645) (lf 136902151184553) (lf 15101321435) (lf 11275624488)) (node (lf 434197) (lf 869299194305052832) (lf 57731273498665) (lf 14362001475)) (node (lf 1351717) (lf 1053962173398220994) (lf 2072789) (lf 1351717)) (node (lf 11879686309) (lf 122610110881991) (lf 3326251) (lf 11879686309))) (node (node (lf 13355835527) (lf 4362575925) (lf 53332690051105) (lf 1925155)) (node (lf 14429642899) (lf 55531042086981) (lf 16712016041) (lf 17047249022)) (node (lf 8412526037914533249156) (lf 5436465223) (lf 68727664902236) (lf 8412526037914533249156)) (node (lf 26941189333009) (lf 6241869907) (lf 3227975) (lf 26941189333009))) (node (node (lf 92918464454789) (lf 69823350956091) (lf 1013431976446263456) (lf 11275165736)) (node (lf 4093911061) (lf 98531217821735768159698950) (lf 15906676909) (lf 138552827412566)) (node (lf 26940786647049) (lf 6510223439) (lf 140203706269886) (lf 26940786647049)) (node (lf 106114751733905) (lf 6510321749) (lf 3162467) (lf 106114751733905)))) (node (node (node (lf 1335443) (lf 12752191654) (lf 53332690034775) (lf 105562780467216)) (node (lf 3422740499) (lf 35738356260897) (lf 495453140528185382) (lf 116561118134336)) (node (lf 6510092321) (lf 745539) (lf 1007715) (lf 16643981419)) (node (lf 1417379) (lf 50583239802948) (lf 3326245) (lf 1417379))) (node (node (lf 13221798021) (lf 4094124083) (lf 140202833862863) (lf 12886237248)) (node (lf 5704687637) (lf 565315) (lf 8121032805) (lf 15301640259)) (node (lf 55528894308389) (lf 7315529805) (lf 1745077) (lf 55528894308389)) (node (lf 8707709976289488437388) (lf 118761685827734) (lf 3227955) (lf 8707709976289488437388))) (node (node (lf 1122313) (lf 8389140541) (lf 436900847076114464) (lf 16912449571)) (node (lf 14429642887) (lf 117111747289221) (lf 909419) (lf 126458065109076)) (node (lf 56627600613383) (lf 7449731143) (lf 139104060407996) (lf 56627600613383)) (node (lf 11215841098488869093392) (lf 14967087323) (lf 3260747) (lf 11215841098488869093392))) (node (node (lf 112161729912964) (lf 12953575611) (lf 1876069) (lf 139649252048936)) (node (lf 270233571573268492) (lf 1035941177349128326) (lf 1957999) (lf 15033262176)) (node (lf 468400752277356552) (lf 12396644407632502292496) (lf 3195139) (lf 468400752277356552)) (node (lf 3959857203) (lf 68725718556749) (lf 3195245) (lf 3959857203)))) (node (node (node (lf 1409359877) (lf 12752044182) (lf 69825498701903) (lf 117657408552976)) (node (lf 84672462880915) (lf 35738289143856) (lf 130857454854342) (lf 126456722931776)) (node (lf 123708011454609) (lf 1679555) (lf 811059) (lf 17046683755)) (node (lf 1417261) (lf 990910679573102740) (lf 3260711) (lf 1417261))) (node (node (lf 4764803079) (lf 1548349) (lf 14967070935) (lf 14227767331)) (node (lf 46732801122309) (lf 1614019) (lf 15638257893) (lf 876611)) (node (lf 88253503491431971867082756) (lf 14027432133) (lf 136904768684216) (lf 88253503491431971867082756)) (node (lf 7449485359) (lf 136903762043093) (lf 3277119) (lf 7449485359))) (node (node (lf 2751537159) (lf 8389107757) (lf 123710025212121) (lf 105564391079976)) (node (lf 17593662603272) (lf 1630279) (lf 1958123) (lf 138552693194836)) (node (lf 11342766215) (lf 4058707078566841466894) (lf 69827176546398) (lf 11342766215)) (node (lf 12953460911) (lf 53332555817045) (lf 3211601) (lf 12953460911))) (node (node (lf 927837190414786694) (lf 1581247) (lf 57731139018789) (lf 116560312827956)) (node (lf 14966595727) (lf 5436399625) (lf 13503584176538449985582) (lf 139653010145376)) (node (lf 8560081976655523119240) (lf 123709085556881) (lf 3293443) (lf 8560081976655523119240)) (node (lf 33538661834789) (lf 123709890978005) (lf 3162479) (lf 33538661834789))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x158a394c2e5074d 0xe141d4472b8a82 0x153c28c83968e5b 0x9ec142819c8e5f) (w 0x1cc628c856284f7 0xeca399c0b7040d 0xb941d647358886 0x1ce61f884588e6f)) (q (w 0xcba39dc06901c9 0xea239ec439085e 0xe141cc473f8a42 0x1d0e05782068e83) (w 0x1b522cfc6050b3d 0x1c8a3a2c6df09d6 0x1a9a3a3c52b0a62 0x6723a4c6fd023a))) (q (q (w 0x124213cc2790506 0x474352428388e6 0x183c2e9474b8df6 0x1d3e143856c8e9b) (w 0x8623a8c51d090d 0x1d5635487538522 0x157a3abc4350769 0x1d6e1d387598a32)) (q (w 0x6723aec4ab0de5 0x149434741e383c6 0x14bc36e475f8a56 0x1d123b1c5250ec3) (w 0x19fa3a2c5570a5e 0x1d9e29887658a5e 0xc6c2d685eb0bb1 0x57c10d47698326)))) (q (q (q (w 0xd641ae875a8ed7 0xd76136821886b3 0x16be0c985830b5d 0x162a3adc51f090d) (w 0x1b1c00d458b8b06 0x107422d46c78caa 0xa2e145819c8edb 0xe6a3b7c4e10aad)) (q (w 0x151c2b14771870a 0x1dd620484668ee7 0x64a3bbc5210735 0xd9c28445ad8b5a) (w 0x1dee0f882b08ef3 0x81a3bec12d0435 0x9742a9477f849e 0x154a3c1c3f50f03))) (q (q (w 0x1e1e12887858a82 0xe9a3c4c51b0aa5 0x1d34300478b883a 0x1e3e27e878d8636) (w 0x15e23c8c24f0549 0x2c2d487938c16 0x2c3c985d48f2b 0x13842a847938636)) (q (w 0x1e6616483968f2f 0x16023cdc137090d 0x147424145818b06 0x5c23cec3970b07) (w 0x2f41cc479f826e 0x154a3d1c3ef0f43 0x12ec24347a584a2 0x45c22c47a7826e))))) (q (q (q (q (w 0x1a723d5c6790f53 0xfb43d447ad8592 0x1ebe108856a8f53 0x6c628981b10a15) (w 0x1ec624e82910ad5 0xebe29f83af0ad1 0x13d628581b109e9 0xf1629f85290789)) (q (w 0xd9617a83650ad1 0x1e0a3d9c0af01cd 0x19fc37087838a82 0x1ed63d8852b0a52) (w 0x5ca3dbc0c501c9 0x15042a747b98976 0x15ec2bc800a8f77 0x4dc293870a8af3))) (q (q (w 0x1ef629083988af7 0x15ec10447bf816e 0xfb433b80b70f7e 0x15ee3da87b102c2) (w 0x1e023d8c2c90739 0x1ed42bd83ed0a82 0x1e063de82088af7 0xec43dec27f0431)) (q (w 0x142a3dfc2290a7e 0x12ec184450b86da 0xb2418447c180da 0x1f1603684bb0f87) (w 0x14ac293865d0d0a 0x15ec3da816105be 0x1ed624081728af7 0x18223e3c2c90d09)))) (q (q (q (w 0xcec2a747c98b5e 0x1f3603681748f97 0x15823e7c0b70739 0x1e540c947d184da) (w 0x1f4e28d82068f2b 0x1e963d28251016e 0x64a3eac65f0cba 0x14642a745a98b52)) (q (w 0x145c24147d78732 0x1f6e03683088fb3 0xc6a3eec10501cd 0x9840ce45d58baa) (w 0x1f8628c85528fbf 0xb243e747e3872e 0x1f963bb82088f9f 0x184a3f3c0b70411))) (q (q (w 0xe723f4c06d00d2 0x19407347eb8162 0x1fbe1f583968fdb 0x15ce2ba85730015) (w 0x1b43af80b701cd 0x15d608b81610cea 0x15d4353849b0f7d 0xe622bac57b0a4a)) (q (w 0xfbc3a047bf87de 0x15d437780b10fe3 0xaa611f82a88aeb 0x11623f9c3ef08b1) (w 0xa042b547f58216 0x1fe605b87408fef 0x15c23fdc0c50759 0x2c41cc47fd8522)))))) (q (q (q (q (q (w 0x200620a84588fff 0x15d6292857b0ae9 0xeaa401c0b101c1 0x8a434c4805870a) (w 0xbd616082f4900f 0x71427e826f0f91 0x1ee23e4c55f0ac6 0x1b407247b9826e)) (q (w 0x202e20e84589013 0x39a2bdc57b0dbd 0x15d42bd480d8166 0x9443cb45758a4a) (w 0x1e5e3c482068af7 0x1eca407c37508b5 0x1eca408c06d0216 0x1b4073481380da))) (q (q (w 0x205e1fa8458902b 0x19da40cc06d0f71 0x197a40dc667083a 0x45c3d9481d82c2) (w 0x14a42ba481f80da 0x208605e87f08aeb 0x1792411c3ed0aa5 0x1d36214831b0e9a)) (q (w 0x1f7a03fc1c900fd 0x12743d747df84ca 0x1ebc1d783648f5f 0x127424d80550582) (w 0x1c2c3e286e086cb 0x58433b85270a52 0xa921b2c2df06ca 0x154a1d7c2570212)))) (q (q (q (w 0x1ebe12e849b87f6 0x8243e2c51f0909 0x209e1fd8740904b 0x14742484829817a) (w 0x2c4413482b8756 0x20be0ef82b0905b 0xe62418c07b0115 0x10ac1d9483387f6)) (q (w 0xa04219856c906b 0x99c38e87de906f 0x20ee21d856c9073 0xe6a41ec1eb0565) (w 0x150424d483f8f5a 0x1d5606287548937 0x210602980550435 0x210e27c84fb0ed1))) (q (q (w 0x1f7a422c4c50a7d 0x99441e484783be 0x19f4345873c907b 0xacc0f582788e7b) (w 0x1f1c1cd4849855a 0x10d4237484b870a 0xde4218846e909b 0x54c062821a909f)) (q (w 0xacc0f4827890a3 0xa0410b4853855a 0x215e1de83b490ab 0x128a42cc2e50755) (w 0x9ec417485b8096 0x217e280856890bb 0x2a1a1c34308e1 0x59c10d45818b02))))) (q (q (q (q (w 0xac413e87de90c3 0xa3c14548638566 0xa3e23984928517 0x15c2432c4330769) (w 0x9b410b457189ee 0x21a6239849490cf 0xa0410c486b85ca 0x47413c82b090db)) (q (w 0x67413e882e90df 0x672417c26904c6 0x872438c26904c6 0x15042b0487384fe) (w 0x21de12b871290eb 0x211e43188471091 0x1fa431c2c90e11 0x137c284404d809a))) (q (q (w 0xbde16082f680ff 0xb6a16cc2bf05b1 0xafc16e42db857e 0x5a6096816885bb) (w 0x5420a7c12b029d 0x137c3bc41518256 0x1de6110886c8a13 0x139a274c4d509d1)) (q (w 0x4940ac44e789aa 0x56e092815a82b3 0xe3a0fdc12703f5 0xadc169438f8576) (w 0xbbe15c82ee85a7 0x13fa09fc123027d 0x135c27e44ff89ae 0x11d626c847489fb)))) (q (q (q (w 0x50a0a0c1230281 0x12b443541438246 0x1d162a5874490d7 0x210a1acc42306b1) (w 0x15fc005484389ae 0x15de2bb800a8aff 0x64a005c57d0015 0x169c0c9457d8b4a)) (q (w 0x64e2d581928b4b 0x7ea2d3c5b703f5 0x16ec0fd45ab8b72 0x16de2e8831a83f7) (w 0xc6a2dcc5d30635 0x176418d45bb8bae 0xc6e2ed831a8ba3 0xe3a2e9c5e3071d))) (q (q (w 0x17cc23a438f8bc2 0x17662f884748baf 0x161a23ac5ef08e9 0x18342cc45878c1a) (w 0x176e30685fe8b33 0x16da2bec60d0af9 0x18341c745b78c1a 0x11d63068474871f)) (q (w 0x15da2f0c60f0bed 0x183c2d245778c1e 0x16e630785b88b4b 0x16722c8c60b0b21) (w 0x182c2e3459d8c16 0x173e30585ce8b8f 0x174a2d3c60b0b4d 0x18142c945d38c16))))))) (q (q (q (q (q (q (w 0x2e302800a8b27 0x16ea0c9c6050325 0x17ac2e445bb8c0a 0x178e2f585e88b93) (w 0x17422bfc5eb0afd 0x17142e145d18bd6 0x165e2e285968b87 0x16d22d1c5c50b45)) (q (w 0xc9400d45b58b8a 0xafe15f801a864b 0x6a2e2c63b0035 0xad400d45e98d86) (w 0xb06160801a856b 0x6a18fc31f0035 0x198c00d432b8656 0x17be35c801a8bd7))) (q (q (w 0x6a2f8c6ad0035 0x1b2c00d45f38d2a 0x17fe367801a8bef 0x6a302c6b10035) (w 0x1ad400d460b8d7a 0x183e33e801a8c1b 0xcba00dc61b0035 0x4419740198032)) (q (w 0x5600a832e8023 0x17a2197c1210b89 0x18f415a45c58ca2 0x175e09485d6856b) (w 0x11d22ecc1290bb1 0x18bc2f544758252 0x17ae32585ee8bd3 0x17ca2f7c6410be1)))) (q (q (q (w 0x19642fb45f18c6e 0x17de32d85fe8be7 0x182a2ffc6450c09 0x191c30646058c9a) (w 0x1836319860e8c17 0x209200dc6110035 0x1d6c102460f826e 0x7dc3ca4611826e)) (q (w 0x81c09a861b83f2 0x64363463b8416 0x198e38c8011002a 0x5233ec1610945) (w 0x1a1a34ac42d086e 0xb9c2bc46ad85ca 0x1ac61d483ad071a 0x1c2a35ac2c90e15))) (q (q (w 0x12dc36a46b9896e 0x1b0e1bc84668d7b 0x1c22365c4b70d09 0x58425046cf896e) (w 0xac2436c501104b 0x21c40ee887984fa 0xe1c3c9487b90a6 0xfbc3f5487d8712)) (q (w 0x220605880e690ff 0x1474107812f090d 0x220e1ce83970142 0x1e52442c777040d) (w 0x8623cac15502ae 0x7740ce488781aa 0x10643b941dd83d2 0x15762ae852283d3))))) (q (q (q (q (w 0x5c23b9c0ad01cd 0x27a444c1250246 0x2c2c4409f819e 0x2236021888b8196) (w 0x884447c0d50f79 0x11e623c85229123 0x1162449c3df072d 0x225e1ef88958832)) (q (w 0x1d3a44cc4470ad9 0xf8c44a489b888e 0x28c056888c912b 0x223607380e502ea) (w 0x17c244ec0a30afd 0x227e00880150032 0x228603682c90619 0x1c8400880150bed))) (q (q (w 0x229614382ae9147 0x1a72453c2210431 0x121432448a99122 0x17da455c1230252) (w 0xfb422e48ad81ae 0x136c2a8871a915f 0x136c2a748b189aa 0x154c2a1874c9167)) (q (w 0x16b411a8560916b 0x154a45bc5d10e9a 0x22ee12588b98a8a 0x22f60de81bf0ac1) (w 0x22fe15d82b7072d 0x23060de81bf0ac9 0x230e2b084f70a21 0x16c072804302e5)))) (q (q (q (w 0x231e148856c918b 0x76427485e10b65 0xeda2f0c1a5066e 0x17d427448c981aa) (w 0x69419b88cb8b6e 0xe1c3cc48cd89aa 0x11641a888bf119a 0xb243ce48cd88ba)) (q (w 0x233608588cd119f 0xc2a465c4d51195 0x69446548d185be 0x7642be85b091a7) (w 0x235e2db85dc91ab 0x39a46cc1a509d1 0xadc3e048db804e 0x162c18d48dd8572))) (q (q (w 0x231424280cb09b2 0x237e26c84848b17 0x8e4470c5a70b51 0x239627e856091c7) (w 0x239e29885370dbd 0x16d418d48cd919a 0x68c26a84e303b2 0x106420f854f117a)) (q (w 0x148a474c5410f0a 0x1afc15e88d5046e 0x22f40d182bb0c72 0x23a62a0878511d2) (w 0x32a459c4d51165 0x1da40728003000e 0x22f4474824500da 0x16ec2c487850346)))))) (q (q (q (q (q (w 0x106422e83511166 0x1e2a0854f09c6 0x22dc23d849509f9 0xc4628043008a) (w 0x39c07280a70196 0x68c45e800700ce 0x181c2dd85890f0a 0x138c20c88bf0ba2)) (q (w 0x11741a885410a9e 0x169c29148b79166 0x18e400482bd0b52 0x23a400382450576) (w 0x68c2a088bd1166 0x92c3b440078f0a 0x16ec2c480cb0006 0x14dc35540038122))) (q (q (w 0x39c07280030b13 0x22cc0fe800700ce 0x22f420c845d06a2 0x153c27187850346) (w 0x148a001c8b70a82 0x5ca003c4fd08e6 0x1552092c1250246 0x22de27285a78346)) (q (w 0x23a627182cf0f39 0x22e2475c06d0249 0x22ec46a48ed848a 0x1f02477c8b71166) (w 0x4e4240888b008a 0x39c07281730122 0x1d342a1854f00da 0x2292478c3511166)))) (q (q (q (w 0x1b343ef88a58232 0x18f436086930c32 0x153a31ec45d11e2 0x1f6627183330fb2) (w 0x23bc0dc81bb0c79 0x42c22e87d90396 0x95c2a9463d91d6 0x23743b4854311df)) (q (w 0x11743ec83511166 0x18f40e688eb11da 0x148a31ec10b116e 0x15e446285ab08f6) (w 0x150c1e9854f015a 0x16a42f18429062e 0x7f445d85ad0326 0x39409280911166))) (q (q (w 0x18f403381cf01ce 0x42c22e83510006 0x1aa2001c8cd116e 0xc3fa41cf888e) (w 0xc5e02284948007 0x10a60df81bb051d 0x18f603180b501cd 0x21f245bc4730909)) (q (w 0x22fc1cc839d059e 0x1df441c820e919b 0xd6c24848398442 0x18c46d48f186aa) (w 0xc5e021831691b7 0x1aa4479c2911131 0x23de223872691eb 0x62e0c585e11155))))) (q (q (q (q (w 0x5ca455c4730905 0x1a9a47cc15b00da 0x20e641c88fb8a62 0x1c6a47ec36f0ba9) (w 0x28441c48ff8a62 0x20e607280e7018a 0x16e2480c2810555 0x6e40ec85b307e6)) (q (w 0x6840b788ff1072 0xcf446541b9825e 0xce419e84889073 0x175405185789207) (w 0x61c1398560920b 0x181c45e81d909fa 0x174428b85bf0b6a 0x121426c85bb0636))) (q (q (w 0x6e448188d3116e 0x6e620f83cd089e 0x222c02080f50109 0x162a020c0910272) (w 0x244020890311a6 0x19c07280e7024a 0x11341e6841f0372 0x24c1c74041889e)) (q (w 0x87a042c393079e 0xd4c003409381aa 0x2142b1855f11c6 0x16c42a480910bb6) (w 0x76446a80e501ce 0x7f40d0816f11fe 0x168c47c40079182 0x157c1a984fd0c12)))) (q (q (q (w 0x231445b84850a2e 0x23042f0818b000e 0x42c22d837508b6 0x32a003c0030082) (w 0x1dba020c5f50b0e 0x1b24349848304ce 0xf7400382b7057a 0xcf446940078006)) (q (w 0x3d6022830a8197 0x16e4137860111c9 0x22dc28b84d90ed2 0x17f2092c903090a) (w 0x62e26a88d90b5e 0x6e626d84d70abd 0x7a20ecc5170abd 0xe3e0c580cb04de))) (q (q (w 0x121445b85170f91 0x12121c7c1b9071e 0x157c13785170316 0xcd41c783530aca) (w 0x3d607a8904871f 0x39c07a83390619 0x4940b7813901ca 0x11341e6841f0196)) (q (w 0x1c6c0e881cd022e 0x15242b140cb8cae 0xd4c0ec40f584de 0x3d40c587690906) (w 0x14dc36f8897072a 0xcd41c7816f01ce 0x1c6c32b80cb08b6 0x73408b80030a62)))))))) (q (q (q (q (q (q (q (w 0x392065c00703a2 0x120c0b788d90082 0xadc15e830f090e 0x45c06580050012) (w 0x224447a4007800e 0x32e19e84828083 0x23dc092c5010add 0x1020c5c7270e26)) (q (w 0x11cc18b4041800e 0x1c9c148818a83b3 0x4e444581d90a62 0x5bc07280e70122) (w 0x1e0208007022e 0x166c46c88b702b5 0x2442c085770bfa 0x2314036817301ce))) (q (q (w 0x45c0e688091206 0x17d42cc815a8317 0x122424388d908e6 0x62c03188db02e6) (w 0xc00388c51206 0x1e02081cd022e 0x1b22020c5310cad 0x1e02080070a62)) (q (w 0x157a020c06d0615 0x62e20f845b06a6 0x1542187c4d511bd 0xa821c7c4e50346) (w 0xdbc185439384de 0x161e1ba830c879f 0xe00183f5000d 0xfd4003c5310e11)))) (q (q (q (w 0x236c169458b8006 0xb7c03683730612 0x31440445998776 0x50c46285808b6b) (w 0x39407388db0122 0x172c03683090b2e 0x16d41dd859905be 0x45c35b864903fa)) (q (w 0x2641cc459983a2 0x16c44045b5814e 0x1adc32485b51116 0x45c40181170c7a) (w 0x116422e84150b32 0x17aa2ccc8a9022e 0x16d60088019002a 0xe001858b0b31))) (q (q (w 0x5da2c5c1a50b4d 0x1caa2ccc13900c6 0x237444645a7882a 0x227a2edc06d1112) (w 0xc2ed45e18d46 0x200e12b82a48bb7 0x222619983370f39 0x176a446c60309f9)) (q (w 0x15242b045db8216 0x1c2408b8802913f 0x10542b648038a62 0x1a7400188029153) (w 0xcdc39740038bb6 0x3143bc48038666 0x17ec27348c59012 0x200c0d688d38ba2))))) (q (q (q (q (w 0xfb422e87850a9e 0x1b5246cc541112e 0x15040c588d90a6e 0x231438586b70e06) (w 0x236630484fc918b 0xc08588c5000d 0x154a001c4bd0bb6 0x11444540078a86)) (q (w 0x24431e82c90612 0x12e403680e501ce 0x176c29b86d08bb7 0xc37286af0c86) (w 0x176e28084a08007 0x16b21c9c2450725 0x1da2462c1cd03a2 0xa94151825504e2))) (q (q (w 0x237613882a291b7 0x1d3a46fc28b0ad9 0x17fa472c459082a 0x1bac00c8011002a) (w 0xe085800291f3 0x22d412b84e30aa9 0x1c5c22e835104ae 0x22d600187070d8a)) (q (w 0x116213ac5bf04e9 0xdcc22e45bf916a 0x7340e88769116b 0x23b436287170ca6) (w 0x236a47fc419083e 0x106447f845d06e6 0x1b1438b8653083e 0xfd42df845911da)))) (q (q (q (w 0xc322dfc0030d4a 0x16fc3a348db80da 0x54c0b945bf8006 0x240e1f786dc91ff) (w 0x15aa483c387072d 0xc22484c1eb04f6 0x11cc243490b859a 0x16fc44886ec921b)) (q (w 0x46415740038006 0x42c00145bf83ea 0x243e1a884588007 0x2282488c2c30611) (w 0x14ac00148a18976 0x107c20c85d08007 0x107c20c85d49227 0x224e1c38892922b))) (q (q (w 0x228a45ac3eb1169 0x1b82451c7210032 0xfb422c4917888e 0x246e06a87529233) (w 0x24760f581df0339 0xeea47fc8ff0435 0x2486062891f85be 0x220e441823f0fc5)) (q (w 0xa82491c1f50c49 0x150c2a7492584ae 0x24a62a0855e924f 0x4fa2c3c0690b0d) (w 0x174072492b8b2e 0x24be12a82a4925b 0xa8a419c0b11065 0x138c24144298852)))))) (q (q (q (q (q (w 0x5fa499c2c71263 0x1741774935825e 0xb8c1834937860e 0x24de49b830c9273) (w 0x17ea478c8f108b5 0xb3c397493b8b92 0x243c22e42cf89c6 0xd4c1a784908e5f)) (q (w 0x13fa478c8f1121f 0xadc183493d8c02 0x57410b493f8572 0x250e21e83b29283) (w 0x21b24a2c1ab027d 0x2d41ce486d898e 0xd94250494785a2 0x15421b2c559093e))) (q (q (w 0xc84207494984a2 0x45440743218826 0x104e4178848881f 0x216a407c5011211) (w 0x13cc2ab40498092 0x20f413d82ac905f 0x216e258866c84f7 0x242624f85750941)) (q (w 0x1faa4a5c15310d5 0x1440b4494d8592 0x25462608908929f 0x16024a9c1ab1195) (w 0xc6c35880c70192 0xd641af49558baa 0x4fc2c885d486b3 0x255e164848686bf)))) (q (q (q (w 0x206a0efc1df0555 0x71c0b4481b9122 0x25662038556838f 0x253243dc11f10f5) (w 0x105c22c495b87f6 0x9542c582a492bb 0xf341e983988b17 0x257e05b839a87a7)) (q (w 0xe6a4b0c2b70576 0xadc15d89638162 0x259e2a0852292cb 0x22024b4c0b11029) (w 0x42c070496b8216 0x25be12b849a92db 0x38245fc3ed117d 0x25ce0858971815e))) (q (q (w 0x11b24bac2570f09 0x12e424349778702 0xaec15c83aa92f3 0x141421b856e92f7) (w 0x1dfe05e877e92fb 0xae44bfc4bd0611 0x4dc4bc4981856e 0x26024bcc2bd056e)) (q (w 0x10ec2b7498180da 0x1414224856e9307 0x261e4b286aa930b 0x1aaa4c4c24f0541) (w 0x1a4073498b92c2 0x263e1df83b4931b 0x1d0a4c8c3c10ead 0x754151499384ba))))) (q (q (q (q (w 0x265e08d846e932b 0x26661d980530769 0xd924cdc37d08e1 0x7cc28943658a02) (w 0xdb41ba84f70c32 0xadc15c83070922 0xd0c2ab4513857a 0x267608482a08687)) (q (w 0x10ec236499f84ae 0x43608682a49343 0xf6a4d1c43908dd 0xae418449a58856) (w 0xaec4b349a7856e 0x10ec4cb4967857a 0x26a61288204932f 0x19824d5c3ed0f49))) (q (q (w 0x26be26689ad9302 0x120a4d8c12f0915 0x26ce15e82b70956 0x11b24dac4ef0915) (w 0x9b410f49b786da 0x26ee0e184fe9373 0x15a24dec1610435 0x12c424a49bf8866)) (q (w 0xae40a981610d76 0x12c424849c1857a 0x258429986aa9387 0x72c263817e938b) (w 0x374097879102c2 0x12dc184848700ae 0x198415e82b70572 0xae415d83ab12f2)))) (q (q (q (w 0x36411d82a0938f 0x9040fb82070a46 0x4ec0ac859b0b4a 0x21a424884870386) (w 0x25e44e386bb0956 0xae41d589c50d6e 0x1435f86390576 0x8ee35782bd056e)) (q (w 0x10542ad87fd0d99 0x8dc470455b89ee 0x1afc31c88e30542 0x26e415142378012) (w 0x16ac2cf815903a2 0x240028237030e 0xc2211bc1c302a6 0x156c291823701ba))) (q (q (w 0xaec15c8491092a 0x12c406282bd056e 0xaec15c83ab074e 0x87a11bc23b0d5e) (w 0x88c4d6455b8522 0x31411d867b0436 0x8ec0b089ac8477 0xae41d582370d76)) (q (w 0x24d211bc6af0576 0x1a430c848703e6 0x1adc25b89a700ae 0xadc26381610a66) (w 0x8ee4c08661057a 0x18e64d984e10a21 0x18e435b89af0a25 0x24fc0f984f706da))))))) (q (q (q (q (q (q (w 0x269c03486190922 0x198411d86bb0962 0xae41de86b31302 0x1aaa11bc237057a) (w 0xadc15d823712c6 0x12540a9855a846f 0x144e29989868477 0x186615e82b7090d)) (q (w 0x269a2c4c9650b11 0x89c0f8817b00ae 0x12dc4e08619025e 0x162433d89790cc2) (w 0x8dc34985130d6e 0x8de12882a082f7 0x5400880190bdd 0x76c0f145138db6))) (q (q (w 0xcf41e6831a83b7 0x12540e1815883c7 0x37422d45898922 0x2fc2c040dd8616) (w 0xfb43f140ab8156 0x18e620089a48c33 0x81a3f1c28b0ad5 0x7940bf461b8c36)) (q (w 0x19f2037c06f028e 0x6ac2aa41e58986 0xcba470c25b040a 0x9fc31a493581a6) (w 0x258e08480e0927f 0x190a4bcc8eb0c59 0x9f44a0464381aa 0x261e1ee87849283)))) (q (q (q (w 0x12a447584cd0c59 0x23ac4ab864891d7 0x4a625481290246 0x18fa324c0d70ed5) (w 0x205a094c1290a6e 0x57c197476b8222 0x195c4cf893e902f 0x88c10c826d0a62)) (q (w 0x52c015818091d7 0x88c0948215126a 0x7c431a42158136 0x52c015818512c6) (w 0x85410b8051065e 0x4a447580c50136 0x195a015c0a10446 0x14dc298863f105a))) (q (q (w 0x267c32b409b8c86 0x26c10c826d0a62 0x27440b409b8446 0x9dc11e8219042e) (w 0x83c0a58145033a 0x88c32781210fbe 0x250404d86350056 0xae111809b0c6a)) (q (w 0x18b204dc0d50775 0x14ac329802b097a 0x4863ac83a8813b 0x25e2094c2570aa1) (w 0x15aa015c09d0056 0xcec183409d8a02 0x150420e855e842b 0xcbe1f68740847b))))) (q (q (q (q (w 0x18b616484b71105 0x200231ac10701cd 0x21743ef463f820a 0x1dea13dc27b107a) (w 0xd9c17a46438502 0x2bc104464f8942 0x49c01586310246 0x48e327867c8057)) (q (w 0x11c2093c3ed0731 0x151c291463186c6 0xd9626283648ca7 0x213232bc1170549) (w 0x10241a1467d8702 0x176615e85d88687 0x11d22ebc2bd0bad 0x12ac4344475857a))) (q (q (w 0x1dee255828e8eb3 0x22920ecc4ab03b1 0x13540f1480183ea 0x205e25588b683c7) (w 0x211a167c3f7059d 0x44c4ca48478442 0x21a608587f290bb 0x2222452c3f711d1)) (q (w 0xcd43ec4889866a 0x200e1fb88028fb3 0x23a61ef83eb0635 0x22723cdc4730f35) (w 0x216a44ec02b015a 0x4f4104485b897a 0x24d61c2879891d7 0x38a49fc36d0615)))) (q (q (q (w 0x1b44b5495780da 0xe3406383aa92d7 0x11aa4cac2e512f3 0xb9424849a5878e) (w 0x16d24d7c473135b 0xf40ac45b58e0a 0x26e606383a89367 0xe9c06382eb0f25)) (q (w 0x109a3c9c02b0e5a 0x1c7c213c5b90bca 0x1f2c1cb45e58d9a 0x43c22e49c187ee) (w 0x13a2087c3f506ea 0x147424384830356 0x4400c801a938b 0x11aa4e3c625002a))) (q (q (w 0x10cc1dd46318c62 0x9fc113821c9393 0x273605b860e9397 0x273e2a384210abd) (w 0xac21084230ed1 0x1cce0fb873293a3 0x274e22d833508b1 0x210a3e4c02b0f91)) (q (w 0xac31d48438056 0x1e5601587948c77 0x2a2b9c02b0ae5 0xac2bb400b8056) (w 0x21f6015887c8aef 0x15e22c0c02b0b01 0xac2bf45798056 0x16b601585ac8aff)))))) (q (q (q (q (q (w 0x16a22d7c02b0b5d 0xac2be45a98056 0x169601585a48afb 0x1ac20c9c02b0325) (w 0xac46646b18056 0x222e015888a919b 0x238a3b4c02b0ed1 0xac46248e38056)) (q (w 0x235601588d4918b 0x2552482c02b1209 0xac30d49558056 0xae01580aa8c37) (w 0x180a055c57f0b59 0xd5c17384fd0af2 0x12824eac7290f16 0x199a261c1610986))) (q (q (w 0x5624ebc6e5026e 0x182a4ecc5a90b3a 0x1be400c8011002a 0x27762c0831a93b7) (w 0x5f24efc1370411 0xe9a4f0c183005a 0x9d24f1c42305c2 0x105c2ea41938326)) (q (w 0x6fc27e42758836 0x279e115821893cb 0x27a61fd80bd0f2d 0x1e9a4f5c2c513b9) (w 0x19c23d3c2090a3e 0x4dc3c049ed83e2 0x27c60a984a693df 0x12824f9c4bd13d9)))) (q (q (q (w 0x4dc0bb49f5897e 0x128402a849e93ef 0x12cc4f649f989be 0x248e033892293db) (w 0x3144fdc0b701c5 0x1ac0ba8153043e 0x27fe0a9821693fb 0x14cc34589fd0db5)) (q (w 0x149c38c89ed0a6a 0xc8c0e581f5138e 0x19c413f832d0652 0x137c3fb49c78e0a) (w 0x27f64ff817493db 0x248c33849ff895e 0x9fc0e589ff1247 0x1a2a4ffc9c70ce2))) (q (q (w 0x5dc500c1370442 0x19c425781cb1246 0x85a491c9ff138e 0x248a4a7c8a7129e) (w 0x8a429f492383e2 0x248c262870e938f 0x271e1e089c693ff 0x27e448482f50df2)) (q (w 0xca426f89ff093e 0x18924fcc9230e1e 0xc2c338806903de 0x27e438c89f30082) (w 0x248c24f870e83df 0x142c0f749f389be 0x27cc16f84df09ba 0x142e08e810283df))))) (q (q (q (q (w 0x1fea46cc5af11b1 0x27f23fdc21f05be 0x16d403681771402 0x9fc0e58671097e) (w 0xca419689230e1e 0x7c40f784a90646 0x248e298871c83df 0xa943c882570d16)) (q (w 0x1e460f786a30396 0xbd24f9c1170545 0x6b424249f98782 0x137c4df49fd834e) (w 0x7dc0fc8794937f 0x2806136899e93ff 0x9b4501c0c5043d 0x150c1f2854e940b))) (q (q (w 0x2826148883a940f 0x260e26f826d1305 0x5da4fbc06d13ed 0x4243c84a0b80da) (w 0xbda0f7c1ef0d46 0x4bc102405580aa 0x28362a085508f23 0x7bc26e84df0a19)) (q (w 0x16242bf85a0941f 0x284e09b82049423 0x283a50ac10b01cd 0x1e6c3384a17898a) (w 0x283c25484cf0592 0x1a2c36d8a170e1e 0xaaa3cdc52b0a52 0x7bc0cd819904d6)))) (q (q (q (w 0x1ca428e89ac8333 0x1e6c26587048337 0xe141cb426b941e 0x283e05b88848f37) (w 0x121a50bc5210e51 0xbda50cc139059a 0x8fc3a14a1b809e 0x155c297840c8e87)) (q (w 0xcb626e832d0646 0x2dc206c2c90735 0x287e1fa845c943b 0x28861b686f90216) (w 0x26fc18582e50dd5 0xc8c312838300d2 0x248a191c36d0652 0x14dc34543299442))) (q (q (w 0xb7c25381530f72 0x1b445080410db6 0x12fc26387050ce2 0x14441b6850d0952) (w 0xe0e0f784dd09be 0x222a253c7430659 0x82c20e81d9027a 0x42c057845b01c2)) (q (w 0xcb4253823f03f2 0x9ac38c86f90d82 0x129e13f82b0865b 0xcb43a1c7830e39) (w 0x133419487050d16 0x1c8437c850d06da 0x137426f851113da 0x14b43a1432d83de))))))))) (q (q (q (q (q (q (q (q (w 0xcb426883290d16 0x9ac4f687210df2 0x137c288850d0d46 0xca638781ef09ba) (w 0xc2c17288910dd5 0x1a41b6850d0952 0x137c28883810c4a 0x169a196c1ef09ba)) (q (w 0x1c740cc83b304da 0xb2436d852f077a 0x143426682270e0a 0x6660f784dd09be) (w 0x7e4157823f040d 0x39c082888b04fe 0x1b6c05b82cb01c6 0x1bac0cc84d10a66))) (q (q (w 0xc3416f82e905ca 0x1a4196868b0616 0x1c3c19483810c4a 0x1444254836d0706) (w 0x1b0426e84df0a1a 0x1a8c4f6872103de 0xfb4316419984d6 0xcb6110894e8653)) (q (w 0x7e407180990a45 0xc341668579014a 0x121c4a284828707 0x169e0fb820489a3) (w 0xe0a351c5370db5 0x75c03480e503b2 0x22f42d485a50b66 0x1b042698393054a)))) (q (q (q (w 0x9442a884e508e6 0xe0e2a0826b0e32 0x1d0e05b82c91109 0x248e21a83bd08d1) (w 0x1a8e18682c90d45 0x121c17184e506bd 0x220c1f283070906 0x88c29b86db0592)) (q (w 0x1b0426986a300ca 0x1a2c239893302d6 0xb241f2890686bf 0xe2c21083a68d17) (w 0x24405546a385ca 0x9540238271004a 0x5dc1c980e501ce 0x44c15287cd0546))) (q (q (w 0xe04020862503aa 0x12f436084d306da 0x2ae036826b0e32 0x222a441c57d0be9) (w 0x7440bb494583f2 0x235c1bb494f8266 0x7641d2858891af 0xbb43ac49bf88e6)) (q (w 0x108c18d49ed82ae 0x1be41c086249443 0xa8a511c1170226 0x189439081d51306) (w 0x144451183810156 0x2ae0f784dd09be 0xf841f883550ba9 0x2ac37c845d08b6))))) (q (q (q (q (w 0x11404880270af2 0x1b418680e501ce 0x12a436084d30082 0x1444511836d0a1a) (w 0x2ae0f784dd09be 0xc8c390838306bd 0x12a4511836d0702 0x133438284c70e1e)) (q (w 0x143428880ab0ce2 0x2ae26e84df03de 0x288c0558a1f0df1 0x137426f851106da) (w 0x1172055c19903de 0xc8e1b9830d0672 0x14bc38288a10db5 0x19c4288836d0a5a))) (q (q (w 0x1c740f784dd09be 0x94243435f8156 0x7640488579059a 0x1c6436080e501ce) (w 0x1622135c47304d6 0xe0e2ce80c5123e 0x15e41c180a301c1 0x2454135806500ba)) (q (w 0x105423986c109a6 0x11721c1c41d0dd6 0x32e1b982c70196 0x225c338c52f0db5) (w 0x17417f85888db7 0x17442ea85a104d6 0x32c1c1845b0db6 0x1b04269847311e2)))) (q (q (q (w 0x19c2065c1170e3a 0x1894034830d0592 0x15a2135c36d0702 0x32c22d8721082a) (w 0x1c3c382826b0df2 0x131c266836d1446 0x5ac28685110952 0x664055871d06be)) (q (w 0x2ae0f784dd09be 0x153a065c26f113d 0xf342a7419987ee 0x3643a041ef8a86) (w 0x3242c0426b8e5a 0x9242a8435f818e 0x8fc2ab43838a8a 0x1376111821889a7))) (q (q (w 0x1dc226fc05305e9 0x45c11b450d8586 0x18961fa87f4846f 0x16b2338c2270561) (w 0x19c2360c27104de 0xe144e0467184fe 0x1bae1c085108db7 0x124a37cc5170925)) (q (w 0x1e9a382c1c1038a 0x1d42387c1370592 0x1e8a38cc7990592 0x38a38ec77f0a42) (w 0x5da390c05b0192 0x69c2d647518052 0x5dc2bf81c1046a 0x32415182a502ea)))))) (q (q (q (q (q (w 0xeaa3d3c0d901b6 0x227e1af858105da 0x136c0c885ab0a45 0x260e1ab89288b57) (w 0x39a4e0c423074e 0x46c2384a1f8212 0xe142064a238702 0x289e21d8976944b)) (q (w 0x14043fec43b0ff9 0x28ae148809c9453 0x17522d5c4d90b55 0x274c22c834f07be) (w 0x28b61c2845b074e 0x1542517c0b11449 0x9fc4534a3189ca 0x5dc0dd815a9467))) (q (q (w 0x25dc34d415b82e6 0xd7c4744a358c2e 0xe64227841b01c2 0x11c0b94a37870a) (w 0x28e6064805b0756 0x7ea51dc0c51465 0x56c2918143030e 0x25542cd859507a2)) (q (w 0x15fc2eb806d05c2 0x324063835f0aee 0xf4619c83a70572 0xb9435083850596) (w 0xe6c1d3839903fa 0x18f251ec72d070a 0x7442d44a3f8212 0x56c0bb81bb0b3a)))) (q (q (q (w 0xf44011802902e6 0x290606481b901ea 0x31c00585ab07a1 0xf461d382b90192) (w 0xe9c0fe82e5147e 0x15142a84a3f870a 0xe6c51f8a3c9487 0x28f639683850732)) (q (w 0x15fc07a88c50f4d 0x28f23d3c0c70192 0xf4251eca2f0162 0x21ca1e8c3a705ca) (w 0x21ce0b981530442 0xe6c1e880230052 0x1cb406281fd0732 0x28bc51e80b1070a))) (q (q (w 0x1041a8831a945f 0xadc1af800b0b56 0x28d2005c3a5018e 0xf7420a8109020e) (w 0x2c31e844f020a 0xe6c1e987210672 0x28bc1c2839903fa 0x2c011802910e6)) (q (w 0x28bc1e981fd018a 0xe641cd83390e42 0x1172005c957070a 0x23a41cb87218666) (w 0x11a623486f690e7 0x287a005c0b10015 0xe141cd83a705fa 0xeac17e80e2945f))))) (q (q (q (q (w 0x113c01180e6946b 0xe141cd8399146e 0xd7c5108676946f 0x42407380231412) (w 0xf4c51a8a370cd2 0xce43378661145e 0x2c1c283990736 0xe1451a839a9443)) (q (w 0x288432f8a3b145f 0x21cc18d400b8016 0x2e058800a90e7 0x82a510c7530d21) (w 0x25243504a358a9a 0x1a4251dc4d509b6 0x82a51ec6831412 0x1a844aa4a3f849e))) (q (q (w 0xb8415c83e70212 0xbf40738385074e 0xe641cd8339074e 0x123c2b24a45870a) (w 0xa6c1058a3d1482 0x82a520c3a70532 0x290433c8a4781e6 0xe141cd83990e5a)) (q (w 0xa431e817302ee 0xe6c52282d10046 0x1e9c51042d1870a 0x2dc05a86890cf2) (w 0x1cb4062823105a2 0x2c1c283a70572 0x11dc3e342d18a72 0x13a23d3c3850736)))) (q (q (q (w 0x4dc510c20b035a 0xd7c2fe87a7139a 0xce439683a70572 0x1e9e1c283990736) (w 0x9cc50485670e3d 0x136c0c784d70dee 0xf9c07989550e66 0xf4417e80e705c2)) (q (w 0x15dc2de82930f4e 0x3241d382b9018e 0xe641cd83390e5a 0xf460588827070a) (w 0x159e05a82cb0735 0x2c1c282d107a2 0x414234831a85a3 0xf1c073836d06a2))) (q (q (w 0xe941af806d0082 0x28bc15b84150742 0xce41ee83d30722 0x14e41c283990736) (w 0x15fc0fd42d185a2 0xb4605882d087a3 0xb4616883850acd 0x15e434480d91459)) (q (w 0x31c06487f1016a 0x1cb41c283a70572 0xd7c170831a88d3 0x1e8c23445678572) (w 0x45c22e4469870a 0x1a240588a368f4f 0xb4400584690cf6 0xb461c282d10f46))))))) (q (q (q (q (q (q (w 0x4ee126813b0415 0x19bc234c3e70acd 0xa452345678672 0xe9c17e80e70ace) (w 0x2dc1cc839b0e5a 0xb4400583850cba 0x8c084880c8acf 0x19dc211831b06be)) (q (w 0x8c451780c50ea6 0xce433786610cbe 0xf4c1c283990736 0xb4432e80b70ace) (w 0x26921e9c5390016 0x10541e98827823a 0xe841c886690ace 0x197405b839907ba))) (q (q (w 0x14e4005838505a2 0xb44005865d1042 0xf4e12a8a308017 0x159e16582e113b9) (w 0x128a3a8c0230ea1 0x4b40ce49cd82ce 0x86410d827704fa 0xfe44ee427d8156)) (q (w 0x148a05dc0bb07ce 0x56a1fcc4db09b2 0x151c18d4a2d8b36 0x29060d281769463) (w 0x288609b8a210c1d 0x15262a482350ac5 0x291625f8501093d 0x18da2ecc5d10bb1)))) (q (q (q (w 0x2ac2b587e30502 0x169e12485a68fc7 0x291e39385310d21 0x159a524c1f71189) (w 0x85a2b3c2c505ce 0x9641054a4b825a 0xcec2734a4d8262 0x27d2528c555149f)) (q (w 0x17c18449f58a02 0x6ac0bb4a5385ce 0x2a605480ba94ab 0x1a1252bc8c70d21) (w 0x2ac0ce4a598a5a 0x9e60558278833b 0x13d23efc0ab0fbd 0x2ac42444f58156))) (q (q (w 0x211e05588469093 0x21ba145c0ab0515 0x2ac438486f8156 0x46055801090e3) (w 0x772429c0ab10a5 0x2ac00a41dd8156 0x660558018802b 0x247234ac0ab0d29)) (q (w 0x2ac13d491d8156 0x203e055880e84f7 0x237a209c0ab0825 0x2ac43d48df8156) (w 0x2ae05581da90f7 0x19320edc8b30e35 0x4b4325865b13ea 0x27d6008860c8c9b))))) (q (q (q (q (w 0x21d252dc0d30439 0x154252ec1c30382 0x2a41cd4a5f8a36 0x298608d89768153) (w 0x4400c80150c09 0xb460b582d094c7 0x1ffa532c291042d 0x7c433847ff870a)) (q (w 0x29a608e884694cf 0x29ae00c801513e9 0x26d2536c5350c95 0xc2a4dac4cd0292) (w 0x4741564a6f8076 0x98c0554a7184fe 0x4400c85e894e7 0xab413b80aa8bd3))) (q (q (w 0x2ac43c42ad8566 0x2ae156826310e2 0x138428d87910915 0xc5c2c442ad8aa6) (w 0x21e612885548f23 0x3942c0803f0755 0xe1408b80a706be 0x29de28d820494eb)) (q (w 0x16b253cc2230015 0x1a3a53dc241049a 0x2dc3414a7d816e 0x2a062fe84e694ff) (w 0x1204541ca770aa5 0xa0c4dd8758950b 0x13ae275848a9377 0x1d4a53ac0b514e9)))) (q (q (q (w 0xf342134753818a 0x29d653a8a36950f 0x392544c415118d 0x2a1c3ff405980b2) (w 0xa34144819c950f 0x2a2e23985888513 0x19c2546c1e50e29 0x19c6538811d14e6)) (q (w 0x291c05b8a370dfe 0xb4433b86a9044e 0x20b4393865b0d9a 0x29d44744a379512) (w 0x14d438548e98836 0x15dc38a859b137e 0x3240638023137a 0xe6c07080e7018a))) (q (q (w 0xe1453c80b10212 0x1b3451b82d10cee 0x20403a49bf9512 0x9b407b829d0352) (w 0x16142c6821f01d2 0x8c38a857902c2 0x7dc073820b0922 0x1dfc084824f0a3e)) (q (w 0xeac06280c9018e 0xce4543835506b6 0x26fc34880b70736 0xf341c28a3711d2) (w 0x1b3416886770ffe 0x9ac22c40759512 0x89c33c408187de 0x1d404040e994f2)))))) (q (q (q (q (q (w 0x6a62cd8a8a8103 0x9ae03a87530e59 0x2041358a791479 0xb842b380a88103) (w 0x1d52054c3e7070a 0x202135c0c50f7a 0x31c054429d816e 0x1144b0829d0732)) (q (w 0x2043968385074e 0x542f4408180ea 0xe9c17287148153 0xe1439680c5137a) (w 0x1d41688677044e 0xa7604086a90102 0xf9c07380230f25 0xe6c1cc83390212))) (q (q (w 0x29e44de87150162 0xb4433b83850d22 0x32406280810d9a 0xa7614e80750e5a) (w 0xb7c1728a8d0d69 0xe9c14e80b70736 0xb4433b8075070a 0xd3c18d40758102)) (q (w 0x116c44b89d306be 0xae420e80d9016a 0x1d43c5841d0e5a 0x2061c287bf070a) (w 0x196214ec5310e91 0x20b414e88470a62 0x57c52d429d8102 0x20b414e88fa8b0b)))) (q (q (q (w 0x19e4338868e853b 0x2c14e86330d06 0x2c074882d0102 0x20616589ea8017) (w 0x3a605380b50b01 0x28ba14ec1a10549 0xadc040458d8162 0x324058839b0103)) (q (w 0x10841c2858d018e 0x13f22c6c0750846 0x24405d44fd838a 0x1cb4022839b072e) (w 0xe144f183a70572 0x175c32940bb80ea 0xb242b3835f07a2 0xb9405d80c70596))) (q (q (w 0xe9c02282b901ea 0x2c2c6872d070a 0xe144af400b80ea 0x279414f40758016) (w 0x22f414f40bb8ac2 0xb2c19c84688acf 0x16343968385074e 0x2e00587f900ea)) (q (w 0x81c03ac1a70281 0xcd418344698412 0x3344de870c866b 0x740ac85c50926) (w 0x6442d583d10b3e 0x1afc26c84d7031e 0x29c4b1458d8cde 0x794386459f818e))))) (q (q (q (q (w 0xc3c16f82ed0e06 0x4064813f0756 0x6242d5858d0b26 0x167c35041898cde) (w 0x1d041fd871b0ce2 0x1bdc2c28189014e 0x157c2b0841d04da 0x136c32883850a46)) (q (w 0xb4433784d909ae 0x626005868914f2 0x54c0b084930e19 0x29942c2c4d909ae) (w 0x62438f82d10cde 0x626005868914f2 0x1cb406285850435 0x1636168800b0cde))) (q (q (w 0x136c26a83fb0a9d 0x1c7c43385608b27 0x161426b84db1412 0x299438f459f8cde) (w 0x167c37b45ab883a 0xb4433785850b56 0x258a2c6c58d0016 0x1c7c2b0826d1406)) (q (w 0x161426b86f71412 0x163411386a1016e 0x136c0c482d10cde 0x3142ad458d8016) (w 0x1074227871f01c2 0x19bc3d085850b1a 0x6241c282d1016e 0x156c38f41898016)))) (q (q (q (w 0x624396855f018a 0x19bc26b84db0b0a 0x128a005c2d10016 0x1f7a0c4c4c90c9e) (w 0x8fc24d42d19282 0xdec1bf86628937 0x167e21c86628b1b 0x37a2d5c4cf0a7d)) (q (w 0x6cc15945e9820e 0x5420d9c11d10de 0x60c0d78189001a 0x44c39d400d8302) (w 0x606034830a82a3 0x6be200840914d5 0x38a2b3c2710acd 0x2772327c0c900ba))) (q (q (w 0x5840c4465185ce 0x194e14489e68313 0x139a23ec47d0735 0xa3410f46b59106) (w 0x1d06431839a8e77 0x323a9c10501c1 0x8ac0b081890092 0x502006c5270992)) (q (w 0x1261038209049a 0x62620084090cc5 0x11c2264c4f30339 0x93c3a14471878e) (w 0x1e4e144821e8eab 0x19c23d0c0210415 0xdd41854671844e 0x1fe611589bc8f7f)))))))) (q (q (q (q (q (q (q (w 0x219e06482ed1055 0x220e23981370909 0x214c158826303b9 0x27ea131c27f0232) (w 0xb7c184485380da 0x23a632a8412912f 0x192a47dc871055d 0x14b4335495f8a5a)) (q (w 0x278e0338634937f 0x85a4f2c27f055d 0x9fc52549e784f2 0x1c1a4fdc22713d7) (w 0x28de1c2840d0a5a 0x28f6292868d016e 0x1c02523c52d0d95 0x38406289bd0a5a))) (q (q (w 0x12c411380ab020a 0x12dc25e89bf12be 0x2c52380b70016 0x1a724afc531147a) (w 0x1a9400584b70a5a 0x2a4afc95f0a4a 0x107443449bf896e 0x7860f08830947b)) (q (w 0x220a418c6c10545 0x12bc45b4883895e 0x291e0fc8208916f 0x158c2af826f1085) (w 0x296e0a987b89497 0x1dbe1ee876f0905 0x2212532c5270cd5 0x1e8c3794a718586)))) (q (q (q (w 0x29ce14482188f47 0x29d6033811301cd 0x205253cc05b01c9 0x59439d4a87822e) (w 0x17e02f817482cb 0x289a39dc2231379 0xaec43e4a278236 0xb4611682d08577)) (q (w 0x2aa095c12b0365 0x6e43e440ab844e 0x1f2625689ae8367 0x27a2321c2270c85) (w 0x1564135487d84ba 0x26be089898c84d7 0x28da2cfc42f0b3d 0xd9c26f49e98a4a))) (q (q (w 0x137e26181e5137a 0x27a251bc1350411 0xdec23649e98162 0x1a5400c89f486f7) (w 0x19aa34ac437085a 0x2c4fac4bd096e 0xa5c3e94a8d93d2 0x1004217846a8fa7)) (q (w 0x2a362968a8c951f 0x1bfc51588210d21 0x1ae40054a919456 0x2a465488a2913d2) (w 0x2a4e38584ab0e29 0x298c10584f109a5 0xf743d184ab08fe 0x2c05b87710732))))) (q (q (q (q (w 0x231c2208291130a 0x1a1a269c9e9070a 0x2a4a3d1c6850956 0x2c54887a309a6) (w 0x1d7437a44d393d2 0x134c5048a928ebb 0x134e4f4800b1522 0x1e2c3d1c2df0945)) (q (w 0x5844df86f314c7 0x2a3400584a9070a 0x27a2269c9e909a6 0xf7451149bf937e) (w 0xf1c4d783990c42 0xe141d08391016e 0x26fc34284d30a72 0x1c02269c9e912be))) (q (q (w 0x26fc00587018962 0x134e29689e909a6 0x1a1a4afc0d30bed 0x14c426949bf8962) (w 0x1c0625b870089a7 0x176e09685db0cb5 0x27a632e84bb0d09 0x1992511c4d30ec5)) (q (w 0x31c0704a8d902a 0x82c09e861a9523 0x42c40a413b8276 0x2a5e01a839e952b) (w 0x5be152816f0415 0x205454cc52f0cc9 0x237254dc10b09a6 0x13cc4ac48dd839a)))) (q (q (q (w 0x8fc1ae82a092b3 0x197c3348a7312b2 0x1df426988150cca 0x2a6c29c8231018a) (w 0x183a3bec0e11446 0x42434b460f8972 0x1df63be84d30a5e 0x10e44acc07d0205)) (q (w 0x10042048512953b 0x2a362698a8c953f 0x10bc289837f08e1 0x14e454e8a9f134a) (w 0x41c30e447184fe 0x134c1d080c508e2 0x1b4c5468957020a 0x2a6c29784d30cca))) (q (q (w 0x48a238c77d1446 0x2814150412382c2 0x1df6127810912c6 0x1292511c3dd0fe9) (w 0x157c13684f70ff6 0x107453185190e62 0x1d9c3be8696894b 0x11c40b084d30a5e)) (q (w 0x90c12985ac8ff7 0x91c12c85ac8487 0x23ac166875a94c7 0x3144de413d827a) (w 0x2ac082822701c2 0x11c43fd822713d6 0x1d6e0fb820688e3 0xa76126829d0415)))))) (q (q (q (q (q (w 0x11c23fdc1610949 0xb1c3284471815e 0x25ea328c30d0616 0xd5c44648eb81b6) (w 0x1ac61d681210d62 0x2752446c13702b5 0xe2c4e781e904e2 0x7a620e836f12aa)) (q (w 0x3924e7c5771459 0xccc18449d5820a 0x134c238876693d7 0x28b60648a7888e3) (w 0x1cc2496c0c91259 0x1ac409083a9038a 0x116c44a88fc8243 0x1f1450946b193a6))) (q (q (w 0x14741d34731826e 0x4dc25d81768f8b 0x7c411682aa91fb 0x2a36034862694f3) (w 0x1eca54dc94b042d 0xdac2884a9f820a 0x2a86216885e86d7 0x21aa551c4bb1431)) (q (w 0x214617283ad10a2 0x1eca4c2c2871309 0x89c48047b38212 0x268e1bc89a29203) (w 0x9c4628a390afd 0x82c29081f703f2 0x4dc1878a130c22 0x13dc3e446118972)))) (q (q (q (w 0xdcc1f9845c9473 0x2a9620e87f487e7 0x82a3edc2e50fb5 0xd7a553c0f301e2) (w 0x18c3b94aa980c6 0x18e031880c8ee7 0xa92406c1b90e3d 0x157a555c25303a2)) (q (w 0x292410244fd89fa 0x105c1f18458840b 0x2e605c813c87c7 0x292638f809d0e19) (w 0x2ab626b87c90e19 0x21ac2dc81c31279 0x1a8249ecaad0f92 0x15c42484aad8e9e))) (q (q (w 0x257e066895e8ae3 0x2abe34f84ab0d39 0x1df2558c4b70d39 0x12c438a477d815e) (w 0x15cc35f857c9567 0x7e406481410b1e 0xa7410581bd03ee 0xa94150820701c2)) (q (w 0x39a55ac24f015e 0x2bc55a87a18f42 0x2a442bf4ab5849e 0xa9413788c5113a) (w 0x197a55bc1090542 0x22741214ab9823a 0x2af6069821e9577 0x2622338c9fb0ce1))))) (q (q (q (q (w 0x19448549898212 0x32417683ac9217 0x26e61c689b885db 0x27ee17289951421) (w 0x1fb2508c1091569 0x166c2d08577113a 0x9c4064813a956b 0x2624057824f12e2)) (q (w 0x1fb42bf49898212 0x59c55e47ed913a 0x2afe25b864a957b 0x16c60eb857d0b61) (w 0x7a2560c06d0f65 0x46c4db41e99432 0x2b0e0fe84709433 0x292204ec2810139))) (q (q (w 0xc3a524c71f0522 0x1c6a187c703026e 0x246c3744ac58a4a 0x2dc5434ac78e3e) (w 0x2a1c29486d8950f 0x8a433786890d42 0x222a564c22b044a 0x4d429180e30132)) (q (w 0x136426d81ff0406 0x76a0ffc06d0d7e 0x1a220edc71b07ea 0x1c0a35fc531049e) (w 0xbe445587038a5a 0x205c05b87449597 0x11640ff881507ba 0x89c20a86890cde)))) (q (q (q (w 0x1afc3508aad0442 0xba40ed84d5047e 0x136426b84b10922 0x2b1c38f8ac90e2e) (w 0x1cc438141ff9492 0x88411386890cde 0x116a35fc4d50d42 0x9b42b684151596)) (q (w 0x12440ff86bf0542 0x136426b84d50962 0x1c7c564871703b6 0x2ab20edcac71492) (w 0x1c7c0ed8117088e 0xb7c4e441db8dd2 0xf0438b84b10922 0x219437b84d909ae))) (q (q (w 0xef41d941ff8dee 0x76c06a81fe8d7f 0x76e524871f0dd2 0x26ba0ffc52f0db1) (w 0x35454e47038162 0x1d1611585aa8e63 0x14a436c85930e35 0x215e06a88568b27)) (q (w 0x1b425e829502e9 0x87c33786a102a6 0xa5613684dd114e 0x109413985c30bd9) (w 0xc640c78191062a 0x136c26a8949031f 0x1a2406a82948323 0x21d42a889290322))))))) (q (q (q (q (q (q (w 0x1ba426b84db09aa 0x164c38b871b03b6 0x8c410c41918896 0xc56149853902d6) (w 0x1c3218cc03b1115 0x87c0b085850962 0x63c18a866f09bb 0x3542b0880d04da)) (q (w 0x156426b84db0a62 0x64437481db0896 0x63c2928716831f 0x9b4443418f8322) (w 0x135c26d85610323 0xa544584225844a 0x354112871710ea 0x1ba426b85310e36))) (q (q (w 0x136426b89c2844b 0x158413684dc852b 0xc5606a84d709b6 0x203402084511025) (w 0x19bc48f84bd0ab2 0x203420a80d5062a 0x89434486f70ab2 0xc560ed86e9031e)) (q (w 0x205226ec3bf1191 0x42c344866f016e 0x164e11487bc8b0b 0x1c5c26e85850db1) (w 0x136c3e8821889bb 0x137406a822b09ae 0x126438644db8e2e 0x9fc10e81530aea)))) (q (q (q (w 0x135c4d586a10452 0x1b6456282df09b2 0x1a2420a80d5131e 0x3542c944998372) (w 0x1c5c24c84da89b3 0x63c37b8225062a 0x1f120edc6e903b6 0xbd2112c90f06a2)) (q (w 0x86c28183b11082 0x247218ac4a10946 0x20f4424886f04c2 0x18e407e83b484c3) (w 0x11ac3b084d30dda 0x12b445543b18802 0x14941d844998592 0xc2c17086508763))) (q (q (w 0x1af407380a3015a 0x1aac29680690daa 0x134c29786d90c3a 0xee226dc36d0796) (w 0x1af431c80fd11a2 0x14b430e86d100d2 0xec426d836d0a5e 0x119c23581050236)) (q (w 0x2c44c644dd8802 0x3f41da85858c3e 0x137408283b109b6 0x1004233846b0236) (w 0x164c31c85848b27 0x137408283b109b6 0x1004233846b0236 0x136e4cc82f68763))))) (q (q (q (q (w 0xc2a26ec52f0d2d 0x25122c2c0e51242 0x39c103803b00ca 0x14bc368459381c2) (w 0x1af608289a48bdb 0x14bc20085391349 0x93c0b78a108f7b 0x1ef408e86971312)) (q (w 0x1af40738a090dc2 0x1b64355867f015e 0x14e420085ed0a5e 0x164a0b7c54b11ce) (w 0x59402a45ed815e 0x17b43b34055843e 0x1d9a0b2c6ab0742 0x25da0b2c165049e))) (q (q (w 0x39c034861d023e 0x1a5c298867f015e 0xe0430e416582ca 0x594082810708da) (w 0xec4200816f077a 0xf6c07684c882cb 0xc64073416f8aae 0x7e4014810912c6)) (q (w 0x8fc10388850416 0x5bc05b84d30d5e 0x134c32285310d02 0xc6601d80e682df) (w 0x5be0b2840102dd 0x10040b788270d31 0x59426983910a72 0x19e43d68a0e82df)))) (q (q (q (w 0x13cc2ab823f04d2 0x185450c83068993 0x18822f6ca0f0d96 0x26bc2f682c914c2) (w 0x20ba2f6c2df0162 0x100426485ed047e 0x14b40b280d50776 0x18e40768531033a)) (q (w 0x1d5431b419d82de 0x14c413f864b0c66 0x674096821f0a5a 0x5be0b2816f01aa) (w 0xa3406a80550775 0x724285823080ab 0xa3410f821902ba 0x67407e89a4833b))) (q (q (w 0xc9c29883db00aa 0x5941c885390802 0x9a4417405582de 0x1ec0ee88fa81fb) (w 0x1ec026821e80f7 0x3b413f80d50206 0x1362158639064e 0xf0402680550ca9)) (q (w 0x13608e842b0762 0x15633f84d30d01 0x187203dc42d0e9d 0x10bc4d240ed80d2) (w 0x5920b7c4010722 0x1bb40b78165885e 0x1914209804d0452 0x23a2026c11d009a)))))) (q (q (q (q (q (w 0x8a43b0416f8a4a 0x134269811d02de 0x13602684d302ca 0x72c2cc89ff0f3d) (w 0x1b5c13f823f055e 0x11c41058209149a 0x1aac0fe8137015e 0x14bc33284b90db2)) (q (w 0x1b74114841282cb 0x1d9429786d502ca 0x59629680ab0a62 0x19020b7c5250ca9) (w 0x4740b2419d8a5e 0x12e447f4165833a 0x199409b861d00ce 0x1d9c36880d50daa))) (q (q (w 0x21ec0b2852f0ec6 0x1ee40dd81768393 0x15f40eec13700da 0xcec0578a210bea) (w 0x293428f81f7090e 0x12e409b860f13be 0x1b5433f86dd015e 0x724114852f0cca)) (q (w 0x14c40ce818f0a96 0x2a7a0b2c52d02ca 0x190443d80ab01da 0x14bc29882270cfe) (w 0xb2445540ab82ca 0x5961b3851081db 0x134c05b85310d01 0x19c440a8666831f)))) (q (q (q (w 0x67605584d3031e 0x275a0e4caa70f01 0x19c426981c90a5a 0x134c2988681031e) (w 0x278a0c7c19d0156 0x189c055819d8162 0x10d423641c98a4a 0x1342c6811f04d3)) (q (w 0xf6e0c785250392 0x624200c27f0e61 0x14940e4811f07b6 0x14943388673031e) (w 0x41c20086208313 0x72605880e7020a 0x2c43f589ef0f8d 0x72603681c887b7))) (q (q (w 0x2534335440187b6 0x19c405585310802 0xf6a200c3dd031e 0x100405485b50a62) (w 0x2ac02683dd0812 0x4744db43db8ce2 0x2ac1ed88a1086a 0xdfc1344401831e)) (q (w 0x39c08281070c42 0x13420085b500da 0x63c05583db0162 0xe6c2708582809b) (w 0xdfe507823f0aae 0x27d432e866b0592 0x10040e4804c8813 0x2ac0c780b10812))))) (q (q (q (q (w 0x19c41ed85310312 0x134c289404d8a5a 0xdf453540ab91f2 0x72621583b08313) (w 0x7e072801f01c1 0x45c1edc1d1125d 0x39c01d88cc8803 0xaea204c94701c2)) (q (w 0xe741cc803b0046 0x1252264c0e101ce 0x764072803d007e 0x142e005869883b3) (w 0x155e48484f70479 0x322c1c52b0cfd 0xd9436b458d8a56 0xa4451c856a8bdb))) (q (q (w 0x7a22f6c6d50bda 0x12b422d837308e6 0x107403680e5018e 0x21441158665022e) (w 0x7a620e86d90d56 0x1a5c114827f1535 0x17b437086d503d2 0x9fc52d821683d3)) (q (w 0x1b4295867f0452 0x174410288308c43 0x11643b683e106de 0x45c12884010e72) (w 0x199409b86210d2e 0x14ac36f867f001a 0xe8436c86ab0a4a 0x1b540f486d7083a)))) (q (q (q (w 0x1452006c5ed0dc2 0x75430e83810af6 0x150409b81770396 0x19fc23886df098a) (w 0x211452d831483d3 0x7a434b8229098a 0x17b4370852b0cfe 0x12ec00686d300da)) (q (w 0x97410541e98daa 0x4dc200c0af040b 0x17b4534867e8bdb 0x63c36f86d50c82) (w 0x63e1d0800d0da6 0x220c2708a390a21 0x72c0ea861d0702 0x12ec036813702ee))) (q (q (w 0x1b5c0c786970b06 0x3436986d503d2 0x63e08e8a66801b 0x85c4f081e70511) (w 0x8ac320886b02a6 0x160e26781e98dae 0x1b542c180d30bdd 0xe842c6800d0cca)) (q (w 0x17ba2c1c00d0cca 0x133c10d815f03d2 0x252c10d41e98456 0x160c3fc81e88c43) (w 0x7a600686650daa 0x1b5411580cd0c41 0x3360f4800d0cca 0x1b5a0f4c3a10b19)))))))))) (q (q (q (q (q (w 0x3433281e9019a 0x3361e085aa801b 0x4bc28d857b0915 0x7a6128820b040e) (w 0x15ee269852f0da5 0x1f1c32e89e911b5 0x14bc02a45838cfe 0x22dc0d2817080ab)) (q (w 0xce419a41338266 0x16364878938866b 0xe62310c3550ed1 0x12c418546398712) (w 0x1af61b082f68ce3 0x1c3a398c7e10731 0xf84493470f816e 0x1d8613682368e73))) (q (q (w 0x11aa3b2c11d1099 0xffc235476d8682 0x156e06a855a8f73 0x15fa3dec3c10765) (w 0xe9a3e2c0a7016a 0x26623e8c38b03de 0x29542a847eb8856 0x21520e9c25f03a6)) (q (w 0x97e110877900a2 0x1dde3bf80bd0eed 0x10a23bfc0a50aed 0x27ea214c4730e0a) (w 0x1c92413c06500ba 0x2a5a417c6e10a52 0x12d43ed4831806e 0x33e06788ac896b)))) (q (q (q (w 0x3923edc5330dc1 0x161241ec05d0086 0xffc008484180da 0x2a0a418c831080a) (w 0xe84001484984ba 0x21be486871490a3 0x19dc42888110d21 0x10c41da48518fb6)) (q (w 0x53a418c3bd1062 0x214437f88310a6e 0x53e37087db01aa 0x20c638a8a931219) (w 0x232428c4150c49 0x1aa207fc08901fe 0x272c43dc6910efa 0x4bc43781610e76))) (q (q (w 0x1ae406782c30e16 0x20c43854037806e 0x1f6c01b814e9063 0x2841024037905e) (w 0x83432485f6840b 0xd410286910182 0xd6370814f025e 0xf7429b88490d21)) (q (w 0xdc0978035073e 0x10144cd40358dc2 0x3062978726806f 0x26f201ac6e1006a) (w 0x13a2102c22701aa 0x17ec20a845707c2 0x15fc2bc83bb0baa 0x23c16f82f905c6))))) (q (w 0x54c2fb819f092a 0x76410d864904fa 0x11cc11386cd0e3e 0x42c16682c7102e) (w 0x83635c870b025e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227353051177),(3,68725651497020),(5,66527433515093),(6,1121521665768611924),(8,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,2147663877),(21,15089819494550180372486),(26,9371918885172538228820),(27,1013428677710028960),(32,57179973926953),(36,722987208486467894123423760388),(38,16980385985),(42,139102583685172),(44,17593662578695),(47,468400752277372935),(49,29139809861637),(55,8560068465856640852101),(58,10773348932546904498180),(61,140202833830081),(63,1144045712428351662),(64,32039855016569794759639046),(66,1751951388109856789),(73,14429962406),(77,14899929286),(78,17114652865),(79,118207835963539),(84,981897982156013608),(85,9335034403677772824780),(92,57181383073797),(93,906210496653136089734894305340),(96,139652271947900),(101,69826370871355),(102,1121520016703291561),(103,1144032512986611838),(110,3837359668177857462295),(116,1842018981268070406),(118,486445941273698389),(122,69825297129531),(126,139102986444973),(127,8228184702363708260488),(134,35738154827793),(135,8389402641),(144,38387158331941711203450884),(145,1044962121505644678),(146,140203236507838),(147,563003285440184340),(148,68727664902209),(149,1013416031379914917),(153,3837386693621563334694),(157,2150185501824687082370019671310342),(158,468429890140667909),(159,10773132750418941878276),(160,10773348923201055662084),(161,10773348927599370608644),(167,9371914355734387605588),(168,4362256401),(172,1324083581899038726),(173,88859885123832280323784710),(178,1062963875161890992),(180,1035923583082487942),(183,16979878008),(189,14563614787),(192,57179973926929),(196,8302016732800855998516),(197,572024229395554336),(199,15101075625),(200,14429913151),(201,4649056922773817245740),(204,563017030879060045),(205,495453140528382039),(206,5704589329),(212,118478567708927282362253318),(215,9335065932723052249140),(216,130857454665901),(217,38387896237737305700835372),(220,8523702366),(227,1035925232349929606),(228,1139534415481471191),(231,1004420927289540672),(233,37783433336910249849921544),(236,36573843430036157654892551),(237,876630),(238,468429890140889129),(239,869299194305118383),(240,936844940499099784),(241,15053034108739421585474),(242,127008962560169),(244,70126147029208501911461908),(247,68726725271643),(253,1819486138784964626),(255,16979419220),(258,127008022995113),(262,23203881070255622923062810034875262228835502661701),(266,490949539357368390),(274,3837386685927398170694),(283,563003284097843253),(285,9408515074717494558790),(286,572025879535558743),(289,1819512527936528430),(303,140200686035079),(304,8301904129064598519968),(305,1139516820946174097),(308,1013430876867526816),(309,140200081096727),(314,119687567288493311217205314),(316,106115691282594),(317,9408708773487171616928),(318,106115221520534),(321,495453140528439366),(324,12819202210),(325,140200551743650),(327,495453140528439334),(330,66527634972742),(334,292763115857379348),(340,7121298997547969544253),(342,574473396463276071850569334837),(346,80273342496835),(349,32039670540121858879045636),(351,887298196832829572),(352,896305396087570564),(359,68726255427661),(360,869298644079419554),(361,11953940565911115702276),(364,116561924366468),(365,125358017388676),(366,125358554259588),(374,56631157776391),(375,12027736550504854511622),(378,117661570228358),(379,126457663250566),(391,1026879545892315177),(394,1044962121707094182),(395,468430992672219143),(396,17593729712135),(397,15053020595190753755202),(399,923326993851793540),(400,138553499295956),(401,468427692728123400),(402,932334193106534532),(404,55617265986644105547751509),(405,986377388634980484),(406,8486371573100229017768),(407,563003285574426644),(410,57180846399558),(417,9335065929974206136480),(428,38387453479846891496267846),(430,12349259839),(431,1842020080779714564),(434,17114800359),(437,1062972121566273712),(445,8302034753246746378385),(447,626464154635858901331324870676),(449,68726724976693),(455,563017030409003053),(457,572025876515348512),(471,8389140528),(472,1139534415682822360),(482,1121523865598214328),(487,468427692862652424),(488,19949416080169151068422148),(489,563017030409134125),(493,562985690569449504),(497,53332421566496),(505,6510190624),(508,7181320242),(512,8389042212),(516,32040260876468462656159764),(518,55531042127892),(519,6510329873),(521,1139516820946174112),(531,311992929976338370547801489474),(532,3837386693622905561120),(564,88255274419400942389723140),(568,139103724535895),(570,213861857525859),(572,4501496501875354673202),(574,3726688205987186515988),(588,59380540940373),(589,103912372674645),(594,8560329672983143260247),(595,106115221553312),(602,56630687858729),(609,130857387729065),(612,32039928803546090067722260),(616,722988418740655753939327975428),(617,16979255381),(620,16711868609),(621,8486502191785355886791),(622,139101106503744),(623,1040457422366769321),(627,1639370194458083372),(628,1639378441399271468),(629,1139538264443093156),(634,9298230997419579539660),(638,110621398517228527652814911),(639,1648386740299874350),(644,1144045712428294318),(645,7896071221203576725568),(646,108307734503444),(649,981901280825409620),(676,69825297096763),(683,75264192600662208657760343),(685,17114521766),(686,4685972948162437439538),(691,572024227247915055),(696,77077212210542447646490694),(697,1751936540138848260),(698,1121523314164293729),(699,1769950938648330244),(700,1787965337157812228),(701,139103254085719),(702,1751958533056086060),(703,1823994134176776196),(704,1842008532686258180),(705,8412670159699879526452),(706,8191322699826899189768),(707,57181114761233),(708,88859885128367218314510342),(709,563000535318634528),(710,468430992672677956),(712,3252517),(713,3173137251242355195924),(715,3350821),(716,468429889805295621),(718,3252519),(719,1117016417612955768),(721,3350823),(722,1769972931565568044),(723,68723436593188),(724,1783483730447679532),(725,136903694680233),(726,1819512527466643500),(727,1842030525603495980),(728,32038674262801896899411984),(730,1026940575633997924),(731,14352044320389790793794),(732,14499618272979467206722),(733,14794766178158820032578),(735,106115624304785),(737,3350847),(738,80273342496875),(739,3252549),(740,3318085),(743,3252551),(744,14942340130748496445506),(745,14647120165776485146642),(746,14610298737421724516418),(747,224307217989731),(748,262474119626695511910847709250),(749,127558852305022),(752,981897982156210240),(753,3318111),(754,76771438557433324471173196),(756,12095970222088),(757,1026900988382969956),(758,68726255165481),(759,954843394345042004),(760,864771401797632064),(761,1134987379439861884),(763,1143994578694602878),(767,963850593599782998),(770,1035908187637710950),(773,1008886589873487968),(774,810728206269186100),(775,4464598510126361813012),(776,2454421652226359607716025924460585),(780,563003285440069692),(781,2150098844208105591415719610859524),(784,2150170653798176453410861072367660),(786,8389402718),(790,55617265986644105547710549),(792,1013430876934627488),(794,1342316552),(796,50583239294995),(797,2150098844208105591415721020260358),(798,46731995906053),(799,122606351818844),(801,140200685936800),(806,89618654216292),(807,5838635015),(808,144297005587169337887797071298041693143044),(809,1121490876557967510),(811,53330676514864),(817,1117012568181407864),(824,544992185129943048),(830,1013428677843878033),(837,68726255476821),(842,9408852910117267865652),(849,69825901322327),(854,1035926876180766772),(856,119688342092277903646015520),(858,32947139744644019507281964),(860,1144039658134380649),(862,126457864577158),(863,1013431976379195590),(864,14905541226988472623148),(865,1013431976714764495),(867,1116972980930379896),(869,1026919679208005684),(871,1135032458745421929),(877,563017029469773901),(885,1071986468787191953),(892,554003234286264358),(896,126459139006569),(897,5704785937),(898,468430992672546863),(903,55531041890345),(908,468429892758446116),(910,53332018733109),(912,436899746557763616),(916,56631157776466),(917,69827377741886),(918,51682885672982),(919,53332488609824),(920,563000536660934676),(921,46733271195701),(922,1148536666665377990),(923,56631157776406),(924,68726725288027),(925,127005741097110),(926,1013432525396541492),(927,51682885394454),(928,9298185902040080334868),(929,55531041947701),(930,16711876777),(931,12147720312),(932,1134995625105686592),(933,1116981226327769152),(934,311992929939422362203222278210),(935,17114579137),(936,468412297619251205),(937,10804707348),(938,55531041988661),(939,123709555400854),(940,544992186539229222),(941,32989308690452),(942,8486529217774857560160),(943,16711122996),(944,860256254814593077),(945,16979525716),(946,1013428677844271297),(947,16979230772),(948,262470492037476332793191841836),(949,68725987065921),(950,8302034751047857709216),(951,76471494534826903252738116),(952,47834460618772),(953,2751725573),(954,9335065933273479381197),(955,46733808115765),(956,140200686035094),(957,544996034964398118),(958,11140603957),(959,14499438108649581494276),(960,414377898519330836),(961,69827377766453),(962,69827377725500),(963,572025878327337013),(964,68725651243059),(965,572010484829143110),(966,13540387581146570522690),(967,274854729019115366590001463342),(968,88859885128367218314510359),(969,94569141387414),(970,2150190453584585897409895756611588),(971,563000534983155732),(972,55531511914578),(973,50583374045252),(974,3984965149814021595204),(975,3837377660034230853670),(976,270245116848013317),(977,127558852329543),(978,563000536660975669),(979,53332488618049),(980,563003286044188737),(981,7084360425570017443892),(982,1026926273861558336),(983,68727664713781),(984,55531511914516),(985,4362510344),(986,32947065962167474864832520),(987,10133700616),(988,8302034752697594978464),(989,69827377856604),(990,1121520017173307590),(991,468427692258238472),(992,55530035380265),(993,468429892288561160),(994,1824004582758588422),(995,1026919676791791668),(996,60480052568151),(997,563017029805252677),(998,57177826205734),(999,55531511914549),(1000,563009333156831302),(1001,4538191810746502094868),(1002,58035080926042198874169384),(1003,563009333223923732),(1004,563007134804615245),(1005,139653345689684),(1006,10804690952),(1007,869298644079460514),(1008,68725651431484),(1009,140203705860160),(1010,382843355278901268),(1011,46732801359908),(1012,11275468809),(1013,1013430327178879111),(1014,1823994135116398598),(1015,436895898602676292),(1016,53332153114644),(1017,53332622876704),(1018,6510329948),(1019,17114710209),(1020,136904701190294),(1021,8560329674632410701911),(1022,17114710241),(1023,6174728277),(1024,140200686092433),(1025,68725181653069),(1026,47834460635158),(1027,1121513967375269952),(1028,2751725590),(1029,572010485164728352),(1030,17046528094),(1031,1148544911525945506),(1032,6509994025),(1033,3557105696),(1034,2751725588),(1035,544994935452770340),(1036,55528894308390),(1037,76773910803985302521897000),(1038,1040437078246555688),(1039,53330676457513),(1040,53332153114677),(1041,563017030140862524),(1042,130857454854313),(1043,31435871780660139377623049),(1044,68725315903541),(1045,4058752127208035762198),(1046,8389320789),(1047,139646433427540),(1048,76775276074692851381338148),(1049,8389304402),(1050,1013430327178879174),(1051,140202833797313),(1052,37480722217145821701881900),(1053,17114603710),(1054,2617507847),(1055,8412580035474758303764),(1056,8191322699826899263520),(1057,314470321470415540720478142508),(1058,136904701575352),(1059,106115020112032),(1061,8412525993378942713876),(1062,1013428677844271264),(1063,1013428677844263072),(1064,14966300769),(1065,46732801286166),(1066,140200686059686),(1067,123709958054101),(1068,56630687973398),(1069,126455112474729),(1070,35738288988177),(1071,17114652894),(1072,127005942268039),(1073,1135032458745126981),(1074,1148541614534877334),(1075,495453140528324615),(1076,6510329941),(1077,56631627538470),(1078,17114652841),(1080,1139516821281816738),(1081,8275485590897981956027835883208736),(1082,69827377872958),(1083,1135033556780195901),(1084,563009333223759925),(1085,1144019870549327998),(1086,8389304373),(1087,6510256196),(1088,5704515592),(1090,382843355748802580),(1092,468429892288651341),(1093,3173137230899041058820),(1094,727940178934704265738150019078),(1095,14429987000),(1096,14429986997),(1097,53332421550148),(1098,69825498669088),(1099,109408386842632),(1100,17114521790),(1101,17114521793),(1102,222655533981702),(1103,123616465476733269268643844),(1104,55531042111529),(1105,1144034165945630846),(1106,563007134804648013),(1108,17114316895),(1109,486445941273698372),(1111,563003285440167968),(1112,16912310332),(1113,8389484636),(1114,53332018831392),(1116,68725651243067),(1117,8389361723),(1118,69827176046639),(1119,68725986992195),(1120,69825296998447),(1121,8707800048278948495422),(1122,14905446628855839596585),(1123,2089182),(1125,37480722203628425615786028),(1127,486445941139406933),(1129,269902968788186869195566759980),(1130,32038895664264827462058000),(1131,262472305868950137102397882384),(1132,33551602663459632861003820),(1133,57179973910569),(1134,571992889958408224),(1135,140202632118434),(1136,563000534513369133),(1137,32038858743756181790359570),(1138,1148524014361870368),(1141,47833252274185),(1142,68725651284027),(1143,68727664771137),(1144,3837386691975785865248),(1145,2089175),(1146,118210385920064),(1147,1135029716073300092),(1148,981902380337037398),(1150,454892702644117512),(1152,1148524020469465257),(1153,1117009263874285661),(1154,262470492037476332790708486148),(1155,50583642480708),(1156,1121527164670107745),(1157,57181383213061),(1158,468430992873914404),(1160,108308875231240),(1161,122408425186410819356295234),(1162,119688342092277903713206338),(1163,1004420928631717972),(1164,563003286044188704),(1165,17114521784),(1166,106115355779234),(1169,8302025743299115614368),(1170,68723839320096),(1172,69827377872990),(1173,15089670863666976956420),(1174,5838733319),(1176,4612154448320548937796),(1177,563007134804754509),(1178,55531511930965),(1179,98531291680774055686422596),(1181,2990405),(1182,4665266200863350616088533407465538),(1183,114905944997896),(1184,106115221545129),(1185,1148538315999994054),(1188,563017030878896181),(1190,6778749013),(1191,3837377666631099293704),(1192,1121527164602982497),(1193,37480722203628425615786021),(1194,262471701406067351385574752260),(1195,2751643668),(1196,8191286718314249896081),(1197,8389435477),(1198,436899747497435168),(1199,139648111247486),(1200,5704802357),(1201,4362256404),(1202,696387),(1203,69827377520690),(1204,5704589344),(1205,6510256169),(1206,6509740052),(1207,69827377668161),(1208,3557031958),(1209,6509994006),(1210,69827377725505),(1212,5839044627),(1213,5839020054),(1214,140202833731774),(1215,544974042382540808),(1216,8120721449),(1217,572025878461669447),(1218,17114456257),(1219,121504558719036),(1221,14227628085),(1222,2147647505),(1224,136904298913942),(1225,8389042226),(1226,6912925715),(1227,1148541614534819985),(1228,122060287959175),(1229,1013430876934611104),(1230,4362584124),(1231,8389140542),(1232,1148541614803255456),(1233,123709555335328),(1235,6979870728),(1236,562985691106394148),(1237,563003285440045109),(1238,495453140528414807),(1239,4362240017),(1240,1062977070777794597),(1241,1324083581899038729),(1242,125907236135081),(1244,6308945939),(1245,906210194384796718875747663942),(1246,127005942423702),(1247,1035926878462746676),(1248,572025877991931983),(1250,110016824845891427021455428),(1251,1121523865665331393),(1254,127558852591751),(1255,2109623158496576760461501847879684),(1256,2576128491667288936085707345477676),(1257,53332622811168),(1258,10804707336),(1260,32038674249289998237229062),(1261,1008926177124515936),(1262,262470492037476332790507159556),(1263,454892702778335252),(1264,8560118009301034123397),(1266,106115489988768),(1267,869295894696345762),(1268,1026919682362122292),(1269,468418896635412488),(1270,4464575992130506661895),(1272,130857387474983),(1273,53330676531248),(1274,125355600846953),(1275,468429890140897321),(1276,9187491977934352736390),(1278,468429893160902701),(1279,2150190453584401461496005454520324),(1280,12818817089),(1281,12752044055),(1282,11140587543),(1283,68726725238869),(1284,2089185),(1285,57177826205732),(1286,69827377856572),(1287,46733808074805),(1289,454896551270432809),(1290,6509723656),(1291,56631157776435),(1293,126457663250575),(1294,55531042127925),(1295,4362240008),(1297,14831853662),(1298,55531176370196),(1299,140202833838225),(1300,17114652897),(1301,2089191),(1302,47831507533831),(1303,47834460241940),(1304,123315119627687931564097602),(1305,12953493654),(1306,4612176961917619044372),(1307,238718270792957957),(1309,105561505751093),(1310,69825498636373),(1311,35737684967444),(1312,4021858607171692167176),(1313,68726724984891),(1314,140203236565190),(1315,29139474219027),(1317,2576168108166656024956687278940204),(1318,29140078370836),(1319,1639370194458026028),(1320,110016861721360227189096492),(1321,468422194566078471),(1323,122057871310900),(1324,139100301328436),(1326,69827377356839),(1327,68726724984883),(1328,123709958094993),(1329,1819512527668027438),(1330,136900472766504),(1332,123708011618466),(1333,981897982156111924),(1334,12148039780),(1335,468418346409451527),(1336,887255859863134228),(1337,101166613807254),(1338,35736879530001),(1339,67623992074276),(1340,869299194305093801),(1341,14905446628856040955950),(1342,1135006070466060309),(1343,1008905279020638229),(1344,1837528578062385196),(1345,563000534983155748),(1346,37782953708079374922121269),(1347,436895897461628969),(1348,2089055),(1349,88859885128368867581952006),(1350,136349106503689),(1351,1139534415481471136),(1352,47830903455763),(1354,6509895700),(1356,139099495890984),(1358,8301967182756507205777),(1359,10804961288),(1360,140203236532443),(1361,55531914207237),(1362,69825498677335),(1364,15089828501748629823497),(1365,35737148137504),(1367,8486529200182671515712),(1368,1026926276277772352),(1369,1144040757646008425),(1370,1328598176105644038),(1371,2576128489248662484062457617760260),(1372,1013402285940146216),(1373,32038969482772916761436166),(1374,15503704199),(1375,125355265302633),(1376,4362510377),(1377,139103723774005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755665,get4 s2755665 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755665 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89c106814704f9 0x81438a883101aa 0x51e1de86ff025e 0x116c2c485a303c5) (w 0x23c418182fd08ba 0x394048888a840b 0x764166820501ce 0x1c544188473102e)) (q (w 0x81608b870b0d9a 0x21ec0a580cf0e75 0x51c354820502c2 0x1bfc0b583a1025e) (w 0x53c35c8035077a 0xd6370882f0fb6 0x33e0d681a50549 0x211a0a3c14b12bd))) (q (q (w 0x31432d8809020a 0x10020a3c1470cee 0x1a442978727025e 0x51e37081470297) (w 0x1b840a38a330295 0x52e2d781e2828f 0x1a420a7c10901c9 0x1640eb42058a6e)) (q (w 0x16942bf85b30192 0xa9415081bd0b5a 0xd541e685e480b3 0x45c06c873f0756) (w 0x2a0c0598059041b 0x9440fc81f70416 0x4bc366871f040a 0x1aa4378852f0e4e)))) (q (q (q (w 0x184450540598a42 0x267222bc4b904a2 0x31c0a7458991c6 0x282c0e6806d0b12) (w 0x1aa425c84570e3e 0x1b842978727028e 0x4bc41780350de2 0x138c02c82570d9a)) (q (w 0x1b84297872709ca 0x1660a386a9006a 0x64a0a7c1090545 0x5c40a782390382) (w 0x26720a7c12f0e3e 0x17d42be82450472 0x14bc393871f09ce 0x1640a386a90dc2))) (q (q (w 0xcec19b88da8473 0x1aa40a781cd0472 0x53e41784bd028e 0x12f40a781d11415) (w 0x20bc0a386a9025e 0x836290820c829f 0xa9415081bd0325 0x2a0c19e820d019e)) (q (w 0x1a4412881f70416 0x1c2c0a78677029a 0x1c9c097871f00b2 0xd437886e10a5e) (w 0x146c09481470d52 0x1aa4370852f0e4e 0x12f45054035828e 0x4a625e867680b3))))) (q (q (q (q (w 0x1aa401a89a90409 0x14bc393812f028e 0xd443b440358dc2 0xfcc1f1876b11da) (w 0xb4a0a3c3f508ba 0x95c086414d8666 0x53e21583b4821b 0x82c0f4847f0e15)) (q (w 0x2c3b884a90586 0x81612880b70e4a 0x68e0d181a10415 0x8361f6880308b9) (w 0x8fc12b88010cf1 0xd8c1a08a6a8473 0xffc535424587ae 0xf8e297868e86c7))) (q (q (w 0x213c0d7899b14d5 0xde40c441af8392 0x35c068860c8313 0x11fe21a846a88af) (w 0x1d7c1fd85290cfd 0x1a4412b87850b13 0x17963af86791412 0x53e0a781890ec9)) (q (w 0x414083867d0c29 0x1b40a780c501ca 0x53e2f2822f0cba 0x1854308c3810ec9) (w 0x2c403680e7020e 0x14ec1e080cd0cba 0x14fa066c5290cfe 0x3361e080cd029e)))) (q (q (q (w 0x19fc3af83fb1269 0x1a0429485270d0a 0x1ac33840cd819a 0xdb41c086ad0c2a) (w 0x261c236406b8d0e 0x213c01b83628a77 0xc221b1c3bd08fe 0xb2443f447f85d2)) (q (w 0x19c63ff867e8c93 0xed233ec4f71251 0x1364340473f81aa 0x1a1433f83ed126a) (w 0x1a343af85270a52 0x1f6e1fa8aa48ecb 0x1a343b280cd0d05 0x134c416868e819b))) (q (q (w 0x1d9422386808ecb 0x1d96348874f0d22 0x87a3ffc4470d21 0x14cc365427784ee) (w 0x200e26d89429003 0x19440bc05d0af1 0x1a0a418c585105f 0x11940d748498216)) (q (w 0x212422e41af88c6 0x21be22583dd06da 0x15443781af0d05 0x1a42190c321035f) (w 0x9141ee885f12ea 0x6be4df81af0d1e 0x37c062827f0201 0xf64058810700d2)))))) (q (q (q (q (q (w 0x185423282450312 0x19e433f83210702 0x60206fc801035e 0x1a041d9818185be) (w 0x18541ff867f0016 0xdb423183810312 0x1a0a06fc0df048a 0x1e9a06fc0df10de)) (q (w 0x19c20d7c3dd06da 0xf74477432187fe 0x19e4346875f0a82 0xc82232c0df019a) (w 0x1a0c0c4868307ba 0x19c61b087348643 0x26644a183650d79 0xc84340867114d6))) (q (q (w 0x1a0c23184650d22 0x37c3468341048a 0xc8608b88ae848b 0x91406681af0cf1) (w 0xb0c43f40df81be 0x10fc2228a6a835f 0x14142218568848b 0x110e16287ee8683)) (q (w 0xc1a231c4fd0ac5 0x107c1b7855f06ae 0x11960c4846686af 0x13f6022845301c9) (w 0x115620f836f08a9 0x1a3a0dac1b500ed 0x11aa282c055021e 0xe5a235c46f01be)))) (q (q (q (w 0x86a1cbc0b50576 0x1d9c34740d181a2 0x1baa237c3ef07ea 0x225c1db456983ea) (w 0x1792338c39f0586 0x1eaa2f2c539019a 0x143a35ec539019a 0x1054511450f899a)) (q (w 0x1cd62028a6a8dd7 0xf5c37586830862 0x3fc0f9865c87af 0x115c338805700da) (w 0xd1c16b85870c2a 0x1a0c1cf82c3067e 0x69c24440ff9002 0x10d407f824485af))) (q (q (w 0x1cfc294868d07ae 0x116420a873e81ff 0xf7420286830216 0x1da412a827287af) (w 0x158c49481c50a92 0x9562e885c10a82 0xf8c34188510769 0xdf449144898eae)) (q (w 0x314050875307ae 0x1a0a1ebc0ff0912 0x122406283d712da 0xed21ebc0ff0142) (w 0x42c0708489818a 0xf5c12280ff0142 0x10ac2188a6a81ff 0x3fc34183d710ae))))) (q (q (q (q (w 0x131c0b0817e81ff 0xf5e1fa83e2848b 0xef4341810b08ba 0xc4122442b81fe) (w 0x1e403e860d05ee 0xc60f9808d0116 0x584263806f0f25 0x1f430682f700df)) (q (w 0xa8a045c63300f2 0x94c12186c11182 0x1cc07c80f7089a 0x46433c808b0112) (w 0x23c04a809b0062 0x15c03281f30af2 0x174432e80c50076 0x205407080e70baa))) (q (q (w 0x1a2433d810b112a 0x18541b7837306da 0xef4341842b06ea 0x205c2ea403181fe) (w 0x42c051889501ca 0x1a2433d837306de 0x20c448a401d803a 0x42c05183f308b6)) (q (w 0x314344867b003a 0x1a0c400803108ae 0x3fc1df868d077a 0x1ce48a86b0803b) (w 0x17405183f30af2 0x19ec085801f01ca 0xef434180310d12 0x3ac04f401f81fe)))) (q (q (q (w 0x12043dd83e28113 0x1834037865d02e6 0x1a1c1788a6b0112 0x26c226814d0eb2) (w 0x20f4022830b0612 0x24542e385790072 0xe4431986890cf6 0xc8c048801d0142)) (q (w 0xc400f80d901b6 0x1a3440083bd0d06 0xf8a00ec0ff077e 0xef434180898c4a) (w 0x1143df408b81fe 0x245400e85790c2a 0x1a2433d80ad0116 0x36406d83230122))) (q (q (w 0xef43418031003e 0x3fc1df868d1002 0x1eec0fd8478803b 0xb4c1f185411176) (w 0x244c1858309089a 0x174072808b008a 0x1cc2e385d30af2 0x42c05180ad112a)) (q (w 0xe441d086890cf6 0x1a341de86831002 0x7419880ff077e 0x245441780e6803f) (w 0xef434186890cf6 0xc600e833101fe 0x19ec018882f0d61 0x1a0c08580e70d12))))))) (q (q (q (q (q (q (w 0xc600f80ff077a 0xcc4344867b00e5 0xef4341810b003a 0x14cc342401d81fe) (w 0x20043438a8b00e7 0xb7c07f83bf0d1a 0xbcc037860c8117 0x384062809b0116)) (q (w 0xc4047801d0b3a 0x205432e80e700ba 0xef434186330216 0x161200ec01f01fe) (w 0x185408a806906ea 0xef43418801003a 0x7607f83bf0d1a 0x1a0c00e84150111))) (q (q (w 0x212200ec0ff077a 0x60200fc10506c6 0x119c08f861506da 0xef421986bf08d6) (w 0x334400801d0d22 0x1be1eb86828063 0x1ffa018c3dd0062 0xef42324089803a)) (q (w 0x15b2045c08907ba 0xec4347892504da 0xef401886790212 0x74348808900de) (w 0x1cd2037c06f0116 0xd1c16c408987fe 0x2cc3bf40338066 0x23e1a782248117)))) (q (q (q (w 0x1204527893b0299 0x24f204fc0290356 0x14743c840eb891a 0x1aaa07bc3ad074e) (w 0x1a5a07cc6c90a5e 0x12f400540ff84ae 0x7ee036897e8303 0x11b2112c2f31399)) (q (w 0x9161b683030fba 0x94e33284d30ccd 0x19fc346800b0d01 0x1b7426986ec85e3) (w 0xd6c1e6878e85e7 0xa7c2b18561037e 0x252419e854b1162 0xa7e12887850a82))) (q (q (w 0xc8e1ff84050151 0x1da2086c1d50219 0xa842aa81bd066e 0xd1e2c588ed054a) (w 0x15e21b1c0af0c69 0x1e321d8c773145a 0x1e142a880bb067a 0x15042a983cd0a82)) (q (w 0x2ee43a872b06b6 0xb241ce83dd06fd 0x14b4319864b157e 0x14bc32080b10a62) (w 0x12dc258864c86ff 0xdfc4cf865887af 0x1032215c26d0c6e 0x16542b987c50712))))) (q (q (q (q (w 0x10ce02e80650b1e 0xe7222bc2271281 0x56424b4397872e 0x119628b857082b3) (w 0xd4c27382cd060d 0x85223cc4d70ba2 0x85619a87bb066e 0x11e41a98a6f0af1)) (q (w 0xe9c1c5838d0ed2 0x27442fe8929075a 0xcd62d685af0b52 0xcde39581c51251) (w 0xffe1ff84050cc5 0x2a7223cc43510ad 0x12dc3e145498236 0x158e26b88d88aab))) (q (q (w 0x291a099c4af0265 0x1b441340a5814a 0x76625581d8895f 0xd1a0dcc1b904a9) (w 0x12c438942559166 0x1c4c2558708868f 0x12a428681e88ae3 0xab443c450d8016)) (q (w 0xab612882c3072a 0xe5643a8a051009 0xb0c06289b50f25 0xb7c0b08771100a) (w 0x161e269865903ca 0x21d2033c06706c5 0xb04522458b86ba 0x228c00c80150022)))) (q (q (q (w 0x81610286a88b83 0x28322e3c4b30e25 0x85a2e9c23f09c2 0x14d453e428b8516) (w 0xf441fc831a8c97 0x193606480c706be 0xdf42e084b70b69 0x140455081b106f2)) (q (w 0x6c60cb85590952 0x5fc0c282110ad9 0xb64008802f085a 0x52428a837906fa) (w 0x1c040f384ef136a 0xbe25481b110b6 0x15641eb843b11bd 0xbe1c8800b005e))) (q (q (w 0x6161fc85d90a45 0x130c16f84f70729 0x192c2c341b183ca 0x137c11382048423) (w 0x81626983a10e4e 0xb7c27b83950421 0x81426981e50986 0x79601781630a72)) (q (w 0x79434881b10d1d 0xbc26981630a6a 0x6c625e865e82c7 0x19720f2c4bd0ce9) (w 0x2af2102c4bd0a6a 0x79428681b104fe 0x6c6005820509a6 0x108410088b10635)))))) (q (q (q (q (q (w 0x18242eb84630a46 0x8140d889610056 0xe142a086db1382 0x79423b8039091a) (w 0x4a400584d302c6 0xae017800b02c6 0x1cec136829f0d95 0x63c0698abd0d3a)) (q (w 0x12dc35b89f5091a 0xbc35c84d30d9e 0x202015c02b0016 0xf944028185012e) (w 0xe143b8839905f6 0xe600584b70db6 0x182418d842108c5 0x1dc415b8038812f))) (q (q (w 0xe61c289c10a82 0x79204bca31012d 0x2c25483a10246 0xae269882d0056) (w 0x2dc51780c90071 0x12c43868535137e 0x2acc26983470e02 0xae017800b0056)) (q (w 0xbe2a183cd0aa5 0x279a01cc1a10909 0x1db442640d38442 0x14bc36b4129886a) (w 0x10c4361416389a6 0x6c61aa8982830b 0x3be07780f10f09 0x3c61a983511251)))) (q (q (q (w 0x19d20f2c52d0e01 0x71424b42019532 0x53418441c18382 0x10bc3dc414d8616) (w 0x14e43a38a7c838b 0xeca108c5290dbe 0xf043a242b789b6 0xb6451286ee85b3)) (q (w 0x14a436f85270e12 0x1c22108c6750422 0x149c3a042d98e1e 0xbee1c2875f016e) (w 0x1c24108870f0ebd 0x84429486de8423 0x58418a42118a4e 0x844015872286ab))) (q (q (w 0x1dc418280e6872b 0x2412182c7230016 0x1164022834f07be 0xe9c4e9845b0e5a) (w 0x1bf41c286c90e36 0x20121d9c0b5072a 0x2c1af80e50602 0xecc20d841710e6)) (q (w 0x1b2438d8305016a 0x1c8c1ca86fd070a 0xbec1ca86fd0216 0xc06220856c85f7) (w 0xe641c383890101 0x12ac4554081873a 0x1c3c2958680860b 0x235a1cac391078e))))) (q (q (q (q (w 0x3a21ccc3e507ee 0x44c53a80e5008a 0x22841a7831b11ae 0x12ec0fd88a50d16) (w 0x287a1d9c06d0592 0x23e21ebc06d0162 0x2a3c1ee86310686 0x99c0738105073a)) (q (w 0xc371806d0592 0x2c41ca870f0d02 0x1a62133c4770dde 0xe72133c26707ae) (w 0x2c413382c907f6 0x38455480e684cf 0x11ac01b873c8687 0x13944fe8a0c872b))) (q (q (w 0xf9620e833687af 0x18543a68239000d 0x19ec344837306ea 0xd4400e86910742) (w 0xc400f845d08b2 0x2a24348400787c6 0x114c3fa401f883a 0x167401380f7102a)) (q (w 0x12bc2ea89550612 0xe2c06e808f06e6 0x7c39483ad0a3a 0xb94258867b0d12) (w 0x235c0e988d2803f 0x3dc185890b141a 0x167441785790372 0x13e439b85d50192)))) (q (q (q (w 0x1a3c33d8689042a 0xe2c28c83a100aa 0x14741728491071a 0x27ac18540278962) (w 0x180430185b9105e 0x166c4d9403189fe 0x104011805d0aee 0xc41a9858d0616)) (q (w 0xe2c33d8689004e 0x125424881c3071a 0x9e258851d05ca 0x37601b869508d5) (w 0x150c2a2864d0751 0x1bc33f40f78a32 0x1f1c25a41b987da 0x43430a41d388ee))) (q (q (w 0x19fc1e183950236 0x33433c868d03a6 0xb7c21a87bc821b 0x7433f87c70f82) (w 0x1a3423b810d0d02 0x2112086ca090d22 0x212a0a7c3c1029e 0x25c23b867b01d2)) (q (w 0x3a6173867b0d12 0x1f020ccc4e30331 0x66423b87c701d2 0xb843e040e98a82) (w 0x1f1c0a7868101d2 0x43434385290cfe 0x11dc3468a090d22 0x210c247813281d3)))))))) (q (q (q (q (q (q (q (w 0x179c212892908c6 0x17442dd85410c0e 0x228433c834f0eca 0x2c2aa82cf0d16) (w 0x12ec33d86890766 0x3a6074844b00da 0x219406e80c513a9 0x37600e83bd0d22)) (q (w 0x13dc28087c90d0d 0x1b406e86810ffa 0x1e52099c691021b 0x2654435890b07ae) (w 0x1a2434386ad08e6 0x3920a7c4bb0cf6 0x25c1af80e301de 0x66633d8689042a))) (q (q (w 0x25c18887d90ca1 0x1f6418641d38b02 0x28c0714239858e 0xb340e9c1d306be) (w 0x25c02088db05ce 0xc4625d806d0472 0x66617c82cd0331 0x1a2411c81d3012d)) (q (w 0xe3c2d741d38cf6 0x294c0e98599117a 0x123404b83110332 0x1a240998541029e) (w 0x37434082390cf6 0x12ec03680e90cfe 0x18545138690829f 0x224185837101e2)))) (q (q (q (w 0x1a040a7834d05c2 0x12ec074867f01ba 0xb841e740dd80da 0x53e085880881d3) (w 0x148c39c847b02b5 0xf444aa80f70b42 0x7c33d86890afe 0x37434180e90472)) (q (w 0x5ca074c4bb00da 0x3de25d813913e2 0x31c1d283a301d1 0xb7c17380f7029e) (w 0x7c343850100da 0x289a074c0dd0d06 0x1a0c30a86910112 0xd341b7837101e2))) (q (q (w 0x1a241d3838b0baa 0xe8402a868f0cf6 0x1a0c210813281ef 0x3dc1a882750baa) (w 0x14e4178867b0d12 0x1f04163806d0616 0x235a07bc3a10976 0x42c08383510716)) (q (w 0x28b406483ad0756 0xc2c16380f70af2 0x1a244bc87c11216 0x3de03684bb0cf6) (w 0x33433c83af0ebd 0x10d423341338a72 0x1a0c0dc875e8273 0x1a0c35e814f8bca))))) (q (q (q (q (w 0x56e39f84150bca 0x14a429387c70cfd 0x19fc1f6879a8333 0x1794341875f0a52) (w 0x56e0cc815b0d02 0xd9434884c50aad 0x1794341875f0d02 0x17943d486828333)) (q (w 0x19fc29c80cd0cf2 0x278430641b98ebe 0x58432980d103ce 0x131431980d50456) (w 0x244c360856083a7 0x1b41ed830d06e6 0x8940e9865d13d2 0xb24262890909ee))) (q (q (w 0x45c33d868908ee 0x19fc29c80cd0cf2 0xefc0dc875f0a82 0x9d62f2868302b6) (w 0x244c06588c50265 0x1794341867b0d12 0x14e406686790cba 0x179445a86828197)) (q (w 0x32c0ad83bf0cfe 0x14e40668679022e 0x13dc0ad83bf0372 0x1a142f2868312a2) (w 0x130411281d304ea 0x66434882750d0a 0x242c26840cb86ca 0x165c2568473096a)))) (q (q (q (w 0x1a2439789310636 0x257425684730cf6 0x33433c875f022e 0x4ce2f286830a72) (w 0x3920ccc41b08b1 0x17541af8995105e 0xb1c16681990636 0x19ec344895d0266)) (q (w 0x19e42f28683022e 0x11fa099c539019a 0xb3c344839700ba 0x1d7c08b84ad0e5e) (w 0x1a0c29c80cd0cf2 0x53c33f87c70bca 0x1a1c342815b077e 0x162409940cd8196))) (q (q (w 0x1a1c06686810d5a 0x32e29386850196 0x17f418d84e7140d 0x4ce0678a0c819b) (w 0x181c20e854108c5 0x19ec344818b0ba2 0xfc41f08541091a 0x118a0a7c4710d1e)) (q (w 0x11620adc5d10c0e 0x1a44085841d029e 0x66625e8040829f 0x6e6065868d0cba) (w 0x3140dc8161043d 0x6c4078826d075a 0x108c238868f0e56 0x9b455e81228373)))))) (q (q (q (q (q (w 0xe8425084f70ac2 0x19e2091c161098e 0x150409141d3933e 0x622091c4710d1e) (w 0xcf4288878f0796 0x290c48e878509c2 0x170c1398233046a 0xcdc494860909ee)) (q (w 0x19ec344863308c6 0x1ca0c4c2930a82 0x19ec344836d0622 0x1a0c015867f091a) (w 0x32c34684710d1e 0x62439542258cba 0x474112846d082a 0x11c43478683091a))) (q (q (w 0x1dcc5168ab68313 0x19ec34482570212 0x19e4238868f0cba 0x48e0dc81230312) (w 0x154c12580dd00e5 0x11c434785410cba 0x32c346802b0cfe 0x131c26184f480e7)) (q (w 0x1014044850300e6 0x11c409183dd01be 0x1a34341802b0cfe 0x1ce348814f0196) (w 0x26f206ec4c71049 0x3444f0860d01ae 0x131c0b0822703e2 0x1a343d1855481bf)))) (q (q (q (w 0x1b02091c67f0196 0x14742b0840d0f8a 0x1f1c268414f8a2e 0x174219814f0d96) (w 0x1e4c0cf812300ca 0x11dc06e84f701aa 0x19fc33d86890c66 0x131c0b0816b003a)) (q (w 0x32c34680df0cf2 0x24e136809281bb 0x14b406fc68f10ea 0x37434284c309ee) (w 0x1a44039868102c2 0x37e52c80de81bb 0x1a3c49484150135 0x13dc06f849d14b2))) (q (q (w 0x37e34880730d02 0x1a3c2cb80f10199 0xb14165852d0286 0x5d40cc83090342) (w 0x127c0a982df02e6 0x81403684bf0942 0x19ec344868501be 0x1cc340801d0cfe)) (q (w 0x37432e868d0d22 0x20c1bb40df8196 0x11c072817508a2 0x177423182ef008a) (w 0x17542db86070b9e 0x1a2c3e0834f0ba2 0x1504164806d1142 0x19ec34484b9059e))))) (q (q (q (q (w 0x1a0400e867f091a 0x1e62041c0cb0d1a 0x173c4e282ef09fa 0x224c2e885d50bf6) (w 0x6ca091c889069e 0x21720a7c547079a 0x53c2e888d70d82 0x233c48388ca829f)) (q (w 0x13433c894f029e 0xd3c44481230d06 0x1f1c2c1806d0f82 0x11dc25c80830d1e) (w 0x19fc06e865d01be 0x1a240398681003a 0x1a34348848d0cf6 0x147426840738196))) (q (q (w 0x39c20680650866 0x37643680728107 0x4343418117028d 0x3dc4a780e9031a) (w 0xbc433d868900da 0x1a3402a868f0972 0x197403986810196 0x1fdc33c40df81ba)) (q (w 0x37e039850101be 0x1a34102853305e1 0x37c34280cb01ba 0x111c092807281bb) (w 0x1cc14880dd00e6 0x37601981b680e7 0x32c3468073137d 0xbc4479869081bf)))) (q (q (q (w 0x3a6065839101be 0x152407bc7030c29 0x40c08d80f6821b 0xeec08682f7009e) (w 0xbc421a80d500e6 0x13e065839101be 0xb0c3e389b50cb9 0x1a4151830903aa)) (q (w 0x13bc28740f78226 0x155421984d0821b 0x1a143e384731216 0x1a3433d816b021a) (w 0x23b42d7410d8196 0x3c427d8399019a 0x1f1c296868f10ea 0x1040fd85550666))) (q (q (w 0x7b4086865d00da 0x142407b86150702 0x19ec34483bb05be 0xe44178868d0d0e) (w 0x9b434185590196 0x13c1468289033e 0x1cc3198683086a 0xe4406f82f101aa)) (q (w 0x1fca027c0e90196 0x3541e483b5082a 0x32c1c880df05e2 0x13e02781170896) (w 0x292a013c0270e51 0x9bc13881a513a2 0x19ec34481d3075e 0xfa41fe85410526))))))) (q (q (q (q (q (q (w 0x1a1c12b8785141a 0x154347868100e6 0x156027867f003a 0x95c06fc25508b9) (w 0x7c34040e987ea 0x32c346845900de 0x3de02a8a5680df 0x13c33f806f082a)) (q (w 0x1a0c08b80730d0e 0x6ec0df8496809f 0x3da037c1c10546 0x13c02a86910876) (w 0x1c1f7867e809f 0x18541ba850508ba 0x13c33c81050232 0x32c00f868c80ab))) (q (q (w 0xee200fc0730d0e 0x1f403c82f70792 0x1a0400380d50206 0x10541ba8615003e) (w 0x1cc237845908ba 0x19e413f80cb0896 0x1e0858055009e 0x7e027818f0cf1)) (q (w 0x1cc34384b30cba 0x1a0a02ac0cb0d1a 0x11b200fc007003e 0xbc421d89850112) (w 0x1cc08e806b0742 0x1a0c027867900aa 0x1974065868d000e 0x72c02c4079803e)))) (q (q (q (w 0x8fc2a782af013e 0x1504236853b07ba 0x1f420a802680fb 0xac17284b50082) (w 0x9fc03c869100d6 0x1343478687023a 0x1a0c02a801f0cba 0x1cc0278679000e)) (q (w 0x9da00fc0cb0d1a 0x72c48e817502a6 0x9c24d82ae804f 0x63c06a865d00da) (w 0x1a3c02a863304fe 0x13c33c8683009a 0x7c340801d0cfe 0x263430a4027800e))) (q (q (w 0x9c082811f0162 0x1c341804f0cf2 0x7c340801d0cfe 0x7441b8690803b) (w 0x1c341801f0d02 0x3a2003c04f0cf2 0x424041401d8222 0x9e15d839a803f)) (q (w 0x1a027c3691435 0xce43e540558fbe 0x10b421b88f880d7 0xfec058873080e7) (w 0x1f613386d080f3 0x1b12041c3ef0dbd 0xbec36f408982f6 0x92445c40cb8dde))))) (q (q (q (q (w 0x4361a8845c81ef 0x1e22089c72f0811 0x48e4c9825d07ea 0x28320a3c221000d) (w 0x29a4003414f84ba 0x62605b878082f7 0x636378802b0dc1 0x6e627082c31361)) (q (w 0x74e47c802b0a25 0x1b5a0eac847000d 0x15a20f6c6e70056 0x1a102c5bf0ba6) (w 0x97439842219122 0x8ce2de8272844b 0x283411ac1ab0415 0x14dc065425584b6))) (q (q (w 0x29e440781c684cf 0x58c37341c78556 0x9ce2bd86e282c7 0x187a089c3ef0225) (w 0x1694119406780ce 0x84e10983b68467 0x1bf213ac51b1291 0x193c09d42778422)) (q (w 0x9d613a82068277 0x94c372870f0da1 0x1a743878696851b 0xe0018006858f) (w 0x14a4165c70f0da5 0x2112166c5270de6 0x19a4167c22b06aa 0x1a166c4c5059a)))) (q (q (q (w 0xb3616682e78a56 0x27e418e837909e9 0x21142628527093e 0x3600686d085df) (w 0x32178c5410f5d 0x14a429380d50f5e 0xbe629580070a82 0xbe617c85250421)) (q (w 0x13141b282cf0ced 0x1c3c385431185f2 0x1c2c38786e0863b 0x14ac003831106ca) (w 0xbe6294852705f2 0xa32188c31d0ced 0x197a146c00708e2 0xbe416642c7858e))) (q (q (w 0x13dc2c5821085f3 0xc44292886105de 0xf0400683650ff2 0x1c29482f9108a) (w 0xbbe29382cd0a56 0x1c29383650621 0x3400382f10a56 0xbbc115828d0422)) (q (w 0xb3429385290a56 0x84616682f91322 0x1b42146c4c5059d 0x1a62166c6e1047a) (w 0xb3e4d580b7065e 0x1314108844b0789 0xb3411482ce85df 0x14ac00380cb05de)))))) (q (q (q (q (q (w 0x13dc1b285250a52 0xb3626282111212 0xc4426c8787058d 0x206433242cf87da) (w 0xc540a982cf0daa 0x1c10885270a7e 0x14a414684c50a56 0x84a167c2cd06ca)) (q (w 0x87a109c2110aea 0x84c16380d50ec2 0x149c16782290a7a 0x14a4146852b000e) (w 0x1b7a108c2cd0422 0x84438486750e1e 0x1c29385290a4a 0x273a108c28d0a56))) (q (q (w 0xb8419a4213907a 0x26ac001428d8366 0xb363e7870a858f 0x1992074c02f01d1) (w 0x95c33a42cf8592 0x1a62178c65f05df 0x1f437242f984ae 0x44e085811280fb)) (q (w 0x7a2188c43f13b5 0x14c400341e98586 0x92e1258842862b 0x19a429486490cc9) (w 0x268c054431d94ca 0xa4c55c81c5006e 0x2a618e83c3006f 0xada197c11d0639)))) (q (q (q (w 0xade1088435109e 0x199c129882905f5 0xcbc1308007056e 0x1994114831d0c5e) (w 0x20b417d42b78152 0xadc1e082530cce 0x2a60548665063a 0x94a15bc09d10b5)) (q (w 0xc7644d82538a5e 0xc7618e83f50ce9 0xc7618e810b11c9 0x19da197c44912b1) (w 0xb9449f431d863a 0x494191866d08da 0x2ae421d8287130a 0xef433386770526))) (q (q (w 0x49618e87e90cd2 0xa044be8323144d 0x2a433982b7024a 0xdc33b831d0cd2) (w 0x199a01bc31d0cd2 0xdc332802b106e 0xc7433480a90ce6 0x1c8426440378cee)) (q (w 0x19bc058887f07de 0xade0918668824b 0x147c28e847d0fcd 0x206c003431d816e) (w 0xdbc226815a8647 0x4ce09986c082b7 0xce633682110ce5 0x237a1a6c37d0ee9))))) (q (q (q (q (w 0xfd43cb4353888e 0x2a429587d486ab 0x2a6332867507da 0x200a1b2c2510f2d) (w 0x2a21b4c327087a 0x7fc38d40a98a52 0x424057829c83ff 0x25240d08a7686db)) (q (w 0x68612680cf054a 0x1a0a2c145000d 0x83c003426584ca 0x30e0fe80c2841f) (w 0x1a1b8c537000d 0x8b4003438d8a6a 0x88e1118006845b 0x1a118c1fd0461))) (q (q (w 0x9ec003438f8ef2 0xe56316800684f7 0x1a196c32d000d 0x7f453f43298652) (w 0xb46168800683fb 0x1a1ccca6d000d 0x97c003426184c2 0x34e069800684bf)) (q (w 0x1a133c267000d 0x843f24007838e 0x6c418540218046 0x21f40ea402381e2) (w 0x1b4402680cb023a 0x1a41b141b18c8a 0xe6e1c0861f038f 0x1cc2b4867d0de1)))) (q (q (q (w 0x47c23684e1082a 0x146c30f83dd0aa2 0x2bc4c981c70f2e 0x134377825d0736) (w 0x24a44d086f080e7 0x11b42b4841509ee 0x187c2a8811f09c2 0x9744c981c70a36)) (q (w 0x10141be804d0dde 0x6c41b881b100e6 0xe6e28e849280e7 0x28da1d1c293100d) (w 0x227454843a78166 0x1b042d48a2d0af2 0xea646e877304de 0xe21d5c0a31521))) (q (q (w 0x274c2ea4039834a 0x36605980d90af2 0x1bf41d9c4790ddd 0xbea1e6c6df0773) (w 0xe3400142fb89a6 0xf460988a40879f 0x16042fe825d09d1 0x5dc3cf8751007a)) (q (w 0x82c4fe81f90d5e 0x277c28f84870676 0x199c30784b9026e 0xf5e0f8890082ef) (w 0x25241edc33d09cd 0x1da21f1c2510aa6 0xab430c418b8316 0xab61f6836504a2))))))))) (q (q (q (q (q (q (q (q (w 0x169c1c1813707b5 0xaec50e43db830e 0xfe609186ee8577 0x21c41fc44098a5a) (w 0x5b40bb43f98c8a 0x1b9414780af01ce 0xfe415781050812 0x1404373832d0966)) (q (w 0x15ac333828109ee 0x19c196416d8502 0x19140b6880f03ea 0x19e33386e30502) (w 0x19c0ca85070fc5 0xfe2033c69900e6 0x19c1eb82d108ae 0x1a6432280730dc6))) (q (q (w 0x190c230874e80cf 0xe8c26785ab078a 0x199c294807c82db 0x19c376852702da) (w 0x47413040678d32 0x116420d80e880fb 0x3a6333866905e2 0x9d20b6c25d06a9)) (q (w 0x28c1a1417784a2 0x3a433a42618762 0x19a432f81110cc2 0x3a6225867507ea) (w 0x94c074883b0cd1 0x3a61488559006e 0x5664338ab502b1 0x5ea074c47901d1)))) (q (q (q (w 0xbec100417b8c5e 0x2834067814a8403 0x19bc17781090aa6 0x9c42a0854b0cc2) (w 0x108c177899d04de 0xa820a5c2010a96 0x3a433b41338266 0x95c49687ed0266)) (q (w 0x26e4330866f0212 0x3a610086250cd2 0x184c0e38ab903a9 0x814099c65f0c5e) (w 0x24a439584f704da 0x19a4074865f006e 0x4ca074c2010c4a 0x26540ac41338526))) (q (q (w 0x1404336885b05ca 0x52c33b856f09ee 0x9b40de80e9082a 0xbc41d781090542) (w 0x199c100852f0cc2 0xa320a5c65f08f2 0x9740bd41598a82 0x52c23c86670402)) (q (w 0x11b41c0813282f7 0x2ae407483dd082a 0xdc0bd85410aa6 0xa4c23c86670402) (w 0x4ce15b80e98296 0xf840d283930315 0x45c2b382a507e2 0x150412887851292))))) (q (q (q (q (w 0x156419186248297 0x4cc0748669006e 0x741a8876a8267 0x762a9854308ba) (w 0x45c178817b87ea 0x19a433081330cbe 0x19d2074c54b01d2 0x19ca074c0e90a5e)) (q (w 0x283a074c0e90a52 0x4ce12880b703d2 0x62e05b8a350311 0x696074887d0cc9) (w 0xe340d2852d0ce9 0x7a62e68936834b 0xf0441a87eb05ed 0xb141b983068403))) (q (q (w 0x22f40dd86f8840b 0x94e13785ae8377 0x199409283ef0219 0x20b417d410d81d2) (w 0x9d60748665024b 0x80610883270401 0x2a02147c4fb10e9 0x110c43c81410b2e)) (q (w 0x11dc41185191506 0x2fe1b280bf04a2 0x208c05f851b11c1 0x4343f940bf84a2) (w 0x4360748665022e 0xade1ce83330991 0x94443c8a850c31 0x16e40f442c587da)))) (q (q (q (w 0x94101892a83d3 0x1c64449839d0636 0x11544fa84e309ca 0xfb433987bb0f0a) (w 0x198433786750152 0x19940d2866b059e 0xfc2b940a981d2 0x2224102858f061a)) (q (w 0x941c488cb027e 0x4fe0d682d6804b 0x11541ce80250f31 0x7a2012c8930f3a) (w 0x145c1f5835702b6 0x224c0768483119e 0x27d4256833881db 0x15520adc1a50cd6))) (q (q (w 0xe720f4c30d069e 0x13433a42058a9a 0x19940d2866b12b6 0x2c400f42d181d2) (w 0xb4432f801f8eee 0x19ac33082cf02b6 0xb460748665034a 0x436168810d0cd1)) (q (w 0x1ec40d580bd0049 0x2a4076854b0e32 0x197c01b82cf02b6 0xb4433483ef021a) (w 0x3a433286610cde 0x9613a81a50cd6 0xdea01bc4bd00bd 0x1cdc376405f8872)))))) (q (q (q (q (q (w 0x15941ea84248153 0x2c431a40e98ac2 0xf4023855481db 0x11e2788510807b) (w 0x3c427c842306b1 0x4361f687d681e3 0x222a041c3f50105 0x19c378415b808a)) (q (w 0x7c60f88024834b 0x9d645a874d08b1 0x17ac2f784b90015 0xb462678024859f) (w 0x158a16bc4450621 0x14b437242ef86b6 0x6f430d42f1896e 0xa9401d82a106da))) (q (q (w 0x2bc12780e701c2 0x138c0358304837b 0x2dc12e888480d7 0xb0c299838d0bde) (w 0xb7217bc52d0be6 0x56217bc2f708f2 0x56607a833505ca 0x5644e881090725)) (q (w 0x95c1e98a0d0ace 0x12dc2a0818f0c6e 0x168c446814682b3 0x12d41708097042e) (w 0x4b413f806d03f6 0x25a0c7c4b714a6 0xb842b380bb04a6 0x7ec25a825707a6)))) (q (q (q (w 0x564012818f0c6e 0x14a432a40978a82 0xb0c15a85c5012e 0x14bc2f985eb0662) (w 0xafc17b85ff05aa 0x544513801a812f 0x1b1c215821f018a 0x196c1a2812d0a52)) (q (w 0x54615f8637012e 0x196c0a8811d1341 0xafc1a2833f012e 0x195204bc53305b6) (w 0x25c2f7802b0a4e 0xb7415f82f70bfe 0x6bc3054097812e 0x14bc0a8c5ef012e))) (q (q (w 0xdc20acc2bf0cb2 0x54404b860b0246 0x1fec012409782b2 0x5bc1bf85f282a3) (w 0x14bc2f941598be6 0xcac06a80aa82df 0x564192831f0be6 0x2ac16083b702de)) (q (w 0xc9418f85f30656 0x112c0b783c902b2 0x4242c940ab8a72 0xad405b818f849e) (w 0x182c02685f105f6 0x17cc0b785ef0156 0x2ac29286628157 0xc9418f85f30656))))) (q (q (q (q (w 0xbec07c40ab82b2 0x56617d81fe81f3 0x77a0b7c43505ad 0x46c02f41af850a) (w 0x77625d81dc80bf 0x234a0efc4d50d69 0x6fc0dd41ff89aa 0x94e25589ba8377)) (q (w 0x7a2142c5410acd 0xbac07841e9896e 0x8e625b823881e3 0x82003c12d000d) (w 0x11cc0ec4021816a 0x4b60f38024816b 0x920a2c1450049 0x131c01241d9899a))) (q (q (w 0x8ae115802483cf 0x92117c22f0049 0x8b40124227844e 0x7ce0f98024845b) (w 0x92111c2230049 0x584012415d82ba 0x5260a4802482c3 0x920bcc1790049)) (q (w 0x5f4012415f82be 0x60e0c1802482fb 0x5a2012c17f0049 0x5ac038416982d6) (w 0x5ae0b5823080e3 0xc2089c0b10225 0x2ac18a403189ae 0xf4450640ab8be6)))) (q (q (q (w 0x18940b7417f84b6 0xc7c160809b082a 0x21f4055416f8156 0xafe0b084a28463) (w 0x1ec216ac1f10305 0xfb438c86190406 0xb0424f42038592 0xb062fb85010bb6)) (q (w 0xb2424c82050e85 0x81450742d7816e 0x62e05b818b0902 0x9fc0b082270439) (w 0xb6e09180aa840b 0x1e5a160c1e70581 0xe7c057825d07ba 0x182c1de80970186))) (q (q (w 0x2ac11885ef05b6 0x1e1421d85f68463 0xe7c1ee80ab04ba 0x17da16ec0970186) (w 0xf743c282e18e9e 0xb74061839f04ba 0xd9216ec0970156 0x30c1cf80af07ba)) (q (w 0xb742f880970156 0xa1409d81de812f 0x6c0fb8a270bee 0x81c10581ab067a) (w 0x9441b28177135e 0x17fc05585c5056a 0x89c15840c38462 0x6ae13f813b83e2))))))) (q (q (q (q (q (q (w 0x7c2158c20b026e 0x8fc15781cb13ee 0xac613f84b70562 0x47415885330bd5) (w 0xf0c36380c30be2 0x17c2061c0af012e 0x9741b2878505c2 0x30c1ee845f015e)) (q (w 0x182a04bc0ab012e 0x17aa04bc09705b6 0x17bc05b8527144a 0x30e11885ff012e) (w 0x17fc01588210c15 0x25e04b85ef0462 0x25e04b80c30d8d 0x17ba061c6c705ce))) (q (q (w 0x16c2118c4791102 0x64415142b1917a 0x15041c983d30562 0xe342f580ab0b8a) (w 0x17da0c8c0970446 0x1a411181911236 0x17c4118806d012e 0x2341a581b48323)) (q (w 0x8b408f846d0566 0xe0402b80970322 0x1b4034801b03e6 0xe620c8c4350462) (w 0x25c055807d12b6 0xd2c0cb8076836b 0x7d40468a6102de 0x41c00d84350702)))) (q (q (q (w 0x8b40388191020a 0x17c2038c1b5012e 0x1c60c880710212 0x41c2f886110035) (w 0x1c42f783bd0212 0x25c110401b8322 0xd4401780de80e3 0xad422c825708ba)) (q (w 0x17c408b80ab07ea 0x6e038801b0c16 0xb02017c0970719 0xb3c2558605147a) (w 0xac305802f0bd6 0x17fc06183910016 0x227c304402f8036 0xb9407582530716))) (q (q (w 0xdc42f74071932a 0x277203bc097005e 0x92046c6a31546 0x7cc04bc16103ce) (w 0x30e25183468157 0x37e0af81670b8d 0x9609681490049 0x14c02580eb8f26)) (q (w 0x37c36780c3097a 0x1964075404b8cb2 0x34400d405381aa 0x6da00dc02d02f2) (w 0xb0c0198a0f047e 0x13bc299848b0dbe 0x35400d8793025a 0x12841b382f500a6))))) (q (q (q (q (w 0xd1c06184bd071a 0xb5200dc6590d9e 0x14cc384402d844e 0x93c3d081bc8067) (w 0x12c00d4053815e 0x14a025c1610037 0x1b2438d80c38212 0x1f1431c857e81a3)) (q (w 0x3ae11682aa81bf 0x6120afc3ed10f1 0x10d436841678782 0x7c40ec851482df) (w 0x5320bcc37d09da 0x1d2413441918b96 0x2b0c0b141978896 0x10c4e741b58742))) (q (q (w 0x4f407181f913fe 0x2064036813713be 0xfc02280e2837b 0x11604e869a807f) (w 0x60e0b081e70305 0xa3a118c2490eb5 0x1c14310425384e2 0x210c2b082831252)) (q (w 0xbb2134c54108e6 0x12c437a428f883a 0x5961b081648563 0x1f32159c36b0775) (w 0x124c01f863b037e 0x89c0a98131092a 0x82c28f8219043e 0x1bd437b86b3040e)))) (q (q (q (w 0xfe0578281013a 0x5720dfc0d5047e 0x34c08280c51012 0x9940ea838f00aa) (w 0x85a02ac647037e 0xa040a3825f000e 0x9f40288168800f 0x6bc0f881eb0516)) (q (w 0xd4a028c2810556 0x2743238169032a 0x34c501897081a7 0x2740038051044e) (w 0xd4a028c2810c8e 0x191c08282af03d6 0x35c12e803e81a7 0xa0400380d300a2))) (q (q (w 0x1bf2003c6fd00aa 0x14b4379403f862a 0x1b4c05e8a3f026e 0x1bf434d803f0a5e) (w 0x1b4c3aa86f280a3 0x14b434d86fd0a5e 0x16344a940558dfa 0x2f62398499121a)) (q (w 0x34e4b980c50431 0xaca06bc1c70c55 0x13434b416582ca 0x163409f883882d3) (w 0x1d0c24c839d070e 0x1a743d6883f08e6 0x1a4c2a580b70a5a 0xba43ac413f8962)))))) (q (q (q (q (q (w 0x22942c68397007a 0x1a843d6869d08e6 0x23c038403d8962 0x12bc499890b0616) (w 0x65623984b105ca 0x1da0d7c2d90dbd 0x4600c80150022 0x213c008401586f2)) (q (w 0xef408e8129038a 0x47608f84a68033 0x14841c583a712a9 0x6f4019411f8e52) (w 0x1c6c36480af149a 0x6fe1ec84108253 0x1b920e2c4470769 0x2c1f682c5017e))) (q (q (w 0x7ae2858696817f 0x17e205fc0bf0da1 0xc5210fc1410b22 0x3540e2425f8e3a) (w 0x71405f80ca838b 0x97c00585390792 0x716111891a817f 0x9d41c6868b0dc9)) (q (w 0x246419083ed06a2 0x32c37486af022e 0x2c12f80bf038a 0x7941a340bf8ab2) (w 0x9d638084a9055a 0x9d413ec38d0e01 0x3fc00e40bf817e 0xc5200ec6ab07ea)))) (q (q (q (w 0x45c35586d900a6 0x14c00e86de80a7 0xda200ec0bf022e 0x2f419885e10792) (w 0x14b43d6869d1126 0x1a4c29c854b0682 0x1a5c34f84b103d6 0x6e41ce4053803a)) (q (w 0xfb405b8189021a 0xfb401e81d9071a 0x1a5c34f80530d4e 0x764099401d803a) (w 0x1a6c02a82d70de6 0x2c0e286e2807b 0x1bd401e86d30962 0x76504801d0da6))) (q (q (w 0x4201ec21f07c5 0x2762029c97d0602 0x226c00e40bd8386 0x2dc3f882b0817f) (w 0x7414980670016 0x89c06940ff817e 0x7407f86d304fe 0x25f40bc81d281a7)) (q (w 0x654140807b0daa 0xac35581690dbe 0x156406981b103da 0x34e05f801d0526) (w 0xa4c033827d0015 0x3fe00e80d3017e 0xe340a9886b0da9 0x1b5c368822d10aa))))) (q (q (q (q (w 0x7406980bf01fe 0x2fe2ac88f4803b 0x34e11881df02ed 0x1e201ec03d0b4d) (w 0x4c01740ff84ae 0x49a017c017001e 0x1902086c3ed0fc2 0x80c353402f805e)) (q (w 0x5842ad41278d3a 0x14040b084a08267 0x740bcc1e702ef 0xde0ab8036803b) (w 0x55e12485451045 0x720c4c3c90769 0x2a1c02a41b1897a 0x37a02ac01d0526))) (q (q (w 0x69c0a1859507de 0x54c0ba817100b6 0x14b406586c90ab6 0x45c32b84770c7a) (w 0x6c400e82fb0006 0x19a01fc055007e 0x23d202dc2fb017e 0xbec01f80671136)) (q (w 0x2fe43e803f8ab2 0x50e25c838d0de5 0x7520b8c3af007d 0xbe017874f0c7e) (w 0x2fc1d083cf0039 0x2fc0c08066817f 0x1b8a05fc171003a 0x1bd4259800b000e)))) (q (q (q (w 0x5c405f869b013a 0xfe00e803f0a96 0x186205fc33b03bd 0xfa0b8c3ed14a2) (w 0x1c34d403f9412 0x226413f805a8303 0x154c0d6854e80b7 0x57c05f8618834f)) (q (w 0x34a05fc25102ae 0x2fc0fe87a507ee 0x1540e881cd08ee 0x122202ac01d007e) (w 0x14e440483c911ee 0xc54084801d0ab2 0xdbc066405580aa 0x5c414d820d08ba))) (q (q (w 0x23b42be85af0bea 0x15205fc8bf07da 0x3540c4405581fe 0x156429c802f039e) (w 0x15402d83ed10fa 0x15402d854b0302 0x14438e8002805f 0xa4c017800b003a)) (q (w 0x21f4001405181fe 0x152c0c0800b003a 0xbe017805100b6 0x2c033825f0195) (w 0x2fc23b82c680a3 0x1b8c0e681d100a2 0x2c0ed802f00ce 0x7425e803f003a)))))))) (q (q (q (q (q (q (q (w 0x245c463402f9412 0x66a01fc02f0ab2 0xa4420a856b09ee 0x1b44463802f0dae) (w 0x12f4515803f005e 0x414409401d803a 0xbfc3db83ba805f 0x95c0bd403f85be)) (q (w 0x3c009807680a3 0x444028400f802e 0x14bc09183468027 0xca00bc01d0562) (w 0x14bc389823b08e6 0x7406a809b05be 0xf2028c1230067 0x119411d819308e6))) (q (q (w 0xa842c980b30342 0x1c34d825100de 0x41401980510dea 0xb7c02780890206) (w 0xa4406a809b076a 0x7429785590a72 0x1e09983a103b6 0x1c2548177002e)) (q (w 0x7423c801d06e2 0x5e06886a6800f 0x1c29c816b1235 0xe841e740338e9e) (w 0x5ca01ec033000e 0x7ec0218a43013e 0x24401f888b0326 0x21040728773039a)))) (q (q (q (w 0x24941d78aab102a 0xe442ac810904ae 0x1b40a186b30dee 0xcc00e83150dfa) (w 0x1e01e83a1000e 0xcc00382210d35 0x11e400e4007807a 0x1b82003c447000e)) (q (w 0x1d4052403387de 0x245415d8591105e 0x8602e8021083e 0x116c1b78303004d) (w 0x164c0ed8020804f 0x39c45a89610742 0x20340134021816e 0x1cbc04040218042))) (q (q (w 0x22d4010871f0066 0x2bc073806500ba 0x89c1314021800e 0x63c0e386970c3a) (w 0x1aac3c186df015e 0x1c1d080210dc2 0x5744384021801e 0x157c3e98564804f)) (q (w 0x8608580208067 0x8201ec12f0149 0xb4c1ab403f92d6 0x17ec09a81ff0b92) (w 0x9241ed85a71426 0x15040c381f70706 0x13aa028c3e107e2 0x1c1c161812f03b2))))) (q (q (q (q (w 0x2dc3a188850416 0x107c27c856480ab 0x19e1f7876280b7 0x19c037c3f50e45) (w 0x1de115891a80eb 0x8ac06a835d046d 0x1dc393408180ea 0x52406e848a80ef)) (q (w 0xd72048c12d09de 0x3c539409f8456 0x24424c8708817f 0x8fc12688cb017e) (w 0x35404f82a100b6 0x1c4c36482d10456 0xfac36f81170422 0x1dc29486df07be))) (q (q (w 0x207c03380750102 0x19e38786f280b7 0x441be816f08cd 0xf041d081670402) (w 0x9da03ac5290da6 0xf7403a83fb0a4a 0xdf409c407580b6 0x1de0b382010022)) (q (w 0x1bec1fd84790db9 0x42040c07500b6 0x27e1a681c9030a 0x10d404f80810e45) (w 0xf7403a805b0df6 0xfec02a87228103 0x2b0404083bd0dba 0x1d402d86fb049e)))) (q (q (q (w 0x1d608a898c80b7 0x149429480830da5 0x1a6c1f686a68103 0xb44117853e813f) (w 0x6bc1f68066817f 0xe4404f8527017e 0x19e02d85250102 0x20c36983fb04ed)) (q (w 0x19e03383bf0a4a 0x240a040c02905a5 0x1bc03386fb0a5e 0x1b72033c0670df6) (w 0x13439183fb0032 0x16e02d86a500ce 0x19c02d83c100ed 0x9c155405b87ba))) (q (q (w 0x35413f8027843a 0x9a033c00f044e 0x19a013c00f044e 0x89c447406783e2) (w 0x222c04a80fa80df 0x194362805b0742 0x45c4b180e70076 0x1bc35280af049e)) (q (w 0x1bec08588150df6 0x5b43914077815e 0x13e027809a812b 0x9e204dc4350e7d) (w 0x3c13d409f801e 0x34e0078412819b 0x98a06ec00f0511 0x3c3c940fb801e)))))) (q (q (q (q (q (w 0x4b600783528223 0x1a92007c00f00f9 0x89203ec0770032 0x1a94026872300b6) (w 0x1f436e80b700ee 0x4ce3d286dc80fb 0x15629980550db9 0x4cc03bc47900ed)) (q (w 0x93c02d80550e46 0x1dc36e405580fa 0x16c02a8707129a 0x154560807c80ab) (w 0x354027810280ab 0x5540dd8174809f 0x1b4c0fe87b080ef 0x1c9c4d586e080fb))) (q (q (w 0x4ce117888e8207 0x4e609985250d4d 0x50e10881330d3d 0x12b429481270d2d) (w 0x152c0a181330d3a 0x49e02a85270272 0x14a41e0807d0de5 0xb5c34b407d817e)) (q (w 0x1f434f869d0a52 0x149413b85270422 0x1f602a805b024e 0x2fe36a80b71529) (w 0x10040d7802f01a5 0x149c05f81370452 0xbe02a807d0a52 0x26a05fc2cb0de5)))) (q (q (q (w 0x132c29480bf0782 0x149c4e380be8137 0x154017809b0a52 0x204403e402f80fa) (w 0x149420082768137 0x26c293869d026e 0xbe03e8055005e 0x1b7a03ec2cd0dc1)) (q (w 0x1ec4384409b8f0e 0x40c04d89ab016e 0x26e29385290a4a 0x149413b878700f9) (w 0x154293809b0a52 0xbe479802f00b6 0x1563138a8d0bd1 0xd7a02dc0af12ad))) (q (q (w 0x1f6200805b026a 0x108439583370465 0x1c4420e80a88137 0x152054c02f0dda) (w 0x255c1134055815e 0x2bc02a81f5023a 0x1c9435280a90df6 0xb9445483ac80ab)) (q (w 0x154143802f0dda 0x48202ac6a50e22 0x79c15f40a98166 0x10741d682df12ae) (w 0x2a401786ed0e4a 0x12343628725083a 0x27402a802f0dda 0x4ea02ac0550d4a))))) (q (q (q (q (w 0x1543a5827f00b6 0x7c401340558d4a 0x202c135872480b7 0x16c39183f50216) (w 0x15413f80c5044e 0x204401786ed0d4a 0x14cc2f6870680ab 0x1d2c02687230276)) (q (w 0x1a9413f80550df6 0x1b7409286ec80ab 0x5f202ac02f00aa 0xbca02dc22702c2) (w 0x25401780a98a5e 0x167a04ac6fb015e 0x29840f0807f008e 0x46c1c0805f03e6))) (q (q (w 0x71c073862700ae 0x15408480af1412 0x2b0c04a82f3080e 0x11e01786ed0e46) (w 0x1b402fc7b300a9 0xa743604047808e 0x2bc1d582a10afe 0x94438b86c50212)) (q (w 0x1bb402f806500ba 0x11e0238055005e 0xa4419783ff078d 0x31408d8a27132e) (w 0xbc08480af01c2 0x17c546838100aa 0x11e04a80470e4a 0x15fa02ac1610221)))) (q (q (q (w 0x1494377405f80c2 0x1b44294804680c3 0x21f4030407f805e 0x1fe023807f005e) (w 0x1fe03f882905f5 0xbc29385290019 0x642017c07f008e 0x70c24a404786be)) (q (w 0x25606a820480ff 0x2fe20784150b09 0x1a62081c1630e25 0x19430d4111809a) (w 0x1b7a08dc0e700ba 0x444377412182d2 0x49e29781208223 0x3061d080c10319))) (q (q (w 0x4ce26a814f0e3d 0x188a09ac8eb134d 0x297c1034139838e 0x11e06d80468277) (w 0x36e18e818b0905 0x8cc39582ef10e9 0x1da40e088748287 0x1a8c10a82551086)) (q (w 0x8c417284b101e2 0x53e05780f1805e 0x1a6408a8375017d 0x1b9a05fc0690d36) (w 0x45601786f50042 0xbc36980210da1 0xe7418e876e82ab 0x57609087ad0d3a))))))) (q (q (w 0x57e38a80070dcd 0x1b8437f803f0de1 0x1a7a01fc02f003a 0x1aec38980670186) (w 0x222c01e80aa82c7 0x2e4073803b00ae 0x42c34e80af12e6 0x1a6c05f86170a66)) (w 0x3b812a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1026874047126208553),(3,17114521721),(5,66527433515093),(6,1121521665903853652),(7,123708011642932),(8,14631420108),(9,68725986836545),(10,123709689569484),(11,138551351017525),(12,123709488275649),(13,9298203939530951565417),(14,17114497145),(15,31435797935126604023341096),(16,7933054781343073214504),(17,572025879132758024),(18,8560320669634796781608),(19,9334921800490532651048),(21,123703179010133),(22,1044941227563221032),(23,983093),(24,2555858464184223903071265800699922),(25,38387453479834795056046100),(26,139649050722388),(27,544992182982221831),(28,468429893160804397),(29,38386002170419259834190503447779254312),(31,1008922873219956789),(32,57179973926953),(34,1148544913605656640),(35,2109618213084866745056321056448516),(36,722987208486467894123423760388),(37,76170886965371531002978344),(38,16980385985),(39,1035949974515859616),(40,21104029991806843995108418791384981545),(41,140202833707198),(42,127005136961576),(44,66523675041828),(45,8560329687829839118376),(47,14942159947176888836102),(48,136903559970902),(49,29139809861637),(51,139102650900520),(53,4612235524109293625421),(55,14429986856),(56,2555883222683184024679523463741444),(57,123709421002838),(58,6509723665),(59,4685941425711475925000),(60,8389304380),(61,140202833830081),(62,15089999650081019961385),(63,4095645615356193062959),(64,11953940565911115702309),(65,138552692973661),(66,1751951388109856789),(68,16644776003),(69,1769950940997263366),(70,1416241616946128259159331978041594020624482310),(71,468430991934496847),(72,8560320691076750221352),(73,14429765695),(74,127008022994984),(75,1040428281952796712),(77,314474552821469166011654029356),(78,17114652865),(79,12953575596),(82,3557064723),(84,139104865665144),(90,544992186538917895),(93,314474552821518694062750154812),(94,33551602465282556351012870),(96,9371959368638165622871),(97,58278545989685),(101,138552828133500),(102,1148524020200898612),(103,59927746158624),(104,138546787131445),(105,139101174431904),(107,139647641436213),(108,144295842370696156140246871918623695454214),(109,4612154448319676448821),(110,1564844),(111,14942277077604128309252),(116,105785695184723516353790014),(117,7121298999746991915048),(118,5704392712),(119,69827377242133),(120,314474552821523209207316652052),(122,69825297129531),(123,68725651234869),(124,8322211907),(125,139101174431889),(126,139102986444973),(127,8389304385),(129,126458199507046),(134,563003285440004116),(135,8389402641),(136,1013427572224737344),(137,58280895062101),(138,69521499724005401292087336),(141,262463237818372264577114308628),(142,1013416031379914897),(143,2150190462048136699010205729857577),(144,1013426472713093184),(145,8389402677),(146,712789),(147,1139534409105047616),(148,9298118348046944608297),(149,1013416031379914917),(150,17114521772),(153,139646366212149),(154,57180443664405),(156,126453501706293),(157,563009331076177940),(158,468429890140667909),(159,76471642185341785233424437),(160,10773348923201055662084),(161,314474552821518692962768633900),(162,95118829191208),(163,12953526324),(164,125905692565544),(165,38388006936217794929762357),(166,97926828761958441661038596),(167,38388006936221094873940021),(168,8560329651540653170728),(170,8265096155427519242280),(171,563003285439995957),(172,8322375767),(173,3173159772537013551108),(174,344403642885936700560971583624304059129876),(175,1035897191648772182),(176,15503515688),(177,69521167286297507408551976),(178,8707831591073895284886),(181,1116998273119723561),(187,140203303690280),(188,17114652712),(190,8560118009300832780328),(191,38388006927186405009727496),(193,1040432680804614184),(198,9371959417022582866041),(199,387345856200089620),(202,38085775548871432930517058),(203,76170628661464936785870912),(204,66525822763049),(205,495453140528382039),(206,5704589329),(209,29140346839060),(210,117656200593472),(211,68727664771117),(212,118478567708927282362253318),(213,12953321512),(215,9298185950421208965161),(217,38387896237737305700835372),(218,139095066730549),(221,572014334193311791),(222,262474724126350168241903837204),(223,1135028616360984731),(227,434193),(237,876630),(238,55528894357545),(239,4021840609816753848364),(241,15053034108739421585474),(242,139103656943721),(243,15638257704),(244,4464566976134622248968),(246,8486515701484524347494),(247,68726725271643),(248,12953460776),(249,11879456808),(253,66525151658025),(255,32946918338680239438708780),(263,846777896022474804),(265,17282032914403956932462165568325222404),(272,14429986868),(273,12415565864),(275,12953526312),(280,68723436593172),(281,3910998008641085620268),(282,490925348289355796),(284,563016480653418504),(286,572025879535558743),(289,1819512527936528430),(290,8302034753238289915924),(293,2576175538225075417860921794994220),(297,572025879065534511),(298,572025875709927444),(304,15091224629179664637984),(306,106115557072948),(307,138552827412532),(308,172884213733463819398723349341585698930732),(313,139103255052384),(315,138555176222816),(321,495453140528439366),(322,572025876515356719),(326,778601282009826237391265603347612465114491582186443358252),(327,572013784035155975),(330,66527634972742),(334,292763115857379348),(335,38388006918186353922916405),(340,7121298997547969544253),(347,32039928803547739469381652),(371,2039860),(376,1139528361589940310),(377,1139547059529613432),(380,963875881762865213),(381,8322211925),(386,544994935452770372),(391,1026879545892315177),(394,2072628),(395,468430992672219143),(396,17593729712135),(397,15053020595190753755202),(404,55615199933282456183676980),(411,69827377741871),(419,1135033558257049705),(430,12349259839),(433,3556909064),(440,1744948),(454,1876020),(457,572025876515348512),(458,55615199933282455848132660),(461,495453140528291878),(468,2576128489248662484064107086815264),(473,1135030815450693718),(476,1135024212408008790),(486,1134975282261442644),(489,563017030409134125),(493,13429792686745225437225),(498,572025878663061551),(505,6510190624),(512,8389042212),(531,311992929976338370547801489474),(532,3837386693622905561120),(561,13503588686185123004494),(564,88255274419400942389723140),(570,213861857525859),(572,15101255893),(594,8560329672983143260247),(599,3837386691975114670089),(602,56630687858729),(622,139101106503744),(639,1648386740299874350),(682,544991085953859592),(686,4685972948162437439538),(696,9298194966416557285481),(697,1751936540138848260),(701,139103254085719),(703,1823994134176776196),(712,3252517),(713,3173137251242355195924),(721,3350823),(722,1769972931565568044),(723,68723436593188),(724,1783483730447679532),(726,1819512527466643500),(727,1842030525603495980),(732,14499618272979467206722),(740,3318085),(744,14942340130748496445506),(746,14610298737421724516418),(753,3318111),(797,2150098844208105591415721020260358),(798,46731995906053),(808,144297005587169337887797071298041693143044),(849,69825901322327),(856,119688342092277903646015520),(896,126459139006569),(898,468430992672546863),(917,69827377741886),(921,46733271195701),(923,56631157776406),(933,1116981226327769152),(936,468412297619251205),(940,544992186539229222),(942,8486529217774857560160),(953,2751725573),(957,544996034964398118),(958,11140603957),(961,69827377766453),(962,69827377725500),(965,572010484829143110),(968,88859885128367218314510359),(971,563000534983155732),(972,55531511914578),(982,1026926273861558336),(986,32947065962167474864832520),(998,57177826205734),(1000,563009333156831302),(1005,69827377766487),(1028,2751725590),(1032,6509994025),(1034,2751725588),(1036,55528894308390),(1038,1040437078246555688),(1040,53332153114677),(1045,4058752127208035762198),(1047,218257487446025),(1049,8389304402),(1057,314470321470415540720478142508),(1065,46732801286166),(1068,56630687973398),(1073,1135032458745126981),(1076,6510329941),(1082,69827377872958),(1083,1135033556780195901),(1086,8389304373),(1092,468429892288651341),(1093,3173137230899041058820),(1098,69825498669088),(1102,222655533981702),(1104,55531042111529),(1112,16912310332),(1117,8389361723),(1118,69827176046639),(1121,8707800048278948495422),(1125,37480722203628425615786028),(1130,32038895664264827462058000),(1131,262472305868950137102397882384),(1134,571992889958408224),(1137,32038858743756181790359570),(1144,3837386691975785865248),(1150,454892702644117512),(1160,108308875231240),(1161,122408425186410819356295234),(1165,17114521784),(1170,68723839320096),(1188,563017030878896181),(1190,6778749013),(1197,8389435477),(1200,5704802357),(1202,696387),(1203,69827377520690),(1204,5704589344),(1207,69827377668161),(1209,6509994006),(1213,5839020054),(1216,8120721449),(1218,17114456257),(1221,14227628085),(1225,8389042226),(1226,6912925715),(1231,8389140542),(1238,495453140528414807),(1239,4362240017),(1256,2576128491667288936085707345477676),(1260,32038674249289998237229062),(1266,106115489988768),(1270,4464575992130506661895),(1273,53330676531248),(1280,12818817089),(1284,2089185),(1285,57177826205732),(1286,69827377856572),(1287,46733808074805),(1290,6509723656),(1291,56631157776435),(1299,140202833838225),(1300,17114652897),(1302,47831507533831),(1309,105561505751093),(1318,29140078370836),(1319,1639370194458026028),(1326,69827377356839),(1329,1819512527668027438),(1336,887255859863134228),(1341,14905446628856040955950),(1359,10804961288),(1367,8486529200182671515712),(1368,1026926276277772352),(1371,2576128489248662484062457617760260),(1373,32038969482772916761436166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755665 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xf6072815b0611 0xee0b180c30075 0x58401d877d0d25 0x1a6a01dc163012a) (w 0x8404a80b7031e 0xec4c5811502aa 0x15c54f4021805e 0x1a64113802d01a6)) (q (w 0x79c35780c30dde 0x86010810302c2 0x134057818f0d3d 0x572016c6bb0e26) (w 0x1eb405b8a0f047e 0x14b43be803b8242 0x11e400b8161012a 0x2ae010802d012a))) (q (q (w 0x584055877d0221 0x860ed8021005a 0xbc1a381e5005d 0x2543be8ab0805b) (w 0xbc178852d02c2 0x12a4017802d0096 0x1c37740218042 0x544081402d8e4e)) (q (w 0x71c314404b8742 0x2ae0f88227023a 0x6d402586fd002e 0x841d0810303ce) (w 0x79c0bb8726802f 0x6d400b83a10206 0x18c10940178042 0x20640368981097a)))) (q (q (q (w 0x860178137014a 0x12f40578a4d0379 0x1bcc025c02f1302 0x12f4296830f1022) (w 0xea031c02f002e 0x14bc296804d0186 0xbc0ed8981097a 0x1bf201dc01700c6)) (q (w 0x18e01d80171022 0x14540808349037d 0x7d421a827f032e 0x4140e386290702) (w 0x1b405b80e70d4e 0x34436f8853018a 0x2e637784bf0766 0x112c05c83b9035d))) (q (q (w 0x5c01d871300c6 0xbc25e81288077 0x5c0da83a10196 0x24c14f40178076) (w 0x1b8c0b080950d36 0x5c3c186b30dea 0x7742d381428077 0x12f4036817f026e)) (q (w 0x29740ba4063805e 0x142049c541117a 0x52c0a180f702ae 0x1b4049817f1302) (w 0x1b4a028c02f097a 0x1bcc12487330a66 0x24c0bf80630286 0x14401784bd00da))))) (q (q (q (q (w 0xa7c0b5835c8173 0x14e406a80b90526 0x1b8c00b802f1302 0x5c01d81db00a2) (w 0x14603986988077 0x89c04a811d0271 0x2444245407383e2 0x940a484ef00ae)) (q (w 0x1a743d680da804b 0x29c42454025804a 0x2440a484ef047e 0xeec16f80251562) (w 0x207401780d500aa 0x10d434b80b703ce 0x144039869f08f2 0x30a012c03b002e))) (q (q (w 0x1460ed84791316 0x9402886af0185 0x148a012c03b03b6 0xf6c2fa8475010a) (w 0x50c0fb823101ee 0x24c0bf854100c6 0x76c01784bd00da 0x8201dc025002e)) (q (w 0x9bc0ef88fd0532 0x252414f8785067a 0x5fc049803b04a2 0x9425e898100da) (w 0x8601780170a82 0x9612a82310285 0x1a6c40e81e70949 0x58410b403b8d3e)))) (q (q (q (w 0x9fc11383e50dea 0x135c11e86f680a3 0x18e057802480ab 0x5c02a803b00a2) (w 0x4ac0be403b8042 0x47409c81e702c2 0x1942028c1f1044e 0x235c02b84b7027a)) (q (w 0xff40f9809703fe 0x283430b81f9025e 0x71c4c984010f0a 0x8c404d869304ba) (w 0x108c01782551476 0x28ec2258025066e 0xec05780510d3e 0x18a010c021002e))) (q (q (w 0xbc25e806d0126 0x156400b80210266 0xa4c51d80c28043 0x1aec0b0877c804b) (w 0x2604012403b804a 0x5c01780210076 0x1aa400386988043 0x27404a86f080ab)) (q (w 0x18e408802f00aa 0x5c00c887d0dc1 0x1bfc01780070042 0x1540d2800700c6) (w 0x66017802102be 0x48c37180070dfd 0x1b340614063805e 0x57c0318a290e3e)))))) (q (q (q (q (q (w 0x204437f4063805e 0x5c031801880e7 0xd402d40198042 0x1bfa02dc7151042) (w 0x79c0f8805b00a2 0x1bd202dc7150d52 0x18e00b81790246 0x18c51480510d3d)) (q (w 0xec00c802100b6 0x204437a403b802e 0x1cc408804480a3 0x11601d802100a2) (w 0x4409c8405144d 0x7b434f898500f6 0x1c2a028c02f0e2a 0x63438f804b0a66))) (q (q (w 0x1140288a29005e 0x6401d83a10042 0x5c01d8981004a 0xaa42c94017805e) (w 0x42c113827f0232 0x1d403386c90c52 0x187a00cc0af03e2 0x1bbc0e3822701f6)) (q (w 0x232c18240198032 0x11cc14188f105fa 0x244c35840218962 0x840a085950b22) (w 0x91c4458843014a 0x164c02e806504b2 0x25cc1f9889501ce 0x64349810b015e)))) (q (q (q (w 0x1a6a00cc02f002e 0x6437e86e300ce 0x27c013401983b6 0x6402680aa8043) (w 0x49c09f802e804b 0x5c00c80250d4e 0x21c0b280108033 0x3f40db840b0806)) (q (w 0x8406982a709e6 0x18ac0628227004e 0x42c01a807501c2 0xfc37f8391015e) (w 0x6940f88007009a 0xbc00c802d00aa 0x1b8a00cc1230023 0x5200cc01900de))) (q (q (w 0x7bc27088c306fa 0x178c27c84250796 0x8cc2d688750e56 0x560ed844b0a82) (w 0x21d4382851f1325 0x954118801509f6 0x2bc0f8802f0962 0x5600880170032)) (q (w 0x1a6423c887d0d2d 0x4400a81230d36 0x1bfc08e80d6802b 0x1540f882270246) (w 0x5401781a5000e 0x15744f940118022 0x1240eb84730ef6 0x16944ec85910b66))))) (q (q (q (q (w 0x27ca00ac02f0b52 0x5200cc1bb04e2 0x222c12081f90132 0x3844d781db0236) (w 0x39c032805d053a 0xbc2588019022e 0x276420a80f4802b 0x2243578495076a)) (q (w 0x6400a82b9057a 0x39c14e80c500ba 0x12c429c811701c2 0x30a00ac02f03b6) (w 0x1aaa00cc01103b6 0x1acc4b086af08f2 0x4400b80150032 0xba405a814c8023))) (q (q (w 0x16a42e4857f105e 0x4200ac4b10b5a 0x1c38f4011815e 0x1c36640218dd2) (w 0xbc00880190d5e 0x14742578a148023 0xbc17284b10f16 0x962bd86fc8033)) (q (w 0x48429780ab0d4d 0x3c400c8027804a 0xb9414a84b10016 0x13e406c4019805e) (w 0x1074147819b0e6e 0xb9414a89950962 0x9a01ac02f0d46 0x2c00c8035029e)))) (q (q (q (w 0xbc17282950962 0xbc17282950186 0x11cc2ca84688033 0x194257857f0a3e) (w 0x12c407080e70192 0x1a9a01ac02f132a 0x285a01dc1ab09ba 0xfe3cb8207089e)) (q (w 0xa42288a170411 0x12c403283090616 0x532022c2e5005e 0x16542b985c900ba) (w 0x10c05e40498b1e 0x14844d6849510b2 0x12c40a082090a3e 0x12e01782e5052a))) (q (q (w 0xfc022804904b6 0x2c01d8231032a 0xbc17289950962 0xee01a81050032) (w 0xbc258800b004d 0x26b405e8494804f 0x82c104825b0a3e 0x403283090052)) (q (w 0x8c417282950962 0x8d409d4001805e 0x4024804b04b6 0x2c1728231032a) (w 0x601789950962 0xa601a81170075 0x401480c3004d 0x6401782e5052a))))))) (q (q (q (q (q (q (w 0xd6c03f80308003 0x2164415851d0716 0x265417284b10e6e 0x22c0d44027805e) (w 0x2cc01380c9008e 0x2c17280190002 0x13fa000c02f0962 0x168c4ec860904aa)) (q (w 0x12543c882310386 0x3e44bd8135135a 0x41898005057a 0x12c400882e5052a) (w 0x282a000c02f002e 0x1092002c1310346 0x123c07440118a8e 0x235411985e302ea))) (q (q (w 0x20440e3824714c6 0x14174863b05c6 0x26040ed806d00ee 0x158200cc02f0962) (w 0x1f3424780330022 0x29ec14b829b0bc6 0xba4171863b0032 0x26040ed8005102a)) (q (w 0xbc258806d00ee 0x147c18b40119022 0x20200cc63b040e 0x16401b875101be) (w 0x298c07988d50b92 0x6440a81c7048e 0x260403680e3000a 0x7ec0cc83330962)))) (q (q (q (w 0x76c03b81bd005e 0x12c44c0806d000a 0x76c061802f0022 0x13a008c02f1302) (w 0x204437f827f086a 0x12340d28055000e 0xbc0088815020a 0x5c00880210186)) (q (w 0x2bc000802f1302 0x10741b188d68023 0xccc08f806d0d46 0x6640478981096a) (w 0xbc17282950962 0x101414880528033 0x940608121048a 0x293c03e85fc8043))) (q (q (w 0x2c4c080210fa2 0x109c0618005005e 0x20540028451037a 0x12d4199811f082a) (w 0xa542588199011e 0xbc4c0801905ca 0x2cc0388046800b 0xccc00c8027000a)) (q (w 0x12d40058199011e 0x44c0801105ca 0x601780170962 0x77c4e884b70519) (w 0xa14137833d0a82 0x1605d8a0d0f0a 0x1b8a008c31901c1 0x13437f40178222))))) (q (q (q (q (w 0x1e0168017000e 0x9cc00b802b024d 0x1e0038054802f 0x39c00880c700bd) (w 0x74370401181c2 0x8623c86968033 0x1b92012c1250da5 0x41b84027896e)) (q (w 0xb6000838c8053 0xb9a017c0010629 0x400740318002 0xff406781de8067) (w 0x8ca01ac785141a 0x3a01bc8bb034e 0x432007c001028e 0xada01dc72304ae))) (q (q (w 0xbec030403f883e 0x11e0008264808b 0x882024c001041d 0x4471404b8002) (w 0xe0008002809f 0xe52028c0010199 0x419440538002 0x166000826680ab)) (q (w 0x51202dc0010445 0x4075405d8002 0x17e4b786dc8003 0x1a5c019c2270065) (w 0x18e1cd883280c3 0xbca032c2770e45 0x1b72022c0cb008a 0x7437840198032)))) (q (q (q (w 0xac37f40678dda 0xaf424a406f803a 0x12c37640718572 0xbc00986de80e7) (w 0x6ca009c0290d56 0xa4369407583c6 0xa434b40138026 0xfc22e40138026)) (q (w 0x12404180a108b2 0xa8402e802f047e 0x35410c826d01ba 0x76c1c8800300b6) (w 0xfe01681090026 0x1bd43ac82fd003d 0x86c0a981610eba 0x2c407080e7018a))) (q (q (w 0x1acc379810900b6 0x42401f8969005a 0x92c031403f8026 0x1174353888900f2) (w 0x1a7c557819f005e 0x8640a9881d01ba 0x21a420c80d50436 0xc02d810b07de)) (q (w 0xfc34e86930d36 0xea01fc02d0026 0x1a9437d80b1005e 0x1b8a01dc013007e) (w 0xec37286e90226 0x12c009c02d0026 0x8fc08c89e48077 0x7c408787850c3e)))))) (q (q (q (q (q (w 0xfe01683f50006 0xfc024c02f0ddd 0xc401d80130dc6 0x16201dc7db0027) (w 0xec00983a1005e 0xfe06388088077 0x27b423989950119 0x4c014802480bb)) (q (w 0xbc38440138076 0x95c01a4025805a 0xa1401281090726 0x1a72012c02504ae) (w 0xb40098025001e 0xf34431801e804b 0x112c017802d0d92 0xf200fc0250026))) (q (q (w 0x18f40368815014e 0x1b241e6810910c6 0x7c225802f005a 0x5842b8401f8026) (w 0xbc01684a90036 0x6e012801f0972 0x16c06a8a010431 0x5403a401f8036)) (q (w 0x1dcc0518785141a 0x1b440a802304ae 0x23742d784790d56 0xf4c00981090726) (w 0x3fc0ed80250a82 0x7a00ac01b003e 0x5601280150972 0x5402580210025)))) (q (q (q (w 0x7e01786a68037 0x474314806901d9 0x7c11381f1009a 0x25341f388d6803f) (w 0x22840f48889033a 0x7c4b282c900da 0x76c00a80130896 0x944ad801b004a)) (q (w 0x5601284b70036 0x72c0c1401b8092 0x42407282a300ae 0x85c136821b018a) (w 0x1e1200fc05b02c2 0x1ac13482f907d2 0x1ba4357801f0dce 0x1a641e981090726))) (q (q (w 0x1ed450640218a82 0x95c44e8043007a 0x3942d680ad0146 0x8403688dd102a) (w 0x1504013839307a6 0x9434c81090036 0xb400a86e90d5e 0x19200ac013001e)) (q (w 0x6e009844b005e 0x8608489690db9 0x1a9200dc0150035 0x4c025847900be) (w 0x6e00d80150062 0x6c00a80310dd9 0x227400881d6802b 0xe42d285ad0b66))))) (q (q (q (q (w 0x5415082a504de 0x12bc0734011804a 0x2d423980111576 0x5425581090852) (w 0x3e400f8103004a 0x6e00a83a102b2 0x22c400889d900e1 0x11cc12980b504ae)) (q (w 0xe4c2a083d30a96 0x1aec0024011804a 0x7c00888770e1a 0x15041e9854b0212) (w 0x1600d8025002a 0xb4002801f0e01 0x112c00b8058800b 0xa403040118742))) (q (q (w 0x54009802b000a 0x112c0548064800b 0x17a00bc3a10026 0x5400280170052) (w 0x5c01986a4802f 0x15fa002c013000a 0x1dcc55b8243007e 0x237451680f902b2)) (q (w 0x259a00bc0150212 0x22c455b8009009e 0x152c12b899f0ee6 0xf4c08488dd145a) (w 0x5c00a80250a82 0x440094009800a 0x92008c009002a 0x10200bc01500ba)))) (q (q (q (w 0x3bc1bb80e3074a 0x9842ef8463020e 0x17442ea85b90c0e 0x1504009844b0636) (w 0x1b411c8023002e 0x5e00a80250972 0xfa43958337006d 0x3c35080170842)) (q (w 0x542a080131302 0x2600280090022 0x15041e983a91249 0x54012802f0e46) (w 0x4243628717000a 0x24009800f0d4a 0x3fc39340058062 0xa400c801d005e))) (q (q (w 0x246c0334009800a 0x24392802900b6 0xa400c8125000a 0x62004c031000a) (w 0x1c9a007c0050052 0x1c2c392802f00aa 0x3c00486a9044e 0x14a008c02d000a)) (q (w 0x44037800707f6 0x1c2c113800f0722 0x1400486a90e4a 0x11c0004007805a) (w 0x60f88287025a 0x1a92008c74b00a1 0xe4400e80090002 0x1c1a000c00f000e)))))))) (q (q (q (w 0x1bec1f683850f32 0x3c0038391003a 0x43768045005a 0x1c0078391003a) (w 0x422580108003 0x7400486a5044e 0xc4003800f0722 0x341d080028003)) (q (w 0xb401480190da6 0x1b82001c0050002 0xc50480050052 0x394053815a8007) (w 0x18f403688150aaa 0x1c9425c800b0212 0x4366870b0d52 0x1e01680050006))) (q (q (w 0x1c00e80210d49 0x1e01880010052 0xa4385801d0e0d 0x19a004c005005a) (w 0x1c9425c800b0096 0x1400080030012 0x1ca000c029000e 0xa40038001003a)) (w 0x188003024a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  intro h12 h14 h15 h28 h36 h44 h58 h59 h64 h76 h78 h79 h91 h100 h120 h122 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755665 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1294,Z2358,Z3820⟩,⟨Z365,(R u91 Z1586 91),Z2560,Z4040⟩,⟨(R u79 Z773 79),(R u36 Z1828 36),(R u120 Z2837 120),Z4141⟩,⟨Z1039,(R u120 Z2057 120),Z3327,Z1039⟩⟩,⟨⟨(R u1 Z38 1),(R u91 Z1421 91),Z2394,Z3910⟩,⟨Z459,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2642 u113 113) u123 123),Z4073⟩,⟨Z830,(R u101 Z1891 101),(R u57 Z2928 57),Z4161⟩,⟨(R u21 Z1077 21),Z2170,Z3505,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z99 1),Z1501,(R u79 Z2424 79),Z3996⟩,⟨Z495,(R u101 (R u65 Z1698 65) 101),Z2675,Z4092⟩,⟨Z906,(R u101 Z1933 101),(R u57 Z3106 57),Z906⟩,⟨(R u21 Z1140 21),Z2255,Z3611,(R u21 Z1140 21)⟩⟩,⟨⟨(R u12 Z152 12),Z1527,Z2468,Z4020⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u36 Z1770 36),Z2753,Z4123⟩,⟨(R u91 Z971 91),(R u101 Z1985 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u91 Z971 91)⟩,⟨(R u120 Z1218 120),Z2332,Z3697,(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2369,Z3825⟩,⟨Z402,(R u91 (R u79 Z1591 79) 91),(R (R Z2567 u58 58) u178 178),Z4044⟩,⟨(R u14 (R u12 Z789 12) 14),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2858,Z4146⟩,⟨(R u21 Z1048 21),(R u57 Z2074 57),Z3427,(R u21 Z1048 21)⟩⟩,⟨⟨(R u1 Z45 1),(R u91 Z1427 91),(R Z2408 u15 15),Z3916⟩,⟨(R u14 Z466 14),Z1653,Z2647,Z4078⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1896 101),(R u122 (R u121 Z2975 121) 122),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1082 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3521,(R u21 Z1082 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1507,(R u79 Z2428 79),Z4001⟩,⟨(R u12 Z521 12),(R u36 Z1726 36),Z2682,Z4099⟩,⟨Z922,(R u101 Z1939 101),(R u57 Z3118 57),Z922⟩,⟨(R u85 Z1167 85),(R (R Z2275 u76 76) u100 100),Z3639,(R u85 Z1167 85)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1541,Z2483,Z4025⟩,⟨(R (R Z644 u5 5) u15 15),(R u36 Z1775 36),(R Z2777 u56 56),Z4127⟩,⟨Z985,(R u101 Z1997 101),(R (R (R Z3258 u123 123) u125 125) u128 128),Z985⟩,⟨Z1222,(R u14 Z2339 14),Z3755,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u91 Z1372 91),(R Z2380 u78 78),Z3899⟩,⟨(R u1 Z408 1),(R u91 (R u79 Z1598 79) 91),(R (R Z2615 u59 59) u179 179),Z4049⟩,⟨(R u14 Z793 14),(R u37 Z1875 37),(R (R u120 Z2909 120) u128 128),Z4151⟩,⟨(R u21 Z1057 21),Z2117,Z3491,(R u21 Z1057 21)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1446 u76 76),Z2413,Z3983⟩,⟨(R u14 (R u12 Z472 12) 14),(R Z1657 u128 128),(R u36 Z2655 36),Z4084⟩,⟨Z894,Z1905,(R u122 (R u121 Z2979 121) 122),Z894⟩,⟨(R u85 Z1106 85),Z2205,Z3545,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1513,Z2444,Z4007⟩,⟨(R u91 Z554 91),Z1732,(R Z2697 u100 100),Z4114⟩,⟨Z934,(R u37 Z1960 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z934⟩,⟨Z1193,(R u37 Z2284 37),Z3661,Z1193⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1562,(R Z2487 u128 128),Z4029⟩,⟨(R u14 Z684 14),Z1808,(R u120 Z2793 120),Z4132⟩,⟨(R (R Z1011 u28 28) u148 148),(R u36 Z2018 36),(R (R Z3263 u123 123) u125 125),(R (R Z1011 u28 28) u148 148)⟩,⟨(R u120 Z1226 120),Z2343,Z3773,(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2385,Z3904⟩,⟨(R u1 Z421 1),Z1614,(R (R Z2620 u59 59) u179 179),Z4069⟩,⟨(R u79 Z811 79),(R u37 Z1885 37),(R u57 Z2924 57),Z4157⟩,⟨(R u85 Z1064 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3498,(R u85 Z1064 85)⟩⟩,⟨⟨Z88,(R u21 Z1458 21),(R u79 Z2417 79),Z3989⟩,⟨(R u14 Z476 14),(R u37 (R u1 Z1672 1) 37),Z2662,Z4088⟩,⟨Z899,(R u37 Z1910 37),Z3052,Z899⟩,⟨Z1129,(R Z2221 u123 123),Z3559,Z1129⟩⟩,⟨⟨(R u12 Z146 12),(R u14 Z1517 14),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4014⟩,⟨(R u12 Z566 12),(R Z1760 u100 100),(R u37 (R u21 Z2719 21) 37),Z4118⟩,⟨(R Z957 u27 27),(R u37 Z1971 37),Z3211,(R Z957 u27 27)⟩,⟨(R Z1206 u56 56),(R u101 Z2311 101),Z3668,(R Z1206 u56 56)⟩⟩,⟨⟨(R u79 Z331 79),(R u79 Z1582 79),Z2547,Z4035⟩,⟨(R (R u14 Z693 14) u142 142),(R u36 Z1819 36),Z2823,Z4136⟩,⟨Z1029,(R u120 Z2045 120),Z3321,Z1029⟩,⟨(R u57 Z1245 57),(R u14 Z2347 14),Z3813,(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1305,Z2361,Z3821⟩,⟨Z373,(R u79 Z1587 79),(R (R Z2562 u58 58) u178 178),Z4041⟩,⟨(R u79 Z775 79),(R u36 Z1831 36),(R u120 Z2838 120),Z4142⟩,⟨Z1040,(R Z2059 u100 100),Z3328,Z1040⟩⟩,⟨⟨(R u1 Z39 1),(R u91 Z1422 91),Z2399,Z3911⟩,⟨(R u14 (R u12 Z460 12) 14),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2644 u113 113) u123 123),Z4074⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1892 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4165⟩,⟨(R u21 Z1078 21),Z2185,Z3506,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u14 Z1503 14),Z2425,Z3997⟩,⟨(R (R Z506 u76 76) u78 78),Z1712,Z2677,Z4093⟩,⟨Z908,(R u101 Z1934 101),(R u57 Z3111 57),Z908⟩,⟨(R u21 Z1142 21),Z2261,Z3612,(R u21 Z1142 21)⟩⟩,⟨⟨(R u12 Z155 12),Z1530,Z2472,Z4021⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u36 Z1771 36),Z2770,Z4124⟩,⟨Z972,(R u101 Z1986 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z972⟩,⟨Z1219,(R u14 Z2333 14),Z3701,Z1219⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2372,Z3854⟩,⟨Z404,(R u91 Z1592 91),(R Z2590 u113 113),Z4045⟩,⟨(R u14 (R u12 Z790 12) 14),(R (R (R u36 Z1843 36) u44 44) u164 164),(R (R u120 Z2906 120) u128 128),Z4147⟩,⟨(R u21 Z1049 21),(R u57 Z2076 57),Z3430,(R u21 Z1049 21)⟩⟩,⟨⟨(R u65 Z63 65),(R u91 Z1429 91),Z2409,Z3917⟩,⟨Z469,(R Z1654 u128 128),Z2649,Z4081⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1898 101),(R u122 (R u121 Z2976 121) 122),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1083 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3522,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u14 Z1510 14),Z2435,Z4002⟩,⟨(R (R Z538 u15 15) u27 27),(R u36 Z1727 36),(R u120 Z2684 120),Z4100⟩,⟨Z923,(R u101 Z1940 101),Z3158,Z923⟩,⟨Z1182,Z2276,Z3641,Z1182⟩⟩,⟨⟨(R u36 Z160 36),(R Z1551 u78 78),(R Z2484 u128 128),Z4026⟩,⟨(R u79 Z657 79),Z1782,(R u120 Z2790 120),Z4128⟩,⟨Z989,(R u101 Z1998 101),(R (R (R Z3259 u123 123) u125 125) u128 128),Z989⟩,⟨(R u120 Z1223 120),Z2340,Z3756,(R u120 Z1223 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u91 Z1375 91),(R Z2381 u78 78),Z3900⟩,⟨(R u1 Z415 1),Z1606,(R (R Z2616 u59 59) u179 179),Z4065⟩,⟨(R u12 Z794 12),(R u37 Z1878 37),(R (R u120 Z2910 120) u128 128),Z4152⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2124,Z3493,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1447,Z2414,Z3984⟩,⟨(R u12 Z473 12),(R Z1658 u128 128),Z2656,Z4085⟩,⟨Z896,(R u37 Z1906 37),(R u122 (R u121 Z2980 121) 122),Z896⟩,⟨(R u85 Z1107 85),(R (R Z2217 u105 105) u123 123),Z3546,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u14 Z1514 14),Z2450,Z4011⟩,⟨(R u91 (R u79 Z555 79) 91),Z1737,Z2700,Z4115⟩,⟨Z936,(R u37 Z1961 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z936⟩,⟨Z1194,(R u37 Z2287 37),Z3663,Z1194⟩⟩,⟨⟨Z247,(R (R Z1574 u15 15) u27 27),(R u57 Z2490 57),Z4031⟩,⟨(R u14 Z687 14),Z1811,(R u120 Z2794 120),Z4133⟩,⟨(R (R Z1013 u28 28) u148 148),(R u36 Z2022 36),Z3317,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u120 Z1227 120),(R u14 Z2344 14),Z3774,(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2387,Z3905⟩,⟨(R u65 Z434 65),Z1620,Z2630,Z4070⟩,⟨(R u79 Z812 79),(R u37 (R Z1888 u5 5) 37),(R u57 Z2925 57),Z4158⟩,⟨(R u85 Z1073 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3500,(R u85 Z1073 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1462 21),(R u79 Z2418 79),Z3990⟩,⟨(R u14 Z477 14),(R u37 (R u1 Z1677 1) 37),(R u36 Z2663 36),Z4089⟩,⟨Z901,(R u37 Z1911 37),(R u122 Z3093 122),Z901⟩,⟨(R u21 Z1130 21),(R (R Z2222 u105 105) u123 123),Z3560,(R u21 Z1130 21)⟩⟩,⟨⟨(R u12 Z149 12),Z1518,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4016⟩,⟨(R u12 Z567 12),(R Z1761 u100 100),(R u37 (R u21 Z2720 21) 37),Z4119⟩,⟨(R Z962 u27 27),(R u37 Z1972 37),Z3225,(R Z962 u27 27)⟩,⟨Z1213,(R (R Z2325 u105 105) u125 125),Z3670,Z1213⟩⟩,⟨⟨(R u79 Z334 79),Z1583,Z2548,Z4036⟩,⟨(R (R u14 Z694 14) u142 142),(R u36 Z1821 36),Z2824,Z4138⟩,⟨Z1036,Z2046,Z3322,Z1036⟩,⟨(R Z1256 u27 27),(R u14 Z2348 14),Z3816,(R Z1256 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2366,Z3823⟩,⟨(R Z375 u136 136),Z1588,(R (R Z2563 u58 58) u178 178),Z4042⟩,⟨Z777,(R u36 Z1834 36),(R u120 Z2840 120),Z4143⟩,⟨Z1041,(R u57 Z2067 57),Z3375,Z1041⟩⟩,⟨⟨(R u1 Z43 1),(R u91 Z1424 91),(R Z2404 u15 15),Z3913⟩,⟨(R u12 Z462 12),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2645 u123 123),Z4076⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1894 101),(R u122 (R u121 Z2973 121) 122),Z4166⟩,⟨(R u21 Z1080 21),Z2188,Z3517,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1504,(R u79 Z2426 79),Z3998⟩,⟨Z512,(R u36 Z1723 36),(R u120 Z2678 120),Z4097⟩,⟨Z920,(R u101 Z1936 101),(R u57 Z3112 57),Z920⟩,⟨(R u21 Z1144 21),(R (R Z2271 u76 76) u100 100),Z3613,(R u21 Z1144 21)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1537,Z2476,Z4023⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u36 Z1773 36),Z2771,Z4125⟩,⟨(R u91 Z980 91),(R u101 Z1995 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u91 Z980 91)⟩,⟨Z1220,Z2335,Z3752,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1328,(R Z2377 u78 78),Z3866⟩,⟨Z405,(R u91 (R u79 Z1596 79) 91),Z2594,Z4047⟩,⟨(R u14 Z791 14),(R (R (R u36 Z1844 36) u44 44) u164 164),(R (R u120 Z2907 120) u128 128),Z4148⟩,⟨(R u21 Z1050 21),(R u57 Z2080 57),Z3445,(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z64 65),Z1431,Z2411,Z3981⟩,⟨(R u14 (R u12 Z470 12) 14),(R Z1655 u128 128),(R u36 Z2650 36),Z4082⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1901 101),(R u122 (R u121 Z2977 121) 122),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1085 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3524,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1511,Z2437,Z4004⟩,⟨(R u91 (R u79 Z550 79) 91),(R u36 Z1728 36),(R u120 Z2686 120),Z4101⟩,⟨Z924,Z1958,Z3178,Z924⟩,⟨Z1187,(R u37 Z2278 37),Z3644,Z1187⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1553,(R Z2485 u128 128),Z4027⟩,⟨(R u79 Z660 79),Z1785,(R u120 Z2791 120),Z4130⟩,⟨Z995,Z2011,(R (R (R Z3260 u123 123) u125 125) u128 128),Z995⟩,⟨(R u120 Z1224 120),Z2341,Z3757,(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u91 Z1384 91),Z2382,Z3901⟩,⟨(R u1 Z417 1),Z1608,(R (R Z2618 u59 59) u179 179),Z4066⟩,⟨(R u12 Z795 12),(R u37 Z1880 37),(R (R u120 Z2911 120) u128 128),Z4153⟩,⟨(R u85 Z1060 85),Z2135,Z3495,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1449 21),(R u79 Z2415 79),Z3987⟩,⟨(R u12 Z474 12),Z1659,(R u36 Z2657 36),Z4086⟩,⟨Z897,(R u37 Z1907 37),(R u122 (R u121 Z2981 121) 122),Z897⟩,⟨(R u85 Z1110 85),(R (R Z2219 u105 105) u123 123),Z3551,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1515,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4012⟩,⟨(R u91 (R u79 Z557 79) 91),Z1755,(R u37 (R u21 Z2710 21) 37),Z4116⟩,⟨Z943,(R u37 Z1969 37),(R (R (R Z3184 u58 58) u64 64) u190 190),Z943⟩,⟨Z1199,(R u37 Z2290 37),Z3665,Z1199⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1579 u15 15) u27 27),Z2511,Z4032⟩,⟨(R u14 Z689 14),(R Z1813 u100 100),Z2804,Z4134⟩,⟨(R (R Z1014 u28 28) u148 148),(R u36 Z2029 36),Z3318,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u120 Z1228 120),(R u14 Z2345 14),Z3810,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨Z35,(R (R u91 Z1392 91) u123 123),Z2388,Z3907⟩,⟨(R u65 Z443 65),(R (R Z1627 u28 28) u160 160),Z2639,Z4071⟩,⟨(R u79 Z813 79),(R u101 Z1889 101),(R u57 Z2926 57),Z4159⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3501,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1496 u89 89) u125 125),Z2420,Z3991⟩,⟨(R u14 Z478 14),(R u37 (R u1 Z1678 1) 37),(R u36 Z2667 36),Z4090⟩,⟨Z903,(R u37 Z1913 37),(R u122 Z3094 122),Z903⟩,⟨(R u21 Z1131 21),Z2250,Z3608,(R u21 Z1131 21)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u14 Z1519 14),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4017⟩,⟨(R u12 Z570 12),(R Z1762 u100 100),(R u101 (R u85 Z2736 85) 101),Z4121⟩,⟨(R u91 Z967 91),(R u37 Z1974 37),Z3226,(R u91 Z967 91)⟩,⟨Z1216,Z2329,Z3689,Z1216⟩⟩,⟨⟨(R u79 Z335 79),(R u91 Z1584 91),Z2551,Z4037⟩,⟨(R u79 Z751 79),(R u36 Z1822 36),(R Z2829 u56 56),Z4139⟩,⟨Z1037,(R u120 Z2051 120),Z3323,Z1037⟩,⟨Z1288,(R u14 Z2349 14),Z3817,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2367,Z3824⟩,⟨Z394,(R u79 Z1589 79),(R (R Z2565 u58 58) u178 178),Z4043⟩,⟨(R u14 (R u12 Z788 12) 14),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u120 Z2841 120),Z4145⟩,⟨(R u21 Z1046 21),(R u57 Z2070 57),Z3422,(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z44 1),(R u91 Z1425 91),(R Z2406 u15 15),Z3915⟩,⟨(R u12 Z463 12),Z1635,(R (R Z2646 u113 113) u123 123),Z4077⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1895 101),(R u122 (R u121 Z2974 121) 122),Z4167⟩,⟨(R u21 Z1081 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3519,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u14 Z1506 14),(R u79 Z2427 79),Z4000⟩,⟨(R u12 Z516 12),(R u36 Z1724 36),(R u120 Z2680 120),Z4098⟩,⟨Z921,(R u101 Z1938 101),(R u57 Z3117 57),Z921⟩,⟨(R u85 Z1156 85),(R (R Z2273 u76 76) u100 100),Z3635,(R u85 Z1156 85)⟩⟩,⟨⟨(R u12 Z158 12),Z1539,(R Z2482 u128 128),Z4024⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u36 Z1774 36),(R Z2776 u56 56),Z4126⟩,⟨(R u91 Z982 91),(R u101 Z1996 101),(R (R Z3237 u59 59) u191 191),(R u91 Z982 91)⟩,⟨(R u120 Z1221 120),(R u14 Z2336 14),Z3754,(R u120 Z1221 120)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1335 u89 89),(R Z2378 u78 78),Z3868⟩,⟨Z406,(R u91 Z1597 91),Z2613,Z4048⟩,⟨(R u14 Z792 14),(R u37 Z1874 37),(R u120 Z2908 120),Z4149⟩,⟨(R u21 Z1052 21),Z2086,Z3488,(R u21 Z1052 21)⟩⟩,⟨⟨(R u65 Z65 65),Z1438,(R u79 Z2412 79),Z3982⟩,⟨(R u14 (R u12 Z471 12) 14),(R Z1656 u128 128),Z2651,Z4083⟩,⟨Z883,(R u101 (R Z1904 u69 69) 101),(R u122 (R u121 Z2978 121) 122),Z883⟩,⟨(R u85 Z1103 85),Z2201,Z3525,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u14 Z1512 14),Z2439,Z4006⟩,⟨(R u79 Z551 79),Z1729,(R u120 Z2691 120),Z4102⟩,⟨Z933,(R u37 Z1959 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z933⟩,⟨Z1188,(R u37 Z2281 37),Z3645,Z1188⟩⟩,⟨⟨Z179,Z1557,(R Z2486 u128 128),Z4028⟩,⟨(R u14 Z683 14),Z1791,(R u120 Z2792 120),Z4131⟩,⟨Z1001,(R u36 Z2016 36),(R (R Z3262 u123 123) u128 128),Z1001⟩,⟨Z1225,(R u14 Z2342 14),Z3765,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2383,Z3903⟩,⟨(R u1 Z420 1),Z1609,(R (R Z2619 u59 59) u179 179),Z4068⟩,⟨(R u12 Z796 12),(R u37 Z1882 37),(R u57 Z2923 57),Z4156⟩,⟨(R u85 Z1061 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3496,(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1452 21),Z2416,Z3988⟩,⟨(R u12 Z475 12),(R u37 (R u1 Z1666 1) 37),(R u36 Z2661 36),Z4087⟩,⟨Z898,(R u37 Z1908 37),(R u122 (R u121 Z2982 121) 122),Z898⟩,⟨Z1128,(R (R Z2220 u105 105) u123 123),Z3557,Z1128⟩⟩,⟨⟨Z141,(R u14 Z1516 14),(R (R Z2457 u44 44) u176 176),Z4013⟩,⟨(R u91 Z558 91),Z1756,(R u37 (R u21 Z2716 21) 37),Z4117⟩,⟨Z946,(R u37 Z1970 37),(R (R Z3208 u125 125) u128 128),Z946⟩,⟨(R Z1205 u56 56),(R u101 Z2304 101),Z3666,(R Z1205 u56 56)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u91 Z1580 91),Z2541,Z4033⟩,⟨(R (R u14 Z692 14) u142 142),(R Z1814 u100 100),Z2806,Z4135⟩,⟨(R (R Z1015 u28 28) u148 148),(R Z2035 u56 56),Z3319,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u57 Z1242 57),Z2346,Z3811,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2390,Z3908⟩,⟨(R (R Z455 u89 89) u105 105),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2641 u113 113) u123 123),Z4072⟩,⟨Z823,(R u101 Z1890 101),(R u57 Z2927 57),Z4160⟩,⟨Z1076,(R Z2165 u105 105),Z3503,Z1076⟩⟩,⟨⟨(R u1 Z92 1),Z1500,(R u79 Z2421 79),Z3995⟩,⟨Z479,(R u101 (R u65 Z1692 65) 101),(R u120 Z2674 120),Z4091⟩,⟨Z904,(R u101 Z1932 101),(R (R Z3103 u123 123) u128 128),Z904⟩,⟨(R u21 Z1133 21),Z2252,Z3610,(R u21 Z1133 21)⟩⟩,⟨⟨(R u36 Z151 36),(R u14 Z1520 14),Z2462,Z4019⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z1765,(R u101 (R u85 Z2742 85) 101),Z4122⟩,⟨(R u91 Z970 91),(R Z1983 u167 167),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u91 Z970 91)⟩,⟨(R u120 Z1217 120),Z2330,Z3690,(R u120 Z1217 120)⟩⟩,⟨⟨(R Z349 u69 69),(R u91 (R u79 Z1585 79) 91),Z2557,Z4039⟩,⟨(R u79 Z759 79),(R u36 Z1825 36),(R Z2830 u56 56),Z4140⟩,⟨Z1038,Z2052,Z3325,Z1038⟩,⟨Z1293,Z2356,Z3818,Z1293⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
