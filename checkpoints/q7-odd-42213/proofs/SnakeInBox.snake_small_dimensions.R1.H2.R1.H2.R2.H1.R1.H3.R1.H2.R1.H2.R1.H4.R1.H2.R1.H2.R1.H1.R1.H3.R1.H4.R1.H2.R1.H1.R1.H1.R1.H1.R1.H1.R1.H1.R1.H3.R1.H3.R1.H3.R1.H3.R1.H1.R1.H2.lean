import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s2692196 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2064451) (lf 57349) (lf 57349)) (lf 1925307) (lf 14698602707) (lf 3187075)) (node (lf 11342585993) (lf 483379) (lf 6510338139) (lf 3522871)) (node (lf 14429642899) (lf 811075) (lf 135805189808295) (lf 3211631)) (node (lf 29139809902597) (lf 6241787981) (lf 1153054011731837136) (lf 12080021539))) (node (node (node (lf 1089541) (lf 131955757547606) (lf 1089541) (lf 1089541)) (lf 15906218125) (lf 120960574849172) (lf 3244303)) (node (lf 927828394321764486) (lf 846777897163571364) (lf 1008928926440472734) (lf 3293511)) (node (lf 101165808386184) (lf 15369543813) (lf 1941613) (lf 3408249)) (node (lf 8412490009117514285188) (lf 1695823) (lf 2056419) (lf 16107044899))) (node (node (node (lf 1105927) (lf 15435915366) (lf 1105927) (lf 1105927)) (lf 16040452239) (lf 6376104027) (lf 3326241)) (node (lf 10403094675) (lf 4094124083) (lf 1153045214564942032) (lf 3408215)) (node (lf 990895282853200012) (lf 127008023109831) (lf 9298226494919463764140) (lf 10604380176)) (node (lf 8486285992611741450374) (lf 1712209) (lf 17181909238) (lf 131952670539816))) (node (node (lf 7305658333200028598407) (lf 97318524493969) (lf 15101305051) (lf 3260715)) (node (lf 14295408787) (lf 16980091053) (lf 1603340847750348836) (lf 3228003)) (node (lf 10805829777) (lf 745551) (lf 1080995317913600174) (lf 1335454)) (node (lf 97318121808009) (lf 132506252353741) (lf 1153060608667254972) (lf 14228676692)))) (node (node (node (node (lf 548883) (lf 125358553464916) (lf 548883) (lf 548883)) (lf 7315267629) (lf 1744981) (lf 3260675)) (node (lf 13758505101) (lf 837768498751226002) (lf 6376087639) (lf 3408193)) (node (lf 118208171532435) (lf 1859779) (lf 1108012517094375590) (lf 3342703)) (node (lf 55528894341157) (lf 5167947789) (lf 1153054011597390000) (lf 1597603))) (node (node (node (lf 2483200005) (lf 126458870415456) (lf 2483200005) (lf 2483200005)) (lf 3154436111) (lf 1540282755446358038) (lf 3326229)) (node (lf 82209907429028706310520840) (lf 846777897163456660) (lf 53332690051105) (lf 3244363)) (node (lf 12550660251) (lf 8412670172895966150788) (lf 13429734148749316948012) (lf 3506553)) (node (lf 56628003282983) (lf 6375989319) (lf 1859763) (lf 2064419))) (node (node (node (lf 2617434119) (lf 16913317990) (lf 2617434119) (lf 2617434119)) (lf 26941189333009) (lf 104576584825608357357961242) (lf 3211559)) (node (lf 12013756563) (lf 12819325083) (lf 1153045214564843680) (lf 3539287)) (node (lf 122606218076311) (lf 13356277897) (lf 62129856897071) (lf 9664225296)) (node (lf 26940786663461) (lf 62128917192781) (lf 2056315) (lf 13087703092))) (node (node (lf 9731907719) (lf 132503030833321) (lf 123709890928845) (lf 3178801)) (node (lf 12147925125) (lf 12819218590) (lf 1062975421309026468) (lf 3391845)) (node (lf 15100813457) (lf 12175328519692063703106) (lf 62129856716849) (lf 1597598)) (node (lf 828755251310133384) (lf 16174948497) (lf 25636585566) (lf 15033983072)))) (node (node (node (node (lf 1335429) (lf 131955623329876) (lf 1335429) (lf 1335429)) (lf 11879686309) (lf 1531274456545771540) (lf 3350935)) (node (lf 918828891648401540) (lf 1387141674136125476) (lf 123710025162959) (lf 3522881)) (node (lf 12416376969) (lf 55531042021381) (lf 893035) (lf 3457393)) (node (lf 99517413531813) (lf 14832771277) (lf 811091) (lf 14362632278))) (node (node (node (lf 10000343173) (lf 136354475212896) (lf 10000343173) (lf 10000343173)) (lf 12819243183) (lf 122609976533143) (lf 3293463)) (node (lf 7674638247921714299016) (lf 170427658059798) (lf 1585320401457348640) (lf 3178833)) (node (lf 12684894363) (lf 12027664488512300269574) (lf 132507057823917) (lf 3416479)) (node (lf 6912598055) (lf 14966989007) (lf 16712130775) (lf 13087604776))) (node (node (node (lf 10134560903) (lf 16644923512) (lf 10134560903) (lf 10134560903)) (lf 26941055115281) (lf 14967070875) (lf 3375401)) (node (lf 46732801122323) (lf 4094124085) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 8191210140627843104918) (lf 114362498449544) (lf 7449927727) (lf 123154966773776)) (node (lf 1333091880732508196) (lf 15101206735) (lf 16980599003) (lf 125356405981236))) (node (node (lf 1122439) (lf 1080961229026328744) (lf 15101305037) (lf 3473717)) (node (lf 14295408773) (lf 21475328032) (lf 61029808365607) (lf 3408231)) (node (lf 811043) (lf 1695939) (lf 1657386792661942320) (lf 15302115428)) (node (lf 10994736881380318609442) (lf 5839167571) (lf 141304224751841) (lf 15436636262)))) (node (node (node (node (lf 1597575) (lf 125358687682646) (lf 1597575) (lf 1597575)) (lf 11611185293) (lf 120960574963908) (lf 3547567)) (node (lf 96217938927759) (lf 99517816152213) (lf 122609976598687) (lf 3260741)) (node (lf 87970997764232) (lf 15369609413) (lf 1941739) (lf 3391859)) (node (lf 99517413499013) (lf 13758931085) (lf 2056439) (lf 15435874339))) (node (node (node (lf 13221601413) (lf 15772450916) (lf 13221601413) (lf 13221601413)) (lf 11745419407) (lf 1108003719927611542) (lf 3178785)) (node (lf 1543675923) (lf 16711622837) (lf 141302345490641) (lf 3473749)) (node (lf 10805747853) (lf 13893165191) (lf 139104127590605) (lf 3441023)) (node (lf 127004935774343) (lf 13893165199) (lf 3080313) (lf 125355600674856))) (node (node (node (lf 13355835527) (lf 16913399920) (lf 13355835527) (lf 13355835527)) (lf 7583703081) (lf 53332555817045) (lf 3522857)) (node (lf 1220755) (lf 139100906021045) (lf 59930162274341) (lf 3473761)) (node (lf 158336117121040) (lf 13960249480) (lf 132507192058031) (lf 131951059927056)) (node (lf 97318121824421) (lf 132505178595473) (lf 1153060609606910172) (lf 131953475846196))) (node (node (lf 11342520453) (lf 1466419) (lf 16980353237) (lf 3408183)) (node (lf 5838659603) (lf 1597507) (lf 1612349146651181094) (lf 3539303)) (node (lf 1859747) (lf 1925339) (lf 132507191877809) (lf 16644292728)) (node (lf 1925293) (lf 6107586579) (lf 141304157634784) (lf 16107044931))))) (node (node (node (node (node (lf 155653) (lf 2064579) (lf 155653) (lf 155653)) (lf 1053944579064430754) (lf 14430134419) (lf 3195139)) (node (lf 1384585) (lf 417811) (lf 53332690001999) (lf 3178813)) (node (lf 10671546503) (lf 1614019) (lf 1108016365720846534) (lf 3244399)) (node (lf 55528894308389) (lf 7315529805) (lf 1153054011731837104) (lf 12080930868))) (node (node (node (lf 1409359877) (lf 136353804124246) (lf 1409359877) (lf 1409359877)) (lf 1433647) (lf 1761367) (lf 3522833)) (node (lf 927837190414786694) (lf 846777897163571348) (lf 1004422578034032798) (lf 3342663)) (node (lf 155035032051730) (lf 125908377247941) (lf 62129722662989) (lf 3424633)) (node (lf 8412526040113556504708) (lf 5436465223) (lf 2056403) (lf 16107462768))) (node (node (node (lf 1543577607) (lf 15772467302) (lf 1543577607) (lf 1543577607)) (lf 8781505959783715618958) (lf 8255152219) (lf 3178789)) (node (lf 10403111059) (lf 8254890043) (lf 1013431976714698912) (lf 3424599)) (node (lf 990895282450497676) (lf 127007486173319) (lf 1957999) (lf 10939924496)) (node (lf 1035920284480454790) (lf 62128917192783) (lf 140754200477880) (lf 136350717116456))) (node (node (lf 1122313) (lf 132503030849705) (lf 139103053766869) (lf 3309867)) (node (lf 1220741) (lf 1135011022429913260) (lf 129757741859012) (lf 3309923)) (node (lf 15100813471) (lf 876623) (lf 1076488969238724782) (lf 11275583528)) (node (lf 101716705222793) (lf 132505178579089) (lf 8255299679) (lf 14362001475)))) (node (node (node (node (lf 9518817198302440767492) (lf 126458065109076) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094009381) (lf 46734814781461) (lf 3293443)) (node (lf 11610988677) (lf 1482805) (lf 6376054863) (lf 3440961)) (node (lf 118208171532423) (lf 1613893) (lf 1108016365720617126) (lf 3375473)) (node (lf 55528894275589) (lf 7315628109) (lf 1007715) (lf 14227767331))) (node (node (node (lf 4630683653) (lf 15033262176) (lf 4630683653) (lf 4630683653)) (lf 7449468967) (lf 1540278906820018198) (lf 3211543)) (node (lf 114910844690577) (lf 3422871575) (lf 53332689952801) (lf 3260747)) (node (lf 14698143899) (lf 1630279) (lf 13429720636300764741676) (lf 3539321)) (node (lf 2751782919) (lf 7449731143) (lf 1728691) (lf 2064547))) (node (node (node (lf 4764917767) (lf 16107044971) (lf 4764917767) (lf 4764917767)) (lf 62125695688745) (lf 14967087323) (lf 3227943)) (node (lf 14161240211) (lf 12550824091) (lf 1153045214430625952) (lf 3391835)) (node (lf 105014032031887) (lf 14027382921) (lf 7584211023) (lf 13087408144)) (node (lf 22542605918217) (lf 62127843418129) (lf 1007707) (lf 116560312827956))) (node (node (lf 92918464454791) (lf 132503030833297) (lf 139103322218709) (lf 3375413)) (node (lf 14295408773) (lf 4094042145) (lf 129757741613220) (lf 3457381)) (node (lf 303139) (lf 1695949) (lf 1657386792662171728) (lf 14228373588)) (node (lf 828759099802173576) (lf 132506252353681) (lf 25636487262) (lf 15301640259)))) (node (node (node (node (lf 1597573) (lf 136353669906516) (lf 1597573) (lf 1597573)) (lf 11879686285) (lf 1531270608053633044) (lf 3416479)) (node (lf 1216014781417381894) (lf 1387141674136125460) (lf 123710025162911) (lf 3547567)) (node (lf 12416360585) (lf 11953868503918561476612) (lf 909419) (lf 3482023)) (node (lf 99517145063557) (lf 15906513101) (lf 811059) (lf 15033172003))) (node (node (node (lf 11074084997) (lf 16913268832) (lf 11074084997) (lf 11074084997)) (lf 11879702671) (lf 1108007568553951430) (lf 3326231)) (node (lf 7674638256168252850316) (lf 20804059158) (lf 12986944728738600452128) (lf 3342673)) (node (lf 14832378011) (lf 12027736546106338197510) (lf 139104396091597) (lf 3359103)) (node (lf 6912532487) (lf 16040730831) (lf 16577781975) (lf 116559507521576))) (node (node (node (lf 11208302727) (lf 2064491) (lf 11208302727) (lf 11208302727)) (lf 3288702993) (lf 14698569883) (lf 3408169)) (node (lf 46732801122309) (lf 4094074925) (lf 15504023779) (lf 3375457)) (node (lf 8191210140627843072142) (lf 114362498449544) (lf 7449731119) (lf 125353990062096)) (node (lf 1333088032240467976) (lf 16174948559) (lf 16980598971) (lf 126455917625396))) (node (node (lf 11342520455) (lf 1080961229026328720) (lf 16980386013) (lf 3506485)) (node (lf 14295670933) (lf 175925887369248) (lf 56631493189671) (lf 3424615)) (node (lf 1351843) (lf 1794255) (lf 1657386792527724592) (lf 15436333158)) (node (lf 1433773) (lf 6107603027) (lf 141304224686305) (lf 876611)))) (node (node (node (node (lf 1335443) (lf 126458199326806) (lf 1335443) (lf 1335443)) (lf 15906218149) (lf 120960574963860) (lf 3383707)) (node (lf 113810124972175) (lf 103916265447589) (lf 1008928926708973774) (lf 3293509)) (node (lf 101165808402580) (lf 13758931077) (lf 1958123) (lf 3539315)) (node (lf 125906229502117) (lf 15906611405) (lf 2023651) (lf 15436374118))) (node (node (node (lf 11074183301) (lf 131956697071716) (lf 11074183301) (lf 11074183301)) (lf 16040452263) (lf 1108007568553853078) (lf 3244321)) (node (lf 3422740499) (lf 16711622825) (lf 123710025113761) (lf 3490133)) (node (lf 846764701211852940) (lf 15503909063) (lf 139104127590573) (lf 3473791)) (node (lf 127005338427527) (lf 16040845519) (lf 3080313) (lf 126455112319016))) (node (node (node (lf 11208417415) (lf 16913465464) (lf 11208417415) (lf 11208417415)) (lf 62125695639569) (lf 53332555767885) (lf 3162411)) (node (lf 12147925139) (lf 16980091067) (lf 1603340847750594628) (lf 3490145)) (node (lf 1319071) (lf 647245) (lf 132507191861423) (lf 136349106503696)) (node (lf 101716705222823) (lf 15101206733) (lf 1153060609606910140) (lf 136351522422836))) (node (node (lf 1122437) (lf 434227) (lf 16980353229) (lf 3424567)) (node (lf 5838659591) (lf 565315) (lf 1612345298024710182) (lf 3178861)) (node (lf 1351717) (lf 1053962173398220994) (lf 141303419347153) (lf 2064542)) (node (lf 1433763) (lf 14430150867) (lf 141304157569248) (lf 16107724912))))) (node (node (node (node (node (lf 548869) (lf 117661971955796) (lf 548869) (lf 548869)) (lf 3288703013) (lf 14698569875) (lf 3227907)) (node (lf 9731940485) (lf 12550840499) (lf 6510338135) (lf 3350935)) (node (lf 14429708439) (lf 1630403) (lf 1108016365720846502) (lf 3285391)) (node (lf 55528088969221) (lf 6241755205) (lf 1085498367919390896) (lf 548899))) (node (node (node (lf 2483101701) (lf 16913186902) (lf 2483101701) (lf 2483101701)) (lf 3288719399) (lf 52232641372183) (lf 3391763)) (node (lf 927837191354310790) (lf 828761849185206420) (lf 1843297) (lf 3162443)) (node (lf 155037179789339) (lf 125907840311429) (lf 62129722662957) (lf 3449251)) (node (lf 1368103) (lf 6376005711) (lf 2056371) (lf 16643981347))) (node (node (node (lf 2617319431) (lf 131956831289446) (lf 2617319431) (lf 2617319431)) (lf 1450033) (lf 6376087635) (lf 3227941)) (node (lf 12013723795) (lf 12819341499) (lf 1153045214564941984) (lf 3473751)) (node (lf 990895282853150860) (lf 127008023044231) (lf 7584211047) (lf 92368640737296)) (node (lf 1035923583015338118) (lf 53331750412305) (lf 16712122552) (lf 16912810024))) (node (node (lf 1188959098322862084) (lf 132503030849681) (lf 14832853205) (lf 3326251)) (node (lf 1482901) (lf 12819316910) (lf 129757741858980) (lf 3342691)) (node (lf 1319057) (lf 745539) (lf 1974385) (lf 12080889908)) (node (lf 828759099802173604) (lf 16175079633) (lf 210014909087838) (lf 14362894422)))) (node (node (node (node (lf 1106053) (lf 14227955796) (lf 1106053) (lf 1106053)) (lf 7315234853) (lf 51132995510293) (lf 3318163)) (node (lf 13758472325) (lf 33538661834773) (lf 123710025195735) (lf 3473729)) (node (lf 963857191810515078) (lf 55531042086981) (lf 9076870067985174806694) (lf 3408241)) (node (lf 88255274378863047984037892) (lf 6241755149) (lf 1007699) (lf 14228414548))) (node (node (node (lf 4630814725) (lf 15772418144) (lf 4630814725) (lf 4630814725)) (lf 11142328842871013425166) (lf 1540282755446259734) (lf 3227927)) (node (lf 6493974569610265067656) (lf 20804157478) (lf 53332555735073) (lf 3293515)) (node (lf 120407194820755) (lf 56630687948871) (lf 139104396091621) (lf 3187075)) (node (lf 6912548903) (lf 7449862223) (lf 1126035161941164210) (lf 98967321215016))) (node (node (node (lf 4765048839) (lf 16108052592) (lf 4765048839) (lf 4765048839)) (lf 7583703087) (lf 14832853147) (lf 3309863)) (node (lf 7748434236364146507923) (lf 16845856923) (lf 1859683) (lf 3277149)) (node (lf 7010483411371519295630) (lf 14027366537) (lf 7584210991) (lf 116557896908816)) (node (lf 26940786663433) (lf 62128917192721) (lf 1007675) (lf 117659824472116))) (node (node (lf 9731907719) (lf 132503030800529) (lf 15101305045) (lf 3391797)) (node (lf 14295670933) (lf 175925887369248) (lf 1892455) (lf 3539301)) (node (lf 319523) (lf 1679555) (lf 1657386792662171696) (lf 14362591318)) (node (lf 828759099802157192) (lf 8855446076609906966672) (lf 210014909087838) (lf 15302418532)))) (node (node (node (node (lf 1204359) (lf 16913170516) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 12544200348022960848916) (lf 3449251)) (node (lf 87420906365063) (lf 1387137825643986964) (lf 123710025097375) (lf 3178821)) (node (lf 12416458889) (lf 11953940561512599404548) (lf 876643) (lf 3539313)) (node (lf 125906229469349) (lf 14832738501) (lf 679987) (lf 15033720928))) (node (node (node (lf 13221568645) (lf 126459138850916) (lf 13221568645) (lf 13221568645)) (lf 16040468655) (lf 999917328870719638) (lf 3162395)) (node (lf 7674638256168252850312) (lf 12416622761) (lf 1585320401457250336) (lf 3375445)) (node (lf 14832328853) (lf 14430101703) (lf 139104396091565) (lf 3383707)) (node (lf 88859811084653856798556166) (lf 14966972615) (lf 2039929) (lf 117659019165736))) (node (node (node (lf 13355786375) (lf 2064619) (lf 13355786375) (lf 13355786375)) (lf 7583703085) (lf 9224371956933029675162) (lf 3424553)) (node (lf 1243022085866012676) (lf 1423171021246464044) (lf 8634112179769926238370) (lf 3408225)) (node (lf 1318945) (lf 13289160840) (lf 110620845065368920025317422) (lf 126453501706256)) (node (lf 1333091880732508168) (lf 14027448465) (lf 141304224653533) (lf 12080472116))) (node (node (lf 9731907717) (lf 1080961229026295952) (lf 139103053717709) (lf 3522869)) (node (lf 117110136283269) (lf 21475229728) (lf 61029808136231) (lf 3457383)) (node (lf 1368227) (lf 1925327) (lf 141303419363565) (lf 1925278)) (node (lf 1417379) (lf 5704933395) (lf 141303956250849) (lf 1925187)))) (node (node (node (node (lf 1597587) (lf 14362173526) (lf 1597587) (lf 1597587)) (lf 12684992653) (lf 117112082825364) (lf 3178761)) (node (lf 96217938911367) (lf 103916265447573) (lf 1008928926708973726) (lf 3211591)) (node (lf 101165137297544) (lf 15369674949) (lf 1925347) (lf 3252619)) (node (lf 125906229436549) (lf 15906480269) (lf 2023635) (lf 1335403))) (node (node (node (lf 13221666949) (lf 136354743648356) (lf 13221666949) (lf 13221666949)) (lf 12819226767) (lf 9076798001593970114710) (lf 3277089)) (node (lf 82814444134824463330082835) (lf 136351858458792) (lf 141302345474257) (lf 3539285)) (node (lf 990879889287708812) (lf 14430036103) (lf 8855504637150434525356) (lf 3506559)) (node (lf 783718705347707014) (lf 16040714383) (lf 3080313) (lf 11275165736))) (node (node (lf 13355901063) (lf 7583703057) (lf 1567305453124927564) (lf 3195179)) (node (lf 14295408787) (lf 12685058221) (lf 1603340847750594596) (lf 3514795)) (node (lf 10805829777) (lf 630851) (lf 131407143362735) (lf 16912613392)) (node (lf 97318121824393) (lf 16174948557) (lf 1153060609606779068) (lf 16912908340))) (node (node (lf 11342585993) (lf 3959857203) (lf 1826911) (lf 3473719)) (node (lf 1252047976952643590) (lf 581699) (lf 1612349146650951718) (lf 3309933)) (node (lf 29140078370853) (lf 1679437) (lf 141303419347121) (lf 11274616867)) (node (lf 1532079) (lf 14698586323) (lf 141303889133792) (lf 16643981379))))) (node (node (node (node (node (lf 548871) (lf 123159530176596) (lf 548871) (lf 548871)) (lf 4094042157) (lf 8043744303020015894674) (lf 3252619)) (node (lf 11611021453) (lf 12148170899) (lf 6510338127) (lf 3375425)) (node (lf 14429642887) (lf 1728707) (lf 1071983720075411622) (lf 3309935)) (node (lf 29140078338053) (lf 7315497029) (lf 9445818464107209818288) (lf 1335363))) (node (node (node (lf 4630585349) (lf 125359358771296) (lf 4630585349) (lf 4630585349)) (lf 7449485359) (lf 1540282755446358086) (lf 3178773)) (node (lf 18143082831881) (lf 846776247694688404) (lf 53332690051153) (lf 3195211)) (node (lf 10671579283) (lf 125908377182341) (lf 62129722466349) (lf 3473785)) (node (lf 3154452519) (lf 7449747535) (lf 1859795) (lf 16644333688))) (node (node (node (lf 4764803079) (lf 136354877866086) (lf 4764803079) (lf 4764803079)) (lf 3288719401) (lf 8255168603) (lf 3309861)) (node (lf 14161207443) (lf 12685107355) (lf 9445746397716005126304) (lf 3490135)) (node (lf 87421577519247) (lf 8486466157489704943750) (lf 62129856897103) (lf 98965710602256)) (node (lf 1384489) (lf 62127843434513) (lf 17181909176) (lf 12080144436))) (node (node (lf 1188972292462395396) (lf 97318390276241) (lf 16980353243) (lf 3457327)) (node (lf 1745045) (lf 12819316894) (lf 125909249589412) (lf 3375461)) (node (lf 1843361) (lf 876635) (lf 62129856946225) (lf 1294403)) (node (lf 792726454291169416) (lf 15101206673) (lf 25636585582) (lf 15033172035)))) (node (node (node (node (lf 1204357) (lf 15772319828) (lf 1204357) (lf 1204357)) (lf 7315365933) (lf 1531274456545771588) (lf 3326211)) (node (lf 13758734477) (lf 33538661720085) (lf 123710025195679) (lf 3506497)) (node (lf 12416376981) (lf 46734412128261) (lf 1925227) (lf 3441009)) (node (lf 88255274414894044026257412) (lf 14027432133) (lf 1007667) (lf 14362001443))) (node (node (node (lf 9463472261) (lf 131956428636256) (lf 9463472261) (lf 9463472261)) (lf 11879702695) (lf 12617996332616565440534) (lf 3277079)) (node (lf 7674566190327676371080) (lf 20804157462) (lf 1585320401457348688) (lf 3342667)) (node (lf 981886983952621714) (lf 56630687883271) (lf 132507057823949) (lf 3219847)) (node (lf 56627600613383) (lf 14027448519) (lf 16712130791) (lf 11274838056))) (node (node (node (lf 9597689991) (lf 16643981419) (lf 9597689991) (lf 9597689991)) (lf 3288703017) (lf 14967070931) (lf 3326247)) (node (lf 1220629) (lf 1548349) (lf 6913040483) (lf 3342685)) (node (lf 8191075032088930599054) (lf 13960265924) (lf 7449927759) (lf 117657408552976)) (node (lf 10920688686960707141640) (lf 12396716465226540220432) (lf 8255135803) (lf 123157382692916))) (node (node (lf 11342520455) (lf 797232803100295312) (lf 139103322218701) (lf 3424565)) (node (lf 12147925125) (lf 21475328048) (lf 61029808365639) (lf 3359079)) (node (lf 417827) (lf 1794253) (lf 13577312605488510795824) (lf 15033679968)) (node (lf 385069) (lf 1728595) (lf 141304224751857) (lf 15435874371)))) (node (node (node (node (lf 1335431) (lf 123159664394326) (lf 1335431) (lf 1335431)) (lf 12684992677) (lf 1531274456545656852) (lf 3514795)) (node (lf 113809185431687) (lf 1387141674136010772) (lf 122610245099679) (lf 3227973)) (node (lf 828750302433935496) (lf 14295867589) (lf 1007723) (lf 3359091)) (node (lf 125905424130181) (lf 15906480325) (lf 1666398938913718322) (lf 15302156388))) (node (node (node (lf 11074117765) (lf 15301697636) (lf 11074117765) (lf 11074117765)) (lf 12819226791) (lf 1108007568553951382) (lf 3244315)) (node (lf 7674638256168252833928) (lf 136901614280873) (lf 1585320401323032608) (lf 3391829)) (node (lf 12684845197) (lf 15503843527) (lf 132507057627309) (lf 3408255)) (node (lf 96218610196615) (lf 16040714439) (lf 3080313) (lf 123156577386536))) (node (node (node (lf 11208351879) (lf 136355548954736) (lf 11208351879) (lf 11208351879)) (lf 3288670225) (lf 1810525) (lf 3457321)) (node (lf 1243039678052057092) (lf 12685107381) (lf 1876069) (lf 3440993)) (node (lf 6509830161) (lf 13960265864) (lf 132507192058063) (lf 15771762704)) (node (lf 1333091880732491784) (lf 132506252353743) (lf 141304224653501) (lf 15772057652))) (node (node (lf 9731907717) (lf 1080961228892078224) (lf 14832804045) (lf 3359031)) (node (lf 1237015) (lf 175925887369248) (lf 1612349146651181126) (lf 3506535)) (node (lf 1466531) (lf 1794243) (lf 141303419363537) (lf 16107421808)) (node (lf 1532077) (lf 5839151123) (lf 141304157634800) (lf 1925315)))) (node (node (node (node (lf 873787397950718084) (lf 15772336214) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906349229) (lf 990909030104334484) (lf 3293449)) (node (lf 113810124955783) (lf 101716973625493) (lf 1008928926708908190) (lf 3227975)) (node (lf 101165808402568) (lf 14295801989) (lf 2056427) (lf 3375481)) (node (lf 6641602578041397330052) (lf 8707854109071898083468) (lf 2023603) (lf 1925283))) (node (node (node (lf 13221798021) (lf 16913301604) (lf 13221798021) (lf 13221798021)) (lf 16040583343) (lf 1794139) (lf 3293473)) (node (lf 10134659219) (lf 1531963) (lf 141302345375905) (lf 3359063)) (node (lf 990895282853200020) (lf 15503777927) (lf 9298240007368015970476) (lf 3539327)) (node (lf 1035923583082487970) (lf 8781650092566125265038) (lf 3080313) (lf 15771959336))) (node (node (lf 13356032135) (lf 91882494582086001678942224) (lf 139103322218715) (lf 3244331)) (node (lf 12147925139) (lf 16980091061) (lf 1603336999258325028) (lf 3539297)) (node (lf 15100813471) (lf 745549) (lf 1080995317913796814) (lf 1294371)) (node (lf 101716705222821) (lf 14027432081) (lf 1139548160517701820) (lf 14227767363))) (node (node (lf 1187977) (lf 3557187603) (lf 53332690034775) (lf 3506487)) (node (lf 10671546515) (lf 680003) (lf 13208364209366475784230) (lf 3342701)) (node (lf 55528357437477) (lf 5436448837) (lf 141303419117745) (lf 11275624488)) (node (lf 1925295) (lf 14295916691) (lf 3162371) (lf 16644595832))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21761968483084d 0x1b5a42fc4790bbd 0x64c15446d78e4a 0xfc4214486181de) (w 0x21962c685e890c7 0x12540a9805d077d 0x7f41188235025e 0x219e39886e8846b)) (q (w 0xe6404848698e1a 0x21b639a86be90d7 0xab2437c7350ced 0x197c0c681f1034e) (w 0x181430086070c86 0x179a438c00b0bfe 0xb1c09748738a8a 0xaba43ac13d028a))) (q (q (w 0x19fc43bc5e90b1e 0x1b1c30a86170e72 0x168c20d48798d86 0x21f613d82ae90f7) (w 0x7a43fc7350e65 0x10ea440c0ff0206 0xcd421ac4350b3a 0xc7c20e443b8922)) (q (w 0x162c2f640f581ea 0x205429688088bdb 0x16642ec48839022 0x221e26784f6910b) (w 0x222639987350e3d 0x1c8c2de488b8b76 0x1cd435a488d8c2a 0x13da448c6bf111f)))) (q (q (q (w 0x1cc434445ed8bda 0x225639786a69127 0x1ccc44bc7350da5 0x165a44dc4b51133) (w 0x1f0a38bc61b0e2e 0x17a244ec2b50572 0x19ba44fc61b0e66 0x1c4c362466f8e4a)) (q (w 0x21bc33548a18dea 0x229639886b69147 0x225c35f48a78daa 0xcec2844897884e) (w 0x1b6e36e86da9153 0xbcc455c4b50d1e 0x224e449866c85e7 0xa52456c33b0871))) (q (q (w 0x22be35d86170ce6 0x16f2458c3170831 0x1adc459c6130e42 0xfc445bc413116b) (w 0x1eb415d87da9173 0xcf421a489d913a 0x22f639a86869177 0xbd4446c88d0d15)) (q (w 0x23061f28356917f 0x1ccc30d868705e9 0x231643786869187 0x232617a88c7855a) (w 0xa5a465c15b0299 0xbb6176868b0cde 0x19b2337c59f0545 0x22ce13d82951166))))) (q (q (q (q (w 0x1082114c2290559 0x56c0a748cd862e 0x234633b82ac919f 0xa52469c3e50995) (w 0x1cd438548d584f6 0x23662c785e691af 0x18c246dc52d0bc1 0x1b44356460d8c1a)) (q (w 0x18c60f883690cc6 0xa8a46ec5b10b85 0xcf400f48df850e 0x7c4308866491c3) (w 0x19b439887208ccb 0x23961fd841a91c7 0x137a473c865084d 0xb7c2ee48e98b26))) (q (q (w 0x23b60ad876491d7 0x1f32477c15b0ec5 0x18b2478c7b5056a 0x39c3e5462d8e3a) (w 0x15142f548f381ca 0x23de23c841a91eb 0xd5a47cc15b0ef1 0x18ca47dc355071e)) (q (w 0x1cc433646338c22 0x1e9c3ff801e91fb 0x23fe29985e08fff 0x1b74339490188f6) (w 0x22bc20949038d76 0x1ae2483c27b120b 0x104c484c6eb0e26 0xcf421c490b89be)))) (q (q (q (w 0x243e45e8732921b 0x1aea461c8c30bd5 0xc1447046bb8dba 0x59c0ad876e91c3) (w 0x5cc0ba81e89223 0x245629085e09227 0x1c8e34587250e45 0x46248bc8a50e41)) (q (w 0x124c21a491982ce 0x247639a86ee9237 0x160248fc5cb0bd1 0x163c2f449218a5a) (w 0x24962e884549247 0x1302493c0d9003d 0x1654209492988de 0x198e33181f09257))) (q (q (w 0x1cca496c4730995 0x17ac2b888d791ae 0x24c622684c4925f 0x158a499c47311d5) (w 0xe541bd4563876e 0x132426583b50896 0x24d62a185ea8897 0x7a49bc8650851)) (q (w 0x4043b0c7610ed2 0x1db23b4c105020e 0x1da43c887e51102 0x1e34440876a8ed3) (w 0x231417848818fc2 0x60c12c82ec9273 0x24ee34482f085db 0xa4c336c66d0c26)))))) (q (q (q (q (q (w 0x233249fc27b127b 0x38c493494188ee 0x1fc08c492782ea 0x55c3a787691287) (w 0x964464494582aa 0x9ec41285ef1042 0x251e04280ac9193 0x1f2a336c66d0521)) (q (w 0x11f42f449498572 0x234630d88d09297 0x48249cc9390559 0x1c94345494d81c6) (w 0xe5c29f494f8caa 0xed4228849a92a3 0x139a4a9c153029a 0x12142134955863a))) (q (q (w 0x256630d86bf12af 0x15541b488950e01 0x1ce436388e6912b 0x19ec33f86150c2e) (w 0x1b0a30ac485055a 0x1b0e39c86178e4a 0x16542f4895b884e 0x185624286150b1e)) (q (w 0x19ea4aec15d02a5 0xab433dc7390e4a 0x1c74302495f8bd2 0x258e005865f12c3) (w 0x1aa24b2c7250ca9 0x25861b4800b12c2 0xa424b3c02d03a5 0x1c74354496984f6)))) (q (q (q (w 0x25b64ac86b492d7 0x25be095846708a9 0xab24b8c53909c5 0x9ec15649738b26) (w 0xb6c170820292eb 0x137a4bcc14512ef 0xb24172497b8306 0x183a164c153029e)) (q (w 0xa1c066460f8c22 0x8542be89508c23 0x65427281ed09ce 0x164426d4215856e) (w 0x184c35b86e9081e 0x254636d84ae8dd3 0x19fc4bec6dd0d8d 0x237e06f88de92ff))) (q (q (w 0x16b24c0c18303a1 0x16bc2e049838ba2 0x261e0c184e0930b 0x109a44bc8970961) (w 0x19dc4ba498987e2 0xcec3e6498b8c36 0x8bc0ed81bc931b 0x26464bf82b0931f)) (q (w 0x2a4c9c3cd0969 0x1042302c6070c0a 0x1042303c3f112da 0x1db22cac2950b2a) (w 0x91417a496d890a 0x265e0678416932b 0x195625b86d70ca9 0x1a0232cc6190cb1))))) (q (q (q (q (w 0x1b5e15686818c32 0x7c230cc6190ce9 0x197c0f8467592c6 0x1aa635483688cbf) (w 0x258e16e82d70405 0x1b64388c7130e21 0x23ac2d282a68db3 0x266e12c89809333)) (q (w 0xa8a4cec8670ca5 0x324144499f842e 0x268649182ac8193 0x186e30d86770e66) (w 0x13924d1c0850289 0xc2c20949a58a76 0x18042ff800a934f 0x184c35b84108bff))) (q (q (w 0x184e436866a8c03 0x255a32bc7130cad 0x264421546b787e2 0x26ae185840e9353) (w 0x263a4d6c485112d 0x22f435f498f82ea 0x26be1e08358917b 0x139a4d8c6150f69)) (q (w 0x49c09f49b3864e 0x18d63968634936b 0x3324dbc4850f69 0x18544c649b9824e) (w 0x171419581a50572 0x1d4057498d8b5e 0x26f60ad877a9377 0x19dc4dfc7350ca1)))) (q (q (q (w 0x23224e0c99b0cef 0x251a4e1c1550c2a 0x55c4a2874f00f6 0xc140d288c9124e) (w 0x263c11c833b131a 0x17c0ba82bb037a 0x8e62d785c10b8a 0x8e2464c12b027d)) (q (w 0xcac4d889c30c2a 0x16bc2e085c50576 0x8e60d2898d0676 0x1dea493c2bb0b8d) (w 0x58408f4945820a 0x56c08d494780fe 0x26c615d85c4931b 0x26ea4e1c3fb086d))) (q (q (w 0xb1c17149bb810a 0x2716041812085c7 0x95c17b49c78576 0x272e15c85c49393) (w 0x235e2f288d70ad9 0x130a4e6c4930985 0x1ec1ac49cf875e 0x1cd639a86e693a3)) (q (w 0x13724e9c15b138d 0x275e14a89d58b26 0x17924ecc0990169 0x1cd439949db8a8a) (w 0x277639287388e6b 0x277e2d784d30a11 0x2786200848d0865 0x104235fc9bf0d7d))))))) (q (q (q (q (q (q (w 0x1582448c8631122 0x154431849e3876e 0x164427d49e58a9e 0x15b4392870e93cf) (w 0x1ce42f3470f8de6 0x13e24f4c6f30e4a 0x14c08f470f8e1e 0x48401982a493d7)) (q (w 0x21a42b649ed81d2 0x1b7437b84fa90d3 0x13da363c6c70b26 0x15142b646dd8a8a) (w 0x27c62c584f693df 0x1b1e21586c71351 0x27ce23783db0995 0x176a484c90909b5))) (q (q (w 0x277437949f58a42 0x1cce447873293bb 0x132a37ac7130de9 0x1184262488f88e2) (w 0x26fc37749f7891a 0x26fe03d894c8ddf 0x46a375c7130dd5 0x17124fcc11f0062)) (q (w 0x17d42e349fb8b5e 0x27fe07282a893fb 0x1c7a4f3c9e70855 0x16dc2148a0190da) (w 0x11cc2ee4a0387e2 0x281e1858350940b 0xc601880330551 0xfc42db89170821)))) (q (q (q (w 0x282629685da922f 0x282e40885451015 0x16da506c0550a11 0x16a41504a0f9402) (w 0x284e2d482a49423 0x10d2307c60f0015 0x25405a4a15891a 0x286626784f8942f)) (q (w 0xd5a50dc71f0b6d 0x267c1524a1d867e 0x96412b8758933f 0x1a463498690943f) (w 0x13ea510c0370289 0x26c1df4a23899e 0x1d7412d8858944b 0x28a64ee85ea944f))) (q (q (w 0x106a379c7250de5 0x11f4262472588d6 0x28b626985029457 0x1072448c3f11121) (w 0x115c5154a2f806a 0xda44b586969463 0x1684274496b862a 0x8640d04a338bb2)) (q (w 0xe44354a35806e 0x28d60b98a3490d7 0x6fa0e1c1750385 0x5dc14441bf82ea) (w 0x157e28d855e8513 0x13521a3c305068d 0xc1c20343098612 0xca61818328880f))))) (q (q (q (q (w 0x7120dec1750379 0x5d40e041c582ea 0x135628d85608383 0x14fa29ec5190a79) (w 0x14642a0453f8a32 0x6860b981a08a83 0x68a0cfc173033d 0x146c2b141a382e6)) (q (w 0x158e2d885c08ac3 0x1712064c2cb0191 0x146c4f14a378b62 0x14ae288852a93c7) (w 0x6d2294c5110a51 0xbec18a41b582da 0xcc617e8330862b 0xc4a199c2fd0665))) (q (q (w 0x144c2aa431385f6 0x134628a84d08aab 0x63a0c6c16b0319 0x5944dd418f82d6) (w 0x112e181844a9377 0x8d24f2c51313c9 0x5ac43842358466 0x182e305800a90e3)) (q (w 0x2a301c6030015 0x189405e400b8c12 0x182632d81f0817b 0x7c2312c65d03e1) (w 0x199c11641f18cc2 0x196e3528368845b 0xda232ec6a706d1 0x1ab41b446618d56)))) (q (q (q (w 0xda635783688ccf 0x1342224c6cb0891 0x1b9426846a58dc2 0x134637184d08d4f) (w 0x165a355c7190b2d 0x1cc405e45978e36 0x11263988448817b 0x8b2355c7310d55)) (q (w 0x1a4c311422d8e26 0x182639686088c47 0x180a32dc72d0cb5 0x1cbc31246038e5e) (w 0x1976397865c8c4b 0x192a322c71d0c89 0x1c7434b464b8e3a 0x1a5e38e869e8d27))) (q (q (w 0x1a6234fc71d0d49 0x1c1400546998e0a 0x7c638281f08017 0x187a330c7050cc1) (w 0x1b4431f461f8da2 0x1a6e368869a8c7f 0x182a350c6d10d41 0x1b44333460b8da2)) (q (w 0x193e342864e8ccf 0x1902314c6850c51 0x1fdc00f46418d0a 0xdc61b8801e8d0b) (w 0x7a183c307003d 0xbe400f43038606 0xc16182801e85f3 0x7a1b6c36d003d)))))) (q (q (q (q (q (w 0x1ec400f437786ee 0x1ab63f6801e8d4b 0x7a357c7e1003d 0x1fec00f46cb9006) (w 0x1b863f2801e8da3 0x7a371c7f1003d 0x1f2400f46e58fd2 0x7e3a5801e8e0b)) (q (w 0xdea00ec01d06f5 0x4c1bd47138f12 0x6600c837a8027 0x1a121bdc79f0e25) (w 0x5e418446858f3e 0x3260bb80c88613 0x1a9a17cc78705f1 0x5c426846a782e2))) (q (q (w 0x1a7e0b8869e89a3 0x1ab2352c77f0d49 0x1e3435746ad8f2e 0x1b2e3d586ca8d5f) (w 0x1b82368c7a30da1 0x1e6c37146e18f22 0x1b963ca86e48dc7 0x7a382c7830e09)) (q (w 0x5411a401f8e86 0x1c4e0c189d6846b 0xa4217bc88d05ed 0xc1a38cc18311d2) (w 0x106c21083ff063e 0x9f433a471b88d6 0xa4c0c0871d84fe 0xcc0d0472d852e)))) (q (q (q (w 0x1c62397c2a5133e 0x1ffa38cc8fd10ce 0x21440098019003a 0x1d0e4ea82908e63) (w 0x17723a5c681055d 0xa4a3c4c53d043e 0x1e3613d85b911c6 0x1c8e2dd872305e1)) (q (w 0x1ec63ec85450fa5 0x13023c4c7890bb1 0xffc18147c987ae 0x1f9643c88628fc3) (w 0xa823f4c30b083d 0x1a5418947ed8076 0xaa451a81448627 0xfd41f989608fe3))) (q (q (w 0x1fee10d853c8fef 0x23f4452892b0525 0x6a40d786749007 0x15140d684f8835f) (w 0xcec2864675899e 0x23a6240891e91c7 0x247e1e183c906d1 0x14f4495c5a50bbd)) (q (w 0x28d40438089054e 0x168c21c4961828a 0x15a62b485ea933f 0x17724eac1ad1431) (w 0x12bc2f484570b92 0x182434182d493af 0x1444289856c85ab 0x5b40b581d08d07))))) (q (q (q (q (w 0x125c200896e9473 0x424066496f8ba2 0x37c09382870806 0x199c37e852a9477) (w 0x23a444c84b08dfb 0xaba44cc4590902 0x11642074a3d8506 0x116424084b0947f)) (q (w 0x290e22b89149483 0x10421cdc39b0a79 0x1b4c452887f10ca 0x106a522c4b10daa) (w 0x292623c8a4781e6 0x292e21b85c91295 0x22c2526c1ad09f5 0x125c3984a4f88ea))) (q (q (w 0x133c36e4a518932 0xcac19d88470dbb 0x29562c782ac94a7 0x2da52bc1ab0561) (w 0x285a52cc08500ee 0x115c2084a1780da 0x2da52ec5df14b7 0x21403b801307aa)) (q (w 0x29861e484b694bf 0x21da531c10b1175 0x1b4c340887790fe 0xfec5234a658dbe) (w 0x2436085890c94cf 0x10d2534c2810d55 0x16ac20d4a6b8932 0x296450b87fe94db)))) (q (q (q (w 0x42408587fe942f 0x29c611385e694df 0x29ce17f82fb081d 0x179a53ac2270bd5) (w 0x14a253bc5170a26 0x29e6288865b0df6 0x29ee1128a5514e1 0x1ac253ec6090cd1)) (q (w 0x14a232dc3cf0cb6 0xa0415646b18412 0x2a0628a84dc94ff 0x13ea541c59309f5) (w 0x89450c4a858096 0x1bac3934a87844e 0x105c18687f69513 0x13da3fbca730822))) (q (q (w 0x2a121d6c3a9075a 0xd7c1e74a858092 0xe2c270435f86c2 0x144c2f243cf870a) (w 0xb3c1784a8b8a2e 0x2a3e2e685e8951b 0x140a548c38b09b5 0x14842ec4a938676)) (q (w 0x2a062888a80952b 0x74a54bc03f0605 0x643564a998052 0x22b254dc013003a) (w 0x5cc54b4a9d87f6 0x2a7e23e8434952f 0x1ba61bf83830dd1 0x179a54fc32b153d)))))))) (q (q (q (q (q (q (q (w 0x1bd43934aa18b9a 0x741824aa38b7a 0x2a9e3848554954b 0x2aa6123824f0cc5) (w 0x7400980190dc1 0x57450b4aab903e 0xbd44a781d4942f 0x2abe5478630955b)) (q (w 0x2ac623d84670e61 0x10d2559c5d30bbd 0x21da537ca6f14a2 0x26740e9487790de) (w 0x267626781ad09be 0x133c4ea83ab09f5 0xcac21a4ab5835a 0xcec1ab4ab781ee))) (q (q (w 0xf4c1ee87309573 0x2af62e985da9577 0xab455fc6810df1 0x121c24086669583) (w 0x121c24086a89587 0x28fe1f98a3e8903 0x2682468c8d10ca1 0x1cfc2f549a190fe)) (q (w 0x5dc0b982a0958b 0x10f42d38508958f 0xcd419e8aa49593 0x7400c86d0954b) (w 0x21bc1574acb909a 0xfec07a4acd8d0e 0xf7c18d835881eb 0x2b4619d8434959f)))) (q (q (q (w 0x2b4e19a84990865 0xd5256ac3d506ad 0x6f256bc8fb0652 0x2b6628485030476) (w 0x299607b8a650969 0xfb2567c077159d 0xd5a56dc35711f6 0x2b6e56d8add8762)) (q (w 0xd3a184c51d0611 0xd3a56fc357006a 0x6b45564ae18652 0x12c4453841095c7) (w 0x1fb63f682a2914f 0xd42572c1ad03a1 0x1de03b831b07be 0xaca4fac2cf13e9))) (q (q (w 0x100c1834ae7957e 0x2bae044814495d3 0x2bb613280990165 0x1f7a577c3b309a9) (w 0xeb425a4af194e6 0x2bce0268330875b 0xab253eca7d04bd 0xe8c27b4af58362)) (q (w 0xeb61d683a7874e 0x1ca257bc8b514e5 0xc740d04af98db6 0x2bf607d81b495f7) (w 0x132257fc0e50545 0x2c0e24a8b0187a2 0x5440a7823d0145 0x2c161b9848f029f))))) (q (q (q (q (w 0x170a583c6ab0e6d 0x7f41744b098be2 0x1c435242e785ce 0x1ec074812085d3) (w 0x2c3623584209617 0x15aa587c52d0bb1 0x1c442b84b118e22 0x28360298a0c9627)) (q (w 0x170a58ac0750241 0x1c418345c38bde 0x2c66081811e962f 0x298a58dc06902c2) (w 0x1440904b1d88fa 0xc7c57d4b1f8236 0x17fc34a831495f7 0x15342e686308d2b))) (q (q (w 0x109c2f585e90756 0x1392590c86d10fe 0x1a92298c5310336 0x1412591c0d901c6) (w 0x1392592c5030472 0x134c2714b2789a6 0x2cae1fd84389653 0x2c9257dcafb0841)) (q (w 0x13da596c5af09a6 0x2c42450c42d1142 0x22142e14b118a42 0xfec20c45c38a5a) (w 0x2cbe18e8418910b 0x1322598c4cf09b9 0x11142084b3387ca 0x22d420744458882)))) (q (q (q (w 0x16ec437871e916b 0x9ec59bc2af166b 0x2cee26985ac9673 0x1d9a59ec27b0525) (w 0x4143b34b3f8256 0x106401e841a9683 0x2d16452840e9687 0x2a5a4a6c0791299)) (q (w 0x2d1e15482a3050e 0x21e25a4c879085d 0x59c2624879890a 0x2d362a18b2c9697) (w 0x17c45a7c1630989 0x2d4e481829296a3 0x1c7a5aac24102a5 0x286a5abc5bb12b2))) (q (q (w 0xf942604b598e2e 0x3c418f842096b7 0x2a3654685de96bb 0x2a262dc8a8909b5) (w 0x25e25afc30105f6 0x1fd43c380850132 0x2d8619b850292f3 0x2d8e15a81950551)) (q (w 0x2d5e17f82fd16ad 0x2dc04d83e30025 0x1d2403a8085015a 0x1fd412c82570ff2) (w 0x197a5b2c15b048a 0xb44316c0fd0c5a 0x1c3f987851672 0x1e1416a4b678012)))))) (q (q (q (q (q (w 0x1a0453d8b670fe6 0x22fc103871f10fe 0x16ec395869105e2 0xbfc1618a6896cf) (w 0xbc45b38a698602 0x16ec390872b0d22 0x38c03a811896cf 0x1d2409382f916d3)) (q (w 0x2d9c082815502ae 0x2d5c3f187e70ece 0xf042614b6b8fce 0x273e24889ce96db) (w 0x4c43ac08d10e9 0x22da5b7c7f505f2 0xf6c00948b7819e 0x414249843b0986))) (q (q (w 0x2dce1e884c296e3 0x38c5b74b758922 0x2dd43fa82f916e2 0x2dc62d98a9296df) (w 0xf6c26184930ecd 0x1fd45ba8b6f003a 0x2d7e5af87ea96df 0x1d9a5b7c16716dd)) (q (w 0xbf42154b7782c6 0x22e43ef4b7985fe 0x1ec08c80cf01d6 0x2ddc5bc80f705f6) (w 0x2cfc5b58b6f0fc6 0x2dbc09382f896df 0xbe2507ca0f0ece 0x2bda5b7c01d0026)))) (q (q (q (w 0x11b43ef4af788ae 0x283e5b58a0f15ee 0x46257bc1270ecd 0x16cc21c4b6b80f6) (w 0xc0417d897a96f7 0x2dfe18e841c96fb 0x4725c0c21b033d 0x10ac3f14b838106)) (q (w 0xbfc17e80f71682 0x22b62d988ac970b 0xa8c0ce828705f1 0xcec1aa4b878552) (w 0x2b8656f8ae09713 0x124c0af83e50985 0x151455184f69717 0x1d2c3644b8d8fde))) (q (q (w 0x2e3e26989548e97 0x29ec534820705a9 0x1c643604a6985e2 0x3dc3e387af0856) (w 0x46415c82bb059e 0xbfc17e8121028a 0x56c3b34b9185f6 0xe43f58b911727)) (q (w 0x10843f18327006a 0x2e46075847911ca 0xbfc17e80f71691 0x2e465c882f89693) (w 0xb7c3f6c2b90fd9 0xb4c53d862c972b 0xbc417a82af0b9a 0x1a44340887f0e2e))))) (q (q (q (q (w 0x26b420786bd0d6a 0x1fcc3c282ff05fa 0xc0417d8009000e 0x12145a4400784f6) (w 0x1d408c81050fc6 0x55c3b3874901c6 0x2e543e3800702aa 0xbfc2e48716800f)) (q (w 0xbc08c462d8602 0x2e4c5a4c0e3028a 0x15a425a4b9785f2 0x1a44369873d05ea) (w 0x1214364886d12fa 0x2d045cb45698d6e 0x1fe417e85690fc6 0x15a650787fd0bde))) (q (q (w 0x55c0a280850e91 0x23743f14b9782aa 0x1b043d786b70576 0x1a1c17a86ab16ca) (w 0x17242e9862d025e 0xbf45cb85690bba 0x9ec59f830105fe 0xbe450787fd01c6)) (q (w 0x38c0828b6a8ad3 0x1adc45e82f091bb 0x1f7c17e88dd0fc6 0x21dc07b8118917b) (w 0x2b412282ef0d0e 0x12a43a4807512f2 0x4c409788bd02ae 0x15a416782c7026e)))) (q (q (q (w 0x115c5ca87c701c6 0x2e443ef82f9000e 0x1e59f8a0f0ffa 0x132c24a83930025) (w 0x12544f9801280eb 0x4bc0af847316a2 0x4de2f887f5058e 0x4bc0af80750989)) (q (w 0x11cc2f085dd0ba6 0x1f9c09b85f10fea 0x283c3fe8b3f000e 0x17c4499400785f2) (w 0xae4018812080eb 0x4ce07782df0266 0x56c5c388610fe1 0xb7c07781330572))) (q (q (w 0x1c06482cb025e 0xbe450787fd167e 0x4ce30c86ec800f 0x4de21b83b50871) (w 0x250a165c5b1086d 0xae4151456982c2 0x1c5c33582928fe3 0x58403e8116917b)) (q (w 0x1e57b800691bb 0x107620d83950839 0xbd2499cacd05e1 0xcec47d497984ae) (w 0x1e0038800941f 0x151443989dd09ed 0x1eba4eec30105fa 0x17421b4af796fa))))))) (q (q (q (q (q (q (w 0x1c408f4b3f8866 0x2d96531876696a3 0x2cfa5c3c5b11361 0x79a5c8c5b107f6) (w 0x28a427b4b9584da 0x2e5e2f787f90a8a 0x16c418082fd0b82 0xbf45cb4b9988fa)) (q (w 0x2e644004b978602 0x13525b2c00716ca 0x142428181bb0776 0xec420080188377) (w 0xd5c47d8439086a 0x2e66029805b0b62 0x16c45cdc5f50b81 0x142c1dd849e973b))) (q (q (w 0x2cfc085805b08a2 0x169c1a285b10872 0x2e862f88800973f 0x16c45cf8ba38b82) (w 0x2e9629684e4973f 0x2e7c5cccb990a11 0x1fd45b287ef068a 0x1f1a5b2c5b1000e)) (q (w 0x272c15d87eb15ee 0x1cf42f58543165a 0x1714360897d10ce 0x2bde4ab84850b5e) (w 0x1f9a5cfc2ff05fa 0x1f8c4c28b9f1742 0xa6c2724b9f96ca 0x17042cc8074974f)))) (q (q (q (w 0x2eae2ce85c09753 0x277427f858f1581 0x6b418082fd0a8a 0xd5c225835889ff) (w 0x1fd41f2807102c6 0xaec3d7444b800e 0x171c22587f909fe 0x1fbc3f38ba10ece)) (q (w 0x6b430a444b973e 0x171c15d87af13bb 0xbf44ab4bad85fa 0x2eb43f14baf85fe) (w 0x112c5cf87ef16ca 0x2ece2f788009763 0x255c361848511e9 0xbfc17e8bb30ff2))) (q (q (w 0x2e7c3f7844b1762 0x1ff2225cb650fc6 0x293a361c44b16ae 0x163c59b4b6587f6) (w 0x2ec607388f6973f 0x33c08c4bb587f6 0x16ec39088a50826 0x1a45da87df176f)) (q (w 0x2d9c0aa81570e92 0x1ff417d82ff0bf2 0x17e63f18107094a 0x2d9e17d82ff176d) (w 0xc0417f827b16b1 0x1c36185f896b3 0xf4c1ac45f98896 0x2ed440046c38652))))) (q (q (q (q (w 0x46c03782bc976f 0x1c16f813116ce 0x1c844528413019e 0xbec22587fd0b76) (w 0x252c59f4b6785fe 0x252e2ee85990b92 0x2d9c4a585a30bb9 0x1c7c43f8007020e)) (q (w 0x1c844528a7308ae 0x200422587fd0b76 0x17e62fc8bb70fbe 0x106a4a5cb570fc5) (w 0x252a539c453089a 0x17e622587fd0bf2 0x109a4a5c49914c5 0x16ec38f886d1456))) (q (q (w 0x59c23982ff05fa 0x112c3fe85f90fce 0x1a411a80b49457 0x80c048809f07ce) (w 0x5141ce82210032 0x343fa87870bae 0x4a4095816708e6 0x2d9e12e82ee846b)) (q (w 0x2a342ef8159059e 0x18b411a87e708e6 0x18a432080d504f6 0x2bc43b3845d0d9e) (w 0x1c7c0678691114a 0x22e43fc872b0e42 0x1451585f30b76 0xd941ae82fb0012)))) (q (q (q (w 0x10242fc87e7000e 0x462002c44b0ffa 0x1d9c081800980e2 0x59c00287df01ce) (w 0x162fc87e7000e 0xbd211ac53916bd 0xd763f9878514d2 0x8d21b2c1310bb9)) (q (w 0xb1c16685df0a42 0x1244097801908e6 0x543fa84510926 0x143f181071176) (w 0x1f9c22587fd000e 0x124c53140058bf2 0x160028800800f 0x8d62dd8a0116f1))) (q (q (w 0x130a163c4511261 0xc641a842cd87b6 0x132c2f988008897 0xc7421045f987ca) (w 0x2ddc2fc462981da 0x19060b384ca8bf3 0x36c14384030199 0xffc20d48b98202)) (q (w 0x24c600c8b6e9177 0x1d9a500c52d1579 0x1fd44984a2b892a 0x14fe110853e9263) (w 0x1d9a534c45f08a9 0xffc5bf4767891e 0x2d7e26984e6957b 0x24925b7c4950985)))))) (q (q (q (q (q (w 0x2e1408c4b79891a 0xbec17f88b6970b 0x2d4c20948b78fbe 0x2bc422b85f896a7) (w 0x17e62dd8721114a 0x2e16048802f1709 0x1f8c24684911261 0xf9c261847d084e)) (q (w 0x2ede17f82fd170a 0x2edc0448b670e91 0x4f409f821d059e 0x21b4578845702ce) (w 0x1c8438f8691114a 0x22dc00285bb0e56 0x2eda2fcc5f90ff2 0x4fc09e82e10732))) (q (q (w 0x11b400280e70842 0x17e42dd871f10da 0xd5a2fccb771002 0x168c2ec47498106) (w 0x22de1c783930832 0x128a578c1670985 0x2e8432044a382c6 0x57c261464188e2)) (q (w 0x19043fe4b6788e2 0x28ac49846418bf2 0x2ddc2644a2b8ece 0x1ff45d086411456) (w 0x118422a46418bf2 0x2dde2f885c09457 0x1d9e1d887671261 0x17e62fc8ba30ff9)))) (q (q (q (w 0x24c422a845f1001 0x1664320800507a2 0x19043b385f90b3a 0x1fba22ac64107b6) (w 0x1ebc2e085af09fe 0x9642b845f9924e 0x16bc5cb87ee8c83 0x1f9c2b285fb090a)) (q (w 0x1fba2fcc5f908aa 0xaec3d784ff15ee 0x1f9c17f82fd0b8a 0x2b122fcc5f908aa) (w 0x100c45647678d02 0x16c45cc8ad8958b 0x1b9c5be4af78676 0x1fac07b847d10ee))) (q (q (w 0x169c26988ad0866 0x272c3d787c715ee 0x16c43fa833b1362 0x1eba5cbc5f90fc6) (w 0x2e5c3f784ff170e 0x46a27fc5f90fc6 0x226c2f545f981ca 0x2e5e2698af69137)) (q (w 0x13fc3fc8bb30b81 0x20c3974b998b62 0x2eb42d787ee8e5f 0x1f8c22a87e70b82) (w 0x13fc3fc85ef1732 0x39c47244ff9002 0xf8c04480b69733 0x2e8616f88da87c7))))) (q (q (q (q (w 0x1a44340887f06b9 0x16ec39587210e3e 0x16241d985829747 0x1fcc3c28a7c975b) (w 0x1fce23c84188f0b 0xcd41e9831d069d 0x2ece0bd84ea94fb 0x1f9a5dbc55b0b05)) (q (w 0x13fc3fe845516ae 0x2ee619b835696af 0x10d403883b106a1 0x40417c4bbb820e) (w 0xcf417c4bbd820e 0x145de8439019a 0x2efe23c8800819b 0xbe25a0cb410231))) (q (q (w 0x22d43ef4bc180e2 0xbec17f8457177e 0x141245ac4ff0ffa 0x8143c24bbf837a) (w 0x20c5c98b408f0b 0x2ed43ef8413019e 0x22944338b7d0f5e 0xbec17f85b90e42)) (q (w 0x1ff45ab87e31002 0x5545d14b4189fe 0x1416f80e5027e 0x2d043e38801116a) (w 0x2d063f584ff0ffa 0xb7c09f815506b9 0x299c3ef8413019e 0x1417d82ff0516)))) (q (q (q (w 0x20045ab87e3116a 0x229439586810d22 0x16ec38f887f0e42 0x1e121aec4ff0ffa) (w 0x55c17782250392 0xb3c1488a8d12ea 0x2d6431685df0b9a 0x18641ae87c704f6)) (q (w 0x1cac38f86910d02 0x1ff422a87e70b76 0x1fe429688b509fe 0x22121aec8011682) (w 0x214066462d863a 0x14e42cd85a9170a 0x5ec09e84eb09ce 0xb3c17082911726))) (q (q (w 0x1cac30c827b000a 0x104c067871f10da 0xbec2dd8721114a 0x13fc3fe862d0fbe) (w 0x2d5c3f18b411002 0x1772066c2ff116a 0x17242b280cd0bfa 0x1ff422a835d16b2)) (q (w 0x33645a880109fe 0xb7c0728b93027d 0x200400280cd0f8e 0x22b45c64005916a) (w 0xbf40028321177a 0x13fc3fe835d0602 0x165ab87e31682 0x24c40388add0869))))))))) (q (q (q (q (q (q (q (q (w 0xc645de82f9154a 0x2d043fa87870642 0x1f8c00284010806 0x1ec5e040cd96ae) (w 0x14e4498833506aa 0x100c20080cd09c6 0x1f8c5a080050b4e 0x10da002c80116ae)) (q (w 0x2e0427140cd8802 0xf941ac42ff89ce 0x115606e8abc86bb 0x15ca27fc1670235) (w 0x127a3c2c5df0a42 0x115c2ef47df86de 0x65406d82a48ff3 0x24c6041811e916b))) (q (q (w 0x67a397c72f0239 0xe5c1944a8d8432 0x1aba55ec34f15be 0x203c00c8013003a) (w 0x10dc1a28ae895bb 0x1aba574c5b3086a 0xa825a0c0d901c6 0x1ada5abc195050a)) (q (w 0x16cc54e4b59865a 0x2df601f819e953b 0x2e0627284e3042e 0x14b446d85d90b42) (w 0xf545124b858bde 0x80c4bb8ab2944b 0x344069860e9567 0x117c2008b78971b)))) (q (q (q (w 0xf441ed801896f3 0xb1616282029727 0x2b2e42680131595 0x45a38ec71d0525) (w 0x11a44584ba380fe 0x3ec52b818c9163 0x198c32f860b0c8a 0xac4026842a8c8b)) (q (w 0x1cac38f868110da 0xe8c1994bbd81f6 0x2f0e24289369783 0x19fc340897d0e7e) (w 0x12144314bc58562 0x2f1e158867f12fa 0xbd403181550231 0x21bc32b8687039e))) (q (q (w 0x1df412c82ad0cfa 0x5ac0b7816d0576 0x46c0ad875e9793 0x17bc3d080cf1792) (w 0x1a1c1774bc98f52 0x5bc0b68bc49797 0x1e4c2f887a8978b 0x3dc082878f178a)) (q (w 0x2c23afcbc90ebe 0x1372058c0b50272 0x1a5c38141398a42 0x2f2659a82ac978b) (w 0x28e25e6c16f02da 0x17c42e34a3984b2 0x26464c88428979f 0xae42e34bd1890a))))) (q (q (q (q (w 0x1e3e2b1878e97a7 0x1e920cdc19b1349 0x2f565e98bcd979a 0xadc3d08a390ef9) (w 0x1c7c2df87a50bde 0x2f5433e886f0cae 0x1df62698a92856f 0x5bc0b682b70559)) (q (w 0x1e942f787a0856f 0x1c7c27c85bf0a8a 0xab433e886f0dea 0x1e860b8816f02da) (w 0x1e843cc89fb1799 0x13e215bcbd5056e 0x19ec2f347999452 0x1ea23d2c2ad0f43))) (q (q (w 0xad446e42b7856e 0x28a61c9835891bb 0x234a4d5c4571355 0xb3c48a4a3982ce) (w 0xe74110853c922b 0x2f5604181169527 0xe64194852d0bbd 0x103c22b81450072)) (q (w 0x29825ebc4090616 0x19e44ba4a6188b6 0x5bc0b685c90d56 0x5c615b878102e2) (w 0xc2c19583c1069d 0x103c30a848513ae 0x177423984570f26 0x1b6c39f8291059e)))) (q (q (q (w 0x19fc34088fd114a 0x5bc0b689750cf2 0xadc3c0817102d6 0x19420b8c7a907e2) (w 0x1d7c14a47939316 0xadc3c0816b02de 0x1d7c4c5866a8ebf 0x1d7e15b878102da)) (q (w 0x17720b8cbcd02e2 0xa444c5c2cf08f2 0x1664156867911fa 0x1e040b5816f02da) (w 0x1ea40b8878b056e 0x27620b5c75f0b82 0x20c08c416d84c2 0x5ae0b58bcc82df))) (q (q (w 0x1aaa0b8c3b10995 0xe042b942b78b96 0x240c20847818716 0x1d7c0b5878e8f17) (w 0x404562416b979a 0x1e3e59a89748ebf 0x1ea629983e10b11 0x13424ebc47911c9)) (q (w 0xc0434f44d18602 0xc0618086a68d3f 0xb2a29fc39d0a7d 0x16bc59242cb87f6) (w 0xe461c888b68d4f 0x170a45bc5af1675 0xad445a45c38bde 0x1bf628886fc916b)))))) (q (q (q (q (q (w 0x9d613a81f304ed 0x9de24e83730941 0x1276283859b0a15 0x1ba2250c2871169) (w 0xf456b45078702 0x2043ad450b86aa 0x1cc3ff46e98f86 0x60c45940738f86)) (q (w 0x116422d8368916b 0x25ee267897a958b 0x23aa592c4731741 0x2cd623c80f310f6) (w 0x1784549ca930289 0x6b434089749677 0x2a1c46881d09743 0x2e430548d1835a))) (q (q (w 0x137c158802b150a 0x23f4433886f052a 0x1413d86530ca2 0x5ac0d68183099e) (w 0xe1c2b386b0950f 0x2e8437684df09ba 0x182437d8a8703a2 0x234426781ad0cc6)) (q (w 0x2754289818304f6 0xfe42cb46b182d6 0xe1c53c43f98b9e 0x17fc1f9831291a3) (w 0x23442e783f90b2e 0xe1c2b382090d62 0x2e8437684df09ba 0x7444ea8ab5000a)))) (q (q (q (w 0x6b427d81d3008e 0xa52189c16b099e 0x5ac34a43f38316 0x1044481829687f3) (w 0x17642ed8457059e 0x174423388ea8acf 0x1a562f785c08b2f 0x1702468c5ef0b8d)) (q (w 0x4cc26f48eb8b32 0xb041564133852a 0x240e4b984f88583 0x20e454d4973844e) (w 0x2a6e15a8afe950f 0x12de2db8af9096d 0x2ad607c82830561 0x5ac2ff862701a9))) (q (q (w 0x2be615a8bd481ab 0x2c520c7c205031d 0x36c08d4aff81d2 0x3fc3724b158202) (w 0x5c42624bcd8206 0x3e407d80d482e3 0x2f6e23985de97b3 0x2f76112822b0ae1)) (q (w 0xbba5efc8670e25 0xb12566c27b159a 0x4f409f823d043a 0x3f210ec151119e) (w 0x8f615782ad0092 0xb1602d805f0869 0x13741c385250c61 0x27825f0c16b09be))))) (q (q (q (q (w 0x17924f0c5b30676 0x179a5f1c5cb0912 0x1a8c1994be5973e 0x2fa634882ee97cf) (w 0x2fae25a83810961 0x27925f6c5b10d29 0x5ac39649e582d6 0x6be0b581ae8e5b)) (q (w 0x2a2ffc16b0bfd 0x5ac301400b82d6 0x183e0b5860e8c07 0x182a302c16b0c09) (w 0x5ac331460b82d6 0x19960b586648cc7 0x182232fc16b0cbd 0x5ac312460982d6))) (q (q (w 0x7c60b581f08c4b 0x2aba3fbc16b0fed 0x5ac3184aaf82d6 0x2aa60b58aa88c63) (w 0x2c8216ac16b05a9 0x5ac38e4b2182d6 0x2e360b58b8c8e3b 0x20420b5c16b0c89)) (q (w 0x1ffa322c8150bde 0x6d25f7c0d901c6 0x18c25f8c60b0c9a 0x196e32d825384a6) (w 0x1e625f9c08303d9 0x18725fac4cf0a8a 0x182c3234bf78bfe 0x122c2f54bf9831a)))) (q (q (q (w 0x29162428a4497f7 0x1b925fec4850bd5 0x20b400e80130032 0x14cc1ee858097ff) (w 0x300e30783689803 0xc3405c804b0746 0x109c43184af0056 0x185c36d8411081e)) (q (w 0x1cdc39c873d114a 0x25d2602c48507e2 0x1e860d885510f42 0x9ec603c1830529) (w 0x88410f81449813 0xa4c0148bf8843f 0xa3c27042218522 0x302e05c80d497f3))) (q (q (w 0x11fe241847f0d51 0x1652113c2270aa9 0x1cac3908619114a 0x146428f85da8b2b) (w 0x45c06788d4981b 0xabc4ba80f70396 0xcca607c06304f6 0x2ce2608c6a90d2e)) (q (w 0x36408d4c1381ee 0x47c05f8120982b 0x30660d68974982f 0xa9260dc0fb1805) (w 0x4143ba4c1d81ca 0x19444378c18983f 0x60c0d681d11843 0x309607689c49847))))))) (q (q (q (q (q (q (w 0x2f9a613c32b0939 0x16cc4714be78c1e 0x30a642f885491c7 0x2df62728b7d09c5) (w 0x30ae28e851903f2 0x27aa616c0f90851 0x17cc42a49eb80b6 0x146c28c83eb0b02)) (q (w 0x7fc0fc826f04e2 0x17402c82c887d7 0x15c4ae8774985f 0xb940de849b00b6) (w 0x146c281849d0b66 0x14741bc83750402 0x7fc0fc826f07d6 0x7fc0ae8c2e80af))) (q (q (w 0xf4060830492bb 0x121443c842c985f 0x5446178568885b 0x1fc1ac842d01ee) (w 0x1dd44ae83e902c2 0xdd43cf84230936 0x9c41f5882d06f2 0x15c19581f904de)) (q (w 0xfae0ff820105ca 0x207c2d98345177d 0x14740ff851b07d6 0x364182405780ae) (w 0xfae0b2811901c6 0x207a5dfc24505dd 0x147428d848516e2 0x3dc1f54c2f905a)))) (q (q (q (w 0xcac4ae881f085a 0x1e7c282849d0b66 0x55c3ab807d0eea 0x146c3538851117e) (w 0x15c41682450a3a 0x1c7c34089a0885b 0x25762dd879f8e56 0x2144617842d034a)) (q (w 0x1474416851b0d4e 0xb3c5ed8854885b 0x91428c851f05de 0x10b42dd872b0d22) (w 0x30be58488549343 0x21442d7850503b6 0x15c28e851b1342 0x21fc473442d885a))) (q (q (w 0x21442dd871f10da 0x146c24e48e78b5e 0x16bc4ae88509343 0x146c4d081a50a06) (w 0x2686216847d0a3a 0x126c4ae8c2f10a1 0x140423e837906ea 0xcec21681a503b6)) (q (w 0x141202bc0571342 0xcec40f805711ce 0x10b423e89a10656 0x2a6a02bc51d0a36) (w 0xb3c614442d859e 0x177a280c5190a3e 0x203c1f884e31356 0x147c167850110aa))))) (q (q (q (q (w 0x25a2473c51d0a32 0x239c4d0c4e502f6 0x1cac30c851d0a32 0x239e2dd8721114a) (w 0x268628e85191341 0x26ae08381010d09 0x115c20b80cf023a 0x77c0f081970616)) (q (w 0x203c27284e30bbe 0x2684167850110aa 0x146428f88e7103e 0x229439586190a3a) (w 0x2f820efc5bb0e42 0x21342a38549088e 0xf042bf84f7095e 0x20c1aa83590656))) (q (q (w 0xa34147840b0d56 0x133c43387f50a1e 0x203c16880571086 0x177c22b85db0a02) (w 0x146442a8bdb105a 0x786185851f059e 0xf042bf85731099 0x20c1ac440b848a)) (q (w 0x165426c840b0a8f 0x2474390830b03c2 0x1c4439486db0e3e 0x140440785bb0e4e) (w 0x21542ef84570bb6 0x78628f82cf0a32 0x78426f828f082d 0x146428f85df08ae)))) (q (q (q (w 0x16ec3908867114a 0x15c4218839099e 0x14044078855059e 0x1a4412282ef03be) (w 0x1caa0efc5bb0e56 0x9140f0c5b717d2 0x136621282b28817 0xad408b829903d1)) (q (w 0x22fc157815501ee 0x9e43958681048a 0x1f5c20585b7085a 0x1bc342429983be) (w 0xa1c14c81e30062 0x1f5c20582cf085a 0x83c26e403183be 0x41408b41df8416))) (q (q (w 0x19920f1c2b501ca 0x2b14105c2d105a6 0xa6644982ee841f 0x48460b803b0d09) (w 0x7a43ba81611636 0x7e42f7827300fa 0x214415d85c703fe 0xd5a018c8550062)) (q (w 0x10b6195840b80fe 0x16c4416881f0c2a 0x171c2e285f50afe 0x308c3eb85958572) (w 0x9c413782451072 0x210c0d681ff03f2 0x30aa30ac7bf00ae 0x210c0d686150b2a)))))) (q (q (q (q (q (w 0x9c413787bf00ae 0x165601881ff03f2 0xab230ac3e90b01 0x1cac34081ad1506) (w 0x1efc449c71f123a 0x10b401880571086 0x9c413783e90b72 0x214401881ff03f2)) (q (w 0x2fdc03240318b2a 0xcbc07d89e683f3 0x10b644985b884df 0x742150c59f0541) (w 0x1a0426c4595835e 0x6b439588930f3e 0x702473c5bf09b3 0x13920e0c05303ba))) (q (q (w 0xc428e851903b2 0xc40ff81be83bb 0x199438449a180ae 0x11041c58a7893cf) (w 0x136c25b84b5041a 0xd5c18583c109be 0x7043fa815706aa 0x1c8443384cf03fe)) (q (w 0xcac2a787290db6 0x213413687571446 0x1c7c48e8a190a8a 0x20e401881a50b7e) (w 0x268402b884303ba 0x834460882c841b 0x288c2a2832b109a 0x16fc38f891d1432)))) (q (q (q (w 0x6944d081dd1072 0x210c0ff80310382 0x17c0e241c180ae 0xa942cf85c483bb) (w 0x76c0e0885101ca 0x231a0e0c03103b2 0x1f5c13d8031034a 0x5544f541c18382)) (q (w 0x7fc0e281c1132a 0x6fc01881db00ae 0xc602b803103fe 0x15e4c086ef1431) (w 0x11cc42186a71059 0xae43df87d71832 0x6fe28e851b0576 0x1efc43782591795))) (q (q (w 0x176416782bb037e 0x213428f8855181a 0x146428d80310b06 0x16745d841bf8b8e) (w 0x1c434241c18b8a 0x46c08f89f90182 0x3dc3ba815b02a2 0x17ac39c861710c6)) (q (w 0x8040ff880f05ca 0x146c35388430a8a 0x126c2f7884d0a3a 0x207c242837906ea) (w 0x6fc2f8882d146e 0x308c41c41d98382 0x1efc61587d704b2 0x21340ec82bb0572))))) (q (q (q (q (w 0x20b435388430bde 0x147428d81bf0be2 0x5ec14b41bf90aa 0x83603e875683b3) (w 0x136e29285230c61 0x2ba22c1c95b13b5 0x1bbe0b1810513f2 0x75a41cc1830521)) (q (w 0xec0cf48c1929e 0x121c2a785e4918f 0x61418884de929f 0x256e245836889bf) (w 0x15ca2c3c3e50b0d 0x2f6a4cac5230a0e 0x268628c851f05be 0x15c23bec5b30ef9))) (q (q (w 0x130a4f5c3a50a96 0x26843eb4a1987ce 0x197c0d586049447 0x2a0e12c82ee94f3) (w 0x15aa511c2d31445 0x1b3422e4b1b8412 0x2fa61c286618cc2 0x19225fbc24d0c61)) (q (w 0x1dd2606c1b50c4a 0x27c44394c2982be 0x30ae43b8a1a93e3 0x18124d0c9a110a9) (w 0x7440ea80fb004a 0x89c11582b3156a 0x1aa432e87010aaa 0x196434087f50a1e)))) (q (q (q (w 0x45c03780a2985f 0xad41ba81ff11ba 0x28e0ff82c901ca 0x146c2c3c5f30b0d) (w 0x237642a80310a32 0x462618c0d91369 0xbbc067825d041a 0xabc07b86910f1a)) (q (w 0x21442dc872b0d02 0x2f6a106c27b037e 0x146428f820d059e 0x21346148855041b) (w 0x20b44d087d711ba 0x6040c188709867 0xbbc0eb8a2305a2 0x1efc15e8259181e))) (q (q (w 0xabc07d80f91866 0x23744268c2904f6 0x1a0434887f50a1e 0x16e439586190cb2) (w 0x214441689a10fae 0x213246ec855037e 0x8343eb45878b0e 0x210a106cc291342)) (q (w 0x1efc60c884d91c6 0x69428e851b041a 0x16e4395868112ea 0x26843eb81bf10a2) (w 0x215446e881f0b0e 0x20b401885190a36 0x161e01a8420841b 0x176a416c5b31385)))))))) (q (q (q (q (q (q (q (w 0x147c1778855059e 0x17f439586910a32 0x8342df84a504b2 0x23762b281bf10a2) (w 0x8404a81270d09 0x180c16481510eae 0x2fac380815502ae 0x255c1d58c2f0aaa)) (q (w 0x21942f588e9034e 0x3ec07c87750f3e 0xb9426c887701ee 0x126c3fa820103fe) (w 0x108c1bc8375094a 0x21fc436872b090a 0x16fc39486db0e3e 0x23740df8851041a))) (q (q (w 0x94c3ab41ff8f7e 0x5841d58beb117e 0x28c115895702aa 0x1e7c43285eb11d2) (w 0x2a3c43b80f70eea 0x129424d87f50a1e 0x1214211837906ea 0x1b6c38f887f10da)) (q (w 0x214410685bf0e52 0x2be2051c1ff037e 0x162c27c420181ca 0xdd62a289db04a7) (w 0x180c16981870521 0x13d40da86490c4a 0x21942f589570456 0x21dc4ba80f901f6)))) (q (q (q (w 0x21b43fa850f04f6 0x834242887f151e 0x186434081ff038e 0x21442df871f0e56) (w 0x28e05187d7037e 0x250a0c3c1b304dd 0x3943ba8757020a 0x834391815502ae)) (q (w 0x6fc42880a3103e 0x25d40e4829083ff 0x1a44340861905de 0x9ec2dc872b0393) (w 0x6fc42881ff0fae 0x8f4005862e83ff 0x12405c80290017 0x1e3459c89750522))) (q (q (w 0x1f40f187d704f6 0x1a0430c87750eae 0x1c8c395815502ae 0x207c10687f50b7e) (w 0x78e0df88510146 0x1efa137c0e70ad1 0x182a0f1c1ff03c6 0x6b442641ff8356)) (q (w 0xde628e851b034a 0xbd4103824705a9 0x1d5a287c7bf0a1e 0x8340aa81571286) (w 0xde4160850f0a37 0x1cac34086910f7e 0x28c40f87d701ca 0x28c40f8c1f03c6))))) (q (q (q (q (w 0xb060df88510b7e 0xaa40c989ab1705 0xb3c051881f01ca 0x1f5c16082b503c6) (w 0x147c1f78a5c8583 0x3064421450f8a32 0x203c067850f115a 0x1fe4258450f8f7e)) (q (w 0xb3c28c851f0a36 0x16fc39486db10aa 0x6fc428820d03c6 0xb3c051881f0a1e) (w 0x2294395868110aa 0x78c28085bf0e42 0x307c0df88510582 0x79a0f1c0a3103e))) (q (q (w 0x25d445981a502f6 0x1bc0df88510062 0x33c07180d90d0a 0x21442df872b0d02) (w 0x56c3ba4031837e 0xb0401880830232 0xb0460981e30063 0x210a0f1c1bf10a2)) (q (w 0xcac19d859309f6 0x207c1bc8435055a 0x24740f1847d0146 0x16fc39586810e3e) (w 0x25e20dfc1bf10a2 0x6fc3df41e382ae 0x28c40f8c1f0062 0x28e06986048063)))) (q (q (q (w 0x199c0dfc17f0cc5 0x109c0258c0a841b 0x1c7c43683f11406 0x103a160c0050b7a) (w 0x109a1bcc30d1522 0x89c55045019782 0x197a28cc48b0a1f 0x1462287c7030a1e)) (q (w 0x12da28ccaa904b2 0xc3420745078a0e 0x2ad42898c028a37 0x2f9a28ec1ad13aa) (w 0x1340e9451f800a 0x1a162f98b248c5f 0x2f9a381c2fb07f1 0x1a0426c82b30356))) (q (q (w 0x10ac1d482350e56 0xfc42de871f10da 0x74c0c781d4846b 0x1d5e1c283f8831f) (w 0x256a3bac02707f1 0x21fc54547bf8912 0x62414b47d78e3e 0x110c44f47f585a6)) (q (w 0x2fea407c5bd0e3e 0x183c1b4881f8756 0x12c43f800501f2 0xc441f8886d084e) (w 0x21362f988d29087 0x16f438f83851085 0x104c208880f1406 0xfc42de8721114a)))))) (q (q (q (q (q (w 0x210e1f2834e901f 0x36c428c0710d95 0x2ec28e8be690ab 0xd8c1b385150e2e) (w 0x14188880f0a2e 0xe1448e872b0d02 0x1c8445284110826 0x1c7c43684270096)) (q (w 0x2ee50183f10b7a 0x12721b1c52d0b11 0x1a842684367926a 0xd8422183330e2e) (w 0x6b44b383f88887 0x207c608451d8eea 0xb40e982ab0886 0x14743ba887f07f2))) (q (q (w 0x19641c2804b01f2 0x1c7c43684270e56 0x1450183f10b7a 0x1c8445284110826) (w 0x2ee05d83f10b7a 0x2ee05d87d70b79 0x2b12161c2c30e2d 0x8c54c44438c1e)) (q (w 0x8c01481d68a3b 0x93c4f382268eeb 0x8ac160877504b2 0x13642f5879f0756) (w 0x21b4213872b0cb2 0x21fc5478a8b07e2 0x2ee05d85bd0e3e 0x89e28b85150e2d)))) (q (q (q (w 0xb060b181690e81 0xe8e1d183ab0ad5 0xa5a124c2490cbd 0xbba3ebc17d05a6) (w 0x197c554880f85a6 0xda240fc6050c16 0x17ac2f483ab0b96 0x23540c183f8913f)) (q (w 0x12c395861901f2 0x280c38f886d084e 0xfc42088413070a 0x142de8721114a) (w 0x238e0c088d491bb 0x16f4395861911ba 0x25d40d3881e91bb 0x1a043488005151e))) (q (q (w 0x21b4213804b0e56 0x21fc5458a0307e2 0x34406985bd0e3e 0x2ee05d88dd0176) (w 0x17aa40fc0051815 0x5f443848dd8a9a 0x182438c18304f6 0x1a6418a4935812a)) (q (w 0x1a661c2845d0d9a 0x922268c4d10e2d 0x11cc413424984a2 0x1b3629684ea84a3) (w 0x165616982d10b29 0x92411281f903a5 0x74400286050cbe 0x1c5a4adc005035e))))) (q (q (q (q (w 0x197a2e7c65f0b9e 0x104a4b3c1d1034e 0x1dea3abc4110eae 0x34c471497988e6) (w 0xb44554896691c7 0x259e13d829105a6 0x236c16781d91465 0x11cc41541d98a5a)) (q (w 0x26ae2398a389343 0x74a023c0470c5d 0x11c21580490086 0xbc412b8158808f) (w 0x1982317c28f05de 0xdc54647818f02 0x27ac22087809387 0xe1e1c386fc8f03))) (q (q (w 0x104c22284850d31 0x238c39088a50822 0xfc42de872b0c32 0x1a44317896693cf) (w 0x182c38f82270cb2 0x3442ff86390c0a 0xfc413d8bbd13ce 0x1cac30c88e3000a)) (q (w 0x2ec24280bb0b7a 0xf3c220845c8c5f 0x103c18687be8883 0xfc413d82270882) (w 0x145c686cf0306 0x11fc562851a8883 0x2e3430284410906 0x18bc0c188d501a2)))) (q (q (q (w 0x9ec4718227177a 0x1c7c05d800507e2 0x219c452872b0c32 0x25d2220c5bd0e42) (w 0x121405d445d834e 0x1f3c2f987d888ff 0x178c2a284d08907 0xc5434d864689a3)) (q (w 0x10ac0218049031e 0x44b580010752 0x10e002896a8003 0x28f20c7c5a109c5) (w 0x14640eb451b81f2 0x1c1c307802d004e 0x122c000866706d2 0x1a0426c851b14ee))) (q (q (w 0x21fc436872b0cb2 0x104c1c284450e3e 0x1c8445283f10822 0x352000c0050b7a) (w 0x111600282590eea 0x8d228cc53b033d 0x16f439586810a36 0x1dd41278624846b)) (q (w 0x11142aa80d50e02 0xa040d581a70a26 0x1415782b317ca 0x18f40ac82f08bc7) (w 0x1c5c2e681f105aa 0xaac113850f0d3e 0x74c123824f04ae 0x2f6401180290eea))))))) (q (q (q (q (q (q (w 0x13642f180fb088a 0x141f8848b0a36 0x1cac32c86810d22 0x42de871f10fe) (w 0x80a000c0bb0882 0xc410a41f18062 0x85601889768407 0x4a155c03112c5)) (q (w 0xc400c40138062 0x76018801c8033 0x2a92222c03114bd 0xc457b450f8062) (w 0x18e60188b968c5f 0x2aca31ec0311725 0xc410e46478062 0x87635083328063))) (q (q (w 0x7e40e68a7f0491 0x3520e6c0050c0a 0xa0416140d5800a 0xb0e07f86ca8493) (w 0x1c1234dcb1f0236 0x9642b9469f8026 0x2ec24280008d43 0x1b3e00e86ca8003)) (q (w 0xf6c1e8863d0026 0x6fe30581be8e03 0x4c00e80190dc5 0xc3460d82348e0f) (w 0x122400080050622 0x1a0428d80bb0916 0xf3a11ac5bd0e56 0x178c3308bd90052)))) (q (q (q (w 0x146c11a840f0826 0x11fc244848b09b2 0x1964452886710fe 0x1cac390871f0d02) (w 0x110405d83f10b7a 0x29da000c001000a 0x2ee2de871f10fe 0x9ec5de40018002)) (q (w 0x1a7a1e7cb8d046b 0x46a220c01d0032 0x74352447f81ee 0xfc41e745bd8026) (w 0x4c00c86ce879f 0x88410282ee8bc7 0xb4c331469f8522 0x59c4e246cf85a2))) (q (q (w 0x21c044853c8f7f 0xd4a471c1450bbe 0x1d024b1c3d5066e 0x2b24b3c15b02ca) (w 0x5140a3821504c2 0x1b92056c085027a 0x7c20a3c0d901c6 0x7c2134c26304d2)) (q (w 0x51409f80870252 0x56c1004977842a 0x51413082148403 0x27161ef8089016e) (w 0xd4a018c1270061 0x49c38249e78726 0x28e601687569447 0x28f616981890521))))) (q (q (q (q (w 0x88611082d10cc5 0x16f2054c0a902b1 0x5ec09c45bd8032 0xc607f80308273) (w 0x1e0252ec22b0369 0xc3c2aa840f04aa 0x197430186250e12 0x1340da86490c9e)) (q (w 0xacc27a822b0502 0xfc42158be5055e 0x21b439088a50503 0x1c9c388871f10fe) (w 0x122c24484850f5e 0x16dc39586810a36 0x11cc018430f8002 0x46403d86a502c6))) (q (q (w 0x1f140b1877f0012 0x1d8c24287b708fa 0xc3c07b80e50002 0x6d410e864c861f) (w 0x1e7c1d584f50456 0x12c43f80010bd6 0x1c7c43683f1084e 0xc3c10eca030b6e)) (q (w 0x22940008280861f 0x1c7c43f886d0e42 0x122424287270e22 0x1a0428d80050916) (w 0xc2140c5b70e56 0x244457c40318036 0xa04187848501ee 0x133c1bc430f81ca)))) (q (q (q (w 0x19821bcc867114a 0x193e19689db0b96 0x68a187c30f0439 0x1c2652c80b70432) (w 0x33c48b8be90825 0x1f3c07b816302de 0x1214244848b0502 0x1f1c3d6821d0eca)) (q (w 0x16dc39088a5061e 0x131a140c00107e2 0x2fa2187c5f307ae 0x121417d848b0912) (w 0x245e2a6856c87af 0x22fa501c425055d 0x2a653d82290152 0x297e34f82d30441))) (q (q (w 0x19c05481b506f2 0xe3431d861d0c92 0x17fc301860b0702 0x104c06986610c0a) (w 0x22943118691000a 0x25d438f887f0e42 0x16dc39586190d02 0x122c24483d704f6)) (q (w 0x1a04501842b01f2 0x413d82350e56 0xa042db871f10da 0x24440b7438187e2) (w 0x17aa1c6c4a5019e 0x227a1ebc97514ba 0xe1414a802d0c1e 0xe0624283809407)))))) (q (q (q (q (q (w 0x1413d8a030825 0xe061c0821c9407 0x1413d80a914bd 0x19c186838906fe) (w 0x1214244848b06d2 0x188c30c86910002 0x1cac340871f10fe 0x18ec30583cf081e)) (q (w 0x34c2ff861d0c0a 0x10440688005046a 0x1c8445283f10702 0x2ec10e82810b6e) (w 0x19e07287be8003 0x1412054c9fd0fb1 0x1b642b840bb93c6 0x8d62f88a04843b))) (q (q (w 0xa0607f81030ffd 0x7aa1c0c4610e61 0x19820dbc263036e 0x12541874389861a) (w 0x4b60968b04861f 0xb7c10088610501 0x21e443142018002 0x80442d43cf890a)) (q (w 0x43bc42018002 0xb7c4ff42018402 0x188e2f98b0e8c3b 0x54a31dc53b03e1) (w 0x26940f846618462 0x1efe19f850a8db3 0xb7c5ab8a110db1 0x1b660f481ed045e)))) (q (q (q (w 0x183a4fec1950106 0x61e42e8369030e 0x27fe03c806f0d95 0x1b0a502c32906b1) (w 0x7ac02f834706d6 0xaac0c9826315ae 0x39454d82a50bf6 0x19e041891300ce)) (q (w 0xa9411781dd0a15 0x167c0418bf303d2 0x28120eec9b10b5e 0x98e56b836b075e) (w 0x16bc2e3820300cd 0x26c4041859b0b3e 0x19e10084230812 0xe4c26584a30981))) (q (q (w 0x1e242ec836b06de 0xaae34887148407 0x179c251c5430a09 0x39416f866e8d87) (w 0x28162eb84e48cdf 0x1b660ca89130db1 0xd1c02e80e50e5d 0x7740c98ad704c6)) (q (w 0x20c4fd859f0db2 0x108c20480671362 0x19e415740678402 0x8065838aa083bb) (w 0x1b6643f88d9055d 0x18f426148d98d02 0x297611181f09227 0xaa4142819103e1))))) (q (q (q (q (w 0x6c427c4a5f8546 0x11c400e45498a92 0x24242074a7f88c2 0x2a4603387dc9213) (w 0x403387db179e 0x3dc476811e9533 0x23d439c861710c6 0x27ec46887d30fb2)) (q (w 0x43ed84850106 0x19c54c87cf1522 0x1d6c3748b9480cf 0x127442346e9838e) (w 0x150c613884691db 0x2a662398b4e9523 0x71c000889d00cd 0x1bd439e85ec80cf))) (q (q (w 0x153c21386c512fa 0xe0244ec32d0916 0xc64275438188e2 0x11bc2204a9b8a5e) (w 0x62c4834aa588be 0x2bde000885a9567 0x27fa57cc24d122d 0x59c08f84ff01b2)) (q (w 0x1dec08182c293ff 0x59c4a689ff0587 0xd641d78346929b 0x150c24e49ff86aa) (w 0x122c19688a0960b 0x2bdc15d894c9143 0x65c19084ea929b 0x2d5e09387fe964b)))) (q (q (q (w 0x16404f844b0031 0x1cc202cc7ff00e6 0x186434f407387b6 0x244c3ff409f8d22) (w 0x58c07181350256 0x166c27340c18182 0x112e0cb8321026b 0x24c2489c911023d)) (q (w 0x3dc3bd8b9382b6 0xaec4a68833079e 0x71611781c4929b 0x1cfa5cac1ed03d2) (w 0x9142b84b97813e 0x152c3184bbd8782 0x274e06789d297b3 0x12ba5f9c54b17cd))) (q (q (w 0xcac1a945018a02 0x25364a68af69817 0x300e197832d1805 0xf5a582c32b1609) (w 0x116c4f24c0f8c92 0x198c0c48be09837 0x1bd433385cd0a92 0x116c22c88670d56)) (q (w 0x224445086c10d8a 0x9ec24283f110c6 0x61a0c4c545099e 0x185c37983f30b96) (w 0x1ce430c83790d56 0xfc447a873f0e6e 0x3e4267827b090a 0xf342b841878312)))))))))) (q (q (q (q (w 0x104a355c70b0313 0x229414a8757005a 0x13d447646c591fa 0x17ac0d2832b0a86) (w 0x1d6a476c6b71143 0x307e122825d14b2 0xf7c05684670889 0x91412e8c1f0eb6)) (q (w 0x97417a40ad8f4e 0x18d4321444582ae 0xb440c68459024a 0xc07c80bd05a6) (w 0x1b1414982950822 0xfc413d88fd114a 0x49604d80b4817b 0x2fc439d871117b9))) (q (q (w 0x180c324897507ae 0xb3c46480128c6b 0x130c56683d107b6 0x3dc1408473015a) (w 0x58c04180cf071a 0x104c1c48410815b 0xfac0a74389914a 0xcdc0b187a70182)) (q (w 0x1b7442387bf0a16 0xabc07b842502de 0x135c1c486790de2 0x9ec3fe83f10812) (w 0x11f441881630106 0x1a62464c4890916 0xa542098411005a 0xabc33c88fd114a)))) (w 0x34cc27b07e2 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8120885333),(2,67),(3,123709487833223),(4,87970997764231),(5,93694924157379503487762436),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(24,8191345248616664170643),(33,32040223973969267557703684),(35,103374078441400680801665031),(43,33249260523574189116170278),(44,41210713080936355430313082971512307752),(51,92914571714612),(57,9150598490336890830968),(58,1139548161390158005),(59,112713230590085),(79,8782530966338520241272636886368262),(81,119989023840511190087385094),(84,9187491959790665334836),(86,42041865961419789391973408056348680213),(88,7674638250120938897544),(93,74357793383910846921818278),(94,69288037761435769936337488502994403334),(96,74961702850826716983763064),(100,12081062043),(102,1108007568822427798),(106,234198726703366148),(122,118211795656837),(146,62871780364728738858016904),(150,557139212270719283052967755910),(153,30528992813381748808515604),(154,135805055565988),(155,1108003719927685270),(156,1603411770545578082),(163,123155302629472),(167,549707643026093256057979797638),(181,3456759802112935745219127364654724322785640452),(182,62870599741582824055120008),(183,92919471194260),(184,1153045214430617760),(195,18777495630926100830625029351885152276),(196,13577312605487772336145),(198,10773348923201055662084),(199,138004548853956),(205,1139536614974202029),(207,810742502202318980),(208,1026915284316102788),(209,1026919682631049348),(215,2150190453584585897409895756611588),(218,10847144907794660253702),(219,8892159402078049992839),(221,74357793383910848532627591),(222,95668787273862),(223,17614319630945720442027993338986151940),(224,139104932765880),(225,126455112851590),(226,126455716831366),(228,1950091627557437481),(230,767554862699121134815053660164),(236,6247616059698279057990599152410644),(238,27917697046),(239,1603336999258267693),(240,8120664112),(241,175928370339857),(248,102266259734690),(252,2435051291319650533380),(255,14942159959822749024260),(256,4501501003825714520114),(257,633901773896658352168423358678),(261,1842030525804879918),(262,17614319690372888063741565640026431525),(263,2150175606465360032561456914800686),(266,139100905914530),(270,1589832798251384880),(271,1067474069577007252),(272,4505169775593531819311807749270850505491496966),(275,227056332455986),(276,170427658133519),(278,15680227885003563122702),(282,1139548161390158012),(284,1121523314164293729),(286,1396268722372886546),(292,1860040527677202491),(296,1139536064882180192),(297,1612356293946564646),(305,1026937277165666436),(308,1085469776657326242),(311,117108659896465),(314,131953274978448),(315,123160269340830),(320,1116980128896811128),(324,102266662445202),(332,20737130544),(336,1112492474403037348),(341,3023169),(347,1878054926790836274),(352,15100813328),(353,16912670852),(354,122060220457095),(355,1153045214363123867),(356,8191138083033805144206),(357,1121518367436087446),(358,1013431976714674336),(362,3910984495093021786156),(369,1135011022027194523),(371,1564830),(372,756685010942066728),(374,34155880916661280966967316),(377,3579091732649117876256),(379,66524480405536),(380,80273342496835),(383,8449626707038980866180),(384,224307217989731),(385,887298196832829572),(386,896305396087570564),(387,950348591616016516),(388,15436906723),(391,76473450434699699634307231),(393,7261835529744121292993717613133828),(394,1459221259950268420),(404,1026937276964839556),(408,1468220762757849094),(409,1468229558850871302),(419,1035945575865442438),(430,132506252247176),(431,1513271053555212304),(433,9445872508951535943856),(434,9445872513898733904027),(435,1720502064537452638),(436,15053020595190753755202),(438,923326993851793540),(440,932334193106534532),(442,14094924823110016024614),(443,986377388634980484),(444,15385048483766427336781),(445,119860593524899),(448,1117016417478754424),(451,32946918338680238968946732),(452,69288159465799632428290232376822874132),(454,123706400751637),(456,1153060607123661005),(461,1080994217999442092),(465,1657386792527716423),(467,1612345298024800335),(470,108211847827261846859669536),(487,53332153114646),(491,945879892612195597967782379526),(497,8892253978219376681096),(501,7342533806949139546246),(505,11363649242107861958661),(508,30225949706249592599789572),(515,981902380739747986),(517,13960265873),(526,117112082899092),(534,66527366266921),(538,122060220711062),(541,123709488226454),(544,981897982156111924),(545,2150175606465360032561454028734468),(546,175929444540433),(548,126035018123768025208995866),(549,135805055344773),(554,15369674899),(558,170427859460137),(575,101165808386071),(576,14610298741271156064322),(577,9482765963555997745204),(590,130857387475110),(592,125906229469331),(593,1108012517094113391),(603,544988887400448032),(616,1022660578126969299812276125746),(618,131957436039342),(620,207264854761513),(621,2292182188181463838263381710028846),(623,13134536697925339521029),(639,123707407384724),(640,58492969205788484080612352138458841094),(643,1032478566496729694434828591136),(645,1026937276561793160),(647,8043748802220791185540),(652,76473302878739515617616004),(653,20804460563),(654,1333088032240345093),(655,3763487110841554223108),(660,1639371844329504812),(661,1639370194458083372),(664,1085493419445756077),(670,1080994217999302828),(671,138554573168781),(672,1135037413527748780),(675,13960249513),(676,1612350795918622767),(682,13503521126143398363182),(687,131957436235982),(688,131407076188334),(689,17181909207),(691,5192923331761277002917761473871892),(692,87421241950353),(705,36876406926329292692013126),(707,990909025943101573),(714,402911936794586906575333554695848488747012),(715,140754468692149),(734,981897982156013608),(737,9335174030110769250488),(743,8377615646859404097766704512614444),(753,138553096519884),(758,14094924821460748582982),(764,101167217770646),(767,1751936540138848260),(768,1878051627853299732),(769,1769950938648330244),(770,1787965337157812228),(771,3579082729299831734292),(772,1751958533056086060),(773,1823994134176776196),(774,3318039),(775,1842008532686258180),(776,7748447747163028619411),(777,2810165),(778,1153054011731837073),(779,3449175),(780,3547445),(781,27716730918),(782,139100570427556),(783,3318025),(785,9335178533710396661980),(786,1769972931565568044),(788,125908847075509),(790,125908847091925),(791,1121523315976626344),(792,262470492037476332793191841836),(793,3350807),(794,421968912396442693112096915447504554737668),(796,1121523316177952936),(797,9335119980315284979874),(798,123709689569415),(799,3318049),(800,1657386792661942313),(802,1157562007659872340),(803,9335115471767049961634),(805,3252519),(807,519970234150824896761599097225062933651522),(810,1337622421817655328),(811,3481897),(812,3547433),(813,18611342099260499994968268333337944110),(814,14499618272979467206722),(815,1783483730447679532),(816,67101913924231918769062030),(817,1819512527466643500),(818,1842030525603495980),(819,14942340130748496445506),(822,270245118056103968),(823,139104798310581),(826,1612350795918647337),(827,2548009),(829,3137847),(832,3547447),(833,202317723689008),(834,1139543212245655733),(840,3547457),(841,3252549),(842,139104933036273),(843,3252551),(844,247617025397552599248119447572),(845,9297987763452651929732),(847,53175367061162516977590561641689399302),(848,1657386792527724585),(850,756685010740740136),(851,1121527164602957921),(852,14610298737421724516418),(853,15200626083974212878353),(854,1026900988382969956),(855,954843394345042004),(856,108202661339683947062591529),(859,1540284404713824326),(861,3514709),(863,2810153),(865,14094420484831191548026),(866,69288037731723697135179020372218626054),(867,3800421137436423536662),(869,138548264091780),(870,1139543212245418148),(871,1819512527668027438),(872,1080944183911415920),(875,29058547750),(876,227069955784726),(877,3514721),(878,1612350795918647366),(880,963850593599782998),(881,1035908187637710950),(882,1008886589873487968),(884,74962292907950144333217808),(885,3481957),(887,69823768117495331263103135),(889,3449191),(890,3481959),(894,32946918338680239438708780),(896,138553566380241),(897,3689691126247949647876),(898,810728206269186100),(899,1035947774888738918),(900,564563528698373956861389054088),(903,34156213174254881468710950),(904,3481969),(905,107605761626495690282967060),(907,1860053722890649650),(908,15385039458423552778281),(909,9335065928322052685958),(910,51177427936563469212387987540404125700),(913,8120664096),(914,1139534415078768788),(918,51177427936563469212387987541813526534),(919,8412544059460740628628),(920,1117012568181407864),(921,3137877),(922,3137893),(929,107605761626495690752827428),(932,13960265897),(933,23018749974),(939,6896266878942124250284575321800708),(943,15503909011),(944,86871217586308),(947,20871757918),(948,10134519894),(954,1333091880732368901),(958,130857387729111),(960,911158024979586137023637372976),(962,911200342696493439755529879600),(964,77380587633869427754893516),(965,1391662868097286164),(966,66524480446484),(967,8120606758),(969,19931766822),(972,495452590437023782),(975,25300811814),(976,67077121941551),(978,67077591679014),(980,9445872508951267483824),(984,1080990366486618164),(991,8523422699327086198919),(996,9445818456959444811983),(1003,1387137825308483604),(1007,1008928925903593630),(1008,7859263343234412232836),(1010,51682885672982),(1012,990909030103941189),(1014,1121499673456427141),(1016,1121499673456427156),(1017,139102516822212),(1018,1387164214124453908),(1019,6896281739058667973788143892611076),(1020,1139548160517439581),(1021,1080994217999302821),(1023,1116972980930379896),(1025,15384967400829514850324),(1031,175925417607213),(1039,234199826416320516),(1046,1040453574143418518),(1052,11363649245956354228265),(1057,132506252263620),(1062,1139543211977179296),(1064,138548264116356),(1066,1135006621900021892),(1070,12618036870511105556559),(1071,1139548160517644476),(1072,846777897163497605),(1073,1540282755446382614),(1074,25636356179),(1075,3416421),(1076,1607847196761096240),(1077,108313439240333),(1078,3383639),(1079,3383607),(1080,51509734935509093717681610144325091332),(1081,210014909112423),(1082,544759511306622051278283489413),(1083,27716730902),(1084,188572754436118),(1085,138003474981012),(1086,20804182038),(1087,3383679),(1088,116558367064148),(1089,1067469667436363860),(1090,120960709206212),(1091,1612349146651205702),(1092,3137913),(1093,3137657),(1094,2629753),(1095,1153045213625295008),(1096,3468402264857574031380),(1097,207264854622249),(1098,2271904730338006202848682145497134),(1099,29319919527919614859722784),(1100,53332421550112),(1101,495449291633590304),(1102,56630687973455),(1103,123324527390597732566097986),(1104,14094429430998691799079),(1105,2548021),(1106,3416405),(1107,29319919527918515347783700),(1108,1108012517094514854),(1109,1445708813008764960),(1110,127008023134358),(1111,1535756613347213332),(1112,123709354033357),(1113,66524010545172),(1114,544991083806138388),(1115,9224493560170953719986),(1116,118209647952019),(1117,120960574455955),(1118,36875853429412795251048468),(1119,8120565792),(1120,1445681871416754184),(1121,60479448154144),(1122,2629943),(1123,810742502202318997),(1124,22655160008037797143640970205982639569378963005460),(1125,855771350710796430),(1126,120960574922900),(1127,999886538786652302),(1128,139104932995256),(1129,1153054010859290784),(1130,169328347742228),(1131,4501514521223411515440),(1132,238071984275478),(1133,9445872508951536042172),(1134,210014304976943),(1135,103366442524819),(1136,968383332164452484),(1137,5132068672287477190466749028532369),(1138,120960709206164),(1139,66527366406185),(1140,25636380763),(1141,17181925625),(1142,7748727294539637773641426857009191),(1143,11275608104),(1144,963872030854643752),(1145,9999908916),(1146,210014305050718),(1147,139102516822164),(1148,16644317304),(1149,13758939272),(1150,3416373),(1151,9445872508950931939516),(1152,1153060609002676412),(1153,1612459098283761702),(1154,25692699239112873404039188),(1155,3136315825087020564500),(1156,32644723813301223768604740),(1157,30528992889958886600376340),(1158,1108003719927292039),(1159,3137857),(1160,1319008),(1161,101165137199200),(1162,1153060607592603709),(1163,1657386792527462447),(1164,123705125666952),(1165,1013428126947205270),(1166,3383655),(1167,123314603042287727034376258),(1168,9445872508952140095696),(1169,25636356147),(1170,9335052421375286984858),(1171,17181909161),(1172,9445872500154973159629),(1173,1139540462862303411),(1174,1153060607928959136),(1175,508967237341282352),(1176,101166412464278),(1177,32988704538646),(1178,59847953106111429574983815),(1179,1720563080452825110),(1180,32988704587808),(1181,27917778976),(1182,270245118056071188),(1183,32988905865236),(1184,14295867540),(1185,87970997764241),(1186,16913195159),(1187,101165741293713),(1188,1121512867863625780),(1189,118211392823431),(1190,138549807210581),(1191,1720442134777831503),(1192,1932097572764876880),(1193,554661822473859659052858130574),(1194,125909249728676),(1195,1540284404713799750),(1196,1860039978257104966),(1197,49183586034493053515176694254841937924),(1198,8120942630),(1199,67076517937190),(1200,42041703709569996652487871197344858257),(1201,1040445326530584712),(1202,3449129),(1203,1318928),(1204,169328817643556),(1205,262473514794756239832709087236),(1206,117658348167263),(1207,139102919516319),(1208,1139536614974398660),(1209,13209264929288661360678),(1210,20804182054),(1211,626464157218677832465725423761),(1212,15101304990),(1213,13134545706772720951337),(1214,3514711),(1215,2810167),(1216,10920927384338698674214),(1217,9335160511064878760114),(1218,17181909223),(1219,13134568224770857803817),(1220,1540282755446382662),(1221,1153060609606721597),(1222,101165741293716),(1223,101716705206406),(1224,3468379744108309430294),(1225,12987016787982039646225),(1226,126044094007425630628061232),(1227,1531305793096949828),(1228,77380587498732848476881044),(1229,10920981453922841731110),(1230,3800484180132679155720),(1231,1130538760830238870),(1232,139103052849248),(1233,8117414157133011886213),(1234,1139536614974136484),(1235,1531332180906229780),(1236,3210102802481169088534),(1237,140754468872417),(1238,3579082729299630407712),(1239,13154451537),(1240,16712122537),(1241,1031448573777313925),(1242,8117414157133750108307),(1243,963862685744357416),(1244,7748434239112925577363),(1245,114358941237381),(1246,2064545),(1247,12349341829),(1248,11474383776134128279590),(1249,98967322140813),(1250,5131994385304842168997379719700616),(1251,136900540366996),(1252,1441184868859117585),(1253,16712122549),(1254,8302025743298779676831),(1255,8302025743298712887456),(1256,13960249477),(1257,136900540358677),(1258,1612349146651205673),(1259,139102651064468),(1260,62870636662092569238446216),(1261,1720442135448969310),(1262,463924093772152873),(1263,1121523316177813670),(1264,127008694296791),(1265,131957435981998),(1266,33551491928950896100589612),(1267,1067465824917815432),(1268,24093081710),(1269,1657386791655301168),(1270,828761849185173637),(1271,1657386792527913008),(1272,14094924823110485860422),(1273,1153060607928934560),(1274,1153060609605869629),(1275,1153045214363574432),(1276,101165808402565),(1277,16711999672),(1278,9335083926778918805666),(1279,1035945575193837702),(1280,9445872508951535780027),(1281,34897143137204547602364158858664452321071687942150),(1282,9482765990501683798180),(1283,114362497957957),(1284,9445872513900143747260),(1285,1080990368634101844),(1286,1108012517093875847),(1287,127008023093384),(1288,1022420481855627428),(1289,1022418282630906004),(1290,1013430327111630998),(1291,74961075454362627395952760),(1292,1013431976714305681),(1293,3375225),(1294,127007552766087),(1295,131951059410985),(1296,8117414159882596286597),(1297,6641544024097335312436),(1298,8781650092015765151889),(1299,1135039057156775977),(1300,130305886814344),(1301,9224385468831423414426),(1302,1108016365720871110),(1303,959382179284066437),(1304,1153045210403168349),(1305,77380587570812985120686244),(1306,125355601207437),(1307,16711868600),(1308,56494218272293881969218881507607855110),(1309,118209647992979),(1310,1387164214124494893),(1311,1531277205727518788),(1312,1585320401255964704),(1313,1153060605445120093),(1314,3579082729299831422996),(1315,120960574963893),(1316,139102516822197),(1317,14094443011074927771798),(1318,1612345298024710185),(1319,139102516822221),(1320,9150589481488032718968),(1321,108208011408953200419414117),(1322,20804755494),(1323,1396143375027191815),(1324,936845490254913669),(1325,1531345375045763092),(1326,102266125434927),(1327,56826302738953897734586516),(1328,12987016787981436035104),(1329,122060220391559),(1330,680096876355780640),(1331,120960709206197),(1332,76473782476094126723580058),(1333,968387732626989206),(1334,120960574709908),(1335,74961333834901890245099640),(1336,210014908588079),(1337,120410818699412),(1338,210013029539887),(1339,3129451),(1340,2150098843603384418182525842767876),(1341,210027525054511),(1342,1085493418707820751),(1343,123709890871443),(1344,195720251220004),(1345,175929444237353),(1346,1612345298024325127),(1347,1026940575633997924),(1348,544994935318528068),(1349,25636462686),(1350,810740302977540228),(1351,25636356155),(1352,9150332724076228689991),(1353,72544293960510362747142292),(1354,1153060609606778989),(1355,108312969494662),(1356,1153060607929073823),(1357,132506520756388),(1358,127008023158934),(1359,118207567093831),(1360,25636487227),(1361,2941049),(1362,9335065932723052249140),(1363,15053047628335000698926),(1364,1819512527466668073),(1365,981902380337037398),(1366,216195324652552200),(1367,7748142940296344128765738736795692),(1368,1139547059999326328),(1369,30528513261094473681764357),(1370,170430141087763),(1371,122060219670551),(1372,127008023117960),(1373,1117025213370474616),(1374,1067478470241157318),(1375,2941239),(1376,24092491814),(1377,14942340134597927993410),(1378,123314344747336099095494722),(1379,103366442524835),(1380,74357461301979076122427542),(1381,1080983771162443888),(1382,32988905996310),(1383,13758505093),(1384,127008492937366),(1385,1108003719927685279),(1386,113812742217864),(1387,1026937276561686660),(1388,9076838540037124849798),(1389,8855446084305950998664),(1390,981901280825409620),(1391,13960265861),(1392,1026937277233332422),(1393,463897152649953288),(1394,1333122117772058660),(1395,24092393494),(1396,8523395679379461947524),(1397,8117490733720645304465),(1398,72845455265533977341075596),(1399,131957436063918),(1400,123709958095056),(1401,1468220762757849127),(1402,170431214927919),(1403,138555108810837),(1404,202317723697199),(1405,8117526753722108256404),(1406,88859811269304740122779671),(1407,828761847977091205),(1408,1153045214564835488),(1409,1153045213557817503),(1410,127004733988935),(1411,1724945734069534770),(1412,1139547611433017528),(1413,101167217770629),(1414,1139534415078654100),(1415,9445872513900143747292),(1416,1914160141344555088),(1417,1914091971422060592),(1418,968375087102427283),(1419,950348591616041092),(1420,828750303037816967),(1421,13577312605486631493677),(1422,118208171401311),(1423,101165808386183),(1424,68623687457153195983484299110966116396),(1425,92368977051688),(1426,129757741392005),(1427,129757876101284),(1428,129757876101316),(1429,1108003720128938134),(1430,1121527164602982497),(1431,125908847075538),(1432,1603340847884836900),(1433,1153054010859307168),(1434,140754468642997),(1435,8120582166),(1436,8120606742),(1437,633901773527669423098173849748),(1438,169328817643540),(1439,1108007568553951367),(1440,116558232862804),(1441,120960574963845),(1442,1878051627853299780),(1443,7268863942938726662278),(1444,990895282853167237),(1445,140752589668572),(1446,1121523316177100897),(1447,1153045214564941983),(1448,101165808402567),(1449,25692699239116721896177684),(1450,72241508932122967436157078),(1451,9150301218121834332280),(1452,12618036870511105581135),(1453,1153054010859307228),(1454,14765695109),(1455,127008962543780),(1456,1108016365720846543),(1457,1031427680908943508),(1458,139102651064525),(1459,1013431975909367967),(1460,87970997739653),(1461,87970997764229),(1462,1013431976714305617),(1463,8302025739450421870751),(1464,130857387704535),(1465,1013431976714690720),(1466,1013430876867518624),(1467,139104933036257),(1468,1139534415481462938),(1469,1040449725517054102),(1470,8707894651362471149736),(1471,125908377288852),(1472,8707894651363075195048),(1473,101166412382356),(1474,76473745654667421699965096),(1475,16711868585),(1476,127008023019656),(1477,1085491220020125855),(1478,15089819494550180372486),(1479,127008962683044),(1480,1121518367436087431),(1481,101166412456086),(1482,8486331029157569429638),(1483,7768410486155936720075274322067462),(1484,14765711573),(1485,136905708413153),(1486,136905372737751),(1487,8255381526),(1488,238051180060713),(1489,828750302433935505),(1490,1139543212245663908),(1491,8707894651363075236021),(1492,1153060609539711157),(1493,17181909203),(1494,1153054011597381808),(1495,188022998622275),(1496,16980287698),(1497,129757741613093),(1498,16980304085),(1499,9445818463005751771311),(1500,127007553347720),(1501,968387732627292295),(1502,1657439573716639854),(1503,21476286524),(1504,1468229559052197894),(1505,1720563080654151702),(1506,3006791),(1507,3579060210199834181654),(1508,8120582182),(1509,27649343536),(1510,1008893737839919200),(1511,139104932864184),(1512,3579060208550566739990),(1513,17181909173),(1514,828755250907365524),(1515,56497321889531513163214907316200185938),(1516,2292187139941215088357867306467372),(1517,1139548160517742780),(1518,1657386790648406055),(1519,126041880375618785197236244),(1520,484580867991042345405566264820243863289892),(1521,210014103625815),(1522,210014841978902),(1523,30830486412040401280090116),(1524,32040076413534073967386690),(1525,1585320401457225760),(1526,139104932995287),(1527,136349442162808),(1528,252559716987521837668862312452),(1529,279808000333445830982183731204),(1530,508963389520461862),(1531,2292174755704676234238832587186220),(1532,107598382897322867665838101),(1533,210014103593039),(1534,210014103674967),(1535,1008926177124515936),(1536,1153060609002946765),(1537,2150190460839210870385628521054212),(1538,7768425352015874300990411751727170),(1539,11363649242107862130708),(1540,1387164214124421140),(1541,114362363740231),(1542,262474118076930293647676858374),(1543,970660454652952077149615226886),(1544,262474119257666047147430658054),(1545,10134429749),(1546,101165808402579),(1547,101165808377992),(1548,170431214952489),(1549,2251602510973310830817941712748588),(1550,101167217918116),(1552,163284389371945),(1553,463926290513526825),(1554,959367887847760032),(1557,8120942614),(1558,1540282755446358035),(1560,990895282853240979)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692196,get4 s2692196 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692196 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5041ed82130121 0x3040718a190986 0xb3c0bd81e708e6 0x20c13d8b53120e) (w 0xb4c1c340c182c6 0x1d6c12e82ef0ae6 0xc2c1ac83c107ce 0x1c344ba81a50182)) (q (w 0x5bc36286890cf2 0x1a6407b80fb01f2 0x122c24480ad1192 0x1ff44a683f108fa) (w 0x58c041806704f6 0x2b600088310ef2 0x21fc30188f5181d 0x1af435a818b0d02))) (q (q (w 0x18d2060c413120e 0x84e3fe81c7135e 0x23d41b482b70e6d 0x262215bc4cf113a) (w 0x19fc285897d0656 0xc4430782b70426 0x135c060830b061a 0x1ff40e383f10812)) (q (w 0x3ec033827b0002 0x2a42060c7e501f2 0x23d4109c5eb034a 0x1b0439b89751312) (w 0x3041c3c6c50cf2 0x3ec07c838d02de 0x58c05687e501ee 0x20c42f988570ef2)))) (q (q (q (w 0x9ec3fe894d07e2 0x2b6000808300ce 0x15ca060c3111565 0x149c12a86b90e22) (w 0x247c1b4865f081e 0x3445c68605158a 0x27c5ee82d101a6 0x1a0448f827b055a)) (q (w 0x103c35c87110d7a 0x2b21c6cb8d158a 0x13d44ac48c9890a 0x103c2f583d70d6a) (w 0xbba4acc3f1180a 0x1a44433852917f2 0x1cfc39b81ef044a 0x2b1444e83d717e2))) (q (q (w 0xfc44ba895908b6 0x19245c686ff038e 0x34c1e780fb0c06 0x227a0f7c06701a2) (w 0x1cfc20786b708b6 0x19fc34088a512fa 0x28fa294c3f10cf2 0x14a40f788e90e66)) (q (w 0x19c1e780fb171a 0xf5c4bf895683df 0xda4602889d113e 0x25fe03381c707e2) (w 0x1d6c374826d0e11 0x2aec4af8157034a 0x25fc21f85cb1132 0x19240f7830d081a))))) (q (q (q (q (w 0xf3c07d8b8d0c06 0x20c3fe828b10ae 0x2b413d877902b6 0x34c06888c90002) (w 0x218a384c4d700ce 0x22ac222474b8e96 0x6c42e748ab82ae 0xab451e8501099e)) (q (w 0x1a0430c886d0daa 0x9ec35e86b5114a 0x173e1e688aa8a03 0x129438485650bf9) (w 0x13d41eb4709815a 0x21b443f86b70bd6 0xb2455d805887af 0x88c2e881270936))) (q (q (w 0x8842ef813f0742 0xb3c1698457158a 0x19ac35a869f081e 0x14a44ba83d70d0e) (w 0x1de41f884a50ffa 0x9ec3a580fb01ee 0x16641e852d0846 0x1b4c34083d712e9)) (q (w 0xfe41bf84af0dbe 0x14b45928059081a 0x2e3441e80cf038e 0x3ec30186490c16) (w 0x1ff4069827b0e96 0x56c25285fd01a2 0x253403387090ef2 0x16646480ad0002)))) (q (q (q (w 0x180c4ba864907ad 0x1af435a818b0d02 0x3ec1f88413120e 0x1ba2110c3cf01f2) (w 0xa54461817b02ae 0x2fc43358553044a 0x71c4ba81a507ae 0x1ff4301864904f6)) (q (w 0x1cfc50186b686ff 0x1a0447e88a512fa 0x22741bf86790cfe 0xc341f8836912fe) (w 0xc4430186490c1e 0x3ec0e380670442 0xf3c07c80010ffa 0xf5e280841086ff))) (q (q (w 0x1814351837f08b2 0xfc411083110c1e 0x43fe8067038e 0xdfe1e780f901f6) (w 0x1b0439b88ed12e9 0x3ec1bf80bd0cf2 0x19c05687fd079e 0x1644648001038e)) (q (w 0x16605684a50bfa 0x2b62098be90821 0xf041ab449b914a 0x25342398b4a8aa7) (w 0x4418847d00b2 0x12241c481dc8d6f 0x77613d83f10916 0xe260d9832f1351)))))) (q (q (q (q (q (w 0x20c235bc4850d6d 0x123c39846e993e6 0x58c3748a991606 0x1d2e3bc87099062) (w 0x22760008059129a 0x1b24455c68110f9 0x1adc03388c990c6 0x1cf41af895091db)) (q (w 0x25fc44c88e902ae 0x1acc0f7830d081a 0x34c305864d171a 0x1cda0f7c06701a2) (w 0xfc447a82b706f2 0x247c2948634856f 0x3440e38459081a 0xd7e0338b8d01a6))) (q (q (w 0x1cc2359c47b1389 0xc344b1897f087e 0x254600087fd0616 0x14a4280895912e9) (w 0xd7c3598951081e 0x1d6c03e82b7108e 0x1a8c32681ef0b9e 0x3ec5c6860b0c0a)) (q (w 0x34406988f904f6 0x25340e383f1019e 0x403387a70ffa 0x2fec33d863483df) (w 0x1164562891f0a96 0x23e63078067038e 0x23e4208850112fd 0x1a741bf8857030e)))) (q (q (q (w 0x1814301860f0c9a 0x3e418683110c16 0x71c1f8822101f6 0x7bc00087fd00ce) (w 0x7be35b889d11da 0x26221bfc4890d31 0x1b0439b82ad1142 0x2f5406786c50cf2)) (q (w 0x56c13d87fd07e2 0xb3c5cb85e88a03 0x9ec58788db0b92 0x23d41af84ae8c9b) (w 0x5b436f873f0782 0x71c1678215013e 0x7bc3d387fd129a 0x3ec13d877902b6))) (q (q (w 0x1d6c03e83cf01f2 0x19c44e86b70b9e 0xf540b6435f8002 0x174429d873103e2) (w 0xd7c2ee85e10ba6 0x56c3d380cf0d66 0x173c3ad807d0ef2 0x3ec07c864d10ae)) (q (w 0x1640f7883d079e 0x1adc0e3894d0ffa 0xe1c0008067113a 0x25340e3864d10ae) (w 0x7bc41e80590ffa 0x413d83f10d6e 0x19c1e780f901f6 0x9a45db435f913a))))) (q (q (q (q (w 0x2eb216dc2db042a 0x14b416d8a0104d2 0x1cdc2e5844885b7 0xc2c09188f5071a) (w 0x12741a982bf108e 0x76c1dd83b503e2 0x2bc05a82c9010e 0x181431b83d502da)) (q (w 0x56c3fe81c701a6 0x3dc07d80f90a02 0x1f41d08457079e 0x215c2e7875b0136) (w 0x1640f7883d05b6 0x119c39886b70f4e 0xfc44a6835f08f6 0x444e80670ef2))) (q (q (w 0x12bc1e48b208247 0x21fc36a82d311d2 0x1af435a88a5013e 0xb6c42b81230822) (w 0x115c23d84670e62 0xf3c07d80f906be 0x1e9c3fe894d038e 0x1adc0f7883d00b2)) (q (w 0xfc4033889d04f6 0x28e414b40598002 0x27e47e88a51006 0x14e418c818f0bb1) (w 0x17c44e9876e8247 0xdfa0b6c059129a 0x2e4c3b741db83ba 0x5b40ed80f70576)))) (q (q (q (w 0x253402c85f10fce 0x3dc5c9416d80ce 0x17c43b782bb0fca 0x5b64a6805902da) (w 0x55c4c941db890a 0x7be4f285ec83bb 0xf3412e821d03b9 0xafe0938140843b)) (q (w 0x232216dc2bb1725 0x1dda033c06703b6 0x3dc4a685ef1726 0xd7e02c82bb00ce) (w 0xd7c2e789671261 0x3dc0ed80590576 0x162033c16d00ce 0xc02033c067124e))) (q (q (w 0xf5c1b4416d8c1e 0x1814186869d158a 0x30411086030c1e 0x3e407d848507e2) (w 0x301444f41db879e 0x5cc5d287a28443 0xe1e48e831286bf 0xa54099866b0622)) (q (w 0x9ec0c184cf1842 0xf5e0c08870871b 0x74c1898abf0399 0x9ec0c18c231842) (w 0x3ec1c441cd835a 0x10a451884108713 0x19ac339886d0d76 0x9241eb444987e2))))))) (q (q (q (q (q (q (w 0x92635e86b50d02 0x922280c8af0821 0xa4c14a818102da 0x5b613d86bd0c32) (w 0x10342f08521130d 0x19e460c424988ae 0x1431bc6c50a77 0xb22326c38d04f6)) (q (w 0xef62ae83bb077a 0x8fc120895313bd 0x19322aec4d50476 0x12c5f9464d81f2) (w 0x1b9c32c83868d33 0x133c0c184dd0dda 0xef42ae438784f6 0x1ace15c89fa8abb))) (q (q (w 0x11bc22f8b030b79 0x186437587128d6f 0x21c620886bd0d72 0x227614b89150e25) (w 0xb1e24782c714d1 0x1f3a450c5570939 0x85c0cf40a98152 0x23264d58830915f)) (q (w 0x1e2e069878b07e5 0x138c01b85d50289 0x5c4398403789ce 0x6ac4c848ed8ba2) (w 0xe8c60848f981f6 0x24562a686308747 0x2f9c1ad83610441 0xda110c0d3171a)))) (q (q (q (w 0x127201bc32101c6 0x14642734361845e 0x2e8c3ad451989c6 0x1ffa4acc0cf12a3) (w 0x674273496380e2 0x16c284497f8642 0x146401087569323 0xc2c35d80fb01f2)) (q (w 0xa4c5a986730892 0xa2c1f8882f04f6 0x14b40d1444989ae 0x119c23d85bc9327) (w 0x27161958ad6935f 0x195c37a84df0625 0x133c33c867d10ce 0xdd24e9c27b0306))) (q (q (w 0x1c4a1bac91d10fe 0x229443384111486 0x2ec284471391fa 0x280e00a8ad88177) (w 0x22439883d5142d 0x4fc0a2812b024e 0xd8e1f28362942f 0x25c2450c3371141)) (q (w 0x26143a549718632 0x28c644f89568e97 0x183c3608737061a 0xfc40608713120e) (w 0xf3c07c80fb090a 0x95c46049078306 0x45c3ad806303c6 0x56c48380cf1746))))) (q (q (q (q (w 0x1f6c15e87790306 0xf3c07b8985109e 0x198a3a5c0050e96 0x25d451e81a7151e) (w 0x25f434086190e7a 0x140411089570d92 0x23e40c1878b0c16 0x3e41f8827b090a)) (q (w 0x261441e4221879e 0x276239ec74b0cc7 0x1fc1f4874b84ca 0x9ec33681570eb6) (w 0x23243bc821502b6 0x26143d387db0306 0x198e39e8663059e 0x19ac436887f1461))) (q (q (w 0xfc406082950c1e 0x12143f280f904f6 0x49c03d89628e7b 0x1cf4067813f022e) (w 0x3dc22b845b02b6 0x1f9411088f90ef2 0x13b41f882bd04f6 0x12140c187fd109e)) (q (w 0x1f6c41e85f31062 0x1cf23c5c6630bde 0x3dc22d815712b2 0x8840ad88f90cda) (w 0xaf43bc827b0fca 0x60c242878b059e 0x1ff43ed883d1062 0x198c2f785f3109e)))) (q (q (q (w 0x2d82331c4ed07e2 0x274c60c478b8aae 0x1442082209183 0x21c406983871193) (w 0xf4c55e490787e2 0x119c4ee8a870656 0x14cc22b8907106a 0x10242ed85dd0a42)) (q (w 0x23ae2f788eb0bde 0xe1c11ac2351051 0x148422b887101a6 0x241e2f785db0bba) (w 0x9424acc8a31831 0x17042cc85dd120e 0x17bc33183f111d6 0x119c1e9844091d7))) (q (q (w 0x16642ed85dd157a 0xcac2a185c11802 0x102424289dd0f32 0x1f440d684cf0bde) (w 0x2ccc08a835c920f 0x2a9448483b50616 0x17742908abd08ae 0x17041f285990bb6)) (q (w 0x133c48387cf0152 0x102447587d10fa6 0x17bc331856507e2 0x14843758b308153) (w 0x60c14b85670ce2 0xd762ad8580822b 0x55c06785690ea9 0x23e433680f70e7a)))))) (q (q (q (q (q (w 0x1dcc13d83cf08b6 0x141f888411192 0xb3c4608183090a 0x1d4c0678568876b) (w 0x3e433c81570d8a 0xe2460c893901ee 0x1dc413d81ad079e 0xb3c1f883b5106a)) (q (w 0x26ac41443b5800a 0x26ac413455b9182 0x17bc33183b50ab6 0x243c49143b58152) (w 0x160649c82f10ab7 0x15a413280990161 0x55c3a3807f07d2 0x3dc3b282150b02))) (q (q (w 0x1e0c16783cf090a 0x234c5818aa48163 0x2c43e7876502c6 0x2a41da87d3035a) (w 0x192054c6630bde 0x2304423406582ae 0x198c05487db107a 0x2c610885888153)) (q (w 0x16642cd8b811411 0x1af2132c5ef0a5a 0xed61f884111742 0x17bc2c0c2650b81) (w 0x2c427245898152 0x119c2d08abb16fa 0x2c629685e10bb6 0x198e5be821109c9)))) (q (q (q (w 0x119c55d835d0e61 0x2df42d08b0f08f6 0x14b405882e1042a 0x2c62c480a90f4e) (w 0xd762e884670bbd 0x255a336c1a51609 0x1cdc60c89750426 0x84e24286790d82)) (q (w 0x84c36280cf1319 0x23e43bc80f701f2 0x121415e827b079e 0x1f6c05885f31062) (w 0x2a426b85890ffa 0x184c42e40a987e2 0x55c3a240b18526 0x33c1958569112e))) (q (q (w 0xe841e981db157a 0x177422b84670b7a 0x1ebc20485db1202 0x1d8c1f887bd0f72) (w 0x76a109c3cf01ee 0x2c613d83f10162 0x1ec03889b90d49 0xb3c05880cf0232)) (q (w 0x26dc1e780f70426 0x17042cc859d0b3e 0x26143dd88ef0ec6 0x1ebc3de87ad0846) (w 0x234a058c7b90bde 0x17bc3b181630d6e 0x1edc2c080b08427 0x2a43e185ef0426))))) (q (q (q (q (w 0x2c60d2849c8153 0x17ac19582ad0a86 0x21b443f89571246 0x121435e86b50d02) (w 0x16062e885bc8427 0x16260a28b491519 0x184e30c87d70e59 0x248a35bc3f110e1)) (q (w 0x104435a887f090a 0x1140fc487187e2 0x55c32c899b03ae 0x1421389ad0d92) (w 0x11612c84850306 0x12c4c086bf0851 0x9640228be7009a 0x1402022c485000a))) (q (q (w 0x2322026c3f110e2 0x230441445019182 0x23d2280c5010d7f 0x121444bcba10e7e) (w 0x140441d8827106a 0x23ae1ea80ae9193 0x2a422b89851191 0x241e1c688449193)) (q (w 0x255c34189db0745 0x1c3439b8005008e 0x96438986530d82 0x121422d8459120e) (w 0x15b21d1c18307e2 0x151438986838e1a 0xe8c417882904b2 0x177429085c90d6e)))) (q (q (q (w 0x1cf21d1c3f10bc2 0x255c4318a8b0096 0x19ac43f886d090a 0x1aec209830d000a) (w 0xfc40c182970ce6 0x1b743c0864e8d6f 0x20bc415882904b2 0x1044209830d0d6e)) (q (w 0x21fc38886bb000a 0x19ac3388673123a 0x60c1d182cf052e 0x172446b43a387e2) (w 0x1ade2f085dd0a42 0x5f402586190e59 0x13430388910d7a 0x1cb624283f10822))) (q (q (w 0x75c0168b5912d5 0x18c32c880310da 0x2bc38a870d0e16 0x14841ce83930ada) (w 0x1fac41b85d90f12 0x151410e875304b2 0x184a1cec83b090a 0x17942c1873f065e)) (q (w 0x116c22c839d0b92 0x85411180990e5a 0x1d4c0ae86b7059e 0x12142a2821d0ee2) (w 0x20ec413883504b2 0xe8c41b87970fd6 0x232405483f1130a 0x196443680468133)))))))) (q (q (q (q (q (q (q (w 0x2b1437686e7171a 0x144c2a580450492 0x34c1f884850d6e 0x9640c1800501a2) (w 0x92634482ee808b 0x1ada1cec8c11089 0x121412c80450a8a 0x75c0ee81f8808b)) (q (w 0x194c36086d5008e 0x121402282cf0e32 0x1406880d307e2 0xe7435f82590306) (w 0x15a2022c501081a 0x1dc43a983cf01ee 0x20d42428545043a 0x2614022883b104e))) (q (q (w 0x2a44648099019e 0x1c4c2908682808b 0x2a0460140998bc2 0x1bac13f86dd17c6) (w 0x19c445e891d10fe 0x45414b85c90cd6 0xc441868099059e 0x133c2a2890b05f6)) (q (w 0x45612c818307e2 0x27cc0b885d10e0d 0x454101c1670406 0x4562398423073a) (w 0x2c0c4f9848f150d 0xbee3b8815f1532 0x1140548985022a 0x80e2398202822b)))) (q (q (q (w 0x8021d1c8691661 0x17640d785c904fa 0xe8c28885210a4a 0x964267854500ae) (w 0xbec0028183073a 0x108c23989850406 0x34406980a907e2 0x1eea022c045022a)) (q (w 0x1ebc3de8985030e 0x16f202bc7c10f72 0x2a644f98171091e 0x4563b1847302be) (w 0x8061e884950981 0x15c08ac1150f6d 0x108c4db82b680af 0x1ee413d87af0f7a))) (q (q (w 0x16043c442038f82 0x59c23989f302e2 0xe245c682030f6e 0x15c4c287bb04f6) (w 0x2a41f880450f5e 0x2a2c39a8a80808b 0x9ec47c873c80af 0x13422d848507e2)) (q (w 0x20ec42582038306 0x152c60842b7800a 0x1c444ab80470ae2 0x19ac338886d0cae) (w 0x9641768297095a 0x15c10142ed8306 0x80e00284850306 0x1fc06c87bf0d59))))) (q (q (q (q (w 0xfe43a985690042 0x173c07b80f908b6 0x23e43b884110826 0x102413d8213079e) (w 0x193217dc48507e2 0x20d413d83cf0712 0x1415b820305f6 0x182c367420387e2)) (q (w 0x11c17781a7056f 0x195c34489750a36 0x19c447e886f10da 0x9ec06082950cd6) (w 0x11e12c818307e2 0x20bc41387e71056 0x11405485f10406 0x69c3c9899a8407))) (q (q (w 0x1b3c14c829085f7 0x9641f888f90c16 0xe8e17d827b0306 0x55c1e286cf05e5) (w 0x25d43ac8a1f034e 0x182c2948569158a 0x23e420680f7171a 0x13b413d8221079e)) (q (w 0x34406980cf07e2 0x212c0028777090a 0x8862f8882f073a 0xe8a179c54d17b1) (w 0x344069848500ae 0xe8a02bc183000a 0xe762f8882b000a 0x1b3c18687190491)))) (q (q (q (w 0x34c5c6860b06d2 0x21f21fcc00501a2 0xfe407d81ab1382 0x122c244825905f6) (w 0x15c415839d07f3 0x34406985f10442 0x3dc2b4875280af 0x12141e787710b9e)) (q (w 0x33c02b883b104e 0x1142f880a90406 0x61c340863480af 0xf0c2a58bfb0e7e) (w 0xf3c0ed80fb01f2 0x1ebc3de83f10182 0x1edc4db87b90f82 0x15a43a240c18846))) (q (q (w 0xf3c3b185cf01ee 0x26dc06080cf030f 0x17c402b87c10f6e 0x1160548423008a) (w 0x14e41ca8bb30acd 0x174c31d40578246 0x14e423d85d88183 0x2440fb82e48247)) (q (w 0x80e2e485e883b7 0x1b1433c42218bba 0x6b447c897501f2 0x2614422827b079e) (w 0xb96002848507e2 0x12c340822707ad 0x224443886bd0d6a 0x115c208804d0c0e)))))) (q (q (q (q (q (w 0xfc416782d10bba 0x922025c005090a 0xfc413d80fb0d8a 0x96402583cf000a) (w 0x115c07c8890873b 0x103624282cf0bba 0xec07b89670231 0x146443181dd00f6)) (q (w 0xc2c43686db026a 0xa4c5a9866b0ce6 0x166c1ce827f081a 0xfc417285c10b32) (w 0x1cda0eec48509ae 0xf3c07d88f5017a 0x7743e089850f76 0x2f6002848509ae))) (q (q (w 0xbbc2f485c90095 0x3e436286890e6e 0xfc413d83cf01f6 0xed2025c005090a) (w 0xb3c2ee823508ae 0x27c12441dd8b32 0x11240b18776813f 0x1404f4249905e)) (q (w 0x2b3407d80f904b2 0x166c0ee824904b2 0x135c1f885c1130a 0x2a40228005017a) (w 0x2c0c16385bc813f 0x167402b876302c6 0x27c3db85c10b32 0x11405483f1017a)))) (q (q (q (w 0x1a1c0f1875880af 0x306407b886f0ad2 0x26144228777079e 0x26e400f409f819e) (w 0x1fc03d80710e82 0x170408c859d0b3e 0xf3c2e780f712ce 0x27e04f8485019e)) (q (w 0x69c2f5867b12e9 0x1f0205ec6cf0a9a 0x33c242809f030e 0x13142478aca813f) (w 0x59c09187770402 0x17042cc882f08e6 0x225c49688288247 0x46403d8519069a))) (q (q (w 0x26143f2891101ee 0x256a0eec5c10b36 0xe2460c89a10cee 0xb4c16882350bba) (w 0x80613d82cf051e 0x23f455083d70521 0x21fc113823589a2 0x1a1c344860b10de)) (q (w 0x80456682ef01f6 0x48c12c81dd04f6 0xfc42e089850b32 0x34406980cf09ae) (w 0x27c08a809f000a 0x15e02280a900ae 0x30642f58b4d1089 0x3e436286790e6e))))) (q (q (q (q (w 0xfc413d83cf11f2 0x27e002848509ae 0x180208ac55d1659 0x24bc4618737095a) (w 0x48e12c854511ea 0x152c3328ac50821 0xb4c16881a702da 0xbbc4ba8a8b0bd6)) (q (w 0x1b1434486790e6e 0xf3c47c889701f2 0xfc404f825904f6 0x27e002848509ae) (w 0x1b143dd873711e9 0x3dc07c80fb022a 0x9ec1e7876311de 0xfc4211809f0f82))) (q (q (w 0x1424285f109ae 0xc2c0108518813f 0x5b426984130eae 0x23e444b80f91052) (w 0x135c1f8827b0fca 0x77641587e70f6e 0x19042b683830df9 0x30640b680ac8403)) (q (w 0x3e407d86c50cf2 0x122c244827b06fe 0x1edc3f3882b03ba 0x135c1f8809f105e) (w 0x231460c409f8be2 0x4543ac884503c6 0x56c1e780f70ad2 0x33c21187c10eee)))) (q (q (q (w 0x34c30580bc83bb 0x2f6242800501a2 0x2a2a113c48511f1 0x2f428b8515160e) (w 0x12141f8828d044e 0x17ac47a8698817b 0x21b443f895710c6 0xfc405e82ef0d0e)) (q (w 0x121400280d101a6 0x12140ee818704b2 0x2f604f80cf0be2 0x140c03d83490a31) (w 0x157408c84d30b5e 0x1f9444b80f71052 0x1dbc3db882f0846 0x24c05382f4830f))) (q (q (w 0x195c1168687039e 0x69c4ba867d10de 0x181436786210a9a 0x2b62049c2590c16) (w 0x26a426985af0656 0xe2407d81ab1052 0x24a020c7b70082 0x21fc11a4093851e)) (q (w 0xbbc343868910de 0x122c020860b0126 0x96413d8911030e 0x2f441787b71056) (w 0x33c06980d1000a 0x135c02b85f1013e 0x10605483f1008a 0x2614022c1230fa5))))))) (q (q (q (q (q (q (w 0x15e24287d907e2 0x24e07b85690e8d 0x1ec41e78765043a 0x1f6402b80cf130a) (w 0x164c36b4057890a 0x17ac04fc7990e7e 0x1eb44c287d3035a 0x11f454c8764814f)) (q (w 0x26143d887cf014e 0x1043d680a900ae 0x142c19f83ea80af 0x5842b48115014f) (w 0x1d9407b874700fe 0x108c20483cf0b9e 0x1f3c24287d90f06 0x12143ec83f1008a))) (q (q (w 0x1d92022c5f10f9e 0x12141e785cf0126 0x1f3c3ec8045019e 0x1043d680570be2) (w 0xe4c3c440418152 0x177406085e0808b 0x1142ec4057842a 0x1c443eb8200808b)) (q (w 0x96435e86b90c32 0x122c24480ad0127 0x2f61858518815b 0xe7a060c24d0d9d) (w 0xc6423d83df0112 0xa3c2ca41158a72 0xb441798098830f 0x116417682cf05a6)))) (q (q (q (w 0x60c026845708b6 0x281a026c25907e2 0x12a04cc33707aa 0x1ff442784ed009a) (w 0x12942fe885704b2 0x12c09188468097 0x12e42b83f1090a 0x1f0c42787fd008d)) (q (w 0x1043ed80a910ae 0x13607189a2808f 0x146c43e80fb02d9 0xc2c20986bd0d02) (w 0x57c38480370a32 0x1ff442783f1059e 0x1f6c3e1804b1062 0x20f426984ed0152))) (q (q (w 0x2d4a0b6c041008e 0xaf413d89bf017a 0x2f60b184d30fb6 0xc8408c803b09cd) (w 0x5b405e41dd80f6 0x1f0c025883107e2 0x11c41e80a90fb6 0x23b42ee40bd8082)) (q (w 0x20c40b384730dd2 0x80643f892282db 0x1de210ec55b1279 0x2b205ec041017a) (w 0xcb404940ad87e2 0x21b443f842717c6 0x752049c5450d6a 0x1bec03186090352))))) (q (q (q (q (w 0x15b4195852b06a2 0x196430b8711084e 0x1cfc39c873b0782 0xc2c1c288f5125e) (w 0x2b404984130822 0x9641f882d305a2 0x193c21341a98a8a 0xe145e5886d10fe)) (q (w 0x2b404984130822 0x6a42a2825907e2 0x12c05e8847008e 0x1f6c3e187fd109e) (w 0x11e054804110ae 0xf3c2e780f712a1 0x33c3bc815b057a 0x2a442b8047090a))) (q (q (w 0xfe41d1404b8082 0x34406987fd109e 0x1fc4d2886a8127 0x2b60a281190b12) (w 0x30c08682bd163d 0xdc28c80ad0502 0x24c41e84d302da 0x1f0c21182cf027e)) (q (w 0x11cc06780a910ae 0x11c025883102ce 0x2b3201bc0410fb6 0x24e3ed82bd08fe) (w 0x215c3e18259006e 0x20c40b380cf0152 0xde02080470096 0x1c5423e8b6d0c81)))) (q (q (q (w 0x6bc328865906ea 0x96416982d1030e 0xdc42380930a8a 0x12c418847302ce) (w 0x11c06780d301a2 0x9643ed87fd109e 0x1043e180a910ae 0x32c2298406806f)) (q (w 0x9ec14c8292808f 0x24e0738b408097 0x26aa054c5f30f51 0x5a450c40ad8be6) (w 0x32e15d8930817b 0xd8a086c17906bd 0xad4612416d8be6 0x6a62d98ac8830f))) (q (q (w 0x4b20d7c00503f1 0xad44fe4015802a 0x7e65638a5e825b 0x3042113c4930ddd) (w 0x144426d423585fa 0x9fe0d889728493 0x227a146c1830625 0x57450b42c785fa)) (q (w 0xbb65408be085cb 0xa8a17ec2df11bd 0xb7c079847914da 0xc606c80308627) (w 0x2612163ca8b058d 0x17c45d4432d8be2 0xd7e2f78984869b 0x1d821b1c5ef17a5)))))) (q (q (q (q (q (w 0x46c03d807102b6 0x126c33c4375823a 0xabc41584890916 0xdd407b83cf0fca) (w 0x19bc58487f104f2 0xb7c15c80e505fa 0x27c47a437f87e2 0x141bf409f8a8a)) (q (w 0x251c3aa437f8082 0x173c15c80f7073b 0x21143b98485079e 0x69c0df43a39052) (w 0x173415684df1216 0x19a0dfc58f0b16 0x56c3bb43b59056 0x32c2f789670b9e))) (q (q (w 0x12141e780f7124e 0x171c2f883b487f3 0xdfe1bf83f90576 0x3dc0d2855d0a09) (w 0x134c2d7887d12ea 0x247432b828c876b 0x101e11f8b5487f3 0xdfc4278059006d)) (q (w 0xc2c0c785de881b 0x63e453841308ae 0x302a224c07106ad 0x1b2420984270616) (w 0x110a213c3f10d7a 0x1cc404883a10042 0x15f429a853305ca 0xa9c4cc85a50bbe)))) (q (q (q (w 0x51409f8a350256 0xb7c3fe884f08ae 0x110e5e2855485cb 0xeac11584f51782) (w 0x248c2f584af055a 0x2294340887f0daa 0x181c20886bd0d6a 0x1de4072815b05ca)) (q (w 0x12141e780f901f6 0x215c26b840d07e2 0x2b4418445386fe 0xdfc42b845308ff) (w 0x7e40db87fe88a7 0x39416f886111be 0x215c22982b50106 0x17a20dbc37f081a))) (q (q (w 0x1a0443f86eb037e 0x1af435a86b90622 0x181c20883a10a3e 0xb7c59d84571562) (w 0x3e407d815b01ca 0x17f424283cf0246 0x1ff442783f11062 0x1de42b284d7081a)) (q (w 0x4fa0dfc37f036e 0xb7c5a4800916ae 0x7e60b180e508e6 0x6fc3bc840d01ee) (w 0x8d2229c37f0f86 0x10ac33a89950356 0x21b448e87110566 0x1a1c344868d10de))))) (q (q (q (q (w 0x1f94244848b07e2 0xf6c1e88012846b 0x2a4c261828106ba 0x58c072847303f2) (w 0x11f411a82ef059e 0x1de40df84530fca 0x103442787c304b2 0xdfc0db856509ae)) (q (w 0x6de1bf884f00b2 0x134c10989a709c5 0x21fc10141bf87e2 0x63c22b86b50bbe) (w 0x63e24283f1148a 0xab420987331245 0x109c1a986810616 0x63c0ab875b00fe))) (q (q (w 0x211c0d689dd0656 0x4b43e183f1037e 0xd7455d84850f4e 0xb7c0db883d0a5a) (w 0xdfc23f837f081a 0x1cc404c8412831f 0x211c2cb81150426 0x1fc2fe83f10246)) (q (w 0x215c24285cf0eb6 0x20f409687c3031e 0x20c43d3840d036e 0x2dcc009409986fe) (w 0xa040a4812b011a 0xb7c0fc8145027e 0x48e0b180e508e6 0xdfc20687790132)))) (q (q (q (w 0x4b609581508133 0x19d20c7c21d05e1 0x2b8a0dbc1ad15ce 0x18c03f8155143e) (w 0x3dc1d1811d0236 0x46a0dfc2b9079e 0x3dc3b1874502c2 0x6fc3e083cf0b9e)) (q (w 0x1acc15c80cf090a 0x55457141bf86c6 0x7e608e811b00c6 0x1ec101c32106a9) (w 0x6dc372832b104e 0x3dc08180ff0d8e 0x6b412c876f03f2 0x6fc3db8829105e))) (q (q (w 0x10415c83630d66 0x6de04c80cf07e2 0xbec4cd81ff0d9d 0x7e616f8960837f) (w 0x211a0ffc1ad013d 0x8c207899d0426 0x207c1728311030a 0x1f0c06783f102b6)) (q (w 0x26405c80370516 0x1de424287e501f6 0x6160db8831107a 0x1dd422b8b450ca5) (w 0x58440f81f90622 0x215c12c85cf0eb6 0x33c1f8883d030a 0x1f9407d828b0132))))))))) (q (q (q (q (q (q (q (q (w 0x1f0c01b8779090a 0x2f5a0c2c1b71062 0x138c398878b0b32 0xfc4269821312e2) (w 0x14b41ae8099019e 0x74c30d865083f3 0x8c0fc8847035a 0xb7c0ad881f0052)) (q (w 0x1f9407d828b0132 0x2d5a011c779090a 0x8bc4a9814d00c2 0x2d404382710462) (w 0x1cc404d83d5015e 0x1d6c0ad807f022a 0x215c2fe85cf0b2e 0x61440f80210046))) (q (q (w 0x1f9407b80fb0ef2 0x20c424280370516 0x26421181b70f86 0x53604d88ea8047) (w 0x8a0c2c15f098d 0x4f2020c041069a 0x198416441b788a2 0x8c091877883f3)) (q (w 0x21ca011c0370082 0x1060d6803784a6 0x48e2a8876715e9 0x3dc4e383cf1221) (w 0x8c15d8083023a 0x191a04cc099019e 0x93433242138a7a 0x164011421d84aa)))) (q (q (q (w 0x17aa011c099109e 0x12144ab879f0cda 0x16638f887f10da 0x24405e81490ad1) (w 0xb7c239813f028a 0x2dba04cc16301ca 0x401140bd87a2 0x8be19f83048047)) (q (w 0x1e9a118c0f710f9 0x219c44e42358d2a 0x1c72140c18311fa 0xb963fa82970316) (w 0x1a0c1a6c8fd17bd 0x175401d8afa86a7 0x170427185190436 0x23da1b1c31d12aa))) (q (q (w 0x2aa21bfc0e107fe 0x30417a43a385a2 0x26c0a940c185e2 0x14e419184e882a7) (w 0x4a40458a5c881b 0x182c09f81450d9e 0x26ca045c02101e2 0xb92213c4d3032e)) (q (w 0x1ac49a42e58d9e 0xb3c175878480d7 0x114e13e82928857 0x17a223fc0e11369) (w 0x219402c449b890a 0x16638f887f090a 0x12b616982550095 0x12be43e8afd12e9))))) (q (q (q (q (w 0x16642d085c90d85 0x134612e82f6898f 0xc0a26dc1830e85 0xc8c1bd8019003a) (w 0xa3c1774323864e 0xc9e02c85be851f 0x5ae0c1817d02d5 0xffc1fe837b0609)) (q (w 0xcdc19f831f062e 0x5f61ab83590836 0x14245068175060d 0xd41a485a707fe) (w 0x16bc0be841b0842 0x21e433d893682fb 0x5aa280c48510fa 0xefa0b5c00504f6))) (q (q (w 0xefe04d833707aa 0x11d623184750881 0x3ec12c824d17e1 0x1a4443e82ef12ea) (w 0x192c25745158d02 0x189c06b44af8cbe 0xa4206bc0050bfe 0x30b228bc0d70052)) (q (w 0x5744bb43f787ee 0x149605c80d68a3f 0x14a612c825d0e89 0x5ba057c095015d) (w 0x246229ec76102c6 0x244408c455580f2 0xffc2aa853d00de 0x14f615e80e70e4a)))) (q (q (q (w 0x13fe29e80e709fd 0x1c6a29ec8ab0e55 0x3dc29e85bb0f4e 0xecc00c455581ce) (w 0x11f4578438f871e 0x16ec38f886d0852 0x16c286838f0ef2 0xff42aa810300ba)) (q (w 0x2c342ce83ef0b4e 0x3dc23580e70e4a 0x2d74382455589fe 0x11ac3b280ff0206) (w 0x145227fc4ff0aaa 0x9ec59e82910052 0x1a0443e80f90c32 0xb3c26385dc8a2b))) (q (q (w 0x17f40d284790a2a 0x20bc00284ed12ea 0x146c1eb45158d02 0x22cc2dd872b0d02) (w 0x156e07d8a568aab 0x1cac340827b0aaa 0x21fc28a45558b76 0x20c42dd872b0e3e)) (q (w 0x234a28ac4ff0f9e 0x59c2aec5f308d6 0x209c29084da8acf 0x1fa22becb0f0bb2) (w 0x16061408719019e 0x264a2c1c665154d 0x131c0f3885f0432 0x1dd210cc26900de)))))) (q (q (q (q (q (w 0x35c034875104ae 0x1edc15e8555022e 0x22c09486e50432 0x11e409f847f028a) (w 0x1401182cf05a2 0x21fc32c87951056 0x146c073876f0e3e 0x69443e80fb01ee)) (q (w 0x16ec395868112ea 0x145c59e408b9062 0x16ec39586190253 0x2444045421984f6) (w 0x21f428d80fb0432 0x16ec39586810046 0x22e28a84ff1062 0x145404585670f9d))) (q (q (w 0x1a402d81188117 0x2a4c1a1809113be 0x217c3728bff043e 0x29cc2d180390732) (w 0x5145d8837f0842 0xb3c0738479027e 0xaec4fd434386be 0x20e41da88268733)) (q (w 0x1a243b7886f11fa 0xd0c13d82ef0d0e 0xe643db82590846 0x1f3c488835f105e) (w 0x12ba045c08b065a 0x131c2ef852115f2 0x1c4438f887f101a 0xb3c4ba81a50e4e)))) (q (q (q (w 0x201c23982d305a2 0x146c43e80fb0432 0x13b42dd872b0d02 0x35a1a1c0231022) (w 0xd0c12c85550eea 0x196440680051022 0x21f407d821905a2 0x16ec39586810a36)) (q (w 0x1f2c239884d0046 0x8c0458813100e 0x8c045880702ce 0x86614c883881af) (w 0x22c403832d01ad 0x9ec41c40d78046 0x118c1fe84188533 0x186428e8c068687))) (q (q (w 0xe1c59886ed0cb2 0xe1e0d6827b0306 0x9ec1c389f51071 0xed615d88d0870f) (w 0x18642c085a30af9 0x118e39088670e56 0x148420f830b130d 0xb3c2ee85e10b46)) (q (w 0x219c14080cf08c6 0x33c0ec44638e42 0x231c20f41d9883e 0xf44260441f89d2) (w 0x2e142d08ba6895f 0x14b458785c311b6 0x13a65d58724898f 0xe1a27fc37b060d))))) (q (q (q (q (w 0x2cd43e7438792b2 0x91e12382f48a2b 0x106c08c83ff162d 0x3fc181451796ba) (w 0x2d7428b84210206 0xeac22183328a2f 0xab44ab84f50456 0x3ec43285eb1246)) (q (w 0x159434084851786 0x1cac38f886d10fe 0x23cc28b43338b76 0x110e59a87830eca) (w 0x147607384790a2d 0x16ec3db84630a29 0x118e23c8333104e 0x1cac30c831d03b1))) (q (q (w 0x7662df8b0f0b46 0xa442ad8a8f07ad 0x1556545827b07ee 0x16ec38f887f0935) (w 0x118c23c8b0f0b92 0x14540ec84628937 0x1d8a0ecc4790936 0x1c8c0aa877f0a3a)) (q (w 0x8c2aa844288c7 0x1a040aa8baf090a 0x21b4391887f0c32 0x1cac16784630e3e) (w 0x882221c4790b7e 0x12142df871f10fe 0xd42110c44308f2 0x1fc1ac444380fe)))) (q (q (q (w 0x168c18e841e88c7 0x27bc29085d90b42 0x136c2d18a94883f 0x20a224dc8670b02) (w 0x126c413808b083e 0x1c8439386190e22 0xb843e785b90e56 0x20bc12c82cf166a)) (q (w 0xb8611087b703b2 0xb82045c08b1051 0x27bc04542e188f2 0x1edc41782590a42) (w 0x16e439387110516 0x17843e781d90442 0xb841108479166a 0x11e4549885e8117))) (q (q (w 0x18a45ae851883b3 0x39c2104221863a 0x16f220fc31d05c3 0x107a24dc3df07aa) (w 0x56c28e441f88f2 0x14563bb87a309b7 0x22c2da83330bf9 0x21ec0ec4519894a)) (q (w 0x14541e6896701ce 0x12d41998723059e 0x1ca436d84b108ae 0xfbc5d841d98b7e) (w 0x20c08c80f70852 0x1c7c43680e70a32 0x7660ec81550b7e 0x762199c31d0a8d))))))) (q (q (q (q (q (q (w 0xf545dc41d9883e 0x107e2d3897087df 0x10a633386cf05e1 0x4920ecc48503b1) (w 0x9c270412587aa 0x8bc1aa4025804a 0x109c0418455063a 0x293a117cb8f02e6)) (q (w 0xebc1a38019083e 0x20c199834306aa 0x5e44aa4333863a 0x17cc59a441f82e6) (w 0x1dfc26d8762884f 0x177a28cc8e709c3 0x6429c840d115e 0x1c431e83510672))) (q (q (w 0xd0c5ae86290e0a 0xffc2d385a3063a 0x1c1a1a1c46b165e 0xc5c31e84490672) (w 0x1c94586871b07fa 0x146441480e70f36 0x136c3b7440d83b2 0x2f9228cc1d90f2a)) (q (w 0x147636e85eb084a 0x151e0ec89110ab9 0x21f407b80e702dd 0x1cac34081d91222) (w 0x1ec428e45558b7e 0x9743bb451d8fb2 0x5540b182c1117e 0x151c2aa851d030e)))) (q (q (q (w 0x1c7c43f891d081a 0x1dc20c3c5190b7e 0x13da160c55d02c6 0x179c2f5858b084a) (w 0xb0441d854517ca 0x21fc48e8519030e 0x27ba0c3c5bf0e3e 0xf7400942c184aa)) (q (w 0x108c199451d87a6 0x1dca0c3c187081a 0x61c206c79b09b6 0x7660ec80d7030f) (w 0x151e2ef87fb054d 0x109e0ec84270a31 0xb7c2a383970bbd 0x1c9458685a30b56))) (q (q (w 0x146421381d908d6 0x2e02213c1d901e6 0x175404545198bae 0xc7427183430442) (w 0x109c0c3822f09a6 0x19a2045c1d90516 0x2f0a0c3c25f0c12 0x151a0ecc87910fe)) (q (w 0x168c2d5885f072e 0x3cc16f8a490842 0xb44148422188f2 0x2fc4324818b0c4a) (w 0xabc07d8a3d036a 0x1a0430c89750a36 0x155c51640fb84f6 0x97e0d38a78836b))))) (q (q (q (q (w 0xd0e41985f510b1 0x13e40bd84cd09c9 0x109e32b86f503a2 0x1414281805f0379) (w 0xf9459780448a8f 0x1161fe845f0ba2 0x97417a82ab0add 0x20843a7881b0a8a)) (q (w 0x26141f285c10b62 0x15562ec85210782 0x2d3a268c4d11041 0x2de4268455b88be) (w 0x17442ee82cf0262 0x13041f2802302aa 0x1c9a268c45f098a 0x4c42db85e11622))) (q (q (w 0x1d542a283c1098a 0x13041f283e70eb2 0x13443a78b7913c2 0x8c22f84c107ce) (w 0xf9c0aa85548263 0x208c1b28b7889a3 0x130426285d109a2 0x4c6098802308be)) (q (w 0x117c26080450ed5 0x1f32022c1310ab6 0x1aba098c7cb0046 0x10ca1b2c08b0046) (w 0x124425744d1866a 0x134624884d0895f 0x2c022aacadf060d 0x143c421455b8922)))) (q (q (q (w 0x740098acb0606 0x11cc25745678032 0x2aac0118adc895f 0x14362d3850c8adf) (w 0x10ca2bec5b30866 0x160627381350b4e 0x267a2c4c48d0089 0x127a2cac5d90b32)) (q (w 0x113e21a8439089e 0x170e243854b0bd5 0x9ae1f4826b016d 0x65c273803503cd) (w 0x173603f8746832f 0x175e2cc85a31495 0x176618283070865 0x14ae33286ff0a55))) (q (q (w 0x1786011808b100d 0xcec0ba81790a11 0x4c22f2c7910b66 0x30722ffc7cd0116) (w 0x9ca300c17302ee 0x7d40f28b9500fa 0x7ec0ba8173002e 0x7d64ac896883cb)) (q (w 0x1eaa139c2b90c01 0x1ac2300c5c70bde 0x19f412782d10dea 0x60c60c8c2303ea) (w 0x6c30082bb0d4a 0x9cc38280170022 0x7d600d8011002e 0x1e9c2d782350f55)))))) (q (q (q (q (q (w 0x7d63d381f50f36 0x1eaa11ac5751309 0x7d43cb84e50a5a 0x7920fac17902e6) (w 0x7d43d384ed0576 0x1bd439f803683cb 0x6b460c867d0d02 0x1c142a281e50d4a)) (q (w 0x6c008801704e6 0x7963d381f50f46 0x7ec0bc81750175 0x7d40f2879b0b5e) (w 0x14b459341758f4e 0x7965da87aa82f3 0x17920fac0f717c9 0x4400d87ab06ca))) (q (q (w 0x1eaa139c79b002e 0x4400d801706ca 0x794357436582ea 0x5c00d80110dc2) (w 0xa9c16f87aa83cb 0x5ce3c1817302ee 0x5ce0b980e50f05 0x2a0bbc4710599)) (q (w 0x2e13d80d101a6 0x2b0c16388e903dd 0x1e1c48085f30f2a 0x18c20f7c37d0f3a) (w 0x162c2e584f70752 0x1e1c439854511ea 0x19940f787a30f3a 0xb4416987ab0d9e)))) (q (q (q (w 0xdf43ce878d059e 0x2bd438f887f123a 0x9ec2dc872b0d02 0x25d40d9800a83df) (w 0x1a040f78787059b 0x79413985b90e56 0x7be0ba836502e6 0x1cac34082cd0f19)) (q (w 0x5cc0f287870b76 0xb360ba827306ca 0x5be08d816f0579 0x2d405283b90815) (w 0x7ec00b83e700fe 0x15c4122825d003e 0x15142dc87270e22 0x130c2f983c10f46))) (q (q (w 0xdec4b7848d0b12 0x6c00b801104e6 0x10d2052c16708e6 0x29424889cf1826) (w 0x15c2052c47302ce 0x151448f8a6105d6 0x8f20fdc79d0f0e 0x434356837907ea)) (q (w 0x1e1c474863103f6 0x1b6c38f887f0e42 0x199439387110e52 0x1b3c30682d105a6) (w 0x16ec395868115ea 0x7943d580a50f2a 0xb343ce827b04e6 0x5d41b286e103de))))) (q (q (q (q (w 0x5cc00b80110036 0x28e06880a2814b 0x1d82052c3a10149 0x7bc3d5837b12de) (w 0x4400d83650dc2 0x1042008c0a5002e 0x253a00bc0d107ea 0x21fc47a401b8b16)) (q (w 0x13da052c5b70e3e 0x19c2086c4f915e6 0x5ce13d866b07f2 0x246a0bac46d0841) (w 0xc143b081e5820a 0x10e20fdc01103df 0x9ce0088307060a 0x103c015800b103d))) (q (q (w 0x162c2c68a850822 0x23d44398be50952 0x1a04452891d10fe 0x16fc39587210e3e) (w 0x15143658bb50d5e 0x16c42d987ff0dc6 0x7ec5ff876904e6 0xdb41b8837705f2)) (q (w 0x1b2a0fdc4230022 0x96435282bb1612 0x1cc443b868705ea 0x3dc082849f1856) (w 0x7ec18383050872 0x441bb837106da 0x29437141fb88fa 0x7ec2d885b30ffe)))) (q (q (q (w 0x3dc21a41fb88fa 0x1cac2c78681055e 0xc1444585b910e6 0x1cc2139c1fb0022) (w 0x16cc37182730b62 0xdc41b681fb0bb2 0x13520fdc01106ee 0x9ce28485030476)) (q (w 0x1aa4166c6970219 0xd960d2879e85f3 0xdc40fd856f0d95 0xde6008837706da) (w 0xde420c84790d95 0xde600883070606 0x1b821dcc5af15b1 0x1b8206dc0db01d2))) (q (q (w 0x2ba074c06f00f2 0xcdc57040af80da 0x127e0ab89c887f3 0x3320dac3410369) (w 0xeec2194575892e 0x10d2300c5b30a06 0x2b62302c3b70776 0xad45c146079322)) (q (w 0x185e12084d48c27 0x4ea30dc4cf0265 0x4ba061c0bf0186 0x56c018412f889a) (w 0x4f417181448063 0xb8e0c1861a827b 0xc8a30dc48d0199 0xcec4214323892e)))))))) (q (q (q (q (q (q (w 0x15ee2bd85c08c43 0x5d2313c4650835 0xd43f0417581ce 0x5d458f81210836) (w 0x1eac073816708da 0x40421c4035979e 0x18a61d883ec82eb 0x143e28783350025)) (q (w 0xecc02d80c70aa9 0x277c13986050c02 0xcec2d88b2d09a6 0xdac1d983f8818f) (w 0x143a139c50304e6 0x2c9429c850392de 0x10dc59f810903f6 0x155609887830866))) (q (q (w 0x21d2300c1050ec9 0x2daa1b7c36f08e2 0x38c08c463581c6 0x18f64f489d48c77) (w 0x1c12324c4930ec9 0x2b5a325c1070202 0x136c3b2464d81ce 0x41421c464f8f06)) (q (w 0x16c419d862f0b4e 0x1f4c3d880408ca7 0x1a1c48e887f0ca6 0x1f6412c81c705ea) (w 0x1063ee813117da 0x197424085cb13b5 0x10232ec69d0d2e 0x2fda020c7650812)))) (q (q (q (w 0x77c5308aa10b86 0x1b6c39d82f505e2 0x1bdc37a869110ce 0x133c36e86f90de2) (w 0x93416a46619132 0xbd41788aa104aa 0x1be437a86910e76 0x10042aa424d8faa)) (q (w 0x13344b8850f092e 0xcac33087d109ee 0x4c43ea87c70f06 0x100c0fd45558812) (w 0x3dc0cb843900d6 0x111415782450e8e 0x1cfc348868105ea 0x162c26681a50bce))) (q (q (w 0x16c427b84fd0b26 0x162c27987a480d7 0xeb417c41978b26 0xb3432f42f994c2) (w 0xbd455085c304aa 0x1b7c369869110fe 0x95644c854905f2 0x133c0cb806b0fa1)) (q (w 0x1ec4126855504aa 0x8c3ea87c70fa6 0x1eb43b28bed0fb2 0x102409885b10082) (w 0x1dc3a340418fba 0x4242e7844103f6 0x2434569847d092e 0x9cc2d384330872))))) (q (q (q (q (w 0x1e0c020833b018e 0x4c45f687d90b62 0x1063b287dd0812 0x6b4531847d013d) (w 0x36407187d303f6 0x4144a186530f5a 0x5540ab87471362 0x2fb43ec85b10082)) (q (w 0x1d943ee84090262 0x6b452a863c8083 0x1ae4ea86f90d02 0x16c40208b770f9d) (w 0x1063ee84090262 0x1f74020864f0f95 0x42c08485d88083 0x12a417a407795d2))) (q (q (w 0x1bcc48140c78bd6 0x1b743e9410b8d02 0x1ce2098c32b0676 0x42e2f3873f0216) (w 0x6d20cbc65d0219 0x14bc59441b58b66 0x95624c8764849b 0x10d2139c3fb0865)) (q (w 0x41406642cd8c02 0x16c413942f98b62 0x247443f89f084e7 0x11f416644f38a8a) (w 0x15260ab88be89fb 0x17fc3e784830b11 0x1f6a2aac0410fb6 0x2a922a4c0410a92)))) (q (q (q (w 0x1f6c2ff86230876 0x15243e745d98082 0x192c3a385d30bb2 0x1e0c592826d04d2) (w 0x14b402087db0bfe 0x24745264269848a 0x10e419585b70e3e 0x180402087db0bfe)) (q (w 0x1043ed85ff0f5a 0x18b453e84748a93 0x11d602087db0bfe 0x133426985490fa5) (w 0x9a4331859b0b4e 0x22fc3ed42698a5a 0x45428145498082 0x1d1c3b283e90816))) (q (q (w 0x1f6c2ff878302ae 0x9a40b687cf0082 0x4140ad84068a07 0x11f42c287650ac2) (w 0x17fc25b84b10782 0x2742203c0410fb6 0x143c38283dd0632 0x11f43b2896f0062)) (q (w 0x1f6c2ff833d0f06 0x6c1d344b78082 0x2a3c25a8a750cb6 0x101c22b845b096e) (w 0x1f543e3833b0fa6 0x21fc48e85650bfe 0x1ca436d8a410e3e 0x1f3c28185490b7e)))))) (w 0x1043ed826902da 0x6e29684750f96 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8120885333),(2,67),(3,123709487833223),(4,87970997764231),(5,93694924242956694849757190),(8,163),(9,119860593524869),(10,68010157747890537482051728),(11,1531274456545533971),(12,119860593524871),(13,9335137994714666926132),(14,119860593524883),(15,657604719426961424),(17,16979255381),(18,1603340847749865477),(24,122060555935891),(26,136904298897592),(27,14094924823110485860390),(32,16711581748),(33,32040223973969267557703684),(34,1153060607929073883),(35,117661972979867),(37,32988905996308),(38,990895282853126277),(43,9445872502353861918882),(44,207273444778071),(50,9740317738225044078596),(51,92915846799445),(53,60480052568105),(57,9150598490336890830968),(58,1139548161390158005),(59,74357461301979073706451076),(69,139102516093015),(73,10000318548),(76,76472860044292305928315012),(79,62129319952422),(81,14647097636781151133702),(82,66528037625950),(83,571997214743712873732210040968),(84,1139543211977056432),(86,16980517089),(87,7674566198024459092103),(88,130857387474983),(93,9076879075184429351078),(94,1013430876330262687),(96,14906410425567597207584),(97,846764701010518156),(99,14094753684674505842736),(100,12081062043),(101,136900540366998),(102,1108007568822427798),(106,234198726703366148),(107,1139537711398125655),(109,963869836059918422),(116,963863238788849750),(122,118211795656837),(125,8782545832500836828512826727710760),(133,67077592113190),(134,108210888628097960200814670),(138,139103590523025),(145,56631157473327),(146,7637744768021773295752),(148,93090387433575947713003526),(150,8191340761509778415766),(151,995397782834733202),(152,108206793851776295720755252),(153,30528992813381748808515604),(154,135805055565988),(155,1108003719927685270),(156,1603411770545578082),(158,76170444013856571874508940),(163,123155302629472),(166,7637672709877039988872),(167,549707643026093256057979797638),(169,67103020796430335752716433),(181,51509734987502575367690101888523583492),(182,1139543212245655728),(183,1116991674373030036),(184,1153045214430617760),(185,11400551763843016368132),(186,1108003719927611539),(187,123709957972128),(188,1139543212379906212),(190,9187519001181854236820),(194,9445746397716005126303),(195,277330607474187983474303238160),(196,13577312605487772336145),(198,10773348923201055662084),(199,423371353878691860),(203,4259929636046356571905761915381018138847576130),(205,1139536614974202029),(207,810742502202318980),(208,1026915284316102788),(209,1026919682631049348),(212,8523395679381877997718),(215,81073589989720068),(218,1085494519158989007),(219,8228238769199743402124),(221,74357793383910848532627591),(222,95668787273862),(223,49183728018800916076889621381783896068),(224,139104932765880),(225,126455112851590),(226,126455716831366),(228,1950091627557437481),(230,262474421894836711190639460356),(236,227055661408278),(237,7527131865269501272196),(238,1031448570220429445),(239,1603336999258267693),(240,8120664112),(241,175928370339857),(242,123709488152735),(247,8302003196159423725700),(248,102266259734690),(250,210016855335022),(252,8191151593832687255694),(253,968354193227153521),(255,62129319952425),(256,27716730931),(257,125907370049669),(261,1842030525804879918),(262,17614319690372888063741565640026431525),(263,2150175606465360032561456914800686),(265,626470203840285498540880658594),(266,139100905914530),(268,3726512548007385628713),(270,1842034377115516977),(271,1067474069577007252),(272,1139542662422634677),(275,8523409190179820552351),(276,170427658133519),(278,15680227885003563122702),(279,127008962683049),(280,20804984885),(282,1121528814407360743),(284,1121523314164293729),(286,1396268722372886546),(291,175925014896672),(292,279807395833728110513388732462),(294,1085494519158907076),(296,1139536064882180192),(297,1612356293946564646),(298,1004420928296615988),(303,262463237744544753136515039236),(305,1026937277165666436),(306,76473745681695617137934504),(308,9335137994713391833140),(309,8892109854234201129096),(311,117108659896465),(313,1121518367436087494),(314,131953274978448),(315,123160269340830),(319,1612459097813557295),(320,1032519373351505834276999733268),(324,102266662445202),(326,886454532439467931273647169540),(327,1441181021038223381),(332,1387164214594281513),(336,1112492474403037348),(341,3023169),(347,262463237855265752722788368388),(351,8117414157133750100108),(352,1657386792527913005),(353,16912670852),(354,122060220457095),(355,1837678660996923463),(356,8191138083033805144206),(357,1121518367436087446),(358,999917328065265716),(362,3910984495093021786156),(365,136900540358806),(368,14765695172),(369,31133566403653505653219348),(370,8194856082979735404881305390972934),(371,1564830),(372,756685010942066728),(374,59152937974807478921969944492704645156),(377,279808000481105357465559973932),(379,66524480405536),(380,1121518367704539295),(381,508962286787223593),(382,139100570427539),(383,8449626707038980866180),(384,224307217989731),(385,887298196832829572),(386,896305396087570564),(387,950348591616016516),(388,15436906723),(391,76473450434699699634307231),(393,139102516609205),(394,1459221259950268420),(401,69219231389185426411004063),(403,127001713975383),(404,1026937276964839556),(406,139104932913377),(408,1468220762757849094),(409,9335088455119772754089),(417,1157563659410341984),(419,1035945575865442438),(422,15385071001762416369684),(425,279807698323486957053413761044),(430,139104060399804),(431,139104932995303),(432,1071983718196191407),(433,626472924587502962603959156904),(434,25301409886),(435,1720502064537452638),(436,15053020595190753755202),(438,923326993851793540),(439,68009641239055923724566661),(440,932334193106534532),(442,101165137297554),(443,986377388634980484),(444,80273342496881),(445,119860593524899),(447,16980287635),(448,1117016417478754424),(451,77380587633794102684196905),(452,463918595878305799),(454,3800484189479333339156),(455,1076480171736342663),(456,1153060607123661005),(460,16711999657),(461,1080994217999442092),(462,8486331023659071488016),(465,14905446626656480796713),(470,108211847827261846859669536),(474,139104932995241),(476,9187519004479382159494),(478,8818584112557280452758),(479,8781690632659352674449),(487,53332153114646),(491,6287809440369762416709180925820934),(497,8892253978219376681096),(501,7342533806949139546246),(503,127007485730952),(505,11363649242107861958661),(507,188022797295635),(508,8523422699331046203596),(517,13960265873),(518,139103657697382),(526,117112082899092),(527,15369674915),(531,1052320368465034735131619041318),(532,6490633543660572011995913267822624),(533,911200342696493398521629089825),(534,66527366266921),(538,122060220711062),(541,123709488226454),(544,981897982156111924),(545,114362498449553),(546,175929444540433),(548,13960265863),(549,135805055344773),(551,74357203016031898994720918),(553,1387141674538803220),(554,15369674899),(558,170427859460137),(561,13960249489),(570,9335137994715606450228),(575,8117526762517664358547),(576,14610298741271156064322),(577,9482765963555997745204),(589,981899629007347752),(590,130857387475110),(591,1441205211099373585),(592,125906229469331),(593,1108012517094113391),(598,62125964107796),(599,1153060607929016527),(611,77380587629366377950445736),(616,1108009217821393103),(618,131957436039342),(620,207264854761513),(621,139102516428959),(623,13134536697925339521029),(624,139102516477992),(628,9445872513349314060436),(633,227056735281222),(638,968382783616180276),(639,65894242622850078675615876),(640,53332152852502),(641,9335137994713390809121),(643,1032478566496729694434828591136),(645,1026937276561793160),(646,9076870067984168173734),(647,981902929958592674),(650,139104328786032),(651,8117526748224013197460),(652,77682818994189793674821800),(653,20804460563),(654,132505782591621),(655,76472675441733133778714769),(658,378315014492176388),(660,92368641335345),(661,32947139744644019507281964),(664,1085493419445756077),(669,228705331224617),(670,25300475926),(671,138554573168781),(672,1135037413527748780),(675,9076870067985174610088),(676,98959536554016),(681,13288669265),(682,9335038888578990735412),(685,1153045214095073440),(686,1139543211977121952),(687,131957436235982),(689,17181909207),(691,68010121102126211715580016),(692,87421241950353),(695,9335034403677772824780),(698,1108005919286091926),(701,1121531563320647889),(702,8781690632659889864870),(704,8449608703087040037028),(705,277332120402588641210264829996),(707,990909025943101573),(708,1153060607929049303),(714,77380587570808036982833302),(715,140754468692149),(734,981897982156013608),(737,210014305001551),(742,98965240840208),(743,62128917299217),(747,210023566991510),(752,1139533859148005463),(753,138553096519884),(754,15503482966),(758,14094924821460748582982),(764,101167217770646),(767,1139528365549494324),(769,1769950938648330244),(770,131406069620886),(771,9076838540037124849815),(772,1751958533056086060),(773,1823994134176776196),(774,3318039),(775,1842008532686258180),(776,7748447747163028619411),(777,99517144940692),(778,1153054011731837073),(779,131957436039311),(780,3547445),(781,1108009218089869462),(782,139100570427556),(783,3318025),(784,1085494518890553540),(786,1769972931565568044),(787,120410819149972),(788,8855446084306689687696),(790,125908847091925),(791,1121523315976626344),(792,262470492037476332793191841836),(793,3350807),(794,10738647173),(795,140212952245581816821388027966459117453318),(796,1121523316177952936),(797,87970997665925),(799,3318049),(800,1657386792661942313),(802,1157562007659872340),(803,9335115471767049961634),(804,1013432526134738996),(806,1026929576691957892),(810,1337622421817655328),(811,3481897),(812,3547433),(813,18611342099260499994968268333337944110),(815,1783483730447679532),(829,3137847),(832,3547447),(834,1139543212245655733),(840,3547457),(841,3252549),(842,139104933036273),(845,9297987763452651929732),(847,53175367061162516977590561641689399302),(848,1657386792527724585),(850,756685010740740136),(851,1121527164602957921),(853,15200626083974212878353),(857,16711999669),(861,3514709),(866,69288037731723697135179020372218626054),(869,138548264091780),(870,1139543212245418148),(871,1819512527668027438),(872,1080944183911415920),(876,227069955784726),(877,3514721),(878,1612350795918647366),(880,963850593599782998),(882,1008886589873487968),(885,3481957),(889,3449191),(890,3481959),(894,32946918338680239438708780),(896,138553566380241),(897,3689691126247949647876),(898,810728206269186100),(899,1035947774888738918),(903,34156213174254881468710950),(904,3481969),(907,1860053722890649650),(913,8120664096),(914,1139534415078768788),(919,8412544059460740628628),(920,1117012568181407864),(932,13960265897),(933,72845455265533977341075592),(943,15503909011),(948,10134519894),(954,1333091880732368901),(958,130857387729111),(966,66524480446484),(967,8120606758),(975,25300811814),(976,67077121941551),(984,1080990366486618164),(996,9445818456959444811983),(1007,1008928925903593630),(1014,1121499673456427141),(1016,1121499673456427156),(1017,139102516822212),(1018,1387164214124453908),(1019,6896281739058667973788143892611076),(1020,1139548160517439581),(1023,1116972980930379896),(1025,15384967400829514850324),(1031,175925417607213),(1039,234199826416320516),(1046,1040453574143418518),(1064,138548264116356),(1066,1135006621900021892),(1070,12618036870511105556559),(1071,1139548160517644476),(1074,25636356179),(1075,3416421),(1078,3383639),(1079,3383607),(1081,210014909112423),(1083,27716730902),(1085,138003474981012),(1086,20804182038),(1087,3383679),(1088,116558367064148),(1089,1067469667436363860),(1090,120960709206212),(1091,1612349146651205702),(1092,3137913),(1094,2629753),(1095,1153045213625295008),(1097,207264854622249),(1098,2271904730338006202848682145497134),(1101,495449291633590304),(1104,132506654990502),(1105,2548021),(1106,3416405),(1108,1108012517094514854),(1110,127008023134358),(1112,123709354033357),(1114,544991083806138388),(1115,9224493560170953719986),(1116,118209647952019),(1117,120960574455955),(1119,8120565792),(1120,463926292661051433),(1121,60479448154144),(1122,2629943),(1125,855771350710796430),(1126,120960574922900),(1127,999886538786652302),(1128,139104932995256),(1130,169328347742228),(1132,238071984275478),(1134,210014304976943),(1136,968383332164452484),(1137,5132068672287477190466749028532369),(1138,120960709206164),(1140,25636380763),(1143,11275608104),(1144,963872030854643752),(1146,210014305050718),(1148,3468379744108309454855),(1149,13758939272),(1150,3416373),(1151,9445872508950931939516),(1154,25692699239112873404039188),(1160,1319008),(1161,101165137199200),(1162,2292187139941215097370564656316460),(1163,1657386792527462447),(1166,3383655),(1168,9445872508952140095696),(1169,25636356147),(1170,9335052421375286984858),(1171,17181909161),(1172,9445872500154973159629),(1173,1139540462862303411),(1177,32988704538646),(1180,32988704587808),(1181,27917778976),(1182,270245118056071188),(1183,32988905865236),(1184,14295867540),(1185,87970997764241),(1186,16913195159),(1188,1121512867863625780),(1189,118211392823431),(1190,138549807210581),(1194,125909249728676),(1195,1540284404713799750),(1198,8120942630),(1199,67076517937190),(1202,3449129),(1204,169328817643556),(1206,117658348167263),(1207,139102919516319),(1208,139103590695117),(1210,20804182054),(1212,15101304990),(1213,13134545706772720951337),(1214,3514711),(1215,125909249466501),(1217,9335160511064878760114),(1218,17181909223),(1219,13134568224770857803817),(1220,1540282755446382662),(1221,1153060609606721597),(1223,101716705206406),(1227,1531305793096949828),(1229,10920981453922841731110),(1239,1139532215585407016),(1240,16712122537),(1245,114358941237381),(1246,2064545),(1247,12349341829),(1249,98967322140813),(1250,1026937272400904263),(1253,16712122549),(1254,8302025743298779676831),(1257,11474338740140002156585),(1259,139102651064468),(1262,463924093772152873),(1263,1121523316177813670),(1264,127008694296791),(1265,131957435981998),(1266,33551491928950896100589612),(1267,1067465824917815432),(1269,1657386791655301168),(1270,828761849185173637),(1271,1657386792527913008),(1275,1153045214363574432),(1276,101165808402565),(1277,16711999672),(1279,1035945575193837702),(1280,9445872508951535780027),(1281,9076838540037124849811),(1282,9482765990501683798180),(1285,1080990368634101844),(1286,1108012517093875847),(1287,127008023093384),(1288,1022420481855627428),(1289,1022418282630906004),(1290,1013430327111630998),(1293,3375225),(1294,127007552766087),(1296,8117414159882596286597),(1297,6641544024097335312436),(1298,8781650092015765151889),(1299,1135039057156775977),(1300,130305886814344),(1301,9224385468831423414426),(1303,959382179284066437),(1305,77380587570812985120686244),(1307,16711868600),(1309,118209647992979),(1310,1387164214124494893),(1312,1585320401255964704),(1315,120960574963893),(1316,139102516822197),(1318,1612345298024710185),(1320,9150589481488032718968),(1321,108208011408953200419414117),(1324,936845490254913669),(1325,1531345375045763092),(1329,122060220391559),(1330,680096876355780640),(1331,120960709206197),(1333,968387732626989206),(1335,74961333834901890245099640),(1336,210014908588079),(1338,210013029539887),(1339,3129451),(1341,210027525054511),(1343,123709890871443),(1345,175929444237353),(1346,1612345298024325127),(1347,1026940575633997924),(1348,544994935318528068),(1351,25636356155),(1353,72544293960510362747142292),(1355,108312969494662),(1357,132506520756388),(1358,127008023158934),(1359,118207567093831),(1360,25636487227),(1361,2941049),(1362,9335065932723052249140),(1365,981902380337037398),(1366,216195324652552200),(1367,7748142940296344128765738736795692),(1368,1139547059999326328),(1370,170430141087763),(1371,122060219670551),(1372,127008023117960),(1373,1117025213370474616),(1375,2941239),(1376,24092491814),(1377,14942340134597927993410),(1378,123314344747336099095494722),(1382,32988905996310),(1383,13758505093),(1384,127008492937366),(1386,113812742217864),(1387,1026937276561686660),(1388,9076838540037124849798),(1389,8855446084305950998664),(1390,981901280825409620),(1391,13960265861),(1392,1026937277233332422),(1394,1333122117772058660),(1396,8523395679379461947524),(1397,8117490733720645304465),(1398,72845455265533977341075596),(1399,131957436063918),(1400,123709958095056),(1401,1468220762757849127),(1402,170431214927919),(1403,138555108810837),(1404,202317723697199),(1407,828761847977091205),(1409,1153045213557817503),(1413,101167217770629),(1417,1914091971422060592),(1418,968375087102427283),(1419,950348591616041092),(1420,828750303037816967),(1421,13577312605486631493677),(1422,118208171401311),(1423,101165808386183),(1425,92368977051688),(1427,129757876101284),(1428,129757876101316),(1429,1108003720128938134),(1430,1121527164602982497),(1434,140754468642997),(1435,8120582166),(1436,8120606742),(1437,633901773527669423098173849748),(1438,169328817643540),(1441,120960574963845),(1443,7268863942938726662278),(1445,140752589668572),(1448,101165808402567),(1453,1153054010859307228),(1454,14765695109),(1455,127008962543780),(1457,1031427680908943508),(1458,139102651064525),(1459,1013431975909367967),(1460,87970997739653),(1464,130857387704535),(1466,1013430876867518624),(1467,139104933036257),(1469,1040449725517054102),(1470,8707894651362471149736),(1471,125908377288852),(1475,16711868585),(1476,127008023019656),(1477,1085491220020125855),(1478,15089819494550180372486),(1480,1121518367436087431),(1484,14765711573),(1485,136905708413153),(1486,136905372737751),(1487,8255381526),(1489,828750302433935505),(1490,1139543212245663908),(1496,16980287698),(1498,16980304085),(1501,968387732627292295),(1502,1657439573716639854),(1503,21476286524),(1507,3579060210199834181654),(1508,8120582182),(1510,1008893737839919200),(1511,139104932864184),(1512,3579060208550566739990),(1513,17181909173),(1517,1139548160517742780),(1518,1657386790648406055),(1525,1585320401457225760),(1526,139104932995287),(1527,136349442162808),(1530,508963389520461862),(1534,210014103674967),(1535,1008926177124515936),(1539,11363649242107862130708),(1540,1387164214124421140),(1542,262474118076930293647676858374),(1545,10134429749),(1546,101165808402579),(1547,101165808377992),(1548,170431214952489),(1549,2251602510973310830817941712748588),(1552,163284389371945),(1553,463926290513526825),(1560,990895282853240979)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2692196 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x196c1ab83c50b99 0x2fac25a8a750782 0x1f1c00d84fd151e 0x15242b285ff0faa) (w 0x1b6c520871f10fe 0x1f3c28185bf0e52 0x11d43e5826902da 0x1ec200dc0410fb6)) (q (w 0x1d920b6c5430efa 0x1043ed85ff12de 0xe9e082856884d3 0x1043ed816d0bfd) (w 0x8ec284416d8036 0x13542d9833b09a6 0x7d421a44078abe 0xcec27987d283eb))) (q (q (w 0x17ac23e81f50656 0x5b42db871f10fe 0x1f6c2ff801b0fb2 0x21bc36c401b8082) (w 0x1f6c2ff843501ee 0x1043ed8a1b0082 0x2a8c098416d88fa 0x6c3e885ff02da)) (q (w 0x17aa098c0410fb6 0x1f6c09885b91112 0x2c43cf41318082 0x4c43d8833b0a86) (w 0x1f6c2b285b90bfe 0x2b443d840b18082 0x1f6c2b285ff0262 0x5b6058847d0082)))) (q (q (q (w 0x3dc15981a50af9 0x1a04058847d02da 0xcec2a185b90e56 0x17fc2b281310f62) (w 0x2c5a058c0410fb6 0x1814512413180f6 0x7d61b587de82db 0x23618d808d073d)) (q (w 0x2abc32d81df05ed 0x12c425a8459151e 0x13ec115814f08fa 0x21fc36d8887075a) (w 0x1c7c3948867123a 0x1f3c0ab85b70e42 0xcac3ea87c7139a 0xcec3e984cf066a))) (q (q (w 0xdf43a3801b0fa2 0x49c0848b650f96 0x14cc23d808d0e0a 0x143c05887d907ba) (w 0x17fc19e878312de 0x4260ad80410fb6 0x120c1f28aa50981 0x77e05887d90f9e)) (q (w 0x1eb2084c1090ec9 0x1f4c19585b71126 0x1043ed85ff0676 0x161409c81e68637) (w 0x69418d826d0102 0x247444384fb0a86 0x16dc390871f10ce 0xcec3e984cf0656))))) (q (q (q (q (w 0x1f4402087db0bfe 0x1f6408483e90036 0x19240ef401b8162 0x1f6c2ff87cf06d6) (w 0x12bc22040818082 0x2c424185550102 0x1043ed85ff0f9e 0x1cac34881e28103)) (q (w 0x2bc51181408213 0x4243a3808902ba 0x85415f4139859e 0x5740578aed0e0a) (w 0x4e424f87470112 0xf743c1847b011a 0x1a4405887d90a66 0x1f6c04085b70e56))) (q (q (w 0x1d243d687650082 0x6c05887d907ba 0x20413484408103 0x17fc00d82cc8103) (w 0x17fc12a80410fb6 0x6e04080410fb6 0x28ba040c34516f5 0x3ac2c340b181d6)) (q (w 0xb2c05f830481d7 0xbd205fc2731722 0x2fc4724139840e 0x1c3a05fc3fb1686) (w 0x77e2a2810b0b16 0xdba103c23f09a9 0x3e0b3800f01c6 0x2ba10ac2bb0f89)))) (q (q (q (w 0x69425140af87be 0xa5211fc1d50ada 0x19c443e823d0172 0x1c0a12ac27b0cfa) (w 0x9a62098411070a 0x260a139c3790da1 0x8c3da42bf8802 0x8c41142cb8f66)) (q (w 0xc0c1aa42cd9026 0xf741ac431b860a 0x2f221c2c31706df 0x16c44e543ad8b1e) (w 0xbe624b82f887bb 0x13a2026c1650099 0x100c0ba44138be2 0x1106288852a82eb))) (q (q (w 0x160a03bc5b300ed 0x9ec14644758a26 0x8be1178332851b 0xfe2199c37b0acd) (w 0x14005436b86d6 0x4f410b81448017 0x87c09e42179386 0xc64126413d8a7e)) (q (w 0x11842478184849b 0xdee0098272830b 0xcca1fcc12b024e 0x18840da89e10632) (w 0x25ec41441b58aca 0x8c4044333904e 0x14dc1cf44839032 0xb7c0a2408f811e)))))) (q (q (q (q (q (w 0xc84273439f88e6 0x40408386e4893f 0x16cc26988a8895f 0x2be04480ae8963) (w 0x22ea25bc4611695 0x22c40540e181c2 0x124c3b944c18046 0x1c1c247877289d3)) (q (w 0x17c42398171098a 0x5c640d84c1108e 0x12ec02283d10e0d 0x211c2f8839102e2) (w 0x206c011880b0982 0x132c0af8772808b 0x211c23985f1008a 0x13a4022c81b0982))) (q (q (w 0x1c1c1d781e482e3 0x1dcc0af896f0986 0x1c1a1c8c04508e6 0x1141c88491091a) (w 0x1dcc0af8176808b 0x4b2022c04502e2 0x19c40a412d82b6 0x30840d6899a80cf)) (q (w 0xe4623885e282e3 0x19a25dc0ff0ef5 0x20943e28853006a 0x1dea033c215146e) (w 0x123c25b44c582c6 0x12541c844b78e02 0x12dc26584c9091e 0x4fa1c8c77b02c6)))) (q (q (q (w 0xf441ed80e307f2 0x3fc3658acd059e 0x9642fa80f70206 0x12f403384a50686) (w 0x76a1fcc391097e 0xb3c4678141013a 0x33c025812b025a 0x2600a86cb0012)) (q (w 0x24006812b029d 0x96438083db07ce 0x12f403384a50686 0xfe41c884bf0972) (w 0x2152004c77b07a2 0x5608f811b13f2 0x1dea04ec0410572 0x12ec36541418206))) (q (q (w 0x50615c81411616 0x2720a7c9451049 0x12fc00480410282 0x50402040098722) (w 0x9244c3409d82ce 0x1224245883f05f6 0xd64217830b0642 0x1b2c56f807b0656)) (q (w 0xfc43bd810301fe 0xb440048801104a 0x19c1a18259159a 0x19fc4be867910ce) (w 0xe4407b809d10fa 0x109a04ec945094a 0x6b412c81df0a42 0xcfc36541418a8a))))) (q (q (q (q (w 0x18d408c835701b2 0x29fc618877a83b7 0x18d40ed80710d96 0x20fc1b58219059e) (w 0x24204806704b2 0xd0c0b3827b013a 0x85a0efc4a50722 0xd2419b8b5f14fe)) (q (w 0x1c408986cb0772 0x171426981dd03b6 0x19c0e385af03be 0x59c145809d0012) (w 0x19f40a0883e8013 0x244248c191182 0xe44252834300ce 0xae426280148013))) (q (q (w 0x2604e80090082 0x308c424870102f9 0x169c1fe84e5107e 0x11b420d813d042e) (w 0xae43ee816701ce 0x9640048815006a 0x12941c883430bea 0x1aa004c067038e)) (q (w 0xe5457040158a8a 0x5dc2874035869e 0x19e0958a2a8083 0x16e204ec1d90e3d) (w 0x21c13541098212 0x4f60048af68227 0x2bdc09e85fb1309 0x7320a0c8490aca)))) (q (q (q (w 0x5ca0e6c85301a6 0x73448282950622 0x1f140d689d3156a 0x5ce1f8827b0712) (w 0x2ad40e9802704d1 0x19cc43786570d76 0x241414a866b0ce2 0xfc413d8389035a)) (q (w 0xf3432a81d0804f 0x15a43ae8a2702ae 0x4f441980f70ef6 0x6ba0e6c5650f8a) (w 0x6be0e981d104b6 0xac442e8ac50399 0x6bc328886f10da 0x33c06980d1171a))) (q (q (w 0x20044298173004e 0x5041c487c5035a 0x4f441987dd04f6 0x1a1c147417387e2) (w 0xab433c886f0d8a 0x20040c1827b04b2 0x9ec1c481ad01f2 0x6b45e887c507e2)) (q (w 0xfc409e883304f6 0x1f740a081730f8a 0x4f45e388328283 0xe2431b4173835a) (w 0x20040b980f907e2 0xd3a0b9c27b0306 0x133427d832b0af6 0xc2c27384eb026a))))))) (q (q (q (q (q (q (w 0x25f442e8ac5081e 0x19f433f88a50dea 0x5cc5c68c190cf2 0x214c0bd8183107e) (w 0x50442c8af71002 0x9ec1c487c5035a 0xfc409e88330fba 0x34c30583a2826b)) (q (w 0x195c148829503a2 0x214c33c867d11fa 0xe243e281ad1002 0x4d41f887dd04f6) (w 0x5ce3ee87c51832 0x2ad406889d3004d 0x1f140d6813502e6 0x12141fb40278fba))) (q (q (w 0x34414a866b10da 0x4d613d813d1066 0x5ce09e84851065 0x12741a785771309) (w 0x19ac43689890656 0xfc448282950616 0x21240b98af704f6 0x12742a18bfc835f)) (q (w 0x21b443f89890656 0x7360b9813d1066 0x73433586cf0521 0x182c0d2827b10a6) (w 0x6ac0d381af01a6 0x212409a8801034a 0xe8c0e841a78fba 0x19f447e86570522)))) (q (q (q (w 0x34c30582ad0cf2 0x73613d880110a6 0x195c0e9806306a9 0x6bc18586710472) (w 0x69c0e68905052a 0xfc447c8af7026a 0x9c424817304f6 0x1f143ee814110b2)) (q (w 0x2c9a09ac13d1066 0x60c41f8b2d046a 0x9c424813502f6 0x20cc3ee814110b2) (w 0x9e3e28af7027a 0x212457b85af1396 0x50603d8850826b 0x18c0aa82571559))) (q (q (w 0x15a408e811b0eba 0x1f1409a81ad01ca 0x3dc0138af70572 0x4f441983cf0ef6) (w 0x16ac4f64027929a 0x181c21e40b18162 0x4d620085b3092e 0x1b2a09ec33b0815)) (q (w 0x145a0b9c1070202 0x58c07687ab08da 0xb0a0d3c8330ef6 0x3b408d81210162) (w 0xffc09386108163 0x3b607681190282 0x414412809d0b7d 0x216c0d380ed01ee))))) (q (q (q (q (w 0x26f43bd80b10572 0x2c60aa82f6813b 0x27440a8027029d 0x5062bc8b7081db) (w 0x9c41289450c25 0x53e072809d102a 0x21220d3c10716a1 0xcec28641af9126)) (q (w 0x150c42488ad0b66 0x1e7c2f581a5035a 0x6ba0e6c71f10fe 0x11f421a832b0676) (w 0x9c41280ed039a 0x20540a787c50b72 0xae42fc40ed813a 0x20944a280ed10b6))) (q (q (w 0x26f404e8815004e 0x3b62678a88813b 0x42a00dc01b0fb9 0x57c447414f835a) (w 0x7361c984ea835f 0x74e19e807f07d5 0x3242d641d9886a 0xac18a4047808e)) (q (w 0x224c55b82b28193 0x76e3958681035a 0x1dc15e80790c75 0x248203bc227020a) (w 0xea427b41dd8be6 0x6b41d6810a83bf 0x32c0b0874e842f 0x205c07b844512da)))) (q (q (q (w 0x20942c785f1055e 0x19f439d887311ea 0x2ef41ab40cb8d1a 0x1b740d2832b03d6) (w 0x32c37a871109f2 0x1ac3da80830b8e 0x6fa035c4cf0a8a 0x259415787750172)) (q (w 0x1a24345886f069a 0x2e613d82590d0e 0x75c0d5802500c9 0x95432b86eb03a2) (w 0x60c3f180b905ea 0x864367860d0c3e 0xbec40e825904f6 0x1b3c30f8064804b))) (q (q (w 0x75c17d827b0432 0x60c12c81d10356 0x8f445183f280cb 0x195c03280030eea) (w 0x1b3c306818304aa 0x207412c827b0432 0x23a4124406585f6 0x230c343854b10fe)) (q (w 0x148c561806505ea 0x86416886cf004a 0x1f8c40e827b05f6 0x150c1df402584b2) (w 0x2e6269853080cb 0x32e04580011011 0x2a1a0dfc5f31251 0x57405742278762)))))) (q (q (q (q (q (w 0x8d60388b18815f 0x205211cc0d904e5 0xbfa12ac825004e 0xc745bf89550076) (w 0x9a6003827284b7 0x8b2033c48f00cd 0x8a42a881b104fe 0x6c453d822c84d7)) (q (w 0x9ca114c2290aa2 0x8b631a811900e2 0x9ca13fc4691199 0xa3e5858b15034e) (w 0x1daa158c1f30a81 0xbde3b682c38046 0x205a17fc4c11035 0x32c40c43158bc2))) (q (q (w 0x13540f98b7c8197 0xc9619280128687 0x205a1a4c0091065 0x2b0c060434d8046) (w 0x2d7407083788183 0x10e40888ada869f 0x18bc19d85a70866 0x56c3b6436b8b5e)) (q (w 0x4be097813a86f3 0x4a1c4c5a71159 0x16121c8c47108c2 0x6f64c781bd0562) (w 0x2bba013c023004d 0x8ec02983570aee 0x14e26989df0772 0x8ee2d38a0d060d)))) (q (q (q (w 0x4645b48069060d 0xe5611280fa8563 0xa54005c0490015 0x1a0430c887d12ea) (w 0xb4c17943a384f6 0xcb619683488753 0x9ec157800b0559 0x6a21d6c6810017)) (q (w 0x21f44ba80f7034a 0xee6082876e8353 0x14a1a6c34d100d 0x134c2d7854713c6) (w 0x9ec0e443bf930a 0xf3e4e5801a8393 0x2ec4010823b0231 0x1dbc073847908fe))) (q (q (w 0x21f44ba825f01ee 0x272c00d82d105a6 0x16bc011851b100e 0x8ee167882b000a) (w 0x134c2728521047d 0xa54413817b0396 0x2ed440380a3180e 0x25d422e80490cbe)) (q (w 0x9ec16882d310fa 0x8ec40b83dd0036 0x1a0441580050b5e 0x1cec38886190cb2) (w 0x1a4412c82f502aa 0x8ea0e5c7b70e7e 0x174303423b9222 0xe404883070562))))) (q (q (q (q (w 0xbd40aa8145043e 0xe5c11d886f0d0e 0x10842d185a710be 0x39c23c80e11762) (w 0x1edc2d78023100e 0xdac40b4091859e 0x169c0dd421f80fe 0x51c040c081068a)) (q (w 0x18d4574821f0232 0x205c2d785c50772 0x1a1c17a81550122 0xd7c417825910de) (w 0x9e43f641bb8f6e 0x12bc43e82af0036 0x204574421f81ee 0x55408c8635028e))) (q (q (w 0x1a240eb82f500c6 0x301c33888fd0cae 0xd7c41782590306 0x16bc4e5801b04f6) (w 0x3340098ae88103 0x17ac5be847d0a72 0x2ec1a0854303e6 0x209c26989df0a0a)) (q (w 0x2ed440380a30102 0x117432f81a50356 0x6c16882d312ea 0x205c0dd821f1396) (w 0x16bc16781cb0122 0x20bc12c882b000a 0x2ca2040c7b706be 0x2ba41928bff0a72)))) (q (q (q (w 0x6a410f8341019a 0xf742e0801b0a32 0x17aa048c4d30b5e 0x35a05dc1a50946) (w 0x25d20a3c5af1396 0x24400d847d0176 0x134c0a3881707ba 0x1a1c43f886f0b5e)) (q (w 0xd7c417825905de 0x6a048c7b70102 0x209c14c80bb8d66 0xbbc34488fd0122) (w 0xd7c41782590102 0x441cc83490f6e 0x1fc5c44081865a 0x12941cc89fb06d6))) (q (q (w 0x44421c40918102 0x18bc19d8a0f0b4e 0x11240de41118b5e 0x155c1e983371142) (w 0x6ee0828a6a828f 0x28720dec3fd0c4d 0x1fc400d41cb941a 0x87e072801a83af)) (q (w 0x39457f8b1f03f5 0x18ba072c2b9162a 0x134c4b841fb8712 0x8fe1af83428477) (w 0x8fa12fc1e30e99 0x8fe26985af1396 0xa662f183630add 0xa644b8824d0bf5)))))))) (q (q (q (q (q (q (q (w 0x18e44c28053076e 0xe642d784d3165a 0x1dc214cc081094a 0xac6011880909b6) (w 0x272c14c883f0022 0x89c21943258b5e 0x4441b585a70816 0xc9440c862f0676)) (q (w 0xa6441f835f13f6 0x12941cc85af1396 0xbe43b842278102 0xac440c4299844e) (w 0xa66008883f0532 0x9da12dc3fd04b5 0x249414480c51196 0x11c10384a5116e))) (q (q (w 0xdcc11f85d50ba2 0xefc12081fd130a 0x272c12d825506be 0xe642d7822709a6) (w 0x3160408299165a 0x127c01d89c30285 0x17540628405060e 0x174411f8519008e)) (q (w 0x272c19f825b04aa 0x442d7898500a6 0x134c11383730732 0x18e40408299165a) (w 0x6a01dc3990532 0xf24106404781ca 0x9242c5857309ba 0x1c4447485e9151e)))) (q (q (q (w 0x15342a5887f10ce 0x1a1c344868d0a26 0x96400282f51186 0x1ed4012882080a7) (w 0x641d986a6818b 0xd3c2d3831702fa 0x2ec417080e7037a 0x1a5428a808108f2)) (q (w 0x51c2f140e58b5e 0x135c07381bd1282 0x39401d85af0b8a 0x261407285fb0732) (w 0x7ea072c081094a 0x3941cc8255128a 0xa44451887c828f 0x238c08c82cf01ee))) (q (q (w 0x174413d816500fe 0x55c029417d88ce 0x8c24286450e9a 0x12941b580c50596) (w 0xd7c072803b0102 0x26141cc85af0b8a 0xbcc32241fb828e 0x8c5fe837d101a)) (q (w 0x23a400280c50ade 0x4440098ad6818b 0x25a416880c50676 0x1a0447e873f147a) (w 0x46407b887d0cf2 0x39426b808102fa 0xd7c4c2803b04f6 0x7ec0b2807f07de))))) (q (q (q (q (w 0xe642d781470b8a 0x1fc08780a68103 0x10cc23381b6814f 0x169c56b85bd0072) (w 0x18bc19d81110122 0x29c04081830596 0xec26b801102ca 0x1fc1f7835f01ca)) (q (w 0x16bc0a385c503f6 0xd5201dc0bb0732 0x13fa040c33f141a 0x641bd40918026) (w 0x6404840a7803a 0x119c23d80a68123 0x316168893c8177 0x3964038027102d))) (q (q (w 0x29a088c1cb15b1 0x17c4493414787b6 0x12640b6417d8012 0xaec035416d8a1e) (w 0x249c2fd8b870046 0x2d720bec56502fa 0x4143b141b788f2 0x81e5e9801a83f7)) (q (w 0x4ce188818b0265 0x1ed20c5c3350375 0x1d8a0ddc7c30002 0xcd45dd420d800e) (w 0x8fe533801a844f 0x90639588d90e3d 0x6a0f2c1e50ec5 0xf840df40f381e6)))) (q (q (q (w 0xbe40c585bc837f 0x16f42878a6a8493 0x6a12dc77f0aea 0x29c42b84287850e) (w 0x22c40642998a9a 0x13d44ab42b190a6 0x2a72165cbfd10ca 0xb7400d42e1820e)) (q (w 0x6660cc801a85bb 0xa220c8c1910035 0xae400d42898516 0xa96152801a8573) (w 0x6a151c2a30035 0xaa400d42a7854e 0x3be077801a8553 0x6a06fc0df0035))) (q (q (w 0xa7c00d429d853a 0xad615a801a853f 0x6a0c9c1930035 0xb5c00d4285850a) (w 0xb6616c801a85af 0x6a0cac1950035 0xa2c15e419d833a 0x67e145819e857b)) (q (w 0x6a0d1c28b0345 0xb7c00d429b8536 0xbce508801a85bf 0x6a188ca130035) (w 0x28ec00d43179492 0xcb6585801a864b 0x6a1a0cb630035 0x2d1c00d407580ea)))))) (q (q (q (q (q (w 0xd1645c801a8687 0x6a1a7c72f0035 0x128400d40f581ea 0xd8e342801a86bf) (w 0x6a1b5c5970035 0xa8400d4373966a 0xdee30e801a8543 0x6a189c3130035)) (q (w 0xbf400d419b8336 0x996145826485fb 0x6a1c4c97f0035 0xa2c06b40998132) (w 0x886110801a81af 0x6a0b7c28b02dd 0xe7c00d439987ba 0x27604e801a873f))) (q (q (w 0x6a147c28f0035 0xa2c03b40db81b6 0x2e605c801a80ef 0x202a00dca470035) (w 0x36a145c8130076 0xede08d811f00e2 0x206a161c08b0585 0x51a011c28b0046)) (q (w 0xb5c153414787a2 0xc9413442d7850a 0x27dc03984ca84d3 0x22c2039c55b0702) (w 0x285400c438187f6 0xc0c083833d0876 0x2d7406e80110832 0xfec20d838107f6)))) (q (q (q (w 0x11bc28740dd88da 0x164c526438188be 0x1df21dfc91d055a 0x124c03b43db880e) (w 0x167c15240778076 0x4be097814487bb 0x51618c852f09c5 0xf8603881070231)) (q (w 0xf9e07180d906d9 0x15a4231831f0ed1 0xc7e3a780e707d2 0xfae2e085ef1049) (w 0xfbe2c78ac104a5 0x42c1f8c6f504a5 0x42e4ba85450cfa 0x208a0a7c545029d))) (q (q (w 0x1da416d43f3876a 0x5f440c844b0eda 0x208c01d881b1362 0x5f641283f31042) (w 0x2084117806b1031 0x20940be8805076a 0x208c15d803b1036 0x25ec015828c80d7)) (q (w 0xfaa0bec27b180e 0x1bd40be881904ca 0x208447e88670cae 0x25d408586790cfa) (w 0x208c01d881b035a 0x1ae412806b0f6a 0xde41db832d0ed1 0x1ae411806b0572))))) (q (q (q (q (w 0x1e3a117c3f10cf9 0xa1c15142658456 0xb6e10f8120851b 0x22fa196c21f0681) (w 0x1b84038811702aa 0xa8c0ce82870ed2 0xb3c035821f0552 0xde60ce87688683)) (q (w 0x25406d82a9022e 0xfa40b0807f016a 0x96412b88210e9e 0x1db41678341048a) (w 0xd0419687b48683 0x9140f6432d859e 0x3a60ca835f01d2 0x3a419681e100d5))) (q (q (w 0x786006876881d3 0xa9413c80f7166d 0xde403581e101b6 0x78619682f081b7) (w 0x87c06d81551745 0x95c17740db83c2 0x1ed419680db0e9e 0x36e035888d01d2)) (q (w 0x20ca074c0e716fd 0x4c41ac41e188da 0xcb618e8455083e 0xd541c983af0121) (w 0xff42d3831d09c6 0xcb422a841f0262 0xff404840e981d2 0x13843e2409187fe)))) (q (q (q (w 0xd061688452865b 0x16843b189710491 0x9c3da85210bbe 0xb3c3e2832d0f66) (w 0xc6421f85bc8493 0x102c1ac8429066a 0xf241e1807f0732 0xd7e1e087af0f7a)) (q (w 0x1edc2f881690995 0xf0429482eb06be 0x1f14124856b0ada 0xcb43d980270f6a) (w 0x11c1d68b3c82d3 0xbbc178852902aa 0x1ecc01387b502d2 0x6c43488619065a))) (q (q (w 0x1cfc39d8711013e 0x2943e1854511ea 0x1f142f784c6808f 0xa4a04fc0470f82) (w 0x177c16782df075a 0x21fc2f489230b92 0x16ec395871f0c32 0xcb43d980270f8a)) (q (w 0x27c3e187c50a5a 0x1ed2023c0470f82 0xcb43d9809f804e 0x926082825a82d3) (w 0x6ea102c20512d1 0x6ee19687b30076 0x27840da81470221 0x44619d85b309a6))))))) (q (q (q (q (q (q (w 0xfb20dac5b31405 0xecc28e8033039a 0xc8456f83550936 0x2041c781ca839b) (w 0x134c0da81cd0d4a 0x44419d877d0b66 0x11c3dd81bb0103 0x4d609a87628223)) (q (w 0x134c0dd833b0222 0x4d2023c0470f76 0x206040833b09a6 0x151414c8bdd04a5) (w 0x1c4438f887f123a 0x4e439141118e4e 0x16840a28248826b 0x1f1429685df0b32))) (q (q (w 0x10cc19584f28273 0x1f042ef85990b46 0x1a745798252828b 0xe9431285e709e6) (w 0x14842b58af90582 0x11f43de8aa1028a 0x1c7c43f891d0846 0xb3c2dc87270e22)) (q (w 0x4320a2c7c10a8a 0x179c312858b0d3a 0x894129410d9542 0x4e40a241b594e2) (w 0x2043dd8047059e 0x2a8209cc7630f8a 0x4320a2c71f10fe 0x21fc48e84230f7a)))) (q (q (q (w 0x6ee2a285b90e3e 0xe942b581450881 0x1c9c38881bb06b6 0x27aa0a2c5450b72) (w 0x10420ddc3a51636 0x1a4c2c8840f0192 0x15142538481032e 0x1edc05889cc8193)) (q (w 0x8242b883c10192 0x108c3d787bd0a4e 0x21fc48e8721114a 0x15140dd87630e3e) (w 0x1ecc2dc87270e22 0x1c9c38882c1065a 0x111c2f340b18b72 0xe944f783830dfa))) (q (q (w 0x2c40a28111036a 0x21fc48e87af0a8a 0x16e439387110e3e 0x3262f98b5a8163) (w 0x55c3a2810503b1 0x3243db87230efe 0x1d8c09c80b10f82 0x1eec023847d09ae)) (q (w 0x10da040c7c50102 0x11f42d380b183f6 0x2043e185b1008e 0x11c23e80b08223) (w 0x20604087c30b62 0x2c623e8a630ec5 0xc8410180330b01 0x143c0198a288273))))) (q (q (q (q (w 0xc84271813909ce 0x100c20080b1060e 0x11f43bf81110102 0x21f2023c169008e) (w 0x1a92040c9750092 0x18d410f832507c2 0x1f12058c10502b6 0x1ed4023818b135e)) (q (w 0x1d8c19687b3004e 0x4464cb82a6808f 0xd209cc5b116ed 0x11842de850f07a2) (w 0x11c196877f08e2 0xd2c4e68762828b 0x2c8c0fd811903ca 0x516106814502ce))) (q (q (w 0xaf40b781a707cd 0x62c3e2896f0b7a 0x1dfc3b180b1020a 0x5d41748ad68163) (w 0x5a62d88047065a 0x1d14294891d0d55 0x1dfc19581d30dba 0x11c3dc81450f6e)) (q (w 0x41431a81690a8a 0x1f0401d87bb0ec6 0x23bc05887c517da 0x11e19687b3013e) (w 0x90a04fc46f11fd 0x58c2ae40a18142 0x176c1cd85dc8163 0x247443f8036828b)))) (q (q (q (w 0x5a632880378a8a 0x1db20bac5b500d5 0x5840a940b18162 0x65e0f6804682a7) (w 0x11a0dac39713cd 0x16ac1514195832a 0x37c14382a48377 0x7662f2831a839b)) (q (w 0x29320f2c1050ed5 0x37c14641ed957e 0x40408387fe83f7 0x7d431483508407) (w 0x6ec21c42098862 0x156083811d00aa 0x11a0ddc5a50545 0x40460a406f80de))) (q (q (w 0x8364df81a704e6 0x7620f4c1e9008d 0x25d20ecc4230ebe 0xbc2121c681072a) (w 0x1492124c2470416 0x30c09740298052 0x30e0fb82dd010e 0x27a097c3e503b9)) (q (w 0x20c18d409f8be6 0x94e1f4844283bb 0x11c0f781090dc9 0x1ffc1818253003e) (w 0x7e139830517da 0xc1c3f980110605 0x7a084c6cb0022 0xddc084856f03ba)))))) (q (q (q (q (q (w 0x1b2c008837106da 0x32624980c8803f 0x51a084c0270561 0xbfc011414787ca) (w 0x7760b28b688047 0x4ca0f7c5131129 0x6040b5413381a6 0x60615d804682d7)) (q (w 0x99c02342538b8e 0x6460c8804684b7 0x11a133c26d008d 0x1f4023426184c2) (w 0x20e041804680fb 0x11a03cc079008d 0x6e402341938326 0x9b615a80468373))) (q (q (w 0x11a0f5c1eb008d 0x71c0e1404783ce 0x6860e381a08387 0x9d20cfc1c7033d) (w 0x71c13841e7838e 0x71e0e382bc84e3 0x67a104c20904ed 0x86e27184e70436)) (q (w 0x16c4139c1810b89 0x86e1cc821b04eb 0x2ae213bc08306a9 0x92c48b428787ca) (w 0xa3608284348497 0x3f432180030319 0xb44169860d0c12 0x6cc14982950d9e)))) (q (q (q (w 0x9ec156800b055e 0xd5a001c6190d02 0x13c059418d8106 0x1bc00f404f816e) (w 0x72c56f801e80df 0x1df426984070766 0x7a059c33b0b66 0x1ba0d9c10301fe)) (q (w 0x23ec20181cb80f2 0x6e424e42998872 0x14459542a3867e 0xc641b74051867a) (w 0x23d454f84f2854b 0x1d7c05942b190fe 0x3ba15dc829056b 0xaf608c811f038e))) (q (q (w 0x76e0ed847d0f3d 0x64c15442c1835a 0x5ec02342a981de 0x3c400f42dd834a) (w 0x752078c9d706fe 0x7a0b4c25902d2 0x11e40908b1f01d6 0x20cc48880e706fe)) (q (w 0x65c0e281e881d7 0x344ff803f038b 0x20c0c0803b0846 0x756041864c807f) (w 0x75418e834d0bf5 0x4741ab83550afe 0x65c0e2805b00be 0x20c0c0803b03d2))))) (q (q (q (q (w 0x9c403405b84a6 0x68c10f41d581d2 0x1740f5811d0422 0x2b5c131834700be) (w 0x16c04181810076 0xfc0c081d501d6 0xccc1ee403f8846 0xc2c190803d10ce)) (q (w 0xacc4ff8a970cf2 0x3dc5e6810301fe 0x17140d6876f1226 0xfc01d88290846) (w 0x171c2f78832807b 0x18c0d68169105e 0xfc01d8829007a 0x5f40ea8826807b))) (q (q (w 0x23f443386570dea 0x9ec15686790cfa 0xfc01e81ad0572 0x20ca01ec03b1052) (w 0xf44188423062a 0x2bd4121869e807b 0x72404082ef0a36 0x1864340869104f6)) (q (w 0xb401588d4807f 0x16e0d6810a8057 0x7a02ec4910f91 0x4e00e80190026) (w 0xda200cc03d102d 0x114424401d843a 0x36e13680da81d7 0x2d40448097014d)))) (q (q (q (w 0x26c009404f809e 0x40e12e8188812f 0x139418585a90221 0x59c16d410b89d6) (w 0x712088c08304da 0x76202fc1e900be 0xcec04182770642 0x72a0b4c4b10372)) (q (w 0x2da07fc12101fe 0x21e0ae808704b6 0xb5a090c16515d5 0x8dc0f881d102f6) (w 0x28841534189834a 0x8cc13841a381de 0xa0c1fa87168373 0x5ec10f82a683ab))) (q (q (w 0x6b415681d104f2 0x4f61f4813c83a3 0x1072046c08d033d 0xe120ecc3fb01e6) (w 0x25c05a41eb8106 0x4a04bc15d07c6 0xf8c04b821187b2 0x49c0e5421d84ce)) (q (w 0x8ce13285ea824f 0x180a093c12702a1 0x2c31584170056 0x9ec0028081047a) (w 0x9245624017802e 0xada015c4870952 0x1a0422e81c90102 0x31613e80c482a3))))))))) (q (q (q (q (q (q (q (q (w 0x40e22282ab0205 0x226c46183c30039 0x74589868c846f 0x7624384a70182) (w 0x3140c783a9046d 0x56c082811e8183 0x31400e80c0831f 0x10a00ec45b08b2)) (q (w 0x121c48a402d805a 0x12b406280c1003a 0x1de200ec45b08b2 0x10e081875b074e) (w 0x183c49980491271 0x15342a58ac50416 0x33c06880d30086 0x7613d884f003a))) (q (q (w 0xe9c39880af17dd 0x1d6c3bc896f0316 0x1413a801d02ae 0x230c1e28186803b) (w 0x10e243889b0246 0x74060c27510ad 0x346462800a803b 0x8bc3d040d385e2)) (q (w 0x9ec4f28af50362 0x1f44b7821c8247 0x5540ab875b0ef2 0x10e4f28042830f) (w 0x2b4414c8a51089d 0x29920d8c33b0b66 0x211c55c81b10782 0x18c456183a10086)))) (q (q (q (w 0x213c2b284a50d9e 0xb4c041827b0ffa 0x50c22884328087 0x142c55d80390802) (w 0x5a455c827715ae 0xe604185b30676 0x18644ba82dd0529 0x230c39f82450d02)) (q (w 0x48c3678ac30bd6 0xb4c01c884713ca 0x213c49f80c5059e 0x50e041827b0ffa) (w 0xe40218123108d 0x34c16782d305a2 0x102421181870286 0x116c00e8bed0ffa))) (q (q (w 0xb200ec45708b2 0x23f440182970fea 0x2b14318820b1276 0xb6062845b08b2) (w 0xe600e8bb51025 0x2b54053404397da 0x191a062c0110a1e 0x2dc1ac8261072e)) (q (w 0x31404483df010e 0x1f43b5896f02ba 0x204450581030e9a 0x7401c80430076) (w 0x84a00ec01108ae 0xafc14481f703fa 0xc241ab83b1014e 0x1445b2862d067a))))) (q (q (q (q (w 0x7405f80f101c2 0xe402185b10076 0x5ba00ec01108ae 0x7442d403982b6) (w 0x20c0c7877a8087 0x740218051842a 0x10e047808c803b 0x2a6a03ec4990645)) (q (w 0x216a021c3190086 0x173a043c813176a 0x4c40da408988fa 0x17f445685950026) (w 0x1de44b781050316 0x129422b875f0676 0x236008884710b6 0x23e1f08635003d))) (q (q (w 0x2aec45681311571 0x1d7c3bc896f020a 0x44423885b011a 0x29e0b28942811b) (w 0x1de40ad810502dd 0x294c2ca40b7819e 0xa041a986f10a42 0x7cc0cf8a3281a7)) (q (w 0x20f402b83190a72 0x18d4009854501a6 0x56c082818b0bfa 0x96405b877912de) (w 0x74252845710ae 0x15e008808d10b6 0x14cc021838d1079 0x25bc0c58abb0026)))) (q (q (q (w 0x7422b80b70ef2 0x15c046808710b6 0x1d5404480308087 0x56c08283a7045a) (w 0x115c42280cf0ee6 0x170c01640318076 0x1a1c437887f08ba 0xf9a016c25905ea)) (q (w 0x55c3aa83a7015e 0x25bc0c58013005a 0x2e6414580310ee6 0x210400e8457108a) (w 0x10c01d87ef1092 0xec4248bed0022 0x5b4009402d8086 0xc6008896f022a))) (q (q (w 0x239402bc05b1021 0xb400e8457019e 0x20ec13d82e2810f 0x2214185805b0c5a) (w 0x74043805708ae 0x93c4074057805a 0xac54785eb13ca 0x21bc34086870e7e)) (q (w 0x212c015c1ad12ea 0x1422d845900b6 0x15e016801d00ae 0x33c4728bed1029) (w 0xa0429d408788ae 0x15945cc88150c8a 0xb402b808708ae 0x1dea043c01d0086)))))) (q (q (q (q (q (w 0x20fc05f888500fa 0x2fb40088457102a 0x1f6043804300ae 0x1422d84590055) (w 0x15c03e8bed10a6 0x7600e8043005a 0x130a015c0451051 0x16c417402d828e)) (q (w 0xac2021c03b0056 0x9ca022c86f0462 0x745f685b10086 0x741a485b116ee) (w 0x57c4b7802c8087 0x20c43bc802d8926 0x15e0218457003a 0x2e2a03ec3e51399))) (q (q (w 0x10c00e883108ae 0x1ca043c0430ef2 0x21c2fb877902be 0x10c02b801d1062) (w 0x186c2cc8066803b 0x17400940438802 0x15e2f981bf0b12 0x4dc21b84510e61)) (q (w 0x11dc232801280bb 0x2262ba8012810f 0x10e21d80430e61 0xdc2046c01103e1) (w 0x4428740af8022 0x2fe0088ae8816f 0x136a069c0110a3d 0x4409840e18022)))) (q (q (q (w 0x40e00881d281e3 0xe02020c0110081 0x441f341238022 0x1de00880768263) (w 0x62209bc01111c1 0x48c01a40118022 0x11f41468778806b 0x2aec0788ab88247)) (q (w 0x16cc0828575115a 0x3640e541438ebe 0x16520aec11f0236 0x1cc406c8137036a) (w 0x25bc08c86351562 0x5b60ad81050316 0x16c041885b0ef2 0x61e42388570bfa))) (q (q (w 0x36409b88fb14dd 0x56c082816f0c6a 0x20f4296835c8313 0x20c0c48778831f) (w 0xd5c4df81368313 0x1fc1f48165182e 0x21bc34381e30eb6 0x9ec0d681c7055a)) (q (w 0x211c41881870312 0x124c0bb8042830f 0x1de4021c167020a 0x22b20c3c18702ef) (w 0x1d7c082816d01e2 0x61c2fe885b0ef2 0x5b60e381a681e3 0x2dd4398800f0ffe))))) (q (q (q (q (w 0x6243af85f708e6 0x27840b380730086 0x1de2007c18701e2 0x3e0c3800f0286) (w 0x3aa021c94b015d 0x40c21c40738076 0x4ec22680c4815f 0x7c0428acf009a)) (q (w 0x2bc0808107021e 0x86a026c5b102ca 0x10040628319159e 0x1fc51b804d0b4e) (w 0x12c06882ee809b 0x10d406680b68097 0x3dc318847d06fa 0x21f447485c30966))) (q (q (w 0x21bc43f86db08ba 0x78c1e686870d1e 0xb44026875502ae 0x20a402582cf05a6) (w 0x2114405825900e6 0x1401d84231082 0x12e2d880e904ea 0x45406282f90eed)) (q (w 0x1a1c0f1875900fe 0x6b441782ad10de 0x16c42c813904f6 0x7400782750096) (w 0x170c4748368803b 0xe8c009873f06fa 0x14211818b05f2 0x82c5da880b0ee6)))) (q (q (q (w 0x1cc17d88290432 0x60c12c884104f6 0xec42282751092 0x16c025c03b106a) (w 0x136007801d04ea 0x23044088bb510b1 0x12c026883b04ea 0x14200ec01d001e)) (q (w 0xc840b9404b97da 0xfa420583590206 0x78c41f875d00fe 0x195c37a868702fa) (w 0x19f443788fd10ce 0x21240d689750cf2 0x12e0258bed0076 0x740258bed0691))) (q (q (w 0x3843bc400f801e 0x76007885b059a 0x7ac04883390891 0x13623c80d28097) (w 0x8b2028c1270231 0x3a441f40738292 0x31637e824a815f 0x2ff2066c3d50025)) (q (w 0x151413d82af0cf6 0x740c081c081a3 0x56c07f815c81e3 0x3c410a80e70ef6) (w 0xec20640f1803a 0x3c402d80ff803a 0x21240b880ae8207 0x7401d80f10206))))))) (q (q (q (q (q (q (w 0xec06880228207 0x3c0ba8027102a 0x56c0ae40d1803a 0x60406880f70ed6) (w 0x740078175004e 0x2054011880700b6 0x5d4013803b0206 0x2042068c00f003a)) (q (w 0x9c06888590a2a 0x346007801d02ea 0x40e00480e70825 0x204402d85f104a5) (w 0x1294004802b0206 0x3c0ba802701a2 0x2202015c01d0076 0x56c0c0815d137e))) (q (q (w 0x2e6c413405b8ed6 0x9ec09440d181d2 0x3c242806a8207 0x74078805a821f) (w 0xec07f884880b7 0x262c08140f1803a 0x3e433c85c911fa 0x1404156832f12be)) (q (w 0x3c035827b13ba 0x742f7805b035a 0x3e608780f10056 0x95c07b826f0eb9) (w 0x1dec0578c230a02 0x3c03580f101f2 0x150c30a40af80b6 0x78c2f588830e9a)))) (q (q (q (w 0x1724343873f070e 0x191440a886f0d02 0x159424282ad12be 0x9ec007806b0056) (w 0x7401d880b035a 0xd2202dc05b015e 0x7402d8019015a 0x1ac013800f0056)) (q (w 0x204606400f801e 0xae17f8848803b 0x20a202dc0c50c61 0x11ac02b40af81d6) (w 0x316187801280af 0x3ae169820505dd 0x2ae200ec01d12e9 0x11f41b340f1828e))) (q (q (w 0x1a044ba81a9034a 0xcec38f887f0e56 0x33207fc5bb01f3 0x42440e40cd87be) (w 0x17ac2c581de8207 0x43653b85e7021a 0x13a04ac095003d 0x13e52c801f00da)) (q (w 0x21ec04880670025 0x57c236827f017a 0x13e066804e80cf 0x1342036c0eb0219) (w 0x16cc1ed80b30806 0x6405688248123 0xcdc1e883568167 0xa8c30b8060817b))))) (q (q (q (q (w 0x5bc06c801f067e 0x21f40d280f70c6a 0x20c00785b512ea 0x43e059882080c3) (w 0x2efa093c083050d 0x27e04f80a9059e 0x1dda054c08301e1 0x43c093816700ee)) (q (w 0x3fc4144077815e 0x1de0878077001e 0x20c0b380bd00c1 0x15942dc872b0d02) (w 0x1dc40d800f0032 0x2bc4f080a880c3 0x3e4030407780c2 0x3c03b85b71052))) (q (q (w 0x4fc0a5805080c3 0x78423e82c901ce 0xfc11980f7059e 0x21fc0b1887d0446) (w 0x1c7c3bd868101f6 0x20fc08485b90e56 0xf4007808b000a 0x35c12a403f80c2)) (q (w 0xfc030842300a3 0x184211805101d2 0x108c015800e807f 0xa4a01fc061007e) (w 0x132014c2910052 0x20944b6874f01ce 0x17ac0ab847d105a 0x88c112822b05ea)))) (q (q (q (w 0x29dc01482d1003a 0x21fc07582ad0102 0x3dc34886810c32 0x16ec59c872b0e3e) (w 0x9ec20484ed007e 0xfc0078327001e 0x8ac063404d89da 0xd04023801d048a)) (q (w 0xe8c005801702f6 0xab402c81a5100a 0x21fc041810301d6 0x1a443408619114a) (w 0x16ec39587210e3e 0x9ec02684ed007e 0xfe00780ff001e 0x11e082818b0111))) (q (q (w 0x16d401c8c13001d 0xe6073877b001e 0x12a026c00f0116 0x208400f8aab07a6) (w 0x25041bf8bb1037a 0x4342a280e7036e 0x247430c869101d6 0x21fc39586810452)) (q (w 0x1c9c40d827b0e3e 0x3c02688250b72 0x21fc165404b807e 0x16ec38f879f10da) (w 0x1460078485009b 0x2044052842509e5 0x1c7c340887d015a 0x14418a85b90e56)))))) (q (q (q (q (q (w 0x9540158027001e 0x146025800f007e 0x279456182c70bd9 0xd04172845b0416) (w 0x2c00180170f1a 0x2074402800511d2 0x3ac48e8721114a 0x21fc11486190d22)) (q (w 0x1c9c40d827b0e3e 0x16ec39586810102 0x3c01f804b00a2 0x20842a2810c8097) (w 0x3ac48e804b0166 0x1c7c43f82290d22 0x1a04393881b04f6 0x16ec3958619007e))) (q (q (w 0xe2025c051001e 0x306a01cc04b176a 0x5c114806d0682 0x1440a88490016) (w 0x229434087270846 0x3ac13d891d0e42 0x23a439586190d22 0x12c2dc871f10fe)) (q (w 0x2792028c00f007e 0xb440c58add06fa 0x14014876b12de 0x5c107878c8053) (w 0x1b42a780290016 0x229439380050452 0x9ec53b891d0e42 0x186434880eb0846)))) (q (q (q (w 0x1cac340808110fa 0x16e438f887f11d2 0x8ca014c00f0096 0x1c1c00e8131163a) (w 0x62c4b7834102de 0x202c3b9800b02b6 0x21f407b80510052 0x1a0434885b501d6)) (q (w 0x29dc01c872b0c32 0xfc2dc871f10fe 0x2e007804b0846 0x18d40c680d9026d) (w 0x21640b383e502de 0x76025800f0b6a 0x20ca014c0ad1021 0xa4403401d803a))) (q (q (w 0x10541c580ec8053 0x7542e58631061a 0x1b3c099860b07ea 0xa43c683410006) (w 0x33c2a784f1003a 0x16d40b7810d008a 0xe439088a5000a 0x1a44075887f14ee)) (q (w 0x9ec13589750c32 0x1c9c38f891d00c2 0x1a0443e80f70102 0x2c48885b90e56) (w 0xe0258423001e 0x16d431a823902dd 0x16d40b7400b801e 0x154c25a401d801e))))) (q (q (q (q (w 0x38c09b843508fa 0x47c0aa811d01b2 0xc00785b5038e 0x3c2dc87290db6) (w 0xe607b853c8053 0xa600785b90052 0x56c00181e30e81 0x1a4408080d9003a)) (q (w 0x1fc00785b90e56 0xa403d8071003e 0x197c05188b4803b 0x2a741688827100e) (w 0x6ac41481c90962 0x117460c83b9034a 0x7441580eb12ea 0x18643408691000a))) (q (q (w 0x3c00185b90e56 0x16e401c811a803b 0x3c00185b5038e 0x5b2014c01d02ce) (w 0x59c00780030b6a 0x364071801d003e 0x1df4194401d8052 0x113c0fa83bb044e)) (q (w 0x3408382e1017e 0x1dea006c33b0b66 0x74007876d0116 0x7407088248053) (w 0x56c4df869a8073 0x3c01c808b01ce 0xc2da81c70052 0x5ec0bc4029801e)))) (q (q (q (w 0xc60c83a30046 0x95400e88050d02 0x60c1d14039803a 0x201441080390196) (w 0x3c00185b90e56 0xe6014801d04aa 0x219423a83ab12ad 0x3ac60c8a8f0bd6)) (q (w 0x1a4422e8039090a 0x21b439586190d02 0xc2dc871f10fe 0xe6007801d0032) (w 0x8c06b801d021d 0x1cac34082551832 0xe425280030b72 0x8e00e800f0052))) (q (q (w 0x5c168845b00b5 0x940e488e90b86 0x1a04348800501d6 0x1c84452872b0c32) (w 0x1c9c388871f10fe 0x6401180030b72 0x3c0148805103a 0x1dd446a4017803a)) (q (w 0xfdc0b5825902a2 0x203422e8485151e 0x1400c80170002 0x1cac30c86590d02) (w 0x16e438f887f10da 0x3c00e80290006 0xf1c02d40178046 0x17242e5842b0796)))))))) (q (q (q (q (q (q (w 0xf5c18081d502b2 0x18fc05188d51812 0x82c36784730cbe 0x6ac0e482f505a2) (w 0x30644ba825904aa 0x1440e880501d6 0x1c4430c86910e3e 0x117425280230e4e)) (q (w 0x1cac3408029002e 0x3c001801d0b72 0x3dc11a800a803b 0x16d4001887d038e) (w 0x3c340876b02c6 0x8c00e80010aca 0x16e43958029002e 0x1a400f4003801e))) (q (q (w 0x6b40ed85be8017 0x27423c823e801f 0xb7c42f40178006 0x6541bd401d8006) (w 0xac2011c00304da 0x151438f824101ee 0xa9a014c5bf004b 0x3cc16f83170b56)) (q (w 0x21ec00e40398006 0xc1b9401d88f2 0xc079801c807f 0xc16c8a00803b) (w 0x12e00180da808b 0x21a028c86f077d 0xfec00d83250086 0x1fe4085401b8006)))) (q (q (q (w 0xc13640438006 0x2e9416f82f280b7 0x712030c003032a 0x272034c01f00f2) (w 0x186001805b00c2 0xd5c47d80ab0c51 0x65c0f4805f058a 0x5a4041828f00d2)) (q (w 0x16c0018195039a 0x12e252804b00c2 0xe24023800d003d 0x134c2d9824d0ebe) (w 0xc04e405f8006 0x11f40f2843480c3 0x6b4216832b12ba 0xa74021406d9016))) (q (q (w 0x4141d385d7053e 0x78c16087730eaa 0x1c84452872b0d22 0xc2dd871f10fe) (w 0x17c29680e900da 0x18cc3514043894a 0xa0c542833101fa 0xab4159854f09de)) (q (w 0x1a040d682171126 0x1b638f891d0e56 0x34c09082110e95 0xc16f821f02c2) (w 0x10e41a2813680e3 0x169c190820300ba 0x2e9454d86cd0b36 0xa9405b405d8006))))) (q (q (q (q (w 0x73c49180630246 0x21bc43f8965055a 0x78c12b86870d16 0x135c0c780a70eb6) (w 0x1740ce820302f6 0x17414f829b0006 0x129402f8847035a 0x12c03080430006)) (q (w 0x87c19283748087 0x4dc083843880bb 0x166c2d38321003e 0xc0e68ba50d9a) (w 0x1dcc3b4839c80c7 0x18c0ce82c103c6 0x16ec395869100c2 0x18e00184a500be))) (q (q (w 0x176001810500b9 0xdea03bc06d0b7d 0x1743bc40798006 0x10e025804300c6) (w 0xac23e83651141 0x5ec3b48ae503f2 0x26c16b8245010a 0x2aac0468097029a)) (q (w 0x87c08a811306ba 0xb7c296872b0cb2 0x58403f83e90e96 0x1d3c03080030eda) (w 0x16ec395869103c6 0xae02188230096 0x1dcc3aa81050061 0x1cac34881e30582)))) (q (q (q (w 0x8b2018c2b50b76 0x41410f815b064a 0xc403040438006 0x9c2018c02b0096) (w 0x49419b83bd06c2 0xdac08a819b0ade 0x134c1c4876904aa 0x1fc16781d11036)) (q (w 0x1a0432c874f05de 0x1cac0aa81570d22 0x9642dd88bf0eda 0x17f402580311042) (w 0xc252802b01d2 0x53c0d683ee8063 0xad442380638a8a 0x208c025807b90ae))) (q (q (w 0x1302015c02b0062 0x9542df84d900b2 0x12e07480318846 0x108c074837b04a9) (w 0x12c001826d032a 0x9c409404b8056 0xae01580e90096 0x12e0018645040d)) (q (w 0x12c013839900d5 0xac00185b501d2 0x65450282a080b3 0x5d42cd848503fe) (w 0xc1038399079e 0x2742da80e90516 0x16400180e91292 0xc1cc40598056)))))) (q (q (q (q (q (w 0xde0d680368103 0x9c042c08100d5 0xae01585b500b2 0x17ea02cc02702e9) (w 0x272043c00305be 0xac403800306c6 0x1564097408981d2 0x2742f98045011a)) (q (w 0x2042022c0030172 0x662044c0e90112 0xc079409b8006 0x28e00180de813b) (w 0xa72052c00301dd 0xc14240a78006 0x2ae00182de8153 0xc42056c00311e1))) (q (q (w 0xc19240b38006 0x2e600182d4816f 0x1d205ec00303ad 0xc1a140758006) (w 0x31e001834e817f 0xd8a067c00301e9 0xc1b540d78006 0x35600180d481b3)) (q (w 0x66a06dc003103d 0xc17e40df8006 0x38e001838881c3 0x88204cc0030131) (w 0xc1cf40e78006 0x3b6001831281d7 0x87a077c0030571 0xc13440f18006)))) (q (q (q (w 0x3d600181fa81e7 0x6ea061c0030185 0xc02a40f98006 0x3ee001819280ab) (w 0xaa207ec0030321 0xc08840ff8006 0x42600181d08207 0x68a008c0030021)) (q (w 0xc0ec410b8006 0x43601180608007 0x2fb4087c00f1061 0xac07480d7069a) (w 0x215a06bc10d00c2 0x20bc410800f0272 0x184015810d01ae 0x43a007c089004e))) (q (q (w 0x77400540818102 0x142005c0f10232 0x305400f4051835a 0x35e11a89bf0366) (w 0x20a4417805f0031 0x2ba00cc00f0056 0x3c00c802b008a 0x40488820808b)) (q (w 0x114422803b10ae 0x3e044800f0032 0xb200ccb030025 0x9c408402d88e6) (w 0x57c0c28018808b 0x159404082ba8033 0x296a02fc02b001e 0x16345cf85dd01b6))))) (q (q (q (q (w 0x8a040c0ab0b92 0x3a4072806100be 0xa405740238056 0x5dc014c02b001e) (w 0x1594048802304ea 0x85a015c023001e 0x1ea02fc80b1416 0x8c00785650272)) (q (w 0xa601480610056 0xad2015c34910b5 0x42a03dc00f0aca 0x41c157801f04f2) (w 0x11cc08c80f70202 0x1ec014408981e2 0x95402c82cc8053 0x38c04c876a80f7))) (q (q (w 0x17c269823b01be 0x3c011856504aa 0x17e0748029021a 0x8ec07180990ed9) (w 0x134c074825501be 0x16e438f80371036 0x17c000800f021a 0xa2a011c0290046)) (q (w 0x43403d80e900c6 0xa4011800f01d2 0x660d78018801f 0x1db43b58bb50ef5) (w 0x11c2cf80c68047 0x3c04e8003020a 0x6e067801a8053 0x11c19d807f11f5)))) (w 0x1a44405825f0b66 0x11e2dc872b00da 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8120885333),(1,14430150861),(2,67),(3,123709487833223),(4,16913473761),(5,87970997747857),(6,1040454673654595719),(7,229),(8,89467558082429671038124073),(9,14631420108),(10,62129320009769),(11,1761493),(12,140752589553823),(13,14430150815),(14,16980476117),(15,9798992004),(17,10603905108),(18,207272371167335),(19,712789),(20,118211795681439),(21,16912416864),(22,139103322169503),(24,954829647966298153),(26,76472970819354333479076048),(27,227056735281193),(28,16980287652),(29,2040039),(30,15033172055),(31,17181941973),(32,8302034752147771941024),(33,16107888799),(34,131955623329879),(35,532378295827762697879518085161),(37,136903425654868),(38,544992186270990423),(39,8855419036867113402513),(40,227056063922217),(41,4169419077553345601568),(42,9076766461551426306183),(43,9335137992517187461333),(44,16711860309),(45,1515560),(46,14429913247),(48,252),(49,7584145449),(50,8523395674981214068847),(51,123709353615508),(52,8486331026407582384168),(53,14362280022),(55,80273543823400),(56,76473450412180598764478600),(57,72543777145397986899165330),(58,139105000169697),(59,66527366397993),(60,16980050084),(62,8892344074404871012511),(64,841876607301120433775943139332),(65,1122344),(66,16711090262),(67,141303352131773),(68,93701086086063184348971144),(69,139102516093015),(70,12483674284),(71,968361890882420882),(73,10000318548),(74,716152614832693380),(75,72845824349043035328356488),(77,11611185285),(78,1745045),(79,1441290985154552013),(80,4827723574395753611402740665286790),(81,1220755),(82,1220741),(83,12685090965),(84,1532083),(85,2072765),(86,117660160016424),(88,9335137992516650573910),(89,124806919127188),(91,14429708435),(92,477415099498610732),(93,139104328851662),(94,136901815582868),(95,887312493034242182),(96,1080982116122886184),(97,6383294112315437383825),(98,626470505961059945454511587487),(100,9335137992517053243551),(101,1139536064412590180),(102,14631444625),(104,9187586566721136001120),(105,9335043388883237765265),(106,11546080100356),(107,12349341855),(108,17181941979),(109,12645793054724),(110,15101255893),(112,16980050067),(115,139104328909013),(117,1139534411521491084),(118,16980287672),(119,2039993),(120,149),(121,1080987620056752260),(122,12617973907),(124,138001327259796),(125,11074052136),(126,11611185192),(127,103366442131496),(129,1843240),(132,11438314494550629285929),(133,990895284061208709),(137,1085462628690698376),(144,990904630581035153),(145,1117010918376407135),(150,999919526551478422),(154,175929980985376),(155,118210855846020),(158,132506655056017),(160,8892371099301170520241),(161,9150670555078156607608),(162,77380587633869427754631340),(163,15101280465),(169,8191286718314182787217),(186,16711860310),(192,16711622696),(203,828759099466383400),(208,1026915284114505769),(217,10671546500),(219,16980287621),(220,1080961228891873321),(225,126455045472297),(241,175928370339857),(243,131953274781737),(244,828753601908244520),(246,1400676115538296873),(247,277332120254960645426268094510),(255,62129319952425),(256,27716730931),(257,1117010915222388856),(260,594278926931011600458341023880),(262,131955825246368),(278,1080951881566683282),(291,175925014896672),(296,1139536064882180192),(298,16913187028),(314,16711868456),(325,116556286443604),(350,9150305718972816859177),(353,139098825105495),(358,1139547059529613432),(371,1564830),(374,59152937974807478921969944492704645156),(379,139102583947422),(399,8892294530956920537104),(403,127001713975383),(430,139104060399804),(456,123709890871429),(467,118208171507857),(496,118208238616711),(538,122060220711062),(546,175929444540433),(577,1139536064413335652),(623,13134536697925339521029),(643,1032478566496729694434828591136),(645,1026937276561793160),(687,131957436235982),(689,17181909207),(695,9335034403677772824780),(737,210014305001551),(747,210023566991510),(800,1657386792661942313),(812,3547433),(832,3547447),(840,3547457),(848,1657386792527724585),(878,1612350795918647366),(889,3449191),(904,3481969),(913,8120664096),(914,1139534415078768788),(933,72845455265533977341075592),(943,15503909011),(948,10134519894),(975,25300811814),(1019,6896281739058667973788143892611076),(1046,1040453574143418518),(1074,25636356179),(1075,3416421),(1079,3383607),(1083,27716730902),(1087,3383679),(1104,132506654990502),(1106,3416405),(1119,8120565792),(1128,139104932995256),(1134,210014304976943),(1140,25636380763),(1146,210014305050718),(1160,1319008),(1173,1139540462862303411),(1185,87970997764241),(1212,15101304990),(1245,114358941237381),(1250,1026937272400904263),(1320,9150589481488032718968),(1345,175929444237353),(1351,25636356155),(1353,72544293960510362747142292),(1360,25636487227),(1372,127008023117960),(1387,1026937276561686660),(1391,13960265861),(1392,1026937277233332422),(1400,123709958095056),(1437,633901773527669423098173849748),(1453,1153054010859307228),(1459,1013431975909367967),(1486,136905372737751),(1511,139104932864184),(1517,1139548160517742780),(1526,139104932995287),(1530,508963389520461862),(1560,990895282853240979)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2692196 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x474285833d0125 0x17e007805b0106 0x3ec036c06f022d 0x1e405b80f102b6) (w 0x17a037c05b020a 0x11e00d8105008e 0x1a1c0f183a70eb5 0x10d4423832b00a2)) (q (w 0xa4528805b105a 0x204c04e8003020a 0x78c18f4003808e 0x2b42dc872b0d22) (w 0x35a014c06b1042 0xc402802902b6 0x6c40340038046 0xe0118003102e))) (q (q (w 0x4140b080b70015 0x1cac34884450e9a 0x5c409876b0b72 0xfc030400b8006) (w 0x17f40058805002f 0x1dba001c0030aca 0xc40388170036 0x3d409b8ad68007)) (q (w 0x3c041805b01fe 0x2e03084090156 0x1dca00dc1ef1541 0x78c03b8741027a) (w 0x1cac34887770016 0x1bc030400b8b76 0x2dc078808e8047 0x11e0ad8029820a)))) (q (q (q (w 0x142a005c0030016 0x47405180a5026e 0x1ae007805f8106 0x2c3b789110051) (w 0x3401287728017 0x2ac07f80f5003e 0x8c02d85bb00c2 0x13c0dc89ba801b)) (q (w 0x1d7c066801f0186 0x36407883e11286 0x11142b287410ee6 0x10c12c82f502aa) (w 0x17f4006803700c2 0x1cac348800b0aca 0x10a006c5bb0e3e 0x2c006876f0aca))) (q (q (w 0x3622d85068017 0x65c05981411571 0x80c05280fb00d2 0x20c03581070202) (w 0x28c04a402380b6 0xe9c1f480b5057a 0x9143ad816100fe 0x9608282f503c6)) (q (w 0xab419581230401 0x94343886f00a2 0x1de40a18847035a 0x8e20480231062) (w 0x960aa80290ef1 0x16c02f40238046 0x48a014c00f020a 0x5402988470676))))) (q (q (q (q (w 0x20f420487790052 0x3c42b8831004a 0x3f40a240158046 0x3c402d807901f2) (w 0xa011c00f0156 0x2cea005c00b002a 0x2ac07880710bfa 0x1da40364015801e)) (q (w 0x16c05580e101fe 0x10240ad825501e2 0x4ac2b740258eda 0x115c450813f0242) (w 0x20440d84110bfa 0x6940d684df01b6 0x21dc3cf858b0092 0x219c45285e910ca))) (q (q (w 0x206438f887f0e42 0x940f1874f02c2 0x10242dd872b0d22 0x208c00188170eda) (w 0x3c055800b01e2 0x2e403b801a8053 0x91c09a800d04b2 0x20743f18723117e)) (q (w 0x23a439586910e42 0x20642dd871f10fe 0x11ec00a400d801e 0x58409681530ade) (w 0x11ec233856e802b 0x1d2c00880d31142 0x2ea008c3e90226 0x208459d864100ca)))) (q (q (q (w 0x42440d80110bfa 0x34a008c00f0156 0xfa43a5809708ce 0x6e12282591042) (w 0xa0c0d580d50fed 0x6cc15782b30042 0x4400a402181ee 0x3c40b0807f0036)) (q (w 0x3425484ab0042 0x184014847d090e 0x1c8445286590d02 0x1d3c40c87270e22) (w 0x1cac348802503c6 0x205c3b684090b76 0x2c40e88230006 0x2e13a8003801e))) (q (q (w 0x2e00581750005 0x3dc19581ed0565 0x360d684370866 0x1845f680470eed) (w 0x157c05040118006 0x4741048433066a 0x26c01981e7011a 0x70c00f80bf02ca)) (q (w 0x1e407085ab0152 0x2f402a82e7041a 0x3c402e85fb010e 0x2c01d856301de) (w 0x442b280030b62 0x3b2001c00302ea 0x134409400b80b6 0x9c0058003090a)))))) (q (q (q (q (q (w 0x202a008c00300c2 0x2c0018813064e 0xc01380610022 0x60407680608017) (w 0x234440840118016 0x1640c0801104aa 0x2e00184230016 0x7401c85350341)) (q (w 0x215c008c00f036e 0x2c03080030116 0x204c018800a802b 0x560018027002a) (w 0x184007801101cd 0x164025400b8016 0x2c00a80030846 0x15942fe80168017))) (q (q (w 0x2e454140118016 0x162c176802302fe 0x170c54785e911d2 0x1a44433887f11ba) (w 0x16ec39587210e3e 0x204c12a8809101a 0x121421180050022 0x9c00585650bfa)) (q (w 0x20fa002c00f0006 0x46007883d0196 0x2c00ac56501cd 0x1b7200bc061001e) (w 0x7a437980fb138a 0x23d404181a50e72 0x604404848517ea 0x142da80590516)))) (q (q (q (w 0x5c00184230016 0x16414581ff001e 0x2c00184850846 0xf400b80050b6a) (w 0xd45ad40038006 0x3c02b85f307ca 0x129412880c8800b 0x20640018771001e)) (q (w 0x3c41f800f1076 0x177405387248017 0x11ac06885990b3a 0x108c0088483179e) (w 0x129441f85f30016 0x2e007883b0006 0x7c57083350721 0x57c05b8b6700fa))) (q (q (w 0x1e007800707ca 0x4a008c09d00cd 0x1c3bd4013813e 0x1dea002c0dd000a) (w 0x124c248848d0026 0xc3958691000a 0x57c06240058b76 0x4e04f847301b2)) (q (w 0x1cac34882f70be6 0x209400180b10b76 0xb43bb4005800a 0x216400180051042) (w 0x124c0034005800a 0x1400180dd0ef2 0x1db4003c003173a 0x17d41f28018802f))))) (q (q (q (q (w 0x1c0028823002e 0x5e3bb80078006 0x1c41080050181 0x3cc0208ade8033) (w 0x10040af8493028e 0x2114267800d0006 0x124c2d8800b0076 0xc0028857002e)) (q (w 0x1600c80071042 0xb32003c1030005 0x129401585f3007e 0x1daa005c4230006) (w 0x17cc04580010026 0x1cac348800300c2 0x1400580050b72 0x166403a80088003))) (q (q (w 0x400185f50b82 0xc00887768003 0x1400080450002 0x175a002c0630003) (w 0x2a4c0178bdb0ed2 0x2ac078808901d6 0x159425289791222 0x3c001876d0002)) (q (w 0x1cac38f868110fe 0x2603087790b72 0x8b4495810b0365 0x11cc0788c311526) (w 0x159400181630156 0x24030800f0002 0x242da80848013 0x16002828a8013)))) (q (q (w 0x30c45788073027d 0x42b2847301e2 0xf04005c00302c6 0xb3c39387110d42) (w 0x58c06b805b1506 0x1a4400180610586 0x2400085b90e56 0x2c1ae8146801b)) (q (w 0xb3c16185210006 0x1c5418061001a 0x242dc872b0d22 0x54000400b8002) (w 0xc252802b001e 0x9c00240018016 0x2c0048001000e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h27 h28 h32 h44 h52 h58 h59 h62 h63 h64 h76 h78 h91 h100 h108 h116 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2692196 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4099 u62 62),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1073 85),(R u121 Z2102 121),Z3318⟩,⟨(R u100 Z186 100),(R u57 (R u27 Z1248 27) 57),(R u63 Z2385 63),Z3579⟩,⟨(R u76 Z542 76),(R u37 (R u1 Z1678 1) 37),Z2640,Z3820⟩,⟨Z897,(R u37 Z1907 37),(R Z2906 u116 116),Z3983⟩⟩,⟨⟨⟨Z35,Z4129,Z35,Z35⟩,(R u85 Z1112 85),(R (R Z2169 u108 108) u122 122),Z3385⟩,⟨(R Z348 u69 69),(R Z1336 u122 122),(R Z2433 u127 127),Z3649⟩,⟨(R (R u76 Z617 76) u108 108),(R u100 Z1754 100),Z2753,Z3859⟩,⟨Z932,Z1958,(R u121 Z2939 121),Z4009⟩⟩,⟨⟨⟨Z88,Z4148,Z88,Z88⟩,(R u85 Z1171 85),(R u37 Z2278 37),Z3475⟩,⟨(R u65 Z437 65),(R u21 Z1452 21),(R Z2482 u108 108),Z3718⟩,⟨(R u78 Z721 78),Z1808,Z2804,(R Z3897 u15 15)⟩,⟨Z985,Z2011,(R (R (R Z3099 u108 108) u116 116) u122 122),Z4030⟩⟩,⟨⟨Z139,Z1214,(R u78 Z2359 78),Z3522⟩,⟨(R u78 Z492 78),(R u78 Z1546 78),(R (R Z2567 u52 52) u58 58),Z3769⟩,⟨(R u76 Z808 76),(R u37 Z1879 37),(R Z2856 u127 127),(R Z3962 u15 15)⟩,⟨Z1027,Z2051,(R Z3210 u122 122),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4116,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1080 21),Z2117,Z3323⟩,⟨(R u78 Z288 78),(R Z1282 u91 91),(R u63 Z2394 63),Z3615⟩,⟨Z551,(R u101 (R u65 Z1704 65) 101),(R Z2644 u116 116),Z3825⟩,⟨Z901,(R u37 Z1912 37),(R Z2911 u116 116),Z3992⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4134,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1141 21),(R (R Z2193 u44 44) u59 59),Z3420⟩,⟨Z376,(R Z1340 u122 122),Z2439,Z3665⟩,⟨(R u78 Z647 78),Z1763,(R Z2777 u62 62),Z3863⟩,⟨Z943,(R u37 Z1969 37),(R u121 Z2943 121),(R Z4013 u62 62)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4152 u62 62),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1188,Z2299,Z3500⟩,⟨(R u65 Z449 65),(R u85 Z1487 85),(R Z2486 u108 108),Z3724⟩,⟨Z763,(R u100 Z1848 100),Z2813,Z3904⟩,⟨Z990,Z2025,Z3105,Z4037⟩⟩,⟨⟨(R u76 Z172 76),Z1221,Z2366,Z3545⟩,⟨(R u76 Z499 76),(R (R (R Z1604 u91 91) u96 96) u127 127),(R Z2592 u122 122),Z3776⟩,⟨(R u76 Z821 76),(R u37 (R Z1888 u5 5) 37),Z2869,(R Z3968 u15 15)⟩,⟨(R Z1039 u116 116),(R u100 Z2056 100),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4120,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1103 85),(R (R Z2140 u44 44) u58 58),Z3328⟩,⟨(R Z296 u69 69),(R (R Z1310 u28 28) u58 58),Z2413,Z3619⟩,⟨(R u76 Z599 76),Z1732,(R u37 (R u21 Z2710 21) 37),Z3829⟩,⟨Z920,(R u101 Z1933 101),(R u57 Z2926 57),Z3998⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4138,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1157 85),Z2214,Z3428⟩,⟨Z402,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R Z2458 u44 44) u64 64),Z3689⟩,⟨(R u78 Z700 78),(R Z1787 u36 36),Z2792,Z3875⟩,⟨(R u27 Z954 27),(R u101 Z1986 101),(R u121 Z3028 121),Z4021⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4157,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1194,(R u101 Z2317 101),Z3508⟩,⟨Z469,(R u32 Z1501 32),Z2511,Z3756⟩,⟨Z773,(R (R u100 Z1866 100) u108 108),(R u63 Z2824 63),Z3909⟩,⟨(R (R Z1011 u28 28) u52 52),(R u100 Z2042 100),(R u121 Z3137 121),Z4042⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R Z1230 u96 96),(R u78 Z2370 78),Z3568⟩,⟨(R u78 Z503 78),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z2607,Z3786⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1894 101),(R (R Z2884 u52 52) u64 64),(R Z3973 u15 15)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2067 57),Z3302,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4125,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1108 85),(R (R Z2164 u108 108) u122 122),Z3339⟩,⟨Z334,Z1322,Z2426,Z3637⟩,⟨(R (R u76 Z613 76) u108 108),(R u100 Z1750 100),(R u101 (R u85 Z2736 85) 101),Z3835⟩,⟨Z926,(R u101 Z1938 101),(R u121 Z2935 121),Z4003⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4143,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1167 85),(R Z2220 u108 108),Z3469⟩,⟨(R u1 Z408 1),(R u76 Z1436 76),Z2469,Z3712⟩,⟨(R u78 Z708 78),(R u100 Z1798 100),Z2796,Z3883⟩,⟨Z972,(R u101 Z1997 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4026⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4163 u62 62),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1200 32),Z2330,Z3515⟩,⟨(R u78 (R u76 Z486 76) 78),Z1533,Z2560,Z3761⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R (R (R u100 Z1870 100) u108 108) u116 116),Z2839,Z3914⟩,⟨Z1016,Z2047,(R Z3205 u122 122),Z4046⟩⟩,⟨⟨(R u76 Z181 76),Z1235,(R u78 Z2374 78),Z3574⟩,⟨(R u27 Z528 27),Z1659,(R (R Z2616 u52 52) u59 59),Z3792⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1901 101),Z2895,(R Z3978 u15 15)⟩,⟨(R u85 Z1064 85),(R u57 Z2083 57),(R (R Z3313 u96 96) u127 127),Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4100 u62 62),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u121 Z2106 121),Z3319⟩,⟨(R u100 (R u76 Z187 76) 100),(R u57 (R u27 Z1251 27) 57),Z2387,Z3598⟩,⟨(R u76 Z543 76),(R u101 (R u65 Z1692 65) 101),(R Z2641 u116 116),Z3821⟩,⟨Z898,(R u37 Z1908 37),(R Z2907 u116 116),Z3984⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4130,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1129,Z2170,Z3399⟩,⟨(R Z349 u69 69),(R Z1337 u122 122),(R Z2434 u127 127),Z3651⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1755,Z2765,Z3860⟩,⟨Z934,(R u37 Z1959 37),(R u121 Z2940 121),Z4010⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4149,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1180,(R u37 Z2284 37),Z3488⟩,⟨(R u65 Z443 65),(R u21 Z1456 21),(R Z2483 u108 108),Z3719⟩,⟨(R u78 Z722 78),Z1810,Z2806,Z3899⟩,⟨(R Z986 u91 91),Z2019,(R (R Z3101 u108 108) u122 122),Z4031⟩⟩,⟨⟨Z141,Z1215,Z2361,Z3524⟩,⟨(R u78 (R u76 Z496 76) 78),(R Z1548 u96 96),(R (R Z2588 u116 116) u122 122),Z3773⟩,⟨(R u76 Z810 76),(R u37 Z1880 37),(R Z2858 u127 127),(R Z3963 u15 15)⟩,⟨Z1032,Z2053,(R u63 Z3225 63),Z4083⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4117,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1081 21),Z2126,Z3325⟩,⟨(R u78 Z290 78),Z1288,(R u63 Z2399 63),Z3616⟩,⟨Z556,Z1712,(R Z2645 u116 116),Z3826⟩,⟨Z903,(R u37 Z1913 37),(R u57 Z2923 57),Z3995⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4135,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1142 21),(R (R Z2194 u44 44) u59 59),Z3424⟩,⟨Z399,(R u27 Z1355 27),Z2444,Z3666⟩,⟨(R u78 Z648 78),Z1765,(R Z2778 u62 62),Z3864⟩,⟨(R u27 Z944 27),(R u37 Z1970 37),(R u121 Z2944 121),(R Z4014 u62 62)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4154,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1189,(R u101 Z2304 101),Z3501⟩,⟨(R u65 Z450 65),(R u85 Z1490 85),(R Z2487 u108 108),Z3735⟩,⟨Z764,(R u100 Z1851 100),(R u63 Z2814 63),Z3905⟩,⟨Z992,Z2027,(R u63 (R u57 Z3117 57) 63),Z4039⟩⟩,⟨⟨Z173,Z1224,Z2367,Z3563⟩,⟨(R u76 Z500 76),(R u32 Z1620 32),(R (R Z2593 u116 116) u122 122),Z3780⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1889 101),(R (R Z2880 u52 52) u64 64),(R Z3970 u15 15)⟩,⟨(R Z1040 u116 116),Z2057,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4121,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1105 85),(R (R Z2141 u44 44) u58 58),Z3331⟩,⟨(R (R Z322 u5 5) u15 15),(R (R Z1311 u28 28) u58 58),Z2415,Z3620⟩,⟨(R u76 Z605 76),(R Z1734 u36 36),(R u37 (R u21 Z2716 21) 37),Z3830⟩,⟨Z923,(R u101 Z1934 101),(R u57 Z2927 57),Z3999⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4139 u62 62),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1158 85),(R Z2217 u108 108),Z3430⟩,⟨Z403,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R Z2459 u64 64),Z3696⟩,⟨(R u78 Z701 78),(R Z1788 u36 36),Z2793,Z3880⟩,⟨(R u27 Z956 27),(R u101 Z1987 101),(R u121 Z3039 121),Z4023⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4158 u62 62),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1196 32),(R u101 Z2320 101),Z3509⟩,⟨Z479,(R u32 Z1511 32),(R u121 Z2516 121),Z3758⟩,⟨Z775,(R (R u100 Z1867 100) u116 116),(R u63 Z2826 63),Z3910⟩,⟨(R (R Z1013 u28 28) u52 52),(R u100 Z2043 100),(R u121 Z3138 121),Z4043⟩⟩,⟨⟨(R u100 Z177 100),(R Z1232 u96 96),(R u78 Z2371 78),Z3569⟩,⟨(R u78 Z504 78),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2610,Z3787⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1895 101),(R (R Z2885 u52 52) u64 64),(R Z3974 u15 15)⟩,⟨(R u85 Z1060 85),(R u57 Z2070 57),Z3304,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4126,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1109 85),(R (R Z2166 u108 108) u122 122),Z3341⟩,⟨Z335,Z1325,(R Z2429 u127 127),Z3639⟩,⟨(R (R u76 Z614 76) u108 108),(R u100 Z1751 100),(R u101 (R u85 Z2742 85) 101),Z3841⟩,⟨Z927,(R u101 Z1939 101),(R u121 Z2936 121),Z4004⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4144,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1168 85),(R Z2221 u108 108),Z3471⟩,⟨(R u1 Z420 1),(R u76 Z1440 76),Z2470,Z3713⟩,⟨(R u78 Z718 78),(R u100 Z1799 100),Z2797,Z3884⟩,⟨Z981,(R u101 Z1998 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4027⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4165 u62 62),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1201,Z2340,Z3517⟩,⟨(R u76 Z488 76),(R u78 Z1536 78),(R (R Z2562 u52 52) u58 58),Z3762⟩,⟨(R u78 (R u76 Z804 76) 78),(R u37 Z1873 37),Z2842,Z3915⟩,⟨Z1020,(R u100 Z2048 100),(R Z3206 u122 122),Z4047⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u57 (R u27 Z1239 27) 57),(R u78 Z2375 78),Z3575⟩,⟨(R u27 Z532 27),(R u37 (R u1 Z1666 1) 37),(R (R Z2618 u52 52) u59 59),Z3810⟩,⟨Z883,(R u101 (R Z1904 u69 69) 101),Z2899,(R (R Z3979 u15 15) u62 62)⟩,⟨(R u85 Z1065 85),(R u121 Z2093 121),(R (R Z3314 u96 96) u127 127),Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4114,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1077 21),(R u121 Z2109 121),Z3321⟩,⟨(R u78 Z284 78),(R u121 Z1268 121),(R u63 Z2388 63),Z3613⟩,⟨(R u76 Z545 76),(R u101 (R u65 Z1698 65) 101),(R Z2642 u116 116),Z3823⟩,⟨Z899,(R u37 Z1910 37),(R Z2908 u116 116),Z3989⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4131 u62 62),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1130 21),Z2188,Z3403⟩,⟨(R Z352 u69 69),(R Z1338 u122 122),Z2435,Z3661⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1757,Z2766,Z3861⟩,⟨Z936,(R u37 Z1960 37),(R u121 Z2941 121),Z4011⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4150,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1182,(R u37 Z2287 37),Z3491⟩,⟨(R u65 Z446 65),(R u85 Z1475 85),(R Z2484 u108 108),Z3721⟩,⟨(R u78 Z723 78),Z1811,(R u63 Z2811 63),Z3900⟩,⟨(R Z988 u91 91),Z2020,(R (R (R Z3102 u108 108) u116 116) u122 122),(R Z4032 u62 62)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1218,(R u78 Z2362 78),Z3525⟩,⟨(R u78 (R u76 Z497 76) 78),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R Z2589 u116 116) u122 122),Z3774⟩,⟨(R u78 (R u76 Z814 76) 78),(R u37 Z1882 37),Z2859,(R Z3964 u15 15)⟩,⟨(R Z1037 u116 116),(R u100 Z2054 100),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4118,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1083 21),Z2135,Z3326⟩,⟨(R u78 Z291 78),Z1294,Z2409,Z3617⟩,⟨(R Z564 u91 91),Z1729,Z2646,Z3827⟩,⟨Z906,(R u37 Z1914 37),(R u57 Z2924 57),Z3996⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4136,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1154 u31 31),(R (R Z2195 u44 44) u59 59),Z3425⟩,⟨Z400,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2450,Z3668⟩,⟨Z657,Z1782,Z2790,Z3866⟩,⟨(R u27 Z945 27),(R u37 Z1972 37),(R (R u121 Z2945 121) u122 122),Z4017⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4155,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1191 32),(R u101 Z2311 101),Z3505⟩,⟨Z455,(R u85 Z1493 85),Z2488,Z3746⟩,⟨Z771,(R u100 Z1857 100),(R u63 Z2815 63),Z3907⟩,⟨Z995,Z2031,(R u63 (R u57 Z3118 57) 63),Z4040⟩⟩,⟨⟨(R u100 Z174 100),Z1227,(R u78 Z2368 78),Z3564⟩,⟨(R u76 Z501 76),(R u32 (R (R Z1627 u28 28) u31 31) 32),Z2594,Z3783⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1890 101),(R (R Z2881 u52 52) u64 64),(R Z3971 u15 15)⟩,⟨(R Z1041 u116 116),Z2061,(R u63 (R (R Z3237 u31 31) u59 59) 63),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4122 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1106 85),(R Z2142 u58 58),Z3333⟩,⟨Z331,(R (R Z1312 u28 28) u58 58),Z2417,Z3632⟩,⟨(R u76 Z608 76),(R Z1735 u36 36),(R u37 (R u21 Z2719 21) 37),Z3832⟩,⟨Z924,(R u101 Z1936 101),(R u57 Z2928 57),Z4000⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4141,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1159 85),(R Z2218 u108 108),Z3441⟩,⟨Z404,(R u76 Z1434 76),(R (R Z2460 u44 44) u64 64),Z3707⟩,⟨(R u78 Z704 78),(R u100 Z1796 100),Z2794,Z3881⟩,⟨Z959,(R u101 Z1995 101),Z3052,Z4024⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4159 u62 62),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1197 32),Z2325,Z3510⟩,⟨(R (R Z480 u12 12) u14 14),(R (R Z1525 u14 14) u62 62),Z2537,Z3759⟩,⟨Z777,(R (R (R u100 Z1868 100) u108 108) u116 116),Z2829,Z3911⟩,⟨(R (R Z1014 u28 28) u52 52),(R u100 Z2044 100),Z3198,Z4044⟩⟩,⟨⟨(R u76 Z178 76),(R Z1233 u96 96),Z2372,Z3570⟩,⟨Z505,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2613,Z3789⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1896 101),Z2887,(R Z3976 u15 15)⟩,⟨(R u85 Z1061 85),(R u57 Z2074 57),Z3307,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4127,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1110 85),(R (R Z2167 u108 108) u122 122),Z3351⟩,⟨Z343,Z1326,(R Z2431 u127 127),Z3644⟩,⟨(R (R u76 Z615 76) u108 108),(R u100 Z1752 100),(R u101 (R u85 Z2745 85) 101),Z3854⟩,⟨Z929,(R u101 Z1941 101),(R u121 Z2937 121),Z4007⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4145,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1169 85),Z2222,Z3472⟩,⟨Z429,(R (R Z1442 u91 91) u96 96),Z2475,Z3715⟩,⟨(R u78 Z719 78),(R u100 Z1800 100),Z2802,Z3885⟩,⟨(R Z983 u91 91),(R u101 Z2000 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4028⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1202 32),(R (R Z2353 u14 14) u62 62),Z3519⟩,⟨(R u76 Z489 76),(R u78 Z1543 78),(R (R Z2563 u52 52) u58 58),Z3763⟩,⟨(R u78 Z805 78),(R u37 Z1874 37),Z2851,(R Z3916 u62 62)⟩,⟨Z1021,(R u100 Z2049 100),(R Z3207 u122 122),(R Z4048 u62 62)⟩⟩,⟨⟨(R u76 Z184 76),(R u57 Z1242 57),Z2382,Z3577⟩,⟨(R (R Z534 u12 12) u15 15),(R u37 (R u1 Z1672 1) 37),(R (R Z2619 u52 52) u59 59),Z3816⟩,⟨Z894,Z1905,Z2900,Z3981⟩,⟨(R u85 Z1066 85),(R u121 Z2096 121),(R (R Z3315 u96 96) u127 127),Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4115,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1078 21),Z2112,Z3322⟩,⟨(R u78 Z287 78),(R u121 Z1271 121),(R u63 Z2390 63),Z3614⟩,⟨(R u76 Z547 76),(R u101 (R u65 Z1703 65) 101),(R Z2643 u116 116),Z3824⟩,⟨Z900,(R u37 Z1911 37),Z2909,Z3991⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4133,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1133 21),(R (R Z2191 u44 44) u59 59),Z3412⟩,⟨Z358,(R Z1339 u122 122),Z2437,Z3663⟩,⟨(R u78 Z645 78),Z1758,Z2769,Z3862⟩,⟨(R u27 Z941 27),(R u37 Z1961 37),(R u121 Z2942 121),Z4012⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4151,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1187 32),(R u37 Z2290 37),Z3495⟩,⟨(R u65 Z447 65),(R u85 Z1481 85),Z2485,Z3722⟩,⟨Z761,Z1817,Z2812,Z3901⟩,⟨Z989,Z2021,(R (R (R Z3104 u108 108) u116 116) u122 122),Z4036⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z1220,(R u78 Z2365 78),Z3540⟩,⟨(R u78 (R u76 Z498 76) 78),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R Z2591 u116 116) u122 122),Z3775⟩,⟨(R u78 (R u76 Z816 76) 78),(R u37 Z1885 37),Z2863,(R Z3967 u15 15)⟩,⟨(R Z1038 u116 116),(R u100 Z2055 100),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4119,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1085 21),(R (R Z2138 u44 44) u58 58),Z3327⟩,⟨(R u78 Z293 78),Z1305,Z2412,Z3618⟩,⟨(R u76 Z594 76),Z1730,Z2700,Z3828⟩,⟨Z908,(R u101 Z1932 101),(R u57 Z2925 57),Z3997⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4137,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1156 85),(R Z2196 u59 59),Z3427⟩,⟨Z401,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R (R Z2456 u44 44) u64 64),Z3670⟩,⟨(R Z670 u69 69),Z1785,Z2791,Z3868⟩,⟨Z946,(R u101 Z1985 101),(R u121 Z3027 121),Z4020⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4156,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 Z1193 32),(R u101 Z2313 101),Z3506⟩,⟨Z459,Z1500,(R u57 Z2490 57),Z3749⟩,⟨Z772,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u63 Z2823 63),Z3908⟩,⟨(R Z1010 u28 28),(R Z2034 u36 36),(R u57 Z3124 57),Z4041⟩⟩,⟨⟨(R u76 Z175 76),(R Z1229 u96 96),Z2369,Z3566⟩,⟨(R u78 Z502 78),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2606,Z3784⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1891 101),(R Z2883 u64 64),(R Z3972 u15 15)⟩,⟨(R u21 Z1044 21),Z2064,Z3301,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4124,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1107 85),(R (R Z2143 u44 44) u58 58),Z3337⟩,⟨Z333,(R (R Z1314 u28 28) u58 58),Z2421,Z3635⟩,⟨(R u76 Z612 76),(R u100 Z1749 100),(R u37 (R u21 Z2720 21) 37),Z3833⟩,⟨Z925,(R u101 Z1937 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4002⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4142,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1166 85),(R Z2219 u108 108),Z3445⟩,⟨Z405,Z1435,(R (R Z2461 u44 44) u64 64),Z3708⟩,⟨(R u78 Z705 78),(R u100 Z1797 100),Z2795,Z3882⟩,⟨Z968,(R u101 Z1996 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4025⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4162,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1199 32),Z2329,Z3512⟩,⟨(R (R Z481 u12 12) u14 14),(R u78 Z1532 78),Z2541,Z3760⟩,⟨(R u32 Z797 32),(R (R (R u100 Z1869 100) u108 108) u116 116),Z2838,Z3913⟩,⟨(R (R Z1015 u28 28) u52 52),Z2045,Z3199,Z4045⟩⟩,⟨⟨(R u100 Z180 100),(R Z1234 u96 96),(R u78 Z2373 78),Z3572⟩,⟨Z512,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R Z2615 u52 52) u59 59),Z3791⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1898 101),Z2893,(R Z3977 u15 15)⟩,⟨(R u85 Z1062 85),(R u57 Z2080 57),(R (R Z3312 u96 96) u127 127),Z4094⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4128,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1111 85),(R Z2168 u122 122),Z3357⟩,⟨Z344,Z1328,(R Z2432 u127 127),Z3645⟩,⟨(R (R u76 Z616 76) u108 108),(R u100 Z1753 100),(R u101 (R u85 Z2746 85) 101),Z3858⟩,⟨Z930,Z1957,(R u121 Z2938 121),Z4008⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4146 u62 62),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1170 85),Z2276,Z3473⟩,⟨(R u65 Z434 65),Z1447,Z2481,Z3716⟩,⟨(R u78 Z720 78),(R u100 Z1801 100),Z2803,Z3886⟩,⟨(R Z984 u91 91),Z2009,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4029⟩⟩,⟨⟨(R u65 Z130 65),Z1205,Z2358,Z3521⟩,⟨(R u78 Z491 78),(R u78 Z1545 78),(R (R Z2565 u52 52) u58 58),Z3764⟩,⟨(R u78 Z807 78),(R u37 Z1875 37),(R Z2853 u127 127),(R Z3961 u15 15)⟩,⟨Z1026,(R u100 Z2050 100),(R Z3209 u122 122),Z4081⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u57 Z1245 57),Z2383,Z3578⟩,⟨(R u76 Z539 76),(R u37 (R u1 Z1677 1) 37),(R Z2620 u59 59),Z3817⟩,⟨Z896,(R u37 Z1906 37),Z2905,Z3982⟩,⟨(R u85 Z1068 85),(R u121 Z2100 121),Z3317,Z4098⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
