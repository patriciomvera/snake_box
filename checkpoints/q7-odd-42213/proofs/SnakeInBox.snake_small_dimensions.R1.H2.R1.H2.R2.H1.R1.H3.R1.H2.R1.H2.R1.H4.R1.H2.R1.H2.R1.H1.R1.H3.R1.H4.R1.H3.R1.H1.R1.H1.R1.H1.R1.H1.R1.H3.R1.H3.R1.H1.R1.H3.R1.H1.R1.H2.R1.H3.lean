import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2695783 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10469531676) (lf 57349) (lf 57349)) (lf 128104447385737) (lf 7449747535) (lf 9445818464106941382832)) (node (node (lf 86321394720901) (lf 13087719478) (lf 86321394720901) (lf 86321394720901)) (lf 7583703057) (lf 52232641372183) (lf 141304157569248)) (node (lf 14429642887) (lf 16845873339) (lf 6510338135) (lf 3506485)) (node (lf 10805813393) (lf 6778560517) (lf 136355080077480) (lf 3375461))) (node (node (node (lf 1409359877) (lf 12215148598) (lf 1409359877) (lf 1409359877)) (lf 1925295) (lf 16040714383) (lf 1859763)) (node (node (lf 82209907429036952849072140) (lf 15301640259) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3691405331) (lf 6376087635) (lf 3383707)) (node (lf 12550627475) (lf 33538661785629) (lf 53332689952801) (lf 3506497)) (node (lf 29139809902597) (lf 5839118407) (lf 68727060930605) (lf 3375473))) (node (node (node (lf 4764803079) (lf 16107044899) (lf 4764803079) (lf 4764803079)) (lf 11611185293) (lf 123709085573265) (lf 1007707)) (node (node (lf 12013723795) (lf 131955623329876) (lf 12013723795) (lf 12013723795)) (lf 1387137825643986964) (lf 53332555767837) (lf 3293463)) (node (lf 103914386186381) (lf 516155) (lf 1153045214430625952) (lf 3391821)) (node (lf 8412490009117514285188) (lf 12175328519692063703106) (lf 9298226494919463764140) (lf 3441021))) (node (node (node (lf 1140924423) (lf 131952670539816) (lf 1140924423) (lf 1140924423)) (lf 12819226791) (lf 14698602707) (lf 1153060609606910140)) (node (node (lf 1252030384766599174) (lf 15301697636) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 100617327796375) (lf 139103053766813) (lf 3408169)) (node (lf 999887088542466190) (lf 175926021586976) (lf 1044961022799544484) (lf 3391835)) (node (lf 783718705347707014) (lf 7315497029) (lf 62129722499121) (lf 100065222246416)))) (node (node (node (node (lf 9518817198302440767492) (lf 123155772080156) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044928033423917192) (lf 7449862223) (lf 1007667)) (node (node (lf 918828891648401540) (lf 125356540198966) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318390276241) (lf 1540282755446259734) (lf 3195139)) (node (lf 10738647176) (lf 9224227824150620029082) (lf 12913153249393756520526) (lf 3424567)) (node (lf 1335331) (lf 125908377247941) (lf 909419) (lf 3506533))) (node (node (node (lf 4630683653) (lf 1597603) (lf 4630683653) (lf 4630683653)) (lf 1417261) (lf 7583965263) (lf 16712130743)) (node (node (lf 7674566190327676371080) (lf 1597547) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12148170899) (lf 14967070875) (lf 3326217)) (node (lf 1286173) (lf 103916399665309) (lf 12986944728738600452128) (lf 3375433)) (node (lf 55528894275589) (lf 117661100425350) (lf 110016382146554406048989228) (lf 3482023))) (node (node (node (lf 4765048839) (lf 16912449571) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 132505178579089) (lf 1135045110511911098)) (node (node (lf 29139004465171) (lf 125358687682646) (lf 29139004465171) (lf 29139004465171)) (lf 12617949362) (lf 68725718556749) (lf 3326235)) (node (lf 846764701413228684) (lf 4228341815) (lf 59930162520101) (lf 3375445)) (node (lf 30239321546759) (lf 1925325) (lf 7584210991) (lf 3359103))) (node (node (node (lf 2751602697) (lf 12080144436) (lf 2751602697) (lf 2751602697)) (lf 8781505959783715618958) (lf 51132995510293) (lf 7449862207)) (node (node (lf 12282159251) (lf 138553766936676) (lf 12282159251) (lf 12282159251)) (lf 1107986125593821334) (lf 139103322218701) (lf 3522857)) (node (lf 1318945) (lf 581699) (lf 7449665575) (lf 3277149)) (node (lf 22542605918217) (lf 14027432133) (lf 13577312605488510795824) (lf 117657408552976)))) (node (node (node (node (lf 1597573) (lf 131951865233436) (lf 1597573) (lf 1597573)) (lf 483373) (lf 14966989007) (lf 1666398938913718322)) (node (node (lf 9731956871) (lf 16644489270) (lf 9731956871) (lf 9731956871)) (lf 797232803100295312) (lf 1108007568553951430) (lf 3293443)) (node (lf 10738647176) (lf 8389107771) (lf 15101321431) (lf 3359035)) (node (lf 811043) (lf 1026932878448541828) (lf 1958123) (lf 3424615))) (node (node (node (lf 13221568645) (lf 14362632278) (lf 13221568645) (lf 13221568645)) (lf 4094009381) (lf 5436448785) (lf 140754200477928)) (node (node (lf 7674638256168252833928) (lf 2031811) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 6863008549520194945170) (lf 53332555817045) (lf 3522833)) (node (lf 51129505521685) (lf 139100905971885) (lf 141302345490593) (lf 3490121)) (node (lf 99517413531813) (lf 180325276237892) (lf 132507057823917) (lf 3391859))) (node (node (node (lf 10134610055) (lf 11274838056) (lf 10134610055) (lf 10134610055)) (lf 7449485359) (lf 5839167571) (lf 1711436586065690684)) (node (node (lf 46731190509573) (lf 16644751446) (lf 46731190509573) (lf 46731190509573)) (lf 1499191) (lf 105180088500219139439820828) (lf 3293473)) (node (lf 10805797015) (lf 105015844192430) (lf 1603336999258325028) (lf 3490133)) (node (lf 3691372583) (lf 1794243) (lf 909359) (lf 3473791))) (node (node (node (lf 11342520455) (lf 123157382692916) (lf 11342520455) (lf 11342520455)) (lf 3288719377) (lf 12544200348022960848916) (lf 210014103650366)) (node (node (lf 1761431) (lf 2031851) (lf 1761431) (lf 1761431)) (lf 4228358203) (lf 121510330736797) (lf 3260715)) (node (lf 6509830161) (lf 1630403) (lf 196819158614054) (lf 3318163)) (node (lf 1333088032240467976) (lf 15906480325) (lf 132507057856689) (lf 131951059927056)))) (node (node (node (node (lf 1335443) (lf 11275624488) (lf 1335443) (lf 1335443)) (lf 1532077) (lf 16040714439) (lf 2023603)) (node (node (lf 927837190414786694) (lf 14362001475) (lf 927837190414786694) (lf 927837190414786694)) (lf 3691421747) (lf 1108007568553853078) (lf 3416479)) (node (lf 1270064576834273307) (lf 8389107765) (lf 1008928926708973774) (lf 3375425)) (node (lf 1859747) (lf 647239) (lf 68727060930661) (lf 3178861))) (node (node (node (lf 882795696314450053) (lf 15302156388) (lf 882795696314450053) (lf 882795696314450053)) (lf 11879686309) (lf 7583965201) (lf 2056315)) (node (node (lf 3422724115) (lf 123159530176596) (lf 3422724115) (lf 3422724115)) (lf 33538661720085) (lf 51133398294557) (lf 3162391)) (node (lf 51131384569869) (lf 1135011022429913260) (lf 1013431976714698912) (lf 3244363)) (node (lf 125905424130181) (lf 180325276237832) (lf 139104127590605) (lf 3219847))) (node (node (node (lf 13355901063) (lf 123156577386536) (lf 13355901063) (lf 13355901063)) (lf 7449600047) (lf 5839151123) (lf 141304224653501)) (node (node (lf 10182981046450943836164) (lf 15772418144) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1396146124410372118) (lf 139103322218715) (lf 3326245)) (node (lf 10403111055) (lf 4094042145) (lf 128108474179749) (lf 3424599)) (node (lf 96218610196615) (lf 5436448837) (lf 1974385) (lf 9663963152))) (node (node (node (lf 11342585993) (lf 131953475846196) (lf 11342585993) (lf 11342585993)) (lf 7583703085) (lf 14295908548) (lf 141304224686305)) (node (node (lf 12282159251) (lf 138554572243056) (lf 12282159251) (lf 12282159251)) (lf 94905178124558541550665754) (lf 1826911) (lf 3375413)) (node (lf 15100813469) (lf 5704884293) (lf 136904835899561) (lf 3473761)) (node (lf 128104984289447) (lf 8707854109071898083468) (lf 9445818464107210014928) (lf 10940022812))))) (node (node (node (node (node (lf 155653) (lf 13087506460) (lf 155653) (lf 155653)) (lf 792726454291169416) (lf 6375989319) (lf 9445818463007429755056)) (node (node (lf 95118293082253) (lf 116560447045686) (lf 95118293082253) (lf 95118293082253)) (lf 97318524493969) (lf 1540282755446358086) (lf 141303889133792)) (node (lf 14429905047) (lf 12819325083) (lf 6510338127) (lf 3522869)) (node (lf 15100813469) (lf 55531042086981) (lf 136355549880488) (lf 3391845))) (node (node (node (lf 2483101701) (lf 548899) (lf 2483101701) (lf 2483101701)) (lf 1532067) (lf 8781650092566125265038) (lf 1728691)) (node (node (lf 82209907429036952849072136) (lf 15302418532) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 92484965266054652776169490) (lf 104576584825608357357961242) (lf 3178761)) (node (lf 14698111123) (lf 68723570810925) (lf 53332555735073) (lf 3522881)) (node (lf 55528894308389) (lf 5839052807) (lf 68726792429645) (lf 3408241))) (node (node (node (lf 1543626759) (lf 16107462768) (lf 1543626759) (lf 1543626759)) (lf 15906218149) (lf 132505178595473) (lf 1007675)) (node (node (lf 12013756563) (lf 16644735060) (lf 12013756563) (lf 12013756563)) (lf 11363464594523139899412) (lf 68725987057741) (lf 3326231)) (node (lf 121508719730843) (lf 4228309039) (lf 1859683) (lf 3359055)) (node (lf 1368103) (lf 1695949) (lf 1957999) (lf 3473789))) (node (node (node (lf 2751537159) (lf 16644374568) (lf 2751537159) (lf 2751537159)) (lf 11745419407) (lf 14430134419) (lf 1153060609606779068)) (node (node (lf 1252047976952643590) (lf 15772450916) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 855784546461073558) (lf 123709890928845) (lf 3424553)) (node (lf 999903581619568790) (lf 175925887369248) (lf 1062975421309026468) (lf 3440987)) (node (lf 819750800901554310) (lf 7315628109) (lf 1657386792662171728) (lf 9664225296)))) (node (node (node (node (lf 1106053) (lf 125354795368476) (lf 1106053) (lf 1106053)) (lf 1044931881915957384) (lf 7449731087) (lf 811091)) (node (node (lf 918828892453732493) (lf 12214689846) (lf 918828892453732493) (lf 918828892453732493)) (lf 132503030833321) (lf 12617996332616565440534) (lf 3227907)) (node (lf 10738647176) (lf 1548349) (lf 123710025195735) (lf 3473719)) (node (lf 303139) (lf 117111747289221) (lf 876643) (lf 3539301))) (node (node (node (lf 4630814725) (lf 14227767331) (lf 4630814725) (lf 4630814725)) (lf 3288703013) (lf 62128917192783) (lf 16577650871)) (node (node (lf 7674638247921714299016) (lf 16107044931) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550856883) (lf 14698569883) (lf 3178765)) (node (lf 51129505521691) (lf 139100906021045) (lf 1585320401457250336) (lf 3408201)) (node (lf 88253503491431971867082756) (lf 5436399685) (lf 110016824881924623630434348) (lf 3506545))) (node (node (node (lf 10134560903) (lf 16912769148) (lf 10134560903) (lf 10134560903)) (lf 1433647) (lf 132506252353681) (lf 2072701)) (node (node (lf 46731190509587) (lf 14362173526) (lf 46731190509587) (lf 46731190509587)) (lf 12148162724) (lf 51132995575837) (lf 3522845)) (node (lf 990879889489084556) (lf 4228309039) (lf 59930162274341) (lf 3391829)) (node (lf 3691323431) (lf 1695939) (lf 7584211023) (lf 3383707))) (node (node (node (lf 9740061023700435124228) (lf 13087703092) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1450033) (lf 1531274456545771588) (lf 210014909087838)) (node (node (lf 14429642899) (lf 16107044971) (lf 14429642899) (lf 14429642899)) (lf 1107989974220062870) (lf 123709890863261) (lf 3162411)) (node (lf 2214830097) (lf 680003) (lf 196819964149830) (lf 3293533)) (node (lf 26940786647049) (lf 14832771277) (lf 1657386792661942320) (lf 123154966773776)))) (node (node (node (node (lf 1204359) (lf 16644276252) (lf 1204359) (lf 1204359)) (lf 10994736881380318609442) (lf 16040730831) (lf 2056439)) (node (node (lf 11745239183) (lf 138550679928886) (lf 11745239183) (lf 11745239183)) (lf 1080961229026328744) (lf 999917328870719638) (lf 3318163)) (node (lf 1310856) (lf 68723570860085) (lf 15101321423) (lf 3391803)) (node (lf 1351843) (lf 1026937276495052932) (lf 1925347) (lf 3457383))) (node (node (node (lf 11074117765) (lf 15033172003) (lf 11074117765) (lf 11074117765)) (lf 3020201997) (lf 62128917192781) (lf 17181909238)) (node (node (lf 1204243) (lf 16912449603) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 68725987057755) (lf 3358995)) (node (lf 51131384602653) (lf 139100905971869) (lf 141302345474257) (lf 3539273)) (node (lf 125905692598437) (lf 1477224662940811272) (lf 139104396091597) (lf 3252619))) (node (node (node (lf 11208351879) (lf 13087604776) (lf 11208351879) (lf 11208351879)) (lf 4228243495) (lf 6107603027) (lf 1711436586065559612)) (node (node (lf 46732801187861) (lf 138552827412566) (lf 46732801187861) (lf 46732801187861)) (lf 34638307581975) (lf 105181121531399715726917660) (lf 3178789)) (node (lf 14966595739) (lf 4228358193) (lf 1603340847750348836) (lf 3539285)) (node (lf 3691307015) (lf 1925339) (lf 7449731119) (lf 3506559))) (node (node (node (lf 9731907717) (lf 125356405981236) (lf 9731907717) (lf 9731907717)) (lf 7583703087) (lf 1531274456545656852) (lf 1720442135247568958)) (node (node (lf 12282159239) (lf 16912449643) (lf 12282159239) (lf 12282159239)) (lf 4094124083) (lf 139103053717661) (lf 3309867)) (node (lf 1297089471455658000) (lf 1728707) (lf 196819963920422) (lf 3375457)) (node (lf 1333091880732508168) (lf 13758931085) (lf 141303419347121) (lf 16644177936)))) (node (node (node (node (lf 1597587) (lf 12080021539) (lf 1597587) (lf 1597587)) (lf 1925293) (lf 13893165199) (lf 2056419)) (node (node (lf 1187857) (lf 14362894422) (lf 1187857) (lf 1187857)) (lf 3959857203) (lf 9076798001593970114710) (lf 3449251)) (node (lf 10537361555) (lf 4094009373) (lf 1843297) (lf 3408193)) (node (lf 1351717) (lf 712775) (lf 62129722662989) (lf 3309933))) (node (node (node (lf 1105927) (lf 1925155) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 62128917192721) (lf 1024123)) (node (node (lf 1812127763) (lf 125358553464916) (lf 1812127763) (lf 1812127763)) (lf 11363464594523139899412) (lf 68725718605853) (lf 3211543)) (node (lf 85837127663781805736230924) (lf 1135011022429847708) (lf 1153045214564941984) (lf 3260747)) (node (lf 125906229502117) (lf 180325276221448) (lf 139104127590573) (lf 3375485))) (node (node (node (lf 13356032135) (lf 125355600674856) (lf 13356032135) (lf 13356032135)) (lf 7449468943) (lf 14430150867) (lf 141304224522429)) (node (node (lf 1237015) (lf 131956428636256) (lf 1237015) (lf 1237015)) (lf 1396149973036613654) (lf 123709890977949) (lf 3227943)) (node (lf 12819062935) (lf 175926021685296) (lf 130307497435301) (lf 3473751)) (node (lf 100616656707719) (lf 6241787981) (lf 62129856946257) (lf 10939924496))) (node (node (node (lf 756683911430455428) (lf 16644472884) (lf 756683911430455428) (lf 756683911430455428)) (lf 3288670225) (lf 120960574963908) (lf 141303956250849)) (node (node (lf 14429642899) (lf 16913465468) (lf 14429642899) (lf 14429642899)) (lf 12819341499) (lf 53332690034775) (lf 3391797)) (node (lf 1319057) (lf 6778626117) (lf 136905372803241) (lf 3490145)) (node (lf 128104447402121) (lf 1695823) (lf 9445818464107210014896) (lf 92369446043676))))) (node (node (node (node (node (lf 548871) (lf 116558702215196) (lf 548871) (lf 548871)) (lf 1044931881915957412) (lf 7449731143) (lf 1007715)) (node (node (lf 112710479126669) (lf 117659958689846) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849705) (lf 1540282755446358038) (lf 3162371)) (node (lf 118209782145159) (lf 12550824091) (lf 6376087639) (lf 3359031)) (node (lf 123705863938193) (lf 55531042021381) (lf 1925227) (lf 3424613))) (node (node (node (lf 2483134469) (lf 1597475) (lf 2483134469) (lf 2483134469)) (lf 1925307) (lf 1712209) (lf 1126035161941164210)) (node (node (lf 82209907429036952849055752) (lf 876611) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12282405043) (lf 14967087323) (lf 3211529)) (node (lf 14698373275) (lf 68723570810909) (lf 1585320401457348688) (lf 3547567)) (node (lf 55528088969221) (lf 118211393151111) (lf 68726792429613) (lf 3441009))) (node (node (node (lf 2617434119) (lf 2031651) (lf 2617434119) (lf 2617434119)) (lf 12684992653) (lf 132506252353741) (lf 16980599003)) (node (node (lf 14161240211) (lf 138552693194836) (lf 14161240211) (lf 14161240211)) (lf 1387141674136010772) (lf 53332555702301) (lf 3162395)) (node (lf 121508719763613) (lf 516151) (lf 827491) (lf 3178833)) (node (lf 30239724216359) (lf 1679555) (lf 925807) (lf 3506557))) (node (node (node (lf 1140924421) (lf 138549740404776) (lf 1140924421) (lf 1140924421)) (lf 16040452263) (lf 1744981) (lf 1139548160517701820)) (node (node (lf 1252047979033059334) (lf 131956697071716) (lf 1252047979033059334) (lf 1252047979033059334)) (lf 1107989974220161190) (lf 139103322218709) (lf 3457321)) (node (lf 999903581619536014) (lf 1597507) (lf 1062977070777794724) (lf 3490139)) (node (lf 1384489) (lf 7315496973) (lf 1657386792662171696) (lf 13087408144)))) (node (node (node (node (lf 1204357) (lf 10469859356) (lf 1204357) (lf 1204357)) (lf 1044931881915941000) (lf 100949364644900102929432590) (lf 811059)) (node (node (lf 918828892453707908) (lf 15772074038) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030833297) (lf 118211661586583) (lf 3252619)) (node (lf 1310870) (lf 4094124085) (lf 15101321435) (lf 3506487)) (node (lf 319523) (lf 125908377182341) (lf 1007723) (lf 3359079))) (node (node (node (lf 9463472261) (lf 14228414548) (lf 9463472261) (lf 9463472261)) (lf 4094042157) (lf 6510223437) (lf 141303956300009)) (node (node (lf 7674638256168252850316) (lf 16107724912) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12282388627) (lf 9224371956933029675162) (lf 3211535)) (node (lf 33537051025429) (lf 139100906021021) (lf 1585320401323032608) (lf 3424585)) (node (lf 88255274378863047984037892) (lf 4765294601) (lf 110016824868412175078228012) (lf 3539313))) (node (node (node (lf 11208302727) (lf 98967321215016) (lf 11208302727) (lf 11208302727)) (lf 3288719399) (lf 1080978823360118928) (lf 68727732019293)) (node (node (lf 46732801122323) (lf 15772336214) (lf 46732801122323) (lf 46732801122323)) (lf 103366241173668) (lf 68725718556701) (lf 3211553)) (node (lf 990895282853224602) (lf 12819325111) (lf 1603340847750594628) (lf 3424597)) (node (lf 2751782919) (lf 1794255) (lf 7584210991) (lf 3408255))) (node (node (node (lf 9731907719) (lf 116560312827956) (lf 9731907719) (lf 9731907719)) (lf 3288719401) (lf 1531274456545771540) (lf 210014909087806)) (node (node (lf 1237127) (lf 16108052592) (lf 1237127) (lf 1237127)) (lf 9076653868811560468630) (lf 139103322218653) (lf 3195179)) (node (lf 53328528777233) (lf 811075) (lf 196819964149798) (lf 3342685)) (node (lf 10920688686960707141640) (lf 15906513101) (lf 1657386792527724592) (lf 125353990062096)))) (node (node (node (node (lf 1335431) (lf 138548935098396) (lf 1335431) (lf 1335431)) (lf 1433773) (lf 14027448463) (lf 2023651)) (node (node (lf 13892722831) (lf 14227767363) (lf 13892722831) (lf 13892722831)) (lf 1080961229026328720) (lf 1108007568553951382) (lf 3326211)) (node (lf 1270046982634954770) (lf 4094074925) (lf 14967070935) (lf 3277117)) (node (lf 1368227) (lf 1630279) (lf 2056427) (lf 3506535))) (node (node (node (lf 13221601413) (lf 15033720928) (lf 13221601413) (lf 13221601413)) (lf 7315234853) (lf 7584096337) (lf 16712122600)) (node (node (lf 1543675923) (lf 16913031292) (lf 1543675923) (lf 1543675923)) (lf 33538661834789) (lf 53332555816989) (lf 3178773)) (node (lf 33537050976269) (lf 139100905906333) (lf 141302345474209) (lf 3162443)) (node (lf 99517145063557) (lf 1477224662940811272) (lf 139104396091565) (lf 3449251))) (node (node (node (lf 13355835527) (lf 116559507521576) (lf 13355835527) (lf 13355835527)) (lf 7449468967) (lf 5704933395) (lf 1711436585126035516)) (node (node (lf 46732801122309) (lf 125359358771296) (lf 46732801122309) (lf 46732801122309)) (lf 1396149973036711974) (lf 105181121517887267174711324) (lf 3227941)) (node (lf 12819112087) (lf 4228358177) (lf 130307766132933) (lf 3359063)) (node (lf 88858040197222780681601030) (lf 1053962173398220994) (lf 132507191861423) (lf 3539327))) (node (node (node (lf 92918464454789) (lf 12080472116) (lf 92918464454789) (lf 92918464454789)) (lf 3288703017) (lf 120960574963908) (lf 141304224751857)) (node (node (lf 14429642887) (lf 16913358972) (lf 14429642887) (lf 14429642887)) (lf 4228341811) (lf 139103053652125) (lf 3326251)) (node (lf 1319069) (lf 1859779) (lf 136905372803301) (lf 3408225)) (node (lf 1333091880732491784) (lf 15906611405) (lf 141303419314385) (lf 138548129792016)))) (node (node (node (node (lf 873787397950718084) (lf 12080930868) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433763) (lf 16040845519) (lf 2056403)) (node (node (lf 26940249612297) (lf 15033172035) (lf 26940249612297) (lf 26940249612297)) (lf 3557187603) (lf 1794139) (lf 3514795)) (node (lf 12550643867) (lf 8389107757) (lf 53332690051153) (lf 3440961)) (node (lf 29140078370853) (lf 5839052807) (lf 62129722662957) (lf 3342701))) (node (node (node (lf 1543577607) (lf 1335403) (lf 1543577607) (lf 1543577607)) (lf 15906250925) (lf 101553901350691461298487312) (lf 8389615707)) (node (node (lf 82814444134824463330082835) (lf 14227955796) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1387141674136125476) (lf 53332555767885) (lf 3227927)) (node (lf 103914654638235) (lf 1564735) (lf 9445746397716005126304) (lf 3293515)) (node (lf 125906229436549) (lf 647245) (lf 8855504637150434525356) (lf 3391869))) (node (node (node (lf 7305658333200028598407) (lf 11275165736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702695) (lf 14698586323) (lf 139104127525053)) (node (node (lf 47832446984211) (lf 16644833376) (lf 47832446984211) (lf 47832446984211)) (lf 11437260579116744491030) (lf 139103053766869) (lf 3309863)) (node (lf 14966546583) (lf 175926021685280) (lf 1062977070778040516) (lf 3490135)) (node (lf 100617059360903) (lf 7315529805) (lf 62129856946225) (lf 92368640737296))) (node (node (node (lf 9887797121270329483268) (lf 138550545711156) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7583703081) (lf 14765695172) (lf 141304157634800)) (node (lf 118209782145171) (lf 12685107379) (lf 6510338139) (lf 3424565)) (node (lf 1843361) (lf 6778691653) (lf 136355549880548) (lf 3514795)) (node (lf 97318121808009) (lf 5436465223) (lf 8892402629997261095088) (lf 98966515908636))))) (node (node (node (node (node (lf 548883) (lf 117658213859356) (lf 548883) (lf 548883)) (lf 8560081976655523119240) (lf 5302181903) (lf 1007699)) (node (node (lf 95118293049477) (lf 123157516910646) (lf 95118293049477) (lf 95118293049477)) (lf 132503030849681) (lf 1540278906820018198) (lf 3187075)) (node (lf 10805764233) (lf 16845856923) (lf 6376054863) (lf 3408183)) (node (lf 15100813457) (lf 97926681115943859833552900) (lf 893035) (lf 3457381))) (node (node (node (lf 2483200005) (lf 1335363) (lf 2483200005) (lf 2483200005)) (lf 1053944579064430754) (lf 6510223439) (lf 16712130775)) (node (node (lf 6493974569610265067656) (lf 1925187) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550840499) (lf 14832853147) (lf 3293449)) (node (lf 981886983818403986) (lf 95509714816837451367415836) (lf 1585320401457348640) (lf 3342661)) (node (lf 55528894341157) (lf 113263053914246) (lf 110016824881924623630630956) (lf 3457393))) (node (node (node (lf 4764917767) (lf 2031779) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 123709085556881) (lf 16980598971)) (node (node (lf 945853788618670227) (lf 123159664394326) (lf 945853788618670227) (lf 945853788618670227)) (lf 103366241173668) (lf 68725987057693) (lf 3293467)) (node (lf 121508719730829) (lf 516143) (lf 1876069) (lf 3342673)) (node (lf 3154452519) (lf 1794253) (lf 7584211023) (lf 3539325))) (node (node (node (lf 2751537157) (lf 100067638165556) (lf 2751537157) (lf 2751537157)) (lf 12819226767) (lf 51132995625029) (lf 1153060608667254972)) (node (node (lf 1237139) (lf 16644866148) (lf 1237139) (lf 1237139)) (lf 1107989974220161174) (lf 123709890928797) (lf 3506473)) (node (lf 999903581216882830) (lf 565315) (lf 7449894951) (lf 3178845)) (node (lf 26940786663461) (lf 100344827939109294114897932) (lf 13577312605488510795824) (lf 116557896908816)))) (node (node (node (node (lf 1335429) (lf 15771861020) (lf 1335429) (lf 1335429)) (lf 385069) (lf 14027448519) (lf 679987)) (node (node (lf 1216014783430647814) (lf 131953610063926) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 132503030800529) (lf 122609976533143) (lf 3260675)) (node (lf 1228936) (lf 4094124061) (lf 123710025162959) (lf 3522871)) (node (lf 417827) (lf 954875284410613892) (lf 1941739) (lf 3408231))) (node (node (node (lf 11074084997) (lf 14362001443) (lf 11074084997) (lf 11074084997)) (lf 7315267629) (lf 7583965261) (lf 140754200477928)) (node (node (lf 7674638256168252850312) (lf 2031683) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550824083) (lf 1810525) (lf 3490065)) (node (lf 33537319477269) (lf 103915996946589) (lf 141302345490653) (lf 3457353)) (node (lf 88255274414894044026257412) (lf 5436383241) (lf 139104396091621) (lf 3359091))) (node (node (node (lf 13355786375) (lf 100066832859176) (lf 13355786375) (lf 13355786375)) (lf 4228259887) (lf 1728595) (lf 1711436586065690716)) (node (node (lf 29139004465157) (lf 131955757547606) (lf 29139004465157) (lf 29139004465157)) (lf 12617949348) (lf 68725718491165) (lf 3244321)) (node (lf 990895282853224588) (lf 12819292335) (lf 1603340847750594596) (lf 3473749)) (node (lf 30239724199943) (lf 1925327) (lf 909391) (lf 3441023))) (node (node (node (lf 92918464454791) (lf 117659824472116) (lf 92918464454791) (lf 92918464454791)) (lf 62125695688745) (lf 1531270608053633044) (lf 210014908956734)) (node (node (lf 1499287) (lf 2031723) (lf 1499287) (lf 1499287)) (lf 1531963) (lf 139103053717709) (lf 3244331)) (node (lf 6509830173) (lf 1614019) (lf 1612349146315407398) (lf 3211615)) (node (lf 1333091880732508196) (lf 14832738501) (lf 132507057856721) (lf 15771762704)))) (node (node (node (node (lf 1597575) (lf 11274616867) (lf 1597575) (lf 1597575)) (lf 1417379) (lf 14966972615) (lf 2023635)) (node (node (lf 13892706439) (lf 14228676692) (lf 13892706439) (lf 13892706439)) (lf 1466419) (lf 1108003719927611542) (lf 3350935)) (node (lf 1270064574820999186) (lf 4094074909) (lf 14967038159) (lf 3350935)) (node (lf 1466531) (lf 5839118407) (lf 1941613) (lf 3539303))) (node (node (node (lf 13221798021) (lf 15301640227) (lf 13221798021) (lf 13221798021)) (lf 7315365933) (lf 6510223377) (lf 17181909224)) (node (node (lf 1812111379) (lf 117661971955796) (lf 1812111379) (lf 1812111379)) (lf 29140480991253) (lf 68725718605909) (lf 3326229)) (node (lf 51131384569877) (lf 851282596235411612) (lf 1153045214564942032) (lf 3195211)) (node (lf 125906229469349) (lf 180324605132808) (lf 132507057627309) (lf 3187075))) (node (node (node (lf 11208417415) (lf 117659019165736) (lf 11208417415) (lf 11208417415)) (lf 4228243471) (lf 6107619411) (lf 139105067049149)) (node (node (lf 10182836931262867980292) (lf 15033262176) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1396149973036711958) (lf 123709890978005) (lf 3309861)) (node (lf 14966841505) (lf 4228259873) (lf 130307766132901) (lf 3408215)) (node (lf 100617059377319) (lf 1679437) (lf 131407344681134) (lf 85771570872336))) (node (node (node (lf 11342520453) (lf 15772057652) (lf 11342520453) (lf 11342520453)) (lf 3288702993) (lf 14765695186) (lf 141304224751841)) (node (node (lf 14429905047) (lf 16644964464) (lf 14429905047) (lf 14429905047)) (lf 8254906427) (lf 9298167940976811278492) (lf 3227955)) (node (lf 10805813393) (lf 1613893) (lf 132506789388457) (lf 3440993)) (node (lf 128104447402149) (lf 15906480269) (lf 141303419314353) (lf 10469269532)))) (node (node (node (node (lf 1089541) (lf 12214255651) (lf 1089541) (lf 1089541)) (lf 1532079) (lf 14966972559) (lf 2056371)) (node (node (lf 82209907429028706310520840) (lf 15033983072) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 3959873587) (lf 6376104027) (lf 3547567)) (node (lf 14698127515) (lf 8389107741) (lf 53332690051105) (lf 3473729)) (node (lf 55528357437477) (lf 581639) (lf 68727060930637) (lf 3285391))) (node (node (node (lf 2617319431) (lf 1925283) (lf 2617319431) (lf 2617319431)) (lf 12684992677) (lf 132506252353743) (lf 8389615675)) (node (node (lf 10403111059) (lf 15772319828) (lf 10403111059) (lf 10403111059)) (lf 1387141674136125460) (lf 68725987057749) (lf 3277079)) (node (lf 121506840682651) (lf 4228341815) (lf 1153045214564843680) (lf 3342667)) (node (lf 6641602578041397330052) (lf 745551) (lf 9298240007368015970476) (lf 3416479))) (node (node (node (lf 1122313) (lf 15771959336) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 14295916691) (lf 1153060609606910172)) (node (node (lf 47832446984199) (lf 138553498501216) (lf 47832446984199) (lf 47832446984199)) (lf 105015642841255) (lf 121510733455517) (lf 3375401)) (node (lf 855771900466610318) (lf 1441185969645944864) (lf 1062977070778040484) (lf 3539287)) (node (lf 819750800968704162) (lf 6241755205) (lf 62129856716849) (lf 98965710602256))) (node (node (node (lf 9887797121271134789636) (lf 12214362166) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 62125695639569) (lf 1761367) (lf 141304157634784)) (node (lf 12282159239) (lf 12685107355) (lf 53332690001999) (lf 3473717)) (node (lf 15100813457) (lf 5704818693) (lf 131957033566376) (lf 3539297)) (node (lf 128104984289445) (lf 6376005711) (lf 9445818464107209818288) (lf 100066027552796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x120a47ec39b0905 0x204a47fc3a109fe 0xc2c18b866509e6 0xb8c30c82ea9203) (w 0xbae3da877685c7 0xb3a481c2a505cd 0x18ec3374905836a 0x24262288484920f)) (q (w 0x242e11f82410291 0x2436327860708d5 0x1e0a487c6070cdd 0x244e3d189118f7e) (w 0x1ca448ac7cb0ea9 0xe6c1db8489122f 0x246e3e587049233 0x1dd448ec7bf0f79))) (q (q (w 0x2486293864f123f 0x84c1a581c505a9 0x1a3436986ef035a 0x24342868b0d0e) (w 0x24962e2866c9247 0xb5a493c45d08ed 0x1c34494c66f0c12 0x1d7434d869d0f9e)) (q (w 0x9ec431492b8eb2 0x24b603680710fe6 0x24be289850d07a9 0x11da498c60f0909) (w 0x24d632f89338c3a 0x1f2249bc45108d9 0x24ee3dd89398f96 0x24f607380ed0039)))) (q (q (q (w 0x124e24986170931 0x193c24cc91d0f45 0xaac093493f8bc6 0x16bc4394941855a) (w 0x197a4a1c87910fa 0x5f408849458c26 0x25262a2856a928f 0x1d544a5c7cb0e91)) (q (w 0x253e3df871a929b 0x1dca4a8c7b90e6d 0x25563e489538f96 0x253423749578a56) (w 0x1a843d7861092b3 0x256e3da86fc8f5f 0x25763c987a90eb5 0x15424afc91b0df1))) (q (q (w 0x1efc3a549618c16 0x15724b2c77512c7 0x254c3aa49678b5e 0x1dea4b4c48312a7) (w 0x25ae390877b8efa 0x25be1af896d8a56 0x1d324b8c94f0df5 0x144424a49738f6a)) (q (w 0x120c303866a92eb 0x6dc471822692ef 0x19ba4bcc1930362 0x1f2c38c497b868a) (w 0x25fe3e587ba92fb 0x1c624c0c6bb01c1 0x5d40af49839236 0x261e30c82c8930b))))) (q (q (q (q (w 0xb524c4c17502c1 0xa6415d498b8e0a 0x2636304866a8577 0x1e344c7c7cb0f41) (w 0x264e2d786669323 0x1982349c6930d81 0x1dc439e46c18c3e 0x265610983c10de6)) (q (w 0x18ca4cbc6270c65 0xaa416449998c52 0x101c20589769337 0x102e1858662880f) (w 0x1bd610986970de9 0x120a4bbc45b08ed 0x76c171499d921e 0x26863068550933f))) (q (q (w 0x42a4d1c3330cc5 0x1ecc35e49a582ea 0x269e27984768d7b 0x1b0a4d4c2a50591) (w 0x8e411346c38d2e 0x26b63df86fa9357 0x22c642388b10039 0x13d44d7c5b30ccd)) (q (w 0x1d443be87009363 0x26d623782c11367 0x1ea43a749b78532 0x11bc4ddc7871373) (w 0x259429649bd8aa2 0x270619982c8937f 0xd8a4e1c97d0f91 0x26fc23949c592e2)))) (q (q (q (w 0x271e3be8750937f 0x8224e4c623092d 0x42a4e5c193032a 0x144424949cd8306) (w 0x27463e5878c939f 0x190433749d38f02 0x185c31182e893ab 0x2766274853693af)) (q (w 0x84a4edc60f08dd 0x263c3e446f38de6 0x19c44eec5eb131f 0x27864c7866c93bf) (w 0x180a4f1c4ed1345 0x24924f2c5b50516 0x243c24249e79386 0x20c444d893c93d3))) (q (q (w 0x20b449e49eb81e2 0x18ac174493d912e 0x6540cb882113db 0x27c615289c093df) (w 0x1f024f9c98306b9 0x1ed43e0495b92b6 0x256e4ad865293eb 0x194a4fbc4c70ca5)) (q (w 0x246c3dd49f98c76 0x18ec1a2865305aa 0x27f61a282d493f7 0xb524ffc71906b9) (w 0x1ef2500c34513e6 0x28161ae8a03929e 0x281e37d87bf0dc1 0x68c13e82bd03de)))))) (q (q (q (q (q (w 0x282e06d810e9413 0x283637187b50e39 0x1462507c3f10b7d 0x256c15e4a118952) (w 0x284e19284c712b7 0x285618b816f1401 0x267250bc60f057d 0x1a6c34e87cf0eba)) (q (w 0x140416a87090e1a 0x1ed43ac499d868a 0x120c50dc7cf1433 0x1824307897b143b) (w 0x1cb24cec501133a 0x28863bb8a1f8f6a 0x28962958a238772 0x1c263e787b50e11))) (q (q (w 0x1a2a513c66f05aa 0x243778a298f66 0x158412185be9457 0x90c1064a2d8aba) (w 0x28c61988226945f 0x28c2519c7b50dc5 0x28d61648a318656 0xf040048a290e71)) (q (w 0x28de3bd852a9453 0x28e634c87bd0ca5 0x14b451dc91f0ca5 0x28fe14c82bc947b) (w 0xb2a520c6050a9d 0x14042414a43854a 0x1d2c3df872a948b 0x262e350898a948f)))) (q (q (q (w 0x292608f84e10959 0xb52525c5b90abd 0xa6416a4a4d8c1a 0xcb419a8226949f) (w 0x1542529c14f14a3 0x25543374a558346 0x584181835094af 0x1a5c34a4a5982ca)) (q (w 0x1a5e15480c68d2b 0x158411e85f3141d 0x17ce0db855f041a 0x1e0c235860b0a99) (w 0x89a3c1c6990e96 0xb2c164834d047e 0x1492507c2a51206 0x24543dd4a5b8ef6))) (q (q (w 0x297e3be875c94bb 0x68c0f74a618e1a 0x2996155822694c7 0x149c3298355120d) (w 0x1a6c3b987bb0f9e 0x120c3aa87590d42 0x1a8625f863b08a2 0x293a533c0b70229)) (q (w 0xd145134a69868a 0x1304069846c94d7 0x29be21a852a94db 0x194a538c91f0a59) (w 0x25ac1ae4a738f76 0x149a53bc52714eb 0x183c235496992d2 0x29ee18c82be94f3))))) (q (q (q (q (w 0x194a53ec4510905 0x25c41ae4a7f940a 0x149a541c2bf1503 0x280c3284a3b9476) (w 0x2a1e18c8363150b 0xb62544c27d03e5 0x16843284a8b94c2 0x1cc2547c319151b)) (q (w 0x2a4e3738a918efa 0x125254ac5dd0ca1 0x10ec2954a978a2a 0x2a6e1be84729533) (w 0x1f0254ec37d08d5 0x181c2364a9f92e6 0x1f043a88aa18ca6 0x1bf4380869b0d3a))) (q (q (w 0x1a3434580088d3b 0x1a6c3a6846c8d17 0xafc3e0860f0d1b 0x291237ec69d0ca6) (w 0x1d36228846d129a 0x1702551c4250bf1 0x17062fd860107da 0x1a82552c11d02c5)) (q (w 0x36c16d46a18a02 0x2aa61be8872954f 0x193a555c37d1111 0x1cb41d84aad87c2) (w 0x2abe29687770d36 0x1b8a558c2a5058d 0x1a7c37442eb85d6 0x1ba634f870e8dc7)))) (q (q (q (w 0x1c3e2968a210765 0x1c0a559c4350771 0x28ac10947038d3e 0x2ad6510852c9457) (w 0xafa387c4370e1d 0x2ae63048ab78d3a 0x84a55dc4350761 0x2a7c23646ef8dde)) (q (w 0x2afe302854c957b 0x89a39cc7390781 0x1952197c32f0652 0x181c3294ac19406) (w 0x1a643a587bd08d6 0x1e9e3d487a69587 0x14b42f68ac58ef2 0x10d41be8aae958f))) (q (q (w 0x2b2e1be83b09593 0x26fa566c61f0599 0x24443954acf8982 0x2b4e13e8a6295a3) (w 0x1c8c2f6869f0f59 0x2b5611f82c88d3f 0xac256bc7a90e5d 0x291c23740c38186)) (q (w 0x27f4304897a8563 0x2b6e040814e95b3 0x2b7634c874b08e5 0x157a184c11d0611) (w 0x18243374adf8b76 0x2b8e25e846a95c3 0x1a1634386850011 0x149a343c7a90dc9))))))) (q (q (q (q (q (q (w 0x2a2c24346e58982 0x2b9e1bb846a95cb 0x2912574c50112d1 0x253c3a54aeb88a2) (w 0x2bb626087fe929f 0x11da4bec97d0ea9 0x1f3c4bd4aef895e 0x149a34dc7590d36)) (q (w 0xe342b047598ee6 0x18ec1a28a7e95e3 0x2bd618c865095e7 0x293a57bc1a303e1) (w 0x13e424a49f393e6 0x2bee08d814c95f3 0xafc57ec6090ca5 0x1a6634c86fb0f7a))) (q (q (w 0x1edc36246fb8eea 0x1ef618c89f28d8b 0x12244f9c9530a55 0x2c0614680ac95ff) (w 0x215a581c38d08f9 0x2a4c57b4b058a02 0x2c2608d80c6960f 0x14b2585c609057d)) (q (w 0x154a586c36112d6 0x422587c77d0f12 0x1cc0544b1181de 0x1b7a58ac0351627) (w 0x1c163828b178f96 0x180258cc079015d 0x47c0a64b1b8cea 0x2c7e0bd8110963b)))) (q (q (q (w 0x2ade19280d3156d 0xaf2590c1690219 0x16643274a819502 0x2c9622d84949647) (w 0x25461e089510edd 0xce2593c0811625 0x36c243433985fe 0x2cae13d83629653)) (q (w 0xb7616e8a61090d 0x2c62530c23f0675 0x263c2f24b19851e 0x3bc1734b2d8cd6) (w 0x2cc631d897a965f 0x260c16d4b338a02 0x2a4c1db4b3586c2 0x2ce61bb847c966f))) (q (q (w 0x2cee30284af0a9a 0x195459eca9f08d5 0x11e25a0c37d167f 0x133455b4b4388b6) (w 0x2d163e58780956f 0x1bf25a3c16906b9 0x153a5a4c325099a 0x2a7c3294b4b8c1a)) (q (w 0xc9406984cd126e 0x27864f085e4969b 0x2d3e2b586050ce5 0x2d46243860b0ad5) (w 0x1394319861708e9 0x19842ab82c696a7 0x18dc31986130c32 0x187c11c82c68aaf))))) (q (q (q (q (w 0x2ba11ec23d0cc2 0x17143354b558126 0x2d66266846c96af 0x19aa5adcb450f91) (w 0x1ed43e749dd93ba 0x291e52383ba96bb 0x19444fac9f50f09 0x1184285849096bf)) (q (w 0x24244a6846c96c3 0x2d963be879496c7 0x194a4bfc97f0f19 0x2d9e2668abd957a) (w 0x15cc5b4c95d090d 0x1cc65b2873096d7 0x86415381c1058d 0x2d963df878e8433))) (q (q (w 0xba24bfc97f0ad5 0xeda5b6c05900b6 0x9040a74b6f95a2 0x173c2e8899496e3) (w 0x2dd6305857096e7 0x1e925bbc917076d 0x1e442f28b798f6a 0xb9c13081e096f7)) (q (w 0x26525bec62313ae 0x16841a4834b0a0a 0x19b433583ff07ba 0x1e843e785eb0bca) (w 0x1e343c887cb0f6a 0x171431d81cb0ae6 0x2e063d085ea96ff 0x4425bdcb7b0ad9)))) (q (q (q (w 0x25342434b83809a 0x2e16228839b126e 0x15142e2859916f5 0x44c01782ca96f7) (w 0x2e2648985e4970f 0x18343be87950ae1 0x18142b5475d8eba 0x121c3ae82dc9717)) (q (w 0x1d763da878485bb 0x19823c2c9bb0a99 0x2d743c84b8d8b2e 0x2e3e27c853e96bb) (w 0x252c3e44b91884a 0x252e31d89dc8f93 0x24be4358877125d 0x1d2a3c9c7a90f25))) (q (q (w 0x2aa4237474b96ca 0x10fc29f49dd88a2 0x2e4e288853e96cb 0x14fa5cac0f713dd) (w 0x1e325cbc43f0a1e 0x1664328478d962e 0x1d465878750962f 0x2c3e0e180db05d1)) (q (w 0x29823c3c7a90f0d 0x1ea616582c905f6 0xb22396cb790e59 0x11ac25786630c3e) (w 0x187c5c6855294c3 0x2de616782c90336 0x15425c6cb75090d 0xbc1674b9986ee)))))) (q (q (q (q (q (w 0x2e763c685729737 0x23025cfc5af0cc1 0xe6c4674ba18b8a 0x15445a287549747) (w 0x15141cd837d090e 0x26ae12f89aa8eab 0x2d1632784990bd9 0xeea5d2c621058d)) (q (w 0x18841654ba78872 0x1a5634a80089753 0x11aa5a2c63b1689 0xeea397c72f1372) (w 0xe6c16e49b980d2 0x2eb604981649757 0xcea5d7c4cd0ca5 0x6f41654bb1843e))) (q (q (w 0x240c13082e89767 0x270c3384bb5854a 0x191c5da8226976f 0x1cb41dc4bb98c26) (w 0x2eee21c85c50bd6 0xb2a5dec5450ad9 0x13a42de4ad595aa 0x198433185570486)) (q (w 0x18cc30c82c70c26 0xac615883b68aaf 0x2efe0e1833d05c5 0x1fc25e0c5c50bc9) (w 0x44a5e1c27d04f6 0x1c943914bc58a6a 0xb8c13181648e47 0x9741714bc7869e)))) (q (q (q (w 0x2f2e21c85ec9793 0x15c25e6c033029d 0x19925e7c39b0a8a 0x2ed45074bd18c72) (w 0x17141cd8b6a941f 0x1fd413f88f897a7 0x2f5e02b82e497ab 0x1e425eccb5d0ce1)) (q (w 0x139423b47918f6a 0x2f6e27c853a8f6b 0x2d8a5eec0d316b1 0xc423c4b6388a2) (w 0x2f8630b811317bf 0x11aa5f1c0ef0219 0x155432f47518ea2 0x1ffa5a9c4e516a6))) (q (q (w 0xd825f2c893063e 0x186c2b14be78e46 0xdf44744be98cbe 0xcc12081c097d7) (w 0x6540ef4bed8326 0x19262ca864883bf 0xe9a2ebc5910bad 0xdbc1c743a786e2)) (q (w 0xe461b78390871f 0x78a1c9c36f0725 0x6540f041e3832a 0xea61b883a883c3) (w 0x16fa2dec58f0b79 0x64c0e045bf8b1e 0x6fe0c981be8383 0x30a5f7c6291205))))) (q (q (q (q (w 0x18a431840c3860a 0x2fce313863497e3 0x16b24d5c1931355 0x161c2d545ad8b0e) (w 0x16a62c385a88b57 0x7522d3c5870b4d 0x63c15141d5831a 0xe1e1b383868547)) (q (w 0x6b20d5c18b0355 0x62c0d741ad8316 0x2cbe3148b2e835f 0x8f2593c181164d) (w 0x34c5a4423d8662 0x86611182189693 0x2df2111c67716a5 0x141c2034b538c2e))) (q (q (w 0x2dce2c48b72880f 0x22491c18b1245 0x1a2400446918d22 0x2634780088d13) (w 0x84a05ec6b30179 0x1bb4109468f8dd6 0x84e37882128d67 0xbe2151c6f70545)) (q (w 0x1c4c17c46eb8e22 0x1bb639a83c085f3 0xf02378c7370781 0x1cf41e046f78e76) (w 0xf0639f83c08e23 0x10321f3c74107cd 0x1d84251440d8e86 0x1cd63b284a28e27)))) (q (q (q (w 0x1842251c7630945 0x1f2c05e46118f62 0x1bae3e586ea817b 0xbe2206c7cb0819) (w 0x1efc1f342f98f7e 0x1c4e3df871287cf 0x1aba308c7bf0c21 0x1df439a46af8efa)) (q (w 0x1b2e39286ca8e6b 0x1ae2358c7250d61 0x1edc34746b98f6e 0x1bb63db86ec8d1f) (w 0x1aca344c7b90d11 0x1ee437846b38f72 0x1b563d986d48de3 0xa8a36dc7b30db5))) (q (q (w 0x1e7c00442a38f66 0x84e3cf82128013 0x1a9a37bc79f0ded 0x1dc436346a78ee2) (w 0x1b463b886d08d8f 0x1a42392c7710ed5 0x1dc438846918ee2 0x1b6638b86d88e23)) (q (w 0x1aa2364c7170d91 0x1c5c35b46a98e2e 0xf2e1e5801c8d6f 0x721b9c3730039) (w 0x209400e436f86de 0x1cde454801c8e2f 0x721b2c3650039 0xdd400e437186e2)))))))) (q (q (q (q (q (q (q (w 0xf161e2801c86eb 0x721e8c3d10039 0x228c00e473b90a6 0x1cfe44b801c8e7b) (w 0x723a0c8b50039 0x226c00e4743915a 0x1d8e440801c8ec3 0x723b2c89f0039)) (q (w 0x1f9400e476b90d6 0x76401801c8ee3 0xf5200dc01b07a9 0x441ea477d9052) (w 0x5e00b83d48023 0x30a1eac83f0ef9 0x62438b40c3832e 0x1cde41e87368e2f))) (q (q (w 0xdd21b2c82706c9 0x206439d43758332 0x1cf641c873c8e77 0x1d0239fc82d0e7d) (w 0x210c3a147419096 0x1d8641887608e87 0x1d923b1c8210ec5 0x20743b54765906a)) (q (w 0x1dc63ed87708ed7 0x17ca00ec7f90039 0x165c2b145f38af2 0x68c4d082bc8efb) (w 0xc5c18c88148f3f 0xa7414d8a2a8f63 0xb1415f81a10f67 0x2b5401781c08f6f)))) (q (q (q (w 0x24443cf47b98596 0x6c458479f935a 0x1efe4788011002e 0x1f2e07980e906dd) (w 0x1f6e07980e91161 0x1c0c3ae8b4b0579 0x166432887c70f82 0x1ba416b47e58346)) (q (w 0xcea401c7d50ff3 0xb2c2af82a70b62 0x15dc0db8ba9059e 0x16f41238662904b) (w 0x11f41f8861d1053 0x20fe272893508ee 0x214e0db82a90595 0x21ae14085991795))) (q (q (w 0xb2a440c5c510f1 0x226e1528897836a 0x227e18c831f0ff9 0x14da414c8290cbd) (w 0x117c1b748a3887e 0x22b623e84771153 0x247432a8b3b162d 0x21ac2cc87a31222)) (q (w 0x3cc074873a916b 0x2cee49589089343 0x181437f87870a9d 0x16640d187e5057a) (w 0x27164e282bc9697 0x1f963f286091695 0x29a5a5c64312f5 0x53a5bec25f04ce))))) (q (q (q (q (w 0x28a25e5c2cf17da 0xeea514c45508a6 0x2ad41dd4bf5886a 0xb3c0cd8550956b) (w 0x16f25fbc46b0c16 0x24445fb4bf98486 0xfd45fc4bf792c6 0x18643308663058e)) (q (w 0x276c15f4bf98c26 0x1bf24edc9ad12c6 0x73451546fd9572 0xa9c1644ab9838e) (w 0x275627e89d497f7 0x10ae21584330781 0x199205dc0bb022d 0x72c5de41178c3e))) (q (q (w 0x17ac334852a97fb 0x300613e836297ff 0x300e2c385890bc9 0x30160c6818b03dd) (w 0x191428a84611491 0x118c07d80c69493 0x46c604c2a9180f 0x303625883c09817)) (q (w 0x2ffe3bf87ad17fd 0x303e388879b0b59 0x2754608c9550a4d 0xb5a609c4b109fa) (w 0x12c42354c158542 0x306627e8526982f 0xfd42de4c1b8962 0xc9c109871487eb)))) (q (q (q (w 0xc9e25a8c188427 0xe4238ac5c51779 0x15c260cc3f1006e 0x1cb41dd4c1d8396) (w 0x145c28a87be983f 0x308e2e2856a9843 0x1c8c1b14c258a8a 0x30a630482d4984f)) (q (w 0x62c0c8854f106d 0x24a649c89289857 0x228445985990a99 0x2c5a616c36706da) (w 0x16343274c2f8c76 0x30ce31f86529863 0x30d607d81011161 0x30de12782510cd9))) (q (q (w 0x30e61b5836708d5 0x30ee12782510ce1 0x1bb42d5c7990b55 0x30fe1178c3d8b0e) (w 0x93c1268c29186d 0x1d1637687449883 0x1bba621c58b0a9d 0x28c2151c2f50546)) (q (w 0xbd60ca859104ca 0x30c2622c60d0ae1 0x8b432a4c318b0e 0x168c1c18782988f) (w 0x30ce1888c329893 0x2ef2625c0470ae1 0x15aa128c251049a 0x312a626c4030812)))))) (q (q (q (q (q (w 0x15142a64c4b808a 0xb3430f8662989f 0x16342c4866a98a3 0xd04321866e98a7) (w 0x315e1f1854c98ab 0x197a62cc5451895 0x10043354c5b8b2e 0x310a62ec5030a56)) (q (w 0xd041ae4c438b0e 0x2afe55f865098bf 0x7c2630c03706dd 0x5c39e4c63804e) (w 0x311a632c0110036 0x181462e4c47845e 0x31a619e866e98cf 0xbb2630c19318c1))) (q (q (w 0x13e42494c6b8206 0x162c2a64c6d872a 0x190c3364c6f8b0e 0x11e41f784f698e3) (w 0x25422180ac98e7 0x1c443cd85a898eb 0x317e1888c5e8f37 0x31de13682750de5)) (q (w 0x6c00880170ec1 0x28841dd4c79919a 0x24e43374a218a56 0x28340f94c7b8e32) (w 0x288c2964a0d86c2 0x31ee63d835c9447 0x11aa62acc551329 0x2edc1b04c7d88a6)))) (q (q (q (w 0x13d427087be976f 0x30d4610849298ff 0x24a648d89289903 0x1efa641c78d03e5) (w 0xd2c3794c858c8a 0x32261ca8492990f 0xe42180c30117f5 0x322e23b847907de)) (q (w 0x5dc0544c8d801a 0xf3404a844309ee 0x281650289f8991f 0x241a648c6470cc1) (w 0x25842354c119822 0x324e31d8a3a92c3 0xfbc64ac0110721 0x1e5a64bc47708f2))) (q (q (w 0x326e16a8c998dd2 0x29fe263831f14fd 0x1c42542ca8506b9 0x1ce264ec50309fa) (w 0x11ba64fc50309fa 0x114c60b4ca192c6 0x262e4c586de982f 0x31ba651c7d50ce1)) (q (w 0x25ac2934ca59222 0x72c6418570994f 0x12fc2934ca98a8a 0x32b626385269957) (w 0x2b0a657c4bf1125 0xb5a658cbf70616 0xd8a659c7191236 0x2b0618e85a11582))))) (q (q (q (q (w 0x7ca65aca0306c5 0x72c5064cb785d6 0x12344f78b529973 0x2594236448d85a2) (w 0x149a65dc52713df 0x279c1b04cbd8ef6 0x79c2f249e78c76 0x32fe3d3854f177a)) (q (w 0x330629389550cd5 0x53a661c63b0cd5 0x24c0564cc5810a 0xcbc1644cc7850e) (w 0x332e34086329993 0x1532666c955120d 0x2252667c37b0b46 0xfc41c84cd19872))) (q (q (w 0xda41b383b099a7 0x3136626852a99ab 0x335e3c489c708d5 0x33661a181d105a9) (w 0x336e20083fd0ad5 0xe541d84c4d989a 0x2bc01680ac99bb 0x33860eb82e499bf)) (q (w 0x14aa671c2350355 0xb40464ce5886e 0x1b92046c0ad015e 0x18ec49f40ad82de) (w 0x99c04c46e58b8a 0xf34286816302c2 0x24fe30887cc8133 0x2cb62e2863b1659)))) (q (q (q (w 0x2782673c6770c65 0x1cea4f0c5990c76 0x197a674c0e701da 0x18a46734ceb8cf2) (w 0x33be272847c99db 0x19c2678c5af0cbd 0x1ee40894cf38fa6 0x33de3d385ea99eb)) (q (w 0x307e21c8c1f10d5 0x17142b98bbf0cd9 0x2eea67cc39b0c76 0x13c1d34bbb8736) (w 0x25d6078897499f7 0x14a267ec39b1449 0x134087491f923e 0x254c2424cff85d2))) (q (q (w 0xe6c4b44d018a4e 0x341607b84949a07 0x28e631d8a390f99 0x341e2638325120e) (w 0x44a684c6071475 0x245447e4d0b80e6 0x343e33a86329a1b 0x344607b89d7092d)) (q (w 0x344e140843b158d 0x345624a8417074d 0x189c2318d17892e 0x346e07681109a33) (w 0x15aa68ec06d02f6 0x19c268fc5c70732 0x2b142964d218b8a 0x1cc0874d238bd6))))))) (q (q (q (q (q (q (w 0x349e2578d009a4b 0x34a601b85590381 0x34ae086804b0225 0x1952696c0f10219) (w 0x2b540e04a7194e2 0x117423d4d2f8596 0x2dd65ba88fc9a63 0x33ca3a8c37d0ea1)) (q (w 0x33ce47e85c514be 0x2a72699c34f165d 0x1a8269ac8fd129a 0x15d43184d378736) (w 0x34ee03981089a73 0x2fba69ec45b092d 0x2f5e152862917ae 0x2f3a69cc6751a71))) (q (q (w 0x10942ff4d3f93a2 0x350e1cd84889a83 0xb8a6a2c05703c1 0x295c2934d478386) (w 0x352611a8c3c94af 0x172c1cb84070819 0x15aa203c939122a 0x352e244840d92ba)) (q (w 0x25162d789451a71 0x12246a6c95d0ae1 0xb9c17280db0386 0x35464c785e29a9f) (w 0x34a26a9c5c516ae 0xdf44de4d5595aa 0x27445a84d578a8a 0x1ca41dc4b51922a)))) (q (q (q (w 0x356e5ae866c9ab3 0x2f4a6aec78508dd 0x41469e4d5f88a2 0x358e11d80a69ac3) (w 0x34026b2c5450a9d 0x359e25984fb08ae 0x311e18e8c4706c5 0x128624f84a108d9)) (q (w 0x35a60c6818f05a9 0x1f926b5c299057d 0x3c424a47e58632 0x189c25484ab1adb) (w 0x35c6123833a9adf 0x30e26b9c0770225 0xaa46304d75897e 0x11ec6bbc2cf0592))) (q (q (w 0x35ee495848a9af3 0x35f628083451255 0x22ac2bd8c1d10a1 0xd9c1b483b1086a) (w 0x35fe3c98ad706da 0x11da6c0c9151489 0x14ea255c4a70956 0x2a543364d8382fa)) (q (w 0x1c6c3e687bb06b6 0xa6418c86110f5e 0xd1431d836d06d6 0x13040b78ae8952b) (w 0xc7c59e89f89b0b 0xdac08f8801099a 0x19dc6c14b3d86ce 0x2bac6c4c89d1b0f))))) (q (q (q (q (w 0x14040564d8b86d2 0x24543b98d89015b 0x12a408f88011b16 0x2cf659e88b3094e) (w 0x12ae59e84ab1129 0x226261cc4cd1871 0xafa255cd6f0956 0xda455d4d6f9366)) (q (w 0x109466a4d8986ce 0x36360bf85389b17 0x363e33c844b0a79 0x18ec1a287af13fd) (w 0xdb41b5853902d2 0x28126c8c3190532 0x60c400831f099a 0x1aac03e4d9382d2))) (q (q (w 0x12ae25588ae80fb 0x209c040809314a5 0x6dc1674a53914e 0x365e1c68c949b2b) (w 0x1af607186bd0ddd 0x29ca6cccd891155 0xdac14c83190f5e 0xda42434a7386da)) (q (w 0x17c1db4d9b86d6 0x14f421283b09b3b 0x6c00883649b3f 0xafa6d1c43f1b43) (w 0x10dc55a4da581a6 0xdb41b38a549b4f 0x90e12181be9b53 0x36ae1b683691839)))) (q (q (q (w 0xd926d1c4451b45 0xb3c16481bd0552 0x36be2ad847a9b5b 0x1d7a6d8c4f30cc9) (w 0x1c0c15f47f98ff2 0x144c1f68d969b67 0x5e429d854119de 0x198c32f82ff024e)) (q (w 0x19dc27284770c3a 0x44a6cbc365114e 0x11f40188db582ea 0x282c16b4db789e6) (w 0xc5c1ae87191236 0x318416688690532 0x35ea505c3650062 0x35ee1b5836901b6))) (q (q (w 0x116c2578ae91131 0xd14505847908fa 0x2004093816f05fe 0xda46cb889d1b6e) (w 0xd72505c36506d6 0x34c18b8471129e 0x21a24a7c36706d6 0xd144a7c94f0592)) (q (w 0x49c260816f05fe 0x310435e4d979002 0xd8416b8643062a 0x1ba449c87af06ba) (w 0x11ac3a987490e46 0x208c1b5836915d2 0xd9c0038005114a 0x1614c834506da)))))) (q (q (q (q (q (w 0x3c444c85011af5 0x5c43f180730216 0x2704434800502d2 0x1d3a002cd97068a) (w 0x15d46cc40079afe 0x2b5c3c38da91142 0xd9c1b5846b0e9e 0xdac31c87ae8d7b)) (q (w 0xb4085482386da 0xd940ba88a5829e 0x14ac2ef86709883 0x1c8c3b987d306c2) (w 0x14043af891514be 0x3c462045df95d6 0x22ac1b485df1132 0x21fc45783450cea))) (q (q (w 0x53c04087e28bbf 0x2262620c16902e2 0x18443ab8aeb132e 0x31042ef86630c72) (w 0xa641b6836b06d2 0x177e1b2887f115e 0xd14575897d06b9 0xda44cb889912fb)) (q (w 0x17c5594c41912a 0x1c740788a1f0216 0xd144be835d1132 0xda462086751156) (w 0x36c085497d912a 0xd141ad87191252 0x1cc52980a704d6 0x25f40b8851f0fc6)))) (q (q (q (w 0x177c1858141027a 0x1425789c110d2 0x282c44a83651b2e 0x1643f84ab115e) (w 0x150428983ed0021 0xed209ec6771b0e 0x42c411805f0e52 0x15040ae865f084a)) (q (w 0x21a414c8d87027a 0x49c0bc84ed0666 0xd9c453836905fe 0x5e409e415d8cee) (w 0x19dc45384ed0cce 0x5ac4a7413d82ba 0xd1429f84410fc6 0x440be84af0a26))) (q (q (w 0x49c183866309d2 0x19dc0ae813d1002 0x282c44a8005113a 0x22bc255887f114e) (w 0x2e6c089400586ca 0x2f2a09ec333027e 0x4f40ba8dad120a 0x30c18281270666)) (q (w 0x161b284ab000a 0x11e2061c74908dd 0x105c24b413d8c2e 0x189c24a415d892a) (w 0x12540a9810c860b 0x54e31380bf018a 0xc1e1b5836915d1 0x5ec2efc0790211))))) (q (q (q (q (w 0x24a626083069047 0x225423b84af060d 0x5a40be889d1252 0x200405f80c5021a) (w 0x54c44c40bf8236 0x164578005017e 0x2fe23b83ef08f1 0x44a0a9cc7308ed)) (q (w 0x369a0a8c10f02a2 0x17c03987e302da 0x1f8a0a8c36702a2 0xda402f80730e1e) (w 0x5441b9416d86ce 0x20042638153018a 0x31644e88b3104e 0x1cc0b681710fc5))) (q (q (w 0x44a0a8c3651b6a 0x12bc23e816d8062 0x5461b2817502a2 0xc1e37f87870aa1) (w 0x2272387cdab10a1 0x12ac00280c502a2 0x1425580c50236 0x54618582c8818b)) (q (w 0xa5c14c865310d2 0x1d244e387af0f8a 0x12fc1b6836b1aea 0x225444e887f0c76) (w 0x31600288b3018a 0xc64494ccb306b9 0x1c3e2bd870e929f 0x368a4bec27b06c1)))) (q (q (q (w 0x12bc6c889c1914e 0x18ec54a8a731156 0x294e56b83b69417 0xcec0c181430a75) (w 0x18641648ad505fe 0x2d742b54a738c66 0xda42e2892516bb 0x19ec4558bcb86da)) (q (w 0xd14505886914e6 0x1445980c50c76 0x12ae43f84ab115e 0xd14459863b1795) (w 0x18da505c87f000a 0x282c455867b0e1e 0x18ec4bd87cf0f22 0x22bc00288b3018a))) (q (q (w 0x1625584f910fe 0xda42e28b5d16ad 0x19b2062c63b06da 0x138c23e44ab868a) (w 0x124402c84948e1f 0x1e0038d749417 0x13c00389471139 0x29ce44a80f50926)) (q (w 0x225428880071139 0x22aa539c8b314e6 0x2fc00b40c5818a 0x282c24b84a9074a) (w 0x229c07a8a7308b6 0x29ce313800510fe 0xb3210cc2ff0431 0x118410c81270666))))))))) (q (q (q (q (q (q (q (q (w 0x282c434819b0c46 0xd9c4508da90aa2 0x189c005801306da 0xe94249421990a2) (w 0x13a400b8b5d8202 0x31046c585369883 0x19dc5058461114e 0x22ac620cd89113a)) (q (w 0x86631382190aea 0x343c45583451a41 0x72c27c8ad898e7 0x244454887d10432) (w 0x1e3c3ca87930dd2 0x8664288dab0f2e 0x2b6631387d118e5 0x13e456c87931849))) (q (q (w 0x22ac2bc88a106d2 0x2a446204ad98af6 0x22ac56c8c250f2a 0x8642bc857b1142) (w 0x1443f836914e6 0x116c50542198c4e 0x2f642b54a738c4e 0x2f2e1a28bca95b3)) (q (w 0x18ba10cc21917e5 0x157a620c6270cf6 0xe3c2b04c738b5e 0x15c24b4a4b9496) (w 0x362e0c1853a9af7 0x36462a689130bc5 0x365e3ab89111859 0xa646ccc34505ad)))) (q (q (q (w 0x2aee55d88aa9b47 0x2aec33a8b311165 0x1d6c52f8ad70fa6 0xdac1b48501148a) (w 0x18ec5e54abb86ce 0x2f2e33d88b31156 0x184c1114dad8cee 0x49a111c6370c66)) (q (w 0x155c17f8333167a 0x18da2abcdad114e 0x22542ab8b3d8aea 0x14da6dacdad0446) (w 0x29f4257842509f2 0x2a4452f846b0762 0x36ac3c7879512c6 0x155c31b857b10a2))) (q (q (w 0x36b41b3836b06d2 0x36de27289348aaf 0x17bc00b85130a6d 0x13944938db70b66) (w 0x155c44a8637107e 0x36b400988a71b6a 0x15543174557913a 0x20fc49a8cef0c2e)) (q (w 0x22742728dad0f6a 0x16bc2d983908aab 0x1554272893519de 0x155644e8dad0016) (w 0x12a42088445002d 0x361a254c53b0a82 0x361e1b48a7d09f2 0x1c46dac1830225))))) (q (q (q (q (w 0x36ac06988511002 0x1d6c4b1879308de 0xd9c1b58d870eae 0x155c4348895113a) (w 0x36c0be81649b0f 0xc0c0698513170a 0x49c4008017012e 0x12bc25384ed09d2)) (q (w 0x21a42aa88951b0e 0x227400988a70aae 0x214403889468aab 0x27446cd8dab01b6) (w 0x11946688749122a 0x3b40b24557913a 0x144c04b830302fa 0x138c2738017024e))) (q (q (w 0x12bc2538557112a 0x155e44e8013114e 0x14ec25484f90189 0x22cc2ab88a702fa) (w 0x226444e8dad0aaa 0x12a637489fc818b 0x31400245558f2e 0x2672002c87f0432)) (q (w 0x297c52240c58396 0xdac1b48dab0f2a 0xdac1b48a448aaf 0x22ac1478600970b) (w 0x10dc21a85c30fc6 0xda41d8856b084a 0x1e4c6bf836d06ce 0x21445c2875b15ae)))) (q (q (q (w 0x21fc10c88990aae 0x286c5994557800a 0xda433a88b3148a 0x3604394460186d6) (w 0xdac1b484350762 0x2aec2ab4b8586ce 0x21fc10c8899000a 0x8661d2849a800b)) (q (w 0x282a1d2c45b134d 0x18422abc6130c3a 0x144574abb8532 0x270600b89c0800b) (w 0x11da668c17d0a81 0x5c6d04d7f88be 0x32462d78c909b0f 0x270621f88a71381))) (q (q (w 0x229c6c34d9b87d6 0x361c289853e9b0f 0x35bc2374d9b9b36 0x36862868d869adf) (w 0x197a6dbc6110e0d 0xfb46dcc4750c3a 0x5f429f4dbb87d2 0x30e26dfcdad1b7b)) (q (w 0x265c44c8483129a 0x14bc44a88b31002 0xda427184e909d6 0x14be6df84f906d6) (w 0x19dc2978bcb19a1 0x2a32297c52f19a2 0x5e429c4a8d863a 0x14bc43f4bcb89d6)))))) (q (q (q (q (q (w 0xda4611452f915e 0x17aa611c9d106da 0x1f8c6dfc2810872 0x144c6c34dc1830e) (w 0x370429f8541094a 0x308c3d0852f0b8a 0x15042868d9a9847 0x308c455817d0a7e)) (q (w 0x91c2df452f8a5e 0x21fc6d6852e9847 0x1184505452f915e 0x37064e88daa9b37) (w 0x18ca6e1c4d7124d 0x36b429d45338a66 0x22bc43f83451b26 0x22bc6e188950a66))) (q (q (w 0x370439445338a5e 0x11043f18069076a 0xda429983b59b0e 0x14bc212887f06ce) (w 0xd9c1b483b48a67 0x258c61c4d93884a 0x22544008dab0f1e 0x185c25684d709b6)) (q (w 0x14cc002887f0c26 0x14ce297887f1b26 0xd9c1b484d90769 0x61c22643b5884a) (w 0xf34322865f0bde 0x18bc1da853b1b26 0x22cc33b852f10fe 0x179a1dac8af0a66)))) (q (q (q (w 0x9fc2e28dab1322 0x270422088ab0fc6 0x197c25685971b0e 0x19dc212800510fe) (w 0x1a46414005915e 0x22ac3f1827f1b56 0x13646c389c10882 0x184c30b81cb000a)) (q (w 0x21fc29988b3076a 0x10446d040058a5e 0x3352002c52f000a 0xda42b587951522) (w 0x10941dac5c506da 0x15ec31b44ad8a5e 0x214425688ab0a67 0x21fc6d688af000a))) (q (q (w 0x287c38e4005915e 0x10941da88aa895b 0x162978005088a 0x1952297c27d0bd5) (w 0x1e9c2f445e78632 0x270618c82bc8bd3 0x328a3e2c7c50bcd 0x10d41da4ca38dd2)) (q (w 0x3356002889d076b 0x22626c9c9570ce1 0x22741b48997133a 0x214443f81cb000a) (w 0x368666a88ab0af6 0x22646d6c0f11649 0x1c59984f9112a 0x19d431688b31662))))) (q (q (q (q (w 0x36ac3c987d11b42 0x227443f857b10a2 0x1e66a88ab000a 0x180444c4da197e6) (w 0x1444e887f1b42 0x1c31b8cd51156 0x112404280b0800b 0x18061998992800f)) (q (w 0x104e30184130bf5 0x160243fc5d50bf5 0x5bc1ae4cd583ca 0x36ae078810a9b43) (w 0x43a6e0c3a70921 0x144574dc581e2 0x2a5e2308a96800b 0x7ca0abc1570221))) (q (q (w 0x118424a4dc78386 0x372e15682e89b93 0x90e2b082430ab9 0x22bc6e6c6290c69) (w 0x2e1444e4dcf800a 0x33fa6e8c00519da 0x3bc5a94cff81e6 0x209c23c862319fe)) (q (w 0x33e26e9c0050c52 0x143a489d11272 0x37560c1810c99f3 0x30e46ba8801113a) (w 0x374445980ef19f2 0x17145db4cf9800a 0xb8c0b4833d04fa 0xe9c027805b0222)))) (q (q (q (w 0x125c24a84f9082e 0x35d600280f710a2 0xcf427c85c515b1 0x188c5b682e70926) (w 0x226407b8d7516a6 0x22ac6e9889519f2 0xda431485750af2 0x373c002836d104e)) (q (w 0x109429e4ad9915e 0x19e44c94dcf89f2 0x15342578c5a9ba7 0x375e15b861098b7) (w 0x353a6ecc9990009 0x18ec19e8611052e 0x376433a88b3120e 0x29143ab8a5f0fa6))) (q (q (w 0xdb41b583690a02 0x18c26a7c0050c52 0x353c4574dd98cea 0xe9a5c2cb851156) (w 0x125c20b8ddb80b6 0x37761738623092a 0x1407b862b05c6 0x343c25f88b29bbf)) (q (w 0x1af6428857f0d7a 0x18d435e81fb021d 0x22bc00280f70c56 0x37865c2889915b2) (w 0x7de00281f71485 0x2db402681570925 0x3dc31581e102af 0x7dc16fc26105be))))))) (q (q (q (q (q (q (w 0x18ac31a8de110d2 0x22bc44a8ddf000a 0x22aa0fbcb851132 0x21a435e857b076a) (w 0x7dc17482a50c6a 0x1407b862b112a 0x2e1444c88af15b2 0x2e145a1889883ef)) (q (w 0x5f408641f783ee 0x227435ec0ef076b 0x44a0fbc00503ee 0xd9c1b481831b3a) (w 0x2e1631182e695b3 0x43a6efc4e508e9 0x5f40a94de18062 0x11dc06384a7027e))) (q (q (w 0xd94156845f021a 0x4fe0fb838d000a 0x1ccc13e833d17cd 0x5a41db885105c6) (w 0x43402f8071009a 0x141b38369021e 0x15c209fc64b027e 0x129e1b683690386)) (q (w 0x1eba5f3c4951131 0x129c17482970c76 0x18a4616878113a2 0x141b6836b115e) (w 0x43a09fc13f0c96 0x1cac1db84a780be 0x30b61b383690f3e 0x18a46f1c57b0c69)))) (q (q (q (w 0x21446f3c8af1bcb 0x4fc4558005185a 0xdc6f381c0985b 0x21a415282cb15aa) (w 0x22ac0fb8005185a 0x2c92616c547027e 0x26a44344b258c56 0x30b418580050632)) (q (w 0x379e2ba8634985b 0xa5c15f4de98c52 0x37a44574deb85ce 0x4fc4558c2d1142) (w 0x13746c3413f800a 0x125c23b80bf082e 0x14315845b092a 0x2262616c13f1166))) (q (q (w 0x22ac02d84971ba2 0x378415683651a1e 0x14314862303ee 0x2f9a6c3c13f1166) (w 0x10ec4b784f90a02 0xcf468e87e30502 0xc5c0b78d8705c6 0x269c43483651002)) (q (w 0x378431182a5055a 0x22ac676889d03ee 0x22cc00286291a1e 0x3534522496f827e) (w 0x70c1b6836b06d2 0x2f9c616889897cf 0x4fc4598ced113a 0xba209fc005115e))))) (q (q (q (q (w 0x22bc314813f12de 0x365c243413f800a 0xda46f288ab1ba2 0x3dc44c80db06d6) (w 0x209c09f87cb071a 0x25be457800503ee 0xedc0bd80690fc5 0x21446d487891522)) (q (w 0x290c089886912de 0x31841c680311142 0x4fc07980e90f96 0x141b3882706d2) (w 0x33e4455413f83ee 0x37841c986350aea 0x18a409f889503ee 0xdac1b48b29000a))) (q (q (w 0x36246a788aa8fc7 0x30e456c880092df 0x25bc44e8ced1166 0x1d5c3ad896315ae) (w 0x4fc44a80050fc6 0x2d4c0ab82e68fc7 0x22ac6ba862313ae 0xe4c31a85750af2)) (q (w 0x1f8c44c80f71bc2 0x18a409f81f7104e 0x5a4088413f800a 0x4fe09f88ae82af) (w 0x290a0fbc241037d 0x6c39f4393836e 0x1f8e45f80170022 0x28aa4b7c0850295)))) (q (q (q (w 0x336416c833f016a 0x18ac6f34ad985aa 0x27ec28f8a269653 0x2f9e1a2863b1402) (w 0x30b60db82a7058d 0x2f3c1cd81e9076d 0xf8c24f83c09873 0xd241a5899499f3)) (q (w 0x12fc31d89209a9b 0x353e01b81be9243 0x35d62af855d047e 0x361e25f863b1981) (w 0x362606680d50d29 0x1a5a6cbc4bf1585 0xc0c093469788be 0x374617d82269b53))) (q (q (w 0x1944013869519f1 0x37b615e8653057e 0x26923d9c7b3057d 0x36a40b04def81da) (w 0x18ec19289f69b53 0x37c607b849293ef 0x37ce4fe87051809 0x37d61a2850113d1)) (q (w 0x9f42b8878d1809 0x6342ba88410736 0xe6c4ce4df78322 0x37e61be8550933b) (w 0x27060c5818f1381 0x18a441d8189141d 0x206c50987f69bf7 0x63c0868dfb02ea)))))) (q (q (q (q (q (w 0x113c3084a138316 0x14044178627092a 0xd143838a2709f2 0x634509881f13fa) (w 0x284e31d8191031e 0x37ca6fdc6f11301 0x2fbc40d4df384fa 0x27f418b833d103e)) (q (w 0x1c8c374836306c2 0x29ba6fec18f031a 0x5d43fb8dfd0efe 0x29be280810d02d2) (w 0x9f43ec8079102d 0x43c5378dfd8502 0x28343718bfe94df 0x2ffe0c5818d03da))) (q (q (w 0x1c403b8d190e2d 0x37fc5ff88169bff 0x5a40bd87d90876 0x43c6fe805f021a) (w 0x1f64537882e8fb3 0x284c42486751082 0x1f641da88328fb3 0x284e38c835a8fb3)) (q (w 0x29ac40f4a6f9236 0x1a1c0f64a6b81de 0xb6403b870b102e 0x3bc073881f0e2e) (w 0x36c0c5818f031a 0x29aa0f6c04b00be 0x18ec078882f0a02 0x19d433d88491066)))) (q (q (q (w 0x6340f68dfd1082 0x297c6fa41ed831e 0xb6437487d50e1a 0x44a38bc18f031a) (w 0x1c5c4198a6b82fa 0x3bc078881f105e 0x1c020f6c1ed01b6 0x7b43ec4717997a)) (q (w 0x1d56228875483db 0xe6c5e7895d0911 0x2ffe13e8c048fb3 0x32f6263831f1475) (w 0x62441d834f1469 0x3bc5f74189854a 0x15c20c4c1891077 0xe6c2b84a3596d2))) (q (q (w 0x37d60c8818d16d3 0x19b46fec33d165d 0x17142b687930fa2 0x20aa6ffc191031a) (w 0x113c1bb837d08f2 0x63c48886110aa2 0x2fba700c1910316 0xe5407b8d1105be)) (q (w 0x1e3c6fa8571105e 0x15ec2ba88371c02 0x6440c68dff1082 0x212431d8629054a) (w 0x62631486350312 0x37e216fc5c50ad9 0x11ea6ffc1910316 0x6244224b999732))))) (q (q (q (q (w 0x380e33b89968313 0x37d2702c4e512ed 0x381e0c7818d0aaa 0x2102704c6230595) (w 0x12a43af4df39be6 0x63c0c689fc9c17 0x624703881e9c1b 0x383e4cb882e9c0f)) (q (w 0x2102708c8451c0e 0x19d44204bff97fe 0x1e4c2b685c5108a 0x63c0c689fd0e16) (w 0x38440c4881f0322 0x63433a8df29c23 0x2f642b64df3831e 0x384e384866c97b3))) (q (q (w 0x63431d89fd068a 0x21240c4881f031e 0x10d42f54e159c22 0x15d470088369c2f) (w 0x189c31986350d02 0x146c70888490c76 0x62440f89fd0e0e 0x21020c4c18d031e)) (q (w 0x20cc4cb867b0b8a 0x2d5a0c4ce150312 0x381c417483389f2 0x186416541898312) (w 0xb7a700c635105f 0x19aa16fc191031a 0x24da703c63b0a02 0x16a43284e11897e)))) (q (q (q (w 0x6260c488449c2b 0x42270cc4370a59 0x38760798e1b80e2 0x62440d89ad1381) (w 0x27043c78df49383 0x37fe4e98dfe9383 0x6342ba8837179e 0x388638182bc9c3f)) (q (w 0x388e1fb82490b79 0xb7a712c05f03e1 0x63c31c86110f1e 0xd4c15e42df8322) (w 0x1b8c3818d69180a 0x2e7c5ff4d698dd2 0x198c2578a9d106e 0x258c34382bd0616))) (q (q (w 0x3834383870b135a 0x62440d818b031e 0x18443838a6897ff 0x6440c7818d0c72) (w 0x11445ff81891036 0x37d25ffc9c11092 0x37d62bc88371bfe 0x21145ff88170c6e)) (q (w 0x18a46fa863097ff 0x2ffc5f8881e9beb 0x37dc6154dff908a 0xaf418586610b2e) (w 0x301437089ad1222 0x387c420827d05be 0x207c6fa88171bfe 0x11440c5818f17fe)))))))) (q (q (q (q (q (q (q (w 0x212442281891036 0x343437c42df9382 0x21140f682de9083 0x1e5c3748a6885bf) (w 0x198c27987f697ff 0x26b415e830b062e 0x18a440f89fd0e0e 0x62c0c7818d0c26)) (q (w 0xb7c41581891036 0x7b431789c11092 0x18a40f686328fef 0x30ae6fb87f6980b) (w 0x7b41bb813d0c65 0x2f3c3c789110aa2 0x62c0c68579106e 0xb7c41587f70322))) (q (q (w 0x62c0c78d688fef 0x301440f81891036 0x29a26b4c7f7102e 0xc2c15e86f91236) (w 0x63c0c6861d0cc2 0x207c3fb88171be6 0x165c4e08849180a 0x6446b4878b0a9e)) (q (w 0x11e40c4881b0316 0x35a43c5855106ee 0xb7c41581910316 0x62461588368313) (w 0x2d520c4c7f7102e 0x10442a0418b8506 0x63e3208610831b 0x29120c4c1891089)))) (q (q (q (w 0x64662e83fd0c0e 0xb7e1f183db0bd9 0x11b2184c2ab0611 0x62470747f79366) (w 0x18ec3e386528313 0x6260f68188902f 0xe3a0f6c4af12ed 0x1114301481b806e)) (q (w 0x112c29f481f8b66 0x9ac2fd482b830e 0x6260c48844906f 0x36ea182c45b0609) (w 0x18ac6b0484587d6 0x251633a89449093 0x249a4e0c58719f1 0x1324624492789ba))) (q (q (w 0x30ae3158d10980b 0x303a624c0131a31 0x5bc53f4c0f8b0e 0x31761e18c8e94ff) (w 0x101a560c2791581 0x117c64644078a0e 0x323e2808cf2991b 0x11aa203c429080d)) (q (w 0x18c5148d89181a 0xec41db842d084e 0xf02606c18901aa 0x295267cc4b1097a) (w 0x13b43004d118a8a 0x314430e8dae8c03 0xccc27986630cce 0x187460c847a9a33))))) (q (q (q (q (w 0xccc4d18c510cce 0x375c2374c1989e6 0x35a6711814e9ac3 0x312c5154daf8cce) (w 0xaf412782f1016a 0x293c16c81ef0582 0xa6437486e30e06 0xaf2515c1890396)) (q (w 0x1c0c51581ef045a 0x8b60e582990dc6 0x9644c5c98b03dd 0x9465fe81cb04a2) (w 0xa462580b50d21 0x246c160855105b2 0x1b8436f89ad1222 0x151416880050532))) (q (q (w 0x28ae0c481cb0346 0x1c0c11680210581 0x8b616880050532 0x8b43c583ad0aa1) (w 0x1bcc51581f1045b 0x9442a281cb0ae2 0x2ff42c481a30532 0x162411642518312)) (q (w 0x72c2b881f117fa 0xbc45b9422d8a8a 0x193c483866b046e 0x297c48e87130fa6) (w 0x37405b89090eae 0x62422882d1000a 0x8dc1788c86875b 0x1f4c618864f120e)))) (q (q (q (w 0x6243ab8a5f123a 0x37c34888fd1457 0x321e0c482d1000a 0x1c44251812d0229) (w 0x1a3c3cc85a90b96 0x19ac11b82f10696 0x1b1c618864f120e 0x2864515891d0fa6)) (q (w 0x321c484875714be 0x11441688005075a 0x6241bc837f06fa 0x1eec3a4865308da) (w 0x1d22096c4511a1a 0x1144096846b1a1a 0xeb60d482c0825b 0xdf4251ca4708d5))) (q (q (w 0x26cc1624a2b88a2 0x1984257830b08da 0x5e40a74a478cbe 0x13844d14c3197da) (w 0x15ec6ec49a38c8a 0x36ee3a58bce990f 0x1e1c6f9cc390aa1 0x1d243a789d115ae)) (q (w 0x37d62a28451153a 0x186423c8d550595 0x206a6aac6330c2e 0x25142ae855f07de) (w 0x362467c4df78b5e 0x37fe0c48a9d08de 0xb02706c57b17e1 0x15e41024307860e)))))) (q (q (q (q (q (w 0x194c54f8b589c1f 0x15b25acc6090c1e 0x15641c84a4d949a 0xe6c2b54e1f806e) (w 0x3192713c5451c47 0xe6c2434c6591c6 0x59c0ba81269c53 0xa8416c412782ca)) (q (w 0x2ab4235416781ba 0x38ae48e89630992 0x62434286b501ad 0x38b636981ae81af) (w 0x1fc2717c0eb0219 0x2c5a718c435086e 0x39c3b24e339482 0x170c1344e3581da))) (q (q (w 0xa6418c8be684d3 0x4400d87709c6f 0x14ea71cc7ef002e 0x37c06b418d831a) (w 0x13b43324e3b81ba 0x1114275853c9c7b 0x17ac1178c0e9c7f 0x255c5ab4e418bc6)) (q (w 0x390e18e865292af 0xd1414c8cb306b5 0x99c1228dd09967 0x58c4c4814b029a) (w 0xb5402280e2848b 0x13c249498985ae 0x14143354dd18096 0x141c4ca4e458c82)))) (q (q (q (w 0xd6a723c1890a0a 0x42724c7c70e46 0x149a725c4470882 0x3762726c52b07b6) (w 0x6245bf4e4f8c4e 0x2dce0c48b7296ff 0x2ae23dbc1890f6d 0x6243424ab98312)) (q (w 0x260c480088d0b 0x28a2344c1890d11 0x62434a4a298312 0x1a2e0c4868a8d2b) (w 0x1bca348c1890d21 0x62437a46f38312 0x1bbe0c486ee8deb 0x1aca347c1890d1d))) (q (q (w 0x62462a46b38312 0x26560c4899498ab 0x31da151c1890545 0x6241094c778312) (w 0x2b660c48ad88427 0x1eca6a6c1891a99 0x6246f647b38312 0x6260c48d889bdb)) (q (w 0x343a6c4c5791b99 0x19d44604e518c4e 0x19d47064e53918a 0x395e37b87689cab) (w 0x312c34886dd03a9 0x1e410146dd816a 0x396e21b87f49cb3 0x17f272ec1890781))))) (q (q (q (q (w 0x70c38a4e5f8bae 0xba40eb82268e2b 0x3986309861f0c8e 0x6b4731c6910dad) (w 0x399e0c085de9ccb 0x75637786db03a9 0x1b6e4098e670fe5 0x277a734c5070ce1)) (q (w 0x12c465d49df886a 0x14043384e6b89f6 0x4400b87649cdb 0xf02737c8d90036) (w 0x11c1fe8e718d2a 0x14940148383016a 0x11b423584831212 0x1f4c4b18a190ef6))) (q (q (w 0x140422887cd0f9e 0xd8c19f8c769ce7 0xe5c1d84e7586ba 0x5bc6564e77884e) (w 0x39e6306856c995b 0x17441a58e13149d 0x68c1604e1383a2 0x39f62d189949cf7)) (q (w 0x39fe5a68609156d 0x9261248247029d 0x42a5b7cb6f0a99 0x2c92740c0f51ba2) (w 0x1d9c2684b2581ee 0x9c7324e838dda 0x2602732c2bd057e 0x87c19b49818d12)))) (q (q (q (w 0x75c532421f842a 0x299631482e305ce 0x39c26d2c3171b49 0x5b41c74e8586f2) (w 0x3a263148d0e9d0f 0x19b40f78a330f9d 0x3a2e31d85c50396 0x43252ac60d14a9)) (q (w 0x206c2af4e8d81b6 0x164c2c783c90aba 0x35dc31184789037 0x4b2747cd2b0592) (w 0x293a096c63b0a02 0x37c7384e918396 0x18ec4924e9381ba 0x27862e289e09d2b))) (q (q (w 0x217c0f9805f0225 0x29cc22d8dc09d2f 0x32242b94e998c4e 0x3a6e2d089949913) (w 0xb9274ec60d1c45 0xe546124e9f83c2 0xd2411b82509d43 0x26b414c8e91057a)) (q (w 0x153c36f89d11236 0x15140d186e11222 0xb946a282e684a3 0x2f5c1528e9e9a8b) (w 0xdf46fa4e9f8c52 0x3a961cd83b09d47 0x203a503ca0703e9 0x157a753c8f51b62))))))) (q (q (q (q (q (q (w 0x165432f4ea98336 0x353c2ae4eab8b1e 0x11643084d4f8abe 0x3abe06e84849d5b) (w 0x4c02c8055024d 0x49e22d897480b3 0x38ea5c1c0571705 0x1222758c46b0052)) (q (w 0x42a759c5011afa 0xa946974eb58302 0x12e426587389d6f 0x233275cc68b01ae) (w 0x36b627c85011b5a 0x88447189790abd 0x25e62c9858f044a 0x388a75dc9d70929))) (q (q (w 0xb8a75ec9250c0a 0x3b0619e8ebf81de 0xc2c18b83191d4d 0xb6a753c58f0b2a) (w 0x9c0d54ec38902 0x3b1e2e28e169d8b 0x1bd2764c10305c5 0x23f2765c30d062a)) (q (w 0x3b3648a8939121e 0x25c41ad4ecf8e32 0x196c0a2833a92e3 0x11dc0fe81130592) (w 0x18dc112821b1c02 0x3b4631a86190c2e 0x18ec59885071bd9 0x37b614c88a70b0a)))) (q (q (q (w 0x23b446c85c51cd9 0x37b447a86750cee 0x37c49c89ad123a 0x32cc38c871b01ba) (w 0x3b4443b8ea706b6 0x3734466888d068a 0x32ce31b826b17e6 0x37b603c817b0225)) (q (w 0x88410d8675052a 0x2702768c8f10c6e 0x27e40e985cf0312 0x19b44bd82bf0ca2) (w 0x24e44d6891d149e 0xd6c38c871b1236 0xc6431d83450532 0x9ac4538ed111ea))) (q (q (w 0x37344468cb3117e 0x5d419d49c191e2 0xb2c0fe81130592 0x23620fec2250436) (w 0x19d433b88ed191e 0x11444e0887703fa 0x18d430c8627119a 0x22fc6e6888d068a)) (q (w 0x23c40fec6371966 0x32ce6e6888c9383 0x189c46c899d1199 0xa4c31b86350cf6) (w 0x217c0e582210436 0xa6c14e8ab8933b 0x27044ce8cb29da3 0x116c3158974933b))))) (q (q (q (q (w 0xc4418e89949383 0x3b4e0a0815e9967 0x23c276ac37d1a21 0xe6c5ba499d933a) (w 0xe8c06f8b8c96eb 0x1b5636a86ee971b 0x2744622cc4505a9 0xc2c3304ed78dd2)) (q (w 0x3b662c7859506b6 0x1ba40c38aa70221 0x32a45e7805f0f2e 0x266444681cb068a) (w 0x17dc148885f04d6 0xa4c1cd857511c6 0x2a9e4ce82210436 0x243c7538e210fa9))) (q (q (w 0x14045758a45117e 0x3b5475388be9c43 0x1d5c391891106b6 0x21dc0d18e210ebe) (w 0xba419e8297054a 0x314446826b05c6 0x31444680ef0736 0x18a42ba88e30736)) (q (w 0x2a9c46c80c5111a 0x88410d82930736 0x265a553c85f133a 0x88410d82930bee) (w 0xa4e55388cd133a 0x147c3038a9d117d 0x24e41b089251b5a 0x1e8c3d0872312c6)))) (q (q (q (w 0x236470b89df0f5a 0x9ac4f088f519ce 0x23b42e2857911c6 0x189c4ce82930af6) (w 0xd14764888c93c3 0x27864f08aa7867a 0x139445f84511539 0x19dc75584af1b5b)) (q (w 0x179446c859911ea 0x27444b187a11c2e 0x15141358e230f1e 0x23b42e2857911c6) (w 0xa4e4ce82930af6 0x23324cec0f10925 0x42a149c29313c2 0x23c24f0c49719f6))) (q (q (w 0x245471442938526 0x388655c81ee99f7 0x3b0a755c0cd1301 0x16c4244ec38dd2) (w 0x35ea0efc1e103be 0x27445ba484980b6 0x17244ca4b75922a 0xa4c0fc81fc9af7)) (q (w 0xae41b141f991e2 0x78468e829083fb 0xa4c11081f90436 0x298c3c68bbc83f3) (w 0x3a9c16488768437 0x5bc391835d0616 0x269c338880f0faa 0x223430b8619068a)))))) (q (q (q (q (q (w 0x23b42e28dcd0c6a 0x2fcc46685010cea 0xa4e31b867711b2 0x23f447189171595) (w 0x114440d84350736 0x140433a88ed117e 0x19dc46c8bf3119a 0x388a149c2930c6e)) (q (w 0x255c3b9860513a2 0x14042e284350a56 0x245e13e885e9037 0x11dc3e984af14b5) (w 0x18d444686171662 0x17f421288f51b9a 0x18dc28d82930d02 0x14042c7859103f2))) (q (q (w 0x22fa52dcbf3119a 0xa4c47a8a5b1a6e 0x399252dcbf3119a 0x3a4415f82d7016a) (w 0x2a3458b81d30532 0x1ba431d831914d2 0x1f3448e87d50e06 0x245a753c3451d2a)) (q (w 0x245e58b835b12f2 0x3a9c43b861902a1 0x19ec4768629111a 0xa4c47a8a5b11b2) (w 0x21dc48b88a70c6e 0x1f34391891d1d4e 0x22341a28e950faa 0x19ec47688a70c52)))) (q (q (q (w 0x18dc52d88d90c76 0xa4e31a829311ea 0x2dca48bc19b0419 0x66c16249798966) (w 0x27443ae8cbe94b7 0x15143dd87c10f86 0x23f43058e22997f 0x381c3e78a190f22)) (q (w 0x376c75d4e078a02 0x3b6e42481e09d93 0x1254249805b16a5 0x14042924edd9d76) (w 0x36b446c4edf886a 0x1e544b1877b1dbe 0x17142578e270f1e 0x3b864cb88cc9b5b))) (q (q (w 0x163c2ca865f1b5a 0x15ec476857911c6 0xd4c49245958526 0x1e843e88b170bca) (w 0x1e3c4e88793123a 0x36b631d85c50b32 0x17146d68e271dc1 0x15ec476859511ea)) (q (w 0x1656149857911c6 0xec2770c9911c45 0x44a771c54d15a2 0x5c43f78ee580f2) (w 0x70c5534ee782d2 0x274449c8bbd0ce2 0x2b2a774c52b0ee6 0x124c1ca8c250e62))))) (q (q (q (q (w 0x13e474c88bf01e2 0x15e447183cf1dd2 0x206c46684350b8a 0x165433b88d91dce) (w 0xa4c42f857b11da 0x15341d585e28b2b 0x1f343e889110f4e 0x23340e18aa71d2a)) (q (w 0x36b46128e27177a 0x17142ca88f50b32 0x15ec47188ed0a8a 0xeae149885f0af2) (w 0x3142cac9991119 0x1cc6466839b0756 0x1a413d8ca90b29 0x1cc446c844b0fde))) (q (q (w 0x238c1d588cd0736 0x16442ff82930aea 0x265c0fc858f11da 0xc644d4887683f3) (w 0x7e433a88f50616 0x3bc6f0459191da 0xf24257847d0722 0x31444686a1117e)) (q (w 0x236433a88f50736 0x23b42ba81f90cf6 0x2f8a2cac2930756 0x165451d873182d2) (w 0x1404062888d0b22 0x19ec46c83ab0736 0x7e433a88f50c76 0x5d4407459191da)))) (q (q (q (w 0xe9c0278cad0226 0x3c43e984970ef6 0x3a6455384f90cde 0xf3c110845b03be) (w 0x236431683ab03ca 0x23d431d82930cf6 0x233447681f90cea 0x2fdc43b41df8b22)) (q (w 0x149c18583190eea 0x1622cac4bf1476 0x188c1d38b6d06a2 0x13e407884950926) (w 0xf4c1e782250442 0x8960b48d2c80b3 0x16521a8c591119a 0x238c0ef88bf06fa))) (q (q (w 0x19d447a863b0aea 0x23642c888cd00b2 0x23b40fc862d0cf6 0xd8a0efc3510526) (w 0x66c0fa41f9994e 0x1eac02c8a3686a3 0x17144668e170c4e 0x10d41d5827d1036)) (q (w 0x166c4ca405983be 0x89402c43d38b3a 0x7942bf829280b3 0x8960ef85d90756) (w 0x16465ba80ef1a8d 0x3143d0833d111a 0x17141cd8e1713be 0x14040ef83ab04fa)))))))))) (q (q (q (q (q (w 0x2d5a02cc059119a 0xc6431d83631386 0x3a7c673887711ea 0xcf41a2888d0c52) (w 0x9f411085c5176e 0x79402c88d903be 0x24c440142218756 0x2a722cacb311256)) (q (w 0x200e32787ef953e 0x3092407ca1d16ad 0x5f4696485f9b5a 0x22fe3c88e2290ef) (w 0x2d5c40787cf0c16 0x2232407c39b0b8a 0x16141cd8b7f0d7a 0x72c74b48e3914e))) (q (q (w 0x3dc08648ed83ca 0x1b8c476888d1257 0x8845ab81690faa 0x18ec1d581df04fa) (w 0x16446c8ce711ea 0x5a474385628443 0xd1474589e70336 0x9f42c9858f0792)) (q (w 0x3dc7648df08793 0x13e474c83c9111a 0xeac0ef83cf0442 0x236467388f5044a) (w 0x238c466422180b2 0x9f467388f50442 0x16446c83ab03be 0x23d43918ed880b3)))) (q (q (q (w 0xe6c2b98b7f0f2e 0x223446683450396 0x16431686290c4e 0xa4c45385850b8a) (w 0x1661d581df04fa 0xa64748895f0579 0x8860d182bc83bf 0x2c5a112c3451971)) (q (w 0x270c1ad42939c92 0xe9a1e4ce950757 0xdf423743cf80aa 0x1544671854c8b0b) (w 0x140c2e7866a8b1f 0xdf425b8c7c8b27 0x115c2828482911b 0x1a3c3cc48a78736))) (q (q (w 0x236655c8570919b 0x10f2471c69118ed 0x3e458447458e8a 0x23d622f88ed855a) (w 0x24c60d283850aa1 0x17b24d4c34118e1 0x9f41ad4a3784fa 0x2a9e22c868a953f)) (q (w 0xc4e31f83130ca1 0xd6a63ec63b16ad 0x32e618e8ca784f2 0x14b2671c42b0a55) (w 0xd043794e87897a 0x17142b94e8b868e 0x3a665c589249d2f 0x11447154e9f8b8a))))) (q (q (q (q (w 0xb140ce87b69d93 0x3b9e018847c9db3 0x37ba02cc05911e1 0x70c2b948f180da) (w 0x30f2774c2e31bdf 0x18142b64eeb9836 0x3bbe2e28b571ddb 0x2dd2778c0770211)) (q (w 0x37c3454ef38396 0xd6c0f38a4e9deb 0x2e360e98b8c9def 0x94e12982590ad9) (w 0x264c480090d7d 0x9660e1819b0405 0x11ca35fc2ad1611 0x5c44be4ef986fe))) (q (q (w 0x36943078a6c9df7 0x1a2a77ec70312c6 0x67c3794eff81aa 0x10241ff85ea9e03) (w 0x4be097835a9e07 0x278a5d7c31f175d 0x315c23549e38cf2 0x1da42694c578706)) (q (w 0xefc26946f78dee 0x1da62288584877f 0x3c1634a888d0781 0x3c12783c5a50ca1) (w 0x258c2c24f05873a 0x3c2e02481f09e13 0x3c3633286390cd5 0x3852300c6790c01)))) (q (q (w 0x194270ac7990c7e 0x178c4754f0f8c7e 0x3c4e1bc83c09e23 0x3c562c3858d15e9) (w 0x3c5e0d183170589 0x3c6618a81a70589 0x2ef2783c31d1e0d 0xe5c73841e783ce)) (q (w 0x71c4ca4f1b86fe 0x18e45ab4f1d8742 0x3bbc5df8d209e3f 0x2ee602c8bb89e43) (w 0x184c31c8c6905cd 0x12e42658e709e47 0xf2581a2 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(3,72845344589573134576918664),(4,6287759922768338584462920419164164),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(44,235),(62,14315015698960621871108),(70,515044718053547161499015979150),(76,68010157747887788702957702),(86,1585320400987529245),(93,1270064574820999191),(94,124824616366432827151122451),(95,14295908557),(97,1855529781224308756),(98,436896997308817449),(107,19949194611137382822494212),(139,1139540462862303411),(147,135255031472341),(150,4612122918174616887351),(151,11806195456741503901717),(158,16577634500),(159,67),(168,12148162621),(169,9298167939327208341660),(171,10067443745),(174,1108003719927685270),(179,1396163716931960851),(182,13221757061),(196,15089819494550180372486),(197,7674633757517434462344),(198,1153045214430617760),(199,1878054926790836274),(200,945892588104166460805685567520),(213,10773132750418941878276),(214,10773348923201055662084),(215,10773348927599370608644),(223,810742502202318980),(224,1026915284316102788),(234,262460819745340580137078677510),(239,2287666511357753499684),(240,95668787273862),(241,100067236438150),(243,13208364208263675584549),(246,14430150749),(251,810740302977540228),(252,3579091739246187642912),(254,11806154924345126027285),(265,307041168527758110209454997532),(268,74357129229057803783684231),(269,4058738588918745473062),(271,103915929854108),(272,11363649245956354228265),(273,9445872513349582594261),(274,247724370536169480),(278,108209781782894749682049060),(286,1153060604975915181),(289,70126147164355531113824388),(290,579423041885843644115290636438),(292,1067474069577007261),(296,1337624618357661737),(297,196819158556719),(300,792726452276879397),(308,7010555477762455486575),(329,37783433377473434231472176),(337,262462330902642123870004674578),(344,3136315826187538694152),(349,11363464595622852853780),(366,26297162157932335384018966),(367,1657386791521067056),(369,104465886920854),(373,2892073),(378,1139542110049312935),(380,126035017979635242799349786),(384,16845856949),(386,1121518367436087446),(387,30528992813381748808515604),(388,9224227824150620070045),(393,1711436585125765173),(403,1585320401255530525),(407,8633927506343123763357),(412,1135011022027194523),(424,1333156202632519688),(434,80273342496835),(439,887298196832829572),(440,896305396087570564),(441,950348591616016516),(442,124804368744580),(451,11953940565911115702276),(455,116561924366468),(456,125358017388676),(457,125906363785385),(466,139102651064477),(467,13826056326),(468,14362927238),(469,210560637960240),(470,11363649242107861958661),(474,1843350),(479,105181121531399714988720156),(480,15053020595190753755202),(482,923326993851793540),(484,563012079989522480),(485,932334193106534532),(487,13826056335),(488,986377388634980484),(489,2292182188181463838263381710028846),(490,119860593524899),(499,126034501605920164077404172),(506,1080994217999442092),(515,227056735150159),(517,1153060609606778941),(518,188573626941510),(521,9445818463007429746864),(533,123314603042287727034376258),(582,7933050320630171631750),(585,122060220711062),(588,3121521),(592,1531276106215890964),(593,3394583760616229994504),(595,1228809),(596,238047958810662),(597,210014909087799),(598,2695489),(663,1657386792661942313),(665,140754200436905),(682,197366028582950),(683,138003609215111),(706,1531279404348096532),(711,881501563282706316697627066372),(712,1860091111990345815),(713,210014908981327),(714,4612109404625277739030),(723,13429788193594314358828),(724,13429734148748914294828),(725,14315231909132372639788),(726,13429788191944442740780),(734,1080994217999302828),(735,1135039063399170220),(736,5192920853161189796119410466226348),(747,16040706222),(751,92919471194257),(755,1711436585126035509),(756,15680241429891399680048),(761,5213203265182545509298726564601992),(768,9335137994716411764893),(776,1878068121400131634),(804,138555311210682),(834,1751936540138848260),(835,3481897),(836,1769950938648330244),(837,1787965337157812228),(838,1896066026362781716),(839,1751958533056086060),(840,1823994134176776196),(841,3318039),(842,1842008532686258180),(843,959366236768223379),(844,15385147558008749203476),(845,188574432215095),(846,11400650838089163833364),(847,1445717610041311280),(848,563003285574426694),(851,3318025),(852,3350793),(855,3514641),(856,3547409),(857,1769972931565568044),(859,3350805),(860,3186967),(862,1843383),(863,945856537599066259),(864,1153060608666992819),(865,3350807),(866,3186971),(867,3318043),(868,3350811),(869,3547421),(872,3318049),(874,1319612968828518444),(876,3350821),(877,1116985626386989072),(878,59484940650940550557662526767108366340),(881,3547433),(882,563012083076792400),(884,3547447),(885,124826092160020613624643610),(886,14352044320389790793794),(887,1783483730447679532),(888,14499618272979467206722),(889,1819512527466643500),(890,1842030525603495980),(891,2515281263158786803703400460992540),(893,13023964316573926596628),(894,4612100396326377136148),(897,3547445),(898,2548009),(900,3137847),(903,123709353992388),(904,14942340130748496445506),(905,126035018123768025208995866),(906,196823789477989),(907,1391665617480417312),(913,3547457),(914,3318109),(918,3023177),(919,1481734860644696132),(920,1499169),(922,129661795582611912733114394),(923,80273342496875),(924,14610298737421724516418),(925,756685010740740136),(926,1026900988382969956),(927,954843394345042004),(928,1134987379439861884),(929,1080944183911415920),(930,2271892347914856037619194541916176),(933,2941269),(934,3579082729299831734292),(936,3984951634066867372068),(938,454911396824776726),(940,1855536379099578400),(942,3449189),(944,963850593599782998),(945,819735405523927094),(946,1008886589873487968),(948,1531279404482338836),(949,810728206269186100),(952,657604719426961424),(957,3514721),(958,1031448572636463213),(961,15385071001765033975876),(962,1535786853340037188),(963,3481957),(966,2941225),(968,3449191),(969,3481959),(973,2271899778577775274351287710793772),(975,15385039458423552778281),(979,3481969),(980,1135012121605980316),(983,1860053722890649650),(984,138548934582325),(985,51177427936563469212387987540404125700),(986,139103322153170),(987,51177427936563469212387987541813526534),(988,1026920232789541001),(990,4611965271844411719712),(991,136354073264332),(994,1927609367239819317),(996,3137877),(997,887309742778802308),(1004,454915245249708054),(1005,136351724003460),(1009,981901280825409620),(1010,563012082606710825),(1015,1715926989540073554),(1019,1391662868097286164),(1020,1544768760739938326),(1025,37783433354955438108090450),(1031,67077793366103),(1035,237502900961340),(1037,62128917241888),(1039,77380587593332632860598448),(1041,11342626961),(1042,9298244506566039773340),(1044,77380587633869427754893516),(1045,1153054010859307153),(1047,16577372324),(1049,210021687181425),(1051,9445818464107210014769),(1053,136901949841589),(1055,9445872508401713160405),(1056,169880855437394),(1058,1153060607123661005),(1060,1108003719927357575),(1065,125906229469331),(1071,68727060865094),(1077,1657393389933207569),(1083,1843415),(1087,77380144848956864486310063),(1088,131953475838004),(1094,1531292599561445461),(1099,99517749076101),(1101,100617462030469),(1103,98966516506685),(1105,9445818456959444811983),(1106,8117414157133615906949),(1107,22951977047),(1108,7859263343234412232836),(1110,990909026882601092),(1112,136349240836228),(1114,7858875987482875756561),(1119,231454580424791),(1126,1643872141999194156),(1132,59485102989450378726519544947023167492),(1137,262463237744567271133242507268),(1142,115461003124883),(1144,10537279623),(1146,117110270566547),(1150,188022797295698),(1151,1540284404713799759),(1152,76473782579684614330622005),(1153,1107989974220185750),(1154,103366241099909),(1155,210015110283326),(1156,1540282755446382614),(1157,779213455983091866),(1158,114860497212369227316109380),(1159,210013029818430),(1160,3416421),(1161,3023205),(1162,3383639),(1163,1044931881915711525),(1164,423386198292217864),(1165,3383607),(1166,3416445),(1167,14056855885013754445856),(1168,4612172460519766794272),(1169,3456759802112509794809503356636015011421011972),(1170,210014909112382),(1171,16980336853),(1172,2287666511357552099350),(1173,14429905056),(1174,136348636864561),(1175,1013432525396541492),(1176,13134536697925339521029),(1177,16846127317),(1178,1153060608667254997),(1179,1531274456680013844),(1180,3383679),(1181,3137917),(1182,116558367064148),(1183,1724945734069534770),(1184,981885336094474395),(1185,8744567407048492089396),(1186,1139547611097506012),(1187,15100723336),(1188,196819964174406),(1189,4612194985664729186352),(1190,2810197),(1191,37781219506949421613187094),(1192,12950091770787864870978),(1193,2892119),(1194,3137889),(1195,4501514514075646296096),(1196,1544781406935744532),(1197,37783433282875301464260644),(1198,2941271),(1199,2548021),(1200,107606942186586264648056868),(1201,3416405),(1202,2892117),(1203,9335137996365948010692),(1204,29319919527919614859722784),(1205,2892097),(1206,1445708813008764960),(1207,8117490718327281238161),(1208,169878707732528),(1209,3449173),(1210,135255031472338),(1211,14765711573),(1212,309518561091926601535249137708),(1213,210014908956727),(1214,1441185968370745361),(1215,209464347869254),(1216,2435213424755130548228),(1217,2629943),(1218,855770251199168654),(1219,16577429685),(1220,93702007797182400056147986),(1221,18740379571081232657989668),(1222,210014103650355),(1223,3137905),(1224,3023207),(1225,9445872508951536042172),(1226,262470492037476332793191841836),(1227,17181909207),(1228,17181909175),(1229,12617949331),(1230,14899929286),(1231,855784545856962695),(1232,824251100920053800),(1233,1153060607526084765),(1234,10537320584),(1235,139102516822173),(1236,25636487227),(1237,1053947328648847525),(1238,3416373),(1239,9445872508950931939516),(1240,9445872508949925167261),(1241,2793781),(1242,25692699239112873404039188),(1243,25692699239113973116993556),(1244,1477224662806372369),(1245,2924885),(1246,30528992889958886600376340),(1247,29319845709414273399390228),(1248,123709488275639),(1249,3137857),(1250,2213848007116409045024),(1251,3514709),(1252,1108003719122149526),(1253,127554691555464),(1254,123705595445384),(1255,123709488152726),(1256,3383655),(1257,2941285),(1258,210013231210558),(1259,116010759012502),(1260,9445872500154973159629),(1261,15384967400829514850324),(1262,102767107193236858792738836),(1263,4169459609949992108080),(1264,9076766473647530705046),(1265,9335178533710127866013),(1266,77380587593332631719485609),(1267,563012079989424160),(1268,14094852755069543628822),(1269,10134519894),(1270,968374537145335958),(1271,1589821251701587988),(1272,139100503318685),(1273,1544788004810915872),(1274,3121509),(1275,1711436584387518493),(1276,208915598639164),(1277,4612100382582146220070),(1278,170427993702438),(1279,226503556562976),(1280,270246217567748128),(1281,3121473),(1282,563000535117430816),(1283,1391638675888308232),(1284,34155880916661281571020838),(1285,1108007568553951367),(1286,2287612460464636952584),(1287,9076852027195366064278),(1288,1008928926440472731),(1289,226503556562992),(1290,3578916077419572281373),(1291,1387154318989631508),(1292,3449175),(1293,3137879),(1294,1724930340168548422),(1295,3449161),(1296,3579091732649654616072),(1297,3579082725450534092808),(1298,3579091732649788833800),(1299,4501428926438655279142),(1300,262468981064678267941168398340),(1301,3726656681889508229128),(1302,623994323983129723818510745796),(1303,8744801622820511883400),(1304,9335106447525834768546),(1305,3449129),(1306,3615953696699328020502),(1307,1657386792527724585),(1308,210564866080828),(1309,37783433305411993916112928),(1310,37783433305410893599178784),(1311,1387141674270367780),(1312,1603349094557589540),(1313,12282405028),(1314,1540284404713799750),(1315,5192923331761277002917761473871892),(1316,139102919516317),(1317,76473118411324070242320516),(1318,13209264933137824538662),(1319,1396149973036736550),(1320,9335106447525364908189),(1321,233650919079944),(1322,13134536681430517702697),(1323,4501442454832206561312),(1324,8191174119527472611470),(1325,1387199398966370324),(1326,3121495),(1327,3514711),(1328,841876607301413200737071677508),(1329,10920927384338698674214),(1330,616564868735153834017265303702),(1331,1270046982634954773),(1332,170427993727014),(1333,1843336),(1334,12544222866021097578525),(1335,170978219360304),(1336,37782916796576829731733536),(1337,1121518367436087431),(1338,194067963543584),(1339,3579091739246321958944),(1340,1531274456545656883),(1341,1387177408264028180),(1342,1540282755446382662),(1343,563017030140674077),(1344,2287666510258040504352),(1345,2287666510258040471572),(1346,4612235516959716245536),(1347,4612235516959112167456),(1348,1333127614860410888),(1349,1544764912113598486),(1350,1711436586065731629),(1351,14020088513050473570349),(1352,3514697),(1353,2695465),(1354,563012080325025845),(1355,135254628819094),(1356,12987016787982039646225),(1357,1531279404817883156),(1358,1531279404817883218),(1359,1441214007326769193),(1360,114860497212360430753120276),(1361,9445818464107210014801),(1362,8191210155471317213334),(1363,14647106653327127003140),(1364,1026919676791791668),(1365,1026920776303419446),(1366,14020088513049064480837),(1367,3579082725450534387744),(1368,103366375415972),(1369,1477242806694625288),(1370,3579082725450399875080),(1371,562996686222671901),(1372,262463237744544753136515039236),(1373,15385134050509878386741),(1374,37783433282889047305846804),(1375,114861087508179586625601596),(1376,563012082002665504),(1377,15385147558010427047996),(1378,3023201),(1379,34156139337732942207516704),(1380,34155881083315910609518624),(1381,1477236208819634246),(1382,138001327235236),(1383,29319587432472643843104788),(1384,2924873),(1385,10920981453922841731110),(1386,12148162733),(1387,3481929),(1388,51509734935508186912649946079026003972),(1389,8117414157133615865989),(1390,1878051627853185044),(1391,9335097462319832473764),(1392,210013029646387),(1393,12544222866021097775172),(1394,26297162157928486757777430),(1395,1531332181376016466),(1396,3579082729299630407712),(1397,1540284404713824326),(1398,6715317457704702353462),(1399,14295908445),(1400,8560320698775009263749),(1401,563000534983172128),(1402,1711436586065690677),(1403,10920927384338228887560),(1404,1108003719927218271),(1405,990895282853224595),(1406,1711436584052031539),(1407,29319919505397767626555414),(1408,72845455256526777146785932),(1409,125908847075461),(1410,963862685744357416),(1411,12138412493203059294216),(1412,945853788819996819),(1413,1387176309222187028),(1414,3579082725449997352992),(1415,1107986125592780823),(1416,12282232968),(1417,7674566190327676371077),(1418,7674732831760427630725),(1419,14020088513050473963580),(1420,8892267485169968095374),(1421,76473745654672370307825840),(1422,990912327162527901),(1423,10067517576),(1424,1228833),(1425,14020088513050473963612),(1426,122060220833975),(1427,936835043887792261),(1428,1121528813736091831),(1429,1441184868859117585),(1430,563012083076808752),(1431,136901949841586),(1432,210015110283319),(1433,1720443783642538039),(1434,2287643989510319243286),(1435,163282174902280),(1436,14765695045),(1437,3468379745758382317590),(1438,140754200436965),(1439,37782916774054983438467132),(1440,37782916814591228576940092),(1441,14430150852),(1442,4612194984565083340848),(1443,175932665479228),(1444,563017029335293981),(1445,210013029621815),(1446,4612235505416387600413),(1447,14094924821460144406590),(1448,1860047125082587158),(1449,7785350250207089180806),(1450,7674638264415596716168),(1451,210014909112414),(1452,37782326446705681365180436),(1453,3137893),(1454,122060220784775),(1455,1607853794636169276),(1456,1108009218089869510),(1457,3468402264857574031380),(1458,9445818456959444705440),(1459,37783433251362199170162708),(1460,196819158753318),(1461,4058675554468357259286),(1462,1107994922022486151),(1463,3984951637364395507720),(1464,8117414164280978440349),(1465,4095582550115855319084),(1466,227055460081702),(1467,188570942341128),(1468,107603843818181807804555332),(1469,563012082606669862),(1470,7047444454062500708488),(1471,2535581006945081567480293695553577),(1472,1855545176266244144),(1473,11208491143),(1474,1108001519562055830),(1475,99517749002373),(1476,1607847196761096240),(1477,196820836663366),(1478,1612476688925908999),(1479,1153045213624926303),(1480,1153045210403168337),(1481,1153045214095081632),(1482,118209782243382),(1483,9445818456958974943392),(1484,107602515472476604881190948),(1485,103366240837765),(1486,163284859273254),(1487,9445872513900143747260),(1488,131955623321684),(1489,131955757547591),(1490,124807187701924),(1491,1477242804748034056),(1492,15235195044),(1493,3210102798083458121750),(1494,8191210148874247389329),(1495,1711436586065502237),(1496,1135011021691650204),(1497,125906229543045),(1498,1107986125795221654),(1499,495447640218402848),(1500,76473819180408546650243222),(1501,508954589870039048),(1502,196819964174374),(1503,100615380787239),(1504,202317723697200),(1505,131951059410985),(1506,141302345474184),(1507,999899734335553686),(1508,855784546394038422),(1509,1013431975909367965),(1510,8117414159882596360325),(1511,196819360079910),(1512,1139540462862303355),(1513,508954592151912470),(1514,9298239956233342033961),(1515,1121500773102297223),(1516,495449841389256742),(1517,1153045214430232671),(1518,12544348966810663952413),(1519,117112082342021),(1520,135803981529221),(1521,1499296),(1522,1135007172124975158),(1523,4612122900580283072550),(1524,77380587570812985120686244),(1525,1135032458745126981),(1526,125355601207437),(1527,1121500773102297238),(1528,140754200363191),(1529,16712007895),(1530,1477242806694608904),(1531,126037453485803870320500804),(1532,77380587620358628872519861),(1533,12617998517),(1534,1612349146516611113),(1535,197366028607526),(1536,1441214007192395808),(1537,202317723689008),(1538,1878069770868924493),(1539,118209446625427),(1540,118209647952019),(1541,118209647976595),(1542,462838519510479095907933468170666729873429),(1543,307042076661112988414421516332),(1544,4612122919274463871008),(1545,436899197338763296),(1546,1396149973036482579),(1547,1531277205727518788),(1548,9445872501803636400285),(1549,1585320401255964704),(1550,1612342547366469673),(1551,4612194980715181514760),(1552,136354408882380),(1553,1135039063399170237),(1554,196820165500998),(1555,238048294338592),(1556,1396183508611162150),(1557,118210789040294),(1558,1031427681311695017),(1559,1711436585461653564),(1560,68917073743762315646640285),(1561,208915598639163),(1562,136353871487108),(1563,210014908588079),(1564,108210962374533060286029861),(1565,210013029539887),(1566,307042983687519092713074475052),(1567,307042983687519092713074475057),(1568,1121528813937500375),(1569,195720251220004),(1570,13209264911147591983142),(1571,14020966716625668907040),(1572,136903627292819),(1573,196819158228999),(1574,13209454077727453339680),(1575,195720318328900),(1576,9445872497403912167588),(1577,25636462686),(1578,7748142940296344128765738736795692),(1579,107606942186589563183054925),(1580,196819359555591),(1581,881490688558824548731148017732),(1582,623994625845600194305648066696),(1583,175930249535520),(1584,108312969494662),(1585,10920657160112907026437),(1586,1026940575633997924),(1587,14094897793815267631136),(1588,210019539697758),(1589,9076766462650871070886),(1590,118207567093831),(1591,195720251220036),(1592,210014103388219),(1593,9335137996365948010660),(1594,8892262985418631422092),(1595,1819512527466668073),(1596,981902380337037398),(1597,549490835746947104),(1598,210015110439006),(1599,1139547059999326365),(1600,1117010918779699332),(1601,1616818657256849416),(1602,1139548711078707404),(1603,1139547611433148585),(1604,13208868674100882423846),(1605,125358621474948),(1606,15302566035),(1607,508960090045956158),(1608,9445872508951535780027),(1609,4612122919274463854624),(1610,8634103167071704154309),(1611,8634103167072173965518),(1612,2941239),(1613,1616826354777866278),(1614,14942340134597927993410),(1615,14610298741271156064322),(1616,1878047779361161236),(1617,170981440864318),(1618,229255355867204),(1619,1441214007326769197),(1620,3726557585103036686344),(1621,12987070831177568526368),(1622,1585335794821480477),(1623,9297978721614351212598),(1624,126037194979185259254030404),(1625,309517049676330112222436499502),(1626,209460992016416),(1627,1589797059492626440),(1628,1441220607819104301),(1629,29319919527918515347783700),(1630,4612235510914549547037),(1631,14056927951404959309865),(1632,4501501003276764282912),(1633,210015110414430),(1634,8117490733720645378193),(1635,8892267488468502978700),(1636,8633891475896837357725),(1637,1135044011805769952),(1638,194072191680574),(1639,1603350193599430733),(1640,140752589652176),(1641,130307430326404),(1642,136355080077353),(1643,1607835650211070020),(1644,170427993702447),(1645,196819158704207),(1646,180333262274628),(1647,7674638256168252850309),(1648,9076653868811560542377),(1649,8276094662233603991441755060322336),(1650,1585320401456857105),(1651,139104933036257),(1652,92369111253032),(1653,9335178533710866424028),(1654,139104932864183),(1655,139103322153156),(1656,9445872513900143747292),(1657,508958440778514494),(1658,1026920232789541024),(1659,1914091971422060592),(1660,123314344747336099095494722),(1661,227054990278678),(1662,3579091736498750619656),(1663,135252212596871),(1664,29319919527919614859411478),(1665,3579091739247999860768),(1666,1108007568553951415),(1667,4612122919272450531357),(1668,37782510954696409440813088),(1669,10738606213),(1670,227055460081746),(1671,139104933036273),(1672,1603336997244936233),(1673,4169450602750602903569),(1674,9076766473647060861062),(1675,1108003719927218310),(1676,9445872502353392214173),(1677,10738532487),(1678,1187975),(1679,196820165476431),(1680,210014304976958),(1681,34156213124709237045723168),(1682,10067517573),(1683,66796730625444760787353622),(1684,1049447026616762533),(1685,1310855),(1686,1761440),(1687,1026920232789540996),(1688,120960977641668),(1689,136901480038575),(1690,3726665691837676298322),(1691,68725987008597),(1692,1139547611433148645),(1693,87970997739653),(1694,1108003720128938134),(1695,227055929843750),(1696,9445818464107209556049),(1697,188022797295638),(1698,9076653868811560534184),(1699,104465886789671),(1700,307042983687519092713074475045),(1701,4058725100662469214230),(1702,262470492037476332793527459884),(1703,71335183677961894102401192),(1704,1724940787072729168),(1705,549501284194697296),(1706,9445854490153905987752),(1707,454910297111822356),(1708,226504764604424),(1709,197370525368382),(1710,32644723813297375276466196),(1711,508954592353239062),(1712,8458606640825314068308624958464037),(1713,57128128270896396512624776),(1714,195720318328868),(1715,4612122917624860639254),(1716,72544293960510362747142301),(1717,1387141674270367764),(1718,135254830145746),(1719,25692699239116721896177684),(1720,1135037410910355612),(1721,11342708869),(1722,71335183677961894706446504),(1723,108314513285254),(1724,8117526774614171492486),(1725,2292187139941215097370564656316460),(1726,1544788004340949014),(1727,14765695123),(1728,1860039978257104966),(1729,140752589668572),(1730,3579060210201981927453),(1731,4612181467719021535264),(1732,136904567087273),(1733,1153045214564941981),(1734,1013431976714698897),(1735,76473450434700800018350225),(1736,34156213174253781957345348),(1737,4058720597062372016160),(1738,125906699329705),(1739,15385147560759206117436),(1740,170427993702422),(1741,1108007568822427783),(1742,180329101443140),(1743,812166045325699549844598210628),(1744,1441205211233746973),(1745,170427993726998),(1746,1387155418031472669),(1747,3579082718850914066440),(1748,549711270947254737214635131022),(1749,14429716616),(1750,197370726719589),(1751,633901773527669423098173849757),(1752,9335178530960543547549),(1753,1950091627557437460),(1754,15100780680),(1755,1400686560898859058),(1756,9445872506202152935620),(1757,187473511243814),(1758,140752589668560),(1759,202317723713553),(1760,9076798001593970180230),(1761,15101288661),(1762,1761416),(1763,1333157302144147464),(1764,1108007568822427798),(1765,1107986124788383891),(1766,16712007863),(1767,9445746396612466040913),(1768,122060220211335),(1769,9335137994716412084412),(1770,15100780694),(1771,126035018141776923609833493),(1772,1139547611433148648),(1773,13826056359),(1774,9076766462650870980758),(1775,1139534415078768836),(1776,13221675141),(1777,136905708413097),(1778,136905372393641),(1779,136905708413157),(1780,136905372770487),(1781,762645420148287538240942415892),(1782,1384593),(1783,196823789453382),(1784,122060220711095),(1785,886472674627797008622060863529),(1786,3726656681889508130857),(1787,76473745654669071571763412),(1788,1603336999258464292),(1789,2150158270771006118239627001348102),(1790,136901480038463),(1791,462801633332184016474644802299873380966406),(1792,136904768397476),(1793,139104932864215),(1794,139103322169557),(1795,68726859505751),(1796,14161453220),(1797,188569935560742),(1798,1153058409979240617),(1799,9187509969790390550692),(1800,12544348973408069525524),(1801,67073900716079),(1802,7870515798429769397531877688434732),(1803,1657386792662081584),(1804,1585320401322639377),(1805,92919471194247),(1806,100616656650375),(1807,128106796458149),(1808,49183585942885490755646020050852397060),(1809,196819964149847),(1810,1333140808999944228),(1811,196819964174423),(1812,188022327492630),(1813,15385147574503101579341),(1814,14315123789751604518916),(1815,14429716627),(1816,131951059804241),(1817,940942028867029695485570416676),(1818,123155436830816),(1819,563003283426680870),(1820,981897982155816976),(1821,215421516141055859897210675204),(1822,9335178530961348853917),(1823,77380144799411770892746909),(1824,61147003104704680988997221355635703874),(1825,1711436586065559597),(1826,210014103625815),(1827,262472003526792244406432153644),(1828,209461126332464),(1829,8634089656273022886021),(1830,1585320401457225760),(1831,1139547611097530583),(1832,139104932995287),(1833,9482747966750479745108),(1834,1139547611097129129),(1835,12876304794493026664514),(1836,792726454291169425),(1837,1134986279256858705),(1838,2150158272886700134584118252052486),(1839,72846488539933675269521582),(1840,626473528607483716876891340950),(1841,1319590975911280644),(1842,51177306242105847302383458256748167174),(1843,92919269867665),(1844,1720435536634175550),(1845,29319808824936074953621524),(1846,1720435537305329726),(1847,1008926177124515936),(1848,262470492037476332790507159556),(1849,7768425352015874300990411751727170),(1850,122113314174699270299787296),(1851,1477234009930588228),(1852,196819963764774),(1853,11363649242107862130708),(1854,20771398479259925572409333558976823340),(1855,562997787881807901),(1856,122060220399751),(1857,2150173130585465956269840052797468),(1858,2150158272886700103058918511525892),(1859,12986944723789992796192),(1860,139104932995255),(1861,222108462866476),(1862,1310743),(1863,117110606307488),(1864,1396149973036736553),(1865,2150158273491163044391432973639684),(1866,210015110438974),(1867,196820165247014),(1868,14094924823110485590078),(1869,20771479616327491572077834781940203566),(1870,196819964059699),(1871,1720571877820776510),(1872,196825936961637),(1873,454914145738465321),(1874,180325746081860),(1875,563012080257916981),(1876,1062977070778040357),(1877,210469755947025351500909035524),(1878,15385134050510213890067),(1879,12617996332616565317651),(1880,462799306899207946952516221462738133770261),(1881,436896997308817430),(1882,86321730297992),(1883,1026921332502495364),(1884,17614157418716658088526419101206233092),(1885,9076798001592157913238),(1886,14094924823110485729342),(1887,12752183462),(1888,12282282047),(1889,130869725246509817381969958),(1890,10773132750418941878293),(1891,202317723607088),(1892,15385147574503235821645),(1893,1842030525804879918),(1894,227055460081726),(1895,176477925204030),(1896,262463237560108839246212947972),(1897,57430950021617010118606989),(1898,1603336998385786921),(1899,15976740392965643886630),(1900,6247244621162532862840330308976646),(1901,9076766473645383286951),(1902,74357129229042957759561878),(1903,1585329197751697495),(1904,202867278102615),(1905,3984951637365066612804),(1906,11342708881),(1907,120960574365829),(1908,13208724541320620523590),(1909,479138177930515798609600180125229056884768),(1910,196820836663334),(1911,1720571877820973094),(1912,92919471194245),(1913,1860038328989442089),(1914,119989097627488584571437060),(1915,792375319181330021054232731685),(1916,1531274456545263621),(1917,1441205211233591313),(1918,15976758422209103831069),(1919,119989023840511190087385094),(1920,122105418945716624359235621),(1921,1657386791655301168),(1922,3791296842547986086240167315699566371089301508),(1923,1711436586065633325),(1924,1878056575655624724),(1925,10920792269752002215943),(1926,115461750888668854173417566),(1927,1711436585125773371),(1928,13577884562641187070032),(1929,123314344715806503187554370),(1930,208915598762037),(1931,11363649242107258052628),(1932,1387164214124453908),(1933,17614096576441723279861470218716069894),(1934,17614096576439003012277372519050453031),(1935,210023566155870),(1936,14094924861596077269086),(1937,14094442976437827977310),(1938,2150165700526935801809428260470790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695783,get4 s2695783 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695783 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7d2631c02118c5 0x178a793c021004e 0xb121fec3fd080a 0x3aaa794c19d062a) (w 0xf02755c13f01aa 0x19c433784050c82 0x3cae11781f4880b 0x11c4c0c13f1301)) (q (w 0x176048805c9e5b 0x134c3b383970dd9 0xf8c2d644d387be 0x132425b87389e5f) (w 0x2354276880a9e63 0xc541868e209e67 0xef61de83be9c43 0x11aa1dfc0b51301))) (q (q (w 0x95c0474f139e26 0xb5417b87ae9e6b 0xb4e169835a85ef 0x2fa279bc6090c9d) (w 0x374c33c830b14b6 0xf41dc4a5b8b5e 0x235c276880c9ba7 0xde41ce8f1a9e73)) (q (w 0x3c2e0208f0a9e37 0x121c022803d03e1 0xb7c37b4f0b9e16 0xd6a16fcf03093e) (w 0xad43d7449f862a 0x67419082c4856b 0x3a4433485728643 0xde423547af8396)))) (q (q (q (w 0xe7403183b69e77 0x3cfe0e585729e7b 0x3c927a0c61b0ab9 0x37460a4f258196) (w 0xffe1ff83b0982b 0x283a113c059044d 0x1642f94a0f80b2 0x170602c85c08be7)) (q (w 0xcba528c05914a1 0x164516432f80b2 0x26ae02c89aa945b 0x42518c0591461) (w 0x16400b401180b2 0x6e02c801a802f 0x325264bc059192d 0x1646644c9580b2))) (q (q (w 0x392e02c8e4a9993 0x2992122c0590489 0x1647304a6580b2 0xbde14f82f680b3) (w 0x434730c0e70e81 0x3d166a381f09e87 0x31ba7a3c0110ed5 0x6c3b14f4986fa)) (q (w 0x1ee45884f4b8022 0x1a447804f4d854a 0xffe20183fe9e03 0x3d1a4a6c94d1c51) (w 0xb2a7a3c01b002e 0x15927a7c1970326 0x16c62bb81b30b62 0x1cea7a8c7a70bc9))))) (q (q (q (q (w 0x5927a9c0110036 0x3b404b8f559b52 0x3994115835a812f 0xc543794e65857a) (w 0xc7c3fd4f57861a 0x11ac2a38aa89eb3 0x37c1ce84869eb7 0x3d7e2a285509ebb)) (q (w 0x199404180850b79 0x3c3b145bd829e 0x21c3b14f618032 0x53408e811b044e) (w 0x20227b0cf61029e 0x1f5a7b1c17502fa 0x4327b2c17502f6 0x3da60778f6782ea))) (q (q (w 0x29a7b5c1750ff5 0x53c0ac8a510506 0x29a0acc0810296 0x3cc4cf4f6d8126) (w 0xa141458226933f 0x20845288f609edf 0x20c08e82269ec3 0x3dc6528814f029a)) (q (w 0x89a7b9c1b71561 0x2227bac34f069a 0x278c2de866507ee 0x53c167861f0362) (w 0xccc48282c91b2a 0x16f6124866487ef 0x4400d80170039 0x2a660b88a9893c7)))) (q (q (q (w 0x1c4a7bbc11b0489 0x214c3b847138c7a 0x1c403c80770fda 0xc540d382bc9ef3) (w 0x16e42dd808a9ef7 0x5c7a940398072 0x3d2e00b8f4a8117 0x3c4a7a9c3851ce1)) (q (w 0x346a789cf250d2a 0x39c7bb4d1b80e2 0x3440658f129eef 0x3a161bf8e849e27) (w 0xd9c7424f7d88de 0x3e061ed83b09eff 0x3dda7c1c5cd0cd9 0x3dd475f4f858032))) (q (q (w 0x258c2a28c569d7f 0x18143374f879222 0x34c7b181089f13 0x3e3611a82bc9f17) (w 0x3a2c33685dd06b5 0x18ec18c8651151e 0x19e421f853c9f1f 0x3dd455282269f23)) (q (w 0x3ba27c9c5b1154b 0x30dc1ad4ee9867a 0x3e562e685e4986f 0xd3c7ba8a510b79) (w 0x16f630d862105da 0x33406a868b1e61 0x120a7cbc46f08d6 0x3d027ccc39b16ee)))))) (q (q (q (q (q (w 0x3d0667885770b5e 0x6b27cdcb730ce1 0x3e7616082bf0462 0x12aa7cfc5071d09) (w 0x290c40e4fa19272 0x3bc5074fa38326 0x237443886291f4b 0x33827d3cfa30d7a)) (q (w 0xb2456a832f1eea 0x3d6a670c2a50c52 0x383c3e0887312e6 0x12bc185823b13f2) (w 0x242c043814b0292 0x18a41728f7502b6 0x21e07f80f90ed6 0x3fe714895d179d))) (q (q (w 0x2fc45b5867b1101 0x21ca0adc5790736 0x70c0adc15b01fe 0x3e8c22880db010e) (w 0x3e9a043c87b02f2 0x2574714490b8a02 0x383e1cd894916d7 0x3e627adcac50bd5)) (q (w 0x3bc1be84a7894e 0x242c1c988e708a2 0x33867d18ce08727 0x13345eb80f90039) (w 0x6d432589f90f52 0xa94164830b1486 0x3e63148fa3141e 0x3cc0748ced0e81)))) (q (q (q (w 0x247452181b501f2 0x36c484875719c2 0x3e63148fa3141e 0x27e426684bf1011) (w 0x205405688de97af 0x75c1a782e49f4f 0x3e45eb8fa71462 0x245448e877319c2)) (q (w 0xc2c06d89090eae 0xe4c31482c9141e 0x3e64858fa3054a 0xa5c308856702b5) (w 0x297c3e980871986 0x114406d89090eae 0x242c6ea863b10f6 0x2574612408781f2))) (q (q (w 0x15e41cd88730906 0x395433b887917e2 0x242c228808710fa 0x33f2043c0f910f6) (w 0x4243ef805f02e2 0x3bc21a81751046 0x34dc43e8e5510f2 0x21ec485808710e2)) (q (w 0xe6c574408781f2 0x1af443884c102de 0x114407c80870ffa 0x2b426089ee810f) (w 0xc7c5b340f988a2 0x654507415b8c76 0xe4e15280ef05d2 0x28c43d4490b8c52))))) (q (q (q (q (w 0x5d470e49ef8592 0x21cc6dd89dc96cf 0x2f5e3a58c2493bb 0x21ac24cc499162d) (w 0xa0c14287f311ee 0x80c0e180fe99c3 0x1dc185832f19c2 0x3b445881b5120a)) (q (w 0x241606d884701ce 0x1334670c7ef13f1 0xa7c7234e1d863e 0x39c07688b09f47) (w 0x387448288129f4f 0x24167b3863b08a2 0x11444828e1d1025 0x110422387be920b))) (q (q (w 0x38660b88e189f53 0x23ea7d5c2850419 0x26ba7d6c16907ee 0x143404987bf1462) (w 0x19e42258b190a26 0x11ba58cc8471b1e 0x11441be8d8f929a 0x3eb440981311f5f)) (q (w 0x1efa7d6c4af11ba 0xe0c37b4fb18a26 0x23ec0bc83f69f67 0x3fa7dac4af11ba) (w 0xa14228875504b2 0xb2c0cd875484b3 0x1dc03888b10552 0x9664238a3104b2)))) (q (q (q (w 0x1efc7c8c5131f21 0x198c33386450b66 0x9660be867904b2 0x258c7ae8f1308dd) (w 0x1c6438d8915080e 0x245c3aa4fb788a2 0x1fcc03c85470afa 0x15f647b826b0502)) (q (w 0x245e1a28fb706bd 0x23dc409830b0afa 0x96c6df457d86fa 0x101c3d380a1132a) (w 0x1d4c3a4874f0d62 0xc6c187813908de 0x10e41408917026e 0x28625c84cb08a2))) (q (q (w 0x4de16781b51f4d 0x15f405087f31046 0x23dc40984b906fa 0x3ed446e84af04b2) (w 0x26209cc8fb1f5a 0x80440f40998246 0xaa404c82cb0f7e 0x42403b80711162)) (q (w 0x5f44238a31050a 0x1efa04cc8fb0cf2 0x198c33386450b66 0x23ec33c8f910132) (w 0x28447b409982fa 0x208c3f9816b0132 0x5f41fb881306fa 0x14257813901b6))))))) (q (q (q (q (q (q (w 0x48e46e88fb1122 0x4e6228894d1539 0x5f447d8b190131 0xa142ea85fe8133) (w 0x10fc5bc8a310cba 0x26426c84e90f7e 0x26647d88470cf2 0x4243f9805f174d)) (q (w 0x36c04c88f71046 0x1d3c56b87870272 0x11440be837d153a 0x3d9a04cc12311ba) (w 0x3402091c333026e 0x130422881378a02 0x204c0b781231026 0x315c20242598246))) (q (q (w 0x181434a89631222 0x2ba433780d10eea 0x2b460985011ce6 0x1304228834501f2) (w 0x96406e80df02de 0x2422091c1231026 0x26212cc5011afa 0x23ec44880050246)) (q (w 0x2eaa04cc087120a 0xa1410281c3068a 0x15dc1678847065e 0x1f4c74a4123836e) (w 0x11441a28e2914be 0x3de4141820284b7 0xfde47381b70fe6 0x204c091825b11ed)))) (q (q (q (w 0x239c4488451099a 0x15f667d87ba8247 0x1ac6185845113f2 0x38a240fc5051e25) (w 0x158c1bb8ac30eae 0x2ea4153833b048e 0x192c0db84510596 0x1ac46ca49058616)) (q (w 0x22c2091c12311ce 0x1ac668d810900ee 0x36c48bc17d10a6 0x48e47388dd0246) (w 0x5d44a6cd731f4d 0x24141674b199ece 0x241625f8b19036e 0x158c3ba83771585))) (q (q (w 0xcec21d82470a5a 0x208c47b82a70fe6 0x209416782cb1752 0x5bc25f864b036e) (w 0x36c7b38813063e 0x239c0438123120a 0xe5c6ac41238132 0xccc1674247880e)) (q (w 0x2e9e33c8cf0920b 0x28c41fb81c31abd 0xe42b143f7908e 0x26c0b580a106ee) (w 0x1ac47d3807707ee 0x214c482881302fa 0x2e9c47b8ba9059e 0x12bc0db82cb0c3e))))) (q (q (q (q (w 0x17145c5403991ce 0xe601c88fa8137 0x2862d785770abd 0x24247ae881f08d9) (w 0x1c6c48a840712c6 0x5ac140835f0e32 0x2414409845107ee 0x23dc167830b068a)) (q (w 0x239c0db8ba90142 0x224400288fb0072 0xfde2dd82268073 0x204c260816f026d) (w 0x23740db8451120a 0xe647d88e70072 0x2b9a09bc25f02c9 0x165c3ba856312c6))) (q (q (w 0x23dc21d8d130a5a 0x2ea441180a10fe6 0x2414409816f0982 0x2b7c1134ae7836e) (w 0x23742288ae695bf 0xe3a48bc0db122e 0x245c01c43ef87de 0x264473812311f6)) (q (w 0x2e9456f4039810e 0x83412e8a31185a 0x37474240998412 0x245e07387628247) (w 0x2b7e0be8dd51a36 0x2b7a3f7c7ef0ca5 0x1ffa56fc17d1ae6 0x224c2288adf1c3a)))) (q (q (q (w 0xdf460f874295cf 0x1d041e88e390af6 0x1e41e583c50c6a 0x34ac30c82a900be) (w 0x35cc7a782cb0226 0x1dc00e4b8b8306 0xb2c0898d2b0552 0x1c40768946974b)) (q (w 0x146c7b18ba4983f 0x18da5d2c4511c3a 0x315e2bd8c2d8cf6 0x11bc7ae8e691e49) (w 0x258c52f87d1153a 0x30943c787950f26 0x33ee1a2839b0b8a 0x2e945f5881511f2))) (q (q (w 0x315c2a384511716 0x43406d87549717 0x725d2c19b0306 0x3d8c0868d2b01ce) (w 0x76228851b1c3a 0x344e0be8d1b1e85 0x2e2c0da8ba5003a 0xe4043800515ce)) (q (w 0x18fc2d28e7c803b 0x1fbc5a0824b0c7a 0x2b9e167830b065e 0x3d7a5c5c4511c39) (w 0x20840028ae70336 0x1e1c658872b1cee 0x12fc2288a9d0e9e 0x2e2c3ff4ae7810e)))))) (q (q (q (q (q (w 0x224c555888715ce 0x2b9e00e8547010e 0x2c5a5c5c57b1f55 0x36c5c588db0afa) (w 0x346c3b280770212 0x11443f784bf02ea 0x3d3c167832f0616 0x15f631d82cb0552)) (q (w 0x12bc7bb84f91f31 0x424185805f0fde 0x346c3b280e71336 0xdf40da845102ea) (w 0x2e9625f812c962f 0x742be863b162e 0x15f601c8f4f15ce 0x11445d28e1d1011))) (q (q (w 0x15f6573801d0afa 0x2c5e03b80710e81 0x2c5c5c58c8f11f1 0xb2c19782a9068a) (w 0x2e2e46f884b059e 0x355c7cc80211c75 0x2e2c0cd84510eaa 0x2fac00284510a02)) (q (w 0x2e2e09488df0a8e 0x2a744b187750159 0x237c5c588150982 0x114400e8ae70afa) (w 0x2cfa00ec039010e 0x157c25f83770b2e 0x2ea418588870ac2 0x15e40db8d9515be)))) (q (q (q (w 0x1d0a056c4511112 0x96e16582a904b6 0x96a2bec0e70e79 0x35cc06d857d036e) (w 0x60c6ea8c571a56 0x1dc2f9863084b7 0x2ea416587650c32 0x15e40db88531a36)) (q (w 0x96c5d288d502ea 0x7401c8087015a 0x157c1538d70815b 0x15e46ca8ba90596) (w 0x2b7e444825b836e 0xd143dd89391d29 0x315c472863b0ca6 0x2cfe5d288d495cf))) (q (q (w 0xc2c40584cd15ce 0x2b456f82cf04b6 0x2b9e0438039003a 0x15f668d857d0219) (w 0x6dc0da8b3f02fa 0x21c0568adf15ce 0xb3a056c01d0072 0x97412d8adf865e)) (q (w 0x214c58b820d0412 0x212c4748579036e 0x7601c801d015a 0x223c056c16f1035) (w 0x33ea12dc7ff110e 0x114440488db06fa 0x39dc6128d4895cf 0x1e4c60b85510a9a))))) (q (q (q (q (w 0x258c4888f8715ae 0xe6c47e87570eb6 0x1404228837d0a8a 0x96e002825b15ce) (w 0x339c482864b0af6 0x96a573c2cb0c32 0x18646738ae71bb2 0x96e482864b0596)) (q (w 0x2b9e1cd8bd708dd 0x2c5e2288aab111e 0x20a432f83ed19a1 0xec427d812287db) (w 0xe6c47e88ff1c52 0x245450f84511eba 0x10d429687730eee 0x48e47284c102de))) (q (q (w 0x18646738c8711aa 0x20a6482880b0596 0x222247fc7230f59 0x96e002825b1052) (w 0xe6c2a88ad11595 0x221c44784350a8a 0x20a66438ce71556 0x26ee5bc89bb14c1)) (q (w 0x2a741ff80211d71 0x2a444e38a7d076e 0x37c3c08789122a 0x355c3aa855101ba) (w 0xdf422885450736 0x66c043800514c3 0x2cfe66b855095a3 0x96c0cd8ad11051)))) (q (q (q (w 0x20a60438039003a 0x2a744b2c9651dbd 0x274436e8bce95a3 0x1d542a880d10f02) (w 0x11443ff85451aae 0x794530837d000a 0xccc0cd8087000a 0x744c38a310496)) (q (w 0x7412d88290326 0x346a36ec0870072 0xaa439e881b02d2 0x23540da83330592) (w 0x20a664388e519ce 0x254e76f89531489 0x202a091cc870245 0x339c46a81231052))) (q (q (w 0x20a63d08dbe8247 0x36c0c38b510fda 0x8042e2810f0226 0x19dc62b863711ca) (w 0x361446a4b798736 0x261c199880b16f2 0x2224091839b08a2 0x21c002825b0dba)) (q (w 0x157a091c01d0072 0x96e1678ba90cb2 0x2660db89cb0131 0x1dc03883751495) (w 0x15e40db88530132 0x7401c84650246 0xe60e18208803b 0x2a8a091c95d1c4d)))))))) (q (q (q (q (q (q (q (w 0xe6c71383b10b86 0x38a450d89248cb3 0x257619989ba8dbb 0x272e2bd86750c6d) (w 0x292e1d181d305b9 0x190c14f893f18e1 0x2a8e64c8bbc927f 0xb3c15381b1044d)) (q (w 0x15b25bcc32f0592 0x3a6a5c5c5c903a2 0x61c3ef4bd78b3e 0x1daa658c4390226) (w 0x2ddc7144cd181ce 0x66c01c4cd78736 0xe6228875501fe 0x1b7467dc17d1d19))) (q (q (w 0x315c43c863b068a 0x2e944384d5988a2 0x21f404388671ab2 0x11aa6acc01d10f6) (w 0x23fc1b047858f0a 0x12bc3a5846a9ae3 0xfb44398aa9184a 0x272c309857910f2)) (q (w 0xe6c2288ce70c6e 0x15ec43c474b8cee 0x70c02f85db0412 0x335c1d8854d0336) (w 0x15143aa8e0f01fe 0x21ec22888731552 0x1d2c6ac4cd78736 0x335a6cac01d10f6)))) (q (q (q (w 0x1d5c3ad891115ae 0x365443885011212 0x39dc67c4cd7803a 0x1a544b18ad7153a) (w 0x3e6401187570eb6 0x383e2288a6111fa 0x383a70ec1710fbd 0x140466b80dd01be)) (q (w 0x21c40438867000a 0x7455488731b2a 0x15740dc83ee810f 0x251469c86150142) (w 0x151c32588791286 0xe6c57541b98af2 0x18144408e2287df 0x297c3c987d316ae))) (q (q (w 0x176428083ef0eb6 0x21c232887b0372 0x746ca88711ab2 0x21e62d846a803b) (w 0x6e67ae839d16ed 0x297c3c987d3169d 0x141c2e784830eb6 0x315c44743ef8742)) (q (w 0x250e4cc855d910e 0x15e40db882f0c61 0x19642cb8784969f 0x1d244e8837d0a8a) (w 0x114454e874f15ae 0x1dc03883748cb3 0x214c2bb80990142 0x367401c4099836e))))) (q (q (q (q (w 0x2b5c1cd88e917d6 0xe62288e290eb6 0x1ba43c98e9d05ad 0x286714875f0eb6) (w 0x1e1626c84e91e8d 0x1d543ab89631ac1 0x15141be84511c52 0x11bc15b85508eab)) (q (w 0xade4b189110c22 0xf040cd81891aad 0x336c0e1820316ef 0xec45e78c4b00be) (w 0xadc395878f076e 0x151426484b70eaa 0x17dc1be839b0fde 0x316e457801d08a2))) (q (q (w 0x336c0e18b770411 0xec45e78c4b00be 0xadc395878f076e 0x11442a287550736) (w 0x26da5bbc37d003a 0x1a2c0c48cd78352 0x12dc2648f310782 0x286e50d8a7c9ab3)) (q (w 0x358628383971662 0x356606e80df1ab2 0x2dde26484b716ed 0x316c45784510fde) (w 0x239c00e83190c76 0xdf42288d5898b7 0x30de1a38c369ab3 0xb1478c81a90f66)))) (q (q (q (w 0x1c6c3e687530e06 0x3c123d9c46f13b6 0x271c3d1848707fa 0x1e043c48911122a) (w 0x35742a680cd01aa 0x2d0426487550c0a 0xff62cc845106fa 0x2d0600e88af0632)) (q (w 0x2f7426689c70f89 0x21ac2ef87f28f8b 0x1f0c3d381830bbf 0x1e8c2ef4d9581b6) (w 0x60c1be854d1222 0x365457a86050b32 0x1f144098b4101b6 0x23dc2cc801d08a2))) (q (q (w 0x177e47d88e718b6 0x34ac5a0c0e70e85 0x3d8c4088d731baa 0xff262dc51b1692) (w 0x747b1810d01b6 0x16643e2813f0a36 0xff600e831908a2 0x316a3e2c2731f29)) (q (w 0xff631d801d07fa 0x35cc6894c5b8cf6 0x3b47304d1382fa 0x36761cd8c249b2b) (w 0x11bc4de82b50e91 0x141c1d08d4a856b 0x177c62d8d129c73 0x34ac074873c8bbf)))))) (q (q (q (q (q (w 0x202c0c18d731baa 0x35cc2be4c5b81a6 0x56c2bec80b0306 0x2bd20adcc5b08a2) (w 0x2d242be45dd8bba 0x177c474863b003a 0x211c7bb86b08afb 0x297c71445df81de)) (q (w 0x1144358c2d70e1a 0x37525a4c3450532 0x2adc4098b4901b6 0x399262dc01d0532) (w 0x3a12730c7230e06 0x1f1c7cb89f9096e 0x3746b08e610ea6 0x11441a28b4901be))) (q (q (w 0x2242734c2990632 0x316e47d86bd18b6 0x3b40738d730ec5 0x2d245a687ff02f2) (w 0x36c00e863b1b12 0x22fe45f87ce9cfb 0x1ffa74dcf7514c9 0x39a45a68e9d9baa)) (q (w 0x7431d800503ca 0x15f473e8d890a8e 0x35cc3a04e7d98b6 0x20540bc80ed01ce) (w 0xb5c38389ad1b4a 0x36244498299068a 0x3df275cc01d01b6 0x271c06f80dd1c8a)))) (q (q (q (w 0x1be438080a11272 0x34c6d285c507de 0x224c40a8299068a 0x742288dcd1baa) (w 0x1b72782c8b30af2 0xb8c711833d0c0a 0x357c3ad81c30f26 0x1b762e284511c52)) (q (w 0x39f447c8eb91e09 0x15f62be8c5b0cf6 0x2f3a48bc0ed122d 0x15f433f4c5b8386) (w 0x27e452e89089cfb 0x2e94670888894bb 0x3ae625f831908a2 0x297625f850114b9))) (q (q (w 0x297446a863b0ea9 0x4fc5bb4f058632 0x114446a863b0fde 0x1a325bbc01d0632) (w 0x27e402387c11d56 0x12fc18c84510d42 0xb447828b770d1b 0x19425bbc57b003a)) (q (w 0x247430882bd0a92 0x35643f74f05935a 0x3c1438382d71ab3 0x235414c863b068a) (w 0x4fc18c8451110e 0x3ae675c801c9e0b 0x743408b771e0a 0x288a5bbce7d0afa))))) (q (q (q (q (w 0x356c5de4f1980be 0x3df61be8d5c9ef3 0x1a3618c868d14b9 0x1d5c01e8eab13b5) (w 0xdf447e80391f32 0xe628088e908a2 0xdc2091c12311f9 0x2dcc0914a5d96da)) (q (w 0x12c401c8315061a 0x23a44598451097a 0x3e201cc50105a2 0x114469a4f9581a6) (w 0x15ec28080391a6b 0x15f446f801d0d02 0xe673e8b7711d2 0x11bc2438c4b1d55))) (q (q (w 0x1ca44b1891513a2 0x10d41cd8acb0e56 0x3e5e2a2845106fa 0x17c1cb81711449) (w 0x42467c8e5b0fea 0x22cc00e81891046 0x1a542028aea9f57 0x1d240d487d3122a)) (q (w 0x3eac23789b7138e 0x14044598451097a 0x37c06e80db068a 0x3e5440a817504b2) (w 0x31527d5c37d003a 0x39dc2928255085a 0x27f47bd867113aa 0x1c0c49c8ad70eea)))) (q (q (q (w 0x1d243a789630dd2 0xdf47d58a9d0ea6 0x7414c88b308a2 0x237c12ac3450a02) (w 0xe444988e90afa 0xfc572403996ee 0x36925bbc39d0372 0xa6453689b39366)) (q (w 0xdf44ac88fc9f57 0x3bc43b2495988a2 0x13e40ba8b671eee 0x17c7c54b67906a) (w 0x12bc2348b671f32 0x2f1c7c94fad88a2 0x120c23584f906ee 0x1f040ba891512e6))) (q (q (w 0x20d422889f90f76 0xcf42d88a649f27 0x1f4c237866f06ee 0x120c3ab8a5f12c6) (w 0x3e4c2578fad16ce 0x11445a6839b1012 0x1a0431d88350632 0x39f401c801d01de)) (q (w 0x5d47784a658afa 0x2994168868c96cf 0x7947344a65803a 0x15f4443801d0a8e) (w 0x3bc653280050072 0x8240f1c25d03c5 0x39843ea4f93841a 0xd1459980451f5b))))))) (q (q (q (q (q (q (w 0x33414c8e3704b2 0x3ed625f83190dfa 0x3ede00281e50d1a 0x10dc0b88f190211) (w 0x3c6640887f102ea 0x3bc400e85471f6d 0x3e62532c03914ca 0xddc1068ef180be)) (q (w 0x16c614585b10366 0x3a6a7dbc31516e5 0x15e434085010b62 0x1144077884b11be) (w 0x39f4532857d0072 0x3a1467c846a9cfb 0xc3466c89d50dea 0x1ba44b187d3062a))) (q (q (w 0x1d7c3ab8a5f1cc2 0x2bac1f780dd01be 0x79422883451d66 0x39861cd801d0532) (w 0x39f444988b30a8e 0xe4532857d11be 0x15f62e589948073 0x1032466c8cd0b51)) (q (w 0x203c1cd88fd0c0a 0x29962e28501081b 0x297c3c987d31e41 0x375446e4e7d8eb6) (w 0x3ace1408bba9d37 0x3bc5a68e9b1025 0x3a6e00e88fb0c76 0xc642288d591cd1)))) (q (q (q (w 0x3a6c4488b490c76 0x7447d88af03ca 0xa644d98bdc9ab3 0x3a6e21f87be9367) (w 0x211c122853d023e 0x1a32122c1831c7e 0x2cca7dcc01d174a 0x35627ddc9f91276)) (q (w 0x15026acc8fb1f72 0x38346ac4fb9888a 0x315c6ac4e0d8072 0x3efe2bc8bf09f7b) (w 0x3ef400e83fd02b5 0x56e01c8d591f7e 0xff44728ea71111 0xe400e86370af2))) (q (q (w 0x3ef40ad813f1ab2 0x47c0a5415b9a26 0xff66d68d9c823f 0xb4400e868d11b6) (w 0x1a3446a4fbd9c1a 0x3efc168801d1f7a 0x3ef60ad80391ab2 0x3c162a38f050039)) (q (w 0x3ae678285471d71 0x140f28e69110d 0x7940028fb49cd3 0x3ae4734868d003a) (w 0x1a367de815b003a 0x23a47068f9711f1 0x237c00e82d11f7e 0x1a3401c8d5902b6))))) (q (q (q (q (w 0xe412a88928073 0x3984346815b11be 0x56c46f80391126 0x81201cc68d1166) (w 0x204a0adc193032a 0x367212ac0d31baa 0x954573468d93a2 0x23dc1be845101de)) (q (w 0xe400e88dd0cf2 0xdf422884a69ab3 0x129e6ac80ef0a02 0x740be894d04a9) (w 0x19e447b8ae711ba 0xdf401c845111ba 0x3eac58c8812929b 0x11442538891129a))) (q (q (w 0x3b0449244a7803a 0x388c2b986050386 0x17141cd89d11272 0x6cc1448202929b) (w 0x1fca573c0791d7e 0x25343d08dbf1046 0x3bc33c88f70b8a 0xe6c73e84829633)) (q (w 0x27ca706c8f71ab3 0x1b6c47e8171086e 0x140422880ef1f2a 0x1ac236dcb1911ba) (w 0x1ac614c845101b6 0x248c4f9c023076d 0xc5418686e915ae 0x11bc6b787530e9e)))) (q (q (q (w 0x203a491c299136e 0x248c74285050c82 0xfbc05080df01ba 0xd14228839b0b8a) (w 0x23dc4578255136f 0x1ac400e80390cf2 0x398212ac01d068a 0x224412a88dd115e)) (q (w 0x129c00e80390db6 0xfe01f83b884ab 0x129e0b8828106c1 0xf0234fc69f06b5) (w 0x178a36dc189085e 0xf8c1ed83b10e5a 0x62474283c108d6 0xe6c2e280a101be))) (q (q (w 0xd1400e8451019a 0x1cb64b185050a0e 0x11bc23683790ded 0x11444b1872d1633) (w 0x141428380390c96 0xec436d89229cd3 0x30547ae84811d0a 0x1c1c395875705ae)) (q (w 0x114428385051cd2 0x1b6e1a2801d0532 0x39a6228834519e5 0x1d6c5728ad7007d) (w 0x11b201fcf5d073a 0x258c6d2846f1f66 0xe0c7a9439d935a 0x11b426984869cfb)))))) (q (q (q (q (q (w 0x258c52f8da508de 0xb5c383870d135a 0x1f32269c29908a2 0xe1466b418f831e) (w 0xa24141822699af 0x1d242b48d809d73 0x1144739846b0ce2 0x36041f78cf89b03)) (q (w 0x6241a2845114d2 0x360600e825901be 0x11ac57584bd0809 0x1ba44b18a5f0faa) (w 0x101622887070e1a 0x36044ea87c9182d 0x37c0c48345080a 0x2422202c01d04b2))) (q (q (w 0x25b425347c98ff2 0x19c23fcc43b02e2 0x245449c8aeb0ad2 0x1d4c3a486e914d2) (w 0x15a61a2845108de 0xd5437a8e6b19c5 0x1eca575c451062a 0x39f43068609056a)) (q (w 0x166c3e242b5853a 0x1a5434583c10dde 0xc541868703075a 0x39f42378d6f0ea6) (w 0xafc1868118875b 0x242478487568233 0x1e8c1d647b388a2 0x177a15ac2b5073a)))) (q (q (q (w 0xeb60c184ed09f2 0xf0416b8f870e0d 0x6242838505068a 0xeb44488299007e) (w 0x13b40c1853d084a 0x7422880d31026 0x13e412a88af0072 0x1834161403f91ba)) (q (w 0xfc7d745df937a 0x136427487be807f 0x27446ce88f699c7 0x10941d88729048a) (w 0x13b40c1837d0a7a 0x36c27c80d31026 0xa2475f4d818902 0x9ac1af816b0fe6))) (q (q (w 0xc5c2ef819b0406 0xcf429e84ed1026 0xedc171842500be 0x274456b8c5b0762) (w 0x1d243a787230e06 0x11441be846f0ea6 0x120406d84f9108e 0x367a144c8dd1b02)) (q (w 0xc5c56b881309da 0x23742378d6f0e9e 0x224414c837d0bbf 0x12046c0817d0512) (w 0x7422888dd007e 0xfe27c82550072 0xa260e983a315c9 0x3e2a01fc501007d))))) (q (q (q (q (w 0x316e2288ef101de 0x1ba46d1889106fa 0xfc00e89090ebe 0x4223d9c03f0f66) (w 0x60c01f84511de2 0x36c1be80d31026 0x1ece00e88dd0f66 0x1ece3d9803f12b1)) (q (w 0x2f8c7ca81751025 0x1ba46d18d819122 0xfc00e89090ebe 0xdf4202403f8f66) (w 0x15a61be8568880b 0x3e546cfcf671025 0x1ecc01f80db003a 0x22441a286b0807f))) (q (q (w 0x1cb447b46b1875a 0x1ac46d18707048a 0xeb444884f909da 0x9540698813115e) (w 0x1ac646e801d0072 0x134a396c0ef1121 0x1cb4269c505068a 0x23da3d9c8af0c96)) (q (w 0x12bc739cf410dba 0x258c237846d06ee 0x22442288e290eae 0xe401f88e704aa) (w 0x7435887b309a6 0x1ac601c88af0c96 0xeb606983ad1025 0x3e445d384451909)))) (q (q (q (w 0xec41bc8e408f67 0x25342e287290f42 0x14f421287b311ee 0x321647388af0c96) (w 0x17e47ba842102c9 0x15dc2d7843f13ca 0x10844a688f68843 0x13a423687bf0e92)) (q (w 0x141464284af09b2 0x239c42384510a0e 0x22441d6817d09f2 0x23da1d6c48101b6) (w 0x204c27682450db6 0x36c27c88af01a6 0x95401f88dd075a 0x1086358801d0072))) (q (q (w 0x1c044e384a11f3d 0xdfc34886d71f3a 0x3740be84210bbe 0x12041d6829901be) (w 0x79422884f90d62 0xfc12a88af003a 0x39ca1d6c8dd0072 0x316c409837709da)) (q (w 0x108646e889101a6 0x12bc1bb8f411c19 0x258c2108b6308de 0x224422889090eae) (w 0x34c40944218e5a 0x258c25784ed08da 0x120c02c87570cbe 0x15dc2d7839b0b62))))))))) (q (q (q (q (q (q (q (q (w 0x36c42384511c1a 0x16646e88910842 0x108614c83450f91 0x2e9c30186471edd) (w 0x211c2bb85af0f66 0xeb473480588b63 0xe412a803f11ce 0x5f42d888f7003a)) (q (w 0x95401f88e711ba 0x1fdc6d245b18072 0x12bc276881301a6 0x16414c85b10bbf) (w 0x95400e8451075a 0x237401c803f11ce 0x22421d6c50100b3 0x722d8c8131ed2))) (q (q (w 0x25ea301c0591b02 0x264c31c830b1f5a 0x1ac61a2829919e2 0x11447d589a51025) (w 0x1fe43f9807901b6 0x37c06e86b111ee 0x95401f88e704b2 0xeb40f28039115e)) (q (w 0x180c1a2801d00b2 0x29447b7887e8d63 0x3dbc209432d865a 0x15dc2d7832d1922) (w 0x96406d89a4865b 0x23dc3fc87f300f2 0x95401f88e7065a 0x1efc1a283ad108e)))) (q (q (q (w 0xe435884f509c2 0x742288fab1026 0x1faa01fc0590c06 0x17143d08dbf1046) (w 0x19d446d80ef129a 0x16601f80390cee 0xf6c140806b0775 0xf043518a9d05be)) (q (w 0x1a144b18ad70f4e 0x2ddc383870b0312 0x192c0f284511b46 0xa6428285070072) (w 0x1b6c1be80d5019a 0x128a12ac01d01a6 0x1fac7bb8439095e 0x3e2c411876500be))) (q (q (w 0xdf412a80db16ce 0x20247b18d1b0db6 0x227441a845101a6 0x221c27c867511b6) (w 0xe433b801d00b2 0x4a436d432d807e 0x19d446d80df056a 0x141428384d301ba)) (q (w 0x227402c8887065a 0xe4325803f0cee 0x35ba15ac451003a 0xad440483171d0a) (w 0xcb426980df01ba 0x1414283889d08a2 0x164443801d0532 0xfc01c86770c96))))) (q (q (q (q (w 0x236c2288cf2856b 0x221c33b83450cea 0xfc33b82b500b2 0xad628080598072) (w 0x17c1cd84370771 0x5d441181090fe2 0xcb6447881101de 0x1d6c3c980ef1e41)) (q (w 0x24241d6ca5f0fa6 0x12bc0ac4413856a 0xcb2251c9171dbe 0x180e01c803f0cea) (w 0x2b5c00e80d300b2 0x1ac615a89090eb6 0x128c41144138826 0x1ffc3f08f6500f2))) (q (q (w 0x34c01c84131042 0x24543b98a99003a 0x16415a89090d62 0x1d6c56b832c8827) (w 0x114423f8ba30906 0x11c1d684828947 0x1f821d6c4511d56 0x2a6406d83ad1046)) (q (w 0x11c24189150ee6 0x19d425184511d56 0xad402c8039007e 0xeb6209801d01a6) (w 0x1645b184c10c05 0xad4484875b15ae 0x56448b4413875a 0x104a0acc0791042)))) (q (q (q (w 0x104e228805914ca 0x3562251cf950945 0x2a62301c2b508a2 0x1ac621d82811eb6) (w 0x2cc73580471d09 0x5c41238a21144a 0x346c3f0805f0ec6 0xad422888230212)) (q (w 0x1ffc0ba843516ce 0x16406d801d1f2a 0x19d400e84a30c06 0xad402c8039007e) (w 0x104c06d83ad027e 0xeb415a8420875b 0x304c78d4413803a 0x5c421b8a21144a))) (q (q (w 0x208c08487f100be 0xd1406e813f056a 0x3e5440883ad02ea 0x104c06d801d00b2) (w 0xad601c803f0cea 0x1641d6c45114c9 0x2d242ae4059856a 0x3d8c08642b59332)) (q (w 0x16415a80db01a6 0xfc00e8501056b 0x11ac21786f68827 0x1d2439483b10843) (w 0x235457387ea8947 0x109429f8835110e 0x367425183791c82 0x70c3d087931b7e)))))) (q (q (q (q (q (w 0x38a46af8b510eb6 0x13e409f864b08a2 0x34c7b185050a0e 0xe6c20985c5003a) (w 0x3a3401c850100b2 0x140400e80d31ec6 0xdf434684a28abb 0x157412a86db0902)) (q (w 0x34c01c864b08a2 0x141c280801d027e 0xfa12ac4130a0a 0x103215ac01d056a) (w 0x104e228840d8b8a 0xad615a855d84aa 0x10dc7b0818b0fc1 0xec402f84af084a))) (q (q (w 0x258c1cd8f9908d6 0x23f43ad8ad70eae 0x259c555418b88a2 0x5d468d818b06ee) (w 0x395464387ff0c2a 0x1d6c56b832d0af6 0x39820c5c45111fa 0xe401f818b080a)) (q (w 0x95400e813f01a6 0x1aa0c5c55d056a 0xf041db83b10862 0x1a1434a872b0d46) (w 0x3a144918cd7073a 0x120412ac299027e 0x141426980df01ba 0x740f284510a0e)))) (q (q (q (w 0x4fc0c580390c96 0x19cc2b38a68856b 0x190437487d30c22 0x9543af875714be) (w 0x3741cd83ef14fa 0xd1415a87c901be 0x79422889430532 0xe401f864b003a)) (q (w 0x22aa12ac18b00b2 0x2392196c0051caa 0xe764ac8e551f7e 0x1d3444484af19e1) (w 0x18c4309839b12b2 0xe74447857b0a02 0xe401f818b00b2 0x15a21cec2550a02))) (q (q (w 0x741ce8e610a02 0xe401f832d0316 0x2534061425584aa 0x3efc67688d506fa) (w 0x2c5c44440c388a2 0x176406186370af2 0x62c02c803f0072 0x114412a8a6504aa)) (q (w 0x114415a840c8073 0x1144532803904aa 0x2444043403984aa 0x1d543ab863912c6) (w 0x15141be84511c52 0xadc31c808680b3 0x2522043c9631222 0x1cac3c78acb0bb6))))) (q (q (q (q (w 0xdf42a28d5d010e 0x62e2bc862e8187 0x9562f18ac50a55 0x21e2a2837d010d) (w 0x121215ac9d10459 0x37c14442b79516 0x27443d784828513 0x26d2196c91b122a)) (q (w 0x7d21cec1a306fa 0x10dc4dc42eb85d6 0x11444b2846c880b 0x22242ba888e89a7) (w 0x1e0437182b48abb 0x15140d1854f0f16 0xbde48d82f6856b 0x26ea2b3c45115a1))) (q (q (w 0x1e4c6f9456986fa 0x1d5c3ad891115ae 0x21cc5548a450a8a 0xe6c228884d10e2) (w 0x19ce53288788c07 0x1a364398aa91be9 0x26f2351c7a71c2d 0xdf41ce86db8c1a)) (q (w 0x2fb4566439d8346 0x1d567be88e08e5b 0xada3d7c6450cc5 0x8b20e4c0df0392) (w 0x68c38586870f26 0x274449c8eee856f 0x1fde2da82268f93 0x89a3fcc28716a9)))) (q (q (q (w 0xadc74843098612 0x257c74842b7868a 0x21fe14c83451b4a 0x422491c5d50bf1) (w 0x270c57049439c4a 0xd14500835d1293 0x7bc7ba8d46929b 0x18546ba8b9e92b3)) (q (w 0x15d433a85af0c26 0x353c11c855e92bf 0x191427086648473 0xa7414d88d892cb) (w 0x3a8c40549678c1a 0x19ac1a08b729377 0x2dcc71149c38cde 0x3ca44e186050c86))) (q (q (w 0x12c438187930fa6 0x1d7c3ad8a5f097a 0x27961cd88fd0e9a 0x1404228839d1142) (w 0x1d460d187509517 0x20e47ba811b1309 0x1cc03680950e7a 0x3bc0b881090fda)) (q (w 0x31941cd817515d2 0x12bc4dd84e10ea2 0x16d42cb8f9508a2 0x3dd459747518b66) (w 0x1f4c6fe866e9533 0x187c31c88fd14be 0x140422887510cc6 0x24e463447518cea))))))) (q (q (q (q (q (q (w 0x1f4c0778f22958b 0x198430f88fd14be 0x19d428084510ea2 0x1cf466f87ec8ea3) (w 0x134156826302e2 0x42459782e315d2 0x5d4077834f08d2 0x20e44058c0d14a2)) (q (w 0x258c0438ad711c2 0xe6c47e87570eb6 0x140422885ef0be2 0x2fc4545813f1f2a) (w 0x70c57b45f18cea 0x9741328d409597 0xd3c23482e30a4a 0x202c6068a5101de))) (q (q (w 0x2b5c3b988e11072 0x1d6c48a8963010e 0x17c41cd88fd0eae 0x3e54545813f0ea2) (w 0x180c33a84510a02 0xa64445425d8a36 0x39dc79e82bd1bfe 0x1e243958703138e)) (q (w 0xdf42a9879f0f16 0x99600284510346 0x1c0c59f860d0579 0x37fc34a875319f2) (w 0x161c3958e771e7a 0x68c1be82650f3e 0x33406a800508a2 0x154c686878084cb)))) (q (q (q (w 0xdf40d1850108a2 0x199c2578d348aa7 0x140433a85530b2e 0x17c61cd80c48aa7) (w 0x154e2a987519112 0x1d4422882650739 0x180a132c5530616 0x97612e82650a36)) (q (w 0x21c3958f3d1d55 0x11441ce837d00b2 0x235202cc2d10cea 0x10f202cc05919da) (w 0xec41de806907b6 0x9961cd8df5076e 0x19622a9c2b7110d 0x18bc3098663095e))) (q (q (w 0x13b44dd46038cea 0x3d8c2a04659895e 0x196433385ef0ea3 0x16433a85530c06) (w 0x154e228839d01a6 0x6243a3876d04c9 0xc2c3cf872b1e7a 0xe741be80d30aa6)) (q (w 0x142ec864b08a2 0x2f6a132c25d00b2 0x297c6d284831e66 0x3a44196870d0df2) (w 0xa641a2817d0736 0x164132888911aa 0x16612e867508a2 0x1532132cced10e1))))) (q (q (q (q (w 0x132c48886850b56 0x38ec3c780df01ba 0x6944ee8bcf01fe 0x29842a281cb033e) (w 0x2aa413288670d1a 0x16443a886910e6 0x1764325845104ba 0x67e4af8d3880b3)) (q (w 0x16212ecf7502c9 0x33b442c4059833e 0x21c3ab8a4484cb 0x154e33a84510736) (w 0xec4241817d1721 0xe6c043872b0eae 0x11441be855310b2 0x216a043c84d0cea))) (q (q (w 0x16602c8087033e 0x271c73b8f3d1bfd 0x21e1be84511522 0x23bc04387891da9) (w 0x373c1d84087915e 0x1e2448a8a910906 0x60c1cd8ed50f02 0x21c46e867909da)) (q (w 0xdf41ce80d31026 0x30344ed408788a2 0x1d6c56b875712c6 0x57c0418f74833f) (w 0x1b41e5811b0292 0x3bc04a810b164e 0x5a40b884250fe6 0x13d44b485250f7e)))) (q (q (q (w 0x14044238451095e 0x31522a9cf951026 0x1d3479484bd0962 0x22940fb45ab8a02) (w 0x3bc2b18175029e 0x17442d58c0d06ee 0x1994786861b0b9e 0xe6c2d789650aa6)) (q (w 0x1d7c38185f11122 0x1d6c56b875712c6 0x297c3e989150ee6 0x239c7ca881311fa) (w 0x22bc43d8863010e 0x16446e850111de 0x18242c941f788a2 0x331a2a9c5ab057e))) (q (q (w 0x10943f980931da6 0x1494077817502e2 0x3dd42a9846912d2 0xcd4528819f0496) (w 0x1dcc3e981f70616 0x1d7c48a8a5f0e06 0xe6c2f888fd1122 0x23742808f951026)) (q (w 0x211c45788ef08a2 0x67e02c887b10c6 0x3cf43db85d11c45 0xb140cd856306ee) (w 0x1c0c4e88ad70642 0x11b43a987490e9e 0x183440980d3062e 0x186c25785df09da)))))) (q (q (q (q (q (w 0x23bc2288b9f1326 0x21c47385af115e 0x141c37b41f78cf2 0x271c24189370942) (w 0x296c37c8701122a 0x192c228837706f2 0x1c0c76c44a18a36 0x11bc158875300c6)) (q (w 0x1efa250c4510942 0xcc3d98f9107f2 0x19142d78be9037e 0xfe633c84ed19e2) (w 0x120c06d84f90489 0x10f2122c39b1c52 0xf6c3a3876d077a 0xedc1d8818900d2))) (q (q (w 0x258c56b846b1e7a 0xddc12287570eb6 0xe6c250818307f2 0x13b419a8a510496) (w 0x176432584510252 0x239c42388af11de 0xc2c33c851b010e 0x21ec431819f03ee)) (q (w 0xe6c46c424580b2 0x1d240ce81a113a2 0x183414e829b148e 0x12bc2ef865708da) (w 0x16bc45788ef08a2 0x7dc33c808711ce 0xac40338ab8877b 0x183414e829b0ae2)))) (q (q (q (w 0x276c6b7839b0f1e 0x8a411f8be906ee 0xef46788647066e 0x16bc45788ef08a2) (w 0xc2c33c808711ce 0x21ec40980d303ee 0x164431819f048a 0x1b8c48a8f0a80b3)) (q (w 0x5e42a040878312 0x7de5c48d64833f 0x9166298b5b1885 0x7145698705149d) (w 0xb4c48441c58686 0x1be44d689150e36 0x1a447ab82bd1412 0x68c13e84510392))) (q (q (w 0x1d6a0e2c1c50532 0x10ac24285cb19ee 0x11440c48eab19f2 0x7262588501027e) (w 0xb4e37087571e15 0x1f3c3718a191e15 0x17342be43bd8faa 0x18141de866b07b7)) (q (w 0x1e7c2a88315061a 0x12c40e482d31222 0x9f42288469097a 0x14040d18245038a) (w 0x71606a80cd027e 0xfda0e4cbe3110d 0x3dd418442458c8e 0x3a2a169c6650b76))))) (q (q (q (q (w 0x186c6a743098e22 0x17147a843bd8cbe 0x1de479785e887ef 0x39ac65d87990856) (w 0xd5434786f515d6 0x14043258451068e 0xfe61868315027e 0x1bd42e58cf91975)) (q (w 0x114418a83f906aa 0xd1c1a0813f0a02 0x10f61ee8c0e87f3 0x7ba250c52f0bca) (w 0x2e345c589311e02 0x1f5430684a88afb 0x1c0c79444a997b2 0x177e14d89948b57))) (q (q (w 0x294433182450ccd 0x17a61bf8966848b 0x2392251ce850945 0x18e420545ef881a) (w 0x3ca412589c30aa6 0x12c438187d3048a 0x1d7c52f84af097a 0x23ac1cd88fd0e9a)) (q (w 0x299428084511086 0xe7428085ef027e 0x2994408440b88a2 0x102e2288f950816) (w 0x1c0c3d38f290941 0x128613e87530e9e 0xcdc7ba82fd165d 0xbf632f86630b76)))) (q (q (q (w 0xcf419bc3ab1249 0xbf430f8639165e 0x2c642578129062e 0x141444384a1126e) (w 0x171420689b70a0e 0x20d446b88d504fa 0x192c20588db113a 0x2c6217ec451073a)) (q (w 0x102e28385050942 0x1284391866906b5 0x300a2a9c27d0ea6 0x17be2c4858b1dc2) (w 0x23f414c81cb1c15 0x13e42068603911e 0x13b467681830a76 0x1be46d2464588a2))) (q (q (w 0x223c1cd8299065a 0x369232bc4511022 0x391425046598532 0x1d2449c84070b8a) (w 0x4fc228839d0c96 0x103427c8d828def 0x195c37b8937095e 0x114417e864519da)) (q (w 0x7160e2856685fb 0x159e228839b12a5 0x1b43a18b530d7d 0x30342348f1900e6) (w 0x5d44b18ad70212 0x180c3ab875b01de 0x2044280839b11fa 0x114442188eb11b6)))))))) (q (q (q (q (q (q (w 0x15ca322c13f01a6 0x3aac022805f1906 0xb4407786dd1f16 0x195e2e2839b04fa) (w 0xcb4251c2890945 0x195e32b88870532 0xe6c20685070a0a 0x191413e85ef075a)) (q (w 0x334069864b08a2 0x2f6a36ec2fd027e 0x180c37bc4ed0306 0x13e420646039022) (w 0x13b40c1853b0e0b 0x1414251474788a2 0x103414c832d0a0e 0x17bc3a387ff0736))) (q (q (w 0x146c676860304fa 0x34c066813f0dba 0xbf6325845105fa 0x21644db8ced109d) (w 0x11441cd8a650186 0xbf4430885110ba 0x103437b88588187 0x30c06987fb14ca)) (q (w 0x30e22882fd10c2 0x12c479e8e771cb9 0x2aca17ec469097a 0x3a1478d832d80c6) (w 0x11ac29284ff09f6 0x258c50f877b05fa 0x11443d187a50f56 0x2792251c0cd086a)))) (q (q (q (w 0x236c28088ab08a2 0x180e06186770c8a 0x1c446078e8b0d3d 0x19142d587ac8c8b) (w 0x2cba2d5c27d0bd6 0x19167ba82270556 0x179436ec8ff06b5 0x19141148c0f1d16)) (q (w 0x10e43f5817b178e 0x132c18b87110b56 0x128449b8b1901de 0x13e42838505110e) (w 0x235c2e2840d136e 0xe741d6889d106a 0x9f433b864b08a2 0x1ca40ce80868943))) (q (q (w 0x172c60783c10e66 0x17b425e84b105fa 0x114425185670a5e 0x10d409f827d0c96) (w 0x263c6014087838a 0x9f4280808718a6 0x101c2e58b80810f 0x8a46a741c58852)) (q (w 0x17942178597181e 0xec217ec27d0a5e 0xe6c32b44a3885e 0x334069864b08a2) (w 0x104c28288d7027e 0x9f42508087038a 0x128606186770c06 0x21622b3c2731ead))))) (q (q (q (q (w 0x21840618677075a 0x2a4c5fa40c38942 0x12862288672875b 0x24ba122c4ed0489) (w 0x19dc2a0853f09d2 0x2644297460382fa 0x180c43384251e7e 0x21c4440839b19da)) (q (w 0x30c43c884d0942 0x25b41b140c380b2 0x67415e44a182e2 0x246c4d68ad90c8b) (w 0x72c14c87190e36 0x19ce15c8e208caf 0x2a0a37bc9710589 0x114420547479292))) (q (q (w 0x35ec4ef440b8c96 0x134c1fc84bd0962 0xc3418a81c50a02 0xd844dc817287f3) (w 0x2b5c3688379085e 0x1d3c7ab8e470e46 0x2c642e686690ea6 0x71432585050816)) (q (w 0xfe41868315062e 0x103413e8451073a 0x21ec45788ef08a2 0x16406188f710c6) (w 0x26b457082be87f3 0xd6c38c871b1272 0xd144b882be8817 0x303c7a844d38532)))) (q (q (q (w 0x1bdc1ad819d0e3e 0x281c79446f784fa 0xebc37b8e8b033a 0x11bc1bc87110b56) (w 0x171420685050aa6 0x11441ce81c507f2 0x21ec45788ef0c96 0x30c47b886304fa)) (q (w 0x1b4458439d80b2 0x19cc55c8b9c87f3 0xc54186839b0b8a 0x218c13e88af11de) (w 0x33406a805911ee 0x154e061887b073a 0x245a2d5c2a51765 0xdac514467381de))) (q (q (w 0x35e09f80d68def 0x2de23a6c62b1d75 0x3d3c507476d9e9e 0x1ece2668b588f13) (w 0x2f5a04bc013012d 0x161c1e947b78b0e 0x229606f8a4a87a7 0xf6a46cc5751bed)) (q (w 0x3d3c4f743db8b12 0x91e214824691ff 0x8b248bc349127d 0xda478e422d8346) (w 0x5660bb81589263 0x16f216fcc0305bd 0xccc4cd45bd8c2a 0x35e40058cd2926f)))))) (q (q (q (q (w 0x1994311847b0ab6 0xb3c27982c90c3e 0x185c23b493f8666 0x252633b863309ca) (w 0x25a4a9cd191831 0x3bc0ac4097879a 0xb4e52882d282b3 0x34fa2dec1990b79)) (q (w 0x355c158874903d2 0xccc4c349658b0a 0x34e430a88d892cf 0x26462288cba91b3) (w 0xbdc3c381670af9 0x1ba4371891513a2 0x11443a987490e9e 0x3a8a17bc5450396))) (q (q (w 0x36ec2c2457d895e 0x5a45ed499388a2 0x17142548d20936f 0x355c0f489928953) (w 0x361440541e988a2 0x25924dcc45111aa 0x27c41cd89b906fa 0x259623288d908a2)) (q (w 0x2aac28081e91f31 0x23644b288871112 0x221a0f4c45108ca 0x2596447845114ca) (w 0x4320f4c1e91216 0x5f45c389bb8ce6 0x7a60f48ce70c32 0xccc2b485f111a9)))) (q (q (w 0x119446c867508a2 0xe6c4c989b893bb 0x119446c89dd0396 0x10bc0338e709373) (w 0x179421e85ea93cb 0x11cc3a787a7087b 0xd6c1b0831b0266 0x4cc650871a8267)) (w 0x27be2f888da8267 0x17c446a82f70b09 0x27bc13e84510bde 0x5ef))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(3,72845344589573134576918664),(4,6287759922768338584462920419164164),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,761166616981053492),(28,92915846799445),(31,1116985623434682453),(44,9335137967774550909013),(46,7305658333200229924999),(62,14315015698960621871108),(67,626431815611866742573177839637),(69,981897982156013608),(70,515044718053547161499015979150),(75,999912927468421255),(76,1139543212245295273),(77,196820836687942),(80,4058675554467820527638),(86,62128917241885),(93,1270064574820999191),(94,124824616366432827151122451),(95,14295908557),(97,9335173996571569872981),(98,436896997308817449),(107,1918587496001439842308),(124,436896998315237396),(127,454911396623466518),(139,1139540462862303411),(140,762656296790729732232317198356),(143,990912325283455116),(145,495451490656903250),(147,135255031472341),(150,4612122918174616887351),(151,11806195456741503901717),(153,92798139032855127794267164795829257432555740289277972),(155,8191151602079091572878),(156,454914145738465302),(158,16577634500),(159,67),(168,12148162621),(169,9298167939327208341660),(171,10067443745),(172,76472675419212386325897270),(173,127555161366691),(174,1108003719927685270),(179,1396163716931960851),(182,13221757061),(196,15089819494550180372486),(197,1153058410315161769),(198,1153045214430617760),(199,1724932539460239410),(200,945892588104166460805685567520),(207,1153045214430625949),(213,10773132750418941878276),(214,10773348923201055662084),(215,10773348927599370608644),(220,3210102801381992759303),(223,810742502202318980),(224,1026915284316102788),(226,62128246087728),(228,123156040515638),(234,262460819745340580137078677510),(239,2287666511357753499684),(240,95668787273862),(241,100067437764742),(243,13208364208263675584549),(244,626472922188786644348389629972),(246,14430150749),(251,4169459615997775708196),(252,3579091739246187642912),(254,11806154924345126027285),(265,307041168527758110209454997532),(268,74357129229057803783684231),(269,4058738588918745473062),(271,103915929854108),(272,11363649245956354228265),(273,9445872513349582594261),(274,247724370536169480),(275,102266259734690),(278,13209201877794769248297),(284,71335183677961894102442152),(286,1153060604975915181),(289,70126147164355531113824388),(290,77380587539285585618550941),(291,62128246087688),(292,1067474069577007261),(296,1337624618357661737),(297,196819158556719),(298,34156213174251582665654304),(300,436896998315450390),(301,9482765992151152500900),(302,67102135271651103980306574),(306,9335173998220837388328),(308,7010555477762455486575),(324,391858251249369095),(329,37783433377473434231472176),(337,262462330902642123870004674578),(344,3136315826187538694152),(346,486444288784637993),(347,55529028624425),(349,11363464595622852853780),(361,626473226191728011716364353693),(366,26297162157932335384018966),(367,7464233777429254097189286195888156),(369,104465886920854),(373,1589797059492610056),(378,1139542110049312935),(379,4868342873237371049883009456349204),(380,126035017979635242799349786),(382,275391486826823672731069969965262777278042013725900841),(384,16845856949),(386,1121518367436087446),(387,30528992813381748808515604),(388,32039854985043497655459884),(393,1711436585125765173),(400,11363433064927097757716),(403,1585320401255530525),(406,12101573072442370629639),(407,851279847053607069),(411,549501281107410992),(412,1135011022027194523),(424,1333156202632519688),(434,80273342496835),(439,887298196832829572),(440,896305396087570564),(441,950348591616016516),(442,124804368744580),(451,11953940565911115702276),(455,116561924366468),(456,125358017388676),(457,16510279861),(462,9334863241594775707668),(466,139102651064477),(467,13826056326),(468,14362927238),(469,210560637960240),(470,1337631218246123528),(474,1843350),(478,5192923327529889708908190853595304),(479,243207025671061508),(480,15053020595190753755202),(482,923326993851793540),(484,563012079989522480),(485,932334193106534532),(487,13826056335),(488,986377388634980484),(489,279807395833728110513388732462),(490,119860593524899),(493,34156249986663390040768556),(499,126034501605920164077404172),(502,77380587633869427754934492),(503,47834259382334),(506,1080994217999442092),(507,233653805088816),(508,1116972981668618372),(510,68727060865111),(511,180326282944580),(514,1477234008655208465),(515,227056735150159),(517,3468267142023198670868),(518,62128715915346),(521,62128715915349),(528,31058292593309239977005590380846243190641512693788),(533,123314603042287727034376258),(542,61147003104704680988997220255318540332),(582,7933050320630171631750),(585,122060220711062),(588,13614260143428863828028),(591,1441185969176182829),(592,3579091732649117876241),(593,1477242805352448068),(595,1441214009675595793),(596,508958439100571686),(597,210014909087799),(598,2695489),(617,270246217769156628),(663,1657386792661942313),(665,140754200436905),(681,9334863241594775707709),(682,197366028582950),(683,138003609215111),(686,9187527987483609169974),(691,14905478176593420918833),(692,77380587354613806740971602),(702,995351048825249833),(706,1531279404348096532),(711,881501563282706316697627066372),(712,1860091111990345815),(713,210014908981327),(714,4612109404625277739030),(723,13429788193594314358828),(724,13429734148748914294828),(725,125906363785349),(726,13429788191944442740780),(728,16643440668),(734,626466274536057191738836754582),(735,1135039063399170220),(736,633901471333153050184327233708),(747,16040706222),(750,114852565098909483380678705),(751,2150158270771006118239079124811820),(755,1711436585126035509),(756,59485102957263937815816155987395837993),(759,62129588330544),(760,53332152868905),(761,636377351706831180215142916232),(768,9335137994716411764893),(769,9335174021313266614324),(776,1878068121400131634),(802,11363464594523139973161),(804,138555311210682),(811,53337423429713957579675173856389152772),(812,1387155418165714973),(825,10134519862),(834,1751936540138848260),(835,3481897),(836,1769950938648330244),(837,1787965337157812228),(838,68915412960279398575407145),(839,1751958533056086060),(840,1823994134176776196),(841,3318039),(842,1842008532686258180),(843,959366236768223379),(844,15385147558008749203476),(845,188574432215095),(846,11400650838089163833364),(847,4169450593402741030960),(848,563003285574426694),(849,1914091971422199856),(851,3318025),(852,3350793),(855,3514641),(856,508967237542723601),(857,1769972931565568044),(859,3350805),(860,3186967),(862,1843383),(863,945856537599066259),(864,1153060608666992819),(865,3350807),(866,3186971),(867,3318043),(868,3350811),(869,3547421),(872,3318049),(874,1319612968828518444),(876,3350821),(877,30528513261094473547677716),(878,202864056565808),(881,3547433),(882,563012083076792400),(884,3547447),(885,124826092160020613624643610),(886,14352044320389790793794),(887,1783483730447679532),(888,14499618272979467206722),(889,1819512527466643500),(890,1842030525603495980),(891,32039670540121858879045636),(893,13023964316573926596628),(894,4612100396326377136148),(897,3547445),(898,122603130511442),(900,3137847),(903,123709353992388),(904,14942340130748496445506),(905,126035128804232467466305562),(906,196823789477989),(907,1391665617480417312),(913,3547457),(914,3318109),(918,9261292449083476476045),(919,1481734860644696132),(920,1499169),(922,129661795582611912733114394),(923,80273342496875),(924,14610298737421724516418),(925,756685010740740136),(926,1026900988382969956),(927,954843394345042004),(928,1134987379439861884),(929,1080944183911415920),(930,2271892347914856037619194541916176),(931,97019765291216014468710420),(933,626472923812519003781878947892),(934,999917327058518166),(936,9445746396615687274524),(938,68912756696692826124730388),(940,1855536379099578400),(942,3449189),(944,963850593599782998),(945,819735405523927094),(946,1008886589873487968),(948,1531279404482338836),(949,810728206269186100),(950,99517480640669),(952,657604719426961424),(957,3514721),(958,1031448572636463213),(961,15385071001765033975876),(962,9335065932723052249140),(963,3481957),(964,135252212621462),(966,2941225),(968,3449191),(969,3481959),(973,2271899778577775274351287710793772),(975,15385039458423552778281),(979,3481969),(980,1135012121605980316),(983,1153060607593504956),(984,138548934582325),(985,4612068857384486019092),(986,139103322153170),(987,309519165997544756919495245870),(988,1026920232789541001),(990,4611965271844411719712),(991,136354073264332),(994,202317723697199),(996,227056735207462),(997,887309742778802308),(1004,454915245249708054),(1005,136351724003460),(1009,981901280825409620),(1010,563012082606710825),(1015,37783433323425292444385340),(1019,9335137999111840972962),(1020,8892267488468502978696),(1025,37783433354955438108090450),(1031,67077793366103),(1035,237502900961340),(1037,62128917241888),(1039,462801633210464800051949072149589895847942),(1041,11342626961),(1042,9298244506566039773340),(1044,226506979524625),(1045,1153054010859307153),(1047,16577372324),(1049,210021687181425),(1051,9445818464107210014769),(1053,136901949841589),(1055,9445872508401713160405),(1056,169880855437394),(1058,1153060607123661005),(1060,1108003719927357575),(1065,125906229469331),(1071,68727060865094),(1077,1657393389933207569),(1083,1843415),(1087,382836208453361693),(1088,131953475838004),(1094,1531292599561445461),(1099,99517749076101),(1101,100617462030469),(1103,98966516506685),(1105,9445818456959444811983),(1106,391858251719172103),(1107,22951977047),(1108,7859263343234412232836),(1110,990909026882601092),(1112,136349240836228),(1114,7858875987482875756561),(1119,210563859497047),(1126,277331515939669825596911108140),(1132,1139547611097506004),(1137,262463237744567271133242507268),(1142,115461003124883),(1144,10537279623),(1146,117110270566547),(1150,188022797295698),(1151,860287046576881820),(1152,76473782579684614330622005),(1153,1107989974220185750),(1154,139100368961693),(1155,210015110283326),(1156,1540282755446382614),(1157,16711606453),(1158,114860497212369227316109380),(1159,210013029818430),(1160,3416421),(1161,3023205),(1162,3383639),(1163,495449840583925815),(1164,423386198292217864),(1165,3383607),(1166,3416445),(1167,14056855885013754445856),(1168,4612172460519766794272),(1169,77380144848956864553672879),(1170,210014909112382),(1171,16980336853),(1172,2287666511357552099350),(1173,14429905056),(1174,136348636864561),(1175,1013432525396541492),(1176,2150158273491089234892741214019623),(1177,16846127317),(1178,1153060608667254997),(1179,139100368904339),(1180,3383679),(1181,3137917),(1182,116558367064148),(1183,139102516584605),(1184,981885336094474395),(1185,10921193150042557693988),(1186,1139547611097506012),(1187,15100723336),(1188,139104932864213),(1189,4612194985664729186352),(1190,423371354012958752),(1191,37781219506949421613187094),(1192,12950091770787864870978),(1193,1153060607123431581),(1194,3137889),(1195,4501514514075646296096),(1196,732915817959602118987337768996),(1197,37783433282875301464260644),(1198,633901771350633801399048749124),(1199,76473745681695617137934504),(1200,107606942186586264648056868),(1201,3416405),(1202,8855446061758513061942),(1203,139104798285981),(1204,29319919527919614859722784),(1205,2892097),(1206,1445708813008764960),(1207,8117490718327281238161),(1208,169878707732528),(1209,3449173),(1210,135255031472338),(1211,14765711573),(1212,309518561091926601535249137708),(1213,210014908956727),(1214,1441185968370745361),(1215,209464347869254),(1216,243207025469734916),(1217,2629943),(1218,855770251199168654),(1219,16577429685),(1220,93702007797182400056147986),(1221,18740379571081232657989668),(1222,210014103650355),(1223,3137905),(1224,29319919527919615060738068),(1225,454911396824793108),(1226,262470492037476332793191841836),(1227,17181909207),(1228,17181909175),(1229,12617949331),(1230,14899929286),(1231,104465886945415),(1232,824251100920053800),(1233,1153060607526084765),(1234,10537320584),(1235,139102516822173),(1236,25636487227),(1237,105015844151461),(1238,3416373),(1239,9445872508950931939516),(1240,9445872508949925167261),(1241,4612068869479382556701),(1242,25692699239112873404039188),(1243,1153045214429700129),(1244,42041886283444079206083387465471959060),(1245,10738499638),(1246,30528992889958886600376340),(1247,29319845709414273399390228),(1248,123709488275639),(1249,115456917202138919411925036),(1250,2213848007116409045024),(1251,3514709),(1252,1108003719122149526),(1253,139104932995241),(1254,123705595445384),(1255,123709488152726),(1256,3383655),(1257,2941285),(1258,210013231210558),(1259,116010759012502),(1260,9445872500154973159629),(1261,15384967400829514850324),(1262,42041886283444079206398640540912902185),(1263,4169459609949992108080),(1264,9076766473647530705046),(1265,981897982155915292),(1266,18777495598733614479036194473019252742),(1267,563012079989424160),(1268,14094852755069543628822),(1269,10134519894),(1270,968374537145335958),(1271,8855446023275605844009),(1272,139100503318685),(1273,1477219165248200709),(1274,3121509),(1275,1711436584387518493),(1276,208915598639164),(1277,4612100382582146220070),(1278,170427993702438),(1279,226503556562976),(1280,270246217567748128),(1281,3121473),(1282,563000535117430816),(1285,1108007568553951367),(1286,2287612460464636952584),(1288,1008928926440472731),(1289,226503556562992),(1290,3578916077419572281373),(1291,1387154318989631508),(1292,3449175),(1293,1724930340168572998),(1294,1724930340168548422),(1295,3449161),(1296,3579091732649654616072),(1297,3579082725450534092808),(1298,3579091732649788833800),(1299,4501428926438655279142),(1301,3726656681889508229128),(1302,76171182117838041390874820),(1303,8744801622820511883400),(1304,1139514621721690274),(1305,3449129),(1306,3615953696699328020502),(1307,1657386792527724585),(1308,210564866080828),(1309,37783433305411993916112928),(1310,37783433305410893599178784),(1311,1387141674270367780),(1312,1603349094557589540),(1313,12282405028),(1314,1540284404713799750),(1316,139102919516317),(1318,13209264933137824538662),(1319,1396149973036736550),(1320,1139514621251829917),(1321,233650919079944),(1322,13134536681430517702697),(1323,4501442454832206561312),(1324,8191174119527472611470),(1326,74356280534697629862477956),(1327,3514711),(1329,10920927384338698674214),(1330,62128917241938),(1331,1270046982634954773),(1332,170427993727014),(1333,1843336),(1334,12544222866021097578525),(1335,170978219360304),(1336,37782916796576829731733536),(1337,1121518367436087431),(1338,194067963543584),(1339,3579091739246321958944),(1340,1531274456545656883),(1341,1387177408264028180),(1342,1540282755446382662),(1343,563017030140674077),(1344,2287666510258040504352),(1345,2287666510258040471572),(1346,4612235516959716245536),(1347,4612235516959112167456),(1348,1333127614860410888),(1350,1711436586065731629),(1351,14020088513050473570349),(1352,3514697),(1354,563012080325025845),(1355,135254628819094),(1356,1121496924475981986),(1357,1531279404817883156),(1358,1531279404817883218),(1359,1441214007326769193),(1360,114860497212360430753120276),(1361,170981440921638),(1362,549700692219197857197966205078),(1363,14647106653327127003140),(1364,1026919676791791668),(1365,1026920776303419446),(1366,14020088513049064480837),(1367,3579082725450534387744),(1368,103366375415972),(1370,3579082725450399875080),(1371,562996686222671901),(1372,262463237744544753136515039236),(1373,15385134050509878386741),(1374,37783433282889047305846804),(1375,114861087508179586625601596),(1376,563012082002665504),(1377,15385147558010427047996),(1378,227061969928286),(1379,34156139337732942207516704),(1380,34155881083315910609518624),(1381,10921224648302719737864),(1383,29319587432472643843104788),(1385,10920981453922841731110),(1386,12148162733),(1387,3481929),(1389,8117414157133615865989),(1390,1878051627853185044),(1391,815247201072857245),(1392,210013029646387),(1393,12544222866021097775172),(1394,26297162157928486757777430),(1396,3579082729299630407712),(1398,6715317457704702353462),(1399,14295908445),(1400,8560320698775009263749),(1401,563000534983172128),(1402,1711436586065690677),(1403,10920927384338228887560),(1404,1108003719927218271),(1405,990895282853224595),(1406,1711436584052031539),(1407,29319919505397767626555414),(1408,72845455256526777146785932),(1409,125908847075461),(1410,963862685744357416),(1411,12138412493203059294216),(1412,945853788819996819),(1413,1387176309222187028),(1414,3579082725449997352992),(1415,1107986125592780823),(1416,12282232968),(1417,7674566190327676371077),(1418,7674732831760427630725),(1421,76473745654672370307825840),(1422,990912327162527901),(1423,10067517576),(1424,1228833),(1425,14020088513050473963612),(1426,122060220833975),(1427,936835043887792261),(1428,1121528813736091831),(1429,1441184868859117585),(1430,563012083076808752),(1431,136901949841586),(1432,210015110283319),(1433,1720443783642538039),(1434,2287643989510319243286),(1435,163282174902280),(1436,14765695045),(1437,3468379745758382317590),(1438,140754200436965),(1440,1080946932690485360),(1441,14430150852),(1442,4612194984565083340848),(1443,175932665479228),(1445,210013029621815),(1446,4612235505416387600413),(1447,1153058409173917865),(1448,1860047125082587158),(1449,7785350250207089180806),(1451,210014909112414),(1453,3137893),(1454,122060220784775),(1455,1607853794636169276),(1456,1108009218089869510),(1458,9445818456959444705440),(1459,92919269867653),(1460,196819158753318),(1461,197368176328726),(1462,1107994922022486151),(1463,3984951637364395507720),(1464,8117414164280978440349),(1465,4095582550115855319084),(1466,227055460081702),(1469,563012082606669862),(1470,7047444454062500708488),(1471,2535581006945081567480293695553577),(1473,11208491143),(1474,1108001519562055830),(1475,99517749002373),(1477,1612350795582726191),(1479,1153045213624926303),(1480,1153045210403168337),(1481,1153045214095081632),(1482,118209782243382),(1483,9445818456958974943392),(1484,107602515472476604881190948),(1485,103366240837765),(1487,9445872513900143747260),(1488,131955623321684),(1489,131955757547591),(1490,563003285574426679),(1492,15235195044),(1493,3210102798083458121750),(1494,8191210148874247389329),(1495,1711436586065502237),(1496,1135011021691650204),(1497,125906229543045),(1498,1107986125795221654),(1499,495447640218402848),(1500,76473819180408546650243222),(1501,508954589870039048),(1502,196819964174374),(1503,100615380787239),(1504,202317723697200),(1505,131951059410985),(1506,141302345474184),(1507,999899734335553686),(1508,855784546394038422),(1509,1013431975909367965),(1510,8117414159882596360325),(1511,196819360079910),(1512,1139540462862303355),(1513,508954592151912470),(1514,9298239956233342033961),(1516,495449841389256742),(1518,12544348966810663952413),(1519,117112082342021),(1520,135803981529221),(1521,1499296),(1522,1135007172124975158),(1523,4612122900580283072550),(1525,1135032458745126981),(1527,1121500773102297238),(1528,140754200363191),(1529,16712007895),(1530,1477242806694608904),(1531,126037453485803870320500804),(1532,77380587620358628872519861),(1533,12617998517),(1534,1612349146516611113),(1535,197366028607526),(1536,1441214007192395808),(1538,1878069770868924493),(1539,118209446625427),(1540,118209647952019),(1541,118209647976595),(1543,307042076661112988414421516332),(1544,4612122919274463871008),(1545,436899197338763296),(1546,1396163717401862163),(1547,1531277205727518788),(1549,1585320401255964704),(1550,1612342547366469673),(1551,15100878983),(1552,136354408882380),(1553,1135039063399170237),(1554,196820165500998),(1555,238048294338592),(1556,1396183508611162150),(1557,118210789040294),(1558,136905372795105),(1559,1711436585461653564),(1560,68917073743762315646640285),(1561,208915598639163),(1562,136353871487108),(1563,1720550987703746607),(1564,108210962374533060286029861),(1565,210013029539887),(1566,307042983687519092713074475052),(1567,307042983687519092713074475057),(1568,1121528813937500375),(1570,13209264911147591983142),(1571,14020966716625668907040),(1572,136903627292819),(1573,196819158228999),(1574,13209454077727453339680),(1575,195720318328900),(1576,9445872497403912167588),(1577,25636462686),(1578,7748142940296344128765738736795692),(1579,136905372737705),(1580,196819359555591),(1582,623994625845600194305648066696),(1583,175930249535520),(1584,108312969494662),(1585,1333088032240345093),(1586,1026940575633997924),(1587,14094897793815267631136),(1589,9076766462650871070886),(1590,118207567093831),(1591,195720251220036),(1592,210014103388219),(1593,9335137996365948010660),(1594,8892262985418631422092),(1595,1819512527466668073),(1596,981902380337037398),(1597,549490835746947104),(1598,210015110439006),(1599,1139547059999326365),(1600,1117010918779699332),(1604,13208868674100882423846),(1605,125358621474948),(1606,15302566035),(1607,508960090045956158),(1609,4612122919274463854624),(1610,1026940575633998021),(1611,1026940576103809230),(1612,2941239),(1613,1616826354777866278),(1614,14942340134597927993410),(1615,14610298741271156064322),(1617,170981440864318),(1618,229255355867204),(1619,1441214007326769197),(1620,3726557585103036686344),(1621,12987070831177568526368),(1622,1585335794821480477),(1623,9297978721614351212598),(1624,8301845555876599570484),(1625,309517049676330112222436499502),(1626,209460992016416),(1627,1589797059492626440),(1628,1441220607819104301),(1629,29319919527918515347783700),(1630,4612235510914549547037),(1631,14056927951404959309865),(1632,4501501003276764282912),(1633,210015110414430),(1634,8117490733720645378193),(1635,8892267488468502978700),(1636,815249400767201437),(1637,1135044011805769952),(1638,194072191680574),(1639,1603350193599430733),(1640,810730955048255540),(1642,136355080077353),(1644,170427993702447),(1645,196819158704207),(1646,180333262274628),(1647,7674638256168252850309),(1648,4612140932572992127036),(1649,1139547060267884750),(1650,1585320401456857105),(1651,139104933036257),(1652,92369111253032),(1653,9335178533710866424028),(1654,139104932864183),(1655,139103322153156),(1656,9445872513900143747292),(1657,508958440778514494),(1658,1026920232789541024),(1660,123314344747336099095494722),(1661,1843223),(1662,3579091736498750619656),(1663,135252212596871),(1664,29319919527919614859411478),(1665,3579091739247999860768),(1666,1108007568553951415),(1667,4612122919272450531357),(1668,37782510954696409440813088),(1669,10738606213),(1670,227055460081746),(1671,139104933036273),(1672,1603336997244936233),(1673,138553565978748),(1674,9076766473647060861062),(1675,1108003719927218310),(1678,1187975),(1679,196820165476431),(1680,210014304976958),(1681,34156213124709237045723168),(1682,10067517573),(1683,66796730625444760787353622),(1684,1049447026616762533),(1685,1310855),(1686,1761440),(1687,1026920232789540996),(1688,120960977641668),(1689,136901480038575),(1690,454915245585653845),(1691,68725987008597),(1692,1139547611433148645),(1693,87970997739653),(1694,1108003720128938134),(1697,188022797295638),(1698,9076653868811560534184),(1700,307042983687519092713074475045),(1701,4058725100662469214230),(1702,262470492037476332793527459884),(1704,1724940787072729168),(1705,549501284194697296),(1706,9445854490153905987752),(1707,454910297111822356),(1709,197370525368382),(1711,508954592353239062),(1712,562997787882020919),(1713,57128128270896396512624776),(1714,195720318328868),(1715,4612122917624860639254),(1716,72544293960510362747142301),(1717,1387141674270367764),(1718,135254830145746),(1720,202864056467488),(1721,11342708869),(1723,108314513285254),(1726,1544788004340949014),(1727,14765695123),(1729,140752589668572),(1731,4612181467719021535264),(1732,136904567087273),(1733,1153045214564941981),(1734,1013431976714698897),(1735,3210116319878328795156),(1736,34156213174253781957345348),(1737,4058720597062372016160),(1738,138548599619708),(1739,15385147560759206117436),(1740,170427993702422),(1741,1108007568822427783),(1742,196820165501015),(1743,16644227100),(1744,1441205211233746973),(1745,170427993726998),(1746,1387155418031472669),(1747,3579082718850914066440),(1748,549711270947254737214635131022),(1749,14429716616),(1750,197370726719589),(1751,633901773527669423098173849757),(1752,9335178530960543547549),(1753,1950091627557437460),(1754,15100780680),(1755,1400686560898859058),(1756,9445872506202152935620),(1758,140752589668560),(1759,202317723713553),(1760,9076798001593970180230),(1761,15101288661),(1762,1761416),(1763,1333157302144147464),(1764,1108007568822427798),(1765,1107986124788383891),(1766,16712007863),(1768,122060220211335),(1769,1477224662940442631),(1770,15100780694),(1771,126035018141776923609833493),(1772,1139547611433148648),(1773,13826056359),(1774,9076766462650870980758),(1775,1139534415078768836),(1776,13221675141),(1777,136905708413097),(1778,136905372393641),(1779,136905708413157),(1780,136905372770487),(1781,762645420148287538240942415892),(1782,1384593),(1783,196823789453382),(1784,122060220711095),(1788,1603336999258464292),(1789,2150158270771006118239627001348102),(1790,136901480038463),(1792,136904768397476),(1793,139104932864215),(1794,139103322169557),(1795,68726859505751),(1796,14161453220),(1799,1182076985717155296462739506147717784069619718),(1800,12544348973408069525524),(1801,67073900716079),(1802,7870515798429769397531877688434732),(1803,1657386792662081584),(1804,193520556802065),(1805,92919471194247),(1806,810727104273874977),(1807,128106796458149),(1809,196819964149847),(1811,196819964174423),(1812,188022327492630),(1813,15385147574503101579341),(1814,14315123789751604518916),(1815,14429716627),(1816,131951059804241),(1817,940942028867029695485570416676),(1818,123155436830816),(1819,563003283426680870),(1820,495449840919633942),(1821,215421516141055859897210675204),(1822,9335178530961348853917),(1823,77380144799411770892746909),(1824,61147003104704680988997221355635703874),(1825,1711436586065559597),(1826,210014103625815),(1827,262472003526792244406432153644),(1828,209461126332464),(1829,1013429776952729733),(1830,1585320401457225760),(1831,1139547611097530583),(1832,139104932995287),(1833,9482747966750479745108),(1834,1139547611097129129),(1835,12876304794493026664514),(1836,792726454291169425),(1837,1134986279256858705),(1839,72846488539933675269521582),(1841,1319590975911280644),(1842,435612606965043339685143058709363996901382),(1843,92919269867665),(1846,1720435537305329726),(1847,1008926177124515936),(1848,262470492037476332790507159556),(1850,122113314174699270299787296),(1851,1477234009930588228),(1852,196819963764774),(1853,11363649242107862130708),(1855,562997787881807901),(1856,122060220399751),(1857,2150173130585465956269840052797468),(1859,12986944723789992796192),(1860,139104932995255),(1861,222108462866476),(1862,1310743),(1863,117110606307488),(1864,1396149973036736553),(1865,2150158273491163044391432973639684),(1866,210015110438974),(1867,196820165247014),(1868,14094924823110485590078),(1869,9150670551779823460556),(1870,1013409981783261212),(1871,1720571877820776510),(1872,196825936961637),(1873,454914145738465321),(1874,180325746081860),(1875,563012080257916981),(1876,1062977070778040357),(1877,3136189716049103593478),(1878,15385134050510213890067),(1879,12617996332616565317651),(1880,462799306899207946952516221462738133770261),(1881,62128245579784),(1882,86321730297992),(1883,1026921332502495364),(1884,837766848812695697),(1886,14094924823110485729342),(1888,12282282047),(1889,130869725246509817381969958),(1890,10773132750418941878293),(1891,202317723607088),(1892,15385147574503235821645),(1893,1842030525804879918),(1894,227055460081726),(1895,176477925204030),(1896,262463237560108839246212947972),(1898,1603336998385786921),(1899,15976740392965643886630),(1901,9076766473645383286951),(1902,74357129229042957759561878),(1905,3984951637365066612804),(1906,11342708881),(1907,120960574365829),(1908,13208692997978602389567),(1909,479138177930515798609600180125229056884768),(1910,196820836663334),(1911,1720571877820973094),(1913,1860038328989442089),(1914,119989097627488584571437060),(1915,792375319181330021054232731685),(1916,1531274456545263621),(1917,1441205211233591313),(1918,15976758422209103831069),(1919,119989023840511190087385094),(1921,1657386791655301168),(1923,1711436586065633325),(1927,1711436585125773371),(1928,13577884562641187070032),(1929,56494339979131811446129343967487238150),(1930,208915598762037),(1931,11363649242107258052628),(1935,210023566155870),(1936,14094924861596077269086),(1938,262471398990104467994314973190),(1939,1333091880732368901),(1940,1387137825308483604),(1941,10920963408737201324040),(1942,319785261900906500),(1944,119688268305299409180672066),(1946,1216014784571498502),(1947,1711436585126035507),(1948,1139532208941039644),(1949,1531274456545771597),(1950,1477228511097069575),(1951,1612349144436236329),(1953,1134995076021256316),(1954,89467521238471766490513416),(1955,981897982156111924),(1956,195720251220053),(1957,981897982156128310),(1958,1026921332502495392),(1959,1482915),(1962,67103426489689768914469006),(1963,1819512527668027438),(1964,756690507694317608),(1965,1589832798251384880),(1966,1540278906819895303),(1967,195719848296484),(1969,10805313564),(1970,10804756496),(1971,1286294),(1972,1499293),(1973,92369781587996),(1974,6494042131851214160008),(1976,76472675441733133845897361),(1977,1031427681043259561),(1978,105015642783906),(1980,549499634457231398),(1981,1387164214124494893),(1982,3984951637365402255380),(1983,32039855016569794759639046),(1984,1477231810236170308),(1985,1720442135448633391),(1986,999920074294010003),(1987,1878056575655624781),(1988,210013365452862),(1990,11363685274753373192237),(1991,1000371018179327175831755505717),(1993,8560108998253152895110),(1994,436896998315434013),(1997,945814603091547716935980892204),(1998,762659319474213650280250245124),(2000,227057339318327),(2001,2150170652891482066175843270770732),(2002,135252212621474),(2003,16644235396),(2004,1117016417277452433),(2008,1117016417613070540),(2011,33551012250549086975377461),(2012,9445818456959310471328),(2013,4612122918174616682551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695783 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e8409982df08e5 0x1e3c4e88f7f12c6 0x2f4c2b9850501ba 0xe6c4528cf30b8a) (w 0x17bc2a385f10396 0x27bc13e82f7038a 0x4fc228864b1372 0x264a099c1e9068a)) (q (w 0x33ec16e42df8396 0xd1422881cb0736 0x4ce0f4813305ef 0x258c46c858510b5) (w 0x23f4206875710c2 0x7a622884650a02 0x996099884f04ca 0x6aa0f4c13303d1))) (q (q (w 0x1ba411a8c151cc6 0xac43a980231efa 0xdf42c28d570a8a 0x6ae22888a50736) (w 0x21842e28cfb0141 0x6ac42d88d90143 0x9941a281e910b2 0x30c159813310a2)) (q (w 0x72099c45108ca 0x191c3fb41ab90ea 0x7a652886630cce 0x1d52132c88b0071) (w 0x1d5601c85870b16 0x1d3c3c38c6f0071 0x1fde228837d0b0a 0x223a4c9c8e10071)))) (q (q (q (w 0x15e43aa49b991b2 0x299446b475588a2 0x222c72a8ced11d6 0x314a503c4510072) (w 0x235c55d85010f9a 0xe42c6858b10ea 0x4cc503ca0708a2 0x282433b86369413)) (q (w 0x2d3a504c1330eaa 0x264a12dc1b704b6 0x28243aa825b0fee 0x1a1c11641338266) (w 0x14347d8425b93a2 0x23bc01f839c8eab 0x3e4409439d8266 0x2374099839d13e2))) (q (q (w 0x15a23fbc1331122 0x3bc0be8bc71462 0x1d2448a88fd09f2 0xe7442384510b0a) (w 0x4cc3fb86791122 0xb1c0dd8bb88ad3 0x2f224c9c2a5173e 0x10fc2ea85ff1356)) (q (w 0x13641c787bf0ac6 0x2ee430a8cf109d2 0x28c41958331176a 0x16bc2d587db1326) (w 0x119433c856911ce 0x4cc448839d108e 0x2eb455245698fee 0x10bc72349939eea))))) (q (q (q (q (w 0x15a420988f69357 0x28c416444138266 0x13e4077817d178e 0x224415287f70826) (w 0x104e099839d108e 0x96407c80db1b3d 0x3e6209813311ba 0x15a63a98ed70e91)) (q (w 0x218a16fc2df0825 0x23bc16f87f7807e 0x12e47bf42df8266 0x15a406e846f08da) (w 0x72c45283ef05ba 0x180443188130736 0x114416f88e70132 0x104c1a2839d11de))) (q (q (w 0x26609988f701f2 0xf0207ccc990ae1 0x1d3c34a8ad70946 0x3dfc158846f00ce) (w 0x114406e80df0902 0x10340e5850505ba 0x22bc47784510736 0x9f40e28413068a)) (q (w 0xeda04cc1330132 0x1fda158c3b113ca 0x26609988ef0132 0x2652099c74706b9) (w 0xe4c06142dd8c82 0x257457642df8c52 0x11444448aab1d46 0x236433a85f1073b)))) (q (q (q (w 0xdf4707441388ca 0x2174427885b01be 0xacc09f80b50826 0x104e23288d90a02) (w 0x213a1cec2590739 0x2364209839d04b2 0x25921cec4650cea 0x103443044138be2)) (q (w 0x1144280839d0826 0x22941f78f24873b 0x277446a88091d46 0x4fc228846511b2) (w 0xd82209c34511ae 0x72c4c5412f825e 0x2414164819b052e 0x236c13e83450666))) (q (q (w 0xe6c0e58e968947 0x2024097871913a2 0x104c46d827d0946 0xe7442c8887068a) (w 0xb7e04c80c305be 0x21ec02c808711ed 0x3402043c8630132 0x5bc2608ae91e5a)) (q (w 0x27c440980d10196 0x140404c845105a2 0xe742f88890873b 0xb7c46e8863010e) (w 0xb7e2288d02810f 0x7d2195c32b17f5 0x30c4628439d875a 0x29aa1d6c4ed0666)))))) (q (q (q (q (q (w 0x104e67386190f72 0x3a8a0dcc0630371 0x21a251c3ef1e4a 0xac2209c0c30826) (w 0x72c5d546019efe 0x114440f8b3a8e8f 0x26ea3dcc2d1000a 0xbdc05047f782fa)) (q (w 0x18645d987f7068a 0x11942098ce711b2 0x286061808708a2 0x202a061c0d30ffd) (w 0x1e3c6ce42f781a6 0x1641be88f70f3e 0x28443d88630aa6 0x24e47c4855080b3))) (q (q (w 0x104e37086df1222 0x166050805911cd 0x35a40a7872d1c79 0xeb433c833309da) (w 0xeb602c808702f2 0x128a09bc13714b1 0x3d3444883450372 0x22bc477845102fa)) (q (w 0xdf4431881300b2 0x239c04c83ad010e 0x1d545b240598142 0x1d520dcc4e919c6) (w 0x6e42a0853b088a 0x1d5429e41b982fa 0x1e4c62243ad82f2 0x128e3af875b0dd2)))) (q (q (q (w 0x1cb605081b9010d 0x2d442b980451301 0xd143d087f793a2 0x10942cb869f0a5e) (w 0x13e410a853d077a 0xe6c2e284ed048a 0x3542c18813081a 0x21ec2a980d3019a)) (q (w 0x164423809908a2 0x1cb447b827d02fa 0xef6050808710c6 0x2241d684410f7d) (w 0x199c0a781bd0b72 0xccc4d1821518a2 0x22642384ed048a 0xb245188705178d))) (q (q (w 0x91642382a501de 0x18021d6c6411e25 0xeb433785050902 0x258c50f8f5d0f72) (w 0x1c6c38e89151272 0x22441a2812f0e32 0x204c0658245848a 0x9f41de81c50112)) (q (w 0x11440be872d11ee 0x22bc47780870132 0x22602c80a110c6 0x16f40b2826305a5) (w 0xd6c17e833d0c36 0x3bc3fb87190f42 0x211c457864b1122 0xe6c431827d0a8e))))) (q (q (q (q (w 0x229432b835a84c7 0x13e42828263068a 0x7142c185c5081a 0x22bc47784510aa6) (w 0x23dc431827d00b2 0x35406680890cf2 0x34c409818309da 0x28404c887b010e)) (q (w 0xeec320842080b3 0x258c49c8a910cde 0x3c9c37086df0dce 0x2cec71d80290042) (w 0x3c9a014c1c508a2 0x12047bf8021166e 0x22943a380b51c76 0xd140e280290a0a))) (q (q (w 0x192c09489f11122 0x23bc28d809908a2 0x23dc431827d115e 0x28404380890cf2) (w 0x2492014c0590566 0x71412242639dda 0x22bc477845102fa 0x19e447b886304fa)) (q (w 0x32c02c80870112 0x26405080291026 0x17446518cd88053 0x2fc41324059868a) (w 0x10d46a88c52810f 0x162446b88eb0a02 0xa2044c0390b0e 0x3ce41f640a1940e)))) (q (q (q (w 0x15e430980d30072 0x315c31b8ce70e96 0x264050851b0cee 0x19d404440998052) (w 0xb7a043c029010e 0x72044c16f0982 0x2262808089101a 0x224050c8d70039)) (q (w 0x2261598dd912ce 0x114464788eb0039 0x22404383450566 0xacc05080290132) (w 0x3b8a043c0290132 0x238421a839b06fa 0x161c2c588d711d6 0x21c2bc857b0072))) (q (q (w 0x32943c740878052 0x16244708e2706fa 0x21c33b8b4f0072 0x1bd2043c0290132) (w 0xa2044c27904e6 0xa604388ef007e 0x14ea01fc3551615 0xb9a043c4d90a1a)) (q (w 0x334204cc6150c42 0x36c6d140a181da 0x99622f8b08848b 0xb4e29d8845125d) (w 0xb7e26e84ef0115 0xba217ecf5b0a55 0xd820cbc197032a 0xeb6745835d0ace))))))) (q (q (q (q (q (q (w 0x57a1dec09502c9 0x104405743ed9282 0x1efa210c09502ca 0x89a29ec4dd09de) (w 0x12bc38b425f84be 0x159e21785e28aa7 0x3a2a2c1cf350145 0xc6c37945bd84f2)) (q (w 0x16f41b14601861e 0x166c2b345bd86ba 0xe422b3ce450782 0x83c7ab465787d2) (w 0xafa107c3ad0b7a 0x11043f143ad8536 0xb1411583628b7b 0x10d451b466f862a))) (q (q (w 0xc5413c84d28d3f 0x5c00d836e8e0b 0x1c5e1c6838907aa 0x325400d837308f5) (w 0x1cb61ea80170022 0x27a20fec1fd03e9 0xd146d18d7d0e12 0x117438b47098a02)) (q (w 0x1c8c37181fc8e8f 0x1a1435a80d883fb 0x1ad60108685827e 0x3dc23a5c4591d5d) (w 0x183c15e47b982ee 0xefc22c84848fef 0x107c29c481f8d0a 0xe34725872d1626)))) (q (q (q (w 0x117423e838b006a 0xa043ee472d88ee 0x1af446e494184fa 0x2a604880a892bb) (w 0xf541b9836f1bbd 0x111400b80110036 0x13942a0818d124e 0x25960be83d58cf2)) (q (w 0x8824c5cb390f3d 0xa64110497192e2 0x27966aa863693bb 0x27a6227860b1731) (w 0x10840af8a1102c9 0x8ec2ff44218126 0xc5c3ff45b58b6a 0x8843078a44940f))) (q (q (w 0x1e2c3c08703122a 0x70c06d87d89413 0x2bda172c2e505ce 0x3e23c6cbcf0f1a) (w 0x3e657282d90c16 0x154216cc1cb179d 0x2f3a507c1a50702 0x24544e88489161e)) (q (w 0x183c7144a118736 0x291e147820a9453 0x23610a82870119 0x14b2525c6011ce9) (w 0xd82262c42d098a 0x292c1a1826d84da 0x1cc036876a9497 0x9b61a3826c94b7))))) (q (q (q (q (w 0x1a12530c287044d 0x181c206474b8e96 0x395c26a440d901e 0x29960368108901f) (w 0x24e448a81910a55 0x236049808c8323 0xd8a545c4270a55 0xc6e18d8a9184ea)) (q (w 0x3912549c2870841 0x9c3424aa58b8a 0x65472c87709567 0x6400780150326) (w 0x2aee06e8ef48ee3 0x3c42566c5891c4d 0x2602568c5870b12 0x3c9c1df4ad988b2))) (q (q (w 0xec41ee8c3c95cb 0x24e475e4ae7989e 0x1a12575c5c513a2 0x156c1664b0b816a) (w 0xd1418b8a76961f 0x216458287fb02de 0xc5c0b78a8094ef 0x2c5e2f8884c9627)) (q (w 0x17c44314b1990e2 0x2ce631b8b3791ba 0x2c1459fc40d10c1 0x2b4a5a4c47f10b2) (w 0x17c44f788d504a2 0x17c443849ef8396 0x2cdc33a8b4913de 0x19c56c49ef9672)))) (q (q (q (w 0x7d447e848918b2 0x24544e88ecd06a6 0x1e2c3c08a090dc6 0xd4e280839b0346) (w 0x1d7c2e78c3f184d 0x2ba45228123096a 0x5bc280840d0736 0xaf42a9847a896b)) (q (w 0x5bc25a860f089e 0x14040d1813f062e 0xa740e686848aa7 0x1e4c11082c5179e) (w 0x1d7c3ad89010e06 0x27a423d8a450c3a 0x165c2a9881309e6 0x283c6b2837706f6))) (q (q (w 0x68c1cd83530aa2 0x239c431887b0a8a 0x154e014864b11ba 0x19d41bb813d0c5d) (w 0x10341a9888f0aa2 0x22242a281a30a02 0x37344438867109e 0x27522a9c9ef0aa6)) (q (w 0x3a4a0c7c457031e 0x22c0d4837b07f6 0x165c2d9854f189e 0x29da3c5c54510ba) (w 0x24d423f84af09e6 0x3b343c0818f0f16 0x216c2a283450e12 0xa6423f8859160a)))))) (q (q (q (q (q (w 0x72c5ff82d88f17 0x1e2c2f888d51203 0x19d44938b19027e 0x1e2e2a985810afe) (w 0xfec0fc8457187d 0x1ffc7a5816f096a 0x12bc27984ef140e 0xddc1bd85971b72)) (q (w 0x14041a98d111aca 0x221c433884f0346 0x4fc325878b0aba 0x19d44cc89270bb2) (w 0xd4e2a985810afe 0x14ba25ac5010819 0x1e840fa8d11075e 0x1e3c4e886e31222))) (q (q (w 0x171413e8d9d0f2e 0x239c43188f70346 0xd4c4b2883f0cee 0xebc4a4887a875f) (w 0x2794431435386a6 0x284419e89fe875f 0x175441b455385ca 0x12bc29e865d03f2)) (q (w 0x5bc2a9861708f6 0xb2418589531026 0xb2c6308227054a 0x340058ad50656) (w 0x3144488eb7054a 0x211c47385810a02 0xd4c1d7839b11ba 0x23da0fcc35313ca)))) (q (q (q (w 0x23744a98813015a 0xcac4f283528657 0x154a0fcc35303f2 0x196c0b7847b0c2e) (w 0xb2440980370616 0x239c75b89f10596 0x14040628891054a 0xd4c33a88dd10c6)) (q (w 0x7e2195c1f90736 0x11da1d7c32b0d06 0x18d430b89870cb6 0x7e4195857f075e) (w 0x20fc0dc81f986a6 0x6e60fc894903f2 0xd6c336830b17a1 0x165c2ce87111d16))) (q (q (w 0x1794722842f0852 0x1c8c3d087d10a5e 0x36743cb89d10f26 0x218c47b827d0b8a) (w 0x19e445788ef11ce 0x7e427281b90cee 0x1a4175852a8373 0x7e60b8827b086e)) (q (w 0x44a175c345109d 0x1cc5a0432b9eca 0x5ec68e8113021a 0x2b9a1d7c7f106a7) (w 0x19c41f78b7306f6 0x10341cd8b4b121e 0x14f676687810e52 0x2b9c1bd83811d25))))) (q (q (q (q (w 0x1f3c3c88e270b9e 0x1ca43c08f7b0a7a 0x63c2068ecd0df2 0xa6428083450e12) (w 0x2b420c7c5450736 0x26f21bdc8eb086a 0x68c1be83070c1e 0x154e48e8f148a7b)) (q (w 0x19c22c0c45b0921 0xb8c3a6833d09f2 0x1e2e2c689248bab 0x17543c5833d1bb9) (w 0x23ac1bd87a11272 0x16246768e5111ae 0x37723c5c0f70c56 0x2f6241bc0f70c56))) (q (q (w 0xcf40e185890b16 0x356c2b74927906e 0x249c27c8493072a 0x3dc2c585890b1a) (w 0x15be41b833d0386 0x21d42ea85530f99 0x23cc2b782e9054a 0x3dc31585890f16)) (q (w 0x11b22a9c88b11de 0x1e9c720456f942e 0x154e2a988ca8f17 0x20de26383251475) (w 0x1a12493c59715e9 0x1a2c39c8f310976 0x19ec47c44bb827e 0x1774336493591be)))) (q (q (q (w 0x1be438189390f8e 0x18ec14c82bf09a6 0x3c4288830489a7 0x254e48e86548bbb) (w 0x15b40cd85430abd 0x27a6343879303de 0xe9a4f7c3e10b51 0x43a504c4970a2e)) (q (w 0x7ec6e64a0f81de 0x1c439f82ad05d2 0x18a40778a0f00ee 0x7bc76882bc941f) (w 0xd2c0e88f789423 0x2b4626c8d8294ef 0x2b4e436802910dd 0x313a56cc911189d))) (q (q (w 0xa44164ae786fa 0xa43f14ae99062 0x5c1d347e398f2 0x142c5684b19881e) (w 0x140c2e5867095a3 0xc741888e46966f 0x2d0634186669673 0x24443c881e70a9d)) (q (w 0x171459687cd0f9e 0x79e2cc854518fa 0x2fa596c3230c89 0x1d2c40f4b498c46) (w 0x6f45d48af08e97 0x50c17f833a903f 0x1864311849095e3 0xdc41b9849096ab)))))))) (q (q (q (q (q (q (q (w 0xd1431d829296b3 0x221401488828527 0x1bd43ce85ac96c7 0x12bc76687588b5b) (w 0x2dde33d89988eb3 0x3b325bcce891189 0x27da5c0cb75177e 0x1f9c402827b196a)) (q (w 0x4340b4817b02ea 0x2de443688550632 0x242c0778b771172 0x18f43db4b79941e) (w 0x3b7445b4b898c7e 0x2e6618c835a971b 0x17940ce84330b59 0x1b7c3d081ef0a5e))) (q (q (w 0xb8c0e187c90436 0x277c19e8341068e 0x2e32219c27d117a 0x2e8421984f90a02) (w 0x20b44628ced1172 0x2304485886d0c52 0x10ce507885516f2 0x192c5bc86811331)) (q (w 0xf22219c4330d7a 0x3bc219482d84fa 0xf0c1f48e5e8867 0x90e2ba8242941f) (w 0x2ba64a48e0315d1 0xa520adc57b02b5 0x85c1028f9300f2 0x8740ca8193002a)))) (q (q (q (w 0x9ac1408770832b 0x77e1a281de842f 0x3c00c8b950ec5 0x68c0ef421d802a) (w 0x15d42bd873d0e76 0x3c00c8ea70e86 0x77e18c8827002a 0x2fcc0ef8f4f1039)) (q (w 0x1a8c38541df843a 0x1cec748827d0b8a 0x5400780190af2 0x27447504295868a) (w 0x13e44f587a10926 0x15fc10b89df1c2e 0x1cf4421847f0b8a 0xa5400a800f0032))) (q (q (w 0x343c31a88351086 0x1dac1a286271c06 0x6400780151e9e 0x77e0ef884b043a) (w 0x85e7488c9905b1 0x63c76683191425 0x56c41a826b0a02 0xd1410b881918ae)) (q (w 0x65a0adc83d104e 0x643b186290ce6 0x56c0cbc015001e 0x3d3c3b581df1062) (w 0x211c00c800f002a 0x3a440e98e6482b7 0x1ba43818a69182a 0xa6432887c70e46))))) (q (q (q (q (w 0xc640cb83450c76 0x157c2cb85af1096 0x64c0ad88390aea 0x77c41888270332) (w 0x544238f4f0ed6 0x1cf20adc019001e 0x2ba42bc8835031e 0x77c418883d032a)) (q (w 0x65c753884b05a2 0x211c7a7876b104e 0x210c00c800f002a 0x1f54131418f82b6) (w 0x3a4438586e90f26 0xd140c7873b0396 0x3d3c3b585c5032e 0x210c00c800f002a))) (q (q (w 0x2f2a007c84702b6 0x1c5c1c84015888e 0x56e1ef8f808033 0x14e20c7c9510a11) (w 0x12bc32a4193888e 0x2824592419588fa 0x65e22d862b01ee 0x6561bb854b0329)) (q (w 0x66666d83990761 0xa6406680d50011 0x8760668efe83bf 0x385a14ac40f074d) (w 0x167c48646a39ae2 0x96c37f477186f2 0x139c23e425b8df2 0x20e61f5853a904f)))) (q (q (q (w 0x171431d84990bc9 0x135c29d483d8b32 0x211e27389769087 0x273a4a8c1031325) (w 0xdc424b49cf81e2 0x22c21b8c00f06e6 0x11fc4f583710c4e 0x27ae25b865286e3)) (q (w 0x1dc24a7c299129d 0x12fc29247718992 0x284e257847a9413 0x1cdc00e84790e7d) (w 0x31e41b783730566 0xf441e283cb06e2 0xdbc23c4ae9801e 0x19225bcc00f06e6))) (q (q (w 0x18a415286250602 0x2de43f1837306ea 0xf2c1e283d106e2 0x36c6af4301801e) (w 0x133473789e31baa 0x72c3f18741097e 0x2ba439d83010ec6 0xdc463c8b790e7e)) (q (w 0x3c1e883cb078a 0x3dfc39782b08c4b 0x141422880df01ba 0x18942068d5f0a0e) (w 0xc043b1839b0396 0x2ba439d8b790e7e 0xdc463c83650e6e 0x3c1e883c50796)))))) (q (q (q (q (q (w 0x1dac1b28ea68563 0x31e401487410562 0xf441e583c506e2 0xe439d4301801e) (w 0x31e439b80388c4b 0xf441e283cb06e2 0x16fc2b14649801e 0x8fc5b841bf837e)) (q (w 0xf2211fc2490ac6 0x8540f082e3067a 0x9f43f28c65037e 0x1d8c324873b0632) (w 0xdbc1ba85d90602 0xa43a082b10ed6 0xf141e5837118f2 0x92606d800f07a2))) (q (q (w 0x1d0439b87e50c49 0xf2c1b88c790052 0xc0600783d1078a 0x16fe23785e9057d) (w 0x12bc0cd877d0bcd 0x16fc06a823f1422 0xc6413e836302d2 0x24743c98bdd13c6)) (q (w 0x1c8c371870312c6 0x8a43af87570eb6 0x1cec0df839b1c52 0xdd42ec8a2d0af2) (w 0x11441b783650e6e 0xa43a082b10ed6 0xf141e5837118f2 0x6fe124800f07a2)))) (q (q (q (w 0x1dac0df83010e79 0x2de439f41bf8562 0x171471141bf837e 0x6fe0df88b0847f) (w 0x25e289817d012d 0x121a124c50b1415 0x25140dc42b18c0e 0x3a407987608603)) (q (w 0x1cc036876086eb 0x1c403b87608b7f 0x2fc70f84788bcf 0x2af2312c2cf0bd3) (w 0x1a7416186090c1e 0x247457e82208587 0x5c45954649935a 0x1cbe07883048d3b))) (q (q (w 0x2582111c223107d 0x18d23bec9631222 0x9f470b46258c4a 0x258601b847c907f) (w 0x10560588415014d 0x2a024f1c27d03dd 0x9f43514a0b8632 0x72c1cd80f89423)) (q (w 0xbc5e2896081f3 0x2a0613e8b98945b 0x2af627f842715fd 0x106620c841d0925) (w 0x2ba627884df0021 0x3e1257ec4e31f71 0xce40a74aff82ea 0xf641c343398296))))) (q (q (q (q (w 0xc7c0b58362870f 0x2dc633d8b3c9657 0x2e3621f867b0a6d 0x1dd25cac4df08ed) (w 0x19b25ccc77f1dfa 0x24e425d8b310812 0x1c6401380c9008a 0x282c5418929099e)) (q (w 0xa645008af306ba 0x133e18f83450c76 0x11dc23c853502d9 0x1c6448d8e9082db) (w 0x219410b88d2973b 0x2dc462b899711d2 0x252428d88f9126a 0x9f45ce835a842f))) (q (q (w 0x2e7e4a48d12973b 0x44c23b80311151 0x60c27388271a56 0x21943d88b9c9153) (w 0xd145cf88a9042e 0x224a10bc9491096 0x85e4a482170d7a 0xd141ad89e90e3d)) (q (w 0x308c69781cb0b8a 0x2fc0b688930616 0x186431489870c5a 0x24d413e867b0c2e) (w 0x146c10b887d13ca 0x18b64a48b9f10ca 0xdbc06085e90595 0x11e429a810d1a56)))) (q (q (q (w 0x14d423e40c188ee 0x2b541658d2b1a52 0x304311845f06e6 0x28b4704816c8183) (w 0x279431686350182 0x212c10b887d173e 0x3ac24b40c19292 0x85e2808c9282db)) (q (w 0xf2229ac3890e1d 0x135c7a3462d868a 0x24bc29f853b087e 0xb4c301470f95fa) (w 0xb4e0be867709ca 0x180e33d817d0e1d 0x14ec2a08445125d 0x21cc515886e8e1f))) (q (q (w 0x180c4368b71132e 0x10940be870f095e 0x213422587df00d2 0x28e4598444b98ae) (w 0x2dc434649e9913e 0x12bc2258b9310de 0x180c387884d10da 0x219a225c17d18ae)) (q (w 0x254c3d146038d7a 0xc4436a81ae8d1b 0x1954011823119b2 0x24740f981ef1e6e) (w 0x1eb43d186e90dc6 0x8c60e5827d146e 0x1a3c5c5860d19b1 0x7bc01181af0da6))))))) (q (q (q (q (q (q (w 0x1ba437189d103e6 0x72c13e87ad0f42 0x111c2208f468dab 0x23c02182da8e1f) (w 0x1abc052809f06aa 0x7bc36f86e71236 0x38a021c1af00fe 0xb5416d860d16d2)) (q (w 0xd542c1407f8396 0x246c4e886af00fe 0xc00086df0dce 0x1f7c034804303e6) (w 0x1aec35586d30e1e 0x1274359868f0d5a 0x14bc1ed85c70b92 0x21d443483110daa))) (q (q (w 0x10940e5827d0a8e 0x8c42cf85a10c5a 0x4a42a38875084a 0x13ac497400184fa) (w 0x219c000819f0a7e 0x18da000c1831332 0x12bc00040438af2 0x5a444f84f90a76)) (q (w 0xd144f3862d0952 0x10c42681cb04fa 0x15d443c899910ce 0x265c0608ad28003) (w 0xb4c569407f90fa 0x27e000808f90fa 0x2d7429f82950925 0xd1419b419f8a1e)))) (q (q (q (w 0x199c32f830b0c72 0x21f43c28f470b72 0x8c62078492835f 0x61c3ef80690449) (w 0x21e413e819f02d2 0x27c56881af01e2 0x21e4000887d04fa 0x219c021884d0aea)) (q (w 0x3b0c3ea40019332 0x9f474a84a916fe 0x21d4434844b10f2 0x21bc021884d0396) (w 0x219c1a2862f0c4e 0x189c04780011332 0x27f2000c0010c5e 0x10e2e281cb1cf2))) (q (q (w 0xbbc24583dd1c8d 0x3ae406d85eb0bca 0x2a34105811104d6 0x70c0e8818700f2) (w 0x8fc2b987df0c16 0x21a440e839b1b7e 0x24742e2863b10ea 0x1f443d38a190f9a)) (q (w 0x15e431a862710de 0x1f3c3c88043109a 0xd1474a87d50dd2 0x19ec43c867710fa) (w 0x1b340b940438002 0xc7c18e8dbf0d66 0xf244f387a10622 0x3b0413e85c515d6))))) (q (q (q (q (w 0x23e43a81c3038e 0x10a41a383410f6d 0x14bc2f28e951c8a 0x27443c987a10fa2) (w 0x21a41cd808f0ae6 0x25d2047c27d0b8a 0x3dc19e82e70c46 0x27c59089e6813f)) (q (w 0x9f4047886f01ee 0x18a46e68579109a 0x21e428d804310ce 0x433b887d0cf6) (w 0x10e0c381128003 0x23e43c867b0895 0x1fa04fcd5b17f9 0x342a03fc87d0cee))) (q (q (w 0x9ec3ef819f830e 0x10a0d7cc57109a 0xa0442687df00ee 0x10e0d7887904fa) (w 0x1cc3ef84391689 0x21cc2cc80430226 0x10e000807f095e 0x1f7c44f868d10d5)) (q (w 0x166402181870306 0x12bc03f800110e6 0x12642f64043811e 0x53c13f84390616) (w 0x1664039802d0fbe 0x443981130c76 0xb60c1804300fe 0x9f418f82930c05)))) (q (q (q (w 0x1ff4000807f10e6 0x182c401402d805a 0x2c8c3e0875d0a9a 0x166455480438c76) (w 0x2d6c74a41af90e6 0x219c436834515ce 0x21bc6f886270b02 0x36b46128d9d072a)) (q (w 0x1fc00088730b32 0x13e46588d528527 0x213403b863b0526 0x44398599005a) (w 0xed4050808f00fe 0x59c22c8db68003 0x2724176402d8542 0x15b42b581c3072a))) (q (q (w 0x72c614809e80ff 0x23e5fe87970dd2 0x27e1a281cb0951 0x21f425a89cb10f1) (w 0x12d443c4167962e 0xb4e43e8d390527 0xb4c0dc8e550525 0x21f423f8ad30c52)) (q (w 0xa4c0b388668527 0xa4e2bd8e4e82cf 0x14a2169c4f90e5d 0x34843e9877b15de) (w 0xe943fe816f05a6 0xa4c43c843508b6 0xa4e43e816710de 0x219c081899f1a2d)))))) (q (q (q (q (q (w 0x116c149833d068a 0xa4e0b3886f0c4e 0x267c17386231a2d 0xcf41a288670206) (w 0xb4e0b3886f0c4e 0x2d9c57f8e1b16b1 0x207425780f102ea 0x13e40b3886f0c4e)) (q (w 0x10d42e282d31b26 0x181c79d899485b7 0x258c49c892518e2 0x9e413987750ee6) (w 0x140c6098d230a5a 0xbb621a85c51b26 0xbb426082db0ff9 0xa4c436887510d2))) (q (q (w 0x3c4733429385a6 0x5bc0b887fd0fbe 0xb6e2248cc685a7 0xb4c1498e5110f1) (w 0xa4e0b3886f10fa 0xb4e687857f0c69 0xbbe43c8881107d 0x293219bc44f15f1)) (q (w 0x21ba1edc6e90f22 0x1752225c167132e 0x27c77788670386 0x70c3a688668917) (w 0x124c1ca85731e7e 0x24e4078848b09f2 0x220417787a113a2 0x21bc225867510f2)))) (q (q (q (w 0xa4c426887d02ce 0x59c000887082cf 0x1dcc49c8b5682cf 0x59c31d84bf0a4a) (w 0x12fc4c84293886a 0x1f541ed87ce85df 0xa4c43643db8cda 0x40c315849a8527)) (q (w 0x122e3158d048897 0x126631380f11b91 0x3a62254c6270b01 0x13ae2e289d11272) (w 0x153628a85171e8d 0x182c24883950ad5 0x3e1c6a44581889e 0x160e4888df915ce))) (q (q (w 0x2a2301c37915c5 0x5dc4a8462d80da 0x140c21385248d1b 0x1ab67bf846a8d57) (w 0x18ac15680fd05d1 0x23f455387388d9b 0x6236ac5010b9e 0x25dc5a180bf094a)) (q (w 0x189c1828bdf02ba 0x66078845b10f6 0x1664387cad90f45 0x26943fe478590d6) (w 0x21f63408996907f 0x219c3dd8ac505c5 0x18ec6ed89e913f2 0x20fc094831f02ce))))) (q (q (q (q (w 0x125c0ae84f915de 0x21ec0b38627060a 0x6622d801901e2 0x227a090c121180d) (w 0x13c054483f82ee 0x47e26f811e8153 0x3bea10cc1010431 0x18ec41b4881868a)) (q (w 0x34c50b8a6c906f 0x1dd44b1877f0e06 0x244448e8abe913f 0x171438785e4925f) (w 0xd41f9838e8e1f 0x3a2c1f1871092a3 0x19b432886530a0e 0x24e43e38e451986))) (q (q (w 0x254e31d86f90e06 0x97a0c8c5010321 0x32f212fc2fb0476 0x316436a42fb82de) (w 0x23f4244838108ae 0x28643c88ccf0aa2 0x14043e687cf1222 0x1546703839b0a8a)) (q (w 0x115c36a838113e5 0x389c2448ccf008a 0xe6c2a88bcf11fa 0x28643e689110a02) (w 0x15143e78791143e 0x1e4409f8acd0aa3 0x1e452346d58f9e 0xe546f78c6a9323)))) (q (q (q (w 0x40c24a84930c46 0x1a3c3cc85a6933f 0x1d0e0df87428b4f 0xb360dd83310599) (w 0x269642b8a89119d 0x215a4e4c30b1801 0xa442b49e78206 0x34c3d949f390aa)) (q (w 0xa446847b3956e 0x1a6c53e4a179186 0x114c25b87128d37 0x135c271808a8e27) (w 0xf0c1e385189457 0x28b60768a648a33 0x6f416482a9037d 0x8bc3284a39859e))) (q (q (w 0xec2523c31d06b6 0x101c20085a90702 0x1a2a1c0c5890e22 0x26541c084011ba6) (w 0x1224241845708b2 0x1bbc723879d1986 0x24e448a86f30dea 0x135c27187be8703)) (q (w 0x101e50189f88803 0x135e1a2831f06b6 0x12621bac0f706e9 0xabc09044998a2a) (w 0xabe0c08ada8243 0x9223cec62b18d5 0x19dc111424988c2 0x5b6231816c8447))))))))) (q (q (q (q (q (q (q (q (w 0x3a9a230c57b1321 0x161c2d64991952a 0x169e2c385a68b5b 0x38e23d9c3250f65) (w 0x5dc4c94a038b9e 0x283e1f88a0e9327 0x1df21cbc3971579 0x5744f0477d86fa)) (q (w 0x1fe315807e93c3 0x38520efc13f03bd 0x16243768b731672 0x10fc2114a4d8ba2) (w 0x299600887428847 0x22ea53ec2151761 0x3a1a544c8c90052 0xbc416b4a95885a))) (q (q (w 0x136c6c542f385e6 0x2a9e1ca89ce89b7 0x310255bc34507b5 0x5ac4be4abd8aea) (w 0x144441c8b9292fb 0x224c42f8888957f 0x2b362d685e2958b 0x2b4e220850f0a71)) (q (w 0x184c1e185571b81 0xe1c1db45578c3a 0x143442143878772 0x2b662288d8e9087) (w 0x2312571c8f30071 0x219447980c10072 0x61c772403991a6 0x27445538c24962f)))) (q (q (q (w 0x2a9e2e28dbf0f42 0x1fd40c380791b55 0x23e42bc88e9154e 0xe43138c570c6a) (w 0x3a3459d403990ca 0x2a9e0be834509f2 0x2a9e55380c11189 0x2c8e13d80691775)) (q (w 0x2dc429d857d11d1 0x5f459188f9126a 0x231455380390a36 0x34747a140398182) (w 0xe43fa81871a16 0x3c4077889311a6 0x17140474039876a 0x14142838f7e876b))) (q (q (w 0x1b6e36d89b48afb 0x3bda1e9c3d30bc5 0x2cba49ac6e90e46 0x9d41ad49b5855a) (w 0x17443888c551eae 0x140473683ef13aa 0x2a9e01c88fa87df 0xe8e1d180df1469)) (q (w 0x237a506c27b1419 0x21941cd8aa7018a 0x173c2588582818b 0x23f40918ea30eae) (w 0x22cc2ba88e90a8a 0x176443288fb08a2 0x48e55388df0a02 0x314449890b02cd))))) (q (q (q (q (w 0x3bc449458391f6 0xc54548490b818a 0xe5c1368c1b18aa 0x24543b9875f0e46) (w 0x258c3018a5f0fa6 0x114428089090eae 0x3a2c14b8644872f 0x1916479835b1bfa)) (q (w 0x23cc322835507dd 0x224c47d84511166 0x237c4328583018a 0x9d462a4355954e) (w 0x23cc38883551876 0x237c28088651166 0x2641214355954e 0x27541bb8beb067a))) (q (q (w 0x150c50143ef982e 0x39dc1bb8beb0486 0x1fd469d83ef06aa 0x20540ba839702e2) (w 0x2b5c3e98a6d0c06 0x297c391870312c6 0x24243af87570eb6 0x114445988f30a02)) (q (w 0x160c1598aa711be 0x314449890b10ca 0x134053435591f6 0x784029828d0106) (w 0x2641748d331eea 0x283a029c6290c42 0xfc428c8239178e 0x34ec0298243071e)))) (q (q (q (w 0xf45838f3c80a7 0x68c36d8eab008a 0x1fd402988e917d6 0x5a40b78171102a) (w 0x1144232847f1096 0x224c47d8aa711be 0x21942c182b3018a 0x2b2a053c3551216)) (q (w 0xab46fe82e90826 0x42402f806d0e82 0x34c40a81811a76 0x68c0fc86db0fea) (w 0x7e631488e917d6 0x1fd472d806919f9 0x8e64328aa711be 0x11fc425818100a5))) (q (q (w 0x7e411c82b308ca 0x31444985831216 0x29c22888fb10ca 0x14e55388df0a02) (w 0x237c0298f951029 0x14e0918583154e 0x23e455384b511bd 0x322a029cae300a6)) (q (w 0x18d47008617036a 0x23e2053c57b104a 0x237c0b780a71036 0x205402988c50072) (w 0x188c5c340a791f6 0x44c6ca812397be 0x1b43a041f9821a 0x2a9c46f423980e6)))))) (q (q (q (q (q (w 0x2f7c0178e088487 0x5d405380c486ab 0x18a447d40a783f2 0x212c05388931f4a) (w 0x54c24c88fa814f 0x5d405388d308b6 0x29e121851b03f2 0x2fcc4cb857b0d01)) (q (w 0x14c46988fb0072 0x3dfa062c0a7118a 0x11cc236845308aa 0x7e615289ec82a7) (w 0x234a1cbc02f0e81 0x29c46280531a5a 0x118c1cb8e0887df 0xd421cbc4951ba2))) (q (q (w 0x1b8c24b8e0917aa 0x2fac3bf83950aea 0x396c510852b144a 0x237c0b480c510ca) (w 0x13e402f8bf30072 0x189c1f78107072e 0x29c462805311a6 0x3146248238818b)) (q (w 0x231402988d3020e 0x371447d83ef014e 0x29c462805311a6 0x35343618988814f) (w 0x183c22984550782 0xd461408b2a818b 0xc441a08e491e1d 0xfbe00c886c872f)))) (q (q (q (w 0x21c21f8c16710f5 0x166443d80010d3e 0x4f431a441387e2 0x151c1be857f10da) (w 0xddc43d85d903ca 0x104c3d18911189e 0x15b209ec3f10b32 0xfba1f8c5c9038e)) (q (w 0x132440143ef897e 0xe2c23e44138b46 0x14661468a608717 0x14da2b6c44f0929) (w 0x133426b45838a22 0x1a7e340862e8c8b 0x17640d786810315 0x21c40b384bf0c96))) (q (q (w 0x378c43c418b8002 0x6443686270316 0x21c41f781668317 0x296c08541af8002) (w 0x1f7c41f816d01e2 0x1c8c48e888113f2 0x21c459887d50f9a 0x6bc31381670002)) (q (w 0x5b627c818b109a 0x9840f081751705 0x30ac24b862305ce 0x1ff40c5862701ee) (w 0x13e4000887105f6 0x59c31d816d10ce 0x1c4c5338cba82db 0x3a2c5b986c708a6))))) (q (q (q (q (w 0x361c3ba8311063a 0x149c51d82fb14ae 0x18c06b43ef8c76 0x2a6c0d283b708aa) (w 0x258c3be8a1f153a 0x149c17d87750eee 0x6bc00088711552 0x62c426854702ce)) (q (w 0x18ec0b6839509f2 0x35e0b3801910da 0x46c561830b0291 0x1cc1db876b0e56) (w 0xe540b38eb500be 0x11240428aa90152 0x5bc7a387df0ffa 0x35c0b4849902e2))) (q (q (w 0x21c42a3813d10f2 0x62c42681af0002 0x21b40b6848f082e 0x1b1408a40a98032) (w 0x1cd42368799016e 0xf5c3cd80c50b52 0x30cc721864f0d56 0x258c48e877b0a9a)) (q (w 0x1f543e687d30dd2 0x21e459488671662 0x21a443a829305f6 0x6bc23f800110e2) (w 0x64436863b09f2 0x2a6054887302ce 0x2de3ea87231101 0xe540398e1d1445)))) (q (q (q (w 0x12542498c4906e6 0x21c40d78627103a 0x2a46e8805f0002 0x4438843501e2) (w 0x31643c80f1021e 0x30744338b6d16a5 0xe5454e874913a2 0x12542498623089e)) (q (w 0x151400c886d01e2 0x2074062857510e6 0x62c42681af0c4e 0x3c1a00ccbf30152) (w 0x2a618e8275196a 0x1c64390877b0321 0x640d5886e818b 0x1f7c0bd8b1081af))) (q (q (w 0x219c06b884d00d2 0x21c40b38ba500be 0x35e00c886f0002 0x18ec28082fb0655) (w 0x21bc02f816700d2 0x45600088710032 0x2bbc52b81690225 0x185c31d8501068a)) (q (w 0x37942bd863510ce 0x17c0b38115109a 0x4438801910de 0x21ba06bc0d710da) (w 0x35c43c8019096a 0x307206bc00110e2 0x3e4306860f16d6 0x2de05b8b32822b))))))) (q (q (q (q (q (q (w 0x15445998f6910cd 0x1ff40b3886910ea 0x4438801910de 0x1a840b3413d90e6) (w 0x21bc1cd800110e2 0x113c5ef41498032 0x43406d80a11c52 0x1ca448a81750226)) (q (w 0x1ff406b84350772 0x21bc1cd800110e2 0x35e0a4886d0032 0xe340b480a10219) (w 0xd14577847914ae 0x219c30b863b0a02 0x21e42ba8dcd0c6a 0x4f40a4886d01ae))) (q (q (w 0x21bc0b3800110e2 0x85c43740a18032 0x131c18f816f0032 0x443881670142) (w 0x661a28da08003 0x2a52050c9630d59 0x2aba06bcc050eea 0x25a209ec4270732)) (q (w 0x313a0a4c4fb08ae 0x270c2d28f0713ea 0x59e31d85010aa2 0x33720b6c0831601) (w 0x5c4672418b886a 0x291c2828a4c8323 0x6ae2e7863b120e 0x130c29283dd0c9d)))) (q (q (q (w 0xa4e1a1868e835f 0x21ea195c4c30de1 0x106c1e740018002 0xf3e09188ac8687) (w 0xf762d583751205 0x31e220bc6f71539 0x2ab220dc4d909d2 0x16fc084445387be)) (q (w 0xa7c1a482f888af 0x130446242f98c86 0x123e33c89d888db 0x2c7226cc6170f11) (w 0x3e0c3cd44fb89be 0x241c3368409132a 0x2654139879a8813 0x1c0c49a8a3e8a9b))) (q (q (w 0x26e04d8b568aa3 0x48a2d4c4e30715 0x1b544834107820e 0x193e07387428247) (w 0x1ab646980531189 0x1d2a177c50105dd 0x35dc5a146c5804e 0x1bc614e8eac8d8f)) (q (w 0x12e026804b05c5 0x1c4e25f84c71009 0x2b4239ac4c312f1 0x182457a474b8cee) (w 0x1f7e01c88de8ed7 0x83a3fec029118d 0x13b43334803993a 0x10140fe8732903b))))) (q (q (q (q (w 0x3d9a412c06902e2 0xc7437a483f81e2 0x21360c18cf49097 0x22a3b5c76b057d) (w 0xa44034867888e 0x12bc3244869900a 0xd044b8486d9316 0x234a437c29b061a)) (q (w 0x1cc0df47e58fca 0x4340898d2b01d2 0x182c36d41bf8302 0x2474719453d8a7a) (w 0x1ffa36dc5991222 0x68c29e487185f6 0x2439c37d0a7b 0xa6453d43938726))) (q (q (w 0x34ec036837290eb 0x2546b148798216 0x382423b487b8672 0x24264f280009167) (w 0xe2e0088ae90715 0x1282327c64f0219 0x9c55d44a18502 0x1450589291506)) (q (w 0x242e18c829905a2 0x1940208963082d 0x2ad43ba859b0b96 0x38645648ac71a46) (w 0xa040b8837d086a 0x11602281de80cb 0x1c0c6d18a690582 0x77e14c83450dd2)))) (q (q (q (w 0x258c12c8eb11c21 0x2ccc7dd87cd0632 0x12fc22882d1000a 0x18147d087a084b3) (w 0x368a20bcd910bc6 0x27e43e386e9008a 0x24d618c83451c6e 0xa6416b804505a9)) (q (w 0x1ff63fe88b8808b 0x241cc8390a7d 0x369440549718592 0xdc43f149799176) (w 0xb5c1858a6e8fc7 0x44c14b8bc31736 0x3b43a18b871a16 0x24c5c0db01ce))) (q (q (w 0x11745ca46c78d8e 0x24bc0ca86da93b3 0x18b20cac91d0b32 0x131c579462d82f6) (w 0x193a36dc16f063e 0x193e0bd8d1d1a16 0xdc2497ca4115e9 0x27967178d0b1a56)) (q (w 0x365a4f6c51b10f9 0x27d625f8bf70616 0x280e01481b91175 0x2792510c37d10a9) (w 0x20943f84a358302 0x5bc5674a419786 0x296e7ac8864949b 0x3822530c623161d)))))) (q (q (q (q (q (w 0x201a533c47712c2 0x5c5324a6d863e 0x16640214a658036 0x29be2e58d928087) (w 0x10a53dc51918e9 0x2a4625f804386fa 0x201a553c60f13f9 0x54a36dc8d30db6)) (q (w 0x13d45324aa992c6 0xc345414aad89c2 0x13742778a64955f 0x2b3e28a8e6e9597) (w 0x24ba4f4c2b313d1 0x1bfc38187870f8e 0x3aa2497c319057a 0xc645428a0b0b2e))) (q (q (w 0xc8c7c686509417 0x31f449d8c2e950b 0x27e409882be95c7 0x2ba618f8299099e) (w 0x3ee23180fb0929 0x18ba580c345129d 0xd145414b078cee 0x69c0fb4a838532)) (q (w 0x29a20fbc2790b3a 0x72c4f14aa39546 0xa4e19f829293c7 0x136a19fc62716c1) (w 0x10fc04544db8a1a 0x218427c88390a7e 0x136c31d89910d36 0xe6c28d80290fbe)))) (q (q (q (w 0x266442744db8306 0x1af442744db89b6 0x136c33d88611322 0x136e28d80290fbe) (w 0x249412385050611 0x38ac430840d151a 0x114442e88510cf6 0x146c01487df0c76)) (q (w 0x176c2554247923a 0xee45b8865110c2 0x18644c3884d0616 0x91c4cc8633109e) (w 0x297c48e8ad70fa6 0x18ec24387570eb6 0x44c086805f01b6 0x11440c184db0002))) (q (q (w 0xe6c28d80290fbe 0x5dc0778d3a848f 0x218427c840c8613 0x1f543cb8e9e89b7) (w 0x1a6e5cb808a8bb7 0x293a41cc71708e9 0x3a3c000484d8dd2 0xe140d48306951b)) (q (w 0xc1e3038cc08353 0xe1656d8afb0e75 0x2e3256dc5c510c1 0x11142474b0f8a1e) (w 0x2c7622d80be891f 0x2143168c490e75 0x1fec3ee8d3b0892 0x3c40b4816f02e2))))) (q (q (q (q (w 0xb8c6ed84968c5b 0xcf41758b2f0c46 0x12fc078862d140a 0xf0c18c8b1d10aa) (w 0xe9a591c8650c4e 0x386424987dd1a3a 0x27d41f7877509f2 0x214442a8a21097e)) (q (w 0x3c41eb83c310ba 0xf0c22d8c969443 0x18b45104b3b878e 0x2fcc2ba885b1676) (w 0x18b64328b230002 0x1d34249805b0919 0x27b202dc0f70916 0x3514175448d8c5a))) (q (q (w 0x1fec3d48a7d1b42 0x18d4694847d09e2 0xb2c56a81510c2e 0x45a480bf0592) (w 0x3514599884e8c5b 0x11f427887a914fa 0x2b5430b86351a52 0x2d2405f82c90596)) (q (w 0x2194246800110ae 0xb2631687191272 0x2a2a0a4c4b30291 0xc6410b44ff89fe) (w 0x5240b3462d898e 0xddc1c4839b10b6 0x18b43fd84f108fa 0x215c1eb885d10a2)))) (q (q (q (w 0x59e67488788293 0x13c41c580bf1afe 0x5bc0b887fb0fba 0x2064164814902d2) (w 0x12341e383c310ca 0xb26674810c8293 0x21542468d3710ad 0x1bf20a4c8650292)) (q (w 0x2fbc00043898632 0x1dc46f388608717 0x216c3ba8963123a 0x219431380d7152a) (w 0x312443c89e08787 0x5a40b887dd01e2 0x1e6a1e3c6271032 0xd4451e8a710c7a))) (q (q (w 0x4340ba8f6b14b6 0x258c48e8a9d188e 0x38643bf87750e46 0x1cec69287dd086e) (w 0x145c0ae8b5d089e 0x3c40458c4907f6 0x189c42e88510932 0xf1c1e18865097e)) (q (w 0x18921a8c8550292 0x2c0457980010616 0xc1424580db109e 0x25dc257845b0c4e) (w 0xf5e28b808a8787 0xf1c43283c3094a 0xd461a889770292 0x25a2154c2a90001)))))))) (q (q (q (q (q (q (q (w 0x3eec42743c39a12 0x1892245c31911ea 0x113c1e1830b130e 0x1236000839b12d2) (w 0x12340b88d1d0fb9 0x5c447887dc8c4b 0xe6c31283190786 0x5c459387dc8c4b)) (q (w 0xc6424583c30e76 0x122e208841f09f2 0x5c43ee8b270591 0x1894245848d02d2) (w 0x13dc20f84110736 0x219425784a50116 0xd4442b81490a36 0xf3c08942c989f2))) (q (q (w 0x440c81691a56 0x18d42ac8d2e879f 0x11dc23e86170c46 0x122e00088b314ce) (w 0x6b431f85450de1 0xa7415e822b132a 0xf0435b86d901b2 0x28fc67f884e835b)) (q (w 0x6b400f80270e76 0x6b618c885d10a2 0x8ae33785df057d 0xd741b1824f035a) (w 0x1d7c3ab87230e06 0x340424284c70986 0xc6442e88511ace 0xd8c127822a835b)))) (q (q (q (w 0x2174428884106ba 0x11dc22784f910ae 0x113c68687188457 0x12cc51d448588ee) (w 0x121411544f78c7a 0x13e418c84f710ae 0x130c37d8e4c8457 0x8ae18c84f90456)) (q (w 0x242a242c4c31a05 0x1cec67f884f05d6 0x18b435b80d9003e 0x2d424283c10e72) (w 0x21440d684f70456 0xc6423284f910ba 0x117c1fd86230c2e 0x7e42b8477089e))) (q (q (w 0x5c43ee8b1502cd 0x107c208801f02d2 0x11dc22e845f0116 0x2064164848b08fa) (w 0x7e1a8814910ca 0x219400f8d3710a9 0x27fa00fc35110ae 0x183c54240d99d9a)) (q (w 0x24544d6891d11fa 0x26820b3c7190e36 0x254221899319be 0x9ac13b87dd02ee) (w 0x3a2c114816706c6 0x217442883fb0e22 0x1fec26184b31032 0x206c430863b098e))))) (q (q (q (q (w 0x2764045416781b2 0x2c1406c82eb02ce 0x12fc42a84c70ff6 0x7c0a4848b10ae) (w 0x12fc42a84af06a2 0xc6424540d990ca 0x12fc42a84af01b2 0xd443d40d990ca)) (q (w 0x1cec1c2808b1dce 0x2bfc478847d13b2 0x5c41e787dd0566 0x21543fd80d902d2) (w 0x52425784bf098e 0x33a200fc865003e 0x1f740b4810d1a16 0x3b243ba40d982e2))) (q (q (w 0x2c1431d83ef0a4e 0x36442b885d10a2 0x5264328351003e 0x12341cd83190785) (w 0x52442b8b0510aa 0x36400f886506a2 0xcf441d82ea803f 0x12ac02d884e81b3)) (q (w 0x17ac27c87a11272 0x52631d85c51296 0x144454b80150115 0x6b622385bc82cf) (w 0x8ae3a987c71541 0x133411586cb0275 0x6c60d880008457 0x213bc2c70001)))) (q (q (q (w 0x240c00042c78596 0xb2e16780008593 0x20dac1b50001 0xa9c00042a5854a) (w 0xb3e1948000854f 0x20dbc1b70001 0x6f400041bb8376 0xca61998000837b)) (q (w 0x2198c3310001 0x1e2400043339562 0xf0e2f98000870b 0x2197c32f0001) (w 0x8f400043cf9486 0xfbe56a8000847b 0x220fc7a90001 0x2ed400044859462))) (q (q (w 0x130e5c38000891b 0x227bcbb30001 0x302c00045599752 0x177e5fc80008b7b) (w 0x22f9cbf70001 0x332400042f585ea 0x18b64c380008c4b 0x231fcc090001)) (q (w 0x1a5c000466f912e 0x1ade42980008d2f 0x236cc9a30001 0x3adc00046f19c02) (w 0x16ae2d580008df7 0x210fc2b3043d 0x23fc00046fd93e2 0x1d364cd80008e77)))))) (q (q (q (q (q (w 0x23c4cf730001 0x20bc00047a995be 0x206e48280009033 0x2417cb4f0001) (w 0x259c000483b927e 0x214e49b80009083 0x243dc2b312bd 0x207c000415182a2)) (q (w 0xace1598338903f 0x219ccd2f0001 0x28e400042cd859a 0x7e60fc8000912f) (w 0x2053c0a70001 0x226c00048b39c12 0xd561aa80009137 0x21eec3dd0001))) (q (q (w 0x1364000476d8eda 0x41e083800089b3 0x247fc98b0001 0x2984000490393ea) (w 0x242e5338000920b 0x2c2000c0d90001 0x1c8c40140d98892 0x368c06d88229007)) (q (w 0x2e0c3b048239236 0x2e0c0fd81e0926f 0x2ff249fc11105d2 0x9da4a5c1cb1936) (w 0x20e24afc2a7059e 0x274460e496788b6 0x212e188884a930f 0xfae25283eb0f7d)))) (q (q (q (w 0x247e263891f13ed 0x1daa4c5c60705f5 0x8923b5c9ad123a 0x5e471f499384f6) (w 0x2dc416c8a029337 0x215433c8997116e 0x15d458349a198ae 0xadc45d49a390f6)) (q (w 0x230c62b88551346 0x2b8427c882a9347 0xd144be89fd0fce 0x201439186e90fa2) (w 0x268442087970f26 0x21540e589a30c66 0x20ae33c88c318ae 0x274416a860d1839))) (q (q (w 0x14e014805285ab 0x345a420c67b132d 0x188c31582e103ba 0x26b44b1856e83bb) (w 0x15be0ce8f2a85c3 0xd746d182f30425 0x84e1a287230dd2 0xbce14c83171251)) (q (w 0x233a1dac3450769 0x24a633b867b0fca 0x38da4becdcd1109 0x231c4be89a18396) (w 0x18bc33a867b11a6 0x192c34f897d90ae 0x268444286290a36 0x9f4763469f90ae))))) (q (q (q (q (w 0x23242ba88cf1347 0x1f0c3ae87a71daa 0xc6425f86530f82 0x5ec08649f18c76) (w 0x21b438d869d0fd2 0x3bc34085751192 0x146c18c864b1332 0x221434f89f1116e)) (q (w 0x1a7e46888571342 0xb1a436c8190c65 0x27c653489fd052e 0x1e8c1be8195116d) (w 0x2c5c3f4886b0f0a 0x201c40e88d2832b 0x277418583170632 0x96e15a825b0b2e))) (q (q (w 0x7cc36f891b13e1 0x1fa4017805f04f6 0x22140e5800d0b7e 0x29ac03b88570d7a) (w 0x16fe18b8806856b 0x33b43f28b77119d 0x215c494825b110a 0xc640ca425b9192)) (q (w 0x315c4678ced11a6 0x315c4c888ce8f0b 0x11c23f2c785110a 0x1c040d489c70dee) (w 0x201c1fd865901a6 0x197c25784ed0836 0xa6446585970b36 0xa0441187e88353)))) (q (q (q (w 0x6a4573870f0f02 0xdf42e28aa303a6 0x19dc67388b70c26 0x22143f288d30182) (w 0x96c62b88cf0f0a 0x6a646888c90a8a 0x24e44928c7105b9 0x9cc13c8429085e)) (q (w 0x2b9c3878d910f02 0x96e2e2854506fa 0x20c406088a914d9 0x19dc2ef8ce685bb) (w 0x22dc12d859911a6 0x2264465830b05ba 0xb7662b88cf1192 0x66c6df89131bf1))) (q (q (w 0x151458b886d0fd2 0x19dc62b88cf0b8a 0x232c12d859911a6 0x315c46788c91132) (w 0x654060441b868a 0x233c16e841b116e 0x3061a288c918ae 0x252c33d85c5119d)) (q (w 0xce430c82970c66 0xad41a280c110ae 0x36b438a40c19192 0x2ddc46982e9119e) (w 0x33b41ba8629054a 0xad40d480c1110a 0x3bb2060c8c911a2 0xd141ed86090aaa))))))) (q (q (w 0x2dc446785c5032b 0x6a64cc88850396 0xf6c16ec7931dd9 0x29a42e2841b8e16) (w 0x6a442b4429868a 0x11c60e58ab68353 0x24da2aac3190709 0xb9c17182ad02fa)) (q (w 0x18a42aa83c9067a 0x1714238888506ea 0x234c467863b04fa 0x215c0d486770cf6) (w 0x6a646880c1056a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1121488670420271144),(2,1491011),(3,72845344589573134576918664),(4,6287759922768338584462920419164164),(7,163),(8,119860593524869),(10,1013431975707648145),(11,119860593524871),(12,1441205211099488285),(13,119860593524883),(14,761166616981053492),(15,1135044006570106920),(20,16979255381),(22,4501446954581060010003),(28,138555177050236),(31,11363748326797423681556),(33,563012082607030357),(34,93694924242954495960981525),(37,104465886683271),(41,8322211925),(44,51680737902639),(45,122060220588200),(46,7305658333200229924999),(50,34156065568773795463471121),(62,14315015698960621871108),(63,108206793811245550824964194),(67,1153060607929049248),(68,1842034377115516977),(69,981897982156013608),(70,72845455396146612939227281),(71,495451488509157417),(75,123708950937735),(76,124807321936022),(77,1720571877820973126),(79,62128715653161),(80,8458027275819689715325074676006918),(83,16912449588),(84,4612235513110284541984),(86,62128917241885),(91,4612122915423689973777),(93,1270064574820999191),(94,124824616366432827151122451),(95,14295908557),(96,125359426814038),(97,6715317451105015078933),(98,1445708812538994720),(107,4612140935321771155488),(108,72845344589573133771571336),(124,391843407506776086),(125,135254830145683),(127,454911396623466518),(131,959349742952816692),(138,391851654179528726),(139,1139540462862303411),(140,762656296790729732232317198356),(143,986405427121201292),(144,14429937811),(145,4612140935322375217214),(147,135255031472341),(150,4612122918174616887351),(151,1441185968840482837),(153,3468267142023198539796),(155,8191174121176740053134),(156,454914145738465302),(158,436899746691973152),(159,67),(164,64985961473307165747183656),(168,11945877556),(169,102762605791365006471888902),(171,10067443745),(172,76472675419212386325897270),(173,180326148710470),(174,1108003719927685270),(179,4990029900503352964950474026524712),(182,72845455256526777952116878),(196,15089819494550180372486),(197,1477290086768582724),(198,1153045214430617760),(199,262472306053458114634320543810),(200,193520556818449),(201,8302034753246612160657),(202,7382425638),(203,118211795673222),(204,1612468993082908740),(207,15100682373),(212,123709420798038),(213,520014601475674347708373788524727341957182),(214,8302016734450324480084),(215,114860939934234693262360653),(216,95119098552372),(218,92919806599220),(219,125905424130100),(220,1139536064345866327),(221,125905692565556),(222,125905155432500),(223,100615851221105),(224,1026915284316102788),(226,62128246087728),(228,123156040515638),(234,262460819745340580137078677510),(238,968374537212518567),(239,15975267724133361164324),(240,95668787273862),(241,100067437764742),(243,563012082607046697),(244,77380587593326032367927453),(246,14430150749),(251,508967237810823213),(252,968374536339898420),(254,130868175544350745624223752),(263,14906410425567597207584),(265,8782590399549479636702890232610838),(267,4612122918174616682528),(268,9076798001593970188423),(269,4058738588918745473062),(270,14647097636781151133702),(271,103915594154037),(272,11363649245956354228265),(273,1139547611030364373),(274,247724370536169480),(275,102266259734690),(277,37782068079683264107937804),(278,13209201877794769248297),(280,999917328803684502),(284,1134987380178100348),(286,1153060604707446836),(287,196820165476439),(289,16912449632),(290,170434436194357),(291,75263934062534890323877928),(292,1108009218089869447),(296,1337624618357661737),(297,196819158556719),(298,34156213174251582665654304),(300,4612122915425703354396),(301,34156139378270286991867966),(302,67102135271651103980306574),(303,105016045478050),(305,14094924823110485524518),(306,959364587702108307),(308,7010555477762455486575),(310,175925014896672),(315,103366039732276),(324,391858251249369095),(329,1751958533391704108),(330,14027382918),(337,262462330902642123870004674578),(338,12282388532),(339,12550823988),(340,12013690932),(343,990895282651799685),(344,1540298698364862486),(345,76170443977821177584386101),(347,55529028624425),(349,11363464595622852853780),(353,37782326446705681499455508),(355,11946721332),(356,1107989974219931700),(357,12617809972),(358,1139536611752910900),(359,103916399468596),(361,1139547611433042088),(362,124833028171822224678133798),(364,1612344197774762025),(365,8892253977669620867212),(366,233654476193830),(367,9335047913926496157736),(368,15384998935372755279892),(369,104465886920854),(370,74355948493304298996482135),(373,100066832932904),(374,279806488991798457999376760864),(375,4612122915425703165972),(377,2287643992258695634966),(378,1139542110049198132),(379,8412417914134711410709),(380,1878034033922203674),(381,563017030140936221),(382,34156213124710336557350944),(384,76473745654662473427779671),(386,1121518367436087446),(387,4058720597063177494560),(388,100615851221125),(393,1711436585125765173),(397,1441176622521909277),(400,11363433064927097757716),(403,1585320401255530525),(404,139100905775156),(405,973058653721318497156032217154),(406,12101573072442370629639),(407,851275997957562420),(408,139100905906228),(409,103366375276596),(411,1108003715900235859),(412,1026918582850715700),(415,1121520016971980998),(417,1630351),(424,9298280527665604337704),(425,16107315312),(426,117107183362100),(434,80273342496835),(439,887298196832829572),(440,118207298977924),(441,950348591616016516),(442,100615448461398),(445,202326246514785),(448,4605550354733372429246883586282656626857328684),(450,135252212367412),(451,99143871148965503038455812),(452,563000536660877332),(453,1121500773102043188),(455,116561924366468),(456,125358017388676),(457,16510279732),(459,68726724976688),(462,34155733378734739530481672),(465,3615953696698321387527),(466,139102651064477),(467,13826056326),(468,14362927238),(469,210560637960240),(470,1387141674538803220),(471,16107044880),(474,62129185415209),(478,8191286718314249896081),(479,243207025671061508),(480,15053020595190753755202),(481,636377351706831180214337339444),(482,923326993851793540),(483,9187446914992727982113),(484,563012079989522480),(485,932334193106534532),(487,12282265652),(488,986377388634980484),(489,61146779990768680132836224800051904558),(490,1139543211977121952),(491,8228229759804418359336),(493,549499631839928358),(494,9076829513045653504052),(499,126034501605920164077404172),(501,1117015317967151310),(502,539799287857172058024212349070),(503,11946795060),(504,1612350795582660649),(506,1080994217999442092),(507,233653805088816),(508,1116972981668618372),(510,68727060865111),(511,180326282944580),(512,1117016417478811854),(514,1477234008655208465),(515,176480005619772),(516,4259612494375747470105333765986047986839797804),(517,3468267142023198670868),(518,7584071767),(521,4612235513112969232461),(522,7637744768020833730696),(523,34156213174253780749287479),(524,131406069620886),(525,1400679961412952102),(527,1135012121404473396),(528,4543789646985258791548578461524104),(529,72846562295392469364818062),(532,62126098391078),(533,123314603042287727034376258),(537,136903426236500),(542,61147003104704680988997220255318540332),(549,999917328870719671),(553,1711436586065436741),(555,7895927121961238536278),(560,1121528809709158545),(566,9298113844446847803421),(568,67077591719977),(578,1139514621251829812),(581,1121517267789873204),(582,1107986125392363572),(583,1139543211977195725),(585,122060220711062),(588,16711901399),(591,1441185969176182829),(592,4169401061504629309457),(593,1544773159256252454),(595,1441214009675595793),(596,1121518367436087494),(597,210014909087799),(598,2695489),(602,7584096343),(605,2535563671855190644012429787316228),(609,97867273379892),(610,1585320400316006429),(615,4612163430228015972381),(617,37783101106373986005458964),(619,563000534647570461),(620,116010758881332),(621,1080986517390417960),(629,227056735010878),(635,125906027847732),(637,986405429000274077),(639,1585320400987480096),(652,1085469776657268881),(663,1657386792661942313),(665,140754200436905),(666,125909182619853),(670,3726625146244608368660),(678,18112881625602677411431079099358388268),(680,15975159623998408925225),(681,7181353014),(683,138003609215181),(684,15235055668),(686,9187527987483609169974),(691,67798376576657329583401236832008650818),(692,1535765960001511462),(694,1108007568553459795),(695,10920963413135516311560),(702,32040039493021579400593414),(704,13208976764344592089171),(705,1153045214430683344),(706,1531279404348096532),(711,881501563282706316697627066372),(712,1860091111990345815),(713,210014908981327),(714,4612109404625277739030),(723,37480832969673354212917292),(724,123709353992325),(725,125906363392052),(726,37480722248663321169739820),(728,16643440668),(730,77380587593335930254500013),(734,118208037281844),(735,963856087936114741),(736,633901471333153050184327233708),(746,14094280846850437333102),(747,16040706222),(749,237502095474750),(750,136904298914005),(755,963863238788849750),(756,128107400544421),(759,62129588330544),(760,53332152868905),(761,126037453125510951858634804),(768,1819512527667970077),(769,1531277205324841037),(776,1878068121400131634),(786,801736402056486964),(790,16577429556),(799,118207835955252),(802,562996686356873245),(804,126035128835757662777286697),(807,1966225),(811,125358352932996),(823,97867877359668),(825,10134519862),(834,3099179116718851145732),(835,3481897),(836,1769950938648330244),(837,1787965337157812228),(838,67103315912816914985099409),(839,1751958533056086060),(840,1823994134176776196),(841,3318039),(842,1842008532686258180),(843,959351393092788276),(844,15385147558008749203476),(845,5192893613643884283948107495112744),(846,1441205211099373585),(847,7895963137011073335349),(848,563003285574426694),(849,4169459609947844509728),(851,3318025),(852,3350793),(853,193520556802127),(854,138552828133500),(855,3514641),(856,508967237542723601),(857,1769972931565568044),(858,3099179116718851170310),(859,125905423982644),(860,3186967),(862,1843383),(863,945856537599066259),(864,1153060608666992819),(865,3350807),(866,846779399838072843353612001286),(867,968391030490578996),(868,3350811),(869,3547421),(870,118209782268051),(872,3318049),(874,1724947383538425943),(876,1153060607525888052),(877,9298122869238288531511),(878,202864056565808),(881,3547433),(882,563012083076792400),(884,3547447),(885,124826092160020613624643610),(886,14352044320389790793794),(887,1783483730447679532),(888,136904768258100),(889,1819512527466643500),(890,1842030525603495980),(891,32039670540121858879045636),(893,1026921331629785140),(894,139100503121972),(897,3547445),(898,508936998019768340),(900,436896996302168086),(903,508966138299318320),(904,14942340130748496445506),(905,954848891298914397),(907,1031444175731146949),(913,3547457),(914,3318109),(918,8302025742196046700677),(919,136904097587413),(920,1499169),(922,37783027477041820805316652),(923,80273342496875),(924,14610298737421724516418),(925,860285397040857140),(926,1026900988382969956),(927,954843394345042004),(928,1134987379439861884),(929,131951194325124),(930,2271892347914856037619194541916176),(931,1031441426817859781),(933,1139547610023682263),(934,12617670708),(936,9445746396615687274524),(938,136354543165644),(940,8153897781426362236960),(942,3449189),(944,963850593599782998),(945,819735405523927094),(946,1008886589873487968),(948,1531279404482338836),(949,15385147566804842225684),(950,95668854300724),(952,14021056788619625930829),(957,3514721),(958,1878056576125411364),(961,15385071001765033975876),(963,3481957),(964,1031427681043161140),(965,70617752574672206583436846660133158978),(966,3726634145196720570376),(968,3449191),(969,3481959),(973,2271899778577775274351287710793772),(974,968378385771675814),(975,15385039458423552778281),(979,3481969),(980,783716505988866100),(983,1153060607593504956),(984,138548934582325),(985,68725181423645),(986,139103322153170),(987,309519165997544756919495245870),(988,9335043388883439165585),(990,4611965271844411719712),(991,136354073264332),(994,202317723697199),(996,227056735207462),(997,887309742778802308),(1004,454915245249708054),(1005,136351724003460),(1007,138555176222816),(1009,626463554157918757325051576452),(1015,37783433323425292444385340),(1019,1387154318989631524),(1020,8892267488468502978696),(1022,1139533865390080096),(1025,8782563164870165105533010263318560),(1031,2515281262251981731506388558430236),(1035,237502900961340),(1036,16577232948),(1037,139099228053556),(1039,1044961021926613044),(1042,29318960121565953266982929),(1043,123709353918621),(1044,226506979524625),(1045,9335137992516515299383),(1046,563012079989522473),(1047,1153058409173819444),(1049,210021687181425),(1051,4612122919271846379549),(1052,8449599697538059485390),(1053,139102516387892),(1054,563012082606768176),(1055,1761437),(1056,136905372737751),(1057,1153045214363558048),(1058,1153060607123661005),(1059,123709488275613),(1060,1108003719927357575),(1061,1842040974185308206),(1062,1950092727203307558),(1065,139098758209588),(1071,68727060865094),(1075,68010121075104611535298600),(1076,1139528367697264668),(1077,1657393389933207569),(1078,140754199806004),(1079,454896001514602537),(1080,55011880739633654970171446),(1081,454910295165706260),(1082,1387177408398270484),(1083,1843415),(1084,7785255670216062550161),(1085,76473745681695617137836085),(1086,1135044011402985687),(1087,382836208453361693),(1088,1441205210763829265),(1094,1531292599561445461),(1099,1031427677754368052),(1101,100616656429108),(1103,13023838211936069525533),(1105,9445818456959444811983),(1106,391858251719172103),(1107,22951977047),(1108,123709353640093),(1110,990909026882601092),(1112,136349240836228),(1113,14161313844),(1114,7858875987482875756561),(1119,210563859497047),(1126,277331515939669825596911108140),(1132,1139547611097506004),(1137,262463237744567271133242507268),(1142,115461003124883),(1144,10537279623),(1146,117110270566547),(1150,188022797295698),(1151,72541452815058969823707177),(1152,454911394811650089),(1153,126035128835760413234200628),(1154,8744788131264694026292),(1155,210015110283326),(1156,1153058408100069428),(1157,120960574332980),(1158,114860497212369227316109380),(1159,210013029818430),(1160,3416421),(1162,3383639),(1163,495449840583925815),(1164,423386198292217864),(1165,3383607),(1166,3416445),(1167,37782510954689810357551133),(1168,4612172460519766794272),(1169,77380144848956864553672879),(1170,210014909112382),(1171,1711498158918287413),(1173,14429905056),(1174,136348636864561),(1175,4612172462716038299684),(1176,2150158273491089234892741214019623),(1177,16846127317),(1178,309514329667058989345714642965),(1180,3383679),(1181,3137917),(1182,116558367064148),(1183,74357534913294642917408918),(1184,92368641335345),(1185,10921193150042557693988),(1186,1139547611097506012),(1187,15100723336),(1188,139104932864213),(1190,423371354012958752),(1191,4611965271844411670550),(1192,14228693133),(1193,765084727268989092659156451372),(1194,3137889),(1195,4501514514075646296096),(1196,732915817959602118987337768996),(1197,37783433282875301464260644),(1198,16644497504),(1199,102815344336948),(1200,120960574595205),(1201,3416405),(1202,139104395993301),(1203,8449599697538193727694),(1204,29319919527919614859722784),(1205,2892097),(1206,1445708813008764960),(1207,8117490718327281238161),(1208,12617924660),(1209,3449173),(1210,135255031472338),(1211,14765711573),(1212,93095700780472947628744754),(1213,210014908956727),(1214,616568497394401272894581293109),(1215,209464347869254),(1216,243207025469734916),(1217,2629943),(1218,855770251199168654),(1219,1860040526871846953),(1220,93702007797182400056147986),(1221,563003286044172317),(1222,210014103650355),(1223,3137905),(1224,68727060488245),(1225,247720521641369608),(1226,262470492037476332793191841836),(1227,17181909207),(1228,17181909175),(1229,9445818456959444689053),(1230,14899929286),(1231,108207937653510903764017262),(1232,563003283426680873),(1233,202317723607081),(1234,89469366052500624518725640),(1235,139102516822173),(1236,25636487227),(1237,2292174757216165572668443964325932),(1238,3416373),(1239,9445872508950931939516),(1240,9445872508949925167261),(1241,4612068869479382556701),(1242,136901949841555),(1243,1153045214429700129),(1244,76473745600614877771989046),(1245,10738499638),(1246,30528992889958886600376340),(1247,29319845709414273399390228),(1248,123709488275639),(1249,115456917202138919411925036),(1250,2213848007116409045024),(1251,3514709),(1252,1441255792191021088),(1253,139104932995241),(1254,123705595445384),(1255,15101255878),(1256,3383655),(1257,2941285),(1258,210013231210558),(1259,116010759012502),(1260,14698586269),(1261,15384967400829514850324),(1263,4169459609949992108080),(1264,1108003719927300246),(1265,1333127615799959588),(1266,14429716625),(1267,824251100919676968),(1268,5755947152634022387765),(1269,14020088513048997437500),(1270,1135044011402911841),(1271,13429734148748914237484),(1273,1139528367697362984),(1275,1711436584387518493),(1276,208915598639164),(1277,4612100382582146220070),(1278,170427993702438),(1280,270246217567748128),(1281,1139536061325410391),(1282,563000535117430816),(1283,819740898182479925),(1284,12987070831177568526416),(1285,4706086072894101286239884812894240),(1286,2287580933617575141384),(1287,8892375591354717569198),(1288,4169459609947844452384),(1289,117112082825309),(1290,3578916077419572281373),(1291,139104865665236),(1292,3449175),(1293,1724930340168572998),(1294,1724930340168548422),(1295,3449161),(1297,3579082725450534092808),(1298,3579091732649788833800),(1299,4501428926438655279142),(1300,188022327238678),(1301,8302030245798761267240),(1302,10738606215),(1303,8744801622820511883400),(1305,3449129),(1306,14429692049),(1307,1657386792527724585),(1309,37783433305411993916112928),(1310,37783433305410893599178784),(1311,1387141674270367780),(1312,594254744318996217663616000021),(1314,1540284404713799750),(1315,14020966716627682312237),(1316,139102919516317),(1317,122113314174696520581120029),(1318,3579051200253008257044),(1319,1396149973036736550),(1320,1139514621251829917),(1321,233650919079944),(1322,13134536681430517702697),(1323,4501442454832206561312),(1324,8191174119527472611470),(1325,1134999475543580712),(1326,74356280534697629862477956),(1327,3514711),(1329,10920927384338698674214),(1330,131956026753228),(1332,170427993727014),(1334,963856090553565245),(1335,34155733495845924578508832),(1337,1121518367436087431),(1338,194067963543584),(1339,549499634457174063),(1340,1531274456545656883),(1341,72845418421586525401784460),(1342,138551150108828),(1343,563017030140674077),(1344,11806479219254102499369),(1345,270246217769025556),(1347,4612235516959112167456),(1348,1139536064413335652),(1349,1585320401457242144),(1350,117110606135348),(1351,14020088513050473570349),(1352,563012082607071317),(1353,4888615376302194322883018631553160),(1354,1585320400853245984),(1355,135254628819094),(1356,1121496924475981986),(1357,1531279404817883156),(1358,1531279404817883218),(1359,1441214007326769193),(1362,210014304952407),(1363,170429872791590),(1364,126034427818946618084982790),(1365,1026920776303419446),(1366,1139542661952815261),(1367,2287662006658413101076),(1369,3099219652963989602310),(1370,3579082725450399875080),(1372,262463237744544753136515039236),(1373,14647106643980540108804),(1374,1121528813736173783),(1375,1153045214095057056),(1376,563012082002665504),(1377,15385147558010427047996),(1378,9298185933927796490294),(1379,34156139337732942207516704),(1380,34155881083315910609518624),(1381,1139542661952872654),(1382,61147003104704680988952183158996320300),(1383,8265145765950108827744),(1384,1153060607929049303),(1385,8302025743298712567953),(1387,3481929),(1388,391859901388996628),(1389,131952670531624),(1390,1878051627853185044),(1393,563012082607046716),(1394,89462503116037843205660678),(1395,195720318328917),(1396,114859316620747407909888029),(1397,227056735150142),(1398,6715317457704702353462),(1399,14295908445),(1400,1135028614817218715),(1401,563000534983172128),(1402,1711436586065690677),(1403,10920927384338228887560),(1404,1108003719927218271),(1405,990895282853224595),(1406,9445818456958840709280),(1407,122060555919507),(1409,125908847075461),(1410,963862685744357416),(1412,945853788819996819),(1413,3099179117818564100100),(1414,3579082725449997352992),(1415,9187564039927376830671),(1416,12282232968),(1417,3578947602616963858461),(1420,119860794851527),(1421,76473745654672370307825840),(1422,14430150861),(1423,10067517576),(1424,1228833),(1426,122060220833975),(1428,1121528813736091831),(1429,1441220603456757777),(1430,11363757328498919055401),(1431,136901949841586),(1432,210015110283319),(1433,1720443783642538039),(1434,2287643989510319243286),(1435,1720437186572705854),(1436,309517049860838085356178350126),(1438,140754200436965),(1439,1080956275854598184),(1440,76473708756679523212951740),(1441,14430150852),(1442,4612194984565083340848),(1443,175932665479228),(1445,210013029621815),(1446,4612235505416387600413),(1448,1860047125082587158),(1449,7785350250207089180806),(1450,122060220711091),(1451,210014909112414),(1454,122060220784775),(1455,1607853794636169276),(1457,1139528367697477686),(1458,9445818456959444705440),(1463,3984951637364395507720),(1464,136905372770529),(1465,4095582550115855319084),(1466,227055460081702),(1467,136905372737719),(1468,117107787350148),(1469,563012082606669862),(1470,7047444454062500708488),(1472,1860087261485056087),(1474,1108001519562055830),(1476,37783470270965980770877486),(1479,1153045213624926303),(1480,1153045210403168337),(1481,1153045214095081632),(1483,9445818456958974943392),(1484,1589824000480419869),(1488,131955623321684),(1489,131955757547591),(1490,563003285574426679),(1495,1711436586065502237),(1499,495447640218402848),(1501,508954589870039048),(1502,196819964174374),(1504,202317723697200),(1505,131951059410985),(1510,8117414159882596360325),(1511,196819360079910),(1516,495449841389256742),(1519,117112082342021),(1520,135803981529221),(1521,1499296),(1522,1135007172124975158),(1523,4612122900580283072550),(1525,1135032458745126981),(1529,16712007895),(1530,1477242806694608904),(1536,1441214007192395808),(1543,307042076661112988414421516332),(1544,4612122919274463871008),(1545,436899197338763296),(1547,1531277205727518788),(1550,1612342547366469673),(1551,15100878983),(1552,136354408882380),(1554,196820165500998),(1558,136905372795105),(1561,208915598639163),(1562,136353871487108),(1563,1720550987703746607),(1564,108210962374533060286029861),(1565,210013029539887),(1572,136903627292819),(1573,196819158228999),(1574,13209454077727453339680),(1575,195720318328900),(1577,25636462686),(1578,7748142940296344128765738736795692),(1579,136905372737705),(1582,623994625845600194305648066696),(1583,175930249535520),(1584,108312969494662),(1585,1333088032240345093),(1587,14094897793815267631136),(1590,118207567093831),(1592,210014103388219),(1593,9335137996365948010660),(1594,8892262985418631422092),(1595,1819512527466668073),(1596,981902380337037398),(1597,549490835746947104),(1598,210015110439006),(1599,1139547059999326365),(1600,1117010918779699332),(1604,13208868674100882423846),(1605,125358621474948),(1606,15302566035),(1612,2941239),(1614,14942340134597927993410),(1615,14610298741271156064322),(1619,1441214007326769197),(1620,3726557585103036686344),(1621,12987070831177568526368),(1622,1585335794821480477),(1623,9297978721614351212598),(1625,309517049676330112222436499502),(1627,1589797059492626440),(1628,1441220607819104301),(1629,29319919527918515347783700),(1631,14056927951404959309865),(1634,8117490733720645378193),(1637,1135044011805769952),(1638,194072191680574),(1639,1603350193599430733),(1642,136355080077353),(1644,170427993702447),(1647,7674638256168252850309),(1648,4612140932572992127036),(1649,1139547060267884750),(1651,139104933036257),(1653,9335178533710866424028),(1654,139104932864183),(1655,139103322153156),(1660,123314344747336099095494722),(1662,3579091736498750619656),(1663,135252212596871),(1664,29319919527919614859411478),(1667,4612122919272450531357),(1669,10738606213),(1671,139104933036273),(1672,1603336997244936233),(1674,9076766473647060861062),(1678,1187975),(1679,196820165476431),(1680,210014304976958),(1681,34156213124709237045723168),(1683,66796730625444760787353622),(1685,1310855),(1686,1761440),(1688,120960977641668),(1689,136901480038575),(1690,454915245585653845),(1692,1139547611433148645),(1693,87970997739653),(1694,1108003720128938134),(1697,188022797295638),(1701,4058725100662469214230),(1704,1724940787072729168),(1712,562997787882020919),(1717,1387141674270367764),(1718,135254830145746),(1721,11342708869),(1727,14765695123),(1729,140752589668572),(1731,4612181467719021535264),(1732,136904567087273),(1734,1013431976714698897),(1736,34156213174253781957345348),(1737,4058720597062372016160),(1740,170427993702422),(1741,1108007568822427783),(1742,196820165501015),(1744,1441205211233746973),(1745,170427993726998),(1746,1387155418031472669),(1747,3579082718850914066440),(1748,549711270947254737214635131022),(1749,14429716616),(1750,197370726719589),(1751,633901773527669423098173849757),(1752,9335178530960543547549),(1753,1950091627557437460),(1754,15100780680),(1758,140752589668560),(1759,202317723713553),(1761,15101288661),(1762,1761416),(1763,1333157302144147464),(1765,1107986124788383891),(1766,16712007863),(1771,126035018141776923609833493),(1772,1139547611433148648),(1776,13221675141),(1777,136905708413097),(1778,136905372393641),(1780,136905372770487),(1781,762645420148287538240942415892),(1782,1384593),(1784,122060220711095),(1788,1603336999258464292),(1789,2150158270771006118239627001348102),(1793,139104932864215),(1794,139103322169557),(1795,68726859505751),(1801,67073900716079),(1803,1657386792662081584),(1804,193520556802065),(1811,196819964174423),(1812,188022327492630),(1814,14315123789751604518916),(1815,14429716627),(1816,131951059804241),(1818,123155436830816),(1819,563003283426680870),(1824,61147003104704680988997221355635703874),(1827,262472003526792244406432153644),(1831,1139547611097530583),(1832,139104932995287),(1833,9482747966750479745108),(1834,1139547611097129129),(1843,92919269867665),(1848,262470492037476332790507159556),(1853,11363649242107862130708),(1855,562997787881807901),(1856,122060220399751),(1857,2150173130585465956269840052797468),(1860,139104932995255),(1861,222108462866476),(1864,1396149973036736553),(1866,210015110438974),(1869,9150670551779823460556),(1870,1013409981783261212),(1873,454914145738465321),(1874,180325746081860),(1881,62128245579784),(1890,10773132750418941878293),(1892,15385147574503235821645),(1893,1842030525804879918),(1894,227055460081726),(1895,176477925204030),(1898,1603336998385786921),(1901,9076766473645383286951),(1908,13208692997978602389567),(1909,479138177930515798609600180125229056884768),(1913,1860038328989442089),(1916,1531274456545263621),(1917,1441205211233591313),(1921,1657386791655301168),(1923,1711436586065633325),(1931,11363649242107258052628),(1935,210023566155870),(1936,14094924861596077269086),(1939,1333091880732368901),(1940,1387137825308483604),(1944,119688268305299409180672066),(1950,1477228511097069575),(1951,1612349144436236329),(1954,89467521238471766490513416),(1956,195720251220053),(1957,981897982156128310),(1962,67103426489689768914469006),(1963,1819512527668027438),(1966,1540278906819895303),(1967,195719848296484),(1969,10805313564),(1970,10804756496),(1972,1499293),(1973,92369781587996),(1974,6494042131851214160008),(1978,105015642783906),(1983,32039855016569794759639046),(1987,1878056575655624781),(1991,1000371018179327175831755505717),(1997,945814603091547716935980892204),(1998,762659319474213650280250245124),(2001,2150170652891482066175843270770732),(2003,16644235396),(2004,1117016417277452433),(2011,33551012250549086975377461)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695783 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xad635b85e70785 0x19dc30a88d31322 0x233c31b8635110a 0x6a462b85791b12) (w 0x1fa2060c8d10182 0x282c0e1817108c2 0x30446382991c6e 0x23442bd863b068a)) (q (w 0x6a632588d1056a 0x18d215ac9350711 0x23442bd81a90c2a 0xad625f82b48353) (w 0xd7a1e1cde311a1 0x1db40b88a6d080e 0x9ac14782850fd2 0x15566f687e888c3))) (q (q (w 0xdf448187751c32 0x192c34081a91192 0x322a2efc0c1118e 0x185c2ef88b70cde) (w 0x1a040d483c30c32 0x22da2efc64b0182 0x231c2ef8aef097e 0x30434083c30c2e)) (q (w 0x35cc64545df8c96 0xad436d88b702ea 0x6a41e186170bbe 0x192c06088c70d02) (w 0x264429988ce8353 0x185c2f442b591a2 0xf0e319863710da 0x1e42fd8a2f0b81)))) (q (q (q (w 0x386433687e90b86 0x15ec23087750f9a 0x10c1be88cf1206 0x22dc41784bf1192) (w 0x18ec0d482b50786 0x231c32588d1068a 0x117c64540438182 0xad61a282ec8353)) (q (w 0x118614081710d45 0xd1406088c70aaa 0x234c4e588cf0b8a 0x2342021c04311a2) (w 0x14ce02188851bca 0x1f0c3d3886b0aa9 0x233c2cc83190caa 0x22146c488c90a66))) (q (q (w 0x1fa22e0c8d10086 0x131c40381bf116a 0x233c54888b70b82 0x30446383190a66) (w 0x10c4428d891192 0x269c2df41bf91a2 0x3bc12989d706be 0x26a41cf81c303aa)) (q (w 0x274449c8c25177a 0x36fc3d687a10e46 0x231c465828102e2 0x17140fb854503ca) (w 0x39546c488c9119e 0x221446881bf11a6 0x94e2aa80c10086 0x399c0c08d7306e9))))) (q (q (q (q (w 0x5d42f3811086bf 0x1ac427c8aff01de 0x1304403835f0fd2 0x34c5264533895e) (w 0x1943f4835f100e 0x94c45b837d0a66 0x395446784350b8a 0x362446481bf11a6)) (q (w 0x234406088c71196 0xe12032c043110a 0x19444d81bf86ea 0x234402188850c52) (w 0x94e3c38f5e80cb 0x38621afc6751679 0x2cac390877b098e 0x1fa413d8175100e))) (q (q (w 0x231c032885702f6 0x18a444243758182 0x9ec0b482d3044a 0x1a4468837511a6) (w 0x19442b817b0fd2 0x1e9c2e2852e85a7 0xc5c34e85338e3e 0x19442b8175100e)) (q (w 0x231c0bd87e9086e 0xb4c1af88cf0182 0x1556468837511a6 0x14ce467853310ad) (w 0x66c0e583331109 0x7d642b81f5134a 0x17b41f282570b59 0x1abc3d680a50146)))) (q (q (q (w 0xc2c0fa86e70dc6 0x3bec1b1831b05e2 0x233c42b827b0a66 0xb4c2a3835f0aaa) (w 0x231c4688069086e 0x5a403288570182 0x5ec3f48175100e 0xb8a051c37511a6)) (q (w 0x1eb419e86e31b8e 0x1714297846101de 0x10dc032885700d2 0x233a052c0c1118e) (w 0x18a405281f59a1e 0x3a2446840a591a2 0xcf44da845684af 0x233c2e286a301de))) (q (q (w 0x231c05287e904ae 0x29646880a30182 0x215c052827d03e9 0x296468862900ca) (w 0x28b45a986bf0ec1 0x3bc05180651062 0x5c440387e90612 0x30446380a502de)) (q (w 0x15d443d897c814b 0x1a1c3c9822d1192 0x29a4214870b119e 0x234405288850396) (w 0x234a052c06510ae 0x30446380a50d3e 0x130c19c40a580ca 0x19405186330c32)))))) (q (q (q (q (q (w 0x294469867506be 0x22da0fac8cf11a2 0x231c25784bf0916 0x95e46880650182) (w 0x41c03d8a7b18f1 0x34ac16784f1028e 0x2764245810d0226 0x19441888b7151a)) (q (w 0x26520a3c8d10146 0x183c14f82750c06 0x2f9c4ea859303de 0x24e44b981cb068a) (w 0x1eec3e088850dc6 0x27e41258d330f8e 0x25c40cd830b065e 0x226441888cb058e))) (q (q (w 0x95c31d806510ae 0x30446388d1014a 0x2a541ac81ee859f 0x2dcc343877b0336) (w 0x13f4385870d0596 0x27f4185831d0622 0xd145f38a2707b6 0xa5c15288850396)) (q (w 0x22640a3863b059e 0x231c0fa88cf014a 0x51e03288570182 0xa9444281cb1401) (w 0x19442b80a5052e 0x201c0b781f514da 0xb3e06088c7028e 0x29405184c30df5)))) (q (q (q (w 0x107c1ee42d380ca 0x192c468862905a6 0xb3c0a381f5014a 0xb3c5798884859f) (w 0x51c4038a6d02de 0x7d412b80c1118e 0x28c0864147814a 0x176405280a311fe)) (q (w 0x1944428857028e 0x130a032c885068a 0x29403282a50146 0x2940328629037e) (w 0xca44b8406591a2 0x29616e870a8147 0x51e0e5841b1d21 0x12120dfc2a904c9))) (q (q (w 0x17b20fac65b1246 0x7c4314257981e 0x3632167c85904cb 0x1a52169c7dd084a) (w 0x2d2c37942dd8082 0x14541eb42f18d22 0x145c16f84768613 0xc76431845b0952)) (q (w 0x385c3ee826b0155 0x30944e887a11b7e 0x3944430432f8b8a 0x1c5c1f4885b065e) (w 0xe9c23a804f07e6 0x145c184885905be 0xe5422d85110a2a 0x35b4431831d0686))))) (q (q (q (q (w 0xc26431862708b6 0x2164288872f10c5 0xc26431830906a2 0x1c0c4a987c7151d) (w 0x12bc245431d8c76 0x12ac3e6891d0ca6 0x171431d884f1322 0x360a197c6bd10c6)) (q (w 0x36f219cc8630cf6 0x19ec19c8a2b087e 0xcbe431832f10c2 0x296c18c84e70915) (w 0xcbe3258863065e 0xe433b84e51b05 0x6e2197c863065e 0xce633a862f0aea))) (q (q (w 0x18a419c84b510c1 0xc2442b8863003e 0x215a1afc32f10b2 0xcbc42c8309015a) (w 0x33c0d382f0815b 0x1c645418b131272 0x368406e80df00b2 0xc5c179829910b6)) (q (w 0x19d419c890910f6 0x213c17580ad10c2 0x21740b78b0506be 0x7c184885710a2) (w 0x166431832f10b2 0x216418484b510ad 0xc0443040ad865e 0x13cc1848857015a)))) (q (q (q (w 0x216400f80590ff6 0x216202cc863065e 0xc2442b84b51292 0x10742fc40ad90c6) (w 0x16bc4a282df0822 0x218433a80590aea 0x215c0dc8863015a 0x2ba436240ad8612)) (q (w 0x247450c8d6b057a 0x1f343e781d30e06 0x18ec4838a270faa 0x215c232885d05d6) (w 0xc6402c84f90612 0x213c14c80ad10ca 0xb7e43189991212 0x216416f867b167d))) (q (q (w 0x16427c80ad003e 0x166431830910ae 0x22c0808295067d 0x144400a81670a72) (w 0x1f74313818515a6 0x10346df885710c6 0x21643e887a70b8a 0x27e426687fb097e)) (q (w 0x215463e87cd123a 0x34ac44b401580b2 0xc2c52d83190306 0x192c00f8859002a) (w 0x274403f401590c6 0x40c19e8b570c0a 0x215c2e2867105d6 0xaf411a85e480ff))))))) (q (q (q (q (q (q (w 0x432056c31504f2 0x1fc37c8da51ed6 0xcf417581030716 0x17145ab86710c12) (w 0x2154029885710c6 0x77476d407f80b2 0x189c17182e70c46 0x16442a805310ae)) (q (w 0x279a080c01510c6 0x59e02c885500a6 0x15ac0eac04903a9 0x180c56641dd97b2) (w 0x182c6768859086a 0x21942e2885d03ba 0x258c02c885510c6 0x1e9c3e787910f9a))) (q (q (w 0xb442a3807f0fa2 0x10d4398895683bb 0xb7e4318ced10b2 0x121411381bb0665) (w 0x190c16f41bb891a 0x199431c82de85e3 0x9cc2cb835b0616 0xcf417881dd0f8a)) (q (w 0x1f5439181670202 0x219403f87d10f4e 0xa5c5974101802a 0xcf4081838b015a) (w 0x9e42f2823706b6 0x215c43185c50202 0x1e9c3ea87030e46 0x2154029807f0fa2)))) (q (q (q (w 0xd6a056c01500b2 0x40613c85e5046e 0x14a42608a350ff5 0x1f7470b83590bc2) (w 0x199c33b8859094e 0x215402988570b2e 0x59e185886500b2 0x216433b81870a81)) (q (w 0x17942128941086a 0x59e43281670bc6 0xd744a0816913c9 0x14c42b816706b6) (w 0xbac391805910aa 0x1f4c3d3877b015a 0x171403f87d50fa2 0x216200ac01510c6))) (q (q (w 0x21844a2801f16e2 0x216200ac863002a 0x2822056cabd06a2 0xa5c4fe4167886a) (w 0x2c64a880b083bb 0xb7e03680f50211 0x1bd467c83c70569 0x16442a885110ba)) (q (w 0x8dc36e8e1685e3 0x8de2e282f104f2 0x182416b80db0925 0x24e427584ab072a) (w 0x178c3d687a10dd2 0x213c43182eb046e 0x2a5211bc4350b8a 0x16c11b42d7878e))))) (q (q (q (q (w 0xbc627c8503046f 0x189c19f8249074d 0xcf44cf82ea8493 0x17144e884eb05d7) (w 0x1f740bf819285e7 0x22c17987a11b7e 0x13e41fd84030492 0x219a0c9c6270b8a)) (q (w 0x5fc24e853915a6 0x216423f84f90a12 0x1f7411786b30ede 0x21746df85eb0bc6) (w 0x14ec1858b4682ff 0x219431c86770cc6 0x1c8c2e28e950cda 0xbac3d089390f5a))) (q (q (w 0x189c2e287a113a2 0x36fc169817e85d7 0x2164431819305d6 0x171400a84f905e2) (w 0x19dc52d835c82ff 0x14e429b8169030a 0x1104124808a830b 0x36fc3ee8185088e)) (q (w 0x1f4439187a710c6 0xd042e28c710faa 0x1dec16b8e40830b 0x26a43e887d30f4e) (w 0x140c431801f0c96 0x61442c843509fa 0x13e402c885510a2 0xe544ce41858b8a)))) (q (q (q (w 0x9cc70b87a109d6 0x13e40c9c5c5068e 0x36fc16985ea85af 0x13e443182eb04e6) (w 0x5fc16b88590b8a 0x5fe00a8547030a 0xec2056c9450159 0xb820c2c379085a)) (q (w 0x155c58c42d381a6 0xb5e30e84910a6e 0x5fc43080ad10c5 0x21641238854815b) (w 0x1644f98863003e 0x1eda0bfc0ad10ae 0x218456d86e51352 0x14ec29c867b084a))) (q (q (w 0x1c8c49c8c3702fa 0x133432987c70f76 0x18ec0bf87fb14b6 0x7c42c85050a0e) (w 0x215c4f9805310c6 0x214400a84f9015a 0x1eea00ac05910aa 0x18ec5d7800115d6)) (q (w 0x16442a80531cfe 0x118c1a18f548003 0x12644ba80f1139e 0x1fec00088570c4e) (w 0x922000cb7110c2 0x136c42b40ad879a 0x2a0a0bfcb710a22 0x5f40004249862e)))))) (q (q (q (q (q (w 0xd0c0b2400182fe 0x6000886282ff 0x1f744a084390291 0x218c55e886113ca) (w 0x60c00a84ed10ca 0x91c43141498002 0x215a123c05910aa 0x600082470292)) (q (w 0x18ac23180fd0935 0xd2c0e78a4e8293 0x2164325826485d7 0x64c11b42f18002) (w 0x1fc2e284f91352 0x14c42b87731272 0x215a03fc05910aa 0x1fc2968053078e))) (q (q (w 0x138427a808b07f6 0x5425782f110ca 0x216402c8855086a 0x54a03fc8630002) (w 0x15d4727408b843a 0x215c03f886110c6 0x219402c885500a6 0x13e402d407f85e2)) (q (w 0x2e645418527109e 0x1fec069816f062e 0x12bc03f805910aa 0x215c0008859002a) (w 0x16442a82f100a6 0xf1c15a884e80b7 0x12bc428885d0dfa 0xf7203fc05910aa)))) (q (q (q (w 0xad4176884f067a 0x218403f87fb02de 0x12bc428885d1a72 0x21940008859002a) (w 0x14c42b862700b6 0x218c02c885505e2 0x5612c80528003 0x171430388330b01)) (q (w 0xffc0c8806a80b7 0x87434487390d4a 0x12f41d88041019a 0x10621a8c1717ea) (w 0x42ec857f17e5 0x3944132407f90c6 0x54e431807f10c2 0x14440bc899b0d35))) (q (q (w 0x2b403f88610cf6 0x1fe431815310b2 0xb3c03f824710ad 0x1fe02c807f13e6) (w 0x11440008ce110b5 0x14c266802914b6 0x1fc3fd805910aa 0x1645f9885680b3)) (q (w 0x215a000c0010afe 0x1fe00080591082 0x19d402c899710ad 0x403f8859003e) (w 0x13a44d7400190c6 0x1666a188d0803f 0x1efa03fc0291055 0x3d2447041538a16))))) (q (q (q (q (w 0x35fc60f837282f3 0x64e27284771216 0x5f4261893d0219 0x64c50b8ce70c32) (w 0x64e0218029001e 0x1f441ae8ecb0acd 0x7443c987190f42 0x36742e28aeb0a0e)) (q (w 0x141a2840d0852 0x239c47b88ef05a2 0x10944d483d2843b 0x1e4c3d085390fa2) (w 0x13e4283850503a2 0x10a46ce85c515d6 0x8740b48345081a 0xb44002896511ee))) (q (q (w 0x10c4a488e709ca 0x6b43f341938326 0x5f4043853f1b7e 0x103457584f90f42) (w 0xa446083451742 0x315c50b86770086 0x2302021c193142e 0x6e403f8a03076a)) (q (w 0x10c00080c10052 0x11f43e584d88087 0x1fe1e7847712c2 0x6e2043c965142d) (w 0x94c3a740c180f2 0x198a0c9ca9b06fa 0x14a0d6c66107ea 0x1bc458421d974a)))) (q (q (q (w 0x3a0a037c00100ea 0x3c1c2e789c30a02 0x98a03ac63b1c4e 0x8de2e289d11272) (w 0x27aa123c7890001 0x1a450642538c7a 0xec401082dc84b3 0x32bc44142638776)) (q (w 0x1c4c236881484cb 0xb3e5768882856b 0xb764b1891d1219 0x12ea176c40d11a1) (w 0x247476489f90512 0xa6422883190c76 0xeca144c0cd01aa 0x3dfc0b98431013a))) (q (q (w 0x141424086cf0e72 0x368c7ae897b1576 0x1d5c3e6835d06b6 0xa2438d87070e56) (w 0x114418c80d5019a 0x35845d2863b169a 0x2bd452389ee813b 0x1f1c3cc858508de)) (q (w 0x1c0c37689c70e36 0x12dc2648701135a 0x2741c48d6b09a6 0x114418c863b1ac2) (w 0x1f9c01487e8813b 0x157c30d86608513 0xbc62d785750cea 0x14bc17e88030f59)))))))) (q (q (q (q (q (q (q (w 0xc1c65d42f384fa 0xc1e6a8866c8603 0xef2024c049076d 0x834000430982f6) (w 0x6de0db8000841b 0xb1a197c62312e1 0x326460e43398552 0xd2e07b848c867f)) (q (w 0xd461be8437137d 0x43c027832f092d 0x8dc3d0404f81ea 0xd7e30f8970865f) (w 0x34ac089802f0e85 0x1fac13f8bba86eb 0x2e84703427f91b6 0xf1e21988c2874f))) (q (q (w 0x8b2038c0710001 0x3b54128878113a2 0x3ae0758c4884a3 0x5a104c2090001) (w 0x2b3a1e6c4ef09ba 0x9d437a43d38a2e 0x3b2c1ae83630682 0x9c585436384da)) (q (w 0xf5e0b587f2804f 0xfbc0cd8f751e89 0x21a21eec2a5079e 0x19e400f43e59292) (w 0x34ec16f8762803f 0xfa60788aff0302 0x34ea16fc18105bd 0xfd607883f38302)))) (q (q (q (w 0x52c1fa811b0ec5 0x3d2c042818105be 0x52e1f48a490a2e 0x1d8c1c681590371) (w 0x269c6bf847d10f2 0x604410888516c6 0xdba0a5c14b11e2 0x2de43f14159801e)) (q (w 0xf2c1e2874107a2 0x145c5ae41b9801e 0xf1620883ea86df 0x14a1e8c51107a5) (w 0xbbc02943d38d42 0xf9670183e485df 0x14a1f4cb4d00a5 0x18a467f43eb9956))) (q (q (w 0xffe2c388cc87eb 0x542201c1870e59 0x174453b41518632 0xe8e0e983a28823) (w 0x14a20dc5870f35 0xc643b5441d9ac2 0x10c618c84d2883f 0x21e221cc63b186d)) (q (w 0x10ec25044578302 0x7d632e81f48877 0xb5a117c22f0a99 0x9ec41242d78c26) (w 0x2b9c3268dd688c3 0x400e85450272 0x1d6c3c98ad71872 0x3d7c56c854702f2))))) (q (q (q (q (w 0x114471487571222 0x200ec37d00a6 0xa2c00041398af6 0x6c60d8800082f3) (w 0x2145c5790001 0xa3c000446d8aee 0xa161428000851f 0x2141c2830001)) (q (w 0x1e400041ff83fe 0x1de03b800080f3 0x20dac1b50001 0x75c00041fb83f6) (w 0x7660ec800083af 0x20d9c1b30001 0x76c00042018402 0x816102800083b7))) (q (q (w 0x2101c2030001 0x81c000420b8416 0x7860f281e08003 0xa420e0c1e50381) (w 0x7942bf420783ca 0x1ee0f2807a8523 0x37e20f2c5870811 0x10262a28bcf13a6)) (q (w 0x25c223ac06311c5 0x4e46164481854a 0x1d8c10e87608917 0x1cfc09c8dcd17e6) (w 0x3c0ac837308f2 0x1d0c458848b0eca 0x12461cd83d2891b 0x2fcc3b1812d0ec1)))) (q (q (q (w 0x11e439f84bf1b9a 0x1d0c31b867b0eca 0x3c1b981b902b2 0x694345412d9162) (w 0x102401683a31e62 0xdc43b084511d46 0xd9431d84710b9e 0x1cf42a281b90e6e)) (q (w 0x1cfc3a1812d0aea 0x3c1b9815908f2 0xb6458848d0396 0x3a8c5bb84bf0ec9) (w 0xdc401687610ec6 0x5640dc84790e7e 0x1cf4246800f06e6 0x1d0c458812d0aea))) (q (q (w 0x362096c1db005b 0x140c67c40d9851e 0x89a0acc52d0a56 0xe720d2c179050a) (w 0x30d408441b984fa 0x11843f98181055e 0x1df43cf84af0616 0x204c0d1837d11ba)) (q (w 0x298a157c87301a6 0x1b8455c8af708ea 0x23bc066830d062a 0x7c21b2c87301aa) (w 0x1cac37080630092 0x1bfc3fb8a9c8093 0x33e468887870e9e 0x12443981890732)))))) (q (q (q (q (q (w 0x23bc1b2837d0346 0x295415e4371827e 0x1d4c3a787030f0e 0x109c37b8cf908d6) (w 0x6241b883b1030a 0x4fc39583650092 0x3540d1837d11de 0x1e5404d404990e6)) (q (w 0x372c01643658fa6 0x7ee03b807103f6 0xb20a9c50f02a5 0x4600d80170022) (w 0x6e0ed87db05c5 0xb21b8cd431109 0xe5404d437380e2 0xc54653439d89f2))) (q (q (w 0x102603c81108747 0x3ce07980e90059 0x3b607680e70059 0xcf474889831501) (w 0x12361458bf288eb 0x188c22f83f50059 0x12760da83ce8937 0x34f2250c077021d)) (q (w 0xe345a144a79a2a 0x13e40e18c888953 0x274449c8f210baa 0x5fc24944c38b8a) (w 0xcfe19f8e9082ff 0x24e46908c6d09d5 0x136e09c863689a7 0x6dc37844e18cea)))) (q (q (q (w 0x13b61458dcc89d3 0x17a2284c1b50595 0x14566e683cf0936 0x129a294c4d30e31) (w 0x6dc16344a788b6 0x782299cc8d0552 0x3f436682e704c2 0x16ac28a40fd855a)) (q (w 0x3a40fd8dcc8a9b 0x18a403880770eca 0x12aa074c0ef021e 0x1e4c52f87d10562) (w 0xe6c11f85c50f2a 0x36c2a280e9110e 0x5a44a7881883f7 0x340058be118c2))) (q (q (w 0x185c1a28c8b08f2 0x4e4270863511be 0x221c06d81fb11b6 0xb2005c54701d2) (w 0x43c645807108be 0x3646a800b0942 0x237c75984e111b5 0x5ec02f84cf0fd6)) (q (w 0x38d4086810f1ec6 0x18d430b8479071a 0x221c46b800d0516 0x2f8471a41fb81d2) (w 0x2c46a828b0c6a 0x5a40fd400b821a 0xa2c274400b8016 0x2e005800d03f7))))) (q (q (q (q (w 0xc2c006c4cd0fdd 0x18ec086862d1ec6 0x236a158c8b90c6a 0x36c158813910be) (w 0xe6c0fd88d5003a 0x2c45c845100a6 0x38d403b81128563 0xac44d98f63021a)) (q (w 0x2c45c805308a2 0x822005c0e9110e 0x14a074c20d03c6 0x78e1a2809d813a) (w 0x1faa158c6290725 0x5a40bd805f1326 0x3e222fc10d021e 0x128c22f80db1452))) (q (q (w 0xac444381cb068a 0xbc2158c39b0016 0xb0446f830b0336 0xb0614c8875057e) (w 0x4bc51f81eb070d 0x1a543428f570e4e 0x17441608c630d22 0x2b5c3c987191e7e)) (q (w 0x37c06e89ad0d0e 0x3e4383870b1236 0x29a446a809d11b6 0x24041a284290532) (w 0xe6c46b889d0396 0x157c49388de81f3 0x150c30285751a72 0x5ec02f827e825f)))) (q (q (q (w 0x4bc077810d021e 0xac407c88870c52 0xd1c4d5412f8016 0x1f4454f85eb1352) (w 0x27443c987230f42 0x1714206823f0f2e 0x235c44e88db04fa 0x4bc11fcde903d7)) (q (w 0xac407c8887123a 0x8fc443412f8016 0xac4005819d01f2 0x9ec1ec8744847f) (w 0x15cc0f983b90b8a 0xefc0e680631e7a 0x182c24388fd0a0e 0x1d5c3c788a7047e))) (q (q (w 0x67409786e10e56 0xaf446a819b0342 0xe6c46b889d0442 0x4be00582b101f2) (w 0x8fe24d8b030521 0x26646e684770cea 0x237c40487fd09e6 0x4bc13fc319062e)) (q (w 0x2c15880f9110e 0x8a454c412f88fe 0x3e4443883503d6 0x183414b800b0562) (w 0x221c13f8de903d7 0x11fc00582b101f2 0xec03383be8583 0x70c0f080ff0f1a))))))) (q (q (q (q (q (q (w 0x18a40778d3305d2 0x2c15880f9110e 0xb0446a860f052e 0x5a460088da8077) (w 0x9fc4cc810d0cea 0x3bc4d6871b08fe 0x3e4443803b025e 0xc7207fc00b0562)) (q (w 0x73457242c18b8a 0x254c2b98b5104ea 0x1bfc34386f913a2 0x11a479e818885d3) (w 0xd8c3b3813109a2 0xba42e783c10dda 0x18ec4fc8af507c6 0x1f1c45380ff11be))) (q (q (w 0x1c0c48a8ad70e36 0x4bc37c86ff135a 0x235c44e827f0076 0x3e4443839b08fe) (w 0x6aa01dc00b0562 0x1a643e8866d07c6 0xcf4391891d083e 0x2cbc3cb878f0f26)) (q (w 0x68455c85d90ae2 0xa7414d81eb0346 0xafc16282970c1a 0xe6c46b889d1e52) (w 0xec00580f9110e 0x3fe15883190c76 0x1bac3b4812b00e9 0xe0420d8e8b0536)))) (q (q (q (w 0x1c4449c89d10736 0x2bd418c89f907c6 0x1d648a88a70c76 0x8a40ce827512b1) (w 0x173c03a8c5e8257 0xf8c09589530702 0x10e44fc8af501de 0x2b5c4e3871b0f8e)) (q (w 0x1c0c16089390d0e 0x1be437f8701135a 0x227431d831901fe 0x221c1cd88d7106a) (w 0xec00582b101f2 0x1d62178c0e8077 0x13aa07fc5c50879 0x4be2e289d11dd2))) (q (q (w 0x1b7c3d0812b01fd 0x71428280ef025e 0x236c2a3827d081a 0x26646e686750522) (w 0x3e4443803b11be 0x2274005839b0562 0x6dc1e7400b906a 0x3e600588dc8077)) (q (w 0x1dc10083390059 0x4e46ec40ff80e2 0x4be0e584288257 0x2d7c2d281a70a9d) (w 0x23520cec3230b4a 0x6c410641ab90e6 0x1360ec804d044e 0x17fa0f5c50f1145))))) (q (q (q (q (w 0x8062eb85b5040e 0x81e40a87b105a5 0x42026c04d0409 0x16dc2ff4205887e) (w 0x144c008427f888a 0x6cc2af42b19086 0x1dc01642c18b76 0xcca174c07105a7)) (q (w 0x4140fc42f18362 0xcc4178410583b6 0xbc607c88c683f3 0x102044c0890781) (w 0x11a4131404188d2 0xb4c106431d819a 0x1ea44af8285009a 0x1360db833908da))) (q (q (w 0x442142c0950021 0x39c17442d385d2 0xa9c16340e78226 0xcc615382768647) (w 0xb762cb837705b9 0x3312196c39f0659 0x66c4af43338302 0x70c130822703de)) (q (w 0xe065e6827683df 0xb221c3cf271df1 0xa4c71642c981ee 0x1b6036802c8527) (w 0x256a1dfc0631efd 0xc642a843d98632 0x196c02786c6883f 0x1374008442992ee)))) (q (q (q (w 0x21604280d8885f 0xc4a06cc3fb0021 0x1a108c2110836 0xe540a443138302) (w 0x52602f82e90772 0x3e721fdc0f70211 0x2ba21ec68b016a 0xa160bb8313050a)) (q (w 0x16342c484ab0aa5 0x117e22180108627 0xa161478007050a 0x52e449814b0fc1) (w 0xb9c15682e907f5 0x5241fd42ad8c56 0x19ac01f86708293 0xc547ba8dea807f))) (q (q (w 0xfa1fdc00f0452 0x145c34644878a3e 0x16e42dd8a4914ca 0x98452c449b801e) (w 0x12ae18e8f288943 0x145c0a082db0021 0xd3c049868d02be 0x5dc0818a51066a)) (q (w 0x9720a0c00f1492 0x110c04a816d0a2e 0x57e00781770206 0x147c0b6c36319f1) (w 0x12ac67c425d8a06 0x12f425885cf16e6 0x14841b183c085b7 0xee219ac4fd085a)))))) (q (q (q (q (q (w 0xcca1d8c3b1077e 0x504524801109ea 0x46405e414182be 0xe7c34a80e5053a) (w 0x10141dc837f08ce 0x1b0c36484b100d2 0xffa05ec437063a 0x385a072cb2d0442)) (q (w 0x2aba08cc5cd04de 0xfec4ca415f8536 0x1c6c2e6826f935a 0x1c44044820f0d46) (w 0x32742e5825486ff 0x8a42cb8e8b132a 0x75c52882270cca 0xb9c171861f0556))) (q (q (w 0x3c1a38341067a 0xee62818a6e8453 0x287c18e815f06fd 0x33e4388820f0e3a) (w 0x10d425e84b10772 0xb142a585ac86ff 0x9e413985e313b6 0x277c38187a706b2)) (q (w 0x172c3ea87cd0fa2 0x3b2a162c435166e 0x2244ef840b0b9a 0x12f425882c519f2) (w 0xeb61d682c58a3e 0x1dec1d680d50081 0xd643818963143e 0x1f543e687cf0fa6)))) (q (q (q (w 0x147c2e28d2113be 0x4fc23f82d10aa6 0xb442a9862b06fe 0xd66081813f08fe) (w 0x1f242e287a11c2d 0xb8c28f83570386 0x12bc1ac833d0452 0x18ac25e84b10c96)) (q (w 0x10d423f82d10aa6 0x2c42114c103027e 0x23dc075817505d2 0x3ac16942298452) (w 0x1021abc17501e2 0x258c50f80418ef6 0x35438d871d0e42 0x26542e686a286b3))) (q (q (w 0x263c189437f8112 0x5d46d5431386f6 0x57c382837e86f7 0xee4388820f06b2) (w 0xd6621a84bd0962 0x2d2c1868db30fa9 0xb1628f8299058a 0x1c344b18ad70081)) (q (w 0x11406a87070e16 0x2242020c359058a 0x1402080d586ae 0xd1406a404188fe) (w 0x192c23f83130082 0xd5c47b40418452 0x1e41bd40418082 0x26c406c899481ab))))) (q (q (q (q (w 0xa1206cc30b062a 0x1ebc06c417782ee 0x57c541830b01b3 0x3c1a281e90496) (w 0xd744c180448453 0xc3406c4045868a 0x3c0f4824b0616 0x364022822881b3)) (q (w 0x8a609c8e4e83d3 0x2edc3ea824d1099 0xd1428185d30ce2 0x109c5b98d92849b) (w 0xb167ab8995193a 0x2a0c18a834502be 0x7440528e128627 0x29614c8b7319b2))) (q (q (w 0xf40238a530e15 0x294189403d85d6 0x23bc541815f062a 0x12f40208229115e) (w 0x562023c3450962 0x26540ef84270efe 0x29618683151d96 0x1f5418e851d1875)) (q (w 0x1c2c3748b3515ae 0x62417581cf007a 0xae4052824d19f2 0x11fc0238469008a) (w 0x10411488af11de 0xf61a284b1097a 0x1fcc03c8a490509 0xf4022c16902e2)))) (q (q (q (w 0x8a444880410452 0x5d4156403d8082 0x9ba023c0f7067a 0xd74099871b0a06) (w 0x2960af88af11de 0x23bc05283150589 0x57c07b862b115e 0x14ac27c8148814b)) (q (w 0x1c743908a1f0ef6 0x1fcc21b827106c2 0x4ce023814102ea 0x8a401e8047014a) (w 0x29625884bd0082 0x287c3f984370639 0x3b2c1ae871d0282 0x364a0a4c8af11de))) (q (q (w 0x56628184270b9e 0x33e405281330291 0x23bc01e804702b2 0xf60208229115e) (w 0x1e5c3ea8c671899 0x11401e40478efe 0x230a01ec0410452 0x83a020c03d074a)) (q (w 0x135402387250e46 0x8a40204045901e 0x13f43208956808f 0x10f2022c435008a) (w 0x105c4c486d30006 0x754109868f0dde 0x8dc1d182730c12 0x1c0c37486a30cda))))))))) (q (q (q (q (q (q (q (q (w 0xe7c3d089391352 0x1eb4391820f0d26 0x112a001c4350bc6 0xd144418103170a) (w 0xe540018627067a 0x13e43d28a1f02b6 0xf7c1f182550bc6 0x225445e847f008a)) (q (w 0x3543f34003886a 0x192c001404582e2 0x11c5d088c10252 0xe9401e8041008a) (w 0x13044bb88c28007 0xf600184af1026 0x1ac40788f650221 0x124c394818a8083))) (q (q (w 0x327474580f109a6 0xdf4174804109f2 0x202c2e280eb03ee 0x203440084bd091a) (w 0x10611484c11022 0xb3c1a285290031 0xc5c46083c701e2 0xf40208229100a)) (q (w 0xe25789770006 0x12fc01ec1ed1185 0x27b4020c00311f6 0xaac17340038006) (w 0x1160078f75044e 0xc023c13917e5 0x268413240038082 0x192c25f8977078e)))) (q (q (q (w 0xaba020c003095e 0x68c02481b900be 0xfcc01640498a36 0x3ca412b40a59a3a) (w 0x1c6c38f89ad0f4e 0x3c7c32f40d584fa 0xbcc24d89390a3e 0x268c2e288910f42)) (q (w 0x239c3f98683025e 0x12bc234804908c2 0x23ec45788ef0a36 0x130440984bd0082) (w 0x23dc21a803d0006 0x1c0c49c84868093 0x17143d687a105e6 0x23bc21a80491346))) (q (q (w 0x23dc01e84bd115e 0x171c29740498006 0x35638f80d50f4e 0x2bfc08d896f1841) (w 0x3c468e83f3005a 0x12bc23087f30302 0x11a426088130006 0x1c8c0b64111807a)) (q (w 0x644512877f0732 0x2f2099c43700d2 0x1c7467c89ad143e 0x97428187190e36) (w 0xb440a087f30266 0x204c45788ef08fe 0x124001803d0982 0x3eda05ec04111f6))))) (q (q (q (q (w 0xd140a38a8302be 0x12c445780bd1122 0xc088803d097a 0x26b456b82da817b) (w 0x289c383870b0c86 0x72c1a28a4f028e 0x1fcc0a088910532 0x2f40b885230a3e)) (q (w 0x23ec45788ef0006 0xf426088130082 0x10cc441403d8092 0x25dc460812f0093) (w 0x2f601e8003095e 0x1fd40c082391b55 0x24aa088c0eb08c2 0x506444813382ea))) (q (q (w 0x26c131839919f1 0x147c4e88939143e 0x268c17987a10f4a 0x11a406684bd086a) (w 0x154c0a4c5c5027e 0x29020adc47f025e 0x127a0afc92b0302 0x2d2c3388b7304ea)) (q (w 0x1ba438c87d504ba 0x72c1a28a691236 0x23ac0af888f02db 0x11a425e84b102b6) (w 0x524408415b827e 0x526260815b101a 0x1c0c49c898d1cf5 0x10ac29787ad0f42)))) (q (q (q (w 0xd9c4de415b993a 0x1bcc37a815b06d6 0x21bc0fb821b038e 0x9f42e281a30a8a) (w 0x1c0c49c803e82b7 0x1eb43d082f304ba 0x171421a89a301aa 0xfe25884bd02b6)) (q (w 0x52423f812f0aa6 0x2d2c7cd40d5827e 0x1c643ea8f2904ba 0x1c1c48d86e9135a) (w 0x223c0e5834514d2 0x35445588eb0266 0x3560a484bd0962 0x2004406803f1021))) (q (q (w 0x2f4260814901aa 0x265a01fc0410006 0x12bc4bb85d91ca6 0x2f6020803d007e) (w 0x202c14c81cb1429 0x393c4cc85750aba 0xb6a06ac5d90cea 0x1ccc3ea8b4b135a)) (q (w 0x1544291851f0e0e 0x7a40a380d914d2 0x222447081cb068a 0x36625e84b1095e) (w 0x2aac43984610295 0x26642ba80d9056e 0x12bc23f86751c9e 0x5b413240d9827e)))))) (q (q (q (q (q (w 0x12f425884651652 0x4ce06c88f3027e 0x23a45f581110a79 0xb3a06cc0d90266) (w 0x19d406a8999056e 0x2f423280d9056a 0xc020803d007e 0xf64c888828007)) (q (w 0xd1448d824509a5 0x1067b1892a807f 0x2f6094812f110e 0x272206ac8290fd5) (w 0xb5c3d686630e46 0x14dc0b484250a5e 0x4c07e40d98a76 0x111c00840138c4e))) (q (q (w 0x75c02240fd8882 0x11604c82e30582 0x89c2eb851904fd 0x33ac10f82010c8e) (w 0x442d98445003e 0x3c3a58677161e 0x2664bb88b8803f 0x446408812f0ffd)) (q (w 0x2b400884450b05 0x2302099cb0f0cf6 0x25dc219414792ee 0x52409388828293) (w 0x4cc3138147025e 0x122c0a341278132 0x25dc219803c8267 0x49c70187df0266)))) (q (q (q (w 0x15d40d5403d8132 0xd1c2d640999c9e 0xc8478b8bc10682 0x1c6437c87a1153e) (w 0x4bc44380f70986 0x34c04c88db04fa 0xd6a04cc7df062e 0x26a438880891d16)) (q (w 0x1cac3c787cd0332 0xdf42e289db0e36 0x236c2a285c503ee 0x264246822911aa) (w 0x132c26683170fbe 0x235c40480d30972 0x13343a84089827e 0x7c00887df088a))) (q (q (w 0x12bc587867b015a 0x144406c401f8112 0x44443f888f0b8a 0x26633b874b19da) (w 0x1f7c26680410221 0x7c04484af0132 0x2b8c68f818e803f 0x204440585451b5a)) (q (w 0x133425b84c9101a 0x123470187df0f62 0xf4044801f0916 0x12bc23f883f027e) (w 0x1e4042401f8006 0x7c43b88dc807b 0x7ac00840038006 0x144433c848f15a2))))) (q (q (q (q (w 0x1060c38408803f 0xc1a042c2831ed9 0x7541b240898b8a 0x190c2ce824f0f92) (w 0xbf46c987730ef6 0x1714295895704aa 0x142c28789668133 0x1bb403e813a81b3)) (q (w 0x140c365842d086e 0x20dc3e38a3d09fa 0x1f619289f70c76 0x49e27884df0021) (w 0xcd2099cc750f7d 0x28ec3e384270e46 0xc6431d89f9147a 0x51e00782268277))) (q (q (w 0xf2a0a4c00f0909 0x3c312415b801e 0x5b60078f7482bf 0x97a0c3c00f0f71) (w 0x3c52e4189801e 0x63e00785188317 0x22b20ccc00f08ad 0x3c45441ab801e)) (q (w 0x71e00781f48373 0x1fa0ddc00f0375 0x3c1ee407f801e 0x136007804c839f) (w 0x7ba0d2c00f0349 0x2b2c41c400f801e 0x77e22d815d152e 0xc5c01f87190031)))) (q (q (q (w 0x130c3b9852c807f 0xc078803f1122 0x14b201fc43502de 0xfc46e41e9913e) (w 0xfe43b881311ee 0x220f5c16f0491 0x2614c80c9019e 0x1c640e9891b03d6)) (q (w 0x11fc1a280191402 0x5bc14c8317115e 0x2443a40c99026 0x1f1c0e986e90e06) (w 0xc5c1a289f913f6 0x2e5a004c8fb0532 0x19e400f8ce302fa 0x11fc004801f807e))) (q (q (w 0x237440988af0006 0xf3423b40098192 0x5ec1f640c988b6 0x2a5c19e87f30f3a) (w 0x5bc48f8d07086e 0x34f402a88491026 0x57406488fb09f2 0x2c9431580f708b6)) (q (w 0x23740048891032e 0x10b47758c4e80ab 0x26fc09e87870eea 0xdf40d3874f12c6) (w 0xe3a064c1931536 0x8342b28077141e 0xd3c0b681790366 0x1162d7846d008a))))))) (q (q (q (q (q (q (w 0x149c355871b0669 0xc5c44f82e103d2 0x239a09ec0d302de 0x22bc32580450192) (w 0x1f2022c8c30bb2 0x8ac1618233004a 0x23bc09e804511f6 0x34c0b78317115e)) (q (w 0x224431580f71186 0x2374001803f0012 0x23ea012c81300aa 0x7c012403f8f66) (w 0x964e08024803f 0x94461801f007d 0x2640980091122 0x204207805d1161))) (q (q (w 0x4dc08d8b7d015e 0x254184816114b2 0x7e07881750a2e 0x1aaa004c83f0011) (w 0x662012c59312aa 0x2aa201fc9e108c6 0x1dd41cf839903fa 0x5c470c8a230efe)) (q (w 0x116034843704f6 0x15668e83f31161 0x1e2a02ecccd02cd 0xde43bc850309fa) (w 0x14b44df830106fa 0xd14044407d886a 0x2262c3858d0aa6 0x42057c9a903a9)))) (q (q (q (w 0x32628780d909c6 0x2407582e91b89 0x366078815681a7 0x46e0ad80f502b9) (w 0x24e469e839d0609 0x268c3d080f113a2 0x77c34041378c4e 0x55e6e689990522)) (q (w 0x327a0adc0f1007d 0x149435586030116 0x287c3bd805b065a 0x1eac4b189d11272) (w 0x268c3d187a10f4a 0x604495405b886a 0x154c02d80488117 0x189c23f8137025e))) (q (q (w 0x2c84600405b827e 0xc5c07b84c30e32 0x2f40978809110e 0x2afc58c405b80b6) (w 0x205a05ec9cf1726 0x4de1a28319083e 0x2205ec17d0179 0x11d40bf41679c06)) (q (w 0xe4078851102fa 0x59e00480d302ce 0xd820bcc17d1255 0x1b4474541938a52) (w 0x2f046df85a102e6 0x1f0c39187a71802 0xf243d989f90f8e 0x12470180390632))))) (q (q (q (q (w 0x9f428d85c50bba 0x16c0b3847f0aa6 0x16e001800901a6 0x56a0b3c3170031) (w 0x1fc40b388110302 0x27f448d87191102 0x56e31382990396 0x4f40228f651255)) (q (w 0x10ca0b9c8eb027e 0x223c07b817302ae 0x55e31388db02b6 0xc70181370071) (w 0x223a0adc00901a6 0x16c0ab815b02f2 0x16e06980090006 0x224c3fa808b1029))) (q (q (w 0x28ec334897e8117 0x28144fc836906da 0x34e18c813b0c76 0x129c0ae80bf002d) (w 0x1264078862708b6 0xcfc3028a26802f 0x125c27c83950277 0x55e0e58299092a)) (q (w 0x22044bc81990fd9 0x1a1c3c98719045a 0x1c2c48d8157135a 0xa641a28e910e0e) (w 0x1f847b2803e82af 0x21cc022813d0186 0x55c2a988830aba 0x3ac09f862708fe)))) (q (q (q (w 0x3c402385d90aea 0xfc3fa4157802e 0x4f402282071eca 0x3a4446288f30e0e) (w 0x56e09f83451342 0x5a4061803f0fc1 0x220c0698389008a 0x11fc0ad85531126)) (q (w 0x11c31381571c9e 0x22a01fc01701e2 0x154c09f813d008a 0x50417b404588fe) (w 0x1f043ae8ed50712 0xb44022831913f2 0xfc5948d0f0866 0x5e0238627002e))) (q (q (w 0x116c18280bf07a1 0x235201fc01701e2 0x26642ba888704a2 0x722022c6751c9e) (w 0x1f7c3d981371ec6 0x11c01f88b9008a 0x2402d80171082 0x6bc07240038006)) (q (w 0x1eec37c87730ca2 0x5e21081868013 0xa641cd81cb0275 0x384c1a48008807f) (w 0x140414c8ef3007e 0x287433540458c76 0x5bc4b6816680b7 0xc25a88d08117)))))) (q (q (q (q (q (w 0x190473840bf91ee 0x31ec062842d019e 0xc5c0b3808b0492 0x3741a2850102de) (w 0x642045c70901be 0xeca061c17114ea 0x1be439482bb0d6a 0x66c1a2839b1d9a)) (q (w 0xddc1c8846d0002 0x204212845d08f6 0x2143fc817704c2 0x61c01e8079002e) (w 0x140406187f3051e 0x36c05f8053068a 0x13cc38480df01ba 0x204c0ba88fb142e))) (q (q (w 0x146c45788ef0116 0x1dca000c00311a2 0x5dc3f981911d9a 0xc2c57d84fb05d2) (w 0x2fc1a285010002 0x5d447d8a1709e6 0x22bc477808b1026 0x23442f8800311a2)) (q (w 0x37c01340018006 0x1c0c3848875057a 0x2ccc68387d5002a 0xa641a280010632) (w 0x600188d10a02 0x368200ac4b511ed 0x102200bc5011d9e 0x644013c7f302f6)))) (q (q (q (w 0x1404766803d8ee6 0xcf42c8803c810b 0x234428080ef010a 0xf600088910006) (w 0x216034843719f9 0x1a4c0d08c771389 0x183c22c80e11302 0x16447e80c3839a)) (q (w 0x1404477891516ea 0x5c1a0816f0002 0xc468803d062e 0xc9c27f83c080b3) (w 0x1c643b98363098a 0x25ac34e40c582de 0x16406240cf8322 0xc46888ef115e))) (q (q (w 0x1cc1fc4059807a 0x39662e812681a7 0xacc14680070265 0xd3c5494007823e) (w 0x4de27981868267 0x1e28d80e5000d 0x51c048811d1309 0x20404188b102da)) (q (w 0x34c0998137000e 0xe6c1e988c311ea 0x33c3f98f6501de 0x234400088910a02) (w 0xf405f851b0006 0x212003c0591026 0xd3c210408182e2 0x47409b80d3031e))))) (q (q (q (q (w 0x3bc0ba8afb029a 0x2043f98a1709e6 0x1c185831911f6 0x2fc01e80591026) (w 0xc46885010a36 0x51a000c0011122 0x58c3df8093024a 0x1e0bd830902ca)) (q (w 0x5bc263898b12d1 0x21147d4844c807b 0x1662728541031a 0x1fcc4f480fd171d) (w 0x133c218816b0262 0x23bc421805911f6 0xd14409817d11ee 0x390202cc00111ba))) (q (q (w 0x109475285e307c2 0x141c39487a10a72 0x171457584f90a0a 0x1394021854705da) (w 0x230c02c867d0c96 0x23dc47788af013a 0x237400188d102fa 0x14e202cc3450002)) (q (w 0xd43aa811f1d36 0x209c27381830b52 0x20e000895c806b 0x230a048cabb1e61) (w 0x22bc02c81e30372 0x446e88d111de 0x237202cc0031122 0x434049c00102fa)))) (q (q (q (w 0x26b448e8ae8813b 0x36641ea870711f6 0x237447788130126 0x36c0dc82990002) (w 0x237402c8891013a 0x229c7bf40018002 0x11442b484a308d6 0x22bc0f140598736)) (q (w 0x4461889111de 0x1c42000c00311a2 0x1f447c7877104a6 0xc6438f87c30e9e) (w 0x604180008127 0x2042041c16b099d 0x12d43f5409d896a 0x10ec05fc7e90fe2))) (q (q (w 0x27418b850102f6 0x33e001806501f2 0x3bc0c88b810ee5 0x22c0bd888f017e) (w 0x140409f80cf11d6 0xc03280f9013a 0x33e25a8064817f 0x38c451240e58006)) (q (w 0x223c588835300be 0x3944758ba30116 0xc032813f0a02 0x5bc0018065013a) (w 0x3e40018065013a 0x27600180bf00ca 0x18da05fc5070f6d 0x2d8c072c0430516)))))))) (q (q (q (q (q (q (w 0x2d8a07ec6771292 0x1f7c07e8949025e 0x3f6001851b0002 0x18d40be8be11375) (w 0x192c4c88ac50516 0xfa4441411d8736 0x47608e89910c76 0x274449c8e470135)) (q (w 0x2a1c38c85a10b3e 0xd0431d827d1802 0x19ca04dc82d068e 0x1f84086811300e6) (w 0x26440be809b02d6 0x17bc1cd813f062e 0x407e811d04fa 0x1af40018065013a))) (q (q (w 0x25244604073813a 0x428d87df00a6 0x23ac04183ae8137 0xc03280730136) (w 0x1af44474083813a 0x1ce04e80730106 0x428d83e50fbd 0x202a041c073013a)) (q (w 0x1ffa04dc4ed10be 0x201c1cd809b1322 0x204404180010006 0x1af4039811100e6) (w 0xfdc0494073813a 0xd040e285050f6e 0xc64206882d068e 0x39c086408384fa)))) (q (q (q (w 0xbc204dc1750127 0x373204ec003019e 0x17c444740e7847e 0x13cc4d3809b01ce) (w 0x27446d88f91182 0x4032805300e6 0x88c01c40e78006 0x12433b80e481fb)) (q (w 0x2304024812f01cb 0x14c073803901fa 0x39e000800300ca 0x11207ec09b00e5) (w 0x3da444740458632 0x19407e80450223 0x27400182f101ce 0x6e4039404580e6))) (q (q (w 0x17bc0414045808a 0x1144c8804904fa 0x4fc00080fd01ce 0x2f02041c00300ca) (w 0x1e9c63e8aa5017e 0x2763dd87c31272 0x23ac45581e30221 0xc46780451182)) (q (w 0x3862022c0730106 0x2d94008407392d6 0x20e57e88430562 0x16242c588bf18a5) (w 0x39e2248010817f 0x241c2b7834107fd 0x1f4c57a84530872 0x297c39186e3123a))))) (q (q (q (q (w 0x2464244875f0eae 0x3f631d83190736 0x141c2e783a100b5 0xafc5598a3e80b7) (w 0x136c02241118532 0x22c40a411d8002 0x373447988930136 0x4e40018065027e)) (q (w 0x22e02280010cea 0x37406f86f90221 0xc641a287091d9a 0x1941cd8501007a) (w 0x26c3ff41118006 0xe6c280803d0222 0x474045800300ca 0x402281391b9a))) (q (q (w 0x352c0e182688117 0x4462a2839b0fb2 0x1be4259893918a9 0x24bc11083d90b46) (w 0xc0328501027e 0x4760d1863b0632 0x291439a86490ead 0x67408e860f0536)) (q (w 0xc032813f0a8a 0x173c2e8863b0632 0x2405c8f28823b 0x1ce4108841b0d16) (w 0x194c32881af0966 0x2454381891d0ee6 0x18c033875f0eae 0x1142ec80fd0912)))) (q (q (q (w 0x18ec18c8501027e 0x381c08e85cf0ba2 0x2e600180650736 0x68435d832b07b1) (w 0x38609f898101c2 0x1dcc00481af0421 0x3840e68b750f76 0x17644538a4508b2)) (q (w 0x17c4280813f008a 0x173c2e8863b0632 0x1941cd8e07023a 0x241a070c0b90006) (w 0x297c00487d30682 0x1142ec80e1122a 0x174431d83190a02 0x2600180651c0e))) (q (q (w 0x38644984f30295 0x2dd41b880c31489 0x5c0628341122a 0x3843ff8a0702de) (w 0x2042f8839b027e 0xc0328501017e 0x1fd40bd8be28187 0x11406189990cea)) (q (w 0x19428080810002 0x12cc6fd40c38006 0x1dcc4fc81af1896 0x1d6c48a891d0f26) (w 0xa742e78a450eae 0x24703860d0c1e 0x30c18c863b0172 0x4fc1cd85f1017e)))))) (q (q (w 0xc03285010116 0x2e62f880488013 0x19404580010012 0x6a401640098006) (w 0x12bc4db87bc8117 0xa641a289fb007e 0x20a01fc1cb0632 0x114041c67b02fa)) (q (w 0xc00482f10002 0xfe33d803e817f 0x122c00180650092 0x20ac3ef80450002) (w 0x2417880bf0092 0x2600180450002 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2031669),(1,1761333),(2,1491011),(3,74961592089314525004873873),(4,688181),(5,136904230830167),(6,37783433323421443952181277),(7,732918235811263870092383223849),(8,14631420108),(9,1121514516997365801),(10,136355548766295),(11,436896996771987485),(12,1441205211099488285),(13,9150440845103512715304),(14,55531176370198),(15,614083246886124695586044256392),(18,67076719607887),(19,136349508501520),(20,16979255381),(22,9798992004),(26,9150670551779487490181),(28,138555177050236),(29,125906362728488),(30,4612122919274128392221),(31,616566985646348989262706679849),(32,123705125642280),(33,1139536065151549495),(34,1966133),(35,136905372655656),(36,136903425425462),(37,104465886683271),(38,1085493414814187560),(39,1108003718450700340),(41,8322211925),(42,1116979029318189201),(44,17614137141260930656948754312950071302),(45,67076048437327),(46,4612194978517903646782),(50,1753174),(54,80274080735364),(55,1116972981668618280),(56,9195020328),(57,176478126571537),(58,2515298598248603967193475201908780),(59,9195003944),(60,9731907624),(61,648593671881523241),(62,2515298598550724750642087710687252),(63,120960574742580),(64,436900846740250641),(65,136905372737749),(66,3579091736496133373969),(67,1139547061341659350),(68,62129588322384),(69,125358620852356),(70,72845455396146612939227281),(71,495451488509157417),(72,20771337599840442171142082630437232644),(73,1310760),(75,123708950937735),(76,2292174759029923295526353386143776),(77,1286184),(78,943348093036678736748558549038),(79,62128715653161),(80,8458027275819689715325074676006918),(81,139100167577652),(82,86321730306193),(83,16912449588),(84,4612235513110284541984),(86,136904298946775),(87,7748152847442734786274139283193895),(88,64080743172415903786737800),(91,4612122915423689973777),(92,9187433365160512356393),(93,1270064574820999191),(94,140752589635799),(96,9335079439119793856599),(100,8449622218285310992597),(103,14362222689),(105,136349240926345),(106,15201126002225622925408),(107,4612140935321771155488),(108,14429519905),(114,76473745582601580787171368),(115,1085487370991157393),(116,8560108995502494761000),(117,16711868563),(118,1237124),(121,12282159236),(124,15033172055),(125,135254830145683),(127,128102298976296),(128,13578244852260778000429),(130,968374534258720808),(131,959349742952816692),(136,470470414121507540622430101526),(138,391851654179528726),(139,1139540462862303411),(140,1657386791789256745),(141,9076766473647597699204),(144,14429937811),(145,4612140935322375217214),(147,121510330744989),(149,1139547611433148456),(150,824250550828695592),(156,136905372803112),(159,67),(163,12483674284),(164,139100905914420),(168,11946401853),(169,1117016417613045964),(172,53331616055328),(174,1108003719927685270),(175,97868213100596),(182,12819292332),(191,999917327528231062),(194,1477234009796354118),(195,1139531663682019473),(196,12819341489),(197,9076694401208206639236),(198,1153045214430617760),(199,132503634845841),(200,193520556818449),(201,7932775553765780881440),(202,7382425638),(207,15100682373),(210,132503634845736),(213,120960574341252),(214,77380587633869427754631340),(215,114860939934234693262360653),(216,95118829191208),(218,90718635196456),(219,125905154768936),(220,15101239453),(221,76473634920136141930938420),(222,125905155432500),(223,959353042360229940),(224,1026915284114505769),(227,626470506219318860588716105780),(231,10921296732834725437448),(235,100617059360808),(236,96218475716648),(237,100616522227752),(238,170436315242534),(240,95668719894569),(242,519972228317351984283084773371408185507884),(243,563012082607046697),(252,1139511322648936488),(253,136904566013992),(255,128104984256552),(257,792724804889280552),(258,1085491219885859020),(260,1044926384022028328),(261,1044931881714384936),(262,1044931881580167208),(267,4612122918174616682528),(268,9076798001593970188423),(270,53332153114679),(274,247724370536169480),(279,2211045120312826832450082897870897),(280,999917328803684502),(283,227056734945318),(286,1153060604707446836),(289,16912449632),(291,1031427681042202664),(300,279245719435739153),(301,34156139378270286991867966),(306,9298113876332685008950),(310,175925014896672),(315,103366039732276),(324,1139528367697166352),(325,136904835899432),(327,132503030603816),(328,131957033566249),(329,262473513798528463865146286084),(330,14027382918),(337,262462330902642123870004674578),(338,12282388532),(339,12550823988),(340,12013690932),(346,1135023664799686749),(355,11946721332),(356,1108003718585311284),(357,12617809972),(358,1139536611752910900),(359,7822239228153448603702),(361,87970997747752),(362,124833028171822224678133798),(364,1612344197774762025),(366,15385652018895737552981),(367,118208037265543),(369,104465886920854),(370,74355948493304298996482135),(374,136353804066910),(375,436896998315261972),(376,15034138720),(378,1139542110049198132),(380,1878034033922203674),(381,563017030140936221),(397,1441176622521909277),(401,12550701108),(403,1585320401255530525),(404,139100905775156),(407,202867479134246),(408,103366643712052),(409,990904630581108881),(411,1108003715900235859),(412,11007057972),(417,1630351),(421,1108003718115483700),(424,30528956027997583424258065),(426,117107183362100),(431,16845865012),(439,14430101639),(441,80273543823400),(442,131952469606546),(448,66497856856305024539598900),(450,135252212367412),(451,102769615554113014088409093),(452,563000536660877332),(453,1121500773102043188),(455,116561924366468),(457,16510279732),(459,68726724976688),(466,139102651064477),(467,8855391987227574329428),(468,14362927238),(469,210560637960240),(471,16107044880),(472,6652892820490043647825519931891730),(474,62129185415209),(478,8191286718314249896081),(480,15053020595190753755202),(481,140754200207412),(482,136354408931537),(487,12282265652),(491,136349105791005),(493,549499631839928358),(499,126034501605920164077404172),(501,12986944728738264948768),(503,11946795060),(504,1612350795582660649),(505,86321730297989),(506,136901480038535),(510,68727060865111),(512,1117016417478811854),(513,1013430876732792965),(514,1477234008655208465),(515,176480005619772),(520,67076987740207),(521,4612235513112969232461),(522,7637744768020833730696),(524,131406069620886),(526,47834460708919),(529,72846562295392469364818062),(532,9482765999846794633268),(535,1139532216055480524),(537,136903426236500),(553,1711436586065436741),(559,1085487370991141009),(566,132506789388328),(568,67077591719977),(576,12617965620),(581,136905372737576),(582,136904567349288),(584,6510272597),(585,122060220711062),(590,100614239846440),(592,67102430464595028385906830),(593,1544773159256252454),(596,125908511531141),(598,2695489),(602,7584096343),(605,2535563671855190644012429787316228),(610,1585320400316006429),(617,1860104853671256126),(619,563000534647570461),(620,116010758881332),(624,139104932995112),(629,227056735010878),(630,136904567087144),(635,125906027847732),(644,103363018915880),(650,1121513417485615156),(663,1657386792661942313),(665,117107853787176),(666,125909182619853),(678,1121522215592321076),(684,15235055668),(692,1535765960001511462),(694,1108007568553459795),(702,32040039493021579400593414),(711,881501563282706316697627066372),(714,4612109404625277739030),(723,37480832969673354212917292),(725,125906363392052),(726,37480722248663321169739820),(728,16643440668),(734,118208037281844),(749,237502095474750),(756,128107400544421),(760,53332152868905),(761,126037453125510951858634804),(768,1819512527667970077),(776,1878068121400131634),(799,118207835955252),(802,562996686356873245),(807,1966225),(811,125358352932996),(825,10134519862),(840,1823994134176776196),(841,3318039),(843,959351393092788276),(849,4169459609947844509728),(851,3318025),(852,3350793),(854,138552828133500),(860,3186967),(862,1843383),(864,1153060608666992819),(868,3350811),(874,1724947383538425943),(876,1153060607525888052),(881,3547433),(882,563012083076792400),(884,3547447),(889,1819512527466643500),(894,139100503121972),(903,508966138299318320),(904,14942340130748496445506),(913,3547457),(920,1499169),(925,860285397040857140),(931,1031441426817859781),(934,12617670708),(938,136354543165644),(940,8153897781426362236960),(952,14021056788619625930829),(957,3514721),(958,1878056576125411364),(961,15385071001765033975876),(969,3481959),(979,3481969),(985,68725181423645),(986,139103322153170),(1005,136351724003460),(1015,37783433323425292444385340),(1020,8892267488468502978696),(1022,1139533865390080096),(1036,16577232948),(1037,139099228053556),(1039,1044961021926613044),(1043,123709353918621),(1044,226506979524625),(1046,563012079989522473),(1053,139102516387892),(1054,563012082606768176),(1055,1761437),(1056,136905372737751),(1059,123709488275613),(1061,1842040974185308206),(1065,139098758209588),(1071,68727060865094),(1076,1139528367697264668),(1080,55011880739633654970171446),(1086,1135044011402985687),(1088,1441205210763829265),(1094,1531292599561445461),(1099,1031427677754368052),(1106,391858251719172103),(1107,22951977047),(1112,136349240836228),(1113,14161313844),(1132,1139547611097506004),(1142,115461003124883),(1150,188022797295698),(1154,8744788131264694026292),(1155,210015110283326),(1157,120960574332980),(1159,210013029818430),(1160,3416421),(1162,3383639),(1163,495449840583925815),(1165,3383607),(1166,3416445),(1168,4612172460519766794272),(1170,210014909112382),(1174,136348636864561),(1176,2150158273491089234892741214019623),(1177,16846127317),(1180,3383679),(1181,3137917),(1183,74357534913294642917408918),(1185,10921193150042557693988),(1187,15100723336),(1188,139104932864213),(1190,423371354012958752),(1192,14228693133),(1201,3416405),(1208,12617924660),(1211,14765711573),(1219,1860040526871846953),(1220,93702007797182400056147986),(1223,3137905),(1226,262470492037476332793191841836),(1227,17181909207),(1228,17181909175),(1233,202317723607081),(1236,25636487227),(1244,76473745600614877771989046),(1245,10738499638),(1254,123705595445384),(1255,15101255878),(1256,3383655),(1265,1333127615799959588),(1270,1135044011402911841),(1276,208915598639164),(1277,4612100382582146220070),(1278,170427993702438),(1280,270246217567748128),(1288,4169459609947844452384),(1289,117112082825309),(1291,139104865665236),(1292,3449175),(1293,1724930340168572998),(1295,3449161),(1305,3449129),(1306,14429692049),(1307,1657386792527724585),(1309,37783433305411993916112928),(1310,37783433305410893599178784),(1315,14020966716627682312237),(1316,139102919516317),(1317,122113314174696520581120029),(1323,4501442454832206561312),(1324,8191174119527472611470),(1337,1121518367436087431),(1340,1531274456545656883),(1342,138551150108828),(1343,563017030140674077),(1348,1139536064413335652),(1349,1585320401457242144),(1352,563012082607071317),(1359,1441214007326769193),(1363,170429872791590),(1366,1139542661952815261),(1370,3579082725450399875080),(1376,563012082002665504),(1377,15385147558010427047996),(1379,34156139337732942207516704),(1380,34155881083315910609518624),(1384,1153060607929049303),(1387,3481929),(1390,1878051627853185044),(1397,227056735150142),(1399,14295908445),(1400,1135028614817218715),(1401,563000534983172128),(1404,1108003719927218271),(1409,125908847075461),(1412,945853788819996819),(1414,3579082725449997352992),(1420,119860794851527),(1421,76473745654672370307825840),(1422,14430150861),(1423,10067517576),(1428,1121528813736091831),(1432,210015110283319),(1433,1720443783642538039),(1434,2287643989510319243286),(1436,309517049860838085356178350126),(1440,76473708756679523212951740),(1441,14430150852),(1442,4612194984565083340848),(1450,122060220711091),(1457,1139528367697477686),(1463,3984951637364395507720),(1464,136905372770529),(1465,4095582550115855319084),(1466,227055460081702),(1467,136905372737719),(1469,563012082606669862),(1476,37783470270965980770877486),(1480,1153045210403168337),(1495,1711436586065502237),(1505,131951059410985),(1519,117112082342021),(1522,1135007172124975158),(1529,16712007895),(1544,4612122919274463871008),(1545,436899197338763296),(1550,1612342547366469673),(1552,136354408882380),(1561,208915598639163),(1562,136353871487108),(1584,108312969494662),(1585,1333088032240345093),(1593,9335137996365948010660),(1597,549490835746947104),(1599,1139547059999326365),(1600,1117010918779699332),(1605,125358621474948),(1606,15302566035),(1614,14942340134597927993410),(1620,3726557585103036686344),(1622,1585335794821480477),(1625,309517049676330112222436499502),(1627,1589797059492626440),(1628,1441220607819104301),(1631,14056927951404959309865),(1637,1135044011805769952),(1639,1603350193599430733),(1642,136355080077353),(1647,7674638256168252850309),(1655,139103322153156),(1664,29319919527919614859411478),(1669,10738606213),(1678,1187975),(1680,210014304976958),(1681,34156213124709237045723168),(1683,66796730625444760787353622),(1685,1310855),(1686,1761440),(1688,120960977641668),(1689,136901480038575),(1690,454915245585653845),(1727,14765695123),(1731,4612181467719021535264),(1736,34156213174253781957345348),(1737,4058720597062372016160),(1740,170427993702422),(1741,1108007568822427783),(1744,1441205211233746973),(1747,3579082718850914066440),(1748,549711270947254737214635131022),(1750,197370726719589),(1751,633901773527669423098173849757),(1752,9335178530960543547549),(1754,15100780680),(1759,202317723713553),(1761,15101288661),(1766,16712007863),(1776,13221675141),(1784,122060220711095),(1788,1603336999258464292),(1793,139104932864215),(1794,139103322169557),(1795,68726859505751),(1803,1657386792662081584),(1804,193520556802065),(1815,14429716627),(1832,139104932995287),(1833,9482747966750479745108),(1856,122060220399751),(1861,222108462866476),(1866,210015110438974),(1870,1013409981783261212),(1873,454914145738465321),(1881,62128245579784),(1890,10773132750418941878293),(1894,227055460081726),(1921,1657386791655301168),(1923,1711436586065633325),(1969,10805313564),(1970,10804756496),(1987,1878056575655624781),(2001,2150170652891482066175843270770732),(2003,16644235396),(2004,1117016417277452433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695783 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2205fc21d00c9 0x30e00180650922 0xc061848b05e1 0x112062c0450002) (w 0x3140328053007e 0x30c17880010012 0x1434008403f8006 0x14ec2a0818d088a)) (q (w 0x2402984cd1ec6 0x11433d84af00ca 0xc06182f10002 0x3f64cc888a81c3) (w 0x229c47e8b910761 0x1f040668915143e 0x1ecc1c48f630f76 0x114431d805b13f2))) (q (q (w 0x14c18c80450cf6 0x30c17880010012 0x31400180650736 0x19ec01f80fd01c2) (w 0xc06182f1008a 0x34cc49f40018002 0xe314817d01de 0x1c42004c4450409)) (q (w 0x13141938c9d1516 0x13bc217403f82de 0x30e28b83bc808b 0x2f2062c2190059) (w 0x1d1c3da40bd95a2 0x156463940cd99de 0x38600081b708da 0x46a046c08d14b1)))) (q (q (q (w 0x116c0db85331032 0xe1207ec0010952 0x18c071411b81ee 0x17f41358b35044a) (w 0x180413b86930bd2 0x41a281cb0616 0x18344c3871880c7 0x92c0318a010032)) (q (w 0x22c40598121028e 0x32041b78395052a 0x23bc22d847f02de 0x106430c82cd0396) (w 0x204c61a889102ba 0xe9458e85af1ca2 0x12a44bb804501fa 0xcba031c00108b6))) (q (q (w 0x1ffc4d183450396 0x189c21440b39022 0x64a071c001132e 0x18c47b827d068a) (w 0xe94409816f1122 0x30d407e8e0511ba 0x38c4bb80450952 0x38c61a815d0c56)) (q (w 0x116c4bb84a9008a 0x36c2031c001014e 0x241208ec0010652 0x25c000811d0652) (w 0x47e00081fa823b 0x23dc25a87b511b9 0x6dc07088b3023e 0x4862f880e18002))))) (q (q (q (q (w 0x49600086750785 0x42436f805f039d 0xb8c0e1817b16ea 0x16ac3ed8017067a) (w 0x428080810fe6 0x1204409830b002f 0x49409088910dfa 0x54090c00101c2)) (q (w 0x4be000854c802b 0x17c409784b5111d 0x1940708121002a 0x2c0c08e81aa802b) (w 0x33467787b51266 0x18c00a82f109ca 0x284200ac001014e 0x366a031c3450b8a))) (q (q (w 0xce4008802d094a 0x3f44bb84a91032 0x19458e8001036e 0x42403787f2819b) (w 0x31ec06d816902e2 0x140431d83450b2a 0x5416583390616 0x1be0668001036e)) (q (w 0x1c41018057021d 0xcec1c6823b005a 0x6e419c8479054e 0x192c16588b3058e) (w 0xbc400081b7002a 0x15e066847f00de 0x31c0b880d30fe5 0x5140a18af30216)))) (q (q (q (w 0x57430c82770616 0x116c5778977024e 0x5bc579406f8002 0xf1411840c7863e) (w 0x1bc2f4855b0bf2 0x170c0638813024e 0x18ec61a81cb07b6 0x12a45a18977068a)) (q (w 0x1be00a845b15de 0x23dc063c5c508e1 0x19400a863b00de 0x192c28d867f00ae) (w 0x2343f9406f802a 0xc7c579816902d6 0x204c58c834311ee 0x211c6e18493018e))) (q (q (w 0x12bc46e8153186a 0xb444bb8b1d0952 0x15c03280150c76 0x40df406f80de) (w 0x32b44098055011b 0x1f4c3f980db0ef6 0xd1459980b70b2a 0x33600a80b78a02)) (q (w 0x60c27387550a71 0x2bcc04a83d681c3 0x14e41d484af0846 0xc7c0be8755012e) (w 0x11c42e180e11026 0x4421f847f0c76 0x3e429a80151b86 0x5ac57940e1819a)))))) (q (q (q (q (q (w 0x63207ec015063e 0x1fca08ec18309ce 0x14fc2578fa901fa 0x204c0be8755031a) (w 0x192c070867d023a 0x14d46e18011002a 0x15c03780cd01f2 0x1be48d82d480af)) (q (w 0x3360e58da10e32 0x386000862b0235 0x204c3f9808d0149 0x1f6c28080170102) (w 0x1204185803b0b56 0x15c44880e111a2 0x1af417840178002 0x15c44880e1002e))) (q (q (w 0xee1ca8c1c802f 0x332a02bc57517e5 0x15c31380150c96 0x3ec016408d802e) (w 0x23405680c914e6 0x5c03284a90c4e 0x32608f8016811b 0x3b207dc4e708ed)) (q (w 0x5f40868113020e 0x23400b85f10016 0x452076c0010192 0x3d944dd40fd8736) (w 0x2c2808081007a 0x542ba8b71103e 0x2e00080170736 0x54325851b0d01)))) (q (q (q (w 0x23400580170786 0x2e00080c901da 0x43408981070ce5 0x11fc00582f102fa) (w 0x2e00080ed011a 0x19c0f8802b076d 0x69200ac7290dbe 0x6dc038820d0646)) (q (w 0x3a200bc00108da 0x5c015c02d00ee 0x423681b70672 0x5241988146802f) (w 0x834104823d03b2 0xce4015800100e2 0x70c11b402b8002 0x14b413587730406))) (q (q (w 0x10d4260816f1a46 0x23dc40985c5068a 0xac07f88c31122 0x6dc00580a71036) (w 0x428d80170d06 0x30cc1178e168057 0x1f4427e891d0f4e 0x1714492805d0f9a)) (q (w 0x10d4372859f004a 0x23dc25f83450c76 0xac46188ef1122 0x5c002800b0a8e) (w 0x5bc01f8a4a804b 0xccc22f87f88057 0x4194817b030e 0x1fcc0c0841480cf))))) (q (q (q (q (w 0xe3c56b84050062 0x31fc385837712a2 0x31cc2b185f709ea 0x1884360811713fa) (w 0x16bc1948277052e 0x2c2018c0010016 0x158c069818f0bea 0xaa415386c118e6)) (q (w 0x42d7800b0c42 0x1dd41bc8adc80ef 0x1304525802b0e22 0x2361a2816f1826) (w 0x1de000807704ed 0x183c150839f0141 0x6450080cd0e36 0x1fcc0bd80770616))) (q (q (w 0x5bc609815904b2 0x23bc01888130982 0x72c00588c3068a 0x1de0b882588063) (w 0x4d41bc842d07cd 0xc3c38885a70eea 0xc6c015826d011a 0x304c26080191496)) (q (w 0x386200cc34502de 0xae034827b196e 0x1543f980731101 0x29fc40985bd01e2) (w 0x12fc00083450c76 0x944618891014e 0x1fca02ac0010016 0x12bc0e5802b05be)))) (q (q (q (w 0x214c0de8117005a 0x16bc40d83290146 0x28cc4a140698002 0x1fcc61a871d02f6) (w 0xac0cd81bd0032 0x151c0e5803102b2 0xd1432588ef0bb2 0x5bc00588c30982)) (q (w 0x15400080691026 0x234401280051122 0x145c0de80c48033 0x2ab413b86130c3a) (w 0x16f45a086c10cc2 0x462015c0010652 0xc4442581e5131e 0xc62cf85a10c76))) (q (q (w 0xf040188407153d 0x2d1428184fd0b3e 0x10d413e84bf00ba 0x7c371800e8063) (w 0x308400887ad000e 0x165c2dd85b9146e 0x16f401586d901a6 0xd843f9816f1026)) (q (w 0xd1447b827d1102 0x3c428d86831122 0x1e9c4d140078002 0xc405380070e3e) (w 0x23bc0028547068a 0x10d400588c31122 0x64468800111ee 0x8744484007804a))))))) (q (q (q (q (q (q (w 0x1e003800b1186 0x3e2b082dd0abd 0x2fcc008c05300c9 0x2c14588d91182) (w 0x230200cc001014e 0x4053800b11b2 0x28044b18a78804b 0x1dc1d7402b8e36)) (q (w 0x29c72881cb068a 0x9402980650032 0x29c4dc8001000e 0x6600080070016) (w 0x1404026803d1009 0x19400580b90736 0x1244000857517e6 0x15d400c8bf300ca))) (q (q (w 0x342c0164025800e 0xf60c080319a56 0x874026c87d00c9 0x192c012888f1182) (w 0x1c28d800b0032 0x22dc031848c8033 0x225a012c00b096a 0x20143f383291a3a)) (q (w 0x29c012816f02e2 0x6202ac0010016 0x192012c007004a 0x20143f38a35074e) (w 0x154012816f02e2 0x642ec80070016 0x15600082ca804b 0x176029848d00c9)))) (q (q (q (w 0x18e1a281cb046d 0x1c62034c17506e9 0x17413e836100c6 0x1c0128019068a) (w 0x4034881a80bb 0x1dd42ac800e80d3 0x6dc14584350a5a 0x425f8019000e)) (q (w 0xe1c14989e2801f 0x1c8c371896306c2 0x2b1c3bf87750b0e 0x2b0413e84350a5a) (w 0x1740078001097e 0x3e01280190a8e 0x123407580690165 0x5bc00c85d9000e))) (q (q (w 0x29c029806500bb 0x3e000800f004a 0x2fc039c5d913d9 0x3c3258019000e) (w 0x1a4167400f804a 0x2c2ec85c51a46 0x123413e80eb086a 0x960078019000e)) (q (w 0x28f4185804f112d 0x2b1c2e485c71712 0x9405382651a46 0x189c21a800b000a) (w 0x64003848d04fa 0x1ca007c001001e 0x64003800f00ba 0x230a003c019019e))))) (q (q (q (q (w 0x2c46088b916e2 0x4163400f800e 0x9600089708033 0xa9202ec00104ed) (w 0x40de40698002 0x1de000832880e7 0xe12046c0010715 0x41e740a18002)) (q (w 0x2ce00083ee8163 0x16f205fc0010291 0x42f940c58002 0x33600082a28193) (w 0x57a067c00105e9 0x431f40e98002 0x456000869681db 0x1cea08bc0010b55))) (q (q (w 0x43a641198002 0x47600088188237 0x214a090c0011035 0x441d41278002) (w 0x4c60008392825f 0x29a099c0010b1d 0x445940a78002 0x4de0008354826b)) (q (w 0x41a09dc00109b1 0x448541078002 0x28e00080a2827b 0x6ea0a0c001038d) (w 0x40db41438002 0x526000835e828b 0x6d2027c001009d 0x403f414b8002)))) (q (q (q (w 0x53600081b080ff 0xf0a0a9c0010a29 0x41a541578002 0x576000833882b7) (w 0x91a07fc00101fd 0x4240415f8002 0x596000850882c7 0x3b120b3c00103f1)) (q (w 0x408241738002 0x5de000849c820b 0xe020bcc00109ed 0x416441818002) (w 0x2f633c80bc8003 0x14c0328e5111ba 0x61e0538007001e 0x236c4678e0311ed))) (q (q (w 0x14c0538007030e 0x123446e4187801e 0xbc402b88dc831b 0xfcc0364057800e) (w 0xec4e7406d8216 0x17448d81dc8077 0x14e40f98af10dbe 0xa5410a807304f6)) (q (w 0x58402f807b0fe6 0x42c0368e8114b2 0x3c428880c50686 0x21043258183139e) (w 0x1eec4e8803a80e7 0xc7c4fd89f90c1a 0x72c0398813099a 0x1b8c631403b9082)))))) (q (q (q (q (q (w 0x11bc26484bb0e66 0x15f402c805f076e 0x229406d80dd0216 0x3f425185690906) (w 0x2dc4477839b083a 0x60c1a284510396 0x229406e805880e7 0x204c20e84cd01fa)) (q (w 0xd145b8807311de 0x1ce03284510396 0x1ca037c1cb00dd 0x61c00b80570076) (w 0x540484017801e 0x16c1a2806f00b2 0xe6c22881cb0c76 0x5607e80dd01be))) (q (q (w 0xee145811d0c69 0x15e00b811f11ed 0xb202cc1831a59 0x19145e1819f1a3a) (w 0x236c07580591022 0x54467405b800e 0x23ac02b88f700b6 0x3c0028187002e)) (q (w 0x3e9c584802c801f 0x224200bc6190c2e 0x3c443888f16e2 0x1c0c6400f800e) (w 0x404781807480af 0x1e8429785e50c82 0x171404f80c70e32 0x16e13e834500c6)))) (q (q (q (w 0x3c002854700ae 0x1a044cb88dc80af 0x3c2ec80570c96 0x2be44874057800e) (w 0x4743184063889e 0x51400785d90d02 0x1c3fe88dd0516 0x18ec063800b00ae)) (q (w 0x2c02b87fd0d5a 0xb202bc00f000e 0x124c5aa80f502f2 0x13e4302856b072a) (w 0x24e42e28d210cda 0x30d4020407393a2 0x1e846df87f3033e 0x514246815d00e6))) (q (q (w 0x15c1a2800f0b8a 0x1b2405d8d988083 0xf0414f831105f2 0x151c02d4057932a) (w 0x104007805b800a 0x18ec063804080e7 0x15a020c00f00e6 0x1ba465c8baf0ee2)) (q (w 0x1eec3a487cd03a2 0x3a541ed85db0e32 0x17141cd8aeb0a0a 0x18ec1768345083a) (w 0x285c46188ef0d5a 0x3c002800b00ca 0xee0a2803b0082 0x31a020c00f00b6))))) (q (q (q (q (w 0x104007803b0c76 0x1061a18da88077 0x5fa02dc03b1121 0x2b407580590082) (w 0x273c078817d00b6 0xec00388870a22 0x13ac05782368083 0x224202cc9390b8a)) (q (w 0x1f8202dc03b023e 0x36d4327805f1d66 0xd0404e40738bb2 0x2f945d7882d068e) (w 0x9f431d80730ffe 0x22145b1800f000a 0x2c02088830022 0x1c01d888700b6))) (q (q (w 0x45c0ae802c800f 0x80a007c007028a 0x1c40ed801b0312 0x57c0a28117001e) (w 0x3e00384ed000e 0x2c219800b1185 0x62c6f8400b800e 0x1c3158069022e)) (q (w 0x45c3ed80a08037 0x39a01dc0070c56 0x50a020c0ab0886 0x1c046862b069a) (w 0x16c594887c80b7 0x16e003803b0206 0x56c00d8531127d 0x18ac034811701e6)))) (q (q (q (w 0x16c4cb8dcd000e 0x3c003803b0026 0x6e18580248027 0x28ea01dc01300c9) (w 0x140425f801b8036 0x14c31d800700d2 0x29f400b80a080b7 0x5b402582e303c2)) (q (w 0x5f401280b30212 0x1a402d82f10fb6 0xa40098731001e 0xec0058007022e) (w 0x34cc0be893e801f 0x1a408b863501e6 0x4c17880070c52 0xec005800f00b6))) (q (q (w 0x502003c0070e62 0x3784645400b8886 0x1c22d8b4301e2 0x52c1b98108801f) (w 0x3c409080c502ea 0x19400788c28027 0x660a58018802f 0xb8c0eb80bf0049)) (q (w 0xa6034816702da 0x145c04a87f914b1 0x1ae4369403b8886 0x115411a81731312) (w 0x11cc3c1877d0c1e 0x16e1be896308d6 0x322039c6d70265 0x12fc6d340758616)))))))) (q (q (q (q (q (q (q (w 0x42405387f300be 0x3140ba8013014a 0x1c07888e706fa 0x1dd4374805a8027) (w 0x3864013405b8efe 0x4c40984c100b6 0x4e00380f111ce 0x204c3f980c50149)) (q (w 0x3c4009816f02e2 0x19a009c891068a 0x3140698a4918fe 0x35c6598af2804f) (w 0xec01380a7097e 0x174412c87f301a6 0x1404781cb02b2 0xd1460988e711de))) (q (q (w 0x5d406280f11122 0x12b42024027800e 0x3e1c388403b9102 0x149c30086070eea) (w 0xd14609894d14ae 0x1ba455340678982 0x32743bf87751f0e 0x1804015403f807e)) (q (w 0x1744033803f1496 0xd1404781cb02b2 0x9c40984c106fa 0x239c44888ef000a) (w 0x9e00388f70026 0x204c06280f100d9 0x1fcc013816902de 0xdf444880130076)))) (q (q (q (w 0x6b2009c00711ce 0x1dc0908149029a 0x128400f4027800e 0x31fc28b80950186) (w 0x3c406280d31b5e 0x9c01d87f31eca 0x1764448812900ee 0x9f402d401f800e)) (q (w 0x13040b7852d161a 0x1a0c053801f1026 0x4c2ec8a91086a 0xd14473801706fa) (w 0x4e00388dd1122 0x1e0c348854900e5 0x32c03089110efa 0xd4455a877501a2))) (q (q (w 0x5bc26084371c32 0x5340a3401786fa 0xb407680550606 0x384009401f82ca) (w 0x594016401391a2 0x282015c11b004f 0x11c009403f81b6 0x1a431d801a808f)) (q (w 0x11e02380648037 0x13202ac31f0fdd 0x2b0a023c013008e 0x38c032404d80ea) (w 0x13a02dc013008e 0x49c03b80270c4e 0x86010806a804f 0x1a9c1dd8473073e))))) (q (q (q (q (w 0x16b43798379030a 0x287c3d389a90bc6 0x1ddc3bc89631272 0x9cc13c87750ee6) (w 0x1304691852d0502 0x10d4013880b02de 0x238445d88e50b8a 0x1c313812b0c96)) (q (w 0x1860a48664809f 0x4c023802700c9 0x19e0788b1e804f 0x2fcc00b80ff0fe2) (w 0x5e09f88c11022 0x19c26988290fcd 0x1ae1a285c501e2 0x13e4078856d122d))) (q (q (w 0x15140ac8d93132a 0x2fa039c4350b8a 0x12bc03080730496 0x96c2ce859b0b2e) (w 0x82030c3451826 0x2ad403e839f0502 0x1aa40308ac91a46 0x166c0ac8c130782)) (q (w 0xd14035837d04b6 0x10d42e2813f0c96 0x37e401181328043 0x16439487810776) (w 0x1b5c74586a304e6 0x2642cd859d193a 0x84024837d1b22 0x4fc5f980ff01b2)))) (q (q (q (w 0x5c21a85c50a8a 0x10d404486270256 0x13c313812b002e 0x4c023806500b6) (w 0x134c06a4017804e 0xd142e280f100ce 0x56c05f801e8043 0x8444381050002)) (q (w 0x4ac46d8bf301fe 0x11c03280170c4e 0x3dc05040178026 0x1f5c7b28030803f) (w 0x2014405837d0076 0x1c31d834514fe 0xbec07883368043 0x2f943ff88890fde))) (q (q (w 0x18ec00f8007014e 0xcf4031401f814e 0x607b80010f9a 0x189c010801f0091) (w 0x19d405382b501d6 0x1c5f98291132e 0x3c0098017107e 0x27ec30787ee803f)) (q (w 0x221a010c1cb0c76 0x8402687ef0002 0x3c45c84cd06fa 0x3944053863b063e) (w 0x4c46a88db0c4e 0x7c41f8809002e 0x72c0ca4001800e 0x2fca00fc5c5001f)))))) (q (q (q (q (q (w 0x42ec80218522 0x1940038013002e 0x4e00388e68003 0x34743fc80bf0055) (w 0x10943f980c102f6 0x3b343b9852b0322 0x4bc409816f068a 0x230c00380010a02)) (q (w 0x5e00080a700a6 0x5c00086d51665 0xa200bc8f70026 0x29c448817701e6) (w 0xcf40914023802e 0x9e28081d705c6 0xbfc17181150259 0x9c0a380e90232))) (q (q (w 0x5dc0b180b301e6 0x334308402780d2 0x2d43ba85d10b4a 0x361c4908c111a02) (w 0x114425f82ef07d6 0x14042a280271186 0x1cc447388ef0c76 0x401180071122)) (q (w 0x5540884017802e 0x2fc08780db00a2 0x941ba807103fe 0x188c09a802d0c6a) (w 0x11dc6bf813d0c2e 0x5bc3ac800711ca 0x4bc2708811068a 0x400b8501014e)))) (q (q (q (w 0x82c06786628047 0x1e425784251636 0xa24293852b051e 0x1dcc434819102de) (w 0x184c30c8ecd0146 0x394c09583450272 0x140401186ad1182 0x423f80170022)) (q (w 0x9627080a68047 0x94447817702a5 0x11fc00880230092 0x322a011c001002e) (w 0x18d430b86190032 0x55a00cc0070272 0x192c00b80190d02 0x1b2405d40198046))) (q (q (w 0x12241e0831105f2 0x229c78385cf16e6 0x22ec45e8e070736 0x28643bd81af043a) (w 0x1f343e787d3123a 0x18ec2808b3105f6 0x400382d1000a 0x2222012c0230032)) (q (w 0x1c31480279a6a 0x9e00380268053 0x140401387310035 0x340200dc049097e) (w 0x140422884bf007e 0x6400d80008057 0x5e00b8023004a 0x349a00cc5f10001))))) (q (q (q (q (w 0x11e4087844f01b6 0x99c172401b88fa 0x11ec69886170082 0x112011c28700d2) (w 0x33543f980230016 0x58c05f88e7010a 0xdc019802f000e 0x1cc405880b30382)) (q (w 0x23dc00c889100d2 0x400b8501014e 0x14c461400b800e 0x4c2005c0010016) (w 0x85c01b8a130c2e 0x2c405981510382 0x2dc44880690e62 0x2c00b80070002))) (q (q (w 0x87417d85b08047 0x18ec00085011186 0x223a005c00b0046 0x49414885f11b9a) (w 0x5c00080a7000e 0x2043f040238016 0x6a012c871007a 0xfd40a98c61026e)) (q (w 0x9403487310162 0x140400c8007191a 0x18ec00580170002 0x4405c40198046) (w 0x1cc4015401188fe 0x12fc10e8029004e 0x428080110172 0x12d400c800b002e)))) (q (q (q (w 0x3e4000400b8002 0x232405e80018016 0x1c474800711ca 0x4c4a48a888017) (w 0x4474800b08fe 0x2104473400b800e 0x1c46488e50002 0x40be80928023)) (q (w 0x55c00a88ba8027 0x22845bb848b1112 0x1c000867b11c2 0x2394005801111ce) (w 0x38bc169400b800e 0x4008c17d01e2 0x380c05e88f6802f 0x32a200cc001014e))) (q (q (w 0x1b402f87f304f6 0x5f442080c50216 0x6e4e7839501e2 0x116c0858bdf1915) (w 0x1eea011c0071186 0x8c26689f900de 0xe5400d8813063e 0x21040be80f1139e)) (q (w 0x5c00580190002 0x8447b4019868a 0x6600380170032 0x8200dc0e11121) (w 0x5c00c801b1082 0x5e03280070002 0x1ba44b1888d00ad 0x2dbc399872b0b4a))))))) (q (q (q (q (q (w 0x36c4e6805f076e 0x1514208839b003a 0x104c1be81290002 0x14c00584510c76) (w 0x15200cc017083a 0x22a00dc813099a 0x44c695810d020e 0x702010c00702fa)) (q (w 0x53c0c0805d0482 0x21c0004023800e 0xc2c1d5402588fe 0x13e4011892d120e) (w 0xb429c8623139a 0x209c07d8fa70cae 0x32340be803509ce 0x3e9a011c0070002))) (q (q (w 0x34c25789470806 0x5ac48e87f313f2 0x44838c7b0f9a 0x337a013c31f0c76) (w 0x9ec04587f3012a 0x100426b809704d6 0x9c27c8539095e 0x323401188130012)) (q (w 0x29c0008dc302fa 0xd1400b8013004a 0x544614009800e 0x29c47788910012) (w 0x22bc00b8013004a 0x8601080008013 0x1c7450f839b076d 0xbc08e402386c2)))) (q (q (q (w 0x1a402582e700f6 0x9c19e8022804f 0x17c39887f304f6 0x34c476801a8047) (w 0x4ec084837d0046 0x230c228817d01de 0x29c31d80090042 0x5c0058001004a)) (q (w 0x286c48340098026 0x122c000401b80a6 0x20c00440238012 0x10c5b140258002) (w 0x3e8c5984027800e 0x1f4452389fd199e 0x1c8c3748911123a 0x10443cb878f0f26))) (q (q (w 0x22f42a282d90396 0xd14005863b002e 0x6e1cd801a8053 0xa400a8589001d) (w 0x3a72007c023002e 0x7475180db099a 0x9c01c800f0092 0x11fc0058001004a)) (q (w 0x140118009002e 0x245bb8000801f 0x3e47b8009801e 0x6459c800d1021) (w 0x2c00d84130822 0x18ec22888eb1156 0x2401088c100a6 0x18d2005c345002e))))) (q (q (q (q (w 0x18a403480010006 0x24005888f0007 0x2e00f8009801e 0x224403280010022) (w 0x340708064801b 0x1c0058888801b 0x2fcc1488010801f 0x3403280090bb2)) (q (w 0x2eba006c0070002 0x22ec1a28e951276 0x18ec00488891016 0x2c4414011800e) (w 0x341fe80088017 0xfc42298b38802b 0x1c3c0f3883d197e 0x222c2e285451b5a))) (q (q (w 0x90c07288c2802f 0x11fc000851b00a6 0x4400a8019801a 0x4601080190136) (w 0x18ec13e8005002d 0x8400580530b32 0x440078009001a 0x24008800f076a)) (q (w 0x230c272807f000b 0x428d80530486 0xe0c4984001801a 0x217c5bd870f0a0a) (w 0x230c477800d03ce 0x1439880a90042 0x4c13e83970c76 0x239c00080090b32)))) (w 0xc0024001800e 0x2 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h32 h36 h44 h51 h52 h58 h59 h63 h64 h74 h76 h79 h92 h100 h108 h122 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695783 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3947,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1031,(R u37 Z1961 37),Z2910⟩,⟨⟨Z284,Z4052,Z284,Z284⟩,(R u32 Z1202 32),Z2188,(R (R Z3314 u96 96) u127 127)⟩,⟨(R u79 Z556 79),(R u85 Z1482 85),(R u63 Z2388 63),Z3569⟩,⟨(R u76 Z814 76),(R u36 Z1728 36),(R (R Z2697 u100 100) u115 115),Z3775⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3986,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1068 85),(R u101 Z2000 101),(R u121 Z2943 121)⟩,⟨⟨Z377,Z4087,Z377,Z377⟩,(R u57 Z1251 57),(R u37 Z2287 37),Z3341⟩,⟨(R u79 Z656 79),Z1517,Z2444,Z3618⟩,⟨Z897,(R u51 Z1782 51),Z2768,Z3826⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4009,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1108 85),Z2046,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u65 Z446 65),Z4120,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1312 u28 28) u58 58),Z2342,Z3428⟩,⟨Z705,(R u63 (R u32 Z1557 32) 63),(R Z2487 u108 108),Z3672⟩,⟨Z932,(R u37 (R Z1888 u5 5) 37),Z2804,Z3876⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4030,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1166 85),(R u121 Z2102 121),(R Z3206 u122 122)⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4142,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,Z1381,Z2365,Z3509⟩,⟨(R u79 Z772 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2591 u122 122),Z3735⟩,⟨(R Z985 u115 115),(R u37 Z1911 37),Z2875,Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3952,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1039 u92 92),(R u37 Z1972 37),(R u57 Z2925 57)⟩,⟨⟨(R Z296 u69 69),Z4057,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1220,(R (R Z2195 u44 44) u59 59),Z3319⟩,⟨(R (R u76 (R Z612 u74 74) 76) u92 92),Z1496,(R Z2404 u15 15),Z3575⟩,⟨Z830,Z1755,(R u37 (R u21 Z2716 21) 37),Z3782⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3992,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1076,(R u36 Z2017 36),(R u121 Z3029 121)⟩,⟨⟨Z401,Z4093,Z401,Z401⟩,(R u121 Z1271 121),(R u101 Z2317 101),Z3359⟩,⟨Z671,Z1532,(R Z2459 u64 64),Z3652⟩,⟨Z903,(R (R Z1815 u100 100) u115 115),Z2776,Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4013,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1112 85),Z2053,(R Z3155 u127 127)⟩,⟨⟨Z465,Z4125,Z465,Z465⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),Z2346,Z3449⟩,⟨(R Z718 u74 74),(R u63 Z1566 63),Z2548,Z3707⟩,⟨Z944,(R u101 Z1892 101),(R u51 Z2813 51),Z3880⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4036,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1180,Z2135,(R u63 Z3231 63)⟩,⟨⟨(R u76 Z541 76),Z4146,(R u76 Z541 76),(R u76 Z541 76)⟩,(R Z1391 u92 92),Z2369,Z3515⟩,⟨Z777,(R u37 (R u1 Z1672 1) 37),(R u51 Z2613 51),Z3746⟩,⟨Z992,(R u101 Z1932 101),(R Z2883 u64 64),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3957,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1046 21),(R u101 Z1986 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u79 Z331 79),(R Z4062 u60 60),(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1229 u96 96),(R Z2217 u108 108),Z3325⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R u32 Z1504 32),(R u79 Z2415 79),Z3589⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1761 u100 100),(R u101 (R u85 Z2742 85) 101),Z3787⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3998,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1081 21),(R u36 Z2024 36),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z405,(R Z4098 u60 60),Z405,Z405⟩,Z1282,Z2330,Z3399⟩,⟨Z684,Z1544,Z2471,Z3658⟩,⟨Z920,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2792,Z3835⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4020,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1133 21),(R u57 Z2067 57),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z477,(R Z4130 u60 60),Z477,Z477⟩,Z1341,Z2351,Z3473⟩,⟨(R u79 Z751 79),(R (R Z1601 u96 96) u127 127),(R (R Z2565 u52 52) u58 58),Z3713⟩,⟨(R u51 Z954 51),(R u101 Z1898 101),(R u63 (R u51 Z2824 51) 63),Z3884⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4041,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u32 Z1190 32),(R Z2142 u58 58),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4157 u60 60),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R u21 Z1449 21),Z2373,Z3522⟩,⟨(R u32 Z797 32),(R u101 (R u65 Z1698 65) 101),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3756⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1937 101),Z2898,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3982,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1062 85),(R u101 Z1996 101),(R u121 Z2938 121)⟩,⟨⟨(R Z349 u69 69),Z4083,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1239 57),(R Z2221 u108 108),Z3331⟩,⟨(R (R Z642 u5 5) u15 15),(R u32 Z1513 32),(R Z2429 u127 127),Z3614⟩,⟨(R u85 (R u65 Z875 65) 85),(R u51 (R u36 Z1771 36) 51),Z2764,Z3810⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4002,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1103 85),(R u36 Z2030 36),Z3105⟩,⟨⟨(R u1 Z414 1),Z4115,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1305,Z2336,Z3422⟩,⟨Z691,(R Z1548 u96 96),(R Z2483 u108 108),Z3665⟩,⟨Z925,(R (R (R u36 Z1843 36) u44 44) u52 52),Z2796,Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4025,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1144 21),(R u57 Z2080 57),Z3199⟩,⟨⟨(R Z481 u12 12),Z4136,(R Z481 u12 12),(R Z481 u12 12)⟩,(R (R Z1365 u28 28) u59 59),Z2358,Z3496⟩,⟨(R u79 Z761 79),(R u32 Z1620 32),Z2583,Z3719⟩,⟨Z968,(R u37 Z1906 37),Z2859,Z3898⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4046,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u32 Z1197 32),(R (R (R Z2167 u74 74) u108 108) u122 122),Z3304⟩,⟨⟨(R u79 Z550 79),Z4163,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1470,Z2382,Z3563⟩,⟨(R u79 Z807 79),(R u36 Z1723 36),Z2688,Z3761⟩,⟨Z1022,Z1957,Z2906,Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3948,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1036 u92 92),(R u37 Z1969 37),Z2911⟩,⟨⟨Z287,Z4054,Z287,Z287⟩,Z1214,(R (R Z2191 u44 44) u59 59),(R (R Z3315 u96 96) u127 127)⟩,⟨(R u79 Z557 79),(R u85 Z1487 85),(R u63 Z2390 63),Z3570⟩,⟨(R u76 Z816 76),Z1729,(R (R Z2698 u100 100) u115 115),Z3776⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3989,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1069 85),Z2009,(R u121 Z2944 121)⟩,⟨⟨Z378,Z4088,Z378,Z378⟩,Z1256,Z2299,Z3351⟩,⟨(R u79 Z657 79),Z1518,Z2450,Z3619⟩,⟨Z898,(R u51 Z1785 51),Z2770,Z3827⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4010,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1109 85),Z2047,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u65 Z449 65),(R Z4121 u60 60),(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1313 u58 58),Z2343,Z3430⟩,⟨Z707,(R u32 Z1558 32),Z2488,Z3680⟩,⟨Z936,(R u101 Z1889 101),Z2806,Z3877⟩⟩,⟨⟨⟨(R u36 Z151 36),(R Z4031 u60 60),(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1167 85),(R u121 Z2106 121),(R Z3207 u122 122)⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4143,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,(R Z1388 u92 92),Z2366,Z3510⟩,⟨(R u79 Z773 79),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z2592 u122 122),Z3737⟩,⟨(R Z988 u115 115),(R u37 Z1913 37),(R (R Z2880 u52 52) u64 64),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3953,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1040 u92 92),(R u37 Z1974 37),(R u57 Z2926 57)⟩,⟨⟨(R Z297 u69 69),Z4059,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1221,(R Z2196 u59 59),Z3321⟩,⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z1500,Z2409,Z3577⟩,⟨(R u21 (R u1 Z836 1) 21),Z1756,(R u37 (R u21 Z2719 21) 37),Z3783⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3995,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1077 21),Z2019,(R u121 Z3041 121)⟩,⟨⟨Z402,Z4095,Z402,Z402⟩,(R u121 Z1274 121),(R u101 Z2320 101),Z3372⟩,⟨Z675,Z1533,(R (R Z2460 u44 44) u64 64),Z3653⟩,⟨Z904,(R u36 Z1819 36),Z2777,Z3831⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4014,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1129,Z2057,Z3158⟩,⟨⟨Z466,Z4127,Z466,Z466⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),Z2347,Z3458⟩,⟨(R Z719 u74 74),(R u63 Z1571 63),Z2560,Z3708⟩,⟨(R u51 Z945 51),(R u101 Z1894 101),(R u63 Z2814 63),Z3881⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4037,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1182,(R (R Z2138 u44 44) u58 58),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u76 Z542 76),Z4154,(R u76 Z542 76),(R u76 Z542 76)⟩,(R Z1392 u92 92),Z2370,Z3517⟩,⟨(R u32 Z791 32),(R u37 (R u1 Z1677 1) 37),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3747⟩,⟨Z1001,(R u101 Z1933 101),(R (R Z2884 u52 52) u64 64),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3958 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),(R u121 Z2935 121)⟩,⟨⟨(R u79 Z334 79),Z4063,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1230 u96 96),(R Z2218 u108 108),Z3326⟩,⟨(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),Z1507,(R u79 Z2417 79),Z3591⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1762 u100 100),(R u101 (R u85 Z2745 85) 101),Z3789⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3999,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1082 21),Z2025,(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨⟨Z406,Z4099,Z406,Z406⟩,Z1288,Z2332,Z3401⟩,⟨Z687,Z1545,Z2475,Z3660⟩,⟨Z922,(R (R u36 Z1840 36) u44 44),Z2793,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4021,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1140 21),(R u57 Z2070 57),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z478,Z4131,Z478,Z478⟩,Z1358,Z2353,Z3488⟩,⟨(R u79 Z754 79),(R u32 Z1608 32),(R (R Z2567 u52 52) u58 58),Z3715⟩,⟨(R u51 Z956 51),(R u101 Z1901 101),(R u63 Z2826 63),Z3885⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4042,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u32 Z1191 32),(R (R Z2143 u44 44) u58 58),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R u76 Z546 76),Z4158,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u21 Z1452 21),Z2374,Z3524⟩,⟨(R (R Z799 u12 12) u15 15),(R u101 (R u65 Z1703 65) 101),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3758⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1938 101),Z2900,(R Z3915 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3983,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1064 85),(R u101 Z1997 101),(R u121 Z2939 121)⟩,⟨⟨Z353,Z4084,Z353,Z353⟩,(R u57 Z1242 57),Z2222,Z3333⟩,⟨(R u79 Z645 79),(R u32 Z1514 32),Z2435,Z3615⟩,⟨Z883,(R u51 (R u36 Z1773 36) 51),Z2765,Z3816⟩⟩,⟨⟨⟨Z88,Z4006,Z88,Z88⟩,(R u85 Z1104 85),Z2031,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u1 Z417 1),Z4116,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1309 u28 28),Z2339,Z3424⟩,⟨Z697,(R Z1550 u96 96),(R Z2484 u108 108),Z3666⟩,⟨Z927,(R (R (R u36 Z1844 36) u44 44) u52 52),Z2797,Z3873⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4026,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1145 21),(R u121 Z2093 121),Z3200⟩,⟨⟨Z512,Z4137,Z512,Z512⟩,(R (R Z1366 u28 28) u59 59),Z2359,Z3501⟩,⟨(R u79 Z762 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2586,Z3721⟩,⟨Z970,(R u37 Z1907 37),Z2862,Z3899⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4047 u60 60),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u32 Z1199 32),(R (R Z2168 u74 74) u122 122),Z3307⟩,⟨⟨(R u79 Z551 79),(R Z4165 u60 60),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u85 Z1475 85),Z2383,Z3564⟩,⟨(R u79 (R u76 Z808 76) 79),(R u36 Z1724 36),Z2691,Z3762⟩,⟨Z1025,Z1958,Z2907,Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3950,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1037 u92 92),(R u37 Z1970 37),(R u57 Z2923 57)⟩,⟨⟨Z288,Z4055,Z288,Z288⟩,Z1215,(R (R Z2193 u44 44) u59 59),Z3317⟩,⟨Z558,(R u85 Z1490 85),(R u63 Z2394 63),Z3572⟩,⟨Z818,Z1732,Z2700,Z3778⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3990,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1073 85),Z2011,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z379,Z4091,Z379,Z379⟩,(R u121 Z1265 121),(R u101 Z2304 101),Z3352⟩,⟨(R u79 Z660 79),Z1519,(R (R Z2456 u44 44) u64 64),Z3620⟩,⟨Z899,Z1809,Z2771,Z3828⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4011 u60 60),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1110 85),Z2051,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z450 65),Z4122,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1314 u28 28) u58 58),Z2344,Z3441⟩,⟨Z713,(R u63 (R u32 Z1560 32) 63),(R u57 (R u51 Z2490 51) 57),Z3689⟩,⟨Z941,(R u101 Z1890 101),(R u63 (R u51 Z2811 51) 63),Z3878⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4032,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u85 Z1168 85),Z2117,(R Z3209 u122 122)⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z4144,(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,(R Z1389 u92 92),Z2367,Z3512⟩,⟨(R u79 Z775 79),Z1659,(R Z2593 u122 122),Z3739⟩,⟨Z989,(R u37 Z1915 37),(R (R Z2881 u52 52) u64 64),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3955,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1041 u92 92),Z1983,(R u57 Z2927 57)⟩,⟨⟨(R Z298 u69 69),Z4060,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1224,Z2211,Z3322⟩,⟨(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),(R u32 Z1501 32),(R u79 Z2412 79),Z3578⟩,⟨(R u21 (R u1 Z842 1) 21),Z1758,(R u37 (R u21 Z2720 21) 37),Z3784⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3996,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1078 21),(R u36 Z2022 36),Z3083⟩,⟨⟨Z403,Z4096,Z403,Z403⟩,(R u121 Z1277 121),Z2325,Z3384⟩,⟨Z677,Z1536,(R (R Z2461 u44 44) u64 64),Z3654⟩,⟨Z906,(R u36 Z1822 36),Z2778,Z3832⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4017,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1130 21),(R Z2060 u100 100),Z3166⟩,⟨⟨Z469,Z4128,Z469,Z469⟩,(R (R Z1339 u74 74) u122 122),Z2348,Z3470⟩,⟨(R Z720 u74 74),(R u79 Z1591 79),(R (R Z2562 u52 52) u58 58),Z3710⟩,⟨(R u51 Z946 51),(R u101 Z1895 101),(R u63 Z2815 63),Z3882⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4039,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u32 Z1187 32),(R (R Z2140 u44 44) u58 58),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4155,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,Z1393,Z2371,Z3519⟩,⟨Z792,(R u37 (R u1 Z1678 1) 37),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3749⟩,⟨(R Z1010 u28 28),(R u101 Z1934 101),(R (R Z2885 u52 52) u64 64),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3959,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1060 85),(R u101 Z1988 101),(R u121 Z2936 121)⟩,⟨⟨(R u79 Z335 79),Z4081,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1232 u96 96),(R Z2219 u108 108),Z3327⟩,⟨(R (R Z639 u5 5) u15 15),(R u32 Z1511 32),(R u79 Z2421 79),Z3602⟩,⟨(R u85 (R u65 Z868 65) 85),Z1765,(R u101 (R u85 Z2746 85) 101),Z3791⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4000,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1083 21),(R u36 Z2028 36),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨(R u1 Z408 1),Z4100,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1293,Z2333,Z3412⟩,⟨Z688,Z1546,Z2477,Z3661⟩,⟨Z923,(R (R u36 Z1841 36) u52 52),Z2794,Z3861⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4023,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1142 21),(R u57 Z2074 57),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z479,Z4133,Z479,Z479⟩,(R (R Z1363 u28 28) u59 59),Z2354,Z3491⟩,⟨(R u79 Z756 79),(R u32 Z1609 32),Z2579,Z3716⟩,⟨Z957,(R u101 (R Z1904 u69 69) 101),Z2842,Z3886⟩⟩,⟨⟨⟨Z179,Z4044,Z179,Z179⟩,(R u32 Z1193 32),(R (R Z2164 u108 108) u122 122),Z3301⟩,⟨⟨(R u76 Z547 76),Z4159,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u21 Z1458 21),Z2375,Z3525⟩,⟨(R u79 (R u76 Z804 76) 79),(R u101 (R u65 Z1704 65) 101),Z2684,Z3759⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1939 101),Z2902,Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3984,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1065 85),(R u101 Z1998 101),(R u121 Z2940 121)⟩,⟨⟨Z370,Z4085,Z370,Z370⟩,(R u57 Z1245 57),Z2276,Z3337⟩,⟨(R u79 Z647 79),(R u32 Z1515 32),Z2437,Z3616⟩,⟨Z894,(R u36 Z1774 36),Z2766,Z3817⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4007,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1106 85),Z2035,(R u57 Z3111 57)⟩,⟨⟨Z429,Z4118,Z429,Z429⟩,(R (R Z1310 u28 28) u58 58),Z2340,Z3425⟩,⟨Z700,Z1553,Z2485,Z3668⟩,⟨Z929,(R u37 Z1873 37),Z2802,Z3874⟩⟩,⟨⟨⟨Z139,Z4028,Z139,Z139⟩,(R u85 Z1156 85),(R u121 Z2096 121),Z3204⟩,⟨⟨Z528,(R Z4138 u60 60),Z528,Z528⟩,(R Z1367 u59 59),Z2361,Z3505⟩,⟨(R u79 Z763 79),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z2588 u122 122),Z3722⟩,⟨Z979,(R u37 Z1908 37),Z2863,Z3900⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4048,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u32 Z1200 32),(R (R (R Z2169 u74 74) u108 108) u122 122),(R (R Z3312 u96 96) u127 127)⟩,⟨Z554,(R u85 Z1478 85),(R u63 Z2385 63),Z3566⟩,⟨(R u79 (R u76 Z810 76) 79),(R u36 Z1726 36),(R (R Z2694 u100 100) u115 115),Z3763⟩,⟨Z1027,(R u37 Z1959 37),Z2908,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3951,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1038,(R u37 Z1971 37),(R u57 Z2924 57)⟩,⟨⟨Z290,Z4056,Z290,Z290⟩,Z1218,(R (R Z2194 u44 44) u59 59),Z3318⟩,⟨(R u76 Z596 76),(R u85 Z1493 85),(R u63 Z2399 63),Z3574⟩,⟨(R u76 Z821 76),Z1737,(R u37 (R u21 Z2710 21) 37),Z3780⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3991,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u36 Z2016 36),(R u121 Z3028 121)⟩,⟨⟨Z400,Z4092,Z400,Z400⟩,(R u121 Z1268 121),(R u101 Z2311 101),Z3357⟩,⟨(R Z669 u69 69),Z1525,(R (R Z2458 u44 44) u64 64),Z3641⟩,⟨Z901,(R (R Z1814 u100 100) u115 115),Z2775,Z3829⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4012 u60 60),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1111 85),Z2052,(R u121 Z3138 121)⟩,⟨⟨(R Z455 u74 74),Z4124,(R Z455 u74 74),(R Z455 u74 74)⟩,(R (R Z1336 u92 92) u122 122),Z2345,Z3447⟩,⟨Z717,(R u63 (R u32 Z1562 32) 63),Z2541,Z3696⟩,⟨(R u51 Z943 51),(R u101 Z1891 101),(R u51 Z2812 51),Z3879⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4034,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1169 85),Z2122,(R Z3210 u122 122)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4145 u60 60),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R Z1390 u92 92),Z2368,Z3514⟩,⟨(R u79 Z776 79),(R u37 (R u1 Z1666 1) 37),(R u51 Z2607 51),Z3742⟩,⟨Z990,Z1931,(R Z2882 u52 52),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3956,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1044 21),(R u101 Z1985 101),(R u57 Z2928 57)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4061,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1227,Z2214,Z3323⟩,⟨(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),(R u32 Z1503 32),Z2413,Z3579⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1760 u100 100),(R u101 (R u85 Z2736 85) 101),Z3786⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3997,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1080 21),(R u36 Z2023 36),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z404,(R Z4097 u60 60),Z404,Z404⟩,(R u121 Z1280 121),Z2329,Z3397⟩,⟨Z683,Z1543,Z2464,Z3656⟩,⟨Z908,(R u36 Z1831 36),Z2790,Z3833⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4018,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1131 21),Z2064,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z476,Z4129,Z476,Z476⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),Z2349,Z3471⟩,⟨(R Z723 u74 74),(R u79 Z1596 79),(R (R Z2563 u52 52) u58 58),Z3712⟩,⟨Z953,(R u101 Z1896 101),(R u63 (R u51 Z2823 51) 63),Z3883⟩⟩,⟨⟨⟨Z173,Z4040,Z173,Z173⟩,Z1189,(R (R Z2141 u44 44) u58 58),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4156 u60 60),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,Z1447,Z2372,Z3521⟩,⟨(R u32 Z793 32),(R u101 (R u65 Z1692 65) 101),(R (R u51 Z2617 51) u52 52),Z3752⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1936 101),Z2897,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3981,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1061 85),(R u101 Z1995 101),(R u121 Z2937 121)⟩,⟨⟨(R u79 Z344 79),Z4082,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1235,(R Z2220 u108 108),Z3328⟩,⟨(R (R Z640 u5 5) u15 15),(R u32 Z1512 32),(R u79 Z2426 79),Z3613⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1770 36),Z2753,Z3792⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4001,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1085 21),(R u36 Z2029 36),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨(R u1 Z411 1),Z4114,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1296,Z2335,Z3420⟩,⟨Z690,(R Z1547 u96 96),(R Z2482 u108 108),Z3663⟩,⟨Z924,(R (R (R u36 Z1842 36) u44 44) u52 52),Z2795,Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4024,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1143 21),(R u57 Z2076 57),Z3194⟩,⟨⟨(R Z480 u12 12),Z4135,(R Z480 u12 12),(R Z480 u12 12)⟩,(R (R Z1364 u28 28) u59 59),Z2356,Z3495⟩,⟨(R u79 Z760 79),(R u32 Z1614 32),Z2580,Z3718⟩,⟨Z967,Z1905,(R (R Z2858 u115 115) u127 127),Z3896⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4045,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u32 Z1196 32),(R (R (R Z2166 u74 74) u108 108) u122 122),Z3302⟩,⟨⟨(R u76 Z548 76),(R Z4162 u60 60),(R u76 Z548 76),(R u76 Z548 76)⟩,(R u21 Z1462 21),Z2379,Z3557⟩,⟨(R u79 Z805 79),Z1712,Z2686,Z3760⟩,⟨Z1019,(R u101 Z1941 101),Z2903,Z3941⟩⟩⟩,⟨⟨⟨⟨Z35,Z3985,Z35,Z35⟩,(R u85 Z1066 85),(R u101 Z1999 101),(R u121 Z2941 121)⟩,⟨⟨Z376,Z4086,Z376,Z376⟩,(R u57 Z1248 57),(R u37 Z2278 37),Z3339⟩,⟨(R u79 Z648 79),(R u32 Z1516 32),Z2439,Z3617⟩,⟨Z896,(R u51 (R u36 Z1775 36) 51),Z2767,Z3823⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4008,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1107 85),Z2045,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z443 65),Z4119,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1311 u28 28) u58 58),Z2341,Z3427⟩,⟨Z701,(R u32 Z1554 32),(R Z2486 u108 108),Z3670⟩,⟨Z930,(R u37 Z1879 37),Z2803,Z3875⟩⟩,⟨⟨⟨Z141,Z4029,Z141,Z141⟩,(R u85 Z1157 85),(R u121 Z2100 121),(R Z3205 u122 122)⟩,⟨⟨Z532,Z4139,Z532,Z532⟩,Z1378,Z2362,Z3508⟩,⟨(R u79 Z771 79),(R (R u32 Z1630 32) u64 64),(R Z2589 u122 122),Z3724⟩,⟨(R Z984 u115 115),(R u37 Z1910 37),Z2869,Z3901⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4051,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1201,Z2170,(R (R Z3313 u96 96) u127 127)⟩,⟨(R u79 Z555 79),(R u85 Z1481 85),Z2387,Z3568⟩,⟨(R u79 Z812 79),(R u36 Z1727 36),(R (R Z2696 u100 100) u115 115),Z3764⟩,⟨Z1028,(R u37 Z1960 37),Z2909,Z3945⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
