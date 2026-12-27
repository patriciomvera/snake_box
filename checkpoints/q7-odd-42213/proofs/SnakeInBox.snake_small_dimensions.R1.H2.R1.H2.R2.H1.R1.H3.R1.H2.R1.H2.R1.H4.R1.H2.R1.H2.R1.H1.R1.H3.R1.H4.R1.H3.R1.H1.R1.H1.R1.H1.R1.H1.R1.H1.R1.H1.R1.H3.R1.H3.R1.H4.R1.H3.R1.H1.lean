import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s2752164 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139648178307096) (lf 57349) (lf 57349)) (lf 125906229436549) (lf 6241787981) (lf 1941613)) (node (node (lf 84122371432583) (lf 11275165736) (lf 84122371432583) (lf 84122371432583)) (lf 368677) (lf 8043744303020015894674) (lf 140754200477928)) (node (node (lf 29139004497941) (lf 17046683755) (lf 29139004497941) (lf 29139004497941)) (lf 99517816152213) (lf 139103053766869) (lf 3227913)) (node (lf 720660063086346376) (lf 1728707) (lf 1153045214430625952) (lf 3342667))) (node (node (node (lf 1089541) (lf 139648446742556) (lf 1089541) (lf 1089541)) (lf 11745419399) (lf 8707854109071898083468) (lf 8523735087)) (node (node (lf 9887797121271134789636) (lf 14228676692) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3154436111) (lf 1761367) (lf 141304224768221)) (node (lf 117108525670547) (lf 1107989974287270054) (lf 9298167940976811278492) (lf 3277083)) (node (lf 6241361941) (lf 125908377182341) (lf 130307766132933) (lf 3260781))) (node (node (node (lf 11074183301) (lf 11274616867) (lf 11074183301) (lf 11074183301)) (lf 97318121808009) (lf 14966972559) (lf 7382630448)) (node (node (lf 1187857) (lf 16913170516) (lf 1187857) (lf 1187857)) (lf 3288719401) (lf 9076798001593970114710) (lf 141304358985951)) (node (lf 7822230220957885309060) (lf 1531963) (lf 69825364418639) (lf 3244331)) (node (lf 123156108116120) (lf 127008023044231) (lf 60480052314150) (lf 85771570872336))) (node (node (node (lf 13355786375) (lf 876579) (lf 13355786375) (lf 13355786375)) (lf 876603) (lf 14027432081) (lf 1859795)) (node (node (lf 3025491222364862709779) (lf 139653010145376) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 97318323159184) (lf 9224371956933029675162) (lf 141304224751841)) (node (lf 14429642899) (lf 1423169371576303644) (lf 1843297) (lf 3195205)) (node (lf 55528894308389) (lf 876621) (lf 136904835915945) (lf 85772107743256)))) (node (node (node (node (lf 286739) (lf 92369446043676) (lf 286739) (lf 286739)) (lf 8412526037914533249156) (lf 7315628109) (lf 13429720636300764741676)) (node (node (lf 10268778631) (lf 139649252048936) (lf 10268778631) (lf 10268778631)) (lf 11879686309) (lf 50583239802948) (lf 140754200363192)) (node (node (lf 46732801155093) (lf 17047715966) (lf 46732801155093) (lf 46732801155093)) (lf 828761849185206420) (lf 139103322218709) (lf 3326221)) (node (lf 828750302635262088) (lf 55531042021381) (lf 15504023779) (lf 3178845))) (node (node (node (lf 4630585349) (lf 12080021534) (lf 4630585349) (lf 4630585349)) (lf 1384489) (lf 7449747535) (lf 140203773452495)) (node (node (lf 112710479126669) (lf 15436636262) (lf 112710479126669) (lf 112710479126669)) (lf 12819243183) (lf 51682885648454) (lf 140754468946140)) (node (lf 117108525703317) (lf 1107989973884518550) (lf 53332690034775) (lf 3195173)) (node (lf 990879889489084556) (lf 56630687883271) (lf 1062977070778040516) (lf 3244399))) (node (node (node (lf 1105927) (lf 1597475) (lf 1105927) (lf 1105927)) (lf 6789194545579406164104) (lf 6510223439) (lf 1007667)) (node (node (lf 360314359609671688) (lf 126458199326806) (lf 360314359609671688) (lf 360314359609671688)) (lf 26941055115281) (lf 8255152219) (lf 141304358756543)) (node (lf 17044108140551) (lf 1007675) (lf 105784551419033653416149022) (lf 3227955)) (node (lf 303139) (lf 13356277897) (lf 128108608413863) (lf 92368640737296))) (node (node (node (lf 13355901063) (lf 16644333688) (lf 13355901063) (lf 13355901063)) (lf 1532077) (lf 1728595) (lf 17114800375)) (node (node (lf 14161191059) (lf 136354743648356) (lf 14161191059) (lf 14161191059)) (lf 11289668610479358230546) (lf 51133398294557) (lf 3162371)) (node (lf 13745439023113) (lf 4228243487) (lf 53332622934096) (lf 3342661)) (node (lf 88253503491431971867082756) (lf 1486246157188972620) (lf 15638241449) (lf 92369177608216)))) (node (node (node (node (lf 1335429) (lf 117658213859356) (lf 1335429) (lf 1335429)) (lf 56627600613383) (lf 15906513101) (lf 139104127393965)) (node (node (lf 92919001325701) (lf 123157382692916) (lf 92919001325701) (lf 92919001325701)) (lf 15906218149) (lf 121510330785941) (lf 13946306040904549089338)) (node (lf 83417800140907063963435012) (lf 12416606375) (lf 139103322218653) (lf 3227925)) (node (lf 10404369013426501148690) (lf 14295867589) (lf 59930162520101) (lf 3342685))) (node (node (node (lf 2508919334607006007301) (lf 15033171998) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 26391030841380) (lf 7449862223) (lf 1144045712696787118)) (node (node (lf 918828892453707908) (lf 17047249022) (lf 918828892453707908) (lf 918828892453707908)) (lf 11745419407) (lf 122609976631495) (lf 69827243663423)) (node (lf 99516339626117) (lf 12416524441) (lf 69825498701911) (lf 3326245)) (node (lf 423355409148067854) (lf 15503843527) (lf 1062977070777794724) (lf 3252619))) (node (node (node (lf 4764803079) (lf 14362001443) (lf 4764803079) (lf 4764803079)) (lf 8560118009301034123400) (lf 53331750395921) (lf 67076786634802)) (node (node (lf 7674638256168252850312) (lf 16913186902) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 401449) (lf 6376087579) (lf 9445881521099734106302)) (node (lf 47830836371463) (lf 16845856923) (lf 140202833862875) (lf 3195197)) (node (lf 1351843) (lf 127557309087940) (lf 9076870068535266394278) (lf 117657408552976))) (node (node (node (lf 13745036271623) (lf 17046986878) (lf 13745036271623) (lf 13745036271623)) (lf 1925295) (lf 6107619411) (lf 17114783975)) (node (node (lf 7748434236364146507923) (lf 15772467302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1532083) (lf 51132995575837) (lf 3252619)) (node (lf 1677901832) (lf 11732696719070832476190) (lf 123710025113761) (lf 3260743)) (node (lf 95119098552453) (lf 1695939) (lf 893035) (lf 117657945423896)))) (node (node (node (node (lf 1597575) (lf 10469859356) (lf 1597575) (lf 1597575)) (lf 127005338443943) (lf 13758931085) (lf 8523735143)) (node (node (lf 10268844169) (lf 15772057652) (lf 10268844169) (lf 10268844169)) (lf 3288719399) (lf 120960574963860) (lf 17114816731)) (node (lf 86321931657363) (lf 12819259543) (lf 139103053652125) (lf 3211543)) (node (lf 1286173) (lf 14295801989) (lf 59380406698020) (lf 3342687))) (node (node (node (lf 13221568645) (lf 1925150) (lf 13221568645) (lf 13221568645)) (lf 97318121824421) (lf 14966972615) (lf 7315529777)) (node (node (lf 113809185431687) (lf 126458065109076) (lf 113809185431687) (lf 113809185431687)) (lf 16040452239) (lf 999917328870719638) (lf 69827176546366)) (node (lf 6641530511650192507012) (lf 136901614280873) (lf 69825498701855) (lf 3309863)) (node (lf 123705863938201) (lf 15503777927) (lf 61029808136231) (lf 3277179))) (node (node (node (lf 4764917767) (lf 15301640227) (lf 4764917767) (lf 4764917767)) (lf 876589) (lf 15101206735) (lf 2023603)) (node (node (lf 3422724115) (lf 15033262176) (lf 3422724115) (lf 3422724115)) (lf 97318390276241) (lf 14967070931) (lf 9408965512754617893054)) (node (lf 118207768879251) (lf 434221) (lf 140202699612375) (lf 3277119)) (node (lf 1351717) (lf 127557309087880) (lf 136904835916005) (lf 9664552976))) (node (node (node (lf 22541666164741) (lf 117659019165736) (lf 22541666164741) (lf 22541666164741)) (lf 1417261) (lf 14295916691) (lf 2023655)) (node (node (lf 46730922074131) (lf 16643981419) (lf 46730922074131) (lf 46730922074131)) (lf 3557187605) (lf 12839366271999003951132) (lf 3326211)) (node (lf 101715631349909) (lf 516145) (lf 1013431976714698912) (lf 3195211)) (node (lf 125905424130181) (lf 1925339) (lf 1941739) (lf 10201423896))))) (node (node (node (node (node (lf 155653) (lf 10469228572) (lf 155653) (lf 155653)) (lf 6641602578041397330052) (lf 7315529805) (lf 7315693645)) (node (node (lf 92918464454791) (lf 15771959336) (lf 92918464454791) (lf 92918464454791)) (lf 7315234853) (lf 1744981) (lf 1153058410315186360)) (node (node (lf 46731190542357) (lf 17047576702) (lf 46731190542357) (lf 46731190542357)) (lf 101716973625493) (lf 121510733455517) (lf 3293449)) (node (lf 828750302635278484) (lf 1859779) (lf 1859683) (lf 3211601))) (node (node (node (lf 872488965) (lf 286750) (lf 872488965) (lf 872488965)) (lf 15503581351) (lf 1695823) (lf 69826438291535)) (node (node (lf 86321394720901) (lf 14362894422) (lf 86321394720901) (lf 86321394720901)) (lf 7449468967) (lf 52232641470535) (lf 141304224653533)) (node (lf 117110136283283) (lf 1107989974287270038) (lf 9298154428528259072156) (lf 3293467)) (node (lf 414347110381682700) (lf 8412670172895966150788) (lf 130307766132901) (lf 3309933))) (node (node (node (lf 13221666949) (lf 11275624488) (lf 13221666949) (lf 13221666949)) (lf 101716168319113) (lf 16040714383) (lf 7248412720)) (node (node (lf 44533509398543) (lf 139652204838996) (lf 44533509398543) (lf 44533509398543)) (lf 3288719377) (lf 1794139) (lf 141304358985919)) (node (lf 1237015) (lf 516155) (lf 52232641437727) (lf 3260715)) (node (lf 123156108116112) (lf 8486466157489704943750) (lf 128108608643271) (lf 9663922192))) (node (node (node (lf 11208351879) (lf 1925155) (lf 11208351879) (lf 11208351879)) (lf 10994736881380318609442) (lf 123709085556881) (lf 1859763)) (node (node (lf 10134659219) (lf 126459138850916) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 1810525) (lf 141304291885280)) (node (lf 14429642887) (lf 1564735) (lf 53332690051153) (lf 3227973)) (node (lf 55528088969221) (lf 745551) (lf 15638257833) (lf 10200793112)))) (node (node (node (node (lf 1161947396767268868) (lf 98966515908636) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 8412526040113556504708) (lf 3984911095072614285324) (lf 139104127590605)) (node (node (lf 11342520455) (lf 13087703092) (lf 11342520455) (lf 11342520455)) (lf 11879686285) (lf 50583239802900) (lf 2056315)) (node (lf 46731190509573) (lf 99517749035156) (lf 123709890928797) (lf 3244303)) (node (lf 1269787) (lf 1459221260487196741) (lf 8634112179769926238370) (lf 3244381))) (node (node (node (lf 2483200005) (lf 1597470) (lf 2483200005) (lf 2483200005)) (lf 26940786663461) (lf 6375989319) (lf 140203773452463)) (node (node (lf 112710479093893) (lf 1925315) (lf 112710479093893) (lf 112710479093893)) (lf 11879702671) (lf 51682885648406) (lf 139105000063196)) (node (lf 99516071190661) (lf 12416622761) (lf 69825498701915) (lf 3227941)) (node (lf 990878240020267148) (lf 1468220762757849094) (lf 1062977070778040484) (lf 3285391))) (node (node (node (lf 1006706695) (lf 1597603) (lf 1006706695) (lf 1006706695)) (lf 8560118009301034123428) (lf 53331750412305) (lf 811091)) (node (node (lf 6493974569610265067656) (lf 14362173526) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288703017) (lf 6241869851) (lf 140204578824383)) (node (lf 47830836387863) (lf 12819325083) (lf 105785658228184424664121374) (lf 3277107)) (node (lf 319523) (lf 15638077639) (lf 127008828350631) (lf 98965710602256))) (node (node (node (lf 13356032135) (lf 2064419) (lf 13356032135) (lf 13356032135)) (lf 1925293) (lf 5839167571) (lf 16712130791)) (node (node (lf 12013723795) (lf 16913301604) (lf 12013723795) (lf 12013723795)) (lf 1482931) (lf 53332555767885) (lf 3187075)) (node (lf 13745371906056) (lf 8523341871) (lf 6510329936) (lf 3162439)) (node (lf 88255274378863047984037892) (lf 1695949) (lf 16712016041) (lf 98966247473176)))) (node (node (node (node (lf 1597573) (lf 123155772080156) (lf 1597573) (lf 1597573)) (lf 10846892702916925472774) (lf 14027432077) (lf 1067481769849749676)) (node (node (lf 10268778629) (lf 125356405981236) (lf 10268778629) (lf 10268778629)) (lf 15906218125) (lf 117112149942421) (lf 17114833147)) (node (lf 83418980732527781374738436) (lf 12819308711) (lf 139103053717709) (lf 3277077)) (node (lf 120407060603027) (lf 15369609413) (lf 55531981545509) (lf 3211615))) (node (node (node (lf 9463472261) (lf 15301640222) (lf 9463472261) (lf 9463472261)) (lf 22542538801160) (lf 14027448519) (lf 7449976913)) (node (node (lf 25840603766799) (lf 117661971955796) (lf 25840603766799) (lf 25840603766799)) (lf 16040452263) (lf 122609976631447) (lf 69827243532351)) (node (lf 117108525670533) (lf 16711622825) (lf 53332690001951) (lf 3211559)) (node (lf 423372451913875470) (lf 13893165191) (lf 1892455) (lf 3162491))) (node (node (node (lf 1543626759) (lf 14362632278) (lf 1543626759) (lf 1543626759)) (lf 8560118009301034107016) (lf 5436448785) (lf 2056439)) (node (node (lf 7674638256168252833928) (lf 139652339056726) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288670225) (lf 4501428942933745877018) (lf 9445881521099733975230)) (node (lf 10256524826167014998022) (lf 1126004372998078618) (lf 123710025162959) (lf 3277117)) (node (lf 1368227) (lf 114362498449544) (lf 9076843046387410583718) (lf 123154966773776))) (node (node (node (lf 22541129293831) (lf 98967321215016) (lf 22541129293831) (lf 22541129293831)) (lf 1532067) (lf 5839151123) (lf 17114783959)) (node (node (lf 1220629) (lf 136354877866086) (lf 1220629) (lf 1220629)) (lf 1466515) (lf 12839366271999406669852) (lf 3260675)) (node (lf 1677885448) (lf 17114325179) (lf 141302345490593) (lf 3293511)) (node (lf 125905692598437) (lf 1794255) (lf 909419) (lf 123155503644696)))) (node (node (node (node (lf 1335443) (lf 15771861020) (lf 1335443) (lf 1335443)) (lf 11342766215) (lf 15906611405) (lf 7449927759)) (node (node (lf 11342585993) (lf 136351522422836) (lf 11342585993) (lf 11342585993)) (lf 4228259887) (lf 117112082825364) (lf 17114816699)) (node (lf 99516071190675) (lf 12013854871) (lf 9298167940976811344076) (lf 3277079)) (node (lf 1946378261) (lf 15369543813) (lf 55531914428452) (lf 3309923))) (node (node (node (lf 10000375941) (lf 16643981342) (lf 10000375941) (lf 10000375941)) (lf 92919941079177) (lf 16040714439) (lf 7382859856)) (node (node (lf 113811198713999) (lf 14227955796) (lf 113811198713999) (lf 113811198713999)) (lf 1450033) (lf 1108007568553951382) (lf 69827176415294)) (node (lf 7822122132367603810436) (lf 136901614280857) (lf 69825364451415) (lf 3326247)) (node (lf 123705863938193) (lf 127008023109831) (lf 60480052543558) (lf 3309947))) (node (node (node (lf 4765048839) (lf 15302156388) (lf 4765048839) (lf 4765048839)) (lf 483375) (lf 14027448465) (lf 2056419)) (node (node (lf 1812127763) (lf 15772418144) (lf 1812127763) (lf 1812127763)) (lf 97318457409704) (lf 16846151899) (lf 141304359002361)) (node (lf 10268893319) (lf 434205) (lf 140202699579599) (lf 3326271)) (node (lf 29140078370853) (lf 127557309071496) (lf 15638257893) (lf 136349106503696))) (node (node (node (lf 22541666230281) (lf 123156577386536) (lf 22541666230281) (lf 22541666230281)) (lf 3288703013) (lf 14698602707) (lf 2023639)) (node (node (lf 46731190509587) (lf 16644923512) (lf 46731190509587) (lf 46731190509587)) (lf 29140480991253) (lf 123709890978005) (lf 3350935)) (node (lf 101715094446217) (lf 507952) (lf 1153045214564941984) (lf 3244363)) (node (lf 99517413499013) (lf 1053962173398220994) (lf 1958123) (lf 15771828248))))) (node (node (node (node (node (lf 155655) (lf 10469269532) (lf 155655) (lf 155655)) (lf 8412526040113757855906) (lf 6241755205) (lf 7315693613)) (node (node (lf 9731907719) (lf 136350717116456) (lf 9731907719) (lf 9731907719)) (lf 368653) (lf 46734814781461) (lf 140754200477880)) (node (node (lf 29138736029701) (lf 16913465464) (lf 29138736029701) (lf 29138736029701)) (lf 101167217918116) (lf 139103053766813) (lf 3326217)) (node (lf 828746454143238280) (lf 1613893) (lf 6913040483) (lf 3244369))) (node (node (node (lf 1409359877) (lf 1335326) (lf 1409359877) (lf 1409359877)) (lf 15503515783) (lf 5436465223) (lf 69826438291503)) (node (node (lf 95117487743109) (lf 15033983072) (lf 95117487743109) (lf 95117487743109)) (lf 7449600047) (lf 47834326425623) (lf 1153060609606910172)) (node (lf 86321931657349) (lf 1107986675349635222) (lf 9298167940976408625308) (lf 3326235)) (node (lf 88521223348365) (lf 1630279) (lf 128108474179749) (lf 3342701))) (node (node (node (lf 13221798021) (lf 12080021539) (lf 13221798021) (lf 13221798021)) (lf 101716705222793) (lf 8781650092566125265038) (lf 1007715)) (node (node (lf 216182128902242312) (lf 123159664394326) (lf 216182128902242312) (lf 216182128902242312)) (lf 401455) (lf 6376104027) (lf 141304358887647)) (node (lf 17044108140563) (lf 483379) (lf 69825364418591) (lf 3309867)) (node (lf 123156108083344) (lf 14027382981) (lf 131407277777095) (lf 9663963152))) (node (node (node (lf 13355835527) (lf 1335403) (lf 13355835527) (lf 13355835527)) (lf 1433773) (lf 15101206673) (lf 1728691)) (node (node (lf 10403094675) (lf 15301697636) (lf 10403094675) (lf 10403094675)) (lf 3959857203) (lf 53332555817045) (lf 141304291852512)) (node (lf 963853893275631750) (lf 4228341791) (lf 53332622934096) (lf 3260741)) (node (lf 55528894341157) (lf 876623) (lf 16712016101) (lf 10200834072)))) (node (node (node (node (lf 1106053) (lf 13087506460) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 14027432133) (lf 139104127590573)) (node (node (lf 84122371432581) (lf 116560312827956) (lf 84122371432581) (lf 84122371432581)) (lf 15906250925) (lf 46734747664404) (lf 8523833435)) (node (lf 46732801187861) (lf 101167217803412) (lf 139103322218701) (lf 3293455)) (node (lf 17044376608787) (lf 1459212463857246212) (lf 1876069) (lf 3277149))) (node (node (node (lf 4630683653) (lf 14227767326) (lf 4630683653) (lf 4630683653)) (lf 22542605918217) (lf 7449731143) (lf 1144045712696983758)) (node (node (lf 112711552966797) (lf 16644595832) (lf 112711552966797) (lf 112711552966797)) (lf 16040468655) (lf 47834259308566) (lf 140754468831452)) (node (lf 117108257235077) (lf 12416622745) (lf 53332690034719) (lf 3260709)) (node (lf 990879889489035404) (lf 1468229558850871302) (lf 1044961022799544484) (lf 3309935))) (node (node (node (lf 1543577607) (lf 14227767331) (lf 1543577607) (lf 1543577607)) (lf 8560081976655523119240) (lf 5436465169) (lf 811059)) (node (node (lf 7674566190327676371080) (lf 15772336214) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 401453) (lf 6376087635) (lf 140203773386943)) (node (lf 47830433718279) (lf 16845889723) (lf 105785658223678075989245982) (lf 3309875)) (node (lf 417827) (lf 15637995657) (lf 131407143297191) (lf 13087408144))) (node (node (node (lf 7305658333200028598407) (lf 2064547) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433763) (lf 6107603027) (lf 16712130775)) (node (node (lf 14161207443) (lf 139653278580836) (lf 14161207443) (lf 14161207443)) (lf 12550840499) (lf 53332555767837) (lf 3195139)) (node (lf 1677901844) (lf 8523341855) (lf 6510313552) (lf 3211591)) (node (lf 88255274414894044026257412) (lf 1679555) (lf 1117020816129425576) (lf 13087473688)))) (node (node (node (node (lf 1204359) (lf 125354795368476) (lf 1204359) (lf 1204359)) (lf 10847144907794593103878) (lf 14832738501) (lf 1135037413930401964)) (node (node (lf 11342520453) (lf 126455917625396) (lf 11342520453) (lf 11342520453)) (lf 1062946280693858444) (lf 121510330671253) (lf 16980599003)) (node (lf 83418980840614172431630340) (lf 12819308695) (lf 121510330736797) (lf 3326229)) (node (lf 120409073885339) (lf 13758931077) (lf 59930162274341) (lf 3244383))) (node (node (node (lf 10000343173) (lf 15435874334) (lf 10000343173) (lf 10000343173)) (lf 26391030841352) (lf 14966989007) (lf 7449976881)) (node (node (lf 25840603750407) (lf 123159530176596) (lf 25840603750407) (lf 25840603750407)) (lf 12819226767) (lf 118211661586583) (lf 69826438225983)) (node (lf 117110136348821) (lf 16711622809) (lf 69825498701903) (lf 3227943)) (node (lf 423372451913842702) (lf 15503909063) (lf 61029808365639) (lf 3187075))) (node (node (node (lf 4764852231) (lf 15033172003) (lf 4764852231) (lf 4764852231)) (lf 385069) (lf 6510223377) (lf 2023651)) (node (node (lf 1204243) (lf 125359358771296) (lf 1204243) (lf 1204243)) (lf 401425) (lf 14967087323) (lf 9445881521099197104318)) (node (lf 10256777031044682629126) (lf 483381) (lf 140202833862871) (lf 3326269)) (node (lf 1466531) (lf 1044949476048404616) (lf 9076870068535266164902) (lf 125353990062096))) (node (node (node (lf 22541666164743) (lf 13087604776) (lf 22541666164743) (lf 22541666164743)) (lf 1925307) (lf 14430150867) (lf 2089207)) (node (node (lf 15944596496403) (lf 16913317990) (lf 15944596496403) (lf 15944596496403)) (lf 1482805) (lf 12839366271999406604316) (lf 3293443)) (node (lf 88520954929301) (lf 17114325167) (lf 141302345474209) (lf 3342663)) (node (lf 99517145063557) (lf 1925327) (lf 876643) (lf 125354526933016)))) (node (node (node (node (lf 1597587) (lf 136349911810076) (lf 1597587) (lf 1597587)) (lf 15503532199) (lf 14832738445) (lf 7449927727)) (node (node (lf 11342651529) (lf 16912908340) (lf 11342651529) (lf 11342651529)) (lf 7449485359) (lf 990909030104334484) (lf 9372081034554964132026)) (node (lf 117108257235091) (lf 12819161239) (lf 8265136760400524181660) (lf 3293463)) (node (lf 51129237069845) (lf 125908377247941) (lf 59380406452260) (lf 3342691))) (node (node (node (lf 11074117765) (lf 2064414) (lf 11074117765) (lf 11074117765)) (lf 128104984289447) (lf 13893165199) (lf 7382859824)) (node (node (lf 113261375783055) (lf 15772319828) (lf 113261375783055) (lf 113261375783055)) (lf 3288719401) (lf 1108003719927611542) (lf 69826371108926)) (node (lf 7822230220957885309074) (lf 136901614182553) (lf 52232909938719) (lf 3162411)) (node (lf 123705863905425) (lf 118211393151111) (lf 60480052543526) (lf 3342715))) (node (node (node (lf 10134560903) (lf 15435874339) (lf 10134560903) (lf 10134560903)) (lf 876591) (lf 123709085573265) (lf 2056403)) (node (node (lf 3422740499) (lf 136354475212896) (lf 3422740499) (lf 3422740499)) (lf 97318457409680) (lf 14967070875) (lf 141304359002337)) (node (lf 118207768879239) (lf 368669) (lf 1008928926708973774) (lf 3350935)) (node (lf 55528357437477) (lf 647245) (lf 128108608659625) (lf 16912613392))) (node (node (node (lf 9739988966106397196292) (lf 125355600674856) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 401453) (lf 14430134419) (lf 2039929)) (node (node (lf 46732801122323) (lf 2064491) (lf 46732801122323) (lf 46732801122323)) (lf 3557072917) (lf 139103322218715) (lf 3178761)) (node (lf 101715631349897) (lf 1614019) (lf 9445746397716005126304) (lf 3260747)) (node (lf 125906229502117) (lf 1679437) (lf 1925347) (lf 136349643374616))))) (node (node (node (node (node (lf 286727) (lf 10940022812) (lf 286727) (lf 286727)) (lf 8412490009117514285188) (lf 7315497029) (lf 7315497005)) (node (node (lf 92919001325703) (lf 16912810024) (lf 92919001325703) (lf 92919001325703)) (lf 892973) (lf 51132995510293) (lf 136905708339384)) (node (node (lf 46730922074117) (lf 139654620758136) (lf 46730922074117) (lf 46730922074117)) (lf 101167217918100) (lf 123709890928845) (lf 3293453)) (node (lf 828750302635278472) (lf 55531042086981) (lf 13060772241828668530722) (lf 3293521))) (node (node (node (lf 2483101701) (lf 11274616862) (lf 2483101701) (lf 2483101701)) (lf 8486285992611741450374) (lf 6376005711) (lf 110621361574202983892762670)) (node (node (lf 95118293082253) (lf 15302418532) (lf 95118293082253) (lf 95118293082253)) (lf 11879702695) (lf 52232641372183) (lf 140754468946156)) (node (lf 99516339658901) (lf 1107989974287171734) (lf 1826911) (lf 3178789)) (node (lf 121506840682645) (lf 56630687948871) (lf 130307497435301) (lf 3211631))) (node (node (node (lf 7231862348606289805445) (lf 12080930868) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128105521225897) (lf 1712209) (lf 1007699)) (node (node (lf 360314359609671692) (lf 125358687682646) (lf 360314359609671692) (lf 360314359609671692)) (lf 3288703017) (lf 6241869907) (lf 141304358887615)) (node (lf 47830433718291) (lf 483355) (lf 69825364353055) (lf 3326251)) (node (lf 1335331) (lf 15637995717) (lf 131407277777063) (lf 10939924496))) (node (node (node (lf 11208417415) (lf 1925283) (lf 11208417415) (lf 11208417415)) (lf 1417379) (lf 1008921229322190992) (lf 1126035161941164210)) (node (node (lf 12013707411) (lf 15772450916) (lf 12013707411) (lf 12013707411)) (lf 3557187603) (lf 53332555816989) (lf 141304157634784)) (node (lf 1253401) (lf 8523341883) (lf 6510329948) (lf 3293509)) (node (lf 55528894275589) (lf 876635) (lf 136904835899561) (lf 10939990040)))) (node (node (node (node (lf 1204357) (lf 116558702215196) (lf 1204357) (lf 1204357)) (lf 56628003282983) (lf 14832771277) (lf 130307497500845)) (node (node (lf 9731907717) (lf 117659824472116) (lf 9731907717) (lf 9731907717)) (lf 11611185293) (lf 50583239688212) (lf 8523833403)) (node (lf 46732801122309) (lf 12819308723) (lf 123709890863261) (lf 3178773)) (node (lf 10404369013426366930962) (lf 1459221259950268420) (lf 59930162520133) (lf 3293533))) (node (node (node (lf 4630814725) (lf 14362001438) (lf 4630814725) (lf 4630814725)) (lf 26940786647049) (lf 5302181903) (lf 1076488969238724782)) (node (node (lf 918828891648401540) (lf 2064579) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226791) (lf 51682885550102) (lf 2089087)) (node (lf 117110136316053) (lf 16711622837) (lf 53332690001999) (lf 3309861)) (node (lf 279240221072211982) (lf 14430101703) (lf 1062975421309026468) (lf 3342703))) (node (node (node (lf 2617319431) (lf 14228414548) (lf 2617319431) (lf 2617319431)) (lf 8560118005452542083208) (lf 6510223437) (lf 679987)) (node (node (lf 7674638247921714299016) (lf 136353804124246) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288670225) (lf 8255168603) (lf 9445881521099734106334)) (node (lf 47830836371475) (lf 12550824091) (lf 123710025195735) (lf 3178813)) (node (lf 811043) (lf 15638077577) (lf 9076870068535266394310) (lf 116557896908816))) (node (node (node (lf 1122313) (lf 17046683683) (lf 1122313) (lf 1122313)) (lf 1532079) (lf 5704933395) (lf 2040055)) (node (node (lf 14161240211) (lf 15435915366) (lf 14161240211) (lf 14161240211)) (lf 12148170899) (lf 53332555702301) (lf 3227907)) (node (lf 13745371906056) (lf 69823216705567) (lf 123710025212065) (lf 3227975)) (node (lf 99517413531813) (lf 1794253) (lf 1925227) (lf 116558433779736)))) (node (node (node (node (lf 1335431) (lf 126454307012636) (lf 1335431) (lf 1335431)) (lf 11745435815) (lf 15906480325) (lf 1957999)) (node (node (lf 92919001391241) (lf 12080472116) (lf 92919001391241) (lf 92919001391241)) (lf 1433647) (lf 120960574963908) (lf 16980598971)) (node (lf 83418980840616371454885892) (lf 12416508055) (lf 139103053717661) (lf 3162391)) (node (lf 119859250946194) (lf 15369674949) (lf 59380406698052) (lf 3318163))) (node (node (node (lf 11074084997) (lf 876574) (lf 11074084997) (lf 11074084997)) (lf 26391030824968) (lf 16040730831) (lf 7449747505)) (node (node (lf 9961593105863934074886) (lf 125358553464916) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16040583343) (lf 1108007568553951430) (lf 69827176546398)) (node (lf 117110136283269) (lf 101716973658265) (lf 53332689936415) (lf 3260711)) (node (lf 88521223381137) (lf 14430036103) (lf 56631493189671) (lf 3219847))) (node (node (node (lf 2617434119) (lf 15033720928) (lf 2617434119) (lf 2617434119)) (lf 483373) (lf 12396644407632502292496) (lf 2023635)) (node (node (lf 1543675923) (lf 126458870415456) (lf 1543675923) (lf 1543675923)) (lf 97318524493969) (lf 16846135515) (lf 9445881518900173848766)) (node (lf 10268893331) (lf 483357) (lf 140202833862863) (lf 3211583)) (node (lf 1859747) (lf 127556637982856) (lf 9076870067985174806694) (lf 126453501706256))) (node (node (node (lf 13745036271621) (lf 116559507521576) (lf 13745036271621) (lf 13745036271621)) (lf 1053944579064430754) (lf 14698586323) (lf 16577781975)) (node (node (lf 29138736029715) (lf 139653412798566) (lf 29138736029715) (lf 29138736029715)) (lf 3557187621) (lf 12839352759550854397980) (lf 3318163)) (node (lf 88520954912905) (lf 139650796044462) (lf 1153045214564942032) (lf 3162443)) (node (lf 125906229469349) (lf 1794243) (lf 1007723) (lf 126454038577176)))) (node (node (node (node (lf 873787397950718084) (lf 16912711708) (lf 873787397950718084) (lf 873787397950718084)) (lf 127004935774343) (lf 15906480269) (lf 8523735119)) (node (node (lf 9887797121270329483268) (lf 139650057355316) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228243495) (lf 120960574849172) (lf 141304224768237)) (node (lf 99516339626131) (lf 855785096216887446) (lf 9298167940976811344028) (lf 3326231)) (node (lf 51129237020685) (lf 125907840311429) (lf 130307497681061) (lf 3178861))) (node (node (node (lf 13221601413) (lf 17046683678) (lf 13221601413) (lf 13221601413)) (lf 101716705222821) (lf 16040845519) (lf 60480387940400)) (node (node (lf 113261375774854) (lf 136353669906516) (lf 113261375774854) (lf 113261375774854)) (lf 26941189333009) (lf 1108007568553853078) (lf 141304358985967)) (node (lf 7822230220957683957892) (lf 1116994424494424216) (lf 69825364451359) (lf 3195179)) (node (lf 88521156264080) (lf 127007486173319) (lf 56631426072614) (lf 83572547584016))) (node (node (node (lf 11208302727) (lf 15436374118) (lf 11208302727) (lf 11208302727)) (lf 483363) (lf 15101206733) (lf 2056371)) (node (node (lf 5570224147) (lf 16913268832) (lf 5570224147) (lf 5570224147)) (lf 97318457376912) (lf 14698569883) (lf 141304358969569)) (node (lf 14429659287) (lf 3557138461) (lf 1144037465621479630) (lf 3178821)) (node (lf 29139809902597) (lf 745549) (lf 16712016103) (lf 139647641436176))) (node (node (node (lf 9740061023700435124228) (lf 126455112319016) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7315267629) (lf 14698569875) (lf 141303956185273)) (node (node (lf 15944596496389) (lf 2064619) (lf 15944596496389) (lf 15944596496389)) (lf 29140413874196) (lf 123709890977949) (lf 3211529)) (node (lf 6789122479188201341064) (lf 1630403) (lf 1153045214564843680) (lf 3293515)) (node (lf 125905692565637) (lf 5436448837) (lf 2056427) (lf 16912678936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12a2348c5f70d21 0x2072485c3a70a5e 0x24361ad86ab0a2e 0xc7e18f8659064d) (w 0x136419484b30ab9 0xbac19143278cca 0x24460fa830c921f 0x1aea489c46b0955)) (q (w 0x178c1ea49158c8e 0x2be20c80ae922f 0x12da48cc533095d 0x174248dc6730ab6) (w 0x1ae248ec6590cc6 0x19d4367491f8c32 0x195c32e86ce9243 0x10c090801e9247))) (q (q (w 0x1a92492c4970932 0x11ac24549278d26 0x24ae33984ba9253 0x90e1858243060d) (w 0x12e625c8657097d 0x126a25fc553075e 0x24be09b892d8732 0x1cda48cc14b1231)) (q (w 0x16142dd47378f56 0x24ce09784989263 0x1de249ac5eb0d11 0x1eac3d049378f6e) (w 0x24e634986a88f43 0x24e249dc46b0951 0x1b6c340493d8dba 0x250633585df127f)))) (q (q (q (w 0x235c47088df11ba 0x25161db806c9287 0x16a24a3c5e90fe9 0x8742e949498bd2) (w 0x174a4a5c3b50cee 0xed425e494d876a 0x254632386b6929f 0x1a9a4a9c391092d)) (q (w 0x239c13b49558d26 0x255e0e881ef03ee 0x54a4acc3b70971 0x4bc407495b8e32) (w 0xe4424f495d9016 0x258630086aa92bf 0x19bc343496389c6 0x1c724b3c5eb12cb))) (q (q (w 0x4bc46146f78dee 0x1e5c3bf471d913e 0x25a613183e90e8a 0x1a124b5c21b0649) (w 0xbbc183496d8cde 0x1a1a4b8c12312df 0xedc00f49738bd6 0x25de0f7830c92eb)) (q (w 0x1d1e13186fb0e8d 0xc8a4bcc4750931 0x86c18f497b8cea 0x25fe1b1837a92fb) (w 0x257409381291119 0x260628b849892bb 0x260e281851507f5 0x2616196833110e5))))) (q (q (q (q (w 0xf624c3c3311011 0x1c7a4c4c3d7081a 0xa2413b471f8df6 0x21a4456801e9317) (w 0x26361988880915b 0x127a4c7c3b70979 0xe4428a89918242 0x265633c85d49327)) (q (w 0x12724cbc37304ed 0x1a0a4ccc30b0cca 0x25d24cdc6690db6 0x6e4418497586fe) (w 0x7440e9824e933b 0x268630086ac933f 0x25624d1c46b0919 0x6e40c049a58a9e))) (q (q (w 0x26a634686ba934f 0x26ae32b86650649 0xc924d6c69509c1 0x14141fd49af8cea) (w 0x26ce327848c9363 0x1a123a2c74504c5 0x142449e49b58cd2 0x178c10f8250936f)) (q (w 0x26ee28886a89373 0x64e23f819309c1 0x7a4dec64905fd 0xc92415c8251056) (w 0x74c0ea89bf8cf6 0x270e17583069383 0x22c40ad8157003d 0x24964c18924938b)))) (q (q (q (w 0x1a1c197835b111d 0x4cc24f49838cd6 0xfec00f85150722 0x2496492847708f2) (w 0x257a4c1c9831022 0x2640c049c78a2a 0x111c03783da9393 0x273635086669397)) (q (w 0x16b24e7c1250311 0xcbc34349d1872e 0x274c1ad87ea93a7 0xdfc1d889250fc2) (w 0x172403581d30cd6 0x14cc3f149d58ff6 0x2766298856693af 0x1e9e1f489370f4d))) (q (q (w 0xdea4edc1d90461 0x1a4c36749dd86da 0x27863d886ee93bf 0x18524f1c00b0e82) (w 0x27962d485ad0522 0x1854146829104a5 0x2c4f0877a93cf 0xe844f249e187d2)) (q (w 0x27ae3d8877a93d3 0x12a24f6c2eb0611 0x182c2d449ef8a62 0x26c628c89b093e3) (w 0x166a158c2b1017d 0x14e42b549f383c2 0x1be637d86f893eb 0x199a37dc2ef01e1)))))) (q (q (q (q (q (w 0x192c2cb49f78d32 0xbc433349f98912 0x275c1d2893a93f7 0x27543f783b50fe2) (w 0x25be08f896e93ab 0x9da4fec1e10461 0x4c44e149ff85e2 0x24ee298893a9403)) (q (w 0x122a501c6950ccd 0x9da502c4ed021a 0x1a5434b83fb0c22 0x26c64d886ad0d52) (w 0x1a02503c1d905fd 0x282e2e48a098cd6 0x9da506c2d106f5 0x18cc2b5469b8d36))) (q (q (w 0x28460a58170941f 0x15aa509c14302e1 0x2fc0684a1588aa 0x2866081880a942f) (w 0x1bbe37886ef0015 0x1bc617f864f0915 0x227a50dc5391051 0x1ec0b84a1d865e)) (q (w 0x28860a1816c943f 0x74c11189ff0645 0x289617583049447 0x9da513c34d0ccd) (w 0x278c13142198432 0x28a60fe8a2493c7 0xfa23a0c74104c5 0xb444fe477b8ef6)))) (q (q (q (w 0x28b602083069457 0x2862517c10905fd 0x2fc0674a198212 0x28ce1978a249463) (w 0x16aa51ac32f121d 0xe142464a378c1a 0x28ee32486ba9473 0x2a51ec4eb0911)) (q (w 0x122a374c6eb0dd2 0x3cc18346eb89da 0x5b40a5883c947f 0xe9448c883c9483) (w 0x290e1da88d113aa 0x12ba522c4ed0acd 0x14cc4144a478286 0x1a6e2ff869a9493))) (q (q (w 0x292e0e481cd145d 0x20fa526c3850911 0x27bc1d286db1232 0x20ba527c3a508d6) (w 0x11242b54a5193ba 0x29561688a5094a7 0x293c469821d10f2 0xdb44144a4f8db6)) (q (w 0x2966168837b14af 0xe94447893b113d 0x2976079816c94b7 0xdb45064a5f8286) (w 0xed45278a4294c3 0xd8c5064a4f93aa 0xdec31b856c94c7 0x299e34986d094cb))))) (q (q (q (q (w 0x26c4534c35b1021 0xd6c4104a6b919a 0x24ec48189b114db 0xe941bf8a5b14d6) (w 0xcbc1898a6703a6 0xec434185cd0446 0x17243358a43149e 0x2814410493b876a)) (q (w 0x293e1ad880e9363 0x22cc1d289191059 0x24ee4ea893b076a 0xdfc46683b11305) (w 0x260e2e4806b03a6 0x1a54350895307f5 0x11a433385ff0cce 0xed41d8898313de))) (q (q (w 0xe941bf86870622 0x24ec2e585c90cd6 0x249453643119416 0xc4444f89030762) (w 0x1b6c03581d306fe 0x274a188c93b1416 0xc4618885c90cd6 0x5ca2e5c3a10b59)) (q (w 0xb6406946a1820a 0x3dc0b64925814e 0x260e1ad881e9277 0x275643c85311111) (w 0x296e23c82f30ccd 0x207a188c3111485 0x2340664a4389da 0x29be19a868694d7)))) (q (q (q (w 0xc4633585c90622 0x12ea2e4c36d0d75 0xd3c3334a7188ea 0x24dc3c9434f86a2) (w 0x29aa1a8c54d07d2 0x2740c4454d8146 0x29ae0a184ac926f 0x120219dc33b0d0d)) (q (w 0x188435b4a7381da 0x29de19a868294eb 0xc4447086e11211 0x180431e4a799416) (w 0x29f60a5883094f7 0x29fe36f86db11bd 0x282e1888a0b14f2 0x172253cc4750935))) (q (q (w 0x19342cc45c98a8a 0x199a541c2ff1503 0xfe42fe88ab14e6 0x192c2dd4a738bfe) (w 0x1ada543c4ad150b 0x9a41bb4a898c32 0x340b24a8b84ca 0x18ac13b4a8d801e)) (q (w 0xbac5168a32951f 0x11ec2a784b6945b 0x2a4e23e84bc9523 0x20b254ac67b02c2) (w 0x1edc3b04a978296 0x2a662f286868ec3 0x9a417682070609 0x1a403583249537))))))) (q (q (q (q (q (q (w 0x2a7e21d8630953b 0x2a86311862512d1 0x1a1a551c5890ba1 0xabc1134aa58bbe) (w 0x19944d58323154f 0xc8c54e8aa69553 0x2a9e0af84bd064a 0x1614555c6190b79)) (q (w 0x2abe32285ba955b 0x2ac6286845f0b01 0x2a9c559c15f1381 0x153c27f857a954f) (w 0x2ade04989ce956b 0x2ae630b83a50bad 0x2aee0c380350305 0x12b255ec3a50ba5))) (q (q (w 0xe142cd4abf88d2 0xd401b830c9583 0x2b1630c88b89587 0x174a4c5c2a91315) (w 0x4bc24d4ac780c2 0x2b2e2a289129593 0x175a566c6630609 0x11d45644acf8cee)) (q (w 0x1be637c800a95a3 0x12e2569c54f0971 0xa342d74ad58aaa 0x20e456588cc95af) (w 0xc92565c14302be 0xb4c3ef4ad9844a 0x265e1ba899695b7 0x1b4256ec2010611)))) (q (q (q (w 0xacc1904adf8c2e 0x1a4c1ba86d115c3 0xabc1924ae38cea 0x9dc572c2eb121e) (w 0x16f2573c6530d2e 0x19e44874ae98b0a 0x2bb61dc83d895d7 0xc7a577c5551255)) (q (w 0x1af4578c20d06c6 0x2bd630c863c95e7 0xd8c57bc6170db1 0x2bee1b1832095f3) (w 0x6b257ec997121d 0x16142df4aff807a 0x2bf633a8afc9603 0x2c0e02f80630195))) (q (q (w 0x1262582c0670641 0xe941e94b078a12 0x27ac3b14b09895a 0x16ba4f5c38f07d2) (w 0x194c36b4b0b8cb6 0xa3c10346d58daa 0xfc05746d7807a 0x18e03182b0815f)) (q (w 0x1a72158c1d10dad 0x17ec316469d8bfe 0xf0e1bf83c28c5b 0x162a317c5fb0c5d) (w 0xe04240458b8706 0xe8e1be83a28903 0x18c2113c1d3044d 0x17e430946318bf6))))) (q (q (q (q (w 0x18562fc86148c27 0x80a103c1d1040d 0x744104420383a2 0x82e0e8820a8413) (w 0x28d2102c1d10409 0x19b434046d78cde 0x262e0e8898a946b 0x182254fc5fb153d)) (q (w 0x72c10946098be2 0x8560e582148427 0x7a2174c1cd05d1 0x17cc31341e98392) (w 0x161e2fa85868c4f 0x7b20f5c1c903d5 0x22c4dc41ed8392 0x271643889c49373))) (q (q (w 0x1532516c32f1459 0x19ac552454d836e 0x2c361998966954b 0x288a193c657064d) (w 0x17e44f34a238cf2 0x2a6e1398a9a93cf 0x2a82554c6571551 0x1bd40054aa18be6)) (q (w 0x1bb6376800a8deb 0x98a005c6f30015 0x1cfc13146f38e7a 0x98e3a182628e7b) (w 0xba239fc74905d1 0x1d3417447438e96 0x1d263bb83e885d3 0xfa23a5c77907d1)))) (q (q (q (w 0x1dfc1f4474d8efa 0xfa63c083e88eef 0x161a3bcc79d0b0d 0x1ee434845878f36) (w 0x1dfe3de86908efb 0x1a423c0c7bb0d21 0x1ed438b46918f66 0x1dae3da876a8e2f)) (q (w 0x1d22379c7b50de5 0x1ed434847498f6a 0x1ca63db87288d23 0x1bb23a8c7b70ea1) (w 0x1edc39e46ed8f6e 0x1d2e3db874a8e7b 0x1c42380c7b10e01 0x1ec439547118f62))) (q (q (w 0x1cd63d887348e57 0x1dba3b1c7b10ec5 0x1ec439f476f8f62 0x1cb63d5872c8e7f) (w 0x1dc23b2c7ab0ec9 0x1eac00547718f56 0x98e3d582628017 0x1c0a3a6c7ab0e99)) (q (w 0x1e5c38347038f2e 0x1c363cb870c8e0f 0x1d9a391c7970e45 0x1e5c3b947678f2e) (w 0x1e1e3cb87868ee7 0x1bd23c7c7970f1d 0x1e5c3bb46f58f2e 0x1d6e3ae875a8eef)))))) (q (q (q (q (q (w 0x1c92398c75d0e61 0x1d7439d47258eba 0x1c163ae87048e77 0x1d5238ac75d0e29) (w 0x1d7438447558eba 0x1d76455801e8e13 0x7a1f8c3f1003d 0xdf400f43818702)) (q (w 0x1e5e424801e86fb 0x7a1bfc37f003d 0xfb400f43838706 0xfde1fb801e87db) (w 0x7a3cdc875003d 0x228400f479d914e 0x1ec6457801e8f57 0x7a3d9c8b1003d))) (q (q (w 0x22a400f47b59146 0x1ee63f6801e8f6f 0x7a3ddc8a5003d 0x1f3400f47bd9116) (w 0x7e406801e8f9b 0xfea00ec01d07f5 0x4c1fd47ed9096 0x6600c83fa8027)) (q (w 0x1d721fdc8670fd9 0x75c2c5475d90ce 0x1e5e0e387968b17 0x1de21c1c1d70705) (w 0x73c2c34779839e 0x1e6e421879a8b0f 0x1eaa3cec85b0f39 0x21b43d847ab909e)))) (q (q (q (w 0x1ece43887b28f63 0x1eda3dac8530f69 0x1f9c3dc47b790be 0x1eee42b87ba8f73) (w 0x1f323dec8470f79 0x201c00f47c78f8e 0x1f36511831e803f 0xbfa3f6c67b154d)) (q (w 0x784541480d8c9a 0x212e0f0859c9093 0x127c23c83990701 0x22b2433c5090932) (w 0x23ec0098019003a 0x56c0ab837c90eb 0x56c0ab88ac9117 0x228e33c85d29143))) (q (q (w 0x2bcc57448a5843a 0x197435448a78c32 0x22ae28484991153 0x82a154c2a905b9) (w 0x178c4dc824f0512 0x197c18342dd843e 0x22c64cb897a915f 0x1e6a47dc10d0919)) (q (w 0x1dda511c11d025a 0x2252541c5430a7a 0xb541bd4aa78c32 0x222c1bf83d695e7) (w 0xc22587c15702b6 0x86c1c04b1183ea 0x11e41be4b139356 0x2c5e24f8933162b))))) (q (q (q (q (w 0x2c660ad81570f35 0x2c6e0ad81570f79 0x8da58ec21d0ba1 0x127258fc2d300f6) (w 0x1041824b21870a 0x2a6e54d82ed1647 0x2c96237846d13c1 0x184a593c44f0ad9)) (q (w 0xc1420d8b298522 0x194c32c86a70d52 0x1d4592848a9657 0x1a12596c17300f2) (w 0x8444f14b2f8cda 0x1a4c36949e3841e 0x2cce4ee882c9663 0x180459ac6170c79))) (q (q (w 0x230c4aa8a67166f 0x10414882069673 0x1aa432f8305060e 0x2a6c1834b3b8d5a) (w 0x1bc0694b3d85da 0x2d061da84c0967f 0xfa25a1c52b1351 0x1ada5a2c449089e)) (q (w 0x1aaa5a3cb450d1a 0xc2c3098b498cbe 0x6b415880a70152 0x2d36301863a9697) (w 0x5ca5a7c65d0979 0x258c3214b5181fe 0x14b42b349638ada 0xd841b884e716a7)))) (q (q (q (w 0x1cf45a2874f0eae 0x2d561a187470de6 0x199a5abc3691059 0x160c36c83290966) (w 0x8c42cc8617041a 0x19ec30281dd0c7a 0x2d645ab8b5496b3 0xb441bd896306c6)) (q (w 0x1b9417586af0d26 0x213445b82f50ac2 0x1b3a5abc8b31176 0x2cca5adc6170a4e) (w 0xd8c59c8b5d85a2 0x2d5c33d82d106f6 0x17cc31e4b399166 0x7241184b578be2))) (q (q (w 0x2c38d4b5f8396 0x3e402b8b6182aa 0x5cc0b88235020e 0x40c5964b6396be) (w 0x1eb43134b2d89da 0x1ddc3d186088f5b 0x13ac29a83e896cb 0x2d9e5a2856d0ad6)) (q (w 0x41c07c81490df1 0x2da60b9817116c6 0x159a5b5c4e50911 0x2dbe2728b6d8a56) (w 0x164c5b8c2150461 0x29d4328861916e7 0x1aa4300868b0c7a 0x138c2b1838f0d5a)))))))) (q (q (q (q (q (q (q (w 0x5b4245848d01ba 0x1d459286ef01f2 0x1cec5b4876300f2 0x113c2248b670ef6) (w 0x19cc5984a7596de 0x2dd627189a096cf 0x2d4a5bbc56d0c86 0x5140b64b5389ca)) (q (w 0x106c3094b7981f2 0x2df62ac887496f7 0x16ea5bfc6170c81 0x1db414f82150756) (w 0x1bd437682310e72 0x122407c85950b1e 0x180435584e30916 0x2d645aa4b818c7a))) (q (q (w 0x2c945c082a505d6 0xbd45b1807900ea 0x258c22784490d5e 0x1bba5b1c3630d26) (w 0x2da403c807516f2 0x11245a9877b168a 0x2d8c4194b81889e 0xdec34989631702)) (q (w 0x1a4c4b18b81105e 0x2d8e59c8b5716be 0x2e0441f8a7516ed 0x2d5c5b186e516ee) (w 0x29d659c856116be 0x18f259cc06f046d 0x20ea5b1c6170c0a 0x241c5c1c37b06da)))) (q (q (q (w 0xd841318752970b 0x2e2629b856a970f 0x2ba593c4eb164d 0x6b424e8b4b0526) (w 0x2e2e28b81350d56 0x4d40d682b10615 0x4d45a54b8d8a2e 0x1f5440a8b4b8a2e)) (q (w 0x20845a587de971f 0x2e3432f8b8a9697 0x1c4e00587129717 0x200a5b6c4e716d9) (w 0x2e2c5a58b8d93ba 0x1d1a5a5c22908ea 0x2d7c1ae834306d6 0xdec5ab8b6d168a))) (q (q (w 0xda441f4b9196ee 0x2e441bd835d16aa 0x2d5c5af82f51696 0x12625a5cb7708aa) (w 0x11d45bbc517026a 0x2e4e29386ba9723 0x1b945a58b910381 0x2d2e53a856102ce)) (q (w 0x2d645aa83691005 0x2e3c1bd836305d6 0x1abc5ab8b5f05ea 0x2e2c349896308aa) (w 0xf4a5acc22908ea 0x199c24a858b076a 0x1804175830b0d56 0x18f441c81d900de))))) (q (q (q (q (w 0xa941b48231046a 0x2d7c17a8b55053e 0x258c223847516ae 0x2d641ae837b1717) (w 0x2d2c34986730d5e 0x9e43094b5994ea 0x1aac24e8b8b082e 0x70428b813506f6)) (q (w 0x1abc23a856102ce 0x2d2c5ac86930ce6 0x50c4c74b4b94ea 0x2d2c52888d2931f) (w 0x2e2e1d983d296b3 0x140424a87b50032 0x1aac09181370a26 0x76403786010616))) (q (q (w 0xa9411882350c7a 0x175a5c7c8cd053e 0x232419481650772 0x160c2c2820d14b6) (w 0x18f42cc82310c2e 0x2e3c5aa82870502 0x1a4c33a8963088e 0xdec1b18b590d5e)) (q (w 0x2d5c5a588c705d6 0x29d417a816716be 0x2d2e20d86a894eb 0x254a5aac3af1235) (w 0x4dc24c4b598a26 0x2e4607a86f4971f 0x2e562c286190b75 0x2cb45cbc4490ad9)))) (q (q (q (w 0x1eca596cb2709da 0x2e6648180130032 0x2e6e051808f01a5 0x2e7635584e30915) (w 0x4c5cfc45b01a5 0x1aea5d0c0a3011e 0x5240b8436f86de 0x17cc31d4ba380ea)) (q (w 0x166442c4ba58be2 0x12ea42cc1c9039e 0x138c293849914be 0x2e9e23a856d0ad6) (w 0x29d25d4c1630f65 0x10c42b54a7585a2 0x2d5c5a283e90c82 0x15b45c0883c9757))) (q (q (w 0x161410a4b8196be 0x18140ee82310b32 0x2da41b0807504aa 0x13945d5873b0eaa) (w 0x2cb459382f51702 0xdec1a18b5f16ae 0x29d416888c111d6 0xed449888f48eab)) (q (w 0x8b42cc4b2d874a 0x18cc0b885850b7e 0xed4596814311ea 0x19ec25b84bb074a) (w 0x5b44c787b0965b 0x12640798123026e 0x2cb4293856709c6 0x11d4475867b174e)))))) (q (q (q (q (q (w 0x2cb633986d8931f 0x234453a898f0ea9 0xa7435c475594ea 0xa7435e498f8536) (w 0xbac1854a758536 0x19dc1da84b696d3 0xe3437c87689703 0x17d42cc4ba7805a)) (q (w 0x58c0b087b09757 0x72c0e48232975b 0x45e3898116975f 0x2ba2389c0590b7d) (w 0x5ca5d8c29d0532 0x16625d9c079020e 0xe1c5924bb58b0a 0x16ea5dbc48b091e))) (q (q (w 0x2eee2158bb98862 0xe32389c0570e25 0x16142cb4bbd87fe 0x1014204859c977f) (w 0x3e407a84f69783 0x1dec3a686ef0f1a 0xc2c32f86a89787 0x17dc2f986b6978b)) (q (w 0xd9c34786ba978f 0x2f2e20485969793 0x1c4a5e6c3b50b9d 0x18043524bcf8b0a) (w 0x15ac21486b697a3 0x17c45d54bd38a6a 0x16462c886509757 0x1e725eac04506f9)))) (q (q (q (w 0x2f5e009801d0032 0x2f660f18079046d 0x1ec25edc475129d 0xd8c35d4bdd826e) (w 0x2f560e88bd497bf 0x27e25f0c1d90b39 0xdea5f1c3ff0806 0x17d42cb4be586d2)) (q (w 0x1a3c35c4be78be2 0x2fae28b880297d3 0x2fb60a1820d0651 0x13025f7c01d06fd) (w 0x1d125f8c6d9063a 0x2da25f9c2bd058e 0xdac1bd4bf5826a 0x4c00c87b497ef))) (q (q (w 0xdc25fcc8cd003a 0x58c25e47598eb2 0x12225fdc67b076e 0x1a5443a4bfd88da) (w 0x2e0623a8b8097ff 0xf62600c3a50971 0xddc1904c03876a 0x30160e9826d04e6)) (q (w 0x301e41e85391211 0x2b944e18a9b06ed 0x28b41034a9b8dae 0x1bba604c32f144a) (w 0x2e8e5d18b791766 0x3022605c1dd0b39 0x645ea4c0d9516 0x14d42958776981f))))) (q (q (q (q (w 0x2dae2368b6a9823 0x2e66481801d1731 0x270a609c6db12a9 0x189c31e4c1581e6) (w 0x7540e88304982f 0x130433085d29833 0xebc1db8bee9837 0x30765a2856c97df)) (q (w 0x1d5260fc12306fd 0x11d44974c21865e 0x11841ca83da9847 0x309e1da84b8984b) (w 0xf5a614c08507b1 0x3092615c9890746 0x26242334c25811e 0x17f42c54c2d87b2))) (q (q (w 0xf6401c83d08b17 0x30c61d183d0985f 0x126a619c6c10ccd 0x30cc25b4c358246) (w 0x28b460c83809867 0x1b2436b4c3782c6 0x2a5461b4c398972 0x177c2c582eb1866)) (q (w 0x1d5461c866d0d0e 0x28b41bf4c339842 0xc840b081d3186f 0x199c36086c30976) (w 0x2aa2360c2eb0cda 0x1b0225ac4b51382 0xedc11484b50b16 0x308434385df1866)))) (q (q (q (w 0xfc225ac7550cda 0x199c26d855f145a 0xbac3368bfb096e 0x28b41c046c1952a) (w 0x177c2c58a950d82 0xbac60286870ac2 0x8a43368a9b02c6 0x1b040b08c368d83)) (q (w 0x8a46028a9b02c6 0x308425a866d05d6 0x2c8c18344b58eaa 0x19b419786848d83) (w 0x2a6e15b862e8d87 0x304a591cb6713be 0x1741e94b679696 0x1d5425a86c2980b))) (q (q (w 0xe5423083d2896b 0x135c34e46c3811e 0xedc0b184b889af 0x308623e83808d3b) (w 0x6b21d1c3a307a5 0x12d44684c338152 0x1a9c1488a32986f 0x302636d86931812)) (q (w 0x302461cca5511a5 0x30dc25a82290eaa 0x1d5621b8630896b 0x15b2161c2c317c9) (w 0x2ec41bd4c09888e 0x2eee5dd856a986f 0x1e8a61dc05b0755 0x16ea61ec38f0ece))))))) (q (q (q (q (q (q (w 0x2eec61fc429084a 0x310617186509777 0x12da621c1d90611 0x41c2474c458ab2) (w 0x282c2e84c478712 0x282e33486af0b9e 0x147e29283ef0a3d 0x15fa292c397040d)) (q (w 0x1b843424c4988b2 0x313604c81889897 0x1e6a4dac6df1369 0x61c08c8c4f8112) (w 0x314655b8b190306 0x299a629c3b51529 0x19bc6254c558cea 0x3166284849e98af))) (q (q (w 0x2b1a56cc67915b1 0x17c0c24ac780be 0x57c25d4c5b864a 0x317e046818898bb) (w 0x31860af89ab0979 0x314662881b70f91 0x318e21d85c50c5d 0xe02632c4550c85)) (q (w 0x14cc2b34c678112 0x31ae22a856c98d3 0x14e4636c6190d79 0x1740c44c6f86da) (w 0xe642924c718306 0x31ce22383d48a4b 0x31d6374875f071d 0x25a263bc60d0d55)))) (q (q (q (w 0x1aec21686210d1e 0x1a0a63cc4a90d7a 0x4943cd4c7b8cd6 0xc442e84c7d8232) (w 0x14cc2b543118b9e 0x17642c485a898ff 0x2b8615b8ae09903 0x1e6a641c4750979)) (q (w 0x149424f4c85823e 0x4dc091879a8a4b 0x19bc58286d6990f 0x187c35b4b0585d6) (w 0x322e1f5851c9913 0x125a646c3b507a1 0x19a45984c8f88ea 0x324e1cb84969923))) (q (q (w 0x320a64ac5090d59 0x4c46424c9782c6 0x1314266848a990b 0x32662c48666899b) (w 0x326e24b80430931 0x273a64ec10302d9 0x4040b649cf8122 0x40c276848e993f)) (q (w 0x328e2988a449943 0x4cc652c399093d 0x18a41d885ce994f 0x4540d14ca98ce2) (w 0x68e05581ac822b 0x32ae2a984590af1 0xf4a656c6771799 0x19dc25e4caf8736))))) (q (q (q (q (w 0x32ce14882029963 0x253a65ac09d0309 0x169c24e494f8cee 0x32de1cb849a8b4f) (w 0x1aaa65cc3b507ad 0x30bc6184cbb8a2e 0x32f634989ba9863 0x60265fc33d12e5)) (q (w 0xce09281ad0066 0x12f2660c45d0afd 0x12ea661c4bb0872 0x1b6c6484cc58cda) (w 0x331e2ef8a089923 0x332624c84150935 0x2822665c2cf06f5 0x19a43404a098bb2))) (q (q (w 0x1a425d4ccd8dbe 0x105c3094ccf896e 0x334e05b81b299a3 0x15da1dec3bd0971) (w 0x1b4a66ac4470a4e 0x19a466bc6cf1536 0x336e332830699b3 0x260266ec47516b1)) (q (w 0x338623a8cdf8252 0x333a671c6011975 0x15e2672c6530cba 0xe4c1e94ce788be) (w 0x127a675c45f19d3 0x33be0978ced872e 0x269625f89a50031 0xef2678c4790931)))) (q (q (q (w 0x33d62a98cf382ba 0x5741db8ceb1349 0xa4c30a49a58112 0x33de23c8cb699d7) (w 0xf4a67cc5890b59 0xed42ea4cfb8126 0xb4432045d58cee 0x33fe23e894e99fb)) (q (w 0x15b2680c0a901a5 0xf624e5c1731396 0x10d41e94d038762 0x57425c80891a0b) (w 0x342604481809a0f 0x12ea647c397191d 0x32cc2d44d0b88f6 0x1232659c6610b5a))) (q (q (w 0x8741274d0d85fa 0x344608e8cf69a1f 0x56c689c089030d 0x316e0ad8c5a9a2b) (w 0x8da68bc97f0651 0x346e1688d1985fa 0x1a1268ec67b0651 0x138c2b34d1f8db6)) (q (w 0x348e28484969a43 0xc92692c6dd124d 0x4bc1844d27843a 0x34ae09783069a53) (w 0x1846304d2d85d6 0x157a697c67b00be 0x19ec5384d3187de 0x34b61968d2c9a67)))))) (q (q (q (q (q (w 0x34d633785e514dd 0x61a69bc4e30d55 0xaec1bd4d39813a 0x34f62aa86ce9a77) (w 0x80a69fc7350429 0x7dc4f64d41851e 0x23c1e94d438656 0x4c00e87aa9a8b)) (q (w 0x1eaa6a3c8bd0032 0x30826a4c11b0256 0x19dc25c84bb0782 0x46409287aa9843) (w 0x353615686309a97 0x353e0fb82ed0609 0x12b26a8c6790641 0x19c42e74d5388d6))) (q (q (w 0x102426283e89aab 0x2f6e33b8bda9aaf 0x80a4fdc67913f5 0xa8c1094d59808a) (w 0x24d26adc5bb0b7e 0x16244524d5d8666 0x3f408786f89abf 0x6400e87b89ac3)) (q (w 0x18226b1c7fb0026 0x117c00c4d6583c2 0x19743554d6788b2 0x31564cb8c549ad3) (w 0x3116339847b1889 0x16ba6b5c15f0971 0x17746af4d6d8c1e 0x254e28389529abf)))) (q (q (q (w 0x35be15c84430c5d 0x208a6b8c4250759 0x1e026b9c9130a66 0x11a43284d758eee) (w 0x1f1404b88409aef 0x21426bcc2d505a2 0x30c0d94d7b82be 0x1f144ee836d031e)) (q (w 0x1d340db87810e42 0x109420088050eee 0x31fc2b38a4516a6 0x73423586510952) (w 0x218412f81cf0012 0x11e466f40c38a66 0x24c04481c30f2e 0x30c42681850132))) (q (q (w 0x2772390c86b0ac2 0x1b7443781851af2 0x1c86435872110aa 0x15141b689150955) (w 0x2d7e1688b5e9af3 0x21026bec5390acd 0x2aac42e4d7f96be 0x36060af84bc9557)) (q (w 0x25aa588c1371621 0xcac4e1496b82c6 0x36162aa8d6a9b07 0x73c0e585e31555) (w 0x25ea6c3c86f1557 0x50c31a8d8992fe 0x3cc42e816d0b7a 0x21644378d830bc6))))) (q (q (q (q (w 0x73c0e585e91556 0xc92555c32b05d6 0x4ac3cb821b02b6 0x19d46c5cd830236) (w 0x1f946c3832b05d6 0x17b2555cd7f1556 0x4ac4884d87844a 0x55c3cb4d8d8656)) (q (w 0x180442c4d8f82b6 0x24a443584e30d56 0x86c043824f03ee 0x46c095884d0f2e) (w 0xcac55580f3025e 0x360c33d88510ca6 0x2aae19582eb1b16 0x7dc13b858b144d))) (q (q (w 0x289e43181c703de 0xc126c5c32b1449 0x243c57280e9144e 0xcac1758325043a) (w 0x289c3608796944f 0xcac17583250436 0x3cc55587e51442 0x289e0a58d788f2f)) (q (w 0x21bc4288d919046 0x1f943cb86750cf6 0x1e5e6bf8d831556 0x2aae36c85270955) (w 0x12aa551c2231545 0x15bc0c1495192a2 0x364e03d81728adf 0x28da6cac6650611)))) (q (q (q (w 0x11d465b4d9783fa 0x366e33089d09b33 0x258a6cec4470ad5 0x2f326cfc2d508aa) (w 0x149c36a4bcd8b12 0x21c0bf4da18c2e 0xe5c24e4da382b6 0x87c1dc85d29b4b)) (q (w 0x36a620885a89b4f 0x19bc6d5c3350d09 0x36be19986869b5b 0x292c4224db18cde) (w 0x138c5264a4b8f2e 0x6e41ad8804949b 0xbfa6d9c797108a 0x21140e681c9021a))) (q (q (w 0xdb40a94db58f2e 0x187c2a086bd12a2 0x1e2438b86910e92 0x1234264840509ea) (w 0x97c00480070916 0x1944525856110c2 0x36d423581cf039a 0x107c1498612800f)) (q (w 0x97e19889368013 0x1c0798b5f1082 0x1e52587e51b66 0x1a460bf81431ae5) (w 0x2740bf4717813a 0x1c5e38b885490c3 0x7240e5806f0465 0x215438b88410d22))))))))) (q (q (q (q (q (q (q (q (w 0x1a441988d7e8d23 0x1a460038a4b0fca 0xbfa061c0c31045 0x1e5c42281c9039a) (w 0x30c34880f30e2f 0x292c3f2800710aa 0x30e3378cbe800f 0x2012348c33518ad)) (q (w 0x35ce1ad86a90a2e 0x2112537c66f14dd 0x6026b9c7971ae6 0x197466f4db3813a) (w 0x21ac1ad8d73100a 0x1e5c4228007109a 0x10d42c04d738fca 0x1c846528d8e9b6b))) (q (q (w 0x1c5c07987e51046 0x35cc1ad88050a2e 0x1c4268797108a 0x1c5c079893710d6) (w 0x13da390c7e50662 0x1c846bf4ca58802 0x27ba6b9cd910e43 0x2f4e5e984250c8e)) (q (w 0x2132551c6791545 0x21bc4358007136e 0x24644114d7f9ae6 0x3672411cd5f074a) (w 0x1b641ea8d8f8a4e 0xe941cb85e90136 0x21742de85bf0c2e 0x265c6cf87c51046)))) (q (q (q (w 0x210433a88590c1a 0x201465d860116be 0x35fc42a82ff0202 0x1c846b9886f0d26) (w 0x218c0e381cd0396 0x1c42681cf0392 0x1e3cb884510d6 0x252a0e3c3330d05)) (q (w 0x56467f41cf8b12 0x1c860038d7a8d07 0x32d2411c475160d 0x216639088558662) (w 0x201423a898110d5 0x1f945258101109a 0x214407988590fcb 0x1c5c3cb8845000e))) (q (q (w 0x20140db87c48e2f 0x1c840c0835b059e 0x2ebc03781cb0462 0x1c5c42082ff01e6) (w 0x7243cb8845039a 0x73417f80f30fca 0x211400388510392 0x107c67540078f2e)) (q (w 0x72e1978b048393 0x35220e6c4751989 0x19a468f4717825e 0x1e5e19589108e43) (w 0x3262188c66b0621 0x19ec64b47c58cd6 0x201633d896a8fcb 0x368a420c5f11aad))))) (q (q (q (q (w 0x17740e748458662 0x213633d8c60839f 0xb72428c69316cd 0x4bc58b42dd801a) (w 0x21762f88b6490b3 0x3592431c6731645 0x19ec5f8486b8502 0xb7c13282e090df)) (q (w 0x4f4007814085bf 0x50636d8850827b 0x2f8a16ec08b05b9 0x10c61542e18802) (w 0x26c3ed485187ae 0x22c456494b910a 0x38c549496b910a 0x12f44e08b129497))) (q (q (w 0xfa24e0ca950cf6 0x27ca549c4e509d6 0x3fc5c849f38b0a 0x19742d34b05800e) (w 0x145c35486ad178a 0x7460745a7826a 0xa44668849c962f 0x1aa45e286ad0cba)) (q (w 0x6b2591c517026a 0x79c17f4b5f8012 0x84403a823296cb 0x2e460038c7496cf) (w 0x71a5d7c6dd13bd 0x162c33341c78cde 0x2f8e20b86ac978b 0x16024b6c32f12d9)))) (q (q (q (w 0xab43aa4bf188ca 0x2f5e4738bd68eab 0x303e34986750ccd 0x1eca630c1470955) (w 0x4fa63ac15d02b2 0x278264bc015001a 0x244c2548147074e 0x1e4c2a549e1800e)) (q (w 0x4dc60f4c998e96 0x1302662c499183f 0x189a675c67308f6 0x1c3c0884cff8546) (w 0x7b268fc0070dd2 0x4ac62f4d4984f6 0x14e429988d298bf 0x20bc298883e9aaf))) (q (q (w 0x18ac4ca4d579aae 0x2a3e2fd8a8e9acb 0x277a6b9cdb50af5 0x14443554d7b8db6) (w 0xa6415186409aff 0x32263238c888547 0x21726c8c1091091 0x367631d864104fe)) (q (w 0x368e033806b0971 0x36d602e80610971 0x1664203860512d1 0x2a426dbc0070b36) (w 0x35126dcc677076a 0x2141d14d458732 0x14ec35b43a3801a 0x14f42554dbb8d1a)))))) (q (q (q (q (q (w 0x1dd41d64dbd8296 0x14ec2a089689b7f 0x11740094dc1800e 0x198424e4dc388c6) (w 0x15ac20085669b8b 0x2a860038aa09b8f 0x1ba24f1c00713c5 0x1c00546e9800e)) (q (w 0x1bb600386ec8017 0x1be2592c0071649 0x1c37746f9800e 0x1bd600386f48ddf) (w 0x1d1a3a2c0070e89 0x1c3a04747800e 0x1bce00386f28e83 0x98a39ec0070e79))) (q (q (w 0x1c5db4263800e 0x2d860038b60976f 0x2fca4b4c00712d1 0x1c5c34bf3800e) (w 0x2e8e0038ba2970f 0x45a5e1c0071785 0x1c5d34117800e 0x31e60038c78974f)) (q (w 0x348a003c0071ac1 0x1e6a6b0c475072e 0x179c6d84dc98242 0x36c60a184aa8bcf) (w 0x1e326e5c3310ffd 0x373e6528dcd8e9a 0x2f326e8c4d50abd 0x1bd43a24bcd8bb6)))) (q (q (q (w 0x1bd439c82129ba7 0x375e0a884aa9bab 0x17426ecc3351549 0x376e2c4821d0bba) (w 0x2f6c1da83171329 0x231c0f088789bbb 0x177c6ee8aa49bbf 0xf40cb81aa9bbb)) (q (w 0x1bf26f0c00f0082 0x379603f8de38dd2 0x379e3a087350425 0x1af26bdc6691af5) (w 0x13246ba4de98a82 0x159a6bac651176e 0x23da6f5c52909ca 0x1eea6f6c6690cd6))) (q (q (w 0x236c00e80130032 0x37c637c83e89bdf 0x11f433d81610975 0x2f8e20a8be29be7) (w 0xf4a6fac1e105fd 0x326c01a8df7881e 0x92a6fcc3911992 0x1a926fdc251006e)) (q (w 0x178c2e84dfd8cbe 0x6b26ffc6630cb2 0x74c10c4e018526 0x2b961968ae48433) (w 0x5746d18db51289 0x380e0af8d329b47 0x5b24adc6ed12b5 0x35c68f4e058296))))) (q (q (q (q (w 0x14bc294877a9a3f 0x27fe10b89fe9c0f 0xccc337831f0646 0xc7c4ff88b09c13) (w 0x4ac1968adc93ff 0x382e4cb86d895bb 0x127a693c6791a4d 0x2c42706c399025a)) (q (w 0x8742eb4b118656 0x17e42ff86a69c1f 0x384e33c8dda9c23 0x17e427186ad11fd) (w 0x2c7633c8b1c9c2b 0xc1c33380e90eb9 0x385e2fe85ff0d82 0x38663bd876f0759))) (q (q (w 0x23fa70dc15f0649 0x38c0c44e1d9c22 0x56c3ae4e1f830e 0x4240b74e2182ae) (w 0x38963368a989c47 0x1b42600cc010b81 0x14244934e278cea 0x38ae09681889c53)) (q (w 0x17fc23a867b0ccd 0x36fa716c2eb0bfa 0xe945234dbf8df2 0x19e42eb8a478652) (w 0x23fc65d881a9c5f 0x17e42ff86a49c63 0x16ac6ac85a89c67 0x17f42fc826b1ab3)))) (q (q (q (w 0x38de092817e9c6b 0x38e608d812b0eb9 0x9c413585e305b5 0x56408e81849c77) (w 0x38fe1b688389c7b 0x20e2720c15f030d 0x3941bf4e438a66 0x277441c40e58086)) (q (w 0x49408c837e9c8b 0x8da723c1b70302 0xcb46954e4983c2 0x9c413582da9a57) (w 0x239c4ab85aa9c97 0x17f42fc827504e2 0x17f42fd8b1c92af 0x39366bf881a963b))) (q (q (w 0x326a727c4751a45 0x394e2848e5188ea 0x12ea72ac2bb1c89 0x19e47074e579356) (w 0x2c7272cc5fd0bf6 0x2e7271dce4b1c76 0x4bc45e88ff08d6 0x17fc19b830701e6)) (q (w 0x2b0424e4b9d8bf2 0x395433a89029c97 0x17fc1ad8e309cb7 0x29343554e318bf2) (w 0x23fc45e846b0b52 0x17f42fc85ff1c62 0x5740ac875c949b 0x3cc08487fb030a))))))) (q (q (q (q (q (q (w 0x7e41c284e3091e 0x16a4355823f0482 0x38c447f88bd0b56 0x17e42ff8a4d119a) (w 0x133c6db423f8bfa 0x16ec2b2861b0c3a 0xf5c1ed83a5088e 0x42432887fb013a)) (q (w 0x17bc17c82fd090a 0xd5471d88f10b0a 0x1aac2718e31117a 0x17e447f8d7f11b6) (w 0xe141ad881b0bfe 0xaec2238642890b 0x2744e587fa949b 0x1bc42ca8a4d07b6))) (q (q (w 0x38c445e8385090a 0x35fc46d86ab09c6 0x206c2ff85f911fe 0xbf4247448586b6) (w 0x1aac27184850b36 0x239c2c285f90bfe 0x22f447f8e3b11e2 0x1b6211fc23f1c62)) (q (w 0x12162fd85ff0aaa 0x12144e5ce3f1205 0x29362ae86d8890b 0xf5a71dc1f50eb9) (w 0x9045398a9d0926 0x28941928e170cce 0x17fc19582eb1b06 0x8fc44c8e5b0bfa)))) (q (q (q (w 0xa0414385988483 0x201471d824e9cbb 0xc940b0832b05d6 0x226472d832b05d6) (w 0x1fea71dc241047e 0xc940a1815f02e2 0x38ec037824505d6 0x396c11f88990482)) (q (w 0x17fc3398d3c8483 0xa944b442458bf6 0xd541ac87469a7b 0xf6272dca931c77) (w 0xb9c4f14e5f8132 0x50c1944e6185ca 0x57c2ae4e6386c6 0x1f2732c3f907ea))) (q (q (w 0x90416d4de39bc6 0x1d72120c27104d6 0x399436c475d8232 0x17ec2ff8675063e) (w 0x91c69d83630ac2 0x904135827105b6 0x38c408488bc9ccb 0xbac0a1889902da)) (q (w 0xd8c33a8321063e 0x9c416d82471a76 0x39943fd824104d6 0x7a439587408483) (w 0x236c36e88fe848f 0xd8c71342418482 0x34ec732c5fb0bfe 0x151441c42418482))))) (q (q (q (q (w 0x90472a89029ccf 0x39564f182308483 0x17e411e82390b55 0x1eba734c2410bfa) (w 0x8f416d4e6b8e8e 0x39b6120827104d6 0x255c44189db0b55 0x83415d85fd0bf2)) (q (w 0x38d24abc58d0482 0x255e73689571cd2 0x8fa734c61d12d1 0xaec4fe8883047a) (w 0x255c4738241041a 0x8f46c58898847b 0x9ac16d82410472 0x424245423984e2))) (q (q (w 0x8fe288881a847b 0x3072120ce311131 0x1d1c27185670a56 0xd541ac820f0d56) (w 0x38d416888e713fa 0xcbc19988991106 0x240c18888f112ca 0x17fc37086db11b6)) (q (w 0x17f42fc85ef0bf6 0xcbc4b2426b9c3a 0x9ae13588fe8a57 0x20e22fece3f0d79) (w 0x259648189578a72 0x387460ec6db11fd 0x1b8c69b89d89c6b 0x233470e8e351206)))) (q (q (q (w 0x38762b085f90bfe 0x307670e8c1d165d 0x17f270ecd370acd 0x23c460e89030c32) (w 0x240c4ab826b0bbe 0x180c4b445fd983a 0x315c46d49578c0a 0x122a2fec8ff0bfa)) (q (w 0x19fc7084c1d88d2 0x9ae47f826b0bfa 0x356a2fec1d90b5d 0x315e2c28bcf094e) (w 0x38d60a380f902dd 0x39b60f183890b35 0x39be10883a91601 0x12a2738c36717d1))) (q (q (w 0x35fa644c4251912 0x3912739c5f90bfe 0x39d64418e4585a2 0x1bd273bc07b08ad) (w 0x39ee0b98e7980f2 0x206a73ec4650af1 0xb443214e739ce6 0x240c36e8e109cff)) (q (w 0x52c41c4e119cea 0x384447f4e819226 0x19d436c4e1191b6 0x240c2fd85ff06c6) (w 0x3872741c5271cea 0x384470ec5f90bfe 0x17fc3738e269d0b 0x158473a89030bf6)))))) (q (q (q (q (q (w 0x3a141b1826b1c22 0x51c0a686f89c23 0x3a0c708837a9c4f 0x384644182d106f6) (w 0x12a447883a51cb1 0x1a342388a891cb3 0x178c58e4e759c22 0x100c57a8b1d91e2)) (q (w 0x19e46ed88e69d07 0x187c4b488f10c06 0x190c32082870c32 0x239e70885ef0bf6) (w 0x25a2739c35d1ce5 0x239c6448e731d06 0x236c70885ef1cea 0x3992473c36706d6))) (q (q (w 0x239c4818e658dba 0x186472c48e791b6 0x39ce70886bd122a 0x1b747148e811179) (w 0x17e44738e731206 0x38ca473c7fb11b6 0x239c47f4e298a12 0x38ce201860891cf)) (q (w 0xdec1b1867b0909 0x121646d88e7119a 0x19140a68de70b79 0x239e30c8a8912a2) (w 0x8a42f78367163a 0x399448187fb1c22 0x24544738e589ce7 0x384411485ef1792)))) (q (q (q (w 0x38a445e48e78ff6 0x239c48186dd1d02 0x1fec16682c51ce6 0xcac48748e791fe) (w 0x272e73289ca9cb3 0x384435e86191639 0x91636e8244963b 0x91448189cb1639)) (q (w 0x236c24288e7119a 0x201470b448591fe 0x15aa473c32b05d6 0x387424249cb968a) (w 0x1c043a0448591fe 0x17fc36e89208e03 0x399c4814b1d8bf6 0x23fc2428527163a))) (q (q (w 0x19ec4734e1791b6 0x39361ad8e4c91cf 0x17e42ff88e71132 0x385c46688ff1c22) (w 0x239c7084e1791b6 0x239e2428e43119a 0x9ac35786e51c29 0xbc592426b8ac2)) (q (w 0x122c24786f1089e 0x17bc29a826b0ada 0x5b40b9804d090a 0x1fec47388990212) (w 0xd54162896884d7 0xdec29b83590de3 0x1b6426683631072 0x2264481867b0212))))) (q (q (q (q (w 0x390c473826b119a 0x149c2f785fb0bfe 0x385c3fd8b27090a 0x385c721848484d7) (w 0x121471688cc890b 0x22f4120826b117a 0x11942be424184d6 0x1216200864284d7)) (q (w 0x1d123fdc6e70d9d 0x247a473c36b06ce 0x2e744414e15955e 0xbac120837b05a2) (w 0xddc4874e179c7e 0x385c466867b02be 0xcb4357827504e2 0x2f3c6a942718482))) (q (q (w 0x17e42ff8e4c84eb 0x23fc46d82711132 0x385e16a89dc84e3 0xfa2716c3771a39) (w 0xf242d84e3f885a 0x2c4445e4e4d879a 0xbac1208acb1c42 0x2c74539856e9597)) (q (w 0x90419682eb0cea 0x38a42ff85f90d4a 0x11ac24580f30dba 0x1a9471484e3117a) (w 0x12842fc85ff0dba 0x9c448188db11fe 0xd6c11f86ac8adf 0x226447f86dd0bf2)))) (q (q (q (w 0x15bc138890311b6 0x233412288fe847f 0x236c1388903047e 0x220c7228902847f) (w 0x8fc6378838848b 0xbac5658d2711e2 0x90412283371206 0x9c632285bc848b)) (q (w 0x25a22b7c6191512 0x29d46e385f98852 0x31fc35e8b4306b2 0x2f2441c836d13ba) (w 0x8fc48185310bde 0x24da122c2451132 0xd8c52648db8252 0xfe41fa85fb0bfe))) (q (q (w 0x158412284a10cea 0x28344414245847e 0x2e7412043f5848a 0x22f21fac3f505d6) (w 0x38c41aa896916a6 0x371c224827d058a 0x17bc41c8c7f06f6 0xfd444c82451c86)) (q (w 0x24471b4245847e 0xa7c15285bc87eb 0x17be096818487f3 0x17ee11f8e1d11fd) (w 0x201412482e3140d 0x21c11c83310436 0x112c4b442398482 0xa1c32145ff8586)))))))) (q (q (q (q (q (q (q (w 0x904092875c9073 0xcdc0938cb48ebb 0x1d72441ce110482 0xcc465a80f30472) (w 0x384412288cd0482 0xf4a11cc8831132 0x123c0438385076e 0x233412080f31c72)) (q (w 0x15b42238cb5048a 0x13b47088241066e 0x1d7611f82391036 0x206c3ae835b1131) (w 0x24ac4b242398472 0x8fc11c88bd08ea 0x17ec2938245119a 0x90412288cd02be))) (q (q (w 0x8fe08786ee8473 0xeb4120c42d0c81 0x534376876d1ae2 0x11ac48984a9028e) (w 0x1d40a6816e848b 0x1d7602d82348bf7 0x1d2a40dc3ad00a2 0x206c3f0876d09d2)) (q (w 0x2d5c23584a9048a 0x200435a837a9107 0x1db440d8d531c4e 0x220c266874b07d2) (w 0x2d5c31e86430852 0x122c246840505a2 0x206c256488388d6 0x1d2c1f4876d1c4e)))) (q (q (q (w 0x10c421386409133 0x22662668899117b 0x347a466c35d11cd 0x11ac48984a900b2) (w 0xb843028dc091e3 0xdac35a86410c7a 0x91247fcb5706ce 0x122c24684051132)) (q (w 0x2dca122cb5708d6 0x1a346dd86510c42 0x1bb43a5873b01ba 0x16440d876d0eea) (w 0x226464482409133 0x1f8a120c4a916ae 0x1b745984899829e 0xd0c14087449207))) (q (q (w 0x8d411b86f5053e 0x25960b4814d06f6 0x281e118828103d9 0x100c4208b910911) (w 0x281c2dc86410c7a 0xea437a86f90e5e 0x259448984ad117a 0x2d5c07c810708d6)) (q (w 0xea42564a4d85a2 0x2b2e71386f914e7 0xfa41c784c517f9 0x1346a94b1d8ed2) (w 0x2dce10883a9046a 0x165a5cec34505d1 0x1dec1c384891082 0x244c256842b099e))))) (q (q (q (q (w 0x3e4083846b12ca 0x1bbc5ce86510bee 0x41c2358acb0dea 0x2dce2c28b7301f2) (w 0x2f2e1c38bcb0911 0x17dc13087430ca1 0x347e26486508e87 0x1bd43c88b9d09ea)) (q (w 0x8b45744e119596 0x1e243a485f31756 0x12b4266842b09ea 0x38440a38e351226) (w 0xe24245840505ea 0x39bc2c2846b091a 0x27841d38bb89c23 0x2e7432885f707d2))) (q (q (w 0x11ac56589e18dea 0x8c40ee8aa09773 0x389c4f04e1d95d2 0x3844274816d028e) (w 0x101417a85851cde 0x11ac24683890916 0x9d61d4827493c3 0x1d363a6878d09e9)) (q (w 0x278670289e11069 0x13d2708ce051069 0x12a471384cd0f22 0x122c2468405095a) (w 0xf8c27a4e2188d6 0x38c614f82309c53 0x11ac24683890489 0x27864f082d10b66)))) (q (q (q (w 0x2d5c122890b1525 0x122c0b68e2705a2 0x916235848d0712 0x1c1403f49e193c2) (w 0x38de70288269c6b 0xb445b949e193c2 0x1d725b9c9e105ea 0x389c37c84ad00ea)) (q (w 0x12b4215881a8ebb 0x259271cc46b1226 0x1bb4399821504ba 0x38e40b4814d046a) (w 0x41c235875d0eea 0x17d43a1496581f2 0x390e03a81709c73 0xb444b24e45829a))) (q (q (w 0x1dea4b2c9e116e6 0x371c2b3842509ca 0x2dce235856b0952 0x381c54982e10ad9) (w 0x2c71c8b730a5e 0x11ac0a68e270dde 0x399e0a588269ccb 0xe9c1f48dbd104d)) (q (w 0x2b2c5e58e67095a 0x39ce440846b0b0a 0x209a73ac9651ccd 0x3a0649e8889144e) (w 0x36fc0288a11104d 0x39d448984ad0856 0x3e4083846b1ce6 0x36fa4b2c96513c2)))))) (q (q (q (q (q (w 0x278607c81070856 0x8cc11b82990429 0x1e2421587489ce7 0x101426684f51c42) (w 0x3886235848b091a 0x5b473ace271525 0x3a0e235848b0a5e 0x389c37c807502dd)) (q (w 0x3a1e02d82329d0b 0x3a260a68075095a 0xba2745c78909e9 0x2e4212bc1ed04ae) (w 0x10140a68e8d828e 0x3a4634586b69d1f 0x2ecc7474e938d56 0x244c235848b091a))) (q (q (w 0x8d412a82149d2b 0x29347398d4903da 0x1bb437a87330e5e 0x3a5408381691d2f) (w 0x5340a3896505ea 0x2ecc7464e959226 0x25942fd848b080a 0x3a660b6846b091a)) (q (w 0x53408380f91d2d 0x259474c816905ea 0x3a6e16882369d2f 0x1d7437c8d491d11) (w 0x7b474447318e62 0x96471c872d0016 0x16d41a286508ebb 0x2fcc473868f17d2)))) (q (q (q (w 0x16dc3284e89858e 0xdec5038b9d0d66 0x1bd46df872f1d12 0x152c744c17100ea) (w 0x3e4398875d0f32 0x10ac17a8965020e 0x13142358e97095a 0x1d745498e991d2a)) (q (w 0x1cc474a84ad0856 0x3a6408380f91d2e 0x3a7623582f512ca 0x2dc1b28347035d) (w 0x194205bc2bd17e6 0xd0c2db8e9f8f02 0x2dc1bd8a07173a 0x1c2c37a8dbf0e5e))) (q (q (w 0x28445d1807500f6 0x41c07c84ad0eba 0x3a742a2846b05ea 0x3a54256842b098a) (w 0x11ac4b28e991d2e 0x152c1ef8b1c9d3b 0x12b42158e88963b 0x11ac08380f90eba)) (q (w 0x12b4215875d163a 0x41c07c87310f32 0x3a6474b8e9508d6 0xe3a3aec2f512ca) (w 0x1da43ae856d07fe 0x3a6408380f90e62 0x3a7424482f512ca 0x1dfc328475d88d6))))) (q (q (q (q (w 0x281c5ce83430b6e 0x1ec6de80b706f6 0xe3c1f08ba30e16 0x1cbc39887690912) (w 0x12b403a8dbf0dea 0xbd407c810708d6 0x3a743ae85451422 0x12b42158e9912ca)) (q (w 0x2de74a846b1d2e 0x1c2e1198d490469 0x27aa3aec0291721 0x12b40b7842b0052) (w 0x281e01481728f33 0x2c76235848d1d06 0x1e626a4c0b71c6d 0x12342028913099a))) (q (q (w 0x399a744c46b0916 0xb543214e67816e 0x1bfc1ff840700fe 0x284402886ed0eba) (w 0x3e40838965104e 0x11ac73384ad1a92 0x3a044434965816e 0x21ec4b2848909c6)) (q (w 0x15b24b2c0b708d6 0x2a4c2448e8187fe 0x14437c8e9587d2 0x22044b2852902e2) (w 0x10ac6a480f9020e 0x399c489846b095a 0x278c51540b7816e 0x194441482e506b2)))) (q (q (q (w 0xf9c2648dbf0b0a 0x23da4b2c4f507c6 0x352619286790cea 0x2fcc466c8cd06f5) (w 0xd6c4144e679792 0x122c202814b12ca 0x12a47428791029a 0x11ac2468913028e)) (q (w 0x3a163ae817292cb 0x244c0a6814712ca 0x11ac245848d080a 0x42441449659766) (w 0x244c0a589651d2f 0xf9c27a4965816e 0x3a661d3896887cf 0x36442f8835b1c41))) (q (q (w 0x3a8670288289d3b 0x3a343cc4e9d9d3a 0x3a323ccc5fb112e 0x122c24684050bf6) (w 0xb9c3284e8d88d6 0x3a243ae85f70bea 0x3a743cc8e8d02de 0x123420284cd0bf6)) (q (w 0x2dc4b2846b0916 0x1e660a588288ebb 0x36f44144e8d8212 0x1d450888289d3b) (w 0x3a7444b83e90df2 0x161472189e09d3b 0x12b42158e9d1796 0x42407c846b1d1a))))))) (q (q (q (q (q (q (w 0x3a3637a82e893c3 0x284403a8a4d0759 0x1e64256842b1d2e 0x11ac07c87310eea) (w 0x2dc4b2810913c2 0x3a3a3aecbb30eba 0x122c2468913048a 0x28f2122cbb308d6)) (q (w 0x225c5b94965870e 0x53412281070dde 0x15aa122c913028e 0x28f654989e1884a) (w 0xe246c88e270be2 0x122c24684a91226 0x13ac742846b0212 0x914084848b091a))) (q (q (w 0x11ac4898147029a 0x1bbc7138e42848b 0x14a42978e0707d2 0x225c58e80f9020e) (w 0x25962358965048a 0x3e44b287311d29 0x11ac44b8b1d020e 0x2dc12285290a5e)) (q (w 0x20dc58e47318eba 0x91429987310212 0x38fa122c0b70eba 0x239c35d86bd0992) (w 0xd6471387318dea 0x5340a384050712 0x2596713816c8ebb 0x91443981091c6d)))) (q (q (q (w 0x2fcc12040b7816e 0x19442c283ad0ee6 0x2f242e4895b01ba 0x13241f184a900b2) (w 0x101448980b708d6 0xe9c1204a4d8712 0x1e243c7874917e6 0x906254840509ea)) (q (w 0x220a6c8c7771ccd 0x122c2718e930c02 0x1abc235848d0712 0x6646c8842d074e) (w 0x122c20287ff0482 0x12341c489130952 0x3a2a120cbc908d6 0x20d2441c7491b22))) (q (q (w 0xcb417583230cf2 0xe9c6f4836306da 0x10140a18883085a 0x3646489846b0952) (w 0x220c2168a571bd1 0x2dc52682411b22 0x1234254848b080a 0x1b7465e424188d6)) (q (w 0x37437a8b9c9107 0xd82526c5850ca2 0x8c410a825b04aa 0x164c739807d059e) (w 0x19443a8873b0e0a 0xeb406e876d0eea 0x96e02c8a4d1b7e 0xf8c26484e90952))))) (q (q (q (q (w 0xe2448980b708d6 0x8ae1158ae88ea3 0x13d42c283571ae9 0x1dbc3c480dd075a) (w 0xfa43bd87490df2 0xe2402c848b080a 0x33f2526c46b091a 0x293465ec42d084a)) (q (w 0x904245848d0ea2 0x90623584a91226 0x194406e800b0e85 0xe2412085f70bea) (w 0x11ac2548059091a 0x16d432842419226 0xf8c2648dbb075a 0x1d0c73384f48e87))) (q (q (w 0x1d9c3b1876b0f16 0x2e441c780dd0ebe 0x1d462548059080a 0x1e2e014802f1d35) (w 0x49c526c32d1385 0x11ac3a889129b23 0x8543a18e988ea3 0x1cf439987410e7e)) (q (w 0x2f241638bf30ee6 0xbc11b82330532 0x10143a880030052 0x244c23584a900b2) (w 0x37a649e883e8ea3 0x2e440a7883d09c6 0x53c418840500b2 0x38fe02c84051722)))) (q (q (q (w 0x161a721c32d135d 0x13241d686510ee6 0x1e2c71f458787c6 0x1d4423584a91226) (w 0x904235848b091a 0x1d461688b568483 0x1be439842418482 0x2d5e37286a88e63)) (q (w 0x1ffc2b08e3f89c6 0x3a2e2d985ec9ccf 0x2f2415e89e112d1 0xe9c10789689d1f) (w 0x3a3e1638e8e9d2b 0x161470e8e5d1d29 0x278470c4e1d89ca 0x2f247478e1d1d33))) (q (q (w 0x244c23584a900b2 0x208270ec40509ca 0xd243c04e8f9b22 0x32f43bb825b1d3b) (w 0x3a8e3778b7284b7 0x11ac254840504b5 0xe2427684e51226 0x54a12dc0b71c3a)) (q (w 0x2a4c4f5871f0006 0x1a2c35b842d0e3f 0x139402c84051cce 0x101438f4e1d8d5e) (w 0x1e2c4f5471f89ca 0x200a3c5c4e5080a 0x32f43c54ea59b22 0x96e23584a904b6)))))) (q (q (q (q (q (w 0x1fe444b8d911031 0x123412084ed04b6 0x90605b846b0916 0x96e2b78af118d9) (w 0x174a573c23915cd 0x2f7c1914cbd844a 0x37c25efc6530d16 0x3a9e08584e909e2)) (q (w 0x3aa6012802b046d 0x1ffa755c8f105a2 0xbac7214ead865a 0x1f2758c9091d5f) (w 0x8545f98235018e 0xe9c0d9836906ca 0x38e47538425085e 0x1bd400586ff0e66))) (q (q (w 0x67c0ce895b0dda 0x16406b8eab0216 0x31e489846b0952 0x42e2fb85f50ca1) (w 0x31a0cfc1bd0f85 0x2002217c241016e 0x10b431d4eab9d1e 0xafc3a04eb3884a)) (q (w 0xdbe347836e857f 0x1aec216868d07d1 0x10b43a64eb58d7a 0x3ade35d86bd0d1a) (w 0x1af275cc767071d 0x18342d74ebb8c42 0x3a5439a8e729d7b 0x28f275fc2330e82)))) (q (q (q (w 0x7845c84ec1978e 0x3b0e02c840503be 0x2fcc1618de3046d 0x256c37786f50e82) (w 0x334c0a94ec580b2 0x1c3437b83e30996 0x2fcc16783791d7e 0xa411982370532)) (q (w 0x3b0c17f82e51d8a 0x123402c840506b2 0x244c23584a90916 0x161c2da863c8e1b) (w 0xe1441985af0c02 0x11ac26486510b06 0x161e15e81e103b2 0x13d43c68765071d))) (q (q (w 0x1d8c1c745b5880a 0xd542da85870e82 0x76c0f0840506b6 0xc173814f05fe) (w 0x164245848d0e1a 0x1d44489846b0952 0xf9a120c0b70482 0x19d419443e787c2)) (q (w 0xb2c16087408b0f 0x16d620486088597 0x205215fc2c9057d 0x3952164c8d50a22) (w 0x8ca386c35906aa 0x1d0415f82991bc6 0xda43a042bf8dde 0x378c11a476586ca))))) (q (q (q (q (w 0x1d040d980b30542 0x1bbc3b283570336 0x1e361ee8e288167 0x8c42db82f90ca1) (w 0x334e1aa8bf285f3 0xd641aa8bf31ca9 0x1e346df83e70dea 0x1c3c8810d05fa)) (q (w 0xf9e06b8059021e 0x38a61ac83551d89 0x43c5c883e105fa 0x38a21f0c05901ae) (w 0x12241f081e11756 0x35c087846b07ce 0xa7c15081b287c3 0x278c15f82308367))) (q (q (w 0x90405b83e08543 0xf86489846b0952 0x2fca063c0c70911 0x1bd405983e786ae) (w 0x256c0058e3906ba 0x12a402c80d711e2 0x31a059c91308d6 0x90405b80b3005a)) (q (w 0x2e42059c3e108d6 0x31e245848d080a 0x90626483490efd 0xf8641e85111005) (w 0x11ac25489e10f15 0x43c751477f8ea2 0x11ac254805901ae 0xbe2478c9130f17)))) (q (q (q (w 0xf940858dbf05f6 0x12a402c88f10bee 0x43c48980d708d6 0x11ac3bf848d05a2) (w 0x2e441ff856485f3 0x122c24480d7021e 0x11ac254805905f2 0x159c21780b31226)) (q (w 0x35c415142f98166 0x1d1415f877513fa 0xb9437c86f50542 0xbfc1c4828705ce) (w 0x7845d5848d1092 0x12a4489805911e2 0x2dc05981e11756 0xafe21782f908d6))) (q (q (w 0x2ce15f85670165 0x3a1a15fc6951731 0x54425682f980a2 0x150c29e83e9000e) (w 0x134119442f88d6 0xbe617c84ad00ae 0x158c2b2c35b0e99 0xd64202885d0c86)) (q (w 0x1d44245848d099a 0x190a3bfc2d1117a 0x27861ff88f1880e 0x43c45e8b9193d6) (w 0x10242424e298a7a 0x38a424484858e9a 0x43445e846b0a7a 0x20c41f08de89c53)))))))))) (q (q (q (q (q (w 0x16bc01e8d409cab 0x3a8e36e883e9d0f 0x121272ac10d1ca9 0x20f2242c8bd098a) (w 0x39561688e291caa 0x23c65a288f107d1 0x3afe00382fd05f1 0xb4445e875111e2)) (q (w 0x23c6294846b0efe 0x23c42448ebf1525 0x1dfc16888bd0ea2 0xd6442e48f188d6) (w 0xb4445e8643080e 0xffc75f83e89d87 0x3954244853b1d86 0x1dfc08688f1090a))) (q (q (w 0x11ac1688751117a 0x14442bd477f8166 0x7540e9832091e3 0x210417386f89cab) (w 0x123442482ff0712 0x12b2420c1e10916 0xb9c215854312b6 0x123417f88410712)) (q (w 0xa82420c1e108d6 0x133c328860505ca 0x36fc1f48585176a 0x10bc4ad84ad0856) (w 0x3f40878bab070e 0x78417c8841000e 0x381c27a42a188d6 0xa842448bc1098a)))) (q (q (q (w 0x3f400386ef0f22 0xbe4420810d021e 0x11ac3bf81e11756 0x33f2150c0b3016e) (w 0x12b2217c4270862 0x1c6c215854302a6 0x11ac003800b07d2 0x2e72005c0fd021e)) (q (w 0x1d243af838f0006 0x123420284cd0eee 0x39ca267c46b0916 0x1c6c01780290e6e) (w 0x16ec06e815312b6 0x10ac2188543095a 0x11ac246864d099e 0x3ae4397825681bb))) (q (q (w 0x374002800105f2 0x11ac245848d080a 0x95e0ad87ba81bb 0xa8405980b701b9) (w 0x133e2a2883681bb 0x38206ec75101b9 0x8da0c6c18d029e 0x1be4017802907ce)) (q (w 0x1d343c9854b031a 0x10143bb874b07d2 0x152e1688484831b 0x2fa20c6c42f0319) (w 0x2fcc2dc871b91ce 0x8dc11984ad058e 0xbc01481531ce6 0x1c644f587390006))))) (q (q (w 0x15142a087770e96 0x37408580b7031a 0x123420280b3099a 0x1cba0a9c46b0916) (w 0x1c2c0c6c38f0ece 0x10ac256804d00ae 0x54c00089eb0002 0x122c24684cd080a)) (w 0xa84059846b0216 0x5781ba 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1842018980395655174),(4,15906668685),(5,17614197995917986568899581444951810054),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(25,8117288054694513655941),(43,50778574205022565935947796),(49,13825794191),(87,108313439240333),(89,756656420283916329),(91,92364815900697),(97,16711491737),(99,30226281806164425760096260),(114,7342691439533838475398),(133,7181320242),(138,45860232044252777274487486149927469060),(139,25389360799403214108672004),(158,954862087519273109),(160,140204713124045),(198,1319609671501783044),(201,9224371956933029240979),(207,1013398437112299536),(209,8117490718327281188997),(217,423364206113579034),(227,140754200363177),(228,16913375373),(229,136901949825159),(230,1121518367436087446),(231,127008962699433),(244,10773132750418941878276),(245,10773348923201055662084),(246,10773348927599370608644),(257,810742502202318980),(258,1026919682631073957),(259,1026915284316102788),(260,1026919682362613892),(261,1026919682631049348),(265,1324083581899038726),(266,1324114368627269638),(268,8634116660276118233255),(275,1035923583082487942),(277,4058747622506346389541),(284,235),(286,414377900465627161),(287,14647097629632178044934),(288,224308828790877),(289,815249400431542409),(290,756652571858640921),(291,262460819671553603842240454660),(299,8264830478787793682528),(301,828744803331924062),(303,92919471218836),(305,1806001728584532012),(309,9445746397716004733073),(312,67627347927078),(314,463926292795531271),(336,756652571858739241),(337,5369094183),(340,105015240130704),(344,125355601207437),(351,9372085538152712339582),(353,3154370577),(356,9335079443514820132892),(357,1783483730447704105),(366,8523422683936004055175),(367,11879645328),(368,55531042119757),(372,1819486138784964626),(380,391858250309730311),(392,9187550532977523703905),(399,104465954029718),(403,8265145763751085457574),(413,1121531562716209305),(423,1108009767241474203),(424,311992929939422362203222278174),(439,69825297080351),(446,887298196832829572),(447,896305396087570564),(448,950348591616016516),(449,124804368744580),(465,68916594074382001775976583),(478,999917328668999815),(481,1035945575865442438),(496,123709889429532),(499,1819512526862622749),(500,1837526928123871308),(502,923326993851793540),(504,932334193106534532),(506,55616823422432118175875205),(507,986377388634980484),(508,56631426015279),(509,119860593524899),(535,6375989289),(576,981902380739747986),(578,3911142141423696347164),(602,8412530502476195242009),(604,122060220711062),(607,123709488226454),(614,52232909922324),(615,69826169790551),(619,1144052860663341242),(655,1135030266232471708),(658,8117526753722108256404),(661,16712007861),(677,3911142141423696289820),(678,7674552683927042113669),(690,32040076413534073967444021),(695,69825901346854),(707,1148522370530853014),(709,15436906723),(712,4501496501875354517541),(723,9445872502353392214173),(730,1639370194458222636),(740,69827176357919),(741,8560320698775009263749),(746,1071984270166909094),(755,16711983273),(759,7859141721854412128389),(764,274854728576352975323606138924),(765,391835709247488007),(766,1062975421309026341),(767,2150175605558518084886296915075089),(772,1639370194458083372),(777,130307430383788),(778,138554371571884),(787,13503584176538181550126),(790,139654017630414),(791,131407076245678),(792,139654017433774),(833,127008022667411),(840,139104932864153),(845,1148555905367113890),(846,14899929223),(848,29138735923205),(864,101167217918085),(865,112713230590085),(874,1153061708313116862),(875,136901949825174),(884,213856219611140),(885,436895898602283028),(886,216055242866692),(887,218254266122244),(888,32039854985043496782929964),(889,1751958533056086060),(890,222652312633348),(891,3318039),(892,224851335888900),(893,7748447747163028619411),(896,1193512179262144556),(897,3318025),(898,3350793),(899,3318029),(900,3350797),(902,262474420123926762117593710596),(904,3252501),(905,56631425687559),(906,3350805),(907,815235655193903188),(909,14905541229190247309356),(910,9371635122109512581172),(911,144296340892049234050952912644575064154118),(912,140204713124024),(913,3318043),(914,3350811),(916,3219749),(917,3252517),(918,3285285),(920,21103644601264364274595286267793031172),(922,3252519),(923,3285287),(925,3350823),(926,1769972931565568044),(927,1787960941393371154),(928,1783483730447679532),(929,6612379995671306050116424070217734),(930,1819512527466643500),(931,1842030525603495980),(932,1751958535203831884),(933,1769972933713313868),(934,32040076413534073967443996),(936,876585),(938,139654017458353),(940,14757962747159198941214),(941,3350847),(942,1416241616613679270966477313500772559673827351),(944,3219781),(945,3252549),(946,1783483730783207455),(947,3318085),(949,3187015),(951,3252551),(952,3285319),(953,3318087),(955,1824016129241759820),(956,224307217989731),(957,1783483732595425356),(958,1801509128435875898),(960,1819523526945357882),(963,3318097),(965,262472608248006018793879035925),(966,1567305453124837404),(967,3318109),(971,99517144924293),(972,810695765172363287),(973,756685010740740136),(974,1026900988382969956),(976,3285357),(979,1652879343401680972),(981,954843394345042004),(982,14905536726140107472942),(984,138548264091780),(985,1143994578694602878),(986,963850593599782998),(987,1035908187637710950),(988,684627416702812184),(989,1008886589873487968),(990,810728206269186100),(994,9224493560170953719986),(995,657604719426961424),(998,8634116662475946819734),(1010,118211795796103),(1014,69521167673649961417113753),(1021,631425591586668726654827495646),(1026,968375086901174407),(1030,54429382639636),(1037,12027736546106338050089),(1041,1139534415213011092),(1045,80273342496798),(1052,5369102381),(1058,761196308224704647),(1060,486444288650321940),(1061,486444289657053225),(1062,968382783885197465),(1064,8560316187477793742984),(1066,92919001432212),(1068,66498779207020608142491780),(1070,4021840617514677665836),(1072,6789163015433339715732),(1073,77380661434351023514378446),(1075,9335065928322052685958),(1077,13429720619804935921701),(1079,631424986680919950936589779111),(1082,1117012568181407864),(1089,140204712927389),(1093,887298197302730884),(1100,684594973726924819),(1104,1116976830361927800),(1105,1044962122311188646),(1106,1044962122311188649),(1107,6789077428895121973342),(1108,140754468700371),(1109,1153060607929000084),(1110,1116972980930379896),(1111,138001058799764),(1112,77077654905419305472770198),(1118,6375989296),(1126,1819524075559976989),(1133,7859141730651176411289),(1139,1819524075560099884),(1144,9445872500154972766365),(1149,382851052867067933),(1151,38387121442957164687122480),(1153,9408979023552627589310),(1157,463924093772251215),(1158,76473782579684614331105333),(1159,1107989974287294614),(1160,828761848581095557),(1161,51682885672982),(1162,69825297276990),(1163,8523332619641111781512),(1164,436896997308620825),(1165,1148536116574019782),(1166,1071984270166614182),(1167,69827176489022),(1168,1153061709118554334),(1169,1153061708313116883),(1170,62870525954606529082695816),(1171,1153061709319864540),(1172,50583374045204),(1173,1148539965200285846),(1174,117112082432133),(1175,117112082702469),(1176,60480052568134),(1177,990909030104211609),(1178,140754199969961),(1179,828755250907390100),(1180,140754603188444),(1181,29138736037907),(1182,140204712927452),(1183,1148557009912512744),(1184,140204713124071),(1185,1008875593817440352),(1186,7932847631706153353351),(1187,1049431632111239192),(1188,1062975421309026473),(1189,1116968032187777040),(1190,9076843046387410722982),(1191,127008023134358),(1192,572017632124526614),(1193,123709354033357),(1194,140754603188460),(1195,32947139749155317058322478),(1196,122060220317831),(1197,1106912743459221716996),(1198,689132662241525788),(1199,120960574922900),(1200,139104999932013),(1201,1139548151188422704),(1202,1842020078028226564),(1203,16711614633),(1204,32039854985043497118449708),(1205,9150242661430939549736),(1206,17181909173),(1207,101167217746067),(1208,117110337872019),(1209,136905707946153),(1210,968383332164452484),(1211,828761848849703060),(1212,120960709206164),(1213,1148522370933604502),(1214,855785095612776583),(1215,1564720),(1216,1139527817807241364),(1217,16912711733),(1218,101715093651496),(1219,833251703238492188),(1220,127557107761288),(1221,1053947328648847525),(1222,101715094102056),(1223,69827176046639),(1224,990909029164490899),(1225,117111746961555),(1226,1071984270166769830),(1227,1148546560659128482),(1228,8117526766917120196756),(1229,1148557009912398008),(1230,725165861937872926),(1231,1044936279962443912),(1232,140754468700269),(1233,47834460618772),(1234,8634107674520225783943),(1235,8301741982433502462088),(1236,69825297342526),(1237,116010826121366),(1238,9335052421375286984858),(1239,1148519071995969686),(1240,76772545497186835041501237),(1241,46733808001044),(1242,140204444491960),(1243,140204712927445),(1244,1040432680804884615),(1245,1153060609606819997),(1246,67623522172948),(1247,968375086901149846),(1248,7932991765587738935428),(1249,12349513876),(1250,1143998428126150782),(1251,117111746961556),(1252,720660063086346385),(1253,1837526928593764442),(1254,77682819070750989487849650),(1255,6789163015433608175749),(1256,1044961022799683748),(1257,136905708339381),(1258,9371909852130196578344),(1259,684600476050317336),(1260,69825498677335),(1261,90712930852902),(1262,8523218975),(1263,9445881522749001547998),(1264,5167947824),(1265,262474420308376188456381071364),(1266,76170960756909156876255428),(1267,76171071437359852419358856),(1268,623992510520599813130888511621),(1269,32040223973969267557703684),(1270,101167217803412),(1271,572010484829143110),(1272,9335097462319832735940),(1273,463926291520200745),(1274,69825498578975),(1275,9408947487359716966578),(1276,486444291267928132),(1277,1126026915603955899),(1278,454892702644117542),(1279,631420149206582900915682164886),(1280,101167217746053),(1281,9335160511064878760114),(1282,436895898602479645),(1283,37934829043717),(1284,140754200355045),(1285,9408961004756541432034),(1286,507945),(1287,61030211002462),(1288,47830836387848),(1289,10133643272),(1290,6510329873),(1291,515045322516465976012119801990),(1292,810733700538114069),(1293,810717758425391156),(1294,1144051206965936180),(1295,22541666271249),(1296,10133643284),(1297,7859069664260307075112),(1298,12349513892),(1299,69824827088921),(1300,125906430894253),(1301,55528894308390),(1302,16711590021),(1303,382835108740366361),(1304,515045322516465967765447049350),(1305,16711590052),(1306,140754200363223),(1307,9335097462319832473764),(1308,108307600261140),(1309,69825297104947),(1310,123314344747336649388236871),(1311,101167217917973),(1312,138544303775764),(1313,1134992874514653269),(1314,53332622876701),(1315,74356280566222827522080855),(1316,810701265616691252),(1317,1108003719121903763),(1318,12147957908),(1319,116558702215221),(1320,117656267702320),(1321,6510329935),(1322,117656267702313),(1323,98964569841716),(1324,98964569751593),(1325,1126035161941188755),(1326,9999425558),(1327,10134659097),(1328,8523161631),(1329,1564713),(1330,61029405655102),(1331,9445881522749001547966),(1332,117658213859381),(1333,83018967040070),(1334,139648446742581),(1335,16712007833),(1336,1108007568553975958),(1337,463918595878076423),(1338,69825296998447),(1339,1153058410315186329),(1340,118211795779732),(1341,15905701936),(1342,1008859098927800343),(1343,141304358969440),(1344,59380406312996),(1345,14942340133497879494687),(1346,60480052420678),(1347,495452589698629654),(1348,69827176489054),(1349,17047216301),(1350,117657945956485),(1351,9408915964908889538722),(1352,1108009218089869510),(1353,15053020599040051159118),(1354,14430027923),(1355,954810955395702807),(1356,136905708314808),(1357,131407076245695),(1358,1107994922089595015),(1359,139654017376430),(1360,38387490413869084560539692),(1361,1071984270167023791),(1362,16711999672),(1363,1035926878865449012),(1364,69521019982594984262156422),(1365,631424986976139899957829845014),(1366,69825901404198),(1367,67627347927110),(1368,1153060607928934560),(1369,118209849352345),(1370,9445746396066401747101),(1371,828750302903738501),(1372,9076838540034976899143),(1373,828750302635278469),(1374,9076843046387410321479),(1375,116004315774998),(1376,108308674134052),(1377,101167217582213),(1378,1035944471051493460),(1379,9076843046387410083975),(1380,959382182505652377),(1381,123616465476733266517180420),(1382,124806919266468),(1383,8781690634858913120422),(1384,968391031027835033),(1385,1013430327111630998),(1386,1148541614467629206),(1387,8449626707038779580580),(1388,1040432680938946695),(1389,1143993478645424169),(1390,1031423832416788613),(1391,9445881521099733713007),(1392,1108016912322150575),(1393,9445881522744840306863),(1394,1107985025880760470),(1395,76473819184912146277613718),(1396,60480052568102),(1397,1040435979876737174),(1398,1044962121102721159),(1399,1148541614467727510),(1400,101165136601127),(1401,507921),(1402,69826236964912),(1403,9408965512753543889007),(1404,9408965512753543241791),(1405,1107986675349635135),(1406,77077654905420954740211862),(1407,8117310574342186369157),(1408,56631627399206),(1409,6494006103054195196039),(1410,1823973793681547270),(1411,1139534415078768788),(1412,7674728314962767921174),(1413,1130533264211607716),(1414,2039977),(1415,8560018917463640047748),(1416,959366238378991749),(1417,63777626147688221615734916),(1418,7859263343234412232836),(1419,8634058124478226407589),(1420,756688860172288040),(1421,810732055700734004),(1422,32040113316027771843190804),(1423,22542404493329),(1424,990909030103941189),(1425,9445872501803636400285),(1426,32039670540121858879045636),(1427,6510256205),(1428,130307430383781),(1429,9445872512250003521717),(1430,9408965508355497582782),(1431,140754200223928),(1432,9445881522749001416894),(1433,116556756058160),(1434,16039903280),(1435,16040960048),(1436,75319768064036),(1437,77380587534779237883355304),(1438,1026923531727184040),(1439,7674638256168252833801),(1440,9076838537839242789014),(1441,69825498669118),(1442,1837526928593731665),(1443,123315119569141137683497041),(1444,139104060407987),(1445,1153060609606918349),(1446,60479918178381),(1447,1130538760830238870),(1448,15944596389893),(1449,53332421550111),(1450,140202162667727),(1451,9372085537605775261916),(1452,139102516822221),(1453,9445881521099733065823),(1454,116556756058153),(1455,8744783632610385698964),(1456,3172975101312455720964),(1457,131398417907757),(1458,454892702778163205),(1459,463893304023654407),(1460,12148048020),(1461,53332421550148),(1462,69825498669085),(1463,69825498669141),(1464,88859811093664354722414598),(1465,14610298741271089045589),(1466,140754467790941),(1467,1139527817807437981),(1468,46731324760083),(1469,130307430523052),(1470,77078171589914098054824056),(1471,16039673904),(1472,127008492937429),(1473,136347965653040),(1474,139654620708912),(1475,3910970980995202121756),(1476,53331683303455),(1477,936862535100989575),(1478,85770430185500),(1479,990909030104211589),(1480,32040223973969267087769604),(1481,122604070322238),(1482,69825901404230),(1483,6510313551),(1484,1144034165945630846),(1485,7674638256169058181253),(1487,7637744768020833730696),(1488,579421832369791269522193391749),(1489,1787975784061984793),(1490,876624),(1491,3099395315889445421062),(1492,9371914346387263750270),(1493,7181475876),(1494,138552894742660),(1495,9408979023553500029150),(1496,56631627227183),(1497,46731995848709),(1498,59380540940324),(1499,262473817100029646078455365636),(1500,140212620040007303754317210332461541670916),(1501,56631426293839),(1502,1459212464192790532),(1503,59380540940356),(1504,55531578957860),(1505,2150165702038093121361511979204612),(1506,9224480048822248685746),(1507,8523702366),(1508,8523595835),(1509,454917444139106381),(1510,1108016365720871127),(1511,56631627014151),(1512,1153060609606778989),(1513,572010484829134927),(1514,108312969494662),(1515,1026940575633997924),(1516,454889953395154949),(1517,127008023158934),(1518,9298118379386046660742),(1519,9261094285200233324638),(1520,90716957876292),(1521,140754468577477),(1522,3221610527),(1523,7181475908),(1524,69826370846779),(1525,1139532216054038556),(1526,1107989973883478039),(1527,70730204196258027511496836),(1528,1153045214430232721),(1529,1819512527466668073),(1530,117110136406173),(1531,8523218991),(1532,981902380337037398),(1533,14430126215),(1534,50583642480708),(1535,9335183041156771053688),(1536,8191322725117680476198),(1537,1044962121573073032),(1538,936857587298787463),(1539,139654888955999),(1540,14026547292),(1541,486444289656987689),(1542,9372067511108812316840),(1543,1148557008368713906),(1544,14942434715138039472204),(1545,140204713124076),(1546,12349513749),(1547,110621361560689984376537134),(1548,12349513891),(1549,609136625549340423124380074134),(1550,116004651442196),(1551,7859209291242790887558),(1552,8523395679379461947524),(1553,118211795656837),(1554,127557107327109),(1555,127008492937366),(1556,1044949476047986823),(1557,8560316187477793636484),(1558,8560298169780749336712),(1559,127557309087877),(1560,8560316187478465282246),(1561,8117490718327281189009),(1562,959382182505652371),(1563,56631627333679),(1564,139652338729001),(1565,1468220762757849127),(1566,1643868844672458756),(1567,56631426162767),(1568,98414478770258),(1569,828761849185075237),(1570,140202431144134),(1571,454914145603756037),(1572,1153045214564835488),(1573,1139547611433017528),(1574,828750302635262097),(1575,6198795139782940852264),(1576,6789158510184444002320),(1577,15503909011),(1578,77380661434355422365843618),(1579,88859848225870223514075159),(1580,1139534415078654100),(1581,9076626844463339307143),(1582,1108007568553951385),(1583,6789217058628868120709),(1584,423386199231766547),(1585,131407277514926),(1586,59380137852945),(1587,7785255666367503343748),(1588,53332488675359),(1589,6510313489),(1590,69825901346878),(1591,69825901371423),(1592,828750302635262087),(1593,1044943978355556433),(1594,9371914347487110922366),(1595,1139548160047939757),(1596,2576128491365168211194885511299116),(1597,1153058409375654072),(1598,6198813158030546354216),(1599,53332153073695),(1600,1121526065091354820),(1601,1108003720128938134),(1602,6678478045741919027240),(1603,7859128219301800099880),(1604,572008835561693263),(1605,8265136760400524206236),(1606,1044962121573073092),(1607,125908847091925),(1608,1148557009912316094),(1609,125908847075538),(1610,1153060608667295957),(1611,954862087519248519),(1612,311992929976338370547801489438),(1613,120960574963845),(1614,46731190542358),(1615,29139004497942),(1616,436895897662758937),(1617,572010484829167645),(1618,12839352759550854438940),(1619,120960574529669),(1620,1148545463832297679),(1621,1013430876867518624),(1622,1071984270166999255),(1623,1031438677165801605),(1624,1040449725517054102),(1625,70126147096801536703266948),(1626,828755250437603476),(1627,125908377288852),(1628,1044962121572974728),(1629,1139548160517644445),(1630,9076843046387410583687),(1631,136905707823257),(1632,9445746397715132317841),(1633,1108003719927685270),(1634,66498779337645340180627590),(1635,17181909223),(1636,117112082899092),(1637,4161085457),(1638,140204444549345),(1639,1108007568553951367),(1640,130307430326444),(1641,1819512527131123753),(1642,1153045214429700177),(1643,77380661420849021262217422),(1644,77380661420850670529659086),(1645,116010826244244),(1646,139102651064525),(1647,1139527817807241369),(1648,1139528917520195737),(1649,1139548158973681773),(1650,138003609215111),(1651,1013431976714674336),(1652,1031438677636071560),(1653,9408839397120100843670),(1654,125908847075476),(1655,1031445275242569881),(1656,120960574455955),(1657,999917328669024391),(1658,1013428127551135879),(1659,125908376780947),(1660,1044962122512498852),(1661,936857587298803845),(1662,7382630441),(1663,13503584176538181550119),(1664,62871706577752443885592712),(1665,1044962121103302792),(1666,1004416529646256264),(1667,7933032305682778628231),(1668,720660063086346375),(1669,1108007568822427798),(1670,382851052867067941),(1671,8560329682881567031432),(1672,125908376821907),(1673,828750302635278471),(1674,101165808427143),(1675,1107983376009314352),(1676,238717171281338376),(1677,29139809771528),(1678,968378385436033174),(1679,441403896880578610),(1680,14831853662),(1681,1139534415078768836),(1682,1148557009039925468),(1683,1040432680939102358),(1684,7859141737249454194841),(1685,117110136520857),(1686,14295670937),(1687,968375085223190663),(1688,1144037465621381325),(1689,122060220833942),(1690,16711983257),(1691,139105000063069),(1692,828755250907390102),(1693,1450046),(1694,274854728576339464525059670060),(1695,1787985130246430726),(1696,810740302977540228),(1697,125906229469332),(1698,959381083127947397),(1699,981901280825409620),(1700,6789203551128319410278),(1701,7822126636516986896468),(1702,139654017433777),(1703,1031427131354554537),(1704,1040435979876712614),(1705,47834460635158),(1706,9408911461862038323398),(1707,139652338819167),(1708,71335183677961894102401192),(1709,10847149439983603220486),(1710,17181909161),(1711,127008962560169),(1712,1139536614907371733),(1713,981897982155882520),(1714,9408884439712303276198),(1715,1053966022494265479),(1716,139104060408019),(1717,122060220711065),(1718,8449626711987856973988),(1719,16040902799),(1720,1468229559052197894),(1721,1153045214430617760),(1722,11510507470966743607095885963048029403213172097028),(1723,116006664814642),(1724,69824827088918),(1725,1148557009912447198),(1726,69825498677279),(1727,1139548160517742749),(1728,1108003719927611545),(1729,12148088980),(1730,1148541614467629209),(1731,9150634524628716150919),(1732,1148519071995838512),(1733,12148088996),(1734,99517144965253),(1735,14966988897),(1736,12147990681),(1737,22541666254865),(1738,950360688592978068),(1739,9335097462319832539309),(1740,125908511531156),(1741,1044961021927252132),(1742,4058734105662231003212),(1743,139104998924305),(1744,1153061705090981983),(1745,999917325045055623),(1746,1031445275242807444),(1747,9076843046387410346119),(1748,8560320698774741164228),(1749,140754200477849),(1750,17181909145),(1751,136905708339369),(1752,83019436843090),(1753,761196308224721044),(1754,122060220211335),(1755,262473817321413092963657302052),(1756,127008694296791),(1757,69826371084375),(1758,409875400349704217),(1759,3763487110841554223108),(1760,314468810017979606455237853228),(1761,8634089656273022886021),(1762,1022438075987951764),(1763,6510329933),(1764,64381498707634834069553192),(1765,138550881624088),(1766,1571814550109012044),(1767,262471399174598938578800705564),(1768,1144037465621504206),(1769,32038674249289996760563716),(1770,1697280620208058318852),(1771,423386199231815687),(1772,16711999641),(1773,1108016365720871081),(1774,1121527164602867925),(1775,8412679160296561352741),(1776,8117549279416625111173),(1777,885524789128048197636),(1778,1475820599486753849348),(1779,32038674249289998237229062),(1780,1139534415547842590),(1781,53332421566549),(1782,136905774579814),(1783,1008926177124515936),(1784,32039854985043494433767428),(1785,14899929235),(1786,454892702778335252),(1787,995408230879887496),(1788,959382183109771397),(1789,8560118009301034123397),(1790,1153060608667254963),(1791,1071983716921057446),(1792,8744747577974843482260),(1793,122060220833945),(1794,47830836387860),(1795,14610298741271156154444),(1796,75264266203015660738723990),(1797,631424986976139924156146090146),(1798,120960574496901),(1799,9076870067985174806697),(1800,1035883995226906644),(1801,130857387729065),(1802,572017632728367166),(1803,8523079697),(1804,32040297760945562395926534),(1805,9076766459352000544921),(1806,185589517583524988967140641524760809091769432845516823),(1807,828750302635253896),(1808,2150173131189818190088820796588036),(1809,382835107062530056),(1810,136904567349432),(1811,1842020078028251140),(1812,17614299422823703224143002431442378773),(1813,7859141725702904152197),(1814,76774722483248046605123734),(1815,589329282504707858800415850583),(1816,283753167957860388),(1817,1639370194458124332),(1818,15089616805076205092868),(1819,756652568838610964),(1820,1801498680323637266),(1821,224857241853998),(1822,7933059319581075726472),(1823,9372085537605775261789),(1824,968375085693083784),(1825,9408654726992101580950),(1826,47831507476487),(1827,492749102924242514252317917318),(1828,454892702644117512),(1829,66498779337617297264885796),(1830,1062975419496824969),(1831,1139534415213011140),(1832,120960709206149),(1833,1139534415213011077),(1834,135252682408099),(1835,9076798001592225022102),(1836,1107989974085869718),(1837,32040113307019472607289390),(1838,6778798125),(1839,1044949476048052369),(1840,262474420123940274566078980100),(1841,1107983376008601623),(1842,2048763556633712833903644045885444),(1843,76776014034542084351565848),(1844,274854729056008854737420501036),(1845,1652879341253935148),(1846,454917444138770437),(1847,463926292795170823),(1848,8523726907),(1849,10847144905045612494854),(1850,2150175606465433851069543798202372),(1851,831924723608170158328480210953),(1852,14942047361034562379782),(1853,14942047361034696671238),(1854,1013431976714305681),(1855,7248412713),(1856,53332488593477),(1857,262472608284899506939419066372),(1858,30225949706227052745736198),(1859,71335072983970160288530573),(1860,32040223960462313543352340),(1861,1117020815994716263),(1862,2140056527769685770244),(1863,1144013821423108124),(1864,137997233012830),(1865,9335115471763895337054),(1866,17614360255194815450199064448174727207),(1867,810694664184340501),(1868,262474119515992529470319288326),(1869,2751758344),(1870,222109805535322),(1871,122106156801986368461291570),(1872,810695765172363284),(1873,1157564207555657758),(1874,99516070215708),(1875,262471398990104447652812963846),(1876,26391030702085),(1877,1144013819610365976),(1878,138550881722392),(1879,1148517421923115158),(1880,9297974255951902064766),(1881,7248404551),(1882,123315119551120140694773822),(1883,2576128491969778721973088668860444),(1885,69825297104943),(1886,9335083949869669654692),(1888,123315119510587745189404743)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752164,get4 s2752164 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752164 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37634982d112c5 0x158c41481539d56 0x20f4235848b09da 0x2dc02b85310a66) (w 0x2cc202bc2a10166 0x1b7433a82d112fe 0x1d440d0854a8467 0x152e0ad87b0858f)) (q (w 0x2274385cead1385 0x1e4e01689ea8eff 0xb444f0853d0a86 0x11ac16384890ea2) (w 0x19d44bf86d2858f 0x20fc41886dd0d26 0x1dfc29382c705a2 0x3aa45c842c781e6))) (q (q (w 0x12240d084849083 0x20a2420c2d11082 0x76417c49e18a8a 0xcb406c8e8d13da) (w 0x3cc13087f90216 0x27b607d8ea684c3 0x14ec23587511081 0xbe2163c2c70a82)) (q (w 0x2dc16348419886 0xb1e02b82a10166 0x11ac1308e810f25 0xb424385290a5e) (w 0x13b42b1815284c3 0x14c423582610912 0xb1c299883d1492 0xa8405980b700ae)))) (q (q (q (w 0x54e306820280af 0x17f2130c0fb1005 0x8e413b42c78c02 0x17f611c89e884ef) (w 0x27923e6c2390f99 0x8e44c549e58472 0x265e11c89969317 0x22c24f4c23915f9)) (q (w 0x8e400948b18472 0x6611c80188027 0x2e8200ec2390039 0x8e45f74afd8472) (w 0x269611c89a49723 0x359a5cec23918a9 0x8e46e14ba18472 0x2c5e11c8b1697df))) (q (q (w 0x382a62ac2391c11 0x8e410c4d678472 0x8e611c89fe8433 0xb437c8e8107d1) (w 0x2dc61408b7093ff 0x256a12bc15704ad 0x66c0d74dc381ae 0x382600987bc8337)) (q (w 0x206a02bc22900ad 0x5440cd84ad0536 0x1dbc37780b51cde 0x2d63bd8c9912d2) (w 0xac73685851ce5 0x66e0888001004a 0x66a14dcae11acd 0x184a0cdc7110e6a))))) (q (q (q (q (w 0x6b4355841f1c02 0x161474e865095c3 0x27fc25680d91c32 0x1e024ffc7771b86) (w 0xd5c39f478186ae 0x4442c987810ca2 0x1c444ff800505f2 0xe241c38e070eee)) (q (w 0xa84235848b0912 0x14bc2998057048a 0x8a405985290a62 0x20a475287e28223) (w 0xa84122811109da 0x44611480b30a66 0x3540dc8ab70f61 0x2274756819b103e))) (q (q (w 0xb4440d419b8ffe 0x1c467378151095a 0x1dbc0cd80fb0df2 0x19d43bd83e918b6) (w 0x3ab42a1853d05d6 0x1ffc41e88df1212 0x91415080b3113a 0xe2424580f30222)) (q (w 0x11ac1148489070e 0x8cc400419b80ae 0x3cc52642338fe6 0x91452682328e7f) (w 0x3cc08880b30a4e 0x66c23582290916 0x1e062238cfc8467 0x3ec1ae83570169)))) (q (q (q (w 0x1e042bf81b91016 0x150c29e8baf0c2e 0x227c41486750dba 0x66c11988910fd6) (w 0x2cc29382450542 0xe1c1c4848b0222 0x15c23582290912 0x66e2a287e2816b)) (q (w 0x8a412280b3016a 0xbe413086ee8467 0x3644196830903b2 0x1dec2a2838905d6) (w 0x14ec24483870a82 0x11ac24580f3016a 0x8cc11480b300ae 0x2cc05a85451052))) (q (q (w 0x1ffa05ac2290542 0x1fcc4008233927a 0x60c0ab87b084c3 0x2fca4ffc1b9156e) (w 0x15440d81af06ca 0x39bc0a8876f095a 0x27b40ce8a830ef6 0x316c4ff881f09e2)) (q (w 0x237c262805708d6 0x8a405985430222 0xf5a02ac67501e6 0x6761d28e191d16) (w 0x53c3d884ad0126 0x27fe3bd86ef01aa 0x2a746158d871d61 0x27fc006815b0112)))))) (q (q (q (q (q (w 0xe1c3bd876f0e22 0x15424683850712 0x3ab42a182eb0cea 0x11ac241883d1212) (w 0x131402b858d0cfa 0x44405a84e304c2 0x15611482450166 0x1eec168815b1b11)) (q (w 0xbac196811b0256 0x3262388c8e1149a 0x27fe2628ea509e2 0x11ac079884113d9) (w 0x53c0ce84ac9083 0x1ecc02480890dde 0x8a4183811b0256 0x12341c283890ef6))) (q (q (w 0x24f474784f11082 0xbac196842f13fe 0x19f423580550e22 0x98426280570b1a) (w 0x2cc08880b509c6 0x15da02ac229048a 0x19d45d786170f02 0x224444e889f0dba)) (q (w 0x44429382a100aa 0x8a405980b509c6 0xb4447f837a80ab 0x15411480570166) (w 0x15e00e87b080ab 0x117c22c8ba10026 0x2d63498ae08167 0x4c00e80190f6d)))) (q (q (q (w 0x1563a880548223 0x67602a80b70fd1 0x2002122c5e307a1 0x27aa150c89f047a) (w 0x64704442f964e 0x7441844711803a 0x743cd484183aa 0x3a5c3f148ff8026)) (q (w 0x27fe494853313db 0x11a570c7131ab5 0x1442564d878146 0x389c0b88e098df2) (w 0x20f2705c46b01f2 0xcac0ce4e8b8a66 0xffc1f44e97865a 0x1224016856d1c16))) (q (q (w 0x284274ec92908d6 0x11ac07c814b1c12 0x33e62ee8cf89c13 0x15e009801900ad) (w 0x3a9e1aa83590e89 0x326664c8e0907d1 0x3a5c1758a3f1251 0x1fcc0848890947f)) (q (w 0x150c29e8c989c13 0x12246238387107a 0x3266745846b0916 0x6140ab89110f61) (w 0x274175867518b6 0x3ae607989289223 0x3a5c02a88871222 0x24464848c990ffe))))) (q (q (q (q (w 0x24444758eb91a85 0x24da488c055110e 0x372c40f8c998372 0x3cc084810d0ffe) (w 0x237c488889d0916 0x1542358e8b110e 0x14bc2948e9c9223 0x3a760798d829b97)) (q (w 0x64009801d1055 0x3b0e2c2859a9d7f 0xa6a762c60d0d4d 0xc1a14dc6930cea) (w 0x1faa763c2eb1d2e 0x3b2650c87e1021a 0x3b2e44981090fe9 0x1aac05380a90c25))) (q (q (w 0x6e44784ecd835a 0x200a478c87b0dba 0x6dc3e14ecf933a 0x15b422a8ed19006) (w 0x354433185d29da7 0xa242568997074a 0x5fc128899f0286 0x27410e85e31a1e)) (q (w 0x19d42358275106a 0x14bc005842f0662 0xb40798dcb0a52 0x434769846b0912) (w 0x15429988271252 0x14cc4ff8829164e 0x6ec57987be84eb 0x3b244418e08885f)))) (q (q (q (w 0xba474f49ff9252 0x21742c783571506 0xb54320863d07fe 0x6f440587cb01f6) (w 0x122449489ff0372 0x20a429e854308d6 0x265c13c8baf0c2e 0x9d444886dd1662)) (q (w 0x211c29389110cea 0x21cc4c28937147e 0x28fc13a89ff00aa 0xba649480f31222) (w 0x38a41c3835912d1 0x2bcc16a82c306ca 0x43440981b70fa6 0x2dfa1ffc53d0a86))) (q (q (w 0x37ec4ca84470576 0x163e10e85e3122e 0x17a40fc82bb04a5 0x2c1c388d51c52) (w 0xe942c788d70752 0x50c0ab84ad0f76 0x2741ff884502fe 0x21ec19888310a7a)) (q (w 0x3cc0b3805508d6 0x44415400b870a 0xf8449c43ff8036 0x2bcc3e043e18dba) (w 0x202229ec1b9037a 0x14f412f858f91e2 0x2c36e8b3106c6 0x3cc24482e9021a))))))) (q (q (q (q (q (q (w 0x19d413a89ff1252 0x2444293805508d6 0x3264470400b947e 0x3cc08688211aae) (w 0xa8444f83310916 0x128451f800b1112 0x382a005c05508d6 0x86c1904275820e)) (q (w 0x7dc309899707da 0x362c3558c1903de 0x19d4175896f1402 0x2c743f042a18d26) (w 0x20f46c180f30542 0x13b429984e3033a 0x13b47528e970016 0x1232174c00b0a66))) (q (q (w 0xcdc49b48f18712 0x2bcc3e94911910e 0x7dc2f4824e96ff 0x37ee70288309b97) (w 0x1fcc705cd8301e6 0x38a6174805510f6 0x7bc0fa825713d1 0x38a412bcd8b10ae)) (q (w 0x3a5c174805510f6 0x34ee69d82489c53 0x390a4bbc977132d 0x3a7e0ad8e438436) (w 0x154752c93d110d 0x20f474e8e049da7 0x24f440f4e9d8542 0x40c49e8a409dab)))) (q (q (q (w 0x3a5c1308e9d1daa 0x59c3bf42619da6 0x5d472187b08eff 0xbac3bf811b0256) (w 0x38a4130893d1da6 0x5d600584e305d2 0x1ec2488c0551221 0x244408d812b1d3e)) (q (w 0x3b4c130893d02ea 0x138c17482eb1c52 0x9d458e41758016 0xba60ba8a4884c3) (w 0xba4448893d1139 0x5d600584e302ea 0x1eea174c15b12f9 0x27b2488c119024a))) (q (q (w 0x2c743f1497d85ea 0x29260ba853312fa 0x123458eca071c41 0x327a74ec46b1c53) (w 0x3a744188e9f8296 0xbd452487f31c12 0xa941b84a4982ea 0xb5457986410686)) (q (w 0x18ea74ec1b70f86 0x19d436c861712c2 0x9e43784ed78d26 0x1bc61b1899706f6) (w 0x35d21ffc3ff1dae 0x161437782e706aa 0x3a726bac48d0712 0x14bc549875b0ac6))))) (q (q (q (q (w 0x3a7652485330016 0x209c74e884507fd 0x13140ba84eb107a 0x2c27185630a5e) (w 0x14cc2938a4900aa 0x5c37882e887ff 0x49441383311056 0x13ac02a83ff0232)) (q (w 0x14cc00584c50a5e 0x13b440181751492 0x12121ffc00b0a66 0x204c0db87d305aa) (w 0x1bc60058a4907fe 0x1f4c6b380a70359 0x121431d82d50c2e 0x11ac24680f30de2))) (q (q (w 0x19d4349885709c6 0x1d3420284010812 0x131429388310a86 0xffc46f88130016) (w 0x38a21ffc17506b6 0x5d423587e30212 0x3882378c3ff0ac2 0x4240a58e8911e2)) (q (w 0xffc2b0817508d6 0x2c27186f10466 0xd6c0ba423387fe 0x6e476a42338466) (w 0xf8441e46f189c6 0x3cc12f8ea487c3 0x150c3a68405091a 0x138c02a846b07c2)))) (q (q (q (w 0x8cc3788561098a 0x5d41ad800b07fe 0x8ce0fb8d8a82eb 0x61a1f0c543107d) (w 0xffe4e7809d138a 0x98629782611525 0x3cc3a684050919 0x11ac0cc89c307c2)) (q (w 0x3a5c0ba800b098a 0x315c11988ec8a87 0x349c37688f70e66 0x50c0a681470052) (w 0x40c246816d02e6 0xbac74b85431042 0x98402a888908d6 0x150e00581751002))) (q (q (w 0x123400582611639 0x227c1ad846b0212 0x9860ba88010a86 0x5d42a1c4a11aad) (w 0x23c60798cb48de3 0x1b422c82b50179 0x372c4764a4987a6 0x29241d28d5b0b0a)) (q (w 0x1ecc024821b05d2 0xe1404e8cb50236 0x23dc470846b091a 0xbac19889c51a4e) (w 0x23c458ec0551112 0x22241988d8d138a 0x2a0c39c81bd00aa 0x13c437888e1107e)))))) (q (q (q (q (q (w 0x5d400582611d1e 0x238473e8b1c9507 0x149c3bd88f10e6a 0x13c437884c509c6) (w 0x36344e2800b1d1e 0x15444482610662 0x5d41f08a8302ea 0xf860dc8a6c8017)) (q (w 0x2c44f86f111c2 0x2082262c17504c2 0x984262833107fe 0xd6c0ba80551112) (w 0x2e0ba800b113e 0x12320bac2a10fc1 0x11ac13a8e27140e 0x1ffc74b817484c3))) (q (q (w 0x28f20bac19d0fd6 0x12a40ba826184c2 0x159c27184ed1226 0x370a0bac00b08d6) (w 0x35d44a34275821e 0x268c1c28e1907a2 0x111c2128a93000e 0x12a41d2856b16e6)) (q (w 0x159c27584e508d6 0x11ac2548059033a 0xffe00581751226 0x12a41ff82610479) (w 0x2c23581751226 0x299c21f855c82eb 0x265c11c42619662 0xffe08c81828473)))) (q (q (q (w 0x1be42c982410ca1 0x90624682ff16ca 0x49c262c9771cb1 0x21b440f889d0cea) (w 0x21ca2aec985110e 0x1f2a378c8091b22 0x251e0db856b08aa 0x1bbc30683891125)) (q (w 0x20a40a786ab16e6 0x251c43080f3091a 0x50c15088470472 0x1a4c23584a900b2) (w 0x27a40f78d8a8543 0xa844058807128f 0x50c4c2855d0de2 0x7400c801e8543))) (q (q (w 0x154150455d8026 0x159c27684e31226 0x16f2150c00b02ea 0x25a40c781b30c3a) (w 0xbfc40682e506b2 0x1c94003848d005e 0x10945a286ef1c32 0x209c63f814f16e6)) (q (w 0x244c23584a900b2 0x159c27684eb09ca 0x25de00582a100aa 0x216c0db89250471) (w 0xcc41ea85e90faa 0x12341c283a5013a 0x2dcc70c8d75088e 0x11ac254856b084a))))) (q (q (q (q (w 0x13ac27281430f16 0x11ac254891300b2 0x25dc0ba85670542 0x2052492c00b142a) (w 0xf5470c85e91aea 0x15ac5b98447084a 0xe943c5848d070a 0x249404e84eb09ca)) (q (w 0x12a4489805909da 0x2c2b382a108d6 0x1fca0bac97702ea 0x19d426242a194fa) (w 0x24a407989130286 0x74c4d744c5833a 0x50c262878b83aa 0x244a262c00b1226))) (q (q (w 0x52c3ff42a18542 0x244c49e8925907a 0x2c26284e30542 0x1e6448944c582ea) (w 0x131600584c50fd6 0x244c74b87990fd5 0x390a262c00b098a 0xcdc12b497785d6)) (q (w 0x26be02a887b04af 0x15451ec9851385 0x32d2541c4c51d72 0x261448981431d72) (w 0x1314541805510e6 0x86c3d84a838016 0x138c65a8ed296e7 0x2a0c4d789130286)))) (q (q (q (w 0x13144c2800b02ea 0x2dcc7584c5780aa 0x315c08d812b127a 0x138c76989130286) (w 0x5d42628a83135e 0x18bc49049af8016 0xf4c2f1857108b2 0x61c246838507ae)) (q (w 0xe9404e8cb501e6 0x8e4132846b0952 0x1544c28873108e 0x224444e86dd0d26) (w 0x13144d789130286 0x31a262c00b02ea 0x2c1504571805e 0x244443042a182ea))) (q (q (w 0x1d940db8b7e9243 0x9d443088130dde 0x3cc06b810d021e 0x215c11c827902ce) (w 0x15443d83310286 0xb8c01782fe935f 0xd8c3b2897b0dde 0xbfc12085709507)) (q (w 0x2352120c48d0916 0x18743a08d7518ee 0x235c10683a70b7a 0x19341728d27064a) (w 0x19d4349824105c6 0x50c42b823904f2 0x53c20284e30662 0x26bc245848d1062)))))))) (q (q (q (q (q (q (q (w 0x11ac254805911be 0xa84489805510f6 0xa8600584c502ea 0x10ba2b8c3550e89) (w 0x249c13c8e010eca 0x1672217c5110dba 0x358c3058ecb05fa 0x265c59885570aa2)) (q (w 0x18044ff8487085e 0x19d428886dd124e 0x9d43f387ff0dde 0x42406b810f1d92) (w 0x16415082f501e6 0x2c489846b0952 0x24f2217c175098a 0xa843ff848b09c6))) (q (q (w 0x20d24d7c46b085e 0x185c106821d0b7a 0x19d44cb8b9d0652 0x18f24ffc64d05c6) (w 0x1bd43a282c50c3a 0x20cc75983891b7e 0xb944ff860d04f2 0x1804412848d0482)) (q (w 0x67441e86dd124e 0x138c25480590286 0x51c0a5846b0916 0xa8421789af1226) (w 0x349a120c00b098a 0x6e44e4442f85e6 0x1f024d7c8090f92 0x26ba4ffc1b9037a)))) (q (q (q (w 0x2e7430b863d05aa 0x6e449386011c02 0x221c40486dd0a22 0x1d9429e4b739086) (w 0x261c403823904f2 0xb0c7534b9d8372 0x2dcc5ce8db298af 0x3cc0a180551b86)) (q (w 0x16408786ef021a 0x11ac254816701fa 0xa84120800b1226 0xd6c4044b73898a) (w 0x9e4541853c973b 0x261c403814f0472 0x12340a180551d9e 0x2e741ad81b908d6))) (q (q (w 0x2a0e02c80550372 0x2ac447fc01911fd 0x130c36e858f0aae 0x249c3008eb30e9a) (w 0x1234245840509c6 0x15444386dd16e6 0x904005846b0952 0x2e722c7c2a102ea)) (q (w 0x2a0c02a858f0332 0x244c23584a916e6 0x131415082410016 0xcc40c3458f82ea) (w 0x2a0c2c78143013a 0x90400589130952 0x11ac5b981750542 0x18743204175898a))))) (q (q (q (q (w 0xa860a5883e8483 0x5d400588011226 0x163e1758d26898b 0x3b1a493c1431969) (w 0x50c4894a8381e6 0x36ce2768e8e96e7 0xe9c3bb87391639 0x23dc541846b0952)) (q (w 0x32d409581bd0b1e 0x6e441084f109d2 0x222419b8b731a72 0x13146d988e100aa) (w 0x28fe51f81750016 0x215258ec2c506f5 0x131402a888901e6 0x2c0ba89130286))) (q (q (w 0x17a46398c7e96e7 0x1dec6ba88ed0e3e 0xe1402c83a5074e 0x122c272848d080a) (w 0x198c452471f88d6 0x1c7a639c5e31a4e 0x23dc04e8b7302ce 0xe94262833118e6)) (q (w 0x244c0a1846b0952 0x22240058a3f113e 0x34e238fc17500aa 0xcc438f88e107c2) (w 0x50c26280551112 0x2c51f889f1226 0x10941f4400b82ea 0x15ac5b78dc71c4e)))) (q (q (q (w 0x22920bac531020e 0x9da1f0c7b70bc6 0x151441344c586a6 0x2a8238fc0550016) (w 0x1af42168e1906ba 0x13a4202882706da 0x49c494848d1012 0x12a402c8a3d01e6)) (q (w 0x67438f8bc91226 0x1c7e005805508d6 0x28f607c81070df1 0x25921f0c38307c1) (w 0x66c0054965940e 0x24a420283e912ca 0x3cc24685410a76 0x66e763800b08d6))) (q (q (w 0x32d40ab815b1055 0x2c2a283370f2e 0x18223cbc71f0336 0xe9457a8b9506ba) (w 0x163c52482d5106a 0x86c0ad81bd033e 0x20ac04e8d1505d2 0x1d340cfc3371062)) (q (w 0xe1420287770f46 0x46c0958929091a 0x14c4235879701e6 0x2c2a0853b0a8a) (w 0x34e20cdc19b0e3e 0xcdc65a47979d9e 0x244c0a1871f0f47 0xe9c3a449658336)))))) (q (q (q (q (q (w 0x163c0cf879f106a 0x2c3cb84e9066e 0x31b470c419f866e 0xdb434686bd085a) (w 0x1640a1819f0b92 0x2c489846b0952 0x31b20cfc405070a 0x31cc174881706c6)) (q (w 0x12340cf8ca3003e 0x49c08d812b1252 0x1c7c19b896501e6 0x12a41d289130286) (w 0x67e005846b0336 0x25963fb8e970b1d 0x28fe2358c150919 0x28fa524c5851795))) (q (q (w 0x5cc3f14a3f9d2e 0xd7427a4b738052 0x1cc43ba87910e86 0x1645e486f91d1a) (w 0x2dca398c46b0952 0x24a42028731033e 0x2c0cd89131506 0x1a343a64731947e)) (q (w 0x25923a1c3a71512 0x1cc4513836d18da 0x67c48981430e3e 0x226238fc00b0336) (w 0x67c489871f028e 0x39944ad471f8336 0x3872398c46b018e 0x19f4014838902e6)))) (q (q (q (w 0x399c74b8bde9133 0x244c0a186af05d6 0x226439849658cfa 0x1c7c4b28a27028e) (w 0x67c51f8a831252 0x244c23584a900b2 0x82a0cdc00b0336 0x9345cd80d3051e)) (q (w 0x66c4f0800a833f 0x357c54f8dda8e3f 0x261465a47318cf2 0x3cc0a1805510e6) (w 0x1c7c2358913091a 0x289c41448998336 0x22644f0c7eb12cb 0x21ca44cc00b0336))) (q (q (w 0x244c0a1805511e2 0x36ec2238d9c947f 0x27455383d3114e 0xe142028c73112a) (w 0xe946398895074e 0x28fc49489130286 0x21cc23584a9130a 0x66c38f889900aa)) (q (w 0x66c00589e10016 0x11ac4f6848c8337 0x2c2a2819b05ea 0x434767825e8e3f) (w 0x66c235848d01e6 0x1c7c00585450a62 0x26c232819e84bf 0xbd4704848c833f))))) (q (q (q (q (w 0x15412f88268e3f 0x159212fc00b0a8a 0x14ec298819b080a 0x97e12f800b0a82) (w 0x3cc0868ecf126d 0x14c40cd825f1252 0x1596198800b0a8a 0x24a244cc6210c79)) (q (w 0x15142b2825f12fa 0x1514413819b0016 0x123212fc00b00aa 0x11ac489814311e2) (w 0x15c22b2c33104be 0x1af41d683590c4a 0x1db43c4878d06da 0x256c37686e90dea))) (q (q (w 0x3f4086810f00b2 0x244c24684a90212 0x97c0cd800b08d6 0x1be476045718ac2) (w 0x12a407e810f00b2 0x2c2358913091a 0x1c7a453c25f0336 0x11ac2b288a70ae2)) (q (w 0xdb43cb45658336 0x1584202835b1d6e 0x11ac25481430662 0x97c0cd800b1226) (w 0x51c74245718aca 0x16420284870eba 0x3adc1b687e30e3f 0xeb23aec561080a)))) (q (q (q (w 0xd6c3ae47978f1a 0x11ac254819b0016 0x15c42b2825f1226 0x87457487f68ae3) (w 0x2a8435e475d841a 0x10143bb835911ce 0x2674174892091e3 0x204c75b85c906c6)) (q (w 0x248619884e50d1a 0x235a478c3a711e1 0xd8c18f821d0ad6 0x3864212842d0d7a) (w 0x2f241ad892111e2 0x1640a18331080a 0x2c23589130952 0x15c42b2825f0336))) (q (q (w 0x256e14882769243 0x3a6238fc71f0fe5 0x1c7c27288f191e2 0x12a402c84051792) (w 0x24840cd891308d6 0x2c12f85650ae2 0x10145e488f08acb 0x244a2b8c05909ca)) (q (w 0x3cc198825f124e 0x1c7e2b2846b0916 0xf52478c6f518ad 0x119404d8ecb0bd2) (w 0x315c75a87bf070e 0xe941c282f506da 0x24842b387f29243 0x16400382750dea))))))) (q (q (q (q (q (q (w 0x3f408784890952 0x97c00589131252 0x11ac0cd8565047a 0x23c44d740078e3e) (w 0x3f411ec10f04ea 0x50c24688fb01e6 0x1dcc3c787968acb 0x3adc1ac88e70e86)) (q (w 0x2c2b2840506b6 0x1640ce80b70336 0x97c489846b0952 0x159600380550ac2) (w 0x3cc07e810d0479 0x2dc0cd85650916 0x12a402c8143033a 0x154003891308d6))) (q (q (w 0xa040f540b784be 0x229a0f5c2ff033b 0x244c254800b0ae2 0x11ac05b887b04be) (w 0x159c02a80070336 0x15400380b710f6 0x357c477400784be 0x2eac1d283a911ca)) (q (w 0x133c35b400b895a 0x2de00385f30bee 0x83410e85bd11dd 0xeb20cdc5f50be6) (w 0x1cdc3b882130b7a 0x138c49e88fc847b 0x8f471c80d91252 0x20dc256853311b2)))) (q (q (q (w 0x19440cd83250286 0x9741f285f708d6 0x15444085f50be6 0xbac05b89010cea) (w 0x36600388971d2e 0xc940f481430015 0x471c819b0e5a 0x96423580d9000a)) (q (w 0x240433a80551102 0x225c74b82eb016e 0x66c192400b800e 0x1c44089130286) (w 0x3a5c00580d980aa 0x240444b867505d6 0x20da005c007016e 0x326446c40b79c0a))) (q (q (w 0x14cc41b423d9032 0x4343fc823d04b3 0x15444080f30212 0x15da11ec0070016) (w 0x151422389010dba 0x17cc2f888370c76 0x138c12c88d90a4e 0x1c47e823d1252)) (q (w 0x36433a8900847b 0xb8c2f9823d0d6e 0x17d423585f70ca2 0x42405b40d9800e) (w 0x1c06c898d0ff2 0x1742003c00b00aa 0x1ff2005c5d3153e 0x20ea02ac81d0206))))) (q (q (q (q (w 0x363445040b78a66 0x204c08187f281b3 0x9660a686f4847b 0x37fc18f82b7153d) (w 0x97e10e8c731a4e 0x11ac48981750951 0x117c1ca83d282eb 0x15962a2883a899f)) (q (w 0x244a2b8c4050e99 0x1c2b2883b0296 0x270c093871f8ffa 0x18042cc472d800e) (w 0x2caa39bc5850d56 0x76469c87370aea 0x24141198d8b11d2 0x23cc10d83250ca6))) (q (q (w 0x4ac08d858f115a 0x328c46e82eb01b2 0x20744e1871f000e 0xc1206cc0070e5a) (w 0xc844cb857583de 0x4c4456821b0e3f 0x21a41758d83023e 0x1c06c89070cea)) (q (w 0x228472188ac8e5b 0x1c4e1812b0236 0x2a3409d474385d6 0x1dc6250848301c6) (w 0x360c3b885750471 0x364483872d0e86 0x259c175800710d2 0xdde1bb8e5481b3)))) (q (q (q (w 0x24e22bac1ef132d 0x1b844dd472d8db6 0x1c4b9889a8e87 0x1c06c889b0cde) (w 0xccc195889a81b3 0x166a06cc00701b2 0x1d323b8c30503b2 0x1864557474d870e)) (q (w 0x229e30682768f2f 0x353c5668a3704ed 0xa9e1278253054e 0x16b42d584170c29) (w 0x2486299883291f7 0xa9e0fb899f054d 0xc3417681ef04ed 0xe9c25742ed860e))) (q (q (w 0x6f43e549278a5e 0x13fc287801c92e7 0x26763228db6931b 0x267e32184290c79) (w 0x20ea4d7c0071075 0x19c45d749bb8296 0xecc00c49e18c52 0x13f4286871093db)) (q (w 0x2a0e4dd87fc947f 0xf0a44cc2c51131 0x2a861eb83db0866 0x2c34557c0071209) (w 0x2dce54e837e9657 0x25a25cdc5dd1a1d 0x10f41e94bcb8c3e 0x164e2c9848c982b)))))) (q (q (q (q (q (w 0xc92639c6ef0ec9 0xcf449a4c9982ae 0xea41d38df0867b 0x343e54f88a4926b) (w 0xc7a6a7c6af0dc9 0x8747098731056e 0x36361ad881c9aeb 0x244c0a18d390372)) (q (w 0x1c06c883b0a8a 0x19026a7cd4f1b67 0x14cc4894dcb88aa 0xbc4547891c9bb7) (w 0x376c41d4a8f9aa2 0x12a26f8c0070286 0x29242468389126a 0x53c6f5853308d6))) (q (q (w 0x22b416e88f31bb6 0xbd443080f30232 0x20ec502881d0b1a 0x23746f880d908d6) (w 0x115463f4861800e 0x376e0db87db1493 0x20ec502881d10c2 0x1c06c88dd08d6)) (q (w 0x21846ed83f490c3 0x11ac41d8a05103a 0x1b7446e8df101b2 0x353c5958007120e) (w 0x1f6c524883a9bb7 0x8e40f9825305b2 0x376c47485e910d2 0x1b7446e809d1be2)))) (q (q (q (w 0x1c5958d4f120e 0x1ff419880070ffa 0x1d342454239800e 0x9da3a6c35b091a) (w 0x272a16bc2d905ae 0x272e1ac87471bd6 0x122a394c7290dfd 0x239a2b8c48d0ae2)) (q (w 0xe2473a4d4f8dea 0x376e235848d0916 0x1aea6f8c10902d9 0xe2437a835911ce) (w 0x51c084846b091a 0x20ea6ffc68d029a 0x38660848e019c0a 0x8e6003823901b2))) (q (q (w 0x376e52981091bb5 0x36322b2c0070ac9 0x15944838e1d9106 0x1c46e8b2b01b2) (w 0x13f428688748acb 0x1c05b85649c43 0x241c1988db28acb 0x387406c4db3800e)) (q (w 0x23743fe8db31656 0x2ac446e4db3800e 0x319616a8c649c53 0x244a71cca051039) (w 0x28543ed4e438aca 0xfd44304e55836e 0x11ac1988a05103a 0x50c2b0800701b2))))) (q (q (q (q (w 0x281472a881c90c3 0x364003846b10c2 0x1ff42b28db31c86 0xdb46364861800e) (w 0x2d1414b87469c87 0x1a5c30689f504ee 0x348443486a90d5a 0xdb45a1835906aa)) (q (w 0x8e459580d91076 0x15946d9886111d2 0x265c1304565800e 0x2554354860d0a0a) (w 0x38e443486750d26 0x11ac2508565120e 0x23a411c8b2b01b2 0x36cc2b0800710c2))) (q (q (w 0x8e600380d91c32 0x4242988ddb02d9 0x15966fd87f284c3 0x36417a80c31c12) (w 0x218611c8b2b0dc2 0x8e443086db0a85 0x30c11c4db39656 0x13ac63c4ddb8fc6)) (q (w 0xdb46f5856706b2 0x36cc43080d908d6 0x30c4004db39bb6 0x8e459586db1b66) (w 0x123450380c69b67 0x51c0a6846b04c2 0x21846d9810902da 0xa840b6486181b2)))) (q (q (q (w 0x2cac36d88611bb7 0x3646d981090472 0x21846ae823890c3 0x37ee1668de69b67) (w 0x1aa270cc6331261 0x13ac2454e3989fa 0x396655288169cab 0x1ab4732c6011095)) (q (w 0x39d61d885d29ccf 0x29de33585df14ed 0x3a16255814304b5 0x2cc2744c6491511) (w 0x3a3634986d1087e 0x138c747ce910d51 0x1cd41654e918ace 0x1c42165ce73046e))) (q (q (w 0x26844244e7389aa 0x3a662f286809d2f 0x2f0a74ec45b07a9 0x2bec51d4eb18892) (w 0x1a8c0d64afb85c6 0xf62d685a9007a 0x1aec310861f1339 0xf24cec36f0d7a)) (q (w 0x16b201ec39b024a 0x22b20a9c5a902a6 0x8042d64eb58112 0x18ac2e84eb78736) (w 0xe6c0fc8cf89d73 0x122c5ba884899f3 0x3b061d8899496eb 0x2a22763c0410411))))))))) (q (q (q (q (q (q (q (q (w 0xb9c0634ed38c8a 0x9dc10c8eb89dab 0xe4c4f842198ce2 0x3ad60498eb493e3) (w 0x2ee275cce051065 0x5340a384eb1cda 0x16140b68deb0ace 0x370e3898dc29773)) (q (w 0x3b5e34a85050d55 0xafa76cc4d90901 0xcc6a042bf9ae6 0x29dc4004d41835a) (w 0x358e53b8d629db7 0x19ac76d8a631d19 0x3b7653b8eca9db7 0x27bc6df805b13f9))) (q (q (w 0x29dc7044edf85a2 0x108c76d8edd1dbe 0x42408780fd1ac6 0x358e49485b308d6) (w 0x36ae6f68dab0fed 0x37b60848dad1001 0x304c76dc6011769 0x4246d58ded1dbb)) (q (w 0x36b47044dab83c2 0x3b8e6d687f69dc3 0xb444ee8dc31225 0x43c2988ee30b0a) (w 0x36ae6d58ee10212 0x24a46d58dad1d95 0x138c28285191ac6 0x2dd62358b749ac7)))) (q (q (q (w 0x2dd453b8eb90fe9 0x1a4c5da88f694ef 0x78435686a90c02 0x36ac49c88ec9b57) (w 0x370e4ee88329b57 0x36ac5ba8eb985a2 0x3b7a53bcd6314ee 0x11ac2988e8f0c3e)) (q (w 0x19026d5c0fd021e 0xb4476f84490c3e 0x29dc49c8dec9dbf 0x18647474ded9ac6) (w 0x3ae477085311b56 0x29de6b18a771bda 0x20526b1c3131329 0x11ac5ba88d5140a))) (q (q (w 0x36ae1ad8812940b 0x3b22502ca771409 0x281653b8a051b5a 0x2ac46b986950221) (w 0x29de3fb81b90d52 0x20cc70286910fe9 0x299a5baca0516ea 0xd6c40b4ded8c5e)) (q (w 0x1aa455882be9d1f 0x24e428888010372 0x28142888b750212 0x29de2888a76857f) (w 0x17c4302871b13c5 0x27f410886f5176a 0x1c6e0f082d10c32 0x29dc38d86911d95))))) (q (q (q (q (w 0x3f408782bf198e 0xafe5028b750212 0x2dd415f86911d91 0x36b43f442bf940a) (w 0x209a4f1ce370e37 0x42438d4a058a66 0xffa15fc2bf13c6 0x2adc68a87b3138a)) (q (w 0x6dc50a87de87ff 0x200419a8d5707fe 0x12844708ddb07ff 0x15aa38dc6db0dc2) (w 0x2f1c130444b8896 0x381441982618a62 0x27746ec87e2938b 0xbfa4e2c9c505a2))) (q (q (w 0x278e0f085311d12 0xb444ee89c5106a 0x1d324e2c2d11b86 0x24a43c8878d1bfe) (w 0x2f6446c89131c4e 0x24a23a6c46b05a2 0xb4446c874d090a 0x1d3637a8ea6890b)) (q (w 0x18147428e711b81 0x27f45da8387041e 0x235c2c286190b36 0x12143f98dd9066a) (w 0x235446c82d103c2 0x11ac0cc871b138a 0x26c447043878dc2 0x1f846ec8816890b)))) (q (q (q (w 0x328c40a826113c6 0x11ac1c384851b56 0x98615f86db0dc2 0x128447083ff1041) (w 0x42408686db0dc2 0x11ac13a84aa870f 0xffe298810904eb 0x27bc1d489dd04e9)) (q (w 0x43c23585311dbe 0x9d6168810901fa 0x27f4108820f0e99 0xb446ec88d7090b) (w 0x9d470486e111b2 0x3ae407e810f0dc2 0x98615f8261070e 0x1fa419a8a1518a1))) (q (q (w 0x202425089d51c6e 0x9d6444887b1946 0x28543e481b71899 0x3cc08487e9066a) (w 0x2754651880904ea 0x1b6c130887b1112 0x98625082bf0dc2 0x200213ac697114d)) (q (w 0x19bc74c42bf9a6a 0x1b6c6ed438784c2 0x9841c386db057e 0x1e363348e988e37) (w 0x1c6c1308109057e 0x229c36d82be914f 0xafe130871b0212 0x1fa238dca050acd)))))) (q (q (q (q (q (w 0x2ecc6a748a79a6a 0x244a494c2d106f6 0x1644f749b1829a 0xd645e38928938b) (w 0x14c44d8816d028e 0x14c41b589ca9253 0x27743f149b186aa 0x24a41688d351397)) (q (w 0x26c41ac8c789253 0x11ac2b38deb09d6 0x24a649488810a62 0x21722b2cd350ac9) (w 0x24a42b249e38806 0x271425545658dc2 0x14c423589dd07fe 0x42445383ff85a2))) (q (q (w 0x34d470448a78aca 0xe1c3708565114e 0x1aa2130c261057e 0x324474681411ce6) (w 0x19a4349837b06c6 0x98444f887305a2 0xafe130887314b2 0xe1e36d8a59113d)) (q (w 0x9861308873057e 0x160215fcc7f1065 0x9d435645658372 0x3a346f642758d52) (w 0x150429d8570914f 0x29de35a86409253 0x3a9a5bac5c91061 0x144413a4c4d858a)))) (q (q (q (w 0x31e63158aa298a3 0x21d4178819506a5 0x18343058277132e 0x1a4c4348c790d56) (w 0xda469f87649a9f 0x8dc027837b1a7f 0xb440f083591456 0x176c6548d4e9bdb)) (q (w 0x138c6f688e90b12 0x16cc41d85330ace 0x22141ad881d11f2 0x39a26a7c2611136) (w 0x2a42104dff8c36 0x182c1c9851908c2 0x1aac6ff8a7a9cd3 0x138c275835906aa))) (q (q (w 0x20ec29985671bd6 0x226c47c8d4f11e6 0x1a4c130888505a2 0x39ce27e893c9a9f) (w 0x353c6c6888311b9 0x353e13089071136 0x16cc47c8ded1075 0x1c3617e870c9d13)) (q (w 0x28325c1c2d11705 0x22124d8c8f91362 0x3ae6130889b1d12 0x38a43548d7317fd) (w 0x23743fe81b90a22 0x162451c815297ff 0x2bfc2d64e298bb6 0x6e4714839b024a))))) (q (q (q (q (w 0x36342ed85890a22 0x23a441d8e050ffa 0x26c446e846b1d72 0x98444d88851a9e) (w 0x24a623589289c53 0x239c3c78dbb09e9 0x1234245840518da 0x11ac1ad83591252)) (q (w 0x26c471488f30c32 0x353c44d888511f2 0x22141ff84f584c2 0xffe130889b1a9e) (w 0x350404c8a37015d 0x54c45081ad0302 0x16242ed8bff007a 0x3cc4428e8911d2))) (q (q (w 0xffc46e81b90a22 0x43440e81090ffa 0xf6130889b09ea 0xf447982d10e19) (w 0x23e427a810f01fa 0xf613088851136 0x2be07784df0901 0x3be17889fb06a6)) (q (w 0x33aa086c1291a95 0xbac58843538ab2 0x137e3368c4a87ff 0x2b7227ac6771799) (w 0xcc4174492985d6 0x163e195858e85d3 0x359a4d8c4711b79 0x19dc60d4a378cea)))) (q (q (q (w 0x2c4633d8e5695bb 0xa6a176cc1905d9 0x17c44ab429b84ca 0x2f362f98dfe92af) (w 0x32225efc65f17bd 0x6ec0cf4bff884e 0x306e5d58db6833f 0x1aa2386cea90e19)) (q (w 0x1b8434286530a12 0x169e2d38b229913 0x2a9214dc26d0535 0x33ae1308b23865e) (w 0x2ee26a0c6e1198d 0x240417a88e11d06 0x159a5dcc2d117b2 0x2ee475584ed1aae))) (q (q (w 0x238444484a111da 0x2ee6197866f1896 0x34d46a5cddb1001 0x1c825dcc8f71772) (w 0x9845dc8d4f865e 0x328c72c4bb999d6 0x298c36b4d679b22 0x1fda6dbc16d0286)) (q (w 0x3a126b3c32f1ace 0x359c298832f08d6 0x312c46b4d679b6e 0xcbc62588309b6f) (w 0x36f67028d670cde 0x2a74044878107a5 0x1dc408d83850f76 0x16141758a2d060e))))))) (q (q (q (q (q (q (w 0x19bc34385e511aa 0x312c3f98619065e 0x33ac6b38db71b7a 0x2ee4130832f0cde) (w 0x1a44651887a8ee3 0x1dc471b87e90de2 0x1a465dc826105ea 0x2182378c9e30c81)) (q (w 0x27ac24647719202 0x357436d8d4a8f03 0xcf436d877090c3 0x2f1a19ec69110c2) (w 0x38144188db30a62 0x1dc437081c68ee3 0x1fe46d941c78bd6 0x71c3378cbf0ee3))) (q (q (w 0xf520e3c33d0d22 0x1794476433d8766 0x21862a28e428d23 0x1a9254ec6951c71) (w 0x197c19446a5882a 0x8e401e4bb98ca6 0xf62651c1c711f2 0xa1c31e4cbf8112)) (q (w 0xdb4506888499d7 0x20ec47c8239120e 0x11640094d4b838e 0x2d2c4aa4d6788be) (w 0x36ce70287fc9697 0x159c276881d1b22 0x71c41d85331946 0x36ce0e38db29b6f)))) (q (q (q (w 0xc144aa8b3d12b5 0x16346d9832d15c6 0x328c17581c710d2 0x27a24adcd4b0dba) (w 0x24a4450830503fa 0x256c4748db3065a 0x328c17581c710d2 0x20ec6db88dd1a96)) (q (w 0x71c47c8239038e 0x256e7358626838f 0x3122571c1df05fd 0xcbc4e14b3d8aae) (w 0x71c13080f31947 0x71c0ba87fc84c3 0x71a0bac53111f2 0x352e01e873f8e7e))) (q (q (w 0x98446e890702ea 0x5d46a7803c82eb 0x30942e186c29b67 0xa4460782070c26) (w 0x6ac35581c5015e 0x20ec63484e3016a 0xac424184a10d26 0x71c079805516d2)) (q (w 0x5d401e82eb1b66 0x3096634883a838b 0x199c05781ab09c6 0x128434981c50b16) (w 0x1545b482b10906 0x19d46d981c701e6 0x7160ba803d05d6 0x3bc13b85db18f1))))) (q (q (q (q (w 0x2f0a158c9970b12 0x249c27284eb16ce 0x20ec083814b18d2 0x120c25082b111e6) (w 0x21a447c8693038e 0x2da40ec81c503fa 0xf40e380f30ffa 0x352c6d9888502ea)) (q (w 0x716046818082eb 0x16242ec86291415 0x5d46d988dc8563 0x282e546820682eb) (w 0x352e3f481031011 0x1a2c48385c91075 0x15428886a91106 0x1cfc1308175038e))) (q (q (w 0x1b745c2403d807a 0x5d401e888505a2 0x9c448f403d84c2 0x5d6334893e80ab) (w 0x362130c7710079 0xf40e382610212 0x364061803c81b3 0x71e0a1858e81b3)) (q (w 0x36447c82390079 0x198c191403d800e 0xee41bf40d98caa 0xca41b186bc8473) (w 0x174c4ca86630c2e 0x27bc25583a50286 0x1af2130c5310cf2 0x196c354473f94ae)))) (q (q (q (w 0x198c17882188ee3 0x36ce10e89971aa2 0x3a5a398c2b70e61 0x358c7464db78a12) (w 0x14146a386290762 0x19e434981410d52 0x348474b4c7b98f6 0x203c63d88c30a62)) (q (w 0x22fc446887706b6 0x3a5a6b1c03d116e 0x226c1ad881d0a2e 0x358c340888511d2) (w 0x2d744614d638cf2 0xf445f88770db6 0xb9c17f4dbd9ac6 0x38a6473837a9bff))) (q (q (w 0x2fce1aa835917e6 0x5cc5f980751cf1 0x14c40f08dff178e 0x1bd41b58ea69c73) (w 0x1e403a8dff06f6 0x39660a3816c9caf 0x395c0ed86f51c51 0x3964168807500f2)) (q (w 0x38a61ac8e2883b7 0x23940edc1db02e5 0x12a272bcddb1c72 0x1dcc3bb8d71098e) (w 0x38a66268e289ae3 0x35c4263814d0955 0x395c71b4e6b8eee 0x18044244e378db6)))))) (q (q (q (q (q (w 0x39e6349890d1caf 0x38dc44288e90dca 0x11247354e378ac2 0x226c1c388729cd7) (w 0xe1e6b18dbd1c6e 0x23846b1c6f51c51 0x358c4834dbd91b2 0x1e46de8d4111f2)) (q (w 0x7846ff817300ea 0x23a46a088d49b7b 0x3a0e6a088b49c6f 0x1b746db4e89917e) (w 0x36f4744893f11ba 0x24fe33c803d1c6e 0x21ec6dbc6e10d01 0x36dc4484e37910a))) (q (q (w 0xe1c71b893f1136 0x39e448343878cf2 0x177c45f88e91c72 0x177c442493f807a) (w 0x226a49fc93f1c6f 0x24fe49f8e398bbe 0x23a446e8e1d1b79 0x38e471b893f0bbe)) (q (w 0x13c10a4387870e 0x24fe5158237042b 0xdec1b5873d0e66 0xb440f0835506b2) (w 0x1cf439982149b7b 0x36f439688009c3b 0x1fe41ad87e10a2e 0x36f62d9803d0fde)))) (q (q (q (w 0xd541ac829f1c39 0x1fd270ec2d106f6 0x1ff43f587e91b7a 0x1042924387870e) (w 0x16a40a982910d46 0x36f61cb89d10d02 0x1b6c1ad8c7b101d 0x230a63dc5d9007a)) (q (w 0x36f445d8c7b03b6 0x17643358589007a 0x11dc43a4c7b870e 0x31e4654827713f6) (w 0xa440ed89070d26 0x27c41cb89d10b52 0x21a447c85890bb6 0x316271bc03d117e))) (q (q (w 0xe5c4e881530082 0x38da71cc5890bb6 0x36f263dc38718f6 0x21dc71bc66b0bb2) (w 0x162401e8c7b110a 0x38dc4464c7b870e 0x162401e8c7b1136 0x38dc3f74c7b870e)) (q (w 0xe1c2c48c7b0ffa 0x11e44c04387807a 0x10424f4c7b8242 0x39e61d085cb1c6f) (w 0x2f7a744c03d1059 0x38147444bdf8a62 0x197c53d86aa9d73 0xdec1b182a50646))))) (q (q (q (q (w 0x3a9c40182bd0a2e 0x20a441b86f506b6 0x1e40a181471d72 0x38142fd817302da) (w 0xe1c33e833f0cf2 0x36fa765ce05104e 0x38fc2b34edf885a 0x19f4400853117be)) (q (w 0x21243fa4bdf8ac2 0x32ec3e686010c1a 0xd6c1bd87e106c6 0x1fa45ef869305a2) (w 0x34f23e6c03d0fde 0x25442388915085a 0x2f246e384ab095e 0x11c44b4442d8a62))) (q (q (w 0x18f430b82a51556 0x32ec22784490c02 0xd543f0836312c6 0x1a4c168835b06f6) (w 0x1fe43f4842d1002 0x50c01e87ef0cf2 0x1fac19f83590f9a 0x18cc74947cd8cfa)) (q (w 0x3b2c3e64aab8c02 0x31341bd4387870e 0x27425efc8e70f9b 0x1f8a626c5890bb6) (w 0x24f44008d3d94c2 0xf43f785090fd2 0xe1e76583870fe6 0x36ba71fcd790fc5)))) (q (q (q (w 0x1d622f0c6790bc2 0x1784700475984c6 0x144c43a4daf870e 0x35341264e018a02) (w 0x229464d82389d97 0x3b86331866505e6 0x3b8e28085130ab9 0x27644104ee58a2e)) (q (w 0x3b9e27185171026 0x2a7c15b8a211771 0x1aa43b885d1114a 0x3b9e10e86791dce) (w 0x3b9c3498beb0d51 0x3a847028eb906b6 0x1aac65d8ee29d73 0x18a40ec824d051a))) (q (q (w 0xbc448e82ff0432 0x87417181d50cc6 0xa3412642198d26 0x265c65d8ee38522) (w 0x8641948803104a 0x20b4349821d0cf2 0x5b40b9814300de 0x86601e8e0506b6)) (q (w 0x3b9e2c481f90b95 0x19f437282191d41 0x8661c38daf1d72 0x185c4ca891d148d) (w 0x191c48a86b706c6 0x98633c853104c2 0x291e2848511101d 0x22940ec843b1d95)))))))) (q (q (q (q (q (q (w 0xb8c331891d05fe 0x13cc205491d843a 0xa401186370c6a 0x1bd435c8dc10a76) (w 0xb143248a3b0f1e 0x20dc41f82ff17be 0xdec15d824d03b2 0xd5448e832906c6)) (q (w 0x51c0a6806f06b2 0xf40b681730286 0x8741ad8e050ac2 0x343c2e840238cf2) (w 0xe0c1bf88a48817 0x75c136840a8c93 0x384a205c21d0cf2 0x24f401147318e62))) (q (q (w 0x3a8401e835b148e 0x962011c219070e 0x8665b2816d028e 0x9661ab835d0e89) (w 0x8e01185e3070d 0x35c248ec0290b35 0x2f7e2988e290892 0x3b9c64984790c91)) (q (w 0x19266af83b90bc6 0x2002687c0231c7d 0x14246878daf927a 0x343e01e80230fde) (w 0xd6c15d819f0fc1 0xd8c57987bf06f6 0x178c3248ee10652 0xe1c10e86790fce)))) (q (q (q (w 0x8c3f785090fd6 0x67e6878143007a 0x1d241ad87891949 0x371c224838788e2) (w 0x14cc63f84ab0ace 0x1fcc01e87f90fc6 0x3a9c1b48b1c8c93 0x159c6e384491ae2)) (q (w 0x1f8c0a8853318fe 0x16cc0cf87f30c92 0x8e01187eb0ff2 0xd8c2eb86631aa1) (w 0x254448a83a50c2e 0x67e33c84ab095e 0x1aa2324c1211159 0x3cc45547898a2e))) (q (q (w 0x145c4548980963b 0x384e51388029a1f 0x20c258ecb1d0045 0xdf258ecb1d144e) (w 0xe741fd8019003a 0x1d46b1439d8742 0x20b271fc0f7020a 0xf458e8ea1944e)) (q (w 0x2f1c7358e28963b 0x27642b585311b8e 0x276658e85310b66 0x3dc082814d1ac5) (w 0x358e0808e12963b 0x26041dc86611149 0x102c709c5e310ce 0x1abc0798d630bc6))))) (q (q (q (q (w 0x8c4ec86af0dca 0xb4471f8d188817 0x26aa6b1c8651086 0x1241128dbf14d6) (w 0x219a535c4690b66 0x29aa6b1c0f31ac6 0x11dc6b180190846 0x3cc24f8b070722)) (q (w 0x1b9452380f7020a 0xf401181010d5e 0x102e20589d9067e 0x102e205803d1d41) (w 0x2bc24ecc545033d 0x1d476f4a6b8286 0x2bc60b884af12a2 0x21ca205c40b12c9))) (q (q (w 0x35e44184d63941a 0x39ae2f0840a9c7f 0x12b275cc6e11155 0x2af62348661157a) (w 0x38fe0798eb91c7d 0x38fc46c8b1d0045 0x102c01180f31d72 0x3dc0828af09c7f)) (q (w 0x26044048ecb8a62 0x3cc2d984ab08d2 0x2f1c58e85310202 0xfec1bf4edf8a62) (w 0xe641c8847908ee 0xf6c24c83b10772 0xe02770c5df07b2 0x11e42e98ac703a6)))) (q (q (q (w 0x127c01c83c90cc2 0x19ac2ef8ee10932 0x15ac27184470793 0x3b7c0114ee18ace) (w 0x20b271fce3f1cd6 0xf47414edf9af2 0x3ba458e8eca9dd3 0xf443b88bb0b66)) (q (w 0x39ac011840b1c7e 0x233616888cc963b 0x11e41e28cbd0701 0x12641e483990cc2) (w 0xf162ef866b093e 0x224429888471a42 0x3cc01e888d1d72 0x102e58e80230816))) (q (q (w 0x208440986dd1155 0x23b46f68ea2963b 0x384c67688891156 0x3cc2d988711202) (w 0x384e28b840b0046 0x3cc70986dd1a1d 0xa9453d4e138046 0x2c7470988309c7f)) (q (w 0x8c079840b0202 0x3a8e34987889cd7 0x315e37a8c571bc9 0x14425684691301) (w 0x1d92765c22918ae 0xdec3778ee986b2 0x3b2c43d82d100ea 0x3dc08281711cd6)))))) (q (q (q (q (q (w 0x102c58e8e1311b2 0x29f401180f30202 0x102c0808b1d1c26 0x9aa53ec02301e6) (w 0x12bc3e785270376 0xdea135c05100e2 0x1bbc62b82d11dd2 0x22ec0a58a1104d6)) (q (w 0x22d436e8a47105a 0xf453e88c3101e 0x3dc08281010816 0x8346a8426b8046) (w 0xd8c35482310cbe 0x2224168837b05fa 0x29f62b086e5067e 0x2464709c05118ad))) (q (q (w 0x8a441f8e6b9422 0x240407b810514fa 0x8c08088210a2e 0x36fa53ec26b0816) (w 0xa7c3a64ecb8892 0xbf411b823100ea 0x41440482d106f6 0x1d36080881901ee)) (q (w 0x1d341148e6b1005 0x40440c80f7020a 0x2afe1d28abe8e9b 0x1bd417e8e311d4d) (w 0x38c6168807506f6 0xe4465d8ee30c25 0x145c349849d1b4a 0x1bc2f18abd0bc6)))) (q (q (q (w 0x3b2a55ec67102e2 0x1b1c2e84e6b80a2 0x260433286610b0e 0x87433881430bc6) (w 0x2af610e8abd1d46 0x39ae63f8e6b1231 0x39ac41b8e31104d 0x38c607b810502e2)) (q (w 0x52c0b48d1b104d 0x3cc2d98abd1c62 0x29f4011826b0e9a 0x1b1c54685868e9b) (w 0x22942e883b906fe 0x2604332866108f2 0x3a8c338821d0bc6 0x29f67358a108d8f))) (q (q (w 0x15ac6e380511d61 0x24644d88c6902e2 0x20b4546c14b0a66 0x41401e874d1176) (w 0xf14135c26b0046 0x208428b887101e6 0x250401181010816 0x138c63443c584d6)) (q (w 0x1b6c3498e830d52 0x9ac20588c3105a 0x1c42135c3c5007a 0x26dc44643c58a26) (w 0x9ac205889f007a 0xb447548a8c8e9b 0x29f255ec89710e6 0x1b1c40580f501fe))))) (q (q (w 0x3cc2d984a1157a 0xf4423888d0046 0x1d34448840b113e 0xf12205c26b1052) (w 0x11c425543c58a02 0x44a53ec53b0e9b 0x1fa2089c6e90e1e 0x267416587f51abe)) (q (w 0xe94089802b004a 0x1a3406b81510952 0xd6c1b68d790c8e 0xdbc3fc85b30b92) (w 0xf401187eb0a8a 0x102c40087e30816 0x57 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,8120885333),(4,15906668685),(5,76775866388575340004229286),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,9335092931777203462164),(21,9372085527155850805335),(25,8117288054694513655941),(30,16979255381),(42,572017632728301606),(43,138553096519884),(49,13825794191),(87,117661972979867),(89,138553566380241),(90,77078356079875578978869396),(91,1116958684795887703),(97,16711491737),(99,30226281806164425760096260),(108,124807321944214),(110,1148556999710605353),(114,7342691439533838475398),(119,75566387139607554990522555),(133,7181320242),(134,707149264137011284),(136,1035947774888738918),(138,45860232044252777274487486149927469060),(139,25389360799403214108672004),(158,954862087519273109),(160,140204713124045),(169,626467786025566774630070681732),(186,140204713124072),(198,1319609671501783044),(201,9224371956933029240979),(205,11342766187),(206,1315106069458231300),(207,69822255232231323395088406),(209,8117490718327281188997),(217,423364206113579034),(226,5903647236803349586053),(227,127005741096983),(228,16913375373),(229,136901949825159),(230,1121518367436087446),(231,127008962699433),(237,38387305874350410112901140),(244,10773132750418941878276),(245,88255274419400942389723140),(246,10773348927599370608644),(257,810742502202318980),(258,1026919682631073957),(259,1026915284316102788),(260,1026919682362613892),(261,1026919682631049348),(265,1324083581899038726),(266,1324114368627269641),(268,122407465870126401263443988),(275,1035923583082487942),(277,4058747622506346389541),(281,15369412777),(284,1040440926202380420),(286,8264843990133075779605),(287,14647097629632178044934),(288,56630217932847),(289,815249400431542409),(290,1040445876421034153),(291,262460819671553603842240454660),(299,9408848383425547280480),(300,222108462727197),(301,828744803331924062),(303,1144041311294529686),(304,8560329672983143260247),(305,1806001728584532012),(309,76473081297118850762317849),(312,67627347927078),(314,9445872502353861918882),(315,102266259734690),(333,9408979010355736232111),(336,1143983580423331863),(337,5369094183),(339,76473118411300978417803400),(340,105015240130704),(344,1148554809681158351),(351,1026875697132134480),(353,3154370577),(355,1031448572636012581),(356,9335079443514820132892),(363,837766848812695697),(366,8523422683936004055175),(367,11879645328),(368,55531042119757),(372,104464947290247),(374,828761848916811924),(380,391858250309730311),(392,9187550532977523703905),(399,104465954029718),(403,8265145763751085457574),(413,1121531562716209305),(414,8560226112736332939399),(423,1108009767241474203),(424,311992929939422362203222278174),(425,1148538315932745878),(439,69825297080351),(443,9372053977219716202659),(446,887298196832829572),(447,896305396087570564),(448,950348591616016516),(449,124804368744580),(451,2150165701131620149135412155744309),(462,1031444175731146949),(465,68916594074382001775976583),(478,999917328668999815),(481,1035945575865442438),(482,9335047913926496256052),(484,9187519001181854236820),(496,7305671841799350550630),(499,1819512526862622749),(500,1837526928123871308),(502,923326993851793540),(504,932334193106534532),(506,55616823422432118175875205),(507,986377388634980484),(508,56631426015279),(509,119860593524899),(511,117110136447109),(517,9335092931777203462169),(534,4685950429614880161814),(535,1040432680334966931),(549,53332622827537),(576,981902380739747986),(578,262474421894836715040473759748),(602,8412530502476195242009),(604,122060220711062),(607,123709488226454),(610,75564874290398735776366746),(614,52232909922324),(615,1013422629388877957),(619,1144052860663341242),(623,1139547610023649464),(634,130857387729111),(655,1135030266232471708),(658,8117526753722108256404),(661,16712007861),(670,1013398437112561692),(673,139644487065687),(677,1134991228871524484),(678,7674552683927042113669),(686,981897982155915292),(690,9445746396615687774361),(695,69825901346854),(696,262472305868968153700064526356),(698,9408699764637844152482),(707,1148522370530853014),(709,15436906723),(711,127005741097110),(712,4501496501875354517541),(713,3726688205987186515988),(723,1153060607123431581),(730,1639370194458222636),(741,8560320698775009263749),(746,1071984270166909094),(752,16711999657),(755,16711983273),(759,7859141721854412128389),(764,274854728576352975323606138924),(765,391835709247488007),(766,76170886956420413016080517),(767,2150175605558518084886296915075089),(772,1639370194458083372),(777,130307430383788),(778,138554371571884),(787,13503584176538181550126),(790,139654017630414),(791,131407076245678),(792,139654017433774),(804,74961259836229473207877752),(833,127008022667411),(840,1144051210187161700),(845,1148555905367113890),(846,14899929223),(848,29138735923205),(850,9445872513899808006341),(864,101167217918085),(865,112713230590085),(867,42374274387266900861695351173527306388),(874,1153061708313116862),(875,136901949825174),(884,213856219611140),(885,436895898602283028),(886,216055242866692),(887,218254266122244),(888,33249481880019816981856300),(889,1751958533056086060),(890,222652312633348),(891,3318039),(892,224851335888900),(893,7748447747163028619411),(896,1193512179262144556),(897,3318025),(898,3350793),(899,3318029),(900,3350797),(901,138550613016600),(902,32040334487784028578684946),(904,981897982156111924),(905,56631425687559),(906,3350805),(907,815235655193903188),(909,756658069886918696),(910,9371635122109512581172),(911,631423775762667308418344468642),(912,140204713124024),(913,3318043),(914,3350811),(916,2400521),(917,3252517),(918,140204713124060),(920,1144041314314608809),(922,3252519),(923,9335178522157067837476),(925,3350823),(926,1769972931565568044),(927,810717759297798196),(928,1783483730447679532),(929,1139548161390157981),(930,1819512527466643500),(931,1842030525603495980),(932,1751958535203831884),(933,1769972933713313868),(934,51683154124822),(936,876585),(938,139654017458353),(940,38085074311363110877102110),(941,3350847),(942,6235751681621865832472),(944,3219781),(945,3252549),(946,1783483730783207455),(947,3318085),(949,3187015),(951,3252551),(952,140754468757724),(953,3318087),(955,1824016129241759820),(956,224307217989731),(957,1783483732595425356),(958,1801509128435875898),(959,138548733968436),(960,2150183033198901398153131014127620),(963,3318097),(964,1153060609606721693),(965,140200081907862),(966,140754603155685),(967,3318109),(969,32040223973969267557703701),(971,69827243597894),(972,810695765172363287),(973,756685010740740136),(974,1026900988382969956),(976,3285357),(977,815244451555491988),(979,1652879343401680972),(981,954843394345042004),(982,14905536726140107472942),(984,138548264091780),(985,1143994578694602878),(986,963850593599782998),(987,1035908187637710950),(988,684627416702812184),(989,1008886589873487968),(990,810728206269186100),(994,9224493560170953719986),(995,657604719426961424),(998,222108462858293),(1010,118211795796103),(1014,69521167673649961417113753),(1021,631425591586668726654827495646),(1026,968375086901174407),(1030,54429382639636),(1037,12027736546106338050089),(1041,1139534415213011092),(1045,80273342496798),(1052,5369102381),(1056,101167217795220),(1058,761196308224704647),(1060,486444288650321940),(1061,486444289657053225),(1062,968382783885197465),(1064,8560316187477793742984),(1066,92919001432212),(1068,66498779207020608142491780),(1070,4021840617514677665836),(1072,69825901289503),(1073,77380661434351023514378446),(1075,9335065928322052685958),(1077,13429720619804935921701),(1079,631424986680919950936589779111),(1082,1117012568181407864),(1089,140204712927389),(1093,887298197302730884),(1100,8523710511),(1104,1116976830361927800),(1105,1044962122311188646),(1106,1044962122311188649),(1107,77380661434359820144066734),(1108,140754468700371),(1109,1153060607929000084),(1110,1116972980930379896),(1111,138001058799764),(1112,9408668237791386419350),(1118,6375989296),(1126,1819524075559919645),(1133,7859141730651176411289),(1139,1819524075560099884),(1144,32038489714280971536220164),(1149,9298203974172413362340),(1151,981897982156013608),(1153,9408979023552627589310),(1157,463924093772251215),(1158,76473782579684614331105333),(1159,1107989974287294614),(1160,8264848494286016135264),(1161,51682885672982),(1162,69825297276990),(1163,8523332619641111781512),(1164,436896997308620825),(1165,1148536116574019782),(1166,454917440850173957),(1167,69827176489022),(1168,1026875697132200023),(1169,1153061708313116883),(1170,138548666359831),(1171,463924093772226582),(1172,125906229338245),(1173,1148539965200285846),(1174,117112082432133),(1175,117112082702469),(1176,60480052568134),(1177,990909030104211609),(1178,262474421489161483201370275844),(1179,828755250907390100),(1180,140754603188444),(1181,29138736037907),(1182,140204712927452),(1183,727939574434684794745586524196),(1184,140204713124071),(1185,1008875593817440352),(1186,7932847631706153353351),(1187,9408668239440452534422),(1188,1062975421309026473),(1189,1116968032187777040),(1190,9076843046387410722982),(1191,127008023134358),(1192,572017632124526614),(1193,123709354033357),(1194,140754603188460),(1195,4021845121114304888878),(1196,122060220317831),(1197,311994441502579288907440308268),(1198,689132662241525788),(1199,120960574922900),(1200,139104999932013),(1201,1139548151188422704),(1202,810717757753950233),(1203,16711614633),(1204,32039854985043497118449708),(1205,9150242661430939549736),(1206,17181909173),(1207,101167217746067),(1208,117110337872019),(1209,8301845569623179034640),(1210,968383332164452484),(1211,9408654722043426816135),(1212,120960709206164),(1213,1148522370933604502),(1214,684593876161511445),(1215,1564720),(1216,1139527817807241364),(1217,16912711733),(1218,101715093651496),(1219,833251703238492188),(1220,127557107761288),(1221,105015844151461),(1222,1013431426018943123),(1223,69827176046639),(1224,990909029164490899),(1225,117111746961555),(1226,1071984270166769830),(1227,140200551743650),(1228,8117526766917120196756),(1229,1148557009912398008),(1230,314468810239372068233993814047),(1231,7248404528),(1232,140754468700269),(1233,47834460618772),(1234,1031448024155627655),(1235,8301741982433502462088),(1236,69825297342526),(1237,116010826121366),(1238,9335052421375286984858),(1239,136345281011742),(1240,50033617788953),(1241,46733808001044),(1242,140204444491960),(1243,140204712927445),(1244,1040432680804884615),(1245,1116958684124225559),(1246,67623522172948),(1247,968375086901149846),(1248,7932991765587738935428),(1249,12349513876),(1250,4685909891720339972103),(1251,117111746961556),(1252,720660063086346385),(1253,83571406929944),(1254,77682819070750989487849650),(1255,6789163015433608175749),(1256,1044961022799683748),(1257,136905708339381),(1258,9371909852130196578344),(1259,684600476050317336),(1260,69822255232231322924867606),(1261,90712930852902),(1262,8523218975),(1263,9445881522749001547998),(1264,9408979015306290381007),(1265,4021840617514879008812),(1266,9298203974172413624516),(1267,76171071437359852419358856),(1268,9408668239440653861014),(1269,32040223973969267557703684),(1270,119860459266183),(1271,572010484829143110),(1272,1139538264443338957),(1273,463926291520200745),(1274,69825498578975),(1275,9408947487359716966578),(1276,486444291267928132),(1277,1126026915603955899),(1278,454892702644117542),(1279,1013398437112283152),(1280,101167217746053),(1281,9335160511064878760114),(1282,756658070088245288),(1283,37934829043717),(1284,140754200355045),(1285,68916667699208916605010071),(1286,507945),(1287,61030211002462),(1288,47830836387848),(1289,10133643272),(1290,6510329873),(1291,515045322516465976012119801990),(1292,810733700538114069),(1293,810717758425391156),(1294,1144051206965936180),(1295,22541666271249),(1296,10133643284),(1297,7859069664260307075112),(1298,12349513892),(1299,69824827088921),(1300,125906430894253),(1301,55528894308390),(1302,16711590021),(1303,382835108740366361),(1304,515045322516465967765447049350),(1305,16711590052),(1306,140754200363223),(1307,9408965508355497230498),(1308,108307600261140),(1309,69825297104947),(1310,1842018978516606982),(1311,9335065932723052249140),(1312,138544303775764),(1313,1134992874514653269),(1314,53332622876701),(1315,1139534415614607388),(1316,53332152672273),(1317,1108003719121903763),(1318,12147957908),(1319,116558702215221),(1320,117656267702320),(1321,6510329935),(1322,117656267702313),(1323,98964569841716),(1324,98964569751593),(1325,1126035161941188755),(1326,9999425558),(1327,10134659097),(1328,8523161631),(1329,1564713),(1330,61029405655102),(1331,9445881522749001547966),(1332,117658213859381),(1333,101159297933335),(1334,139648446742581),(1335,16712007833),(1336,1108007568553975958),(1337,463918595878076423),(1338,69825296998447),(1339,572009384847597616),(1340,118211795779732),(1341,15905701936),(1342,69825095983126),(1343,141304358969440),(1344,59380406312996),(1345,1116976278525370391),(1346,60480052420678),(1347,495452589698629654),(1348,69827176489054),(1349,17047216301),(1350,32040113279968184472084484),(1351,631419546256333135840313393314),(1352,1108009218089869510),(1353,15053020599040051159118),(1354,14430027923),(1355,954810955395702807),(1356,136905708314808),(1357,131407076245695),(1358,140754468741339),(1359,139654017376430),(1360,8560325195776425787526),(1361,1071984270167023791),(1362,16711999672),(1363,1035926878865449012),(1364,69521019982594984262156422),(1365,9335043363041358626897),(1366,69825901404198),(1367,138555108810837),(1368,1153060607928934560),(1369,118209849352345),(1370,9445746396066401747101),(1371,828750302903738501),(1372,9076838540034976899143),(1373,828750302635278469),(1375,116011832107030),(1376,108308674134052),(1377,101167217582213),(1378,1035944471051493460),(1379,9076843046387410083975),(1380,959382182505652377),(1381,123616465476733266517180420),(1382,124806919266468),(1383,8781690634858913120422),(1384,968391031027835033),(1385,1013430327111630998),(1386,1148541614467629206),(1387,8449626707038779580580),(1388,1040432680938946695),(1389,1143993478645424169),(1390,70126220933327874010955926),(1391,9445881521099733713007),(1392,10847149439983603220503),(1393,238718270792957957),(1394,1107985025880760470),(1395,76473819184912146277613718),(1396,60480052568102),(1397,1040435979876737174),(1398,1044962121102721159),(1399,1148541614467727510),(1400,2576118587844743040491321496322052),(1401,507921),(1402,69826236964912),(1403,9408965512753543889007),(1404,9408965512753543241791),(1405,9076626837864524267571),(1406,65893984233300869403254917),(1407,8117310574342186369157),(1408,56631627399206),(1409,6494006103054195196039),(1410,1823973793681547270),(1411,1139534415078768788),(1412,7674728314962767921174),(1413,1130533264211607716),(1414,2039977),(1415,8560018917463640047748),(1416,999917327125627030),(1417,63777626147688221615734916),(1418,7859263343234412232836),(1419,981897982156251301),(1420,756688860172288040),(1421,810732055700734004),(1422,76472417106243609755910172),(1423,22542404493329),(1424,990909030103941189),(1425,16711999669),(1426,32039670540121858879045636),(1427,6510256205),(1428,130307430383781),(1429,138549807210581),(1430,9408965508355497582782),(1431,140754200223928),(1432,9445881522749001416894),(1433,116556756058160),(1434,16039903280),(1435,16040960048),(1436,75319768064036),(1437,77380587534779237883355304),(1438,1153061707440578720),(1439,7674638256168252833801),(1440,9076838537839242789014),(1441,69825498669118),(1442,1837526928593731665),(1443,123315119569141137683497041),(1444,139104060407987),(1445,1153061709319979213),(1446,60479918178381),(1447,1130538760830238870),(1448,15944596389893),(1449,53332421550111),(1450,140202162667727),(1451,9372085537605775261916),(1452,139102516822221),(1453,9445881521099733065823),(1454,116556756058153),(1455,8744783632610385698964),(1456,3172975101312455720964),(1457,131398417907757),(1458,454892702778163205),(1459,463893304023654407),(1460,12148048020),(1461,53332421550148),(1462,69825498669085),(1463,69825498669141),(1464,88859811093664354990891014),(1465,74356280539201229489848452),(1466,1008876143707422807),(1467,1139527817807437981),(1468,46731324760083),(1469,130307430523052),(1470,77078171589914098054824056),(1471,123154966773822),(1472,127008492937429),(1473,136347965653033),(1474,139654620708912),(1475,3910970980995202121756),(1476,53331683303455),(1477,936862535100989575),(1478,85770430185500),(1479,990909030104211589),(1480,8043748802220791185540),(1481,122604070322238),(1482,69825901404230),(1483,6510313551),(1484,1144034165945630846),(1485,8523427187534893187208),(1486,92369446150184),(1487,7637744768020833730696),(1488,123709689569415),(1489,1787975784061984793),(1490,876624),(1491,3099395315889445421062),(1492,9371914346387263750270),(1493,7181475876),(1494,138552894742660),(1495,9408979023553500029150),(1496,56631627227183),(1497,46731995848709),(1498,59380540940324),(1499,262473817100029646078455365636),(1500,138001461330070),(1501,56631426293839),(1502,1459212464192790532),(1503,59380540940356),(1504,55531578957860),(1505,2150165702038093121361511979204612),(1506,9224480048822248685746),(1507,8523702366),(1508,8523595835),(1509,314470321581096005162198482988),(1510,4095641104608263618604),(1511,56631627014151),(1512,1153060609606778989),(1513,572010484829134927),(1514,108312969494662),(1515,1026940575633997924),(1516,454889953395154949),(1517,127008023158934),(1518,9298118379386046660742),(1519,21103644621072614456242361740374220806),(1520,90716957876292),(1521,140754468577477),(1522,3221610527),(1523,7181475908),(1524,69826370846779),(1525,1139532216054038556),(1526,1107989973883478039),(1527,1013429776952729733),(1528,1153045214430232721),(1529,1819524075560017961),(1530,117110136406173),(1531,8523218991),(1532,981902380337037398),(1533,14430126215),(1534,50583642480708),(1535,69824827498575),(1536,8191322725117680476198),(1537,1044962121573073032),(1538,936857587298787463),(1539,139654888955999),(1540,14026547292),(1541,486444289656987689),(1542,9372067511108812316840),(1543,1148557008368713906),(1544,14942434715138039472204),(1545,140204713124076),(1546,936862535101046920),(1547,110621361560689984376537134),(1548,12349513891),(1549,30528992912474685042966564),(1550,116004651442196),(1551,7859209291242790887558),(1552,8523395679379461947524),(1553,118211795656837),(1554,1116958684795863127),(1555,127008492937366),(1556,1044949476047986823),(1557,8560316187477793636484),(1558,8560298169780749336712),(1559,127557309087877),(1560,8560316187478465282246),(1561,8117490718327281189009),(1562,959382182505652371),(1563,56631627333679),(1564,139652338729001),(1565,1468220762757849127),(1566,1643868844672458756),(1567,56631426162767),(1568,98414478770258),(1569,828761849185075237),(1570,140202431144134),(1571,454914145603756037),(1572,1153045214564835488),(1573,1139547611433017528),(1574,127008962683044),(1575,6198795139782940852264),(1576,77380587539285585618550941),(1577,15503909011),(1578,9187334327205899813014),(1579,262459308071489659496600485892),(1580,1139534415078654100),(1581,9076626844463339307143),(1582,1108007568553951385),(1583,6789217058628868120709),(1584,423386199231766547),(1585,131407277514926),(1586,7248551953),(1587,7785255666367503343748),(1588,53332488675359),(1589,6510313489),(1590,69825901346878),(1591,69825901371423),(1592,828750302635262087),(1593,32038858707716387775758340),(1594,9371914347487110922366),(1595,1139548160047939757),(1596,1148545463832322223),(1597,139102516387987),(1598,6198813158030546354216),(1599,53332153073695),(1600,1121526065091354820),(1601,1108003720128938134),(1602,6678478045741919027240),(1603,7859128219301800099880),(1604,1139547610023633080),(1605,8265136760400524206236),(1606,1044962121573073092),(1607,125908847091925),(1608,1148557009912316094),(1609,125908847075538),(1610,1153060608667295957),(1611,954862087519248519),(1612,9076626844464211763347),(1613,120960574963845),(1614,46731190542358),(1615,29139004497942),(1616,436895897662758937),(1617,16711590036),(1618,12839352759550854438940),(1619,120960574529669),(1620,1148545463832297679),(1621,1013430876867518624),(1622,1071984270166999255),(1623,1031438677165801605),(1624,1040449725517054102),(1625,70126147096801536703266948),(1626,828755250437603476),(1627,125908377288852),(1628,1044962121572974728),(1629,1139548160517644445),(1630,9076843046387410583687),(1631,1044949476048052359),(1632,9445746397715132317841),(1633,1108003719927685270),(1634,66498779337645340180627590),(1635,17181909223),(1636,117112082899092),(1637,4161085457),(1638,140204444549345),(1639,1108007568553951367),(1640,130307430326444),(1641,1819512527131123753),(1642,1153045214429700177),(1643,77380661420849021262217422),(1644,77380661420850670529659086),(1645,116010826244244),(1646,139102651064525),(1647,1139527817807241369),(1648,1139528917520195737),(1649,1139548158973681773),(1650,138003609215111),(1651,1013431976714674336),(1652,1031438677636071560),(1653,7382368301),(1654,125908847075476),(1655,1031445275242569881),(1656,120960574455955),(1657,999917328669024391),(1658,1013428127551135879),(1659,125908376780947),(1660,127008962322565),(1661,936857587298803845),(1662,7382630441),(1663,13503584176538181550119),(1664,62871706577752443885592712),(1665,1044962121103302792),(1666,1004416529646256264),(1667,7933032305682778628231),(1668,720660063086346375),(1669,1108007568822427798),(1670,382851052867067941),(1671,1153060607123234964),(1672,125908376821907),(1673,828750302635278471),(1674,101165808427143),(1675,1107983376009314352),(1676,238717171281338376),(1678,968378385436033174),(1679,441403896880578610),(1680,14831853662),(1681,1139534415078768836),(1682,1148557009039925468),(1683,1040432680939102358),(1684,7859141737249454194841),(1685,117110136520857),(1686,14295670937),(1687,968375085223190663),(1688,1144037465621381325),(1689,122060220833942),(1690,16711983257),(1691,139105000063069),(1692,828755250907390102),(1693,6789163018732612681790),(1694,83571406872600),(1695,32040297639329678275895302),(1696,139104932913377),(1697,125906229469332),(1698,959381083127947397),(1699,981901280825409620),(1700,6789203551128319410278),(1701,6198808653876867432469),(1702,139654017433777),(1703,140204713124021),(1704,1040435979876712614),(1705,47834460635158),(1706,9408911461862038323398),(1707,139652338819167),(1708,71335183677961894102401192),(1709,10847149439983603220486),(1710,17181909161),(1711,127008962560169),(1712,1139536614907371733),(1713,98967321296948),(1714,9408884439712303276198),(1715,123709689569413),(1716,139104060408019),(1717,122060220711065),(1718,8449626711987856973988),(1719,16040902799),(1720,67294317474597534345284946113369571334),(1721,1153045214430617760),(1722,9371986446864805601430),(1723,116006664814642),(1724,69824827088918),(1725,1148557009912447198),(1726,69825498677279),(1727,1139548160517742749),(1728,1108003719927611545),(1729,12148088980),(1730,1148541614467629209),(1731,59243416400319521383055493),(1732,1148519071995838512),(1733,12148088996),(1734,136349911810101),(1735,14966988897),(1736,12147990681),(1737,22541666254865),(1738,950360688592978068),(1739,9335097462319832539309),(1740,125908511531156),(1741,1044961021927252132),(1742,4058734105662231003212),(1743,139104998924305),(1744,1153061705090981983),(1745,999917325045055623),(1746,1031445275242807444),(1747,9076843046387410346119),(1748,8560320698774741164228),(1749,123155772080181),(1750,17181909145),(1751,9335065932169672114200),(1752,83019436843090),(1753,77077581330115491655917730),(1754,122060220211335),(1755,1139547611433074913),(1756,127008694296791),(1757,69826371084375),(1758,5132066198220934963634023593050280),(1759,3763487110841554223108),(1760,314468810017979606455237853228),(1761,125352849211440),(1762,1022438075987951764),(1763,6510329933),(1764,64381498707634834069553192),(1765,60479649480721),(1766,1571814550109012044),(1767,262471399174598938578800705564),(1768,1144037465621504206),(1769,32038674249289996760563716),(1770,1697280620208058318852),(1771,423386199231815687),(1772,16711999641),(1773,1143983580423331860),(1774,1121527164602867925),(1775,8412679160296561352741),(1776,8117549279416625111173),(1777,885524789128048197636),(1778,1475820599486753849348),(1779,32038674249289998237229062),(1780,1139534415547842590),(1781,53332421566549),(1782,3911169166317311041567),(1783,1008926177124515936),(1784,46732801155094),(1785,14899929235),(1786,454892702778335252),(1787,995408230879887496),(1788,959382183109771397),(1789,32038674262801896630968326),(1790,1153060608667254963),(1791,29139474219027),(1792,9335169515514951745656),(1793,122060220833945),(1794,47830836387860),(1795,14610298741271156154444),(1796,8264952076524132671509),(1797,8264956589469608894489),(1798,120960574496901),(1799,9076870067985174806697),(1800,1035883995226906644),(1801,262464748717333810788410925060),(1802,572017632728367166),(1803,8523079697),(1804,490948991010873414),(1805,9076766459352000544921),(1806,3911169139928226652169),(1807,828750302635253896),(1808,9335169517714511872120),(1809,382835107062530056),(1810,136904567349432),(1811,1842020078028251140),(1812,222109872504885),(1813,7859141725702904152197),(1814,76774722483248046605123734),(1815,589329282504707858800415850583),(1817,1639370194458124332),(1818,15089616805076205092868),(1819,990909029164556421),(1820,76473081517835373134643368),(1821,224857241853998),(1822,7933059319581075726472),(1823,130296356143151),(1824,968375085693083784),(1825,69825901346847),(1826,47831507476487),(1827,492749102924242514252317917318),(1828,454892702644117512),(1829,66498779337617297264885796),(1830,1062975419496824969),(1831,1139534415213011140),(1832,120960709206149),(1833,1139534415213011077),(1834,436895898602676244),(1835,1067408640581115924),(1836,47830433693715),(1837,32040113307019472607289390),(1838,6778798125),(1839,1044949476048052369),(1840,262474420123940274566078980100),(1841,1107983376008601623),(1842,1067408641587847209),(1843,77380587498685012136861737),(1844,1139536613564719249),(1846,454917444138770437),(1847,463926292795170823),(1848,8523726907),(1849,140204712927451),(1850,9076843046387410657446),(1851,831924723608170158328480210953),(1852,8560320698775479427205),(1853,14942047361034696671238),(1854,1013431976714305681),(1855,7248412713),(1856,53332488593477),(1858,6788973832908948824146),(1859,71335072983970160288530573),(1860,139102448705566),(1861,138544975437911),(1862,9445881522749001294014),(1863,126454307012661),(1864,9445872446271386296414),(1865,9335115471763895337054),(1866,17614360255194815450199064448174727207),(1867,77380587498685011130130452),(1868,140754200477925),(1869,2751758344),(1870,8560221604188903317640),(1871,391842306719981593),(1872,954832945830068249),(1873,1153061709319676061),(1874,1148541614802927656),(1875,222108462784558),(1876,26391030702085),(1877,1144013819610365976),(1878,138550881722392),(1879,1148517421923115158),(1881,7248404551),(1882,1116976830026424440),(1883,1044961022799421573),(1884,1139547610023633044),(1885,69825297104943),(1886,9335083949869669654692),(1887,119860593524766),(1888,1071984270166843558),(1889,56631627382820),(1890,1153060609606852781),(1891,1026919682362613909),(1892,810733705034899477),(1894,626473226154834510923420565649),(1895,725163659088871452),(1896,725163654659670032),(1897,69825901387870),(1898,247613700556247612757293187076),(1899,139104060399773),(1900,1004420378876600466),(1901,130299040931876),(1902,9408979025193706758180),(1903,954832945830068246),(1904,9187518997329200554078),(1906,1139532216055480348),(1907,8560329707623531487365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752164 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7640f08c4d0fe9 0x5461ad87e08227 0xf420589b70fdd 0x128436342cb8056) (w 0x1fbc3f380f302a2 0x14bc1d645c9807a 0x35c3b584ab095a 0x1f46f186fd08e6)) (q (w 0x3aa41188237009e 0x44c363cd9f05a2 0x8c2d985c90fd2 0xb2c3f987eb0d26) (w 0x102c01e87ef0056 0x61c1b1853c8047 0x56c198808705d2 0x44e1688b8c8057))) (q (q (w 0x208400f802b1012 0x14f66bc882a8597 0xb2a2e4cab90951 0x4a4096811d06b6) (w 0x97e198825e8597 0x1e6c0f08e390f39 0x4a41658daa8dfb 0x35e440142cb8046)) (q (w 0x87419883250286 0x2764415470f8cf2 0x211419287b30286 0x19e410e8331139e) (w 0xfc0d649d98372 0xb4416a87c8807f 0xcc40ab842e9573 0x6dc1b18b7e885f)))) (q (q (q (w 0x20c255ec84505d2 0x2e361688b7f93ba 0x19944ec870f1639 0x1572387cb0708f2) (w 0x8942eb806d0886 0x7c04483b90722 0x3a6c3cd406d8cf2 0x6e4684455d8dfa)) (q (w 0x6e40c0806f0aba 0x11e43308c5900da 0x14247068b0708ee 0x383429e87b280db) (w 0x1c3c036814302b6 0x8c58384790a12 0x36aa036c35b0596 0xb2c03686e51a1e))) (q (q (w 0x24542e486bc80db 0x47409687ba8597 0x97c52c88728a7b 0x97e0368023113e) (w 0x20a423485450955 0x97c0a18b1b1936 0x1b444f88910a12 0x2a2c154406d8046)) (q (w 0xaa61ad8ece84bf 0x103620684370031 0x222a2a2c0f31641 0x4a424f8183007e) (w 0x8c6ec806c807f 0xbfc0ec8d3a80db 0xd8c422808701e6 0xfd418f82e30f56))))) (q (q (q (q (w 0xf41ad880f1a4e 0xfd6217821d0662 0x230c1fa81431dbd 0x2d7443b43f5807a) (w 0x223401e88c307ea 0xfd601e802300da 0x8c1fa81b9149d 0xf403688b5111a)) (q (w 0x24bc103830a87eb 0x125a2aec6570cb2 0x1df22e4c50108ee 0x7845da46fd84c6) (w 0x15162a2884a8e1f 0x2116234864b1c95 0x75c1fd84770ccd 0x1c3c46b484b83aa))) (q (q (w 0x1c3e448887b11aa 0x376a497c65d092d 0x144c6f749d981e6 0x11642bb4a598a02) (w 0x2c7607181389637 0x204a590c45f0aed 0x19746914d098a2e 0x346e3298db69a1f)) (q (w 0x325435485a11a1d 0xfec1c04d0f8a12 0x1aa46878d1a9a4f 0x3cc0b74d1b8a12) (w 0x27862ab89e09a77 0x15b26bcc4070719 0xaf41bd44ef89de 0x289c69587f2857b)))) (q (q (q (w 0x319a695c83105d6 0x376e24c818108f2 0x159c5d384e31ccd 0xbe406b803d1b8e) (w 0x3a5c07988450956 0x35e0f0856709c6 0x2ed217cce0d1bb5 0x396473d422b8456)) (q (w 0x5345784845960a 0x140008e6f15e3 0xaf25d3c259108a 0x1a2c5ba42bd86d6) (w 0x85610a823096eb 0x8ae57a86190455 0x1dda2a2c5451d2d 0x138c38d4ddb9b76))) (q (q (w 0x2712718c6930d52 0x239c4b48d7108e2 0x88c13b8279085a 0xd8c30b887f1c5e) (w 0x1a5c35d86b71512 0x1dc444c865f0d16 0x138c5558bd30d52 0x210c2b3856b1b8e)) (q (w 0x22244ea8bc91102 0x962216c4a11c62 0x169c41084e70eee 0x23b415280d7113e) (w 0x1aa430086930c7a 0x371c27184490d5a 0xdec3a885670ad6 0x169c41040d785a2)))))) (q (q (q (q (q (w 0x15143bb889f04b2 0x18f4476844f054a 0x180432e86931cfe 0xb443a886ad0d52) (w 0x18044aa8d568cbf 0x12844b482a50c7a 0x14bc294844f05a2 0xa9431e47718ea2)) (q (w 0x275642e8969138b 0x1dc61a1835d0ee1 0x20844aa8b370da9 0x138c28b856d0ee2) (w 0x149c29785290cbe 0xb441bd836301ae 0x2db43bb40d7885a 0x2dc232fcdc7119a))) (q (q (w 0x2f7c6b88b870e72 0x11c44f784ab00b2 0xde4544865f1b9e 0x2f4c354868b0d76) (w 0x159c2b58dc709c6 0x2f1c216803d057a 0x35c216c5311792 0x197e49786a881af)) (q (w 0x159c2718771872e 0x13c6f148cd8a66 0x2aae3458bd0925f 0x2cde54486471d09) (w 0x3fe70280ff1519 0x209a546c4691b61 0x38cc32040ff81fe 0x22225b6c61915ea)))) (q (q (q (w 0x36842b34b719c62 0x1aa430084e30c7a 0x20fa5e8c69312aa 0xdec1b18bd1119a) (w 0x10b406b8b7105a2 0x2a245558af481af 0x100c1af885c885b 0x186457a8dbb0c82)) (q (w 0x2336216854106bf 0x3a32555c06d11ad 0xdec1b18b718cea 0x1aa452c887b05a2) (w 0xf5a5e8c0d70d26 0x2f444704bdf8766 0x35c0364bd181ae 0x1512036cbd10d5e))) (q (q (w 0x1ab435486010cba 0x21ec1ad88130a2e 0x1ad45d3454581ae 0x18f419687f306f6) (w 0x1ab459d86011132 0x21ec1688bd111b2 0x151444885a71026 0x1fca59dc0d711aa)) (q (w 0x289435a832d174e 0x226431e829106f6 0xb4446c86010c26 0x2dd43534ba791aa) (w 0x2cec2898ba716eb 0x151444885a71026 0x35c43d8bd111aa 0x180457a8aaa8a8b))))) (q (q (q (q (w 0x21ec1688bd10d5e 0x2cee06b82f51557 0x108c036835f11ad 0xbd459d86ad14b2) (w 0x35c43d82d117a2 0x2bc2036c5450b1a 0x1ad442280050002 0xaf431e8af504b2)) (q (w 0x180469687f306f6 0x22445ba82d111b2 0x35c43d8bd100da 0x169c55586ac80db) (w 0x35c03688130a2e 0x3a14252895080db 0x21ca06bc619172a 0x1aaa2a2cd2d06b6))) (q (q (w 0xdec2d3c2591c7e 0x1ddc22789629557 0x113c2774af19556 0x151407f87e89677) (w 0x6dc76640ff9102 0x20242a2c5170252 0x1a4c6cf87c901fe 0x1584036867d0dca)) (q (w 0x373c4d8882696eb 0x371c2b3856b0892 0x28145d3c881007a 0x3fe07f8b750fd2) (w 0xbe227bcdcd09ed 0x35925bac499151a 0x2d7c65d4bd18446 0x1e47134b5f8a2e)))) (q (q (q (w 0x2d4603c8b509acb 0x24c26d0c0790d41 0x15aa6e6c61b074e 0x38fc4b44bd397a6) (w 0xd5c1bd86930d56 0x1d4422486e506ba 0x15ac27184e705a2 0x1b433e8dc70ace)) (q (w 0x2402717c0ff0ac2 0x6dc5ba4e31978e 0x2dd64038b749c67 0x1b1a05ac95d016a) (w 0x28ac0f088490b72 0x2dd2363c2d10c7a 0x35c43d64b7596be 0x1b1c5c381dd176a))) (q (q (w 0x164300863d054a 0xd0c25484ab0d56 0x138c6e7837b08e2 0x2122363c2d1007a) (w 0x1aac5ba860101e6 0x2fac349803d016a 0x11543638c691da2 0x1d4434986af02ce)) (q (w 0x1b433e86e50ad6 0x371c07f8e2f0ac2 0x64408a40b594a6 0x78c03e809f000a) (w 0x96414f8231046a 0x1c54384835d06ae 0xdec3bb87250e0a 0xb4422a844f168a))))))) (q (q (q (q (q (q (w 0x1b943a880dd0ac6 0x1b433e803d06b6 0x14bc0b380ff0ac2 0x27e05a85330a52) (w 0x14bc01e84f70ad9 0x2d404f87510a52 0x180c73f40dd81fe 0x37607f80dd022b)) (q (w 0x646515829f1d4d 0x202c2ae8af70c79 0xd845af82790c0a 0xd0c1b1819112ba) (w 0xb4422a837b1da2 0xf43a487770e9e 0x14cc294852f0a4e 0x27c37286930ea2))) (q (q (w 0x1584036867d01fe 0x37422780b501ba 0xdec3bb85a6813f 0x138c27382d10892) (w 0x1d446e385670ad6 0x1be423984ac816b 0x206c3f180751c4e 0x8c411a8ae903c6)) (q (w 0x25a43b7829f054a 0x14a42978e0707d2 0xd5c1ae837b0a66 0x1a4c05a875105a2) (w 0x1b433e86e51676 0x2d604f80ff0ac2 0x1da46df8bbd177d 0x389c3008059028e)))) (q (q (q (w 0x2f6435584a90956 0x138c27b86c708e2 0xb4401e85670ad6 0x1abc07f8751016a) (w 0x1b433e86e50d26 0x113c08a40dd8ac2 0x294c6e380dc822b 0x78e3028c0a81bb)) (q (w 0x1d3c0c88bbd06c2 0x381c3a487770ec6 0x2f641a185290a5e 0xb441bd856d0fc6) (w 0x14bc299809f09ee 0x14a405a80ff0ea2 0x3fc08a803d01ba 0x138c2738af0813f))) (q (q (w 0x159c29489d4816b 0xd5c4b18449016a 0x1a4c472837b06ba 0x1584036867d0dca) (w 0x2d607f809f05a2 0x159c27b89b11065 0x1fd449088e5007a 0xb444b184490a8a)) (q (w 0x20543498d9f0faa 0x19f437280ff016a 0x2d604f856100da 0x27c05a844f057d) (w 0x33bc7068152813f 0x176c1ed40b5872e 0x1d45658dbe81bb 0x12b40b6817101ea))))) (q (q (q (q (w 0xf5207fcb511c4e 0x31342ed81d91672 0x4a424f4115872e 0x118422d88fe82a7) (w 0xe5c28b81528323 0x19842d742bf9042 0x14a42738566895b 0x157642e89c48a8b)) (q (w 0xdec1ae83570e8e 0x15ac1688b450892 0x11543e345a79b8e 0xe941e980990112) (w 0x383464984690952 0x159c2b584e3088e 0x962363cd11072e 0x1ddc1bd835d0aba))) (q (q (w 0x1576413875105a2 0x1b1c29785331676 0x1c2604f858d0a8a 0x1c562dc81df0461) (w 0xe5c24f81291005 0x1c24363853317d6 0xb1412c46c7813e 0x151444087771556)) (q (w 0x11242b384e31676 0x1d442d347098ad6 0x15722d3c5450e12 0x1a4c2d3852f0a66) (w 0x19f42a28b3b0dca 0x27c2c6856100da 0x1b1c5d387e88abb 0x1c0403e45a78aba)))) (q (q (q (w 0x8d411880270502 0xe9408a87f70b72 0x1e4754803080fb 0x1bb41c582850502) (w 0xdc43ab87610e7a 0xa9403e89b1028e 0x12a430080590c7a 0xd0c23886ab0956)) (q (w 0xb443a8837b1b9e 0x1b9435786930b4e 0x138c22384550892 0xf42b3856b1b8e) (w 0x16342b0806d0cfa 0xc62ae86c7013e 0x1d6c1b8407d940a 0xd0c4ea8b4504aa))) (q (q (w 0xdec3498963089e 0x1f416887510dca 0x14c429785290a66 0x1584036867d0062) (w 0x3692018c09f0b1a 0x2d1203ec6670602 0x27e2b5856709ce 0xbb208ac6191b75)) (q (w 0x2a340c24285866e 0x8a44c2809d0932 0xc42b384e306b6 0xdec5d8825885db) (w 0xba416e8363112a 0x224c44b87bd0eee 0xbb4097812d023a 0x15141ad89850892)))))) (q (q (q (q (q (w 0xc42b58dc70452 0x127c445818485db 0x206471987d88603 0x50c42a437190ca) (w 0xdc427b84710956 0x2efc40b437189c6 0x257440a82f505ba 0x125c1bd83850c72)) (q (w 0xba40ad8b1306c6 0x4a400f8807130e 0x11541b8812d023a 0x371c2b582290892) (w 0xf4176856709c6 0x17a41ed42dd8062 0x111c174c397013a 0xb7601882dd0ad6))) (q (q (w 0xa16414812f0509 0x20a414282eb0535 0x340a142c229130a 0x19844f8429b88b6) (w 0x200c76888da85db 0x1a4c1988d9f06b6 0xa1401882dd0a66 0xb7429985270062)) (q (w 0xa1625082dd1aae 0xb7631d840909ed 0x12bc21284e71785 0xdc62b585671b8e) (w 0xdc4703845109dd 0x1bbc37686ff00fe 0x15b21b8c02501ea 0x31042c342dd85ba)))) (q (q (q (w 0xf521c5c20d0b6e 0x2ed2228c5e9072e 0x379a17bc63305ee 0x1f8c4cb81b304f2) (w 0xbdc3ae85bd0b0e 0x161432882e305ca 0x1641d284510fea 0x132425584a90286)) (q (w 0xd6c6e784710996 0x367c22487bf0136 0xc4114803d0d26 0x8c3fb87f90fce) (w 0x111c6e3828505ea 0x376a0d9c5670ad6 0x20045e98e290c32 0x8c3fb8dc70366))) (q (q (w 0x6ce14287f905ea 0x2c4a153c5e9054d 0x296c60784691b62 0x1a4c3f380310b16) (w 0x3542273c2850cea 0x139c0f7821d132e 0xcac3f382331b16 0xa14175803107fe)) (q (w 0xa9c06b87f489cf 0xcac50a87bf0136 0x8740a1819e81af 0x200406b87f70b1e) (w 0x6cc3f5832b09ce 0x16ea06bc2850062 0x35a0d9c64b0946 0x379206bc28513ae))))) (q (q (q (q (w 0x5c423984a3820a 0x12bc1d484ab02da 0x24641d38dce89cf 0x373a277ce9f1362) (w 0x373a2a2ce9f1362 0x192c238835b1776 0xe1e1c384a88abb 0x9e42d3c2c51bcd)) (q (w 0xe2c1b1899706f6 0x194417282f70b7a 0x16141ad8dcf0992 0x1f0c04d84511066) (w 0x11242238229104a 0xc401e84a5074a 0x5340a186931b3e 0x371c1c380d70296))) (q (q (w 0x159c6cf84e70892 0xc411480d70ad6 0x52c41b8693007a 0xc41148d9f09ce) (w 0x45a172c69301ae 0x94028837108e6 0x5c40b684ab095e 0x8a444b879905ef)) (q (w 0x35c01882e5007a 0x1a840f3891c85cb 0x1324544883e86e3 0x1574485835b1b9e) (w 0x15ac6e3803d09de 0xe1e06b8e310ace 0xb941c38965113d 0x151441a42e581ae)))) (q (q (q (w 0x15ac6e3803d0892 0x225447780d70ace 0xb96142802305ca 0x389c013880d15c1) (w 0xe1e0b68173094e 0xfa427b87350202 0xe2e294852f1c0e 0x14bc2b682dd1676)) (q (w 0x1cec1c342dd8a52 0x41407b8aca870f 0x2d1416e4387870e 0xb760d983870a52) (w 0xe5c0f9860d0b61 0x20944198a370bd2 0x10142048bbf0d26 0x14cc293856d0716))) (q (q (w 0x35c17282dd0c2e 0xe1e01e80310452 0xe1c22787771d4d 0x8a401e82dd0c3a) (w 0xb94294852f0062 0x128c0b642dd81ae 0x129c1d482e702e2 0x17d40d985bb0216)) (q (w 0x1a4c6cf82dd0be6 0x35c17280310452 0x14cc41482e50a86 0xb94299883505ca) (w 0x251a085c2850046 0xbdc0a1832b0f16 0x42c17a8229007a 0x1c7a0d9c0d70062)))))))) (q (q (q (q (q (q (q (w 0x66c33a832b05d6 0x42c01881b310ca 0x7bc5738b568337 0x19f41958a251832) (w 0xbdc27181430ac2 0xf40cd8e310ace 0xbd406b80310452 0xe144cc419b8216)) (q (w 0x18045da859703b2 0x27420d9c5850d56 0x288445842858bd2 0x289460c80f303de) (w 0x42c19582eb1b06 0x66c6ab80d70062 0xa42ce40318942 0x8e41eb40d7804e))) (q (q (w 0x3b9c04e8d11072e 0x2d62085cc4d03a2 0x10cc1e1801905da 0x27417485c907ae) (w 0x4c1c0419b872e 0x42c0fb80228473 0x396437a410b989a 0x197472542dd960a)) (q (w 0x16145b481b303b2 0xb9650888308367 0x22aa176c0f70e19 0x14246d782f7825e) (w 0xe2e143885c870f 0x3a52228ce270ed1 0x4b465944a39ce2 0x100c5ff838a894b)))) (q (q (q (w 0xb446dd8af519fa 0x24f447b44c98c32 0x289c41a44e78a12 0x209a2a1c7f709df) (w 0x21ec4db888910c2 0x2bcc22b45458062 0x1ddc3a588e70f06 0x18f432086050c06)) (q (w 0x23540f087368abb 0x16de69688908b3b 0x1b9434985450b3a 0x1676036867d0062) (w 0x145c409835b0b6d 0xc43f9859d0b73 0x15047698c3e8b3b 0xd7e30c835f0c82))) (q (q (w 0x33bc0a98dab1121 0x224231cc3970062 0x16e431c46a186b6 0x167601887f30b3a) (w 0x2ef22dcc9610e1d 0x2efc73f816d08a2 0x6cc35580f30c02 0xb445ec803d0b72)) (q (w 0x167446a86e50d26 0x1b433e80310a8a 0xfe416e874488a3 0x204c1bd835706ba) (w 0xb445ec84510a2e 0x236446a85851cde 0xb762a2859d0062 0xa0c3c18e77046d))))) (q (q (q (q (w 0x100c5ff885d0e96 0x18646dd8af50c82 0x20c41768e048507 0xbb6168803111b2) (w 0x1cac0f68b671089 0x114630e82590e82 0xd7435586010c7a 0x163446c8b5106ae)) (q (w 0xcf22dcc69305a2 0x39fc6f7806f088e 0x11e423b8381046e 0x8042d186010c16) (w 0x2fd43558da503b2 0x22442dc8813026a 0xb44372869305da 0xc403688570cfa))) (q (q (w 0x3fc3d242ed872e 0x100c42e860908e2 0xb441ae8cfd0c7a 0x2d441ab835d08a2) (w 0x2964409842306b6 0xb742c682ed0a2e 0x151401888d90b3a 0xe945d08cbe81ff)) (q (w 0x47454e8b950f7a 0xf470682f70e3a 0x33f216ec8ab0a12 0x200430c842d19aa) (w 0x3cc74b893d05ba 0xb7628488ab05a2 0x224c47688cd1029 0x1fd417b89b70252)))) (q (q (q (w 0x142445582d105ba 0x151407f867d0bda 0x11645d083c285bb 0x1bc2e483db07ae) (w 0x7844f98237070a 0x181430184a285db 0x2bd45ca8ae91b76 0xb4444f8aa705ef)) (q (w 0x186417b433d8ea2 0xbb419e8d2d1002 0x3fc36e84a10ea2 0xbe217bc54505a2) (w 0x4a40dc81531116 0x216c168835f102a 0xecc5eb42f99c1a 0x11dc5d08391197e))) (q (q (w 0x4bc499885918b2 0x23b470682f91126 0x1b7417b885b0fea 0x3fc284854505ba) (w 0x190216ec67d0bda 0xbde30c842d19aa 0x1861ed806107a1 0xb4449e82f7107d)) (q (w 0x142445580f31c0a 0xd741fc8dd285f3 0x5b41bd814706ae 0x6cc07981351042) (w 0x36ec2ae41b38b0a 0xbb419e81b30c32 0x12847378dcd17b2 0x1b743a885090062)))))) (q (q (q (q (q (w 0x19f42f682dd05f2 0x6ce2a282d101fe 0x1b740d984c911d9 0x3fc2a282dd05f2) (w 0x6cc28487708367 0xd6c15f42dd81fe 0x258457a42bf9002 0x200215fc2d1057e)) (q (w 0x182c35542ed8e3a 0xf4c1d9801905f3 0x33bc3de80891742 0x19741cb85c91c1a) (w 0xcf62848c9308f2 0xf415f84c905d9 0x324c32e8ced0b1a 0xa0c41f42bf8a12))) (q (q (w 0xafc702875105a2 0x33b407982dd0dba 0x3fc28481b30b1a 0x44207fc0310a8a) (w 0xe445d08cbf0766 0x2c1c62c886708ee 0x4bc44a41b390be 0x6cc094881706b6)) (q (w 0x19f42f684e70a86 0x6ce01880ff11ae 0xe5c19e81531d1d 0x38443fb42838a12) (w 0x6cc67680f30506 0xc407f88d70a12 0x22443c48daa81ff 0x6ce018869304ae)))) (q (q (q (w 0x6cc47088611061 0x6ce01880ff0fe6 0x70c234845b1611 0x50c28b8a590936) (w 0x24dc0c28e0d0732 0xcc4018853d0f76 0x337c6d54283813a 0xa0c006815b1626)) (q (w 0x95c33a889114b6 0x6cc37286930662 0x1fcc42b858b0cfa 0x1f7a0d9c0ff0062) (w 0x1ee212bc1bd15e6 0x273c3d94283826e 0x208401581b918f6 0x270a15fc33106b6))) (q (q (w 0xafc198889f05da 0x6cc07f803d136e 0xafe0d985091b5e 0x20ac41482a91a29) (w 0x2094180811d025e 0x2184198809d1c1a 0x1f8a16ec5090062 0xb3457a42ed90c2)) (q (w 0x36ec1d48de712ae 0x18645ca8dcd15d2 0xbb21afc36b06ce 0x6cc07f82bf05ba) (w 0x12bc07b8e128367 0x52c7028a1106e2 0x24c41d48dd4857f 0x11cc63042dd95d2))))) (q (q (q (q (w 0xafe15f8830885b 0x862228c8d90b0a 0xb7210cc2e701ee 0x84c39c821906e2) (w 0xfe457489310752 0x149c22842198b0a 0x19d410c86170db2 0x8661b188e10d26)) (q (w 0x296c190821b0f75 0x19d419582eb07fe 0x8a41b182191122 0x86601888e10d26) (w 0x23642c28229057d 0xb766f282e4857f 0x19441a384d10df9 0xb9c07b80e106b2))) (q (q (w 0xafc16e8473028e 0x2bcc46c85850452 0xb92070c58506e2 0x3841d48b01009e) (w 0x1874671863c81c3 0xd6c40980e1058a 0x38601888e10d26 0x8640708e0b1121)) (q (w 0x35dc24e40e18062 0x2efc13183850efa 0x306c4ab81e505f6 0x38144d8836501e6) (w 0x26dc480883f0b0a 0x16141fc85091b9a 0x6cc07f858b01c2 0x3cc6218c1a8433)))) (q (q (q (w 0x20fc70289b106ca 0x227c6e6832b05d6 0x16141fc8219136e 0x6cc07f858b01c2) (w 0xd5417e8c1a8433 0x38144d8837b1762 0x26dc41f8dcd0b0a 0x6cc07f858b01c2)) (q (w 0x6ec73e42198432 0x227c4ec8d8284c7 0x3fc0708219136e 0x23b2070c1b30b16) (w 0xc407088d5136e 0x8a441b835e81c3 0x2ec46fd4219944e 0x2fa41d485f70aba))) (q (q (w 0x2e5448f8dbb15d2 0xc410c86191b9a 0xea454342198452 0x86441942bf829a) (w 0x3fc0d980e1144e 0x66e2f4819a81c3 0x38401884a10fe6 0x6e401f41b381fe)) (q (w 0x21c4198835b1042 0x142407f89b71002 0x12840cd403f8366 0x2bd20cdc0ff01c2) (w 0x1ccc166874b0c0e 0xbb210cc2131bce 0xa1201fc03f0336 0xb760fb8c930cc2))))))) (q (q (q (q (q (q (w 0x6cc284819b0fd6 0xfe07080ff007e 0x127462b846914e5 0x284407980f7020a) (w 0x20c40cdc14b1c0a 0x204c28b88d9072e 0x6ce018822906b6 0xc40d982331121)) (q (w 0x3fc01f89b70367 0x66c41f42e581c2 0x14241728901072e 0x8a401f80e10366) (w 0xde45b6419b81fe 0xd641aa86f30f3e 0x8642de8645123e 0x2262172c61906aa))) (q (q (w 0xbb612a82c50de2 0x111c1cb85e907a1 0xe9c17682e5174a 0x8a42c68a87074a) (w 0xbee30c8dbb057e 0x129c1768bc705c9 0xb9630c8dbb074e 0x247c2a0836b0431)) (q (w 0x16ec32285f51da6 0xbec1aa82e50b82 0x66c30c82bf1b76 0x3fc070858d0452) (w 0xb74414419b807e 0x142467680f31c0a 0x3fc070819b0366 0x139c46b403f807e)))) (q (q (q (w 0x1eda070c03f0062 0xac0dc8c7b139e 0x1fdc1ad8331102e 0xfc07f803111ae) (w 0x24cc19b8cda8057 0x3fc0158895025e 0xfc46b87f70a12 0x13bc070402b8062)) (q (w 0x2e1a015c02b007e 0x23646f6403f9cba 0x1fcc2db883111aa 0xc443d802b0b66) (w 0xca413c8a0a81c3 0x764118820d1a7e 0x1d4079836316d2 0x12845088e0506f6))) (q (q (w 0x102c41882eb02ce 0x19c416880e102ce 0x236401585b311c2 0xfd2070c03110f6) (w 0xac01880e10d5e 0x38607080311a56 0x1eea07fc0310d41 0x4a42178abd1c1a)) (q (w 0x38407f88130a2e 0x3fe01580230062 0xbac18285751aa1 0xac470832b043a) (w 0x3fc070803110ae 0x38607f80311a56 0xac01883f5136e 0x195c2f18da681ff))))) (q (q (q (q (w 0x34b407f419b8cc2 0x1aac594830a8367 0x200436e83868433 0x1aaa15fc7e91a7a) (w 0xe4410c42dd882e 0x2c1c62c865d0cca 0x14246f442e58a12 0xbb607080f31c0a)) (q (w 0x51c37a82591005 0xaf40b9816d00f2 0x3cc2fd8e05026a 0x381417688270ea2) (w 0x3fc15f82e501e6 0x5b20d9c0e10366 0x21020e3c0f3038e 0xe6443387b9066e))) (q (q (w 0x2c1c62c84790336 0x26e4181824c84b3 0x265422c89b71a9a 0xee410f808b07b2) (w 0x4bc09181370f72 0x212a12cc5e304b2 0xe4443381d31cea 0x195c32e86610336)) (q (w 0x71c2f18b0718b2 0xac07f81b304b2 0x1a8c03640e181c2 0x8c71c80b5816a) (w 0x42c2c483970b52 0x3fe070802b0bb6 0xe5c2d4833d0169 0xac2ed810b0b12)))) (q (q (q (w 0x2d607f82f501c2 0x2b1c6f783b91d39 0x195c23c84770702 0x6cc33c807c8367) (w 0x1a8c34f8b1f0fa6 0xc4036887b0fe6 0x27c408581d903a2 0x16242ed83970b52)) (q (w 0xac62680ff0402 0xf42018c0b501c2 0x48c1c08ba10772 0x14242928c930b92) (w 0x183407f82010062 0x176c0e885a90216 0x3842c48c4d072e 0x26a44ce402b8056))) (q (q (w 0x32ec20b82188063 0x2ddc24f865d0cca 0x184a036c517026a 0x10ec317407d97c6) (w 0x2ee426082b30b9a 0x19d436986d50cba 0x3860af894e816b 0x265207fc555096d)) (q (w 0x1b4a085cadd0d9a 0x155434481b3862a 0x73c44041c78cf6 0x232c47788e50ea2) (w 0x111c1da8244839f 0x2f9c1c288ef174a 0x73c46587511102 0x37743628cc6839f)))))) (q (q (q (q (q (w 0x24c2f742199702 0x1cec3a88212848b 0x16f402d83ab0eea 0x17cc12e83e50b76) (w 0x12da0e7c1cf0bea 0x149c35e421388ea 0x96618f8b1106c6 0x173a12ec36d0d79)) (q (w 0x129424b42bf8bbe 0x57c19442e5893e 0xbee299882c85db 0x218a182c65513c9) (w 0x75c333433d8dba 0x1ac194434783aa 0x223401e888e86bf 0xac01e87aa870f))) (q (q (w 0x102e1d784b687cb 0x162a217c5531635 0x154c20544518b86 0x37cc61783808817) (w 0x11641d7840b0d3a 0x3122239c5530cf6 0xf442744a38aa6 0x19ec6c044a590a6)) (q (w 0x2fe401e8d46894f 0x12dc33085d68993 0x19cc5d744d18cee 0xfec1be8e4e89cf) (w 0x2fbc6a38019003a 0x154c66044ef88c6 0x3fe33980fe8a4b 0x157a29ec653169d)))) (q (q (q (w 0x136625c84bd09b2 0x292c53884d51721 0x18a41dd8d548a83 0x58c0b0837c8a87) (w 0x5c4012816c8a8b 0x2f622080bc804b 0x157633985551205 0x5b40b9804d176d)) (q (w 0x1a4c3724575988e 0x1f2a2cec6ad0d56 0x2e4c25d45b78132 0x16e6329865d0d16) (w 0x122c02680291649 0x123e0b68173091e 0x170e02780510b7d 0x3c22e6cbcf02e2))) (q (q (w 0x3c623e82f302c2 0x17be32c8665096d 0x17d61bf8381096d 0x17de3a387a50c11) (w 0x16b22fdc44f1699 0x1c8446046078bb2 0x4344074639866a 0x18e453088c2821b)) (q (w 0x18e641680c310ee 0x12be5438b5b095d 0x22d20b2c0e302c9 0x174a32ac03d0056) (w 0xed432cc1d303ae 0x1c42344c8530cee 0xe1a345c55b0ab2 0x129234fc88f0056))))) (q (q (q (q (w 0x1d02252cc8909be 0x3acc13d83ab0ede 0x8c2350cbb515ea 0x9fe0ee8bb504fe) (w 0x1a8e0eb81d3159d 0x9b4337833506ed 0xdde43486af04e6 0x1b1e33486db114d)) (q (w 0x21b4378c3350e41 0x5c43483770f66 0xdde3f3801b0022 0xd1a37ec3311565) (w 0x139a380c69308ea 0xdb441547098aaa 0x1c7629c88248e1f 0x1a8a38fc36d1049))) (q (q (w 0xcb469446a3876a 0x1cde1f2886c8e4b 0xddc00b80110036 0x1c06339870086ef) (w 0xe4c39cc60b0b5d 0x1e6a3a4c1d703a2 0x19ec17686fd14c6 0x443da81d503a6)) (q (w 0x339a37ec0170036 0x3f411f474f8a1e 0x1f9c1bb86fc847f 0x1bf6237848a86ef) (w 0x1a8e351843f1701 0xdbc14f868d12ad 0x15bc2cb86b718da 0x125c3ce83850b0a)))) (q (q (q (w 0x20ac2b384e3191e 0x186421184750a4e 0x4400d86a30f6e 0x19ec25b4597802e) (w 0x21c423a83af0b2e 0x441f287b50e02 0x2d5a2cbc0170036 0x165c1fd85010d2a)) (q (w 0x1ed42b08cdd0e02 0x6c00888ad07ca 0x19ec1a34597802e 0xf943da847b0d2a) (w 0x1a8e00b801b0022 0x21943508bbb12ad 0x31b41fc868f0d1a 0x1adc32285bb00b6))) (q (q (w 0x3952347c56f0c32 0x1dbc3ba877b147a 0x1d241fd84230756 0x16ec02d868f10b6) (w 0x15bc32286470d1a 0x5c1f288650d6e 0x18641bb80110036 0x15be438871d0d46)) (q (w 0x1dd43a58a3d0999 0x16c21583ab0eda 0x219449885fb15d2 0xc2c423464786ee) (w 0x7440ea80f30212 0x158c2758d9c8d1f 0x108c347848b099a 0xd1c234847b07f6))))))))) (q (q (q (q (q (q (q (q (w 0x1ed4323885b0e92 0xddc00b801b0022 0x108c50389ea8c8f 0x122c24683fb09d6) (w 0x1d241a3846908f6 0x19cc1bb88650b1a 0x6c00883e50f6a 0xfee2b78693002e)) (q (w 0x1a862de8c3b0b75 0x161442d868f07f5 0x21943bd876f0d42 0xddc2b58449164e) (w 0x15bc33986930c8e 0x6c00b83e50f6a 0x191c2b384e50022 0x1ed42b786930ce6))) (q (q (w 0x5c00d801107ca 0x1fc2c684b487f7 0x367c246802913d6 0x1a4c339834708d2) (w 0x5cc0b6804d09ca 0x1a3c2478a930e0a 0x1ed41bb856f164e 0x5c00d801107ca)) (q (w 0xd1e1fd861b10ca 0x186c3bb861d1d4d 0x13941a387bd10ca 0xfec30d868f091e) (w 0x444328377164e 0x5ca1a3c0170036 0x12d43de8a2b1c3a 0x178c3cd88650d1e)))) (q (q (q (w 0xf9434485db0f3a 0x4400d834710be 0x165c4278377002e 0x5c00d8011115a) (w 0xfee3b4838c868f 0x2d921a3c34710d9 0x1ed22b7c1e71502 0x2744427803d146a)) (q (w 0x191e4e983468b2f 0x1a262ef80230d11 0x5c008801b0b2d 0x165e2f281d703a2) (w 0xb54126809b0f8d 0x5c008801b0576 0x210c2f581d303a2 0x1a22351c34705a2))) (q (q (w 0xd1c2ef866b0c8e 0x1a8c1bd464782ce 0x1b1c38f88708d13 0x21b4323868906c6) (w 0xd1e1bb834704da 0x29c2323c50b093d 0x1f432f46898aaa 0x165c03ec509192a)) (q (w 0x215c43686e104ce 0x1444403465f868e 0x2124300835b0d5a 0x1a3c1a388570dc2) (w 0x21b432f884f06ee 0x4400d879d0f7a 0xccc421465f802e 0xd1c42b84a50cbe))))) (q (q (q (q (w 0x215c370859710da 0x1b844b6886d068e 0x12961a3885710da 0x142438082f710e1) (w 0x7440ea830b0276 0xf943da834710ae 0x1294456837702ce 0xbde00b801b0022)) (q (w 0xb4442181d11b15 0xeec2e942f785ee 0x1f454e8d0f073a 0x19dc185813b1c9e) (w 0xddc0b382f710be 0x74c0e881d504ce 0x1ed41a3885703ae 0x4425288ad07ca))) (q (q (w 0x1ed203ec0170036 0x129445683e5191e 0x142400b801b0022 0x16e20ebc34710ae) (w 0x33443558a210e3e 0x4ec2848e4f03ae 0x754133830b01e6 0x21c41f287b503a2)) (q (w 0x129445681670dba 0xd1c42b807d06ee 0x1f6008801b002e 0x21b20ebc67b0815) (w 0x398c1bd407d80fa 0x19ec3cd82d102da 0x75418580f31b16 0x6c00881d303a2)))) (q (q (q (w 0xc2a133c377002e 0x75400387ab026a 0x22b4133885303a2 0x5c008801b094a) (w 0x1cdc456407d80fa 0x5c00d8011094a 0x21b4441880683ab 0x4403e87bd06b6)) (q (w 0xd1c42b80170036 0xbde027816e84cf 0x26c0dd8cab142d 0x1f1c421851108ca) (w 0x2bcc15d82d1100e 0x9b44ee836d06b6 0x7543da834710ae 0x1f43de826710e2))) (q (q (w 0x21b400b801b0022 0x19b425b4011904a 0x12dc6c783d2802f 0xe041bf84bc80fb) (w 0xdfc6c041d58022 0x17d2133c0110702 0xbac607426d8a4e 0xe041c187b1068f)) (q (w 0x126c3d5439d8022 0x50c0b680f30212 0x1ef4008838106fa 0x75633981d5073a) (w 0x1ee2133c67304cd 0x383a0eac26703aa 0x31b435e87b70c2e 0x1e6c008837f0706)))))) (q (q (q (q (q (w 0x9b2133c37b05a2 0x99a136c67b0022 0x7543d9826d0e1e 0x41c37a41d58cf6) (w 0xacc31840f981f2 0x1a82133c5d30b9e 0xe763bd826d8ede 0x1f2252c555002d)) (q (w 0x12f40a1817100de 0x165e2f289e480fb 0xfc40ea84c90f61 0x16e600883f707da) (w 0x1ec428b835b003d 0xe041be85b9092e 0x27344b645b98022 0x21d424b866f05d6))) (q (q (w 0xe0c3d883e50992 0x7545fc838106fa 0x441f683f107ee 0x16ba1f2c5b90f7a) (w 0xa2456b43f78c2a 0x17d619a89b48b73 0x197e1e88da913c9 0x1044101803707a9)) (q (w 0x1a3e4f285a90522 0xb7632d841505b9 0x25da351c12d0935 0x56c3da46c782b6) (w 0x3dc376470182ae 0x16141fc8c368e1f 0x7a4394807e87f3 0xf92002c0050006)))) (q (q (q (w 0x2e8400e81e98026 0x16042a8871d88be 0x1c7e36f857b1ae6 0x1ca62ef83b11861) (w 0x1cde07b81e11bfd 0x259a3a4c03d1211 0xce6483889f0672 0x72c48385e51819)) (q (w 0x19bc51686870f66 0x227c19c8a1d12e2 0x82219cc8c3120e 0x8222d2c0450b4a) (w 0x145c4844687872e 0x326c343475794da 0x3b1c24f4687892e 0x38da2d2c5a50bca))) (q (q (w 0xe5c659475b808a 0x82434385a50ebb 0xbd43ab85a58eb6 0x1d7465b4687920e) (w 0x1d76020849a8eaf 0x1dc623a8763808a 0x241c19c8b0d0d0d 0x341425c43399186)) (q (w 0x150428989088d0f 0x19ec5fd87b301c6 0x323c2a0c47510e2 0x1df64618d990082) (w 0x1e2621d843f0971 0x4a3ccc1611751 0x34823cec5150a06 0x1d8c3cc47a58a4e))))) (q (q (q (q (w 0x3b0c47b476388ea 0x2b441c2894f0f33 0x76410484b51002 0x222447684750942) (w 0x1dc4461877d0ec6 0x11d43ae47719186 0x1ecc2a983bc8ebb 0x141c27d81231732)) (q (w 0x1d7410484970936 0x19ec25d43bd88ea 0x153c4a98b168f5b 0xef423a87ad0aa6) (w 0x1df43b1877111c2 0x2e043cc43bd9186 0x1e623b1c8ed09aa 0x26523b8c8ed03b2))) (q (q (w 0x10d421f83d90476 0x2c5c3b88b810bc6 0xe4424c87631722 0xe1423a81d910e2) (w 0x874716423b808a 0x39c105826504d2 0x12f41e087b3183e 0x11423a88710cee)) (q (w 0x23b40ec87990476 0x230c3be83bd070a 0x200452e823a8417 0x114105814318ea) (w 0x1161de877d1186 0x1d7424d8541092d 0x116461804508ea 0x2422105c4791869)))) (q (q (q (w 0x234c461823b8056 0x8da022c339008a 0x153c6854339859e 0x15062c48606877b) (w 0x2082303c3990d45 0x140c24c46a38252 0x1d8e1d08d868ebb 0x60a323c1290c8d)) (q (w 0x48c24c4771866a 0x39c1bf477d88f2 0x3741e147998082 0x2c5206ec00d0126) (w 0x31c40c484990072 0xe60dc850b0c8e 0xdea3d6c2fd0ae1 0x56425e47b78eca))) (q (q (w 0xfac1f985208f8f 0x2e441d780128fb3 0xfac21b87288fcf 0x1c4215fc2bf04ce) (w 0x1ca626a8435081e 0x6020d1c50f0345 0xae405f4807824a 0x206e16888728573)) (q (w 0x24c22d8c150a99 0x210616986428a9b 0x227436d85e51469 0x199c22884bc908b) (w 0x1a4c334830f062a 0x227436d8b2f146a 0x1c42187c84508ea 0x3244746855919ba))))))) (q (q (q (q (q (q (w 0x227436d8669061e 0x22446348828861f 0xc3c44784e30a12 0x227436d8939113a) (w 0x177c3c48cd8861f 0x35ec5978175062a 0xc3c1c386db0d26 0x5043454451913a)) (q (w 0xc3c1c38451108b 0x21146484451913a 0x2274187838708a2 0x29845868872861f) (w 0xe72187c30f113e 0x1d021c3cb271776 0xc3c414426d84da 0x2bd413d8bb4861f))) (q (q (w 0xf043f2427b8c0a 0x11466da8380873b 0xe941da8b951129 0x1a0463184b6908b) (w 0x212e33486d30cba 0x12ec26dc4db0ccd 0x24aa073c0e301ce 0x110c15c484f8d16)) (q (w 0x62c1b281ae8573 0x149c29b89ad12d2 0x11ec2828b270ad6 0x119438888910986) (w 0x33c223845b08c2 0x5b476480a3113a 0x225c6f281490096 0x26c16282cd0576)))) (q (q (q (w 0xb4443982d50f96 0x8444687eb16f2 0x15ac29b83e88317 0x1c4444884c3164e) (w 0x111c22d846108ca 0x52405186f9019e 0x62c0b981711d92 0x225c00680210572)) (q (w 0xb543e5809b0576 0x20a45bc82d110e6 0x30220c5c88d0fd6 0x20a215cc89109c6) (w 0x117444f87cb1c2e 0x10dc34f872909ce 0x19ec62e44438572 0x110c51f82b889cf))) (q (q (w 0x248c48d42b9913a 0xae4187889a8887 0x10dc21984428e53 0x84e33682128887) (w 0x32dc1cb86610b2d 0x215630c8e148b2f 0x225c3f58ec9091d 0x97629c825c90b3)) (q (w 0x216e30b84f5154d 0x33741cb87e707a1 0x12e40378a1290bf 0x1a7c72f87eb07b2) (w 0x122a432c30f1136 0x192c2b184890f26 0x1e4e59383871b3a 0x199a438ccf907c9))))) (q (q (q (q (w 0x1c4423d83530636 0x176c2e9862913e2 0x19cc1da84f50b12 0x1a4c187889b0d3e) (w 0x202c2768858919b 0x236e5a9882890b3 0x182c306868b146d 0x216c44f8693108e)) (q (w 0xc3c44d869f0c2e 0x1a4c69b856c91cb 0x16743d286d89207 0x240c31b837b06c6) (w 0x2244349867311ca 0x185c42d889f0e12 0x18de187889b0d3e 0xf1242dc7e70971))) (q (q (w 0x1a7c23a8c8f16aa 0x1e4a472c30f1136 0x202c522856d0892 0x128444b84c30a0a) (w 0x223431b858d0d3e 0x226c466889511ca 0x1e4a481c4e3061e 0x29142b6844911b6)) (q (w 0x240c3888e691016 0x1634250889709c6 0x367c3e5888d0c6e 0x233444a88e50d26) (w 0xc3c44d869f16aa 0x236e34982f88f27 0x16ec2c183190ccd 0x213c36c84b7074a)))) (q (q (q (w 0x18dc3c988db0d16 0x2254349869f0ce6 0xc66187889b119a 0x21941b185e91ac5) (w 0x1c443f386d908b6 0x1f2c33988470d16 0xc6423d86931b3e 0x242e187889b0d3e)) (q (w 0xb450c80fb125d 0x122416882370462 0x138c43981d90dd6 0x236c4a485af1016) (w 0x242c30583931cd2 0x223418c84690cc2 0x23943498d9f0f96 0xab42db80ce8633))) (q (q (w 0x39a420e862f1d92 0x1f2c472888d07d6 0x226c15c88cd1ade 0x23c22842ad861e) (w 0xab434587e707a6 0x11f42458489070a 0xae4481879308d2 0x223434f884709c6)) (q (w 0x23943498d9f0f96 0xab618c830f1136 0x23c6da8df307c9 0x1a4c6cf87cb0d3e) (w 0xe2a15cc30f1136 0x33f431e844f0892 0x17a4261887305a2 0x211c1e983db0fce)))))) (q (q (q (q (q (w 0x1a2c15c86370b1a 0xae6187889b0d3e 0x223424483851812 0xe942dd438b91ca) (w 0x1146234864b096e 0x139c223818b0c81 0x64c3de839b0572 0x211c1db87e708f6)) (q (w 0x202c15683190d26 0x1a2c228838b09da 0x18dc33988cd112a 0x2234187889b0d3e) (w 0x16842ce431991ca 0x1c4422d82b910ca 0x1a7c3458319188a 0x1a4c6cf87cb0ac2))) (q (q (w 0xbe4156830f1136 0x3b22156c693055a 0x138c2458af312e6 0x10bc22884a318a2) (w 0x15541b18a9b056e 0x2244384855d0dba 0x19cc31b8847055a 0x2254472888d0d3e)) (q (w 0xab6187889b119a 0x16242ed82b30ba5 0x18b43188677076a 0xbe604483d28573) (w 0x22443728a1b1d21 0xc3c156889f0c6e 0x225452b88548633 0x2e1a1c5c3a5076a)))) (q (q (q (w 0x2fa416682c50206 0xdb44ee842f82da 0x50c6b588290fd6 0x1cfc293838b0972) (w 0x227c18c8d61111a 0x1a7c44b8637055a 0x2232156c30f1136 0x11d41b689dd085e)) (q (w 0x57c25b88290fd6 0x12e40a188970cf6 0x149c187889b0d3e 0xab4449869f108a) (w 0xc6639f830f1136 0xb44439821d09a1 0xed430b882913ba 0x226c34f8319154e))) (q (q (w 0x206a1c5c527061e 0x20a465689dd0bc6 0x19dc30b84bd0cc2 0x1a7c18c8aa7076a) (w 0x91a217c30f1136 0xc401082cd05a2 0x20a41f2836d13ba 0x2f24217816102c6)) (q (w 0x225c18c86210716 0x226c15688930d3e 0xf146e24247861e 0x62c3148bd50082) (w 0x22941f08995049a 0x227c0b08163043a 0x1a7c1da85b3048e 0x178c15d830f1136))))) (q (q (q (q (w 0x1f2c16888730136 0x2d8c5c3418b85aa 0xd8c1b283690db2 0x22340b6810306f6) (w 0xab444988971702 0xc3c44d869f0ce6 0xc66123889f0d26 0x224403e83950a89)) (q (w 0xc642aa868b0966 0x211c3f5818b1052 0x50c123889f0ce6 0xc3c44d869f076a) (w 0xc3c44d869f02be 0x226c0af869e80fb 0x180c1c6418b861e 0x1bfc5da859b0ec2))) (q (q (w 0x379403f800516f2 0x16140b880250b9a 0x225444981431052 0xab40c587eb00fa) (w 0x1616882d5059a 0x39743a28b05170d 0xfe40b685cd0686 0x62c3f5800506f6)) (q (w 0x50c03e88950b0a 0x161568893112e 0x22344398ba31051 0x189c5ed85e30f52) (w 0x185c2148895195a 0x18f432185830b0a 0x1f612a86051cba 0x66404f88bd10b1)))) (q (q (q (w 0x2c9c44b8747170e 0x62c1b488288317 0xd0c0b38bdb111a 0xd8c2ae889100fa) (w 0x91c44f800506f6 0x226c34f82ad1126 0x149c5384255861e 0x2e1c0c5809f111a)) (q (w 0x95444a83f90e8e 0xd0c2ae889100fa 0x224c44b837b06c6 0x59c002869f0ce6) (w 0x226c1568247113e 0x3374427407d861e 0xc3c44d869f08ea 0x91c427889e8317))) (q (q (w 0x14187889b0d3e 0xe2431a8bbe84ab 0x19442368b25070e 0x6645c38349068a) (w 0x16145dd85cd10b2 0x224c34f84a1112e 0x59c002818b111a 0x226c1568247113e)) (q (w 0x1f416282cd061e 0x2f8c3628cac8633 0x178c48b84c105ba 0xcf216ec673076a) (w 0xc64448833d8aaa 0x118416e8895068b 0x1a7c12a83eb07fa 0x226c123889f000a)))))))) (q (q (q (q (q (q (w 0xb44439809b061e 0x95603e82d50f96 0x226c34f85b30689 0xfac123889f061e) (w 0xe541c042dd87fa 0x22541da819b122e 0x26c423846105ba 0xb543e582d110e6)) (q (w 0x1a7c12a847d00fa 0x150a0cdc30f1136 0x2c9c18c88950bc6 0x66c38884bf1122) (w 0x1a7c12a866108f6 0x227c002818b111a 0x21cc187889b048e 0x1a9203ec07d05a2))) (q (q (w 0x66e25883d3082e 0x12f444a83a51261 0x19cc1568893129e 0x91c44f80050d3e) (w 0x1aa212ac30f1136 0x24c63342dd8e52 0x1b1416e819a8633 0x1a4c187889b0d3e)) (q (w 0xed4498889485bb 0xc6416e84b9074a 0x95423e847b0e22 0x224c42386170f12) (w 0x227c002869f055a 0x956187889b048e 0x391c40584ed14c9 0x22544988d9f0f96)))) (q (q (q (w 0xe941da83b70632 0x1b6425c847d06c6 0xab444988470976 0x223434f86930ce6) (w 0x91c44f80050316 0x1fac12a830f1136 0x10542ce425580fa 0x1a2c2b083d3082e)) (q (w 0x9542588247113e 0x226c34f847d0632 0x211c03e87eb061e 0x1ca4208859c855b) (w 0x9543458561055a 0x227c187889b0d3e 0x16dc72342ad848e 0x291422a880b0f96))) (q (q (w 0xab425e83b70ad6 0x19cc42382550a4e 0x227c002818b111a 0x1a7c03e87eb048e) (w 0x1aa203ec30f1136 0x224436e84bf147e 0xc3c44d869f00fa 0x14123889f0d26)) (q (w 0x1f61f58d30800b 0x62e1ca80ab0841 0xc92123c3c11961 0x95633d82f302c2) (w 0x269a156c3971321 0x1444e42dd8252 0x5b40a18d32800b 0x125c07284e0868b))))) (q (q (q (q (w 0xd2634c8cd681cb 0x2f6a1c3c2b70c61 0x68a1c5c3990a8a 0x2820d1c1b9024a) (w 0x28606480c508a6 0x2f4a062c1050e1d 0x55c3d540c98a62 0x3a1c21043c582b6)) (q (w 0x1fc4080881087c3 0xa41c64421911e 0x4bc17a877e871b 0x5140a48c728853) (w 0x5140a486ee885f 0xda41b286f288a3 0x6ec2858bf088db 0x123432782fe8963))) (q (q (w 0x13e41ef84f28967 0x19e41dc8cbc89c3 0x127420d861489e7 0x11e409185a903fa) (w 0x3adc3d88397189a 0x32b224ec58909e6 0xb444d188d1166a 0xc2c11980f3110e)) (q (w 0x16b42d583850c02 0x2304175858903fa 0x174224ec5db093a 0xc1c1898997070e) (w 0x13e6175867901de 0xbac18383170df5 0x2a8c15b83288b43 0x13e22dbc6790446)))) (q (q (q (w 0x6c2c488a30876 0x11f423c865d04d2 0xc4c18344f981d2 0x1624077462d85d6) (w 0x18d623e84790cba 0x18d431684f90ba1 0x13e62c4867901d2 0x13e4333869b0015)) (q (w 0x6c33c858905d6 0x23ea316c26904de 0x16840718aeb0606 0xd3c34b834d0c5a) (w 0x19e413484f90cce 0x12721a6c2eb0b12 0x162411182771b2e 0xe1a1a7c34d0036))) (q (q (w 0x3a419486670d96 0x228c21d82eb01c6 0x19e42c4834f0ba2 0x13e60fe830a893b) (w 0x16864f886950039 0x33144608d5311a1 0x3b433385a109ae 0x31e42db814302c2)) (q (w 0x10ec24e84f904ee 0xd3c45185d1074a 0x19e400a801b069a 0x18c21a6c2eb0b12) (w 0x174403483bf0b6e 0xbac33c82251146 0xf43da434f8b12 0x3adc1a6834f0f56)))))) (w 0x34f8b12 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1474612),(3,8120885333),(4,15906668685),(5,76775866388575340004229286),(8,163),(9,119860593524869),(11,1121518367436062918),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,1139537711398584407),(18,1677901829),(21,139102516093015),(24,38387305937423346293833759),(25,8117288054694513655941),(28,68009936495049693761577108),(30,16979255381),(31,32040260903475215268691996),(34,139649050722388),(42,572017632728301606),(43,138553096519884),(48,127557309071495),(49,13825794191),(54,1139536064345972893),(62,139653010940109),(79,1837526928593764381),(80,663550369790238791518822400004),(87,117661972979867),(89,138553566380241),(90,9445881505704490549398),(91,1116958684795887703),(94,122607224619151),(97,16711491737),(98,1769943792292634630),(99,30226281806164425760096260),(100,69825498636367),(107,59380405968901),(108,124807321944214),(110,567041223198826934165619024005),(112,127008023134361),(114,41542878107970445532528149560772698246),(115,74357276821027540949966995),(119,75566387139607554990522555),(120,118207835963539),(124,1824004580007124998),(127,1148541614467727558),(133,631419546256445733528854118550),(134,7822108619918447116316),(136,1035947774888738918),(137,85770430128156),(138,69825901322327),(139,25389360799403214108672004),(158,954862087519273109),(160,140204713124045),(168,85772107948056),(169,990909029164490905),(178,963853893275656326),(186,140204713124072),(197,8707854109071897763973),(198,1319609671501783044),(200,981899629007347752),(201,9224371956933029240979),(205,5192923331760797973110725486944392),(206,1315106069458231300),(207,69822255232231323395088406),(209,1013422626637553797),(217,77380661420849020725043351),(226,5903647236803349586053),(227,633902378359608694078680260759),(228,16913375373),(229,136901949825159),(230,1121518367436087446),(231,876630),(234,118207298977924),(235,123709488251087),(237,38387305874350410112901140),(241,55529900974121),(244,981897982155833478),(245,88255274419400942389723140),(246,10773348927599370608644),(257,810742502202318980),(258,1026919682631073957),(259,1026915284316102788),(260,1026919682362613892),(261,117111143178387),(265,1121518367436087494),(266,88859811093664354722414601),(268,1148554809681043669),(275,1035923583082487942),(277,572016533216993321),(281,15369412777),(284,65894242622850079749456006),(285,1144031411797172311),(286,8264843990133075779605),(287,1787975784867209222),(288,56630217932847),(289,815249400431542409),(290,959367885968556165),(291,1040449725516660871),(298,118209849376915),(299,9371959387881565306942),(300,7932928705296075841646),(301,828744803331924062),(302,69826371133471),(303,139650795970704),(304,8560329672983143260247),(305,1013431976714281105),(307,76775866388575340004491462),(309,76473081297118850762317849),(310,2231327530823468051520077376634924),(312,67627347927078),(314,9445872502353861918882),(315,102266259734690),(317,69825901404205),(319,463926289976598566),(321,64381978300462753186365464),(322,1031448573777354916),(333,1044962121035686024),(336,1143983580423331863),(337,5369094183),(339,9335083926778918805640),(340,725163659089059870),(342,1031445275242373267),(344,1148554809681158351),(348,1144045712361316558),(350,8523210793),(351,5152348607824586643066270483382470),(353,3154370577),(355,1031448572636012581),(356,9335079443514820132892),(357,609136323133165828765366542398),(363,837766848812695697),(366,8301994186211859808392),(367,11879645328),(368,55531042119757),(370,574473397349116151990498689177),(372,1031441426616230041),(374,9076766462650535428249),(379,175654130839355399),(380,936857587298803847),(381,954816453692547156),(384,544757999374593286346489528452),(386,9298271529816292950212),(391,16711581748),(392,9187550532977523703905),(396,950348592085876873),(399,104465954029718),(403,8265145763751085457574),(412,22542404427784),(413,1121531562716209305),(414,9408979014756534509774),(418,999917329070628884),(419,1148557008368713909),(420,77380661402825826122817742),(422,1044962122512375955),(423,628950013075393512567654219957),(424,311992929939422362203222278174),(425,1148538315932745878),(431,9076694405056497369223),(439,69825297080351),(440,454917441991155717),(443,1335320),(446,887298196832829572),(447,896305396087570564),(448,950348591616016516),(449,124804368744580),(451,139654017433791),(453,1040449725718372514),(454,1459212463857246217),(462,127008023158919),(465,68916594074382001775976583),(478,1108009218089869462),(481,1035945575865442438),(482,954847243776589908),(484,9187519001181854236820),(496,4787215711312213236697871265726632),(498,9798992004),(499,1819512526862622749),(500,1837526928123871308),(502,923326993851793540),(504,932334193106534532),(506,9372085527155850346583),(507,76170776262433076107640996),(508,6913040431),(509,1837514832556367876),(511,117110136447109),(517,1108009217821393103),(518,1076480171736342663),(528,7896017197252722999317),(532,138552760770713),(534,51682885181459),(535,32038858707716388245659652),(545,9445881505704490705103),(549,53332622827537),(552,1787946096174227460),(566,1751958533391613983),(569,1044958823038181538),(576,981902380739747986),(578,262474421894836715040473759748),(583,32039928803546090067664916),(593,1153045214095073440),(594,9408960997608574828742),(595,118211594469529),(598,1062975420302393508),(599,633902378359595112352035946518),(600,1153045213960446097),(601,382843355278901268),(602,8412530502476195242009),(604,122060220711062),(607,123709488226454),(610,75564874290398735776366746),(612,9335034403677772824780),(614,52232909922324),(615,1013422629388877957),(616,8781690632659889864870),(620,76775866352537745550262422),(621,9076816020391130185906),(623,1139547610023649464),(624,1567305453124878364),(627,122060220809369),(631,626465669999504546960073957460),(633,127558852821127),(634,130857387729111),(635,32039965719555534293139484),(636,1031423832416952468),(655,1135030266232471708),(658,9445746393866841620625),(661,16712007861),(670,138003139313814),(672,1121523316177797284),(673,9408884439714182652111),(674,968382232652865668),(677,1134991228871524484),(678,7637834838364650610821),(686,1148557008301646014),(690,9445746396615687774361),(695,486444288650149893),(696,262472305868968153700064526356),(698,32040260876468462656102420),(707,1148522370530853014),(709,15436906723),(711,127005741097110),(712,4501496501875354517541),(713,3726688205987186515988),(715,9298280535365206507668),(718,1139547061006106844),(722,9187469457735447543973),(723,32038674262800797119340550),(730,1639370194458222636),(731,8560329707621182726294),(732,1031448572636569773),(737,56631425572871),(740,139102919499972),(741,8560320698775009263749),(742,463926293533237255),(746,1071984270166909094),(752,16711999657),(755,16711983273),(759,122060220711091),(762,140204444491929),(763,32947139744644019507281964),(764,274854728576352975323606138924),(765,60479918317645),(766,76170886956420413016080517),(767,2150175605558518084886296915075089),(771,117112082473093),(772,1639370194458083372),(777,130307430383788),(778,138554371571884),(787,13503584176538181550126),(791,131407076245678),(792,139654017433774),(796,136903425990740),(803,1013427027301343385),(804,74961259836229473207877752),(810,1139533859148005463),(812,1108013067185733795),(815,9298203974172413575364),(833,127008022667411),(835,7933032305682778603656),(836,9408947486809692741782),(839,5111741693517791356361587926827173),(840,1144051210187161700),(845,1148555905367113890),(846,14899929223),(848,12027772588649064611918),(849,9371905340287721914396),(864,101167217918085),(865,112713230590085),(867,1148517422124441735),(874,1153061708313116862),(875,136901949825174),(884,213856219611140),(885,436895898602283028),(886,216055242866692),(887,218254266122244),(888,140204713123993),(889,1751958533056086060),(890,222652312633348),(891,3318039),(892,224851335888900),(894,50583239294995),(896,963854443031330902),(897,3318025),(898,3350793),(899,3318029),(900,1148557009174143191),(901,138550613016600),(902,32040334487784028578684946),(905,56631425687559),(906,33551491843369857588731909),(907,815235655193903188),(909,756658069886918696),(910,123709689569486),(911,1148554809278431392),(912,140204713124024),(913,3318043),(914,959366238378950809),(917,3252517),(918,140204713124060),(920,1144041314314608809),(922,3252519),(923,454892702174224403),(924,9335083949870273822884),(925,3350823),(926,1769972931565568044),(928,1783483730447679532),(929,1139548161390157981),(930,1819512527466643500),(931,1842030525603495980),(932,139646433157205),(933,1769972933713313868),(934,51683154124822),(935,1013431975707672733),(936,876585),(938,139654017458353),(939,70126147105799939059515524),(940,38085074311363110877102110),(941,120960574595205),(942,986405430476644500),(945,567040919343837847599174451333),(946,1783483730783207455),(947,3318085),(949,3187015),(951,3252551),(952,1121484278414360724),(953,3318087),(955,1824016129241759820),(956,224307217989731),(957,1783483732595425356),(958,120960574726291),(960,2150183033198901398153131014127620),(963,3318097),(964,131406069620886),(965,140200081907862),(966,140754603155685),(967,3318109),(971,69827243597894),(972,7342610376390283010182),(973,756685010740740136),(974,995412629462950021),(976,3285357),(977,815244451555491988),(978,14967087201),(979,1652879343401680972),(982,2150173129678587115110930277769244),(984,138548264091780),(985,1143994578694602878),(987,1783483729776574495),(988,684627416702812184),(989,1008886589873487968),(994,9224493560170953719986),(995,9076766473646993776787),(998,222108462858293),(1004,1135030266232430748),(1010,118211795796103),(1011,981902929958592674),(1014,69521167673649961417113753),(1021,631425591586668726654827495646),(1026,968375086901174407),(1027,5903665252851260653701),(1030,54429382639636),(1041,1139534415213011092),(1045,80273342496798),(1052,5369102381),(1056,59378996944913),(1060,486444288650321940),(1061,633902378322670164436758020270),(1062,968382783885197465),(1064,8560316187477793742984),(1066,69825901150270),(1069,8191336271656999207062),(1070,4021840617514677665836),(1071,626467786025530756280627101858),(1072,69825901289503),(1073,77380661434351023514378446),(1075,9335065928322052685958),(1077,13429720619804935921701),(1079,631424986680919950936589779111),(1080,1040457419346559110),(1082,1117012568181407864),(1089,140204712927389),(1093,887298197302730884),(1100,8523710511),(1104,1116976830361927800),(1105,1044962122311188646),(1107,77380661434359820144066734),(1108,140754468700371),(1109,1153060607929000084),(1110,1116972980930379896),(1111,138001058799764),(1112,9408668237791386419350),(1118,6375989296),(1139,1819524075560099884),(1144,32038489714280971536220164),(1151,981897982156013608),(1158,76473782579684614331105333),(1159,1107989974287294614),(1160,8264848494286016135264),(1161,51682885672982),(1162,69825297276990),(1164,436896997308620825),(1170,138548666359831),(1171,463924093772226582),(1172,125906229338245),(1173,1148539965200285846),(1174,117112082432133),(1175,1438954134037080383492),(1176,60480052568134),(1178,262474421489161483201370275844),(1180,140754603188444),(1181,29138736037907),(1182,140204712927452),(1183,727939574434684794745586524196),(1184,140204713124071),(1185,1008875593817440352),(1186,7932847631706153353351),(1188,1062975421309026473),(1189,1116968032187777040),(1190,9076843046387410722982),(1191,127008023134358),(1192,572017632124526614),(1194,140754603188460),(1195,4021845121114304888878),(1196,122060220317831),(1197,311994441502579288907440308268),(1199,120960574922900),(1201,1139548151188422704),(1204,32039854985043497118449708),(1205,9150242661430939549736),(1206,17181909173),(1207,101167217746067),(1208,117110337872019),(1210,968383332164452484),(1212,120960709206164),(1213,1148522370933604502),(1214,684593876161511445),(1215,1564720),(1216,1139527817807241364),(1217,16912711733),(1218,101715093651496),(1220,127557107761288),(1221,105015844151461),(1222,1013431426018943123),(1223,69827176046639),(1225,117111746961555),(1226,1071984270166769830),(1227,140200551743650),(1229,1148557009912398008),(1231,7248404528),(1232,140754468700269),(1234,1031448024155627655),(1237,116010826121366),(1238,9335052421375286984858),(1239,136345281011742),(1240,50033617788953),(1241,46733808001044),(1242,140204444491960),(1243,140204712927445),(1245,1116958684124225559),(1246,67623522172948),(1247,968375086901149846),(1248,7932991765587738935428),(1249,12349513876),(1251,117111746961556),(1252,720660063086346385),(1253,83571406929944),(1257,136905708339381),(1261,90712930852902),(1262,8523218975),(1263,9445881522749001547998),(1264,1148557008704381135),(1265,4021840617514879008812),(1266,9298203974172413624516),(1267,76171071437359852419358856),(1268,9408668239440653861014),(1269,32040223973969267557703684),(1270,119860459266183),(1271,572010484829143110),(1272,1139538264443338957),(1273,463926291520200745),(1274,69825498578975),(1275,9408947487359716966578),(1276,486444291267928132),(1277,1126026915603955899),(1278,454892702644117542),(1279,1013398437112283152),(1280,101167217746053),(1281,9335160511064878760114),(1284,140754200355045),(1286,507945),(1287,61030211002462),(1288,47830836387848),(1290,6510329873),(1295,22541666271249),(1296,10133643284),(1297,7859069664260307075112),(1298,12349513892),(1299,69824827088921),(1300,125906430894253),(1301,55528894308390),(1303,382835108740366361),(1304,515045322516465967765447049350),(1305,16711590052),(1307,9408965508355497230498),(1308,108307600261140),(1309,69825297104947),(1310,1842018978516606982),(1312,138544303775764),(1313,1134992874514653269),(1314,53332622876701),(1315,1139534415614607388),(1316,53332152672273),(1317,1108003719121903763),(1318,12147957908),(1319,116558702215221),(1320,117656267702320),(1322,117656267702313),(1324,9335061429123894853728),(1325,1126035161941188755),(1326,9999425558),(1327,10134659097),(1328,8523161631),(1329,1564713),(1331,9445881522749001547966),(1332,117658213859381),(1333,101159297933335),(1334,139648446742581),(1335,16712007833),(1336,1108007568553975958),(1338,69825296998447),(1339,572009384847597616),(1340,118211795779732),(1341,15905701936),(1342,69825095983126),(1343,141304358969440),(1345,1116976278525370391),(1346,60480052420678),(1348,69827176489054),(1349,17047216301),(1351,631419546256333135840313393314),(1352,1108009218089869510),(1353,15053020599040051159118),(1354,14430027923),(1355,954810955395702807),(1356,136905708314808),(1358,140754468741339),(1359,139654017376430),(1360,8560325195776425787526),(1362,16711999672),(1364,69521019982594984262156422),(1366,69825901404198),(1367,138555108810837),(1368,1153060607928934560),(1370,9445746396066401747101),(1371,828750302903738501),(1372,11275468849),(1373,828750302635278469),(1375,116011832107030),(1376,108308674134052),(1377,101167217582213),(1378,1035944471051493460),(1379,9076843046387410083975),(1380,959382182505652377),(1382,124806919266468),(1385,1013430327111630998),(1386,1148541614467629206),(1388,1040432680938946695),(1389,1143993478645424169),(1391,9445881521099733713007),(1392,10847149439983603220503),(1393,238718270792957957),(1394,1107985025880760470),(1395,76473819184912146277613718),(1396,60480052568102),(1398,1044962121102721159),(1399,1148541614467727510),(1401,507921),(1402,69826236964912),(1404,9408965512753543241791),(1405,9076626837864524267571),(1406,65893984233300869403254917),(1407,8117310574342186369157),(1408,56631627399206),(1409,6494006103054195196039),(1410,1823973793681547270),(1411,1139534415078768788),(1413,1130533264211607716),(1414,2039977),(1415,8560018917463640047748),(1420,756688860172288040),(1422,6641530511650326749316),(1423,22542404493329),(1424,1153045214564942029),(1425,16711999669),(1427,6510256205),(1429,138549807210581),(1430,9408965508355497582782),(1431,140754200223928),(1432,9445881522749001416894),(1433,116556756058160),(1435,828732157337518167),(1437,6510190621),(1438,1153061707440578720),(1439,7674638256168252833801),(1440,9076838537839242789014),(1441,69825498669118),(1442,1837526928593731665),(1443,123315119569141137683497041),(1444,139104060407987),(1445,1153061709319979213),(1448,22541934731269),(1449,53332421550111),(1450,140202162667727),(1452,139102516822221),(1454,116556756058153),(1456,3172975101312455720964),(1458,454892702778163205),(1459,463893304023654407),(1460,12148048020),(1461,53332421550148),(1463,69825498669141),(1464,1153061709319626942),(1465,74356280539201229489848452),(1467,1139527817807437981),(1468,46731324760083),(1469,130307430523052),(1470,77078171589914098054824056),(1471,123153825923120),(1472,127008492937429),(1473,136347965653033),(1474,139654620708912),(1475,3910970980995202121756),(1476,53331683303455),(1477,936862535100989575),(1478,123153825923113),(1479,990909030104211589),(1482,69825901404230),(1483,6510313551),(1485,8523427187534893187208),(1486,92369446150184),(1487,7637744768020833730696),(1488,123709689569415),(1489,1787975784061984793),(1493,7181475876),(1494,138552894742660),(1495,9408979023553500029150),(1497,46731995848709),(1498,59380540940324),(1501,56631426293839),(1502,1459212464192790532),(1503,59380540940356),(1504,55531578957860),(1505,2150165702038093121361511979204612),(1506,9224480048822248685746),(1507,8523702366),(1508,8523595835),(1509,314470321581096005162198482988),(1510,4095641104608263618604),(1511,56631627014151),(1512,1148545463832068271),(1514,108312969494662),(1515,1026940575633997924),(1516,454889953395154949),(1517,127008023158934),(1518,9298118379386046660742),(1519,1044948926157881479),(1520,90716957876292),(1522,3221610527),(1524,69826370846779),(1526,1107989973883478039),(1529,1819524075560017961),(1531,8523218991),(1532,981902380337037398),(1533,14430126215),(1534,50583642480708),(1536,8191322725117680476198),(1537,1044962121573073032),(1538,936857587298787463),(1539,139654888955999),(1543,1148557008368713906),(1544,14942434715138039472204),(1545,140204713124076),(1547,110621361560689984376537134),(1550,116004651442196),(1551,7859209291242790887558),(1552,8523395679379461947524),(1553,118211795656837),(1554,1116958684795863127),(1555,127008492937366),(1556,1044949476047986823),(1557,8560316187477793636484),(1558,8560298169780749336712),(1559,127557309087877),(1560,8560316187478465282246),(1561,8117490718327281189009),(1564,139652338729001),(1566,1643868844672458756),(1570,140202431144134),(1573,1139547611433017528),(1574,127008962683044),(1575,6198795139782940852264),(1577,15503909011),(1578,9187334327205899813014),(1579,262459308071489659496600485892),(1580,1139534415078654100),(1581,9076626844463339307143),(1583,6789217058628868120709),(1586,7248551953),(1588,53332488675359),(1589,6510313489),(1590,69825901346878),(1591,69825901371423),(1592,828750302635262087),(1595,1139548160047939757),(1596,1148545463832322223),(1597,139102516387987),(1598,6198813158030546354216),(1599,53332153073695),(1600,1121526065091354820),(1601,1108003720128938134),(1602,6678478045741919027240),(1603,7859128219301800099880),(1604,1139547610023633080),(1605,8265136760400524206236),(1606,1044962121573073092),(1607,125908847091925),(1608,1148557009912316094),(1609,125908847075538),(1610,1153060608667295957),(1611,954862087519248519),(1612,9076626844464211763347),(1613,120960574963845),(1614,46731190542358),(1615,29139004497942),(1616,436895897662758937),(1617,16711590036),(1618,12839352759550854438940),(1619,120960574529669),(1620,1148545463832297679),(1621,1013430876867518624),(1622,1071984270166999255),(1623,1031438677165801605),(1625,70126147096801536703266948),(1626,828755250437603476),(1627,125908377288852),(1628,1044962121572974728),(1629,1139548160517644445),(1630,9076843046387410583687),(1633,1108003719927685270),(1635,17181909223),(1636,117112082899092),(1637,4161085457),(1638,140204444549345),(1639,1108007568553951367),(1641,1819512527131123753),(1643,77380661420849021262217422),(1644,77380661420850670529659086),(1646,139102651064525),(1647,1139527817807241369),(1648,1139528917520195737),(1650,138003609215111),(1652,1031438677636071560),(1653,7382368301),(1654,125908847075476),(1655,1031445275242569881),(1656,120960574455955),(1657,999917328669024391),(1658,1013428127551135879),(1659,125908376780947),(1660,127008962322565),(1661,936857587298803845),(1662,7382630441),(1663,13503584176538181550119),(1664,62871706577752443885592712),(1667,7933032305682778628231),(1668,9335061429123893952540),(1669,1108007568822427798),(1670,382851052867067941),(1672,125908376821907),(1673,828750302635278471),(1675,1107983376009314352),(1676,238717171281338376),(1677,9445872513349582594261),(1678,968378385436033174),(1679,441403896880578610),(1681,1139534415078768836),(1682,1148557009039925468),(1683,65894242622850078675615876),(1687,968375085223190663),(1690,16711983257),(1692,828755250907390102),(1693,81915294171144),(1694,83571406872600),(1696,139104932913377),(1697,125906229469332),(1698,959381083127947397),(1699,981901280825409620),(1700,6789203551128319410278),(1701,6198808653876867432469),(1703,140204713124021),(1704,1040435979876712614),(1707,139652338819167),(1708,71335183677961894102401192),(1709,10847149439983603220486),(1710,17181909161),(1711,127008962560169),(1714,15089828488003660734473),(1715,123709689569413),(1716,139104060408019),(1717,122060220711065),(1718,8449626711987856973988),(1719,16040902799),(1722,9371986446864805601430),(1724,1459226208289464324),(1725,1148557009912447198),(1726,69825498677279),(1727,1139548160517742749),(1730,1148541614467629209),(1731,59243416400319521383055493),(1732,1148519071995838512),(1734,136349911810101),(1736,12147990681),(1737,22541666254865),(1738,950360688592978068),(1739,9335097462319832539309),(1740,125908511531156),(1741,1044961021927252132),(1743,139104998924305),(1744,29139809804293),(1745,999917325045055623),(1746,1031445275242807444),(1749,123155772080181),(1750,17181909145),(1753,77077581330115491655917730),(1755,1139547611433074913),(1756,127008694296791),(1758,5132066198220934963634023593050280),(1760,314468810017979606455237853228),(1761,125352849211440),(1763,6510329933),(1764,64381498707634834069553192),(1765,60479649480721),(1766,56631627538511),(1767,262471399174598938578800705564),(1768,1144037465621504206),(1771,423386199231815687),(1772,16711999641),(1775,8412679160296561352741),(1776,8117549279416625111173),(1777,885524789128048197636),(1778,1475820599486753849348),(1779,32038674249289998237229062),(1781,53332421566549),(1783,1008926177124515936),(1784,46732801155094),(1785,14899929235),(1786,454892702778335252),(1787,995408230879887496),(1788,959382183109771397),(1790,1153060608667254963),(1791,29139474219027),(1792,9335169515514951745656),(1793,122060220833945),(1794,47830836387860),(1795,14610298741271156154444),(1796,8264952076524132671509),(1798,120960574496901),(1803,8523079697),(1804,490948991010873414),(1805,9076766459352000544921),(1807,828750302635253896),(1808,9335169517714511872120),(1809,382835107062530056),(1810,136904567349432),(1812,222109872504885),(1813,7859141725702904152197),(1818,15089616805076205092868),(1821,224857241853998),(1822,7933059319581075726472),(1824,968375085693083784),(1825,69825901346847),(1826,47831507476487),(1827,492749102924242514252317917318),(1828,454892702644117512),(1830,1062975419496824969),(1832,120960709206149),(1833,1139534415213011077),(1835,1067408640581115924),(1837,32040113307019472607289390),(1839,1044949476048052369),(1840,262474420123940274566078980100),(1842,1067408641587847209),(1844,1139536613564719249),(1846,454917444138770437),(1848,8523726907),(1849,140204712927451),(1852,8560320698775479427205),(1854,1013431976714305681),(1855,7248412713),(1856,53332488593477),(1860,139102448705566),(1861,138544975437911),(1862,9445881522749001294014),(1863,126454307012661),(1865,9335115471763895337054),(1867,77380587498685011130130452),(1868,140754200477925),(1872,954832945830068249),(1873,1153061709319676061),(1874,1148541614802927656),(1875,222108462784558),(1877,1144013819610365976),(1878,138550881722392),(1879,1148517421923115158),(1882,1116976830026424440),(1883,1044961022799421573),(1884,1139547610023633044),(1885,69825297104943),(1886,9335083949869669654692),(1887,119860593524766),(1888,1071984270166843558),(1889,56631627382820),(1890,1153060609606852781),(1892,810733705034899477),(1894,626473226154834510923420565649),(1896,725163654659670032),(1898,247613700556247612757293187076),(1899,139104060399773),(1900,1004420378876600466),(1901,130299040931876),(1902,9408979025193706758180),(1904,9187518997329200554078),(1906,1139532216055480348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752164 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdfa1dfca271079 0x74c112849d9d6e 0x162433c85d10b9e 0x2bc26241d3869a) (w 0x303c349862b132e 0xbac2c48d97069e 0x13cc5ea40af83a6 0xfbc30a89e50b56)) (q (w 0x19e434d86670902 0x2bc1a682eb0b12 0x10c279837c869f 0x16240fe84f90b5a) (w 0x228a240c34d05d6 0x74c2c48225153e 0xdfc1f8826683a7 0xd342c4867903a6))) (q (q (w 0x18520e9c481069e 0x8042d685ab073e 0x1204057858903a6 0x228c034849c815f) (w 0x162405782230b6e 0x2be008834d05d6 0x74e2d685cb06f9 0x173c112837f0402)) (q (w 0x441a685890ba2 0xf921a7c679015e 0x16b20e9c1d30402 0x199c0fe84f90926) (w 0xca454f86cb132e 0x89445180690b6e 0xd34175858903a6 0xd3c33c80af0022)))) (q (q (q (w 0x19e41e08cbc815f 0x10c5ea830a83a7 0x8040ea434f86fa 0x19e432c834f0b5a) (w 0x2bc0e9834d05d6 0x2be05783b50b12 0x1ce21a6c47b1405 0xd3e1008013073e)) (q (w 0x16ba1bec131008d 0x2dca1cfc201073e 0xbac494832d1932 0x124e28986aa8903) (w 0x2b6224ec1fd1ad9 0x58c56c44c582b6 0x47c09883e489af 0x1fbc01e87f089f3))) (q (q (w 0x21dc01e88788b43 0x173e0fe8ebc8b6f 0x175e2eb86cd0651 0x233a057c5db015d) (w 0x70a315c8bf007a 0x104c1f0462d819e 0x104e20e841f0832 0xfc608e812d07e1)) (q (w 0x106627d850711fd 0xa0a31ac2f11315 0xac75042838246 0x2d4472286ee8c6f) (w 0x199e33986888cb3 0x1a2627d850710e9 0x296205ec2b50179 0x57c38042b58a12))))) (q (q (q (q (w 0x7460e887988d17 0x2c82141c12f0505 0x1b8468d469f8a0e 0xbb633d82ec8d4b) (w 0x110a365c47d0f8d 0x117427744438ab6 0x17c62f885f689df 0x37fa2fbc1330ec5)) (q (w 0x10046e746cd81ee 0x66e32e819a8df7 0xc215fc66b057d 0xaac05f40319756) (w 0x2272069c0d3019a 0x3542155c7ff0212 0x1cc4279837f01d6 0x16246af8d75043a))) (q (q (w 0xbcc43840eb8022 0x1c3e00889968e03 0x129e1bf8381094d 0x28da388c03d116d) (w 0x1ca6134826f0c5e 0x16b239cc5110359 0x253239fc5db0736 0x1d8633b85890bb6)) (q (w 0x15ee2aa86dd0af5 0x1dea3b1c12119e1 0x118c088477f9746 0x2ad429285810f27) (w 0x12c445c47998376 0x1b843cc88c9007a 0xac45c44b18a22 0x2ad42774799807a)))) (q (q (q (w 0x1eae0dd85110b02 0x277415d8b3f02e5 0x44427780a9106a 0x3cc0dd857b11ee) (w 0x1fdc28884750932 0x1e6446488b919c2 0x1ed62a78e7c89df 0x6ec3cc88c909de)) (q (w 0x14443da44ef8a22 0x1ed60dd803d1192 0x190a3c9c45d0f25 0x255c3c182cd08ae) (w 0x188430f874b12d2 0x2f2435d86bd0d1a 0xdb4060856111de 0x39a447188f7106a))) (q (q (w 0x149c2a9811107fa 0x15ec3da87930af2 0xf446481bb0a22 0x11742a985788223) (w 0x1b8447984ef0af7 0x4440dd85110f56 0xac25888f289df 0x44445c84ef1192)) (q (w 0x24f470b88f68223 0x4443eb8511106a 0x12c60b18d1c8223 0x9a6134826f05b5) (w 0xb6e443802b10ed 0x13be14f82a50b81 0x71a3c1c4430afd 0x342c54886990796)))))) (q (q (q (q (q (w 0x15dc221866d00ae 0x6ca0e3c6df0aaa 0x12944da81b38cba 0x155436f866d0972) (w 0x33342e28cd88887 0x155433686cf07d6 0x1ffa252c4430dbe 0x99410245c58bea)) (q (w 0x1ec436a884b008e 0x25b46f98315027a 0xf342bb850f083a 0x3a6434f80b3078e) (w 0x17140b386df0cda 0x197457789b507de 0x12946728ccd0bd6 0x102a09ec4430aaa))) (q (q (w 0x26d42aa84bf0366 0x13fc02b86df0cda 0x7341de85228367 0x1f9c00b41cd8cda) (w 0xc54369865d0d32 0x155436f866d136a 0x155443681b3039a 0x221a00bc13d038e)) (q (w 0x6e44c1413d961a 0x71e04988068367 0x1b7c48489dd1079 0x73609e8dad05a2) (w 0xf2424c84770165 0xf4420a8c30840b 0x73452087fe878f 0x298441e43c991a2)))) (q (q (q (w 0xf2400b8909027a 0xf262858ca6802f 0x127c475838513e5 0x207c285841d99da) (w 0x227415581011182 0x3cc0e687ff1946 0x81209ec13d002e 0x404460881f0a16)) (q (w 0x1ffc591889d0556 0x5e00b80f3039a 0x5e00b813d11e9 0x324a09ec74f0fcd) (w 0xdea0e6c47709f6 0x1b244bd420584fa 0x199433f8aa90d3a 0x5c55744438bbe))) (q (q (w 0x4ac08d87b0894b 0x27f22e2c6c70a47 0x2ed43028df51cc2 0x3f438645f583c2) (w 0xb444f983890bea 0x23ac2ef88f50beb 0x17944438aaf11fa 0x290c2b3469f955e)) (q (w 0x52c4e187ff024e 0x14cc557830f065e 0x14cc48984a511be 0x1a7c25288df107a) (w 0x2abc187852b0d3f 0x1a7c5378aae861f 0x84403a82348a57 0x51c49389ea8d3f))))) (q (q (q (q (w 0x123424580c709d6 0x17d434f817300f2 0x14ac3ff82ab1bd6 0x237c23588fd11ea) (w 0xc3c17a82d1094a 0x31fc41e40c7910e 0x129446f84490a57 0xfa439b86f88beb)) (q (w 0x12346f58b2713d6 0x23f403a80790bea 0x237c084888708d6 0x4240b9830f094a) (w 0x37643ff430f861e 0x2cac55780c7061e 0x31341cb868e818f 0x2cc617430f8b12))) (q (q (w 0x27a059c8df1b72 0x5643d8446b9c0e 0x46c5b944a582ba 0x221a2fac2eb0256) (w 0x171465a468f941a 0x230406388d102be 0xc8c1b1868f0852 0x2344339815f05d6)) (q (w 0x171621488c1018e 0x1e8a347cc071489 0x230406388d102be 0xedc4e0469f8852) (w 0x129419b811b0f62 0x230406388d10256 0x215219bc69f0852 0x129629384b9074a)))) (q (q (q (w 0x26fa34fc15d1a25 0x1a7c46846c785d6 0x3ab421488c1018e 0x148c38546d382ce) (w 0x1712291c1670da6 0x2bba2e2c1671d5a 0x207a369c15908fa 0x6f40db88df0d1e)) (q (w 0x24244ee82cf0fba 0x148c44385c5107a 0xcde19b84291182 0x5ca136ce7104d9) (w 0x331a214c16d1aca 0xee461445238dc6 0x1a3e2ef8c8c8b8b 0x1d92385cba30f6d))) (q (q (w 0x83c2de470d9746 0x110c34247378c3a 0x57c19a8a6f097a 0x26472344438cda) (w 0x1e4e25c8685876e 0x1e8e1f583f30a35 0x169624b85a51b35 0x35aa3d5c16103a9)) (q (w 0x39323d8c3bb0aa6 0x7cc1258b9b051a 0x8746af85dd1b66 0x42e1da810a8497) (w 0x1a6e13b869b13f5 0x1e4a3dac6930dcd 0x4940e247b782be 0xfe2c2803e838b))))))) (q (q (q (q (q (q (w 0xdec14c829d0b81 0x9449a45c189de 0x14cc48c814b085a 0xc3e2ed830e8f7b) (w 0xd223e3c6110b39 0x1a2c487434987e6 0x9f42fc47cb9252 0x2d0c1b78dc70ad6)) (q (w 0xdb41bd825d14ea 0x15442ab8bf88bf3 0x1fae03583d68aa3 0x2f72403c4e31af9) (w 0x287c3ee480b8246 0x1c4601587109037 0x2df2414c0a3019d 0x92c39848458ab6))) (q (q (w 0xf92125c21d1aa2 0x1e5c5444731848e 0x211e45780048f2f 0x2302392c2eb0e49) (w 0xd22425c8d1018e 0x4841f2484f8ab2 0x4cc49648598266 0x15640c9897490cb)) (q (w 0xbe41f241938d32 0xf9217cc683076a 0x21b60e381810112 0x21c633985591a15) (w 0x15d2439c50712bd 0x11f43f64575972e 0x2aec1f282f30d06 0x1fb60af869f1a72)))) (q (q (q (w 0x1ae035805f07a5 0x1fc23d5c1630f55 0x230a446c7ef000e 0x1c407488f800e) (w 0xef43f348919022 0x224e33d8161152a 0x130219bc3370ffd 0x371c27b48958fce)) (q (w 0x1e663cc88c8912f 0x5ba32ac6551189 0x1c44463489b82aa 0x3b0c203838c8e23) (w 0x18e43f7489d976a 0x17642c484f2913f 0xe8420d8c809147 0x17642c48e790bfa))) (q (q (w 0x16243358a5b07ca 0xed41cd865e8743 0xe844258df303aa 0xc4435f86c51146) (w 0x282437185d90b12 0x11fc3e243a18ac2 0x3b462a447f8d32 0x183c4cb869b0406)) (q (w 0x741c98c810a82 0x16241588c7908fe 0x3b617980af0bb2 0x18fa158c6151ab1) (w 0x2e8c417447f85a2 0x11fc22784490ef6 0x22cc1d880130986 0xdcc077447f8c2e))))) (q (q (q (q (w 0x116c13b86310d2e 0x11fc2e983d50446 0x22cc0848d930fa2 0x180465c85b70b42) (w 0x1cfc64081ff006e 0x44188866b0736 0xe842ec89f10046 0x3be05780050b12)) (q (w 0x2bc0118c390b6d 0x3bc1f280ed18a6 0x176427983a10022 0x266c07540ed8b12) (w 0x1764076833319f2 0x2bc01181cf0742 0x36f2075cd350742 0x2bc33580eb0bce))) (q (q (w 0x3ae1d085d90b12 0x2f54179847d0f89 0x3b62ec858903a6 0xa4410180371971) (w 0x17642a080af1902 0x74e3708a9c81df 0x88e077839b0f55 0xc462ec85891959)) (q (w 0x99429e86bf153d 0x16242d58d5901da 0x3b650480af0bb2 0x37bc4388b7f11c1) (w 0x2a7a1d0c87b05a2 0x3334158826704ca 0x3b420b83a10dc2 0x88c1888a090f12)))) (q (q (q (w 0x17642c4866b01de 0x5a076c0eb015e 0x8c37140ef8dc2 0x29bc50480ef118a) (w 0x237a077c0af0bb2 0x176407781750dbe 0x5c46f40ef9412 0x3ac07680ee8447)) (q (w 0x92c279870081d7 0x176407583330022 0x304471440eb8b12 0x329c3b183e481db) (w 0x92e231858081df 0xf92133c5110d59 0x4ac08d868b15b2 0xf440842b185d6))) (q (q (w 0x350400b4311901e 0x11fe3d587308743 0x150628b8c7b1936 0x1ffa279c66109e5) (w 0x221a2c0c7f10046 0x17843f4887904d6 0x17661978005066a 0x179e37c8075046d)) (q (w 0x2d141f48bc10ad9 0x179c77085290a5e 0xb4413588fd1096 0x78407b810501e6) (w 0x13cc24c45e7800a 0x1084459851701de 0x177c19a85e711a2 0xcbc002810901e6)))))) (q (q (q (q (q (w 0x231c13588ea8843 0xcbc00283350842 0x1714223852a8843 0x145414d805689e7) (w 0x1bc27980ef0a06 0x364c0b989830fba 0x1413585df1096 0x2d8202bc32f066a)) (q (w 0x5b41bd842f1bfe 0x1e41ac81cf05a2 0x15c6ef817300ea 0x142f080eb0842) (w 0xcd42c085d9065e 0x145c4bc4057865e 0x177c1da82be8537 0x5d44e588008843))) (q (q (w 0x1fa416887ff0bbe 0x4a0bac3350bc2 0x2a5425b8383086a 0x19ac1da8bfb0d1e) (w 0x10fc4ca44f38cc2 0x12dc23f83170026 0x13ca18bca95097a 0x3b5c32d86ab0a32)) (q (w 0x19342cd83850842 0x21246fa86011826 0xcbc00280eb03c2 0x18a4367447f80ae) (w 0x14145eb84f38ab6 0x1b6c34981410d52 0x370c476452b8cd6 0x3ac168847f0a56)))) (q (q (q (w 0x50c6f8447f80ae 0x13cc47f452b929e 0x16060a086a90a0a 0x16022ecc6610a55) (w 0x108433586db0d26 0x3ac23f88770bb2 0x15c19780050bc2 0x1f4233447f82ea)) (q (w 0x12dc1c1808f086a 0x2fec65c868f152a 0x198433585df076a 0x1f42c18ac080fb) (w 0x22dc0f0842100fb 0x13cc6a343838212 0x1a4c0a086a90a0a 0x42443b83830db6))) (q (q (w 0x1784075866b08fe 0x15c19780050742 0x1984210438382ea 0x208223fc8770a56) (w 0xdec64e880306da 0x1084330894f0286 0x250423f8a4f05a2 0x142f080eb0706)) (q (w 0xe0e0ba8057065e 0xc5a210c35b0009 0x144c77283bb0bbe 0x166c1c285c9092e) (w 0x20540f08df50c9a 0x14075866b0842 0x15c1c18475065e 0x3cc1c58a78862f))))) (q (q (q (q (w 0xe0c02b8011062e 0x108623a8540862f 0x142f083171739 0x15c1c18421065e) (w 0x86610c8056862f 0x1bc25983851971 0x42447581e102e6 0x221c10c85df1182)) (q (w 0xcbc00285e101d6 0x148c18b817500ae 0x15e55283170742 0xf920bac4b50009) (w 0x6246388157011a 0x23609481b70ee2 0xafa0c4c67d1285 0x177c1da86af00fa))) (q (q (w 0xd6c40984210312 0x78446f8023118a 0x2a9419a832f000a 0xe8402b88d510f6) (w 0x15e07585b30bc2 0x1f628285191a8d 0xc2a063c03d018d 0xe02075c2ef0246)) (q (w 0x2060c081c50102 0xf620c4c5290e99 0x8661eb8995081a 0xa6c63d813307c9) (w 0xc5e01e882e857f 0xf921c1c1590975 0x75426443a182ba 0x14240098019003a)))) (q (q (q (w 0xe8461041d58a1a 0xe840ac8c208743 0x103623b875c8743 0x2042210cac715d9) (w 0xd5c4b4447f8a2e 0x12d66b38c2e8967 0x117c22c8ba10471 0x117e0098d268473)) (q (w 0x19e02e80670431 0x2e3c09b875b1b29 0x33414580b08433 0x640f440b181a2) (w 0x143c4c684ff019b 0x7600e80cc81a3 0x72066c1bb0495 0x6ec0668ab50a4a))) (q (q (w 0x18a42ad89de819b 0x92e00c845e83d3 0x50435484d50039 0x720a0c6930db6) (w 0x72145c5050a32 0x34222fc5010a26 0x132636f871f167a 0x18f432184011799)) (q (w 0xf6c23c823889e7 0x144e1cb81cd1926 0x79630281e51769 0xcec550800d0ead) (w 0x15c24d86570632 0xcee68883970bca 0x1262291c517194d 0x39634a850101ca)))))))) (q (q (q (q (q (q (q (w 0x1b8443d8c6f104d 0x1b6c444805710fe 0x4a44e34501910e 0x1be4228893a8a4b) (w 0x14a629b83e90ef6 0x12295c55b11fd 0x197424d45418d82 0x13b4740848e8b03)) (q (w 0x22044048d4b1942 0xebc68345d98fd2 0x225423e879a8bbf 0x28ba2f0c8430f56) (w 0x424326864b0b26 0x179e00388788b27 0x123a2fcc5390bf1 0x4cc6e445fd8212))) (q (q (w 0xb6e00382da8c1f 0x38d2318c70300fd 0xb9231fcb4508aa 0x2c640c042e5872e) (w 0x37e4525879a8cbf 0x37da335c4751992 0xe44335849700ba 0x2d5433988ff1906)) (q (w 0x1262335cc4508ea 0x4d400244198832 0x1a3e6be8826826b 0x21e2183c3070009) (w 0x49c0024695818e 0x1a5e36b8004824f 0x12347c4e30d1d 0xbbc00242eb85d6)))) (q (q (q (w 0x1a6e19a8c5a85df 0x1886310898f0c81 0x22ea35fca7706f5 0x2f6a360c8fd0056) (w 0xc0c12846d782ba 0x7ec0024701849a 0x7be0f7800483f7 0x12184c3090009)) (q (w 0xcbc002471f921e 0x4be0978004865f 0x12185c30b0009 0xbd409c430d861a) (w 0x4c609880048273 0x1209fc2f5027d 0x46c002411f823e 0x48e09180048237))) (q (q (w 0x12095c12b0009 0xc0c0024137826e 0x7d60fa80048607 0x12121c2430009) (w 0xcb4002432b8656 0x7de0fb8004865b 0x120fec1fd0009 0xbd419f42018402)) (q (w 0x80e17a8202867f 0x12104c2f50411 0x289400247319386 0x1d3651980048e7f) (w 0x123abca010009 0x2b24002475b9586 0x1dc64f480048ebb 0x123e2cacd0009))))) (q (q (q (q (w 0x2da400248a396ee 0x22be6438004914b 0x120e5c1cb0009 0x321400248cd99de) (w 0x2396514800491b7 0x32ca38bc7170009 0x308c00248fb85ea 0x242e6a180049207)) (q (w 0x12487cc5f0009 0xbd464b4913983e 0xffe1ff8004922f 0x1248dcae50009) (w 0x2b9c002491d9d56 0x24866c88004923f 0x3822491ceaf0009 0xbd4764492985ea))) (q (q (w 0x163e2c78004925b 0x12119c2330009 0x2934002493392de 0x9ae17a826a926f) (w 0x121fac2f507e9 0x353c00242a7854e 0x25064b680049277 0x2c72011c2f50045)) (q (w 0x1df4002494385ea 0x82e10580048efb 0x124a3c9710009 0xbd41554347868e) (w 0xdf61be80048557 0x104a1cfc39f0009 0x1274002441385ea 0xd3e1a78004893b)))) (q (q (q (w 0x121f0c2f507c1 0x13e400242838506 0x1206240800489f3 0x122e7c5cf0009) (w 0x1b1c00240af815e 0xc3e17a830e8d8f 0x122d2c2f50b49 0x17d4002406d80da)) (q (w 0x1f2e3e580048beb 0x12392c7250009 0x274c00242b18562 0xcde19b8004929b) (w 0x12075c0eb0009 0x864002480b9016 0xb9617a82e48433 0x2d92002c7010009))) (q (q (w 0x28ba17ac3891366 0xa4013848d0c9e 0x22fc02b88b88713 0x161430c86a08e03) (w 0x25760928d8692a7 0x257e28185150039 0x1b524b0c10515c5 0x1b5633886d90f6a)) (q (w 0x196c330886f1329 0xeec2ad85430c52 0x1ed60158e888777 0x157419e8315097d) (w 0xd6c3a1831090df 0x15c4a0886f0d26 0x19a63348c4b0dbe 0x232218bc3171059)))))) (q (q (q (q (q (w 0x19a236fc701007a 0x24f2334c0171d72 0x1d0e38486291c42 0x33c1cd82d70bd9) (w 0x6fc04780a507a6 0x1eac2398373132e 0x128c21d84bf1106 0x1d0c19e8d6f08b2)) (q (w 0x44315855d0e12 0x241436e88ab0dba 0x351445642d78cd2 0x116438e4373810a) (w 0x126c0e484ac88e7 0x22b41008137008e 0x33ec17c41c98416 0xc7436c42f9876a))) (q (q (w 0x197425c862909a2 0xc761da8677096e 0x2d52251cca70c91 0x18a436a44ad88ea) (w 0x1926196871e89a3 0x19a6653812107d9 0x1c7645683c91039 0x224c66e89931305)) (q (w 0x1ee200dc01b0efa 0xf921bbc377094e 0x6c23a8bfb1ca2 0x1d0e2a389568037) (w 0x623becc051905 0x1ee61db84bf15a6 0x13ec23a81d70039 0x1f9a00dc01b0a0e)))) (q (q (q (w 0x5d20ebc4fd0a1a 0x6f448744fb815e 0x1e0e2aa87829157 0xfb2487c8911039) (w 0x23421f6c1250232 0x169423fc35b08fe 0x169645985e5072e 0x25962f481f70b61)) (q (w 0xd6c408826711a1 0x259e53088d284cf 0x21e2061c0c3119d 0x234a061c0c314c2) (w 0x233c46880c30de2 0x1dc44b340c3905e 0x21e4345873f03fa 0x214c398812b0466))) (q (q (w 0xbbe177830683fb 0x32da0fec1fd105d 0xa4c02349678252 0x237a0ffc1ff0b5e) (w 0xac4f789830a16 0xac1fb429388fe 0x120c14988d3008a 0x241428b8d8c8527)) (q (w 0xfac1d284690526 0x19840ff8a3719da 0xecc21c83f106fe 0xf4c1ed85e50876) (w 0x11d46888319072e 0xc2a149c0110cba 0xdfc14983f78402 0xf4c33283b307e2))))) (q (q (q (q (w 0xe5c68880110632 0x1ac32b84808527 0x176c23a82930786 0xc641cb83d307b6) (w 0x18b2035cd110022 0x6042d782030b72 0x124428a85070836 0xf0c032806901ba)) (q (w 0xf4c1ed85db08ea 0x104c0088319072e 0x11dc149824b00d6 0x19617486611a22) (w 0xf840a9860b1305 0xa4c125806b00ca 0x11dc330839705d2 0x103c29040659a22))) (q (q (w 0xb942f2890480d7 0x11dc032823900d6 0x185206ec0111a22 0xa144a481f30822) (w 0xa4e0328661072e 0x374094833b1209 0x37614984750022 0x20f2009c4330025)) (q (w 0x23443ee88df1492 0x16bc3fd80448527 0x190c32086010c32 0x21ec46b87d305a6) (w 0x10cc21a830f0ada 0x103c125843708b6 0x195c1cb848309c6 0x8e422386610cba)))) (q (q (q (w 0x344423b801100ca 0x90206ec0dd0cfa 0x54c4c142418582 0x92a06ec39701ba) (w 0x25241eb84110866 0x11dc33083970bd2 0x19468880110632 0x23ec4f880128583)) (q (w 0x124a009c66107ae 0x11dc32e824b0822 0xba60158a6885cb 0x1902187c65d1219) (w 0xba4187437f8c32 0x1974355851708ea 0x1f6c169837e85d3 0x1f42169c88511e6))) (q (q (w 0xc3e01588791082 0xc3c44288410fb5 0xb9422d82e90c02 0xe5c06e80130bca) (w 0x194223831908ea 0xb0468884770022 0x2384168837e8027 0x111c2b6887b11ae)) (q (w 0x173c51b40dd89c6 0x176c06e86cf0dce 0x10dc219843507ae 0x4bc207833b0496) (w 0x8e41608013119a 0x11dc23a831900ca 0x4432b865d0cc2 0x11fa009cd11072e))))))) (q (q (q (q (q (q (w 0x103c23387d90056 0x237c63587dc80cb 0x1941e983b308be 0x2e2c00e406589c6) (w 0xe5c0e685071742 0x34441f280891926 0x2e2a06ec0130c0e 0x3a2c2b3423988b6)) (q (w 0x8e422f88d111be 0x19604484e300ca 0xf4c22f84d500d5 0x5741db85df0972) (w 0x3743ae80650112 0x324c3038d1107ca 0x1961cb801312ce 0x2412160ce991209))) (q (q (w 0x1b9c16042e5866a 0x117c18282e51532 0xe5c06e83cb0866 0x4c649840f00ca) (w 0xb0622f890481bb 0x3741eb85e51b19 0xf9403280890eba 0x4c4b386071a22)) (q (w 0xecc16040dd872e 0x3741ed83d30bca 0x34441f2808900ca 0x4c6498607072e) (w 0x19628486548027 0x37623c84770495 0xf5402f805d0651 0xb96034835e8497)))) (q (q (q (w 0x232c174c5f9105d 0x92e172824a860b 0x242c1ff81231159 0xcee05b88ce861f) (w 0x8e2090c12119ed 0xcfc192435f810a 0xf0e02e808b00be 0xf0a1eac5171209)) (q (w 0x125c07786570cca 0xf0e009839707aa 0x241a1eac1d9046d 0xdfc320836315be) (w 0xb443ed845515e6 0xf3444288f306e6 0x1b9c12185db079e 0x199433088dd13ca))) (q (q (w 0x271c28585170cae 0x48424f8cb70b02 0x4861cb83c3026a 0x22c18742439b1a) (w 0x684635430f910a 0xf54075437382e6 0x23c04288ad05a2 0x1bc18783730fb6)) (q (w 0x4c3fe8121103a 0x142448242438486 0xdce12188dd061f 0x195c19483631995) (w 0x1f6c17583731926 0xf94042805d00be 0x4c01a813912d6 0x316448240358242))))) (q (q (q (q (w 0x90c46e8397006a 0x11e46918904806b 0x90c46e8397006a 0x240c09183e4806b) (w 0xecc0e4405d9b32 0x11cc1e985090d12 0x17e01a8397039a 0x86432b866516e5)) (q (w 0x17c10583d31926 0xe5c00881cd08e6 0x1aa44824121806a 0x2dcc32986750dca) (w 0x4400a800d05d6 0x244c24f41c98242 0x7261cb80110392 0x1cfc2d1859d1209))) (q (q (w 0x90e59d846a8433 0xe5c0e4821907ad 0xb02090c121006a 0x364c45687db0472) (w 0x1cc407981370246 0x1ff40908035072e 0x2fec02e41c98026 0xa9c20d89e68433)) (q (w 0x72444285e912ca 0x48601a83970242 0x1409b87eb1159 0x1854146830b01d6) (w 0x2f7c45640058836 0x380418580eb026e 0x25941428663000a 0xd41cb85e903ee)))) (q (q (q (w 0x138c61288dc800b 0x17e6cc88cf00be 0x364c45682390fb5 0x17c07981370246) (w 0xd41cb89051c02 0x4c3fe8005110a 0x17e23a8218800b 0x10a40a386590485)) (q (w 0x2074195888502da 0x48447c80f3026a 0x323c46780130ffa 0x2dc25540eb800a) (w 0x369464788cf08d2 0x233c4dd800501d6 0x4c3fe8005191e 0x3ae3058904816f))) (q (q (w 0x244c1d985af01ba 0x33b41e986610606 0x23740e684731926 0x440908005016e) (w 0xf82002c035072e 0xd6c38e40b781d6 0x11e405b80dd0766 0xf4c0028c930cc2)) (q (w 0x73423983db0bd2 0xc3c1cb803511ba 0x26c43de40b791ba 0xe9c54284a881d7) (w 0x371a090c52f0c36 0x4c54141478a66 0x72600987fd004a 0x1a1a04fc747013d)))))) (q (q (q (q (q (w 0x380428b83af1286 0x7244678d99191e 0xd400983970042 0xb4a0e4c905000a) (w 0x176c2f4844708b6 0xebc48383d707a6 0xe5c6478e01095a 0x254201ac905006a)) (q (w 0x24d20fbc5310c32 0x14cc48c842d028e 0x72447c81891076 0x241413588f3016e) (w 0x1ff40028035119e 0xd446789bb0026 0x1aa2002c0130ffa 0xbfa01ac6930d92))) (q (q (w 0x24ea05bc22d1cc2 0x2184444414786b6 0x221402b887f028e 0x10620a3c8270056) (w 0x1e5c43f839d1446 0x154c6418889074a 0x19ec0af85270aaa 0x20220e4c4751c06)) (q (w 0x1e6c0a18133193e 0x1f9454a8c83115e 0x183c5ce41338cf6 0x1e5c43f83c11226) (w 0x1fa44218133074a 0x149c1a241338392 0x3cc0e487e90266 0x222451086668267)))) (q (q (q (w 0x7243f480f30266 0x11d458388868267 0xb6c43c41338266 0x14e41b741338266) (w 0x22242fc88268393 0x1f9c2ac80e48433 0x2d64421866b076e 0x21e423a8887045b)) (q (w 0x22042fc423985b6 0x2224099824390f6 0x8b2099c8270472 0x31bc444422d88ea) (w 0x21fc00d887b045a 0x209c099888500ae 0x11cc2bb422d910e 0x8b40a388788473))) (q (q (w 0xd546f34147910e 0x7944ee82c5155a 0x220443e806d104e 0x15c43f80ef0092) (w 0x202428b872d1112 0x4cc4428887028e 0x253447d849680db 0x148c03685e5072e)) (q (w 0x51c40485170cde 0x1b60998885110e 0x2772099c66f1299 0x6ec0a3c8271572) (w 0x9ae7218826845b 0x33aa02dc05b1bcd 0x21c42954285859a 0x39a40af88430f26))))) (q (q (q (q (w 0x15ac22a88870f92 0x9ac52288091112 0x1b443b800710f2 0x229410087aa851b) (w 0x50c0b68df101e6 0xa9e3f4806d10ee 0x167c19f88db1149 0x1c3c1798c0f12f6)) (q (w 0x11f4306867d1112 0x37c4100837c8583 0x28c047882708a2 0x1b443b80210736) (w 0xb06160879a859b 0xa444a84690919 0x5cc47f807f0ab6 0x1241db8a3d06a6))) (q (q (w 0x19cc03688771086 0xb3416042d38e0a 0x39a415382d30b3a 0x11244438b450ef6) (w 0x159c2b587c909ca 0xa343f48a15164e 0x2914404800710f2 0x1b443b88810cfa)) (q (w 0xa362b0826b1112 0xa34442872d110d 0x2292146c26b1112 0x3a9443d42a78402) (w 0xa361358889051a 0x6b2160c36b1d75 0x2212051c0a30262 0x1b443b80570bce)))) (q (q (q (w 0x11ec0ca89ac859b 0x1b1430688ff04ee 0x15c372859d1952 0x210c13a858913e2) (w 0xb343b084f50566 0x2024146887f0bb6 0x1b443b887b148a 0x1e6c1c98892832b)) (q (w 0x11cc25a842107a2 0x176c2c488431b72 0x221a169c3b50cee 0x21fc16682d3032a) (w 0x27dc4444195851a 0x1304413831b0a72 0x19dc2c4852708f6 0xb4c43d83b50ec2))) (q (q (w 0x210c3728274851b 0x16244f888ff0a86 0x13d415985db00ae 0x65414682d30ec2) (w 0xd8c36a4275910e 0xa3602b856115e6 0x9c2166c0f3060d 0xa8e30c86210546)) (q (w 0x1cf4322876d0d41 0x9c2169cbe90d72 0x2262138c98f0532 0xa1416982a313c6) (w 0x14fc2a3861906da 0x6542c68881104e 0x9d613a887f0942 0x2ae43208af906f5))))))))) (q (q (q (q (q (q (q (q (w 0xd3a14cc4470322 0x1f9c443860b07c2 0xa641cd8661075e 0x19cc32e847b1086) (w 0x65429382751112 0x24c0b887e88547 0x12e41e9814300de 0x149c1cd82990546)) (q (w 0x19744448673032a 0xe0214cc27508f6 0x210c23e82990d3a 0xa9a14cc1950a4e) (w 0x1fa40b680f30212 0x1e6c0a1806d10ee 0xa64667892b1be6 0x222433981950a4e))) (q (q (w 0x149c14c84e704ea 0x192c2e14195832a 0x27ac228848902e2 0x1dec2478107147a) (w 0x16dc443427587d2 0x1e220cac06d032a 0x1eac05a4299862a 0x58426040b58e1e)) (q (w 0x652151c67b08fa 0xd6c1cf42a78d1e 0x198428e879b0836 0x139c438869d1be6) (w 0x147c2db880902be 0x123a16dc06d032a 0xb6c3f48d4b164e 0x22045228527084e)))) (q (q (q (w 0x21dc153888909c6 0x20240368561032a 0xb6e0ca84e30ada 0x17bc67983f70f35) (w 0x19cc3f388ff0d96 0x210c2db85050a32 0x49e093819500da 0x1fa2181c7a50329)) (q (w 0x11542fe87c90f6e 0x109c4218881164e 0x654271856d0ace 0x1b443b82db0606) (w 0x209c2968274861f 0x220409387e9164e 0x159c2b684270b1a 0x1b443b819509c6))) (q (q (w 0x2d2093c0af10fe 0x106c20a839f093a 0xd2466b851b0cb6 0x2bc33a867d0dce) (w 0xc0c18781270f46 0xa9c4448561032a 0x21e205ac2db00da 0x65427180b50e36)) (q (w 0x221c36d878c816b 0xa9c44480b5110a 0x1b40638876816b 0x17943368db6824f) (w 0x23fc51084be84eb 0x144428684fd1a96 0x6540368877110e 0x2d443d812710f2))))) (q (q (q (q (w 0x144444342a78fd2 0x1e6c1cd8cfa85b7 0x23fc22c84bf02b2 0x210c28684fd03ae) (w 0x21ec15389a5032a 0x221c0938879016a 0x21f41d28b94816b 0x222454a887f016a)) (q (w 0x71c3cd86830da6 0x221a0acc1b902be 0x2e841e984170d56 0x224569853d0f72) (w 0xb6c0ac83b702ba 0x656413824302b3 0xe8418e86c311fd 0x159c63585270f92))) (q (q (w 0x90e1da8c451086 0x161a153c15f038d 0x91c3328035044a 0xa9c3cd83a102ba) (w 0x210c0ca8889110e 0x313c61540358d06 0x91e05a806d0d96 0x91c1d28a0f1261)) (q (w 0x21ec43f887d054e 0x654444867302b2 0xb6e01a80b50bda 0x25741db8c7d0cbd) (w 0x7643e4809907ae 0x2efc5da8c65070a 0x56443d80b510fa 0x1e6c23e83828607)))) (q (q (q (w 0x149c1538247076e 0x19cc43f830305b6 0x2d42f681951112 0x19fc3544035806a) (w 0x57434f82470a7a 0x6b463e8125076e 0x221c33680b50012 0x14043564195806a)) (q (w 0xd601a8887032a 0x31941b2853712ad 0x139457982c3142a 0x2d443e84550ada) (w 0x209c3e4806d10ee 0x21ec01a8195836e 0x65443d403582b2 0x210c221419582b2))) (q (q (w 0xd4443828b075e 0x2bf41d1879a848f 0x277415d8ab90322 0xebc36582471112) (w 0x19b414585050a32 0xd405a806d110e 0xebc1e34195832a 0x90c44385ed0516)) (q (w 0x17e4444856d088e 0x2d40368881032a 0xd4271815910f6 0x69c16b4035904e) (w 0xf1c2f6867d0992 0x13fc06887e7063a 0x2d403688430a1e 0x221a068c555006a)))))) (q (q (q (q (q (w 0x155406885770dba 0x11cc739888681a3 0xd0c4ab40d181a2 0x190c32088bd054a) (w 0xd1a0acc56b06f6 0x50c1da8df10b16 0x64423d8871188a 0x139444381591572)) (q (w 0x21ec05a887d0ada 0x1fa4036887701a2 0x5020acc447006a 0xc2a0c8c8870ab6) (w 0xa64431419581e6 0x2cbc0c88c911af6 0x64602b88870db6 0x1b418e85ed1861))) (q (q (w 0x90e1d783eb016a 0x76435086331769 0x3cc51e88a50eea 0x22042b6848f0bfa) (w 0x21dc2c285cd164e 0x1fa405a887d00da 0x5b41d58ae0848f 0x1d2c39d8a3d0eda)) (q (w 0x173412384e51526 0x2d443e88810b0a 0x1b443b8b270942 0x1782123c4230fd2) (w 0x13e413b88a503f6 0xfa44b48e3b0682 0x2e4162882716a6 0x8141bd87c90176)))) (q (q (q (w 0x18a41b1828d088a 0x2204123887f09a2 0x2c9c0ac86731086 0x21ec03688770322) (w 0xfcc1f5803501a2 0x209a05cc3af0846 0x139431f856b0a52 0xdc40b98575009a)) (q (w 0x220408485931be2 0x21dc59380b510fa 0x10c43a540bb80da 0x18fc37f856b0c76) (w 0x13406b84e500fe 0x2c9c0b681730aea 0x9bc1348a3081af 0x3404783ef032e))) (q (q (w 0xa441038613001e 0x35c07988a50356 0x1aac3e486010012 0x1a4c05c828b1b3e) (w 0x1b443b887d1102 0x21ec0ac80b50176 0x2601a87e901a2 0x3cc2438be11149)) (q (w 0xa2c355860101ae 0x149c2ad8d9f0ace 0x2ec44386930012 0x21f444080d110f6) (w 0x1fa40368877016a 0x220410c8009806a 0x2ae422386be801b 0x8b429382630af2))))) (q (q (q (q (w 0x187c34687ac801f 0x1aec0188915170e 0x209c1b682050d7a 0x14440078bc90582) (w 0x2224006887b110e 0x2d443e88810012 0x260cc806d10ee 0x1a52006c10f05e9)) (q (w 0x2603688770012 0x221c26f835b065d 0x24404812710f2 0x218c645872c801f) (w 0x19b402b86db109e 0x1b429385391112 0x221c09388790012 0xd6413800f10f6))) (q (q (w 0x20240368a4510ed 0x3c43d80350012 0xe9470c89f8801f 0x17b41ed8e5f070a) (w 0x21f4036887710fe 0x2640078447016a 0x2e61da8d6a806b 0x17645228527006a)) (q (w 0x15b422a84490f92 0x2024036887709da 0xd609388790012 0x2e5430c842b04d9) (w 0x1614135827b07f2 0x49c05a887d1102 0xd5c16287428177 0x12245fe89f9122a)))) (q (q (q (w 0x209c1c2836d13ba 0x21fc6dc847305f2 0x21dc05a887d0176 0x21ec004880900da) (w 0x2d60938879006a 0x50c234894f10fd 0x352c0b6848b0176 0x1b443b80b50fd2)) (q (w 0x2d609388790012 0x49c43c84370485 0x7542bb400f801e 0x1b74739800f08e6) (w 0x22242aa88870e12 0x21e401a887b016a 0x39cc11c400f824e 0x21fa05ac5550dba))) (q (q (w 0x22242398db90176 0x3c2718887016a 0x49c43c803510f6 0x35e0a3888881a3) (w 0x6f43f48d4b02d9 0xed425c814301ae 0x22242bc80bb10fe 0x1b443b8887016a)) (q (w 0x21ec00784e30012 0x3440938879006a 0x8145e586bc8177 0x2f24160882706da) (w 0x2d444480bb0a4e 0x138c27484f1110e 0x1b443b8881001e 0x49c43c80091012))))))) (q (q (q (q (q (q (w 0x752004c03510f6 0x153c43a400f89fa 0x1b60978936806b 0x180c05dc6f907f5) (w 0x3462cd85990052 0x1aa206bc15d12b1 0x2fca087c6a716f6 0x22c2093cda10dea)) (q (w 0x1cfc2a081ef0f56 0x186402a414785d6 0x646119800882b3 0x6ae461803d11a5) (w 0x49a0eac3b501fd 0xfcc28e41fb96ce 0x1c84469421987d6 0x38a2116c00914aa))) (q (q (w 0x139467e84490eee 0x159a119c61909d6 0x90e320844f01da 0x186400482d11196) (w 0x2e52123c0571192 0x84439e876d0756 0x169446389fd03ca 0x15ac1b3836b0892)) (q (w 0x2411982d106f6 0x9ae46580571192 0x91c135856319f9 0x15c46486190012) (w 0x35ec3d286a8848f 0x304c300863d0c2e 0x91c46986930db6 0x24168822d065e)))) (q (q (q (w 0x212474c88c6845b 0x1fc408482670c02 0x19bc004867d0186 0x30e11688c50dc2) (w 0x91e11686a51189 0x241238849118d 0x30c4598eb901e6 0x99a061c22d118a)) (q (w 0x1b8406182478c02 0x2502061c22d118a 0x30c11688c50dc2 0x8b636d80c39aba) (w 0x9ae0e581650d2d 0x15c4648c6f105d 0x1b84462822d11a6 0xc03f40c38186))) (q (q (w 0x38ec5a2407f82aa 0x94e1298008845b 0x9b620b841107a5 0x246a146c11b05dd) (w 0xbec45a429982be 0x21e0438008854f 0xe2160c2eb0989 0x93c00440398252)) (q (w 0xb5e34183e4849f 0xb6e0af832d0ee1 0x11d466e80e50fcd 0xaf471d40e5876e) (w 0xbd620185f085df 0xdac1bc8af50c82 0xbee30c815915d2 0x1cd4181c1e1127d))))) (q (q (q (q (w 0x8da187c7410be2 0x106c5fc4215842a 0x3a3435386a909aa 0xd0646886931662) (w 0xd1619582eb0a81 0x7c44586470789 0x1a2c003815702b6 0x8341b18158803f)) (q (w 0x22421a4c6c70e3e 0xc421a7c8110056 0x2c0c194436f9912 0x13e40cb834b04d2) (w 0xbac39c81a9023e 0x20f42888caa823f 0x19ec1de41978376 0x14440dd80a30f56))) (q (q (w 0xcac40241a9907a 0x2a439c811f09f2 0x1eac0cb81a91d7e 0x19ec17581bb0146) (w 0x20aa051c83d0a22 0xcac40283451266 0xd8c5f640a985d6 0x1ec1bd8171046a)) (q (w 0x1f0c16a80a90012 0x28e33d82eb0146 0xca418581431a75 0x2c7c11a81d9041a) (w 0xdec1b182eb00f6 0x327441640a985a2 0x47e0a187ab1ca6 0x35409d804307a5)))) (q (q (q (w 0x119400d830b076a 0x1e40ec88350dea 0x8c417d806f00ea 0x47c194820d046a) (w 0x2a41b388e70f86 0xbac1bd835d06c6 0x19ec41e883702ce 0x2416880a31006)) (q (w 0x25fc2ae40438656 0xb44021883f0153 0x10e41e832b0012 0x1c3c4aa82910e7d) (w 0x2209dc6dd0aba 0xdec41a82d10b1e 0x1c7c106836302b2 0x20fc33d811f0d8e))) (q (q (w 0x28c40180430276 0x1eac2c74043907a 0x128427d8009068a 0x20fc3d583488147) (w 0x19ec4128147068a 0xd8c3d5871e823f 0x24168837b0a82 0xbac0518835023e)) (q (w 0x2c3400440a38cf6 0x1dac22483aa823f 0x1d64393824109de 0xa0403a82fb03da) (w 0x16341188235004e 0xb441bd834302ea 0x5b41008194828f 0x83468e81430f56)))))) (q (q (q (q (q (w 0x20d41bd8363028e 0x24168817509f6 0x10c41880a30656 0x10e41b82eb0942) (w 0x20fc4188d57166d 0xcbc49d8c89106a 0xc5c3da883b00ae 0x10e41e8043105e)) (q (w 0x2d2a051cba30e81 0x185c67541478d26 0x149c29686d912d2 0x15b4224844f0ace) (w 0x15642ad801c832b 0x25a45a28b88832f 0x1aaa0d4c3591c76 0x17e441641ed9616))) (q (q (w 0x145c03e4241916a 0x9a6204856c80fb 0x154217dc0c70d81 0x1e6436f43458aaa) (w 0xb0619682c08693 0x213a0e2c1b70389 0x19c40f4434b8ce6 0xd9e285826283d3)) (q (w 0xdba18ec55b0639 0xcb42fa436f89be 0xdce19687ca86e3 0xac2046c3350119) (w 0x441d042b1865a 0xdfe2f9895a86fb 0x39a1c1c66f0d35 0x4442f40e781d2)))) (q (q (q (w 0x9ce139872881d3 0x9c21cec0110a25 0x15c36a4271853a 0x2060db8080853b) (w 0x1732083c1070711 0x1e2c45843898b0a 0xb6616c8008873f 0x220f8c1f10011)) (q (w 0x17ac00441ef83de 0xe8e2ee80088743 0x221d9c5e90011 0xccc00443c38bc6) (w 0x25e04b80088667 0x2204dc09b0011 0x244004409d813a 0x20e04180088123))) (q (q (w 0x22045c08b0011 0xcc400441f583ea 0xcae19580088663 0x2210bc2170011) (w 0x874004421f843e 0x7ce0f98008843b 0x220fcc1f90011 0x86c0044095812a)) (q (w 0x92612480088437 0x22128c2510011 0x8a41134009849a 0x81e1148206844f) (w 0x822101c2290405 0x8a416f42098452 0xb7e11485ec849b 0x80a114c229067d))))) (q (q (q (q (w 0xcfe2d485ad0522 0xf5a1e3c21d0ba5 0x86c08643cd813a 0x5e4129410d86b6) (w 0x19e41e3417982ee 0xf3e7228126878f 0x23421e8c5f91079 0x3b521eac83d144e)) (q (w 0x10141c743d78c9e 0x27412743e1891a 0x42c1c343e98662 0x2eb41518329087e) (w 0x174c331899507ca 0xa8e425867b076a 0xe1e47e83d11211 0x1c3c18a81f1049d))) (q (q (w 0xcaa0f8c0950216 0xca419081431be2 0x198c460838703e2 0x174c33080e10ffe) (w 0x2cc425867b076a 0x2ce42583b50546 0x7c65e7804f1c45 0xa8e33d83311c35)) (q (w 0x3e607c86fd0de9 0xe1e245864f1be9 0x216a1f7c6010b39 0xfc61f983eb10d2) (w 0xfce73488450f25 0xd21fbc21b1099 0x2fec25140358aa6 0xfee23a85171302)))) (q (q (q (w 0xffe1b483650351 0xf9216ec06f05b9 0x101670f818702b6 0x10463ff802b0fdd) (w 0x1284011802b0691 0xd8c33182ca8827 0x67c0a1831f064a 0xf920cfc679043a)) (q (w 0x58c18f42cb8232 0x25c0c344158436 0x60c69782ca882f 0xf92165c15f030e) (w 0xae421b8421185e 0x19dc27a85db0b12 0x2f6405d42b9876a 0x14402c816e8177))) (q (q (w 0x240c10587ba80a3 0xbcc26d87e680b3 0x12ec3dd8c830b16 0xe641c885450716) (w 0x11d45fd867b10ae 0x106e3ce8ca68833 0x106c62285030325 0x55c1f24193895a)) (q (w 0xdd4113415b82b6 0x1a0c179825512f6 0x24c04e808907ca 0x7b2210c15f030a) (w 0xe6c1458def0c16 0x35436c87bb0ab6 0x1cc46f86f50d26 0x6040db87d31d4e)))))))) (q (q (q (q (q (q (q (w 0x23540ec81df00de 0x8c411a82970566 0x83418982271456 0x57c438867311b2) (w 0x1ce210833105a2 0x11c6f0828b11bd 0x37bc0be83950156 0xbcc5aa886d0f76)) (q (w 0x9bc1ba82ed0cca 0x1cc210815f10e2 0x37bc14587c681ab 0x19941788b5504ee) (w 0xdec1b188df05da 0x57c438867d10ae 0x19842eb84b882fb 0x19cc07083b50cca))) (q (q (w 0x3540be41d982be 0x108419882d103b2 0x1b9c207859c81ab 0xe5413686d105f2) (w 0x2046168def0b8e 0xc743dd865d0632 0x1cc34180e1076a 0x19f442b80d50626)) (q (w 0x10840af88710ce6 0x1b9c145859c80e7 0x894189862f0da2 0x251206ac67d0442) (w 0x9b406a84b1017a 0x1994040855b1bde 0xedc044869d0cba 0x1084039801517f6)))) (q (q (q (w 0x19cc42b815f10e2 0xe4c4ed85ae80e7 0x86c11282df05a2 0x12f4330867d041a) (w 0x644c4826d0ce6 0x57443884b90ab6 0x33a2040c3b70112 0x76405e82df08c2)) (q (w 0x19f44c4855b064e 0x156c00c8673097a 0x25141db88710972 0x22d205ec15d0112) (w 0x35607981091b32 0x12e20bec69d044d 0x215c3f38def0ab6 0x22c1f241ed90e2))) (q (q (w 0x1b6c7514095812a 0xe0c1f242218446 0x237a137c66508f2 0x89c6d186c9028e) (w 0x248c48d871f00c6 0x7b41f58673065a 0x26520a3cdab02be 0x172a0f6c3b9043e)) (q (w 0xbb61d1858903f2 0x300202cc41900b1 0x96c12c8527041a 0x8744d542598c32) (w 0x96e198815f01c2 0x31b217cc97507ed 0x38ac2024313894a 0x4ac0fa830c864f))))) (q (q (q (q (w 0x2fec02e805886eb 0x198419f405988ea 0xc8c1578226867f 0xabe179816104aa) (w 0xc7c192863504a1 0xc7c10b82768707 0x85e458899705e2 0x237a13bc3a114dd)) (q (w 0x218447042f18e42 0x15c46b883105e2 0x195446f42f1866a 0xbc446e83938942) (w 0xe0e1c1824e85e3 0x17941cb833f092d 0x10660ba8336881f 0x24e2211c371126d))) (q (q (w 0x7a60f48427801e 0x4405a81d71b09 0x29c16c82948853 0x244440940a783e6) (w 0x2bcc1b1835b082a 0x16fa20ac3310fa6 0x1b2410684c1074a 0x19842c180d90546)) (q (w 0x57c19886730cc6 0x18340f985aa81b3 0xbcc23e8c0e83e7 0x21c04883e485e7) (w 0x2e7c03180ca810f 0xb641298251051e 0x7bc39f4063812e 0x86c04182488123)))) (q (q (q (w 0x10bc37a87cc8107 0x86c0b186c68197 0xcac04842538656 0x10c61b187cc8123) (w 0x43a219c2f11189 0x43e34980910322 0x20e20d4c3550351 0x131c68f444384fa)) (q (w 0x1c240af8788888b 0x6cc0c34459867a 0x1b4c043833102be 0x119e1988e408367) (w 0x1c2428884370af9 0x10de2aa86dd067a 0x7f2087c6dd021d 0x117400e41fd930a))) (q (q (w 0x2a5c257445d88c6 0xf92231c6750d26 0x108408c812505f2 0xd545e642f98662) (w 0xecc106881515d2 0xb645a981790492 0x4fc3e08ed10082 0x108406c82f31b3e)) (q (w 0xcc40af821704f2 0xbe440f8693164e 0xd6c04e84670022 0xdec16281a88083) (w 0x200c1b18b5301b3 0x205c5938041114e 0x19cc1ad82f9103e 0xcc40af821704ca)))))) (q (q (q (q (q (w 0x6dc20a40418022 0xcc421080411b56 0x12840e7809d08ce 0x4fe136859c8083) (w 0x1f320bcc4491711 0x6a60bc877707fe 0x27aa132cb53164e 0xfe42e08641084a)) (q (w 0x1f3213cc75906f2 0x2f3413c8af30c62 0x11bc37e848d09ca 0x2c9c083804d16c2) (w 0xd546f8817306b2 0x99441a87e312fa 0xb546e54279839e 0x1284357827885e7))) (q (q (w 0x2bcc6f242798082 0x2de4083804d085e 0x5cc0b683ff86b2 0x24a43f98831082b) (w 0x10425081cf04f2 0x379416187408083 0x9e65bc814908a2 0x13ac017818d03d5)) (q (w 0x1052017c48b091a 0x9943f1418d8212 0x10421481b2882b 0x138c4968c1c8367) (w 0xcf405a85110816 0x63441e440b8ce6 0x102c3ff84a1039e 0x293a020c0410366)))) (q (q (q (w 0x356a0d9c01105f2 0x9c1d582f9901a 0x1d9421787350ede 0x1cd417c440b8292) (w 0x1dcc3a080270756 0x2bcc3e682c51bca 0x5140a4840b06f6 0xd541ac817302da)) (q (w 0x14b40c742f982f2 0x5c402581b5035e 0x1f3439186f50292 0x6c626581b0836b) (w 0x16d432184f30ac6 0x1e7c0b883890096 0x11b421781950dde 0xd8c1bc83690eca))) (q (q (w 0xbe407b8105036a 0x1a4c1ac8355105a 0x22e41ad86730942 0x6cc3f788c11176) (w 0x2d20d9c041116a 0x1041ad88c1148e 0x99441740418366 0x231400388cb0367)) (q (w 0x10417cc007036b 0xcc455b84048817 0x20ba202c1b9013a 0x243a0c6c7f1031a) (w 0x109633e840506b6 0x102c00388cb031a 0x50c0c4418d8082 0x31a403186fb042e))))) (q (q (q (q (w 0x6dc0cc833118fe 0x293c1d988bb105a 0x1f3c45c81210022 0x18e46086931b3e) (w 0x22da053c60d014d 0x434192406380c6 0x11140a182e302fe 0x1f3c37d81b70312)) (q (w 0x20b463f8a4918d2 0x161404e88bb0332 0x43619886750242 0x20b41538365013d) (w 0x293a04fc8b51176 0x22e403188b5021a 0x63402088b3116a 0x31a420080ea80c7))) (q (q (w 0x486416810d98fe 0x1fbc45988bb1172 0x1040c688b500c6 0x18c020842480c7) (w 0x9407b8c5682ff 0xea40a58e051422 0x1b7445d8463105a 0x1fbc45c88b31182)) (q (w 0x18c020818d02fe 0xe241d58d5a8083 0x15043d540638b0a 0xbac19580911162) (w 0x636008804102ff 0x303c1468ed9146d 0xcac17586930122 0x1dbc35086171096)))) (q (q (q (w 0x16145a981790ef6 0x7f42c588c7105e 0x2c9c46588c910a6 0x50c166816c83fb) (w 0xcac17580911162 0x214c02081fd0fe2 0x7f60c68007118a 0x36120bfc01102fd)) (q (w 0xb3600886730846 0x7f40c6810f1095 0x86c38b41fd8082 0xea64c28923030a) (w 0x26141d483750789 0xea60fe8041013a 0x2302090c8bb0241 0x1fbc09088b5021e))) (q (q (w 0x22cc45c80410752 0x3aa020c1fd031a 0x20b415380eb9b8e 0x1fca087c8b51176) (w 0x1b740f441218866 0x5cc13c816c831b 0xc744c4801c83d3 0xed41e1809d188a)) (q (w 0x9e620a87f283fb 0x42e338810b0651 0x198c13c81091442 0xf0c10e83c7039e) (w 0x1040fe83b50942 0x1c3c54741fd85f2 0xcc41f482510512 0x9e610e83c3013a))))))) (q (q (q (w 0x12d423e80670701 0x36e41da81d515aa 0x4413c804080cf 0x212c36e842683ab) (w 0xf0c03385891952 0x20ba144c0110082 0x3400388cb03d2 0xa24463835506b2)) (q (w 0x19c0ea87f10212 0x1c00880410786 0x7a60bf806783fa 0x93c186808b02c9) (w 0xc946a8899703de 0xbac195821d04f2 0x10400883c30ce2 0x19e0f4806703fb))) (q (q (w 0x18f422382bb1051 0x167404d86010c76 0x1f3c3d58163017e 0x203c6cf810b00fa) (w 0x26541ad86630c2e 0x8741dd83c717a2 0x230434988b50cfa 0x19c02083b50786)) (w 0xfb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,136354811519096),(3,8120885333),(4,8560081975006121230376),(5,76775866388575340004229286),(6,55531041890309),(7,139103322218702),(8,163),(9,15369674905),(11,16913473761),(12,119860593524871),(13,15101255893),(14,14631420108),(15,68008054787536537946890268),(17,1139537709519003701),(18,1677901829),(21,139102516093015),(23,2028481146425487577725284613660692),(24,4685927909965798080543),(25,8117288054694513655941),(26,9150598493086072537208),(28,8301994201055870820505),(30,16979255381),(31,32040334703962308989009948),(32,1148544363044741160),(33,3489906713),(34,139649050722388),(40,39034340671495),(42,572017632728301606),(43,2040039),(44,1008924528325951540),(45,32039153918680209994088487),(46,1031442526463115316),(47,125908511531060),(48,127557309071495),(49,807225765462293804509336764441),(50,9335047914476721348704),(51,1148534461332889640),(53,9298167940976811319452),(54,14295441460),(57,5172569111054331579527281794351157),(62,77077286110168108004450344),(63,5639163528149288055003540894064646),(64,9408807843331245662329),(65,6789194542829217570856),(67,84122438541352),(69,9195020328),(70,1121513415740956817),(72,11610259496),(74,9799016488),(75,84122371432488),(77,9731907624),(78,10268778536),(79,554661213878401744332931825693),(80,663550369790238791518822400004),(81,262468980142196931473751400473),(83,9335083920729994043432),(84,1148557008301645872),(87,15504023604),(88,515044717463179285298995593348),(89,76170886965419912534736936),(90,1148557008301686999),(91,2150190449655060461316387402489860),(92,127008492937369),(93,2048731366867555096260305450319878),(94,631417127814289992787287810089),(97,139104932773974),(98,1769943792292634630),(99,712789),(100,69825498636367),(101,2150066652930569141743675133444100),(102,9445746396616157536401),(104,30528992885429994849902598),(105,62871743399174749788635270),(106,69219268282609242130817045),(107,122060220342407),(108,32040113293503724849111071),(110,117112150016204),(112,127008023134361),(114,9335052418626105172130),(115,9076816018191837995155),(116,76473118411319672397537488),(117,32040334685967704037515289),(118,4685950429615417294901),(119,120960574529670),(120,118207835963539),(124,14942277077601376845828),(127,1148541614467727558),(131,382835107062423557),(134,3911173667720196775961),(135,8265096164773569658905),(136,1139537164662710374),(137,85770430128156),(138,69825901322327),(139,25389360799403214108672004),(141,84122639949876),(143,2039848),(144,123159664394264),(145,117107988783156),(147,38387305721221424638738438),(149,84122639835188),(151,117108257234996),(152,86321663090740),(153,16712007732),(154,117108525670452),(155,117107988668468),(156,5756068780064155664437),(157,9408979012007084097588),(158,557140121105158535093331165341),(159,76473708684613131806752904),(160,1148557009912324302),(163,631418941535281486090038149161),(168,85772107948056),(169,990909029164490905),(172,69825901084710),(173,10268893316),(178,963853893275656326),(186,8412152194057900466201),(188,6510207007),(190,8486502191232848289833),(191,140202161373224),(196,53332421566486),(197,8707854109071897763973),(198,1148557008704381143),(200,15368355880),(201,9408825884122060963997),(202,347129557624168723107023014847550379638815),(203,140202699579596),(205,633901772900421572850433499272),(206,1315106069458231300),(207,8523224494210546327592),(209,1013422626637553797),(212,3911146642273403838495),(213,1144053407936053374),(216,3468406770652600778766),(217,7895683898440275370037),(218,8265105181868361949237),(226,707149264204210309),(227,720662262310944901),(228,69825498406943),(229,136901949448244),(230,125909182669013),(231,876630),(232,896314743211597958),(233,139104932864219),(234,1148534463480668200),(235,9335065932723656384674),(236,1148544913002250393),(237,38387305874350410112901140),(241,55529900974121),(242,56631627259949),(245,88255274419400942389723140),(246,1071984270166253608),(247,95118829191208),(248,31133566480214698580189191),(249,9335097462319832473640),(250,90718635196456),(251,572013784035155990),(252,125905155432488),(253,314468810312974370004330029074),(254,9408803364468481753128),(255,69219341984059481622904965),(256,125905155432500),(257,774709854475821097),(258,507949),(259,1026915284114505769),(260,1026911433608568873),(261,117111142899764),(265,1121518367436087494),(266,10847144908894574551076),(267,9408668234492180348968),(268,1008927826794635420),(269,11208286248),(270,15503515688),(271,127004801294376),(272,1148554808472608864),(273,16913473632),(275,1035923583015108649),(276,1116994422614433833),(277,572016533216993321),(278,3911146642273739382830),(281,314468810313172556978525216809),(284,1153045214564942042),(285,1144031411797172311),(286,8264843990133075779605),(287,1787975784867209222),(288,1008922873287229524),(289,38387453533895585387946032),(290,959367885968556165),(291,9445746393310508531765),(292,6789194543930004275240),(293,74357498132406382861107335),(294,11879448617),(295,8560118003803140194344),(296,8560118009300832550952),(297,118206560108584),(298,118209849376915),(299,9371959387881565306942),(300,968375085021782119),(301,127008022667304),(302,69826371133471),(303,139650795970704),(304,8560329672983143260247),(305,1013431976714281105),(306,477434892519907359),(307,9445795938960769990709),(308,59929893929037),(309,9187442423491420397620),(310,130305886830728),(311,9187437931436732219524),(312,69825900978223),(313,9408965503957450997947),(314,1139547610292166871),(315,16711360552),(317,69825901404205),(319,463926289976598566),(321,959348643239198744),(322,901165),(325,139103053660317),(326,101165338615860),(329,138553499238544),(332,1108003717578432564),(333,1139528917520195732),(334,9408911461311812714686),(336,1143983580423331863),(337,968371787560853544),(339,1008922871139590228),(340,725163659089059870),(341,1134990674685763605),(342,1031445275242373267),(343,74357424376948685458685993),(344,1040415636562034740),(346,1139532216055480416),(348,1144041314314805394),(350,8523210793),(351,1139528917520195718),(352,127003861770292),(353,3154370577),(355,1031448572636012581),(356,9335079443514820132892),(357,7932928701998010933380),(358,1148541614467260468),(361,2576138398512739563921089086472236),(363,1040449721691324548),(364,97318390079528),(365,9408807846080628858932),(366,8301994186211859808265),(367,1117020816129425449),(368,55531042119757),(370,1107994922492248199),(372,963840146359984214),(373,1466420),(374,1040457422299242536),(375,1842042073696870441),(376,123155570753623),(377,7382769681),(378,4021840612565532917804),(379,175654130839355399),(381,8121049175),(384,544757999374593286346489528452),(385,88859811332358983733592105),(386,117656267792470),(387,101167016345652),(388,828760198978109492),(389,97867541938228),(390,101166076821556),(391,18112881630550205590230593360621830185),(392,1139528367697264668),(393,968356391780409406),(395,139102583947294),(396,950348592085876873),(398,140203236450511),(399,104465954029718),(403,959367886438342792),(405,12415565864),(406,12416393268),(407,16711622708),(408,12416393256),(409,16711622696),(411,16911859736),(412,22542404427784),(413,1117010363385913439),(414,9408979014756534509774),(415,70126147096801533481099305),(416,9445881518898562973782),(418,1148541615004549206),(419,1148557008368713780),(420,1139537163924963430),(421,1153061707776221399),(422,9335160511064878801074),(423,1139528363938881564),(424,311992929939422362203222278174),(425,1148538315932745878),(431,113812608000135),(435,1013431976244519057),(439,9335174021311655804956),(440,9076694389661656850484),(441,9076829513043640238132),(442,828746453001601064),(443,968354193227153432),(446,1040453574142926980),(447,38085258954455229361668140),(449,74357498024303496445100072),(451,3726656680787848798228),(452,56631627030535),(453,1040449725718372514),(454,1459212463857246217),(457,123153423269975),(462,8560320698225723613320),(463,1148519071996018838),(464,16712015912),(465,128108608659496),(473,15638241320),(478,1108009218089869462),(479,138546988638233),(481,15638257704),(484,123709353599109),(486,1044943978355695656),(487,38387305874350410112901138),(488,138546988793953),(490,138552827437081),(491,30226281675577079130800132),(496,97926681156481205154250756),(498,9798992004),(499,1819512526862622749),(500,1044926384022167592),(502,7563894739682481840262),(503,1139547060200767597),(504,9150584977888606601336),(505,347130056125328553926469908298971298799736),(506,9372085527150213128245),(507,7932991765586665070632),(508,6913040431),(509,9335169512216416460920),(511,262468979957702461990992273417),(514,123705595469864),(518,120410818715796),(519,75264081870705449968771113),(520,684613669652955160),(521,9334737114967692730421),(523,6789122479188201316392),(524,9298185887196740223017),(525,117111814070405),(526,76170444162462161612218409),(528,1148536114828746900),(530,68009973514633680527990824),(534,51682885181459),(535,32038858707716388245659652),(536,222114167472181),(537,123159664861280),(539,77078356088885530703691933),(545,655405),(549,53332622827537),(552,1787946096174227460),(556,9408979014756534509721),(558,123709689569425),(559,139103053717710),(563,968361891083649064),(566,1751958533391613983),(569,15101280465),(578,262474421894836715040473759748),(595,7932829618957179732100),(598,140202162692303),(601,32039854985043496313126941),(604,122060220711062),(607,123709488226454),(614,52232909922324),(615,1013422629388877957),(619,1040449723772059783),(620,76775866352537745550262422),(623,1139547610023649464),(624,1567305453124878364),(627,122060220809369),(633,32644797577758419146113068),(634,130857387729111),(635,32039965719555534293139484),(637,8522832658500157775897),(657,139102516387973),(658,117111746961561),(670,138003139313814),(672,101167016222772),(673,9408884439714182652111),(677,1134991228871524484),(678,7637834838364650610821),(686,1148557008301646014),(690,9445746396615687774361),(695,486444288650149893),(696,262472305868968153700064526356),(701,8302025743298712567953),(704,138003005079700),(707,1148522370530853014),(709,15436906723),(712,4501496501875354517541),(713,454917993894682649),(715,9298280535365206507668),(718,1139547061006106844),(720,1139528367697231896),(723,32038674262800797119340550),(738,1044962121102794887),(740,139102919499972),(746,1071984270166909094),(751,968387732492722311),(760,4021840609816753848364),(763,69218862224589580804358277),(764,69826102698015),(765,60479918317645),(767,2150175605558518084886296915075089),(772,1639370194458083372),(787,13503584176538181550126),(789,1139547059529613432),(791,131407076245678),(795,9334624524976001810457),(796,136903425990740),(804,1107989972206665780),(810,1139533865389334624),(812,14647106630234899947538),(820,66498779315106999467942022),(833,127008022667411),(834,64987105338097116107686033),(837,84122774044758),(840,1144051210187161700),(846,14899929223),(848,12027772588649064611918),(849,9371905340287721914396),(850,1139547610292166869),(863,69825364361264),(867,968375086095712308),(870,29139474259987),(873,1148541614467260563),(875,1040449725718012039),(884,213856219611140),(885,436895898602283028),(886,216055242866692),(887,218254266122244),(888,140204713123993),(889,1751958533056086060),(890,222652312633348),(891,3318039),(892,224851335888900),(894,50583239294995),(896,116556286443604),(897,3318025),(899,3318029),(900,1148557009174143191),(901,32039670382477177874800665),(902,32039670450031172285358105),(903,17114325164),(904,1139536064412590180),(905,56631425687559),(906,33551491843369857588731909),(912,140204713124024),(913,3318043),(914,117108995465268),(917,3252517),(918,140204713124060),(920,12349243444),(922,3252519),(923,56631425884201),(926,1769972931565568044),(927,12349374516),(928,1783483730447679532),(930,1819512527466643500),(931,1842030525603495980),(932,139646433157205),(934,16711450676),(935,1013431975707672733),(936,876585),(938,139654017458353),(939,101165606936628),(940,38085074311363110877102110),(941,101164264759348),(944,127008962699430),(945,120960574529683),(946,1783483730783207455),(947,3318085),(951,3252551),(953,3318087),(955,1824016129241759820),(956,224307217989731),(957,1783483732595425356),(958,74356870965632472479989895),(959,262470492295739762520797470745),(960,2150183033198901398153131014127620),(961,9445881507353758130336),(963,3318097),(967,3318109),(971,69825901346886),(972,1139537163924217958),(974,995412629462950021),(976,3285357),(979,1652879343401680972),(981,14429642884),(984,1040455223410811033),(985,1143994578694602878),(986,139096341798942),(988,1013428127349784711),(994,124806919127092),(998,222108462858293),(1011,981902929958592674),(1014,118209849327769),(1027,121504558489631),(1029,1135024214086041652),(1030,54429382639636),(1037,1134986273686233110),(1041,1139534415213011092),(1059,138001058529332),(1061,16913187028),(1062,968382783885197465),(1064,8560316187477793742984),(1066,69825901150270),(1068,117108525670534),(1070,4021840617514677665836),(1072,69825901289503),(1073,77380661434351023514378446),(1074,117112082505861),(1075,9335065928322052685958),(1077,13429720619804935921701),(1078,5903665252851260752018),(1079,9408979014756534509753),(1080,140202431144086),(1081,123709353992340),(1089,140204712927389),(1094,963886878691368984),(1095,1144030862041358423),(1099,262472608248033043142503153692),(1101,688320654854710392780750913542),(1102,11953954086056383250441),(1103,136903425425432),(1104,1116976830361927800),(1105,1139527817807241268),(1108,140754468700371),(1109,8301863579623105798196),(1118,6375989296),(1138,125906430828596),(1139,1819524075560099884),(1144,32038489714280971536220164),(1153,118211795263540),(1158,76473782579684614331105333),(1160,8264848494286016135264),(1163,954848892909838389),(1166,1143983578074546200),(1167,76473819184907197804101684),(1168,10537345076),(1169,1148509174713466932),(1170,138548666359831),(1171,463924093772226582),(1175,1438954134037080383492),(1177,101165607051316),(1181,140204713123892),(1182,140204712927452),(1185,5756068781163868618805),(1186,7932847631706153353351),(1187,117110337593396),(1189,1116968032187777040),(1193,12027849149842931236942),(1195,4021845121114304888878),(1199,121510330744989),(1200,238718270792998917),(1201,1139548151188422704),(1204,32039854985043497118449708),(1210,968383332164452484),(1212,120960709206164),(1214,684593876161511445),(1215,1564720),(1217,16912711733),(1225,117111746961555),(1226,1071984270166769830),(1227,140200551743650),(1231,7248404528),(1232,140754468700269),(1234,1031448024155627655),(1239,136345281011742),(1240,50033617788953),(1243,140204712927445),(1245,1116958684124225559),(1246,67623522172948),(1252,720660063086346385),(1262,8523218975),(1264,1148557008704381135),(1270,119860459266183),(1272,1139538264443338957),(1273,463926291520200745),(1274,69825498578975),(1278,454892702644117542),(1279,1013398437112283152),(1286,507945),(1288,47830836387848),(1290,6510329873),(1295,22541666271249),(1299,69824827088921),(1301,55528894308390),(1303,382835108740366361),(1307,9408965508355497230498),(1308,108307600261140),(1309,69825297104947),(1314,53332622876701),(1315,1139534415614607388),(1319,116558702215221),(1320,117656267702320),(1322,117656267702313),(1325,1126035161941188755),(1326,9999425558),(1327,10134659097),(1328,8523161631),(1329,1564713),(1331,9445881522749001547966),(1332,117658213859381),(1333,101159297933335),(1334,139648446742581),(1335,16712007833),(1336,1108007568553975958),(1338,69825296998447),(1341,15905701936),(1342,69825095983126),(1343,141304358969440),(1349,17047216301),(1354,14430027923),(1355,954810955395702807),(1366,69825901404198),(1368,1153060607928934560),(1375,116011832107030),(1378,1035944471051493460),(1386,1148541614467629206),(1389,1143993478645424169),(1399,1148541614467727510),(1401,507921),(1402,69826236964912),(1405,9076626837864524267571),(1407,8117310574342186369157),(1408,56631627399206),(1410,1823973793681547270),(1415,8560018917463640047748),(1423,22542404493329),(1427,6510256205),(1430,9408965508355497582782),(1433,116556756058160),(1435,828732157337518167),(1440,9076838537839242789014),(1442,1837526928593731665),(1443,123315119569141137683497041),(1444,139104060407987),(1448,22541934731269),(1449,53332421550111),(1452,139102516822221),(1454,116556756058153),(1456,3172975101312455720964),(1458,454892702778163205),(1459,463893304023654407),(1461,53332421550148),(1463,69825498669141),(1464,1153061709319626942),(1472,127008492937429),(1473,136347965653033),(1474,139654620708912),(1475,3910970980995202121756),(1478,123153825923113),(1482,69825901404230),(1489,1787975784061984793),(1494,138552894742660),(1495,9408979023553500029150),(1497,46731995848709),(1498,59380540940324),(1501,56631426293839),(1502,1459212464192790532),(1505,2150165702038093121361511979204612),(1506,9224480048822248685746),(1507,8523702366),(1508,8523595835),(1511,56631627014151),(1516,454889953395154949),(1517,127008023158934),(1522,3221610527),(1529,1819524075560017961),(1531,8523218991),(1533,14430126215),(1537,1044962121573073032),(1544,14942434715138039472204),(1547,110621361560689984376537134),(1555,127008492937366),(1559,127557309087877),(1561,8117490718327281189009),(1566,1643868844672458756),(1573,1139547611433017528),(1586,7248551953),(1588,53332488675359),(1595,1139548160047939757),(1597,139102516387987),(1599,53332153073695),(1601,1108003720128938134),(1604,1139547610023633080),(1607,125908847091925),(1609,125908847075538),(1610,1153060608667295957),(1613,120960574963845),(1615,29139004497942),(1618,12839352759550854438940),(1619,120960574529669),(1623,1031438677165801605),(1627,125908377288852),(1629,1139548160517644445),(1633,1108003719927685270),(1636,117112082899092),(1637,4161085457),(1639,1108007568553951367),(1641,1819512527131123753),(1643,77380661420849021262217422),(1646,139102651064525),(1647,1139527817807241369),(1648,1139528917520195737),(1654,125908847075476),(1658,1013428127551135879),(1662,7382630441),(1663,13503584176538181550119),(1664,62871706577752443885592712),(1668,9335061429123893952540),(1669,1108007568822427798),(1670,382851052867067941),(1675,1107983376009314352),(1676,238717171281338376),(1678,968378385436033174),(1682,1148557009039925468),(1690,16711983257),(1694,83571406872600),(1698,959381083127947397),(1700,6789203551128319410278),(1704,1040435979876712614),(1709,10847149439983603220486),(1716,139104060408019),(1717,122060220711065),(1724,1459226208289464324),(1726,69825498677279),(1727,1139548160517742749),(1730,1148541614467629209),(1732,1148519071995838512),(1734,136349911810101),(1737,22541666254865),(1740,125908511531156),(1743,139104998924305),(1744,29139809804293),(1746,1031445275242807444),(1749,123155772080181),(1755,1139547611433074913),(1756,127008694296791),(1760,314468810017979606455237853228),(1763,6510329933),(1766,56631627538511),(1768,1144037465621504206),(1771,423386199231815687),(1776,8117549279416625111173),(1777,885524789128048197636),(1779,32038674249289998237229062),(1784,46732801155094),(1785,14899929235),(1786,454892702778335252),(1790,1153060608667254963),(1792,9335169515514951745656),(1793,122060220833945),(1794,47830836387860),(1798,120960574496901),(1803,8523079697),(1810,136904567349432),(1812,222109872504885),(1821,224857241853998),(1822,7933059319581075726472),(1825,69825901346847),(1826,47831507476487),(1828,454892702644117512),(1830,1062975419496824969),(1835,1067408640581115924),(1837,32040113307019472607289390),(1839,1044949476048052369),(1842,1067408641587847209),(1844,1139536613564719249),(1846,454917444138770437),(1848,8523726907),(1849,140204712927451),(1855,7248412713),(1862,9445881522749001294014),(1863,126454307012661),(1865,9335115471763895337054),(1867,77380587498685011130130452),(1868,140754200477925),(1875,222108462784558),(1882,1116976830026424440),(1884,1139547610023633044),(1888,1071984270166843558),(1889,56631627382820),(1890,1153060609606852781),(1894,626473226154834510923420565649),(1896,725163654659670032),(1899,139104060399773),(1901,130299040931876),(1902,9408979025193706758180)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752164 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22cc2d981d50825 0x212c020806700fa 0x2d4459407d80fa 0x16cc20989e1001e) (w 0x19c0ea807d0082 0x5fc033c0671182 0x1f403381fc80fb 0x1f6669837a80cf)) (q (w 0xe540558de1008d 0xc641f6851904e6 0x1a743f383af12ea 0x446f984b90976) (w 0x57c43886730d26 0x2ae0e78264808f 0xfe442e40bf807a 0x1394224875909e6))) (q (q (w 0x159c2b5835906aa 0xb4401e81cf06f6 0x58e16f88508217 0x156c00e83fd0215) (w 0x1abc40180470a4e 0x19c1ad815f10e2 0x11e05f8835017e 0x11bc45e84cd0f01)) (q (w 0x2dc5b0810b1456 0x37c4593835900ea 0x1f8c4be8bb302e6 0xb4401e81cf106a) (w 0x2fc03386af008e 0x244404080bc808f 0x20c2040c14700e6 0x2043f983590e16)))) (q (q (q (w 0x73c033804705a2 0x6cc4624047807a 0xf601e81cf008e 0x73c023c2651079) (w 0x237c01e884b0942 0x68c4c1403d807a 0x444ba87e70103 0x15546c284e708f6)) (q (w 0x2de01e84590da6 0x1b642c382b3044d 0xd6438540bd85ca 0xb4405487ff017f) (w 0xf400381cf00ce 0x2a441e40b7816e 0xf405b806705a2 0x185c123863c8153))) (q (q (w 0x2de36e82d1175e 0x185c31e86011a49 0x3c36e82d114ce 0x19c33a80b70aae) (w 0x265c30882668217 0x1b7405b83450216 0x212c33a80670022 0xf6054803d000e)) (q (w 0x2a636e87830679 0x18f2085c6650179 0xa7430b814787de 0x18a4145417f8cfa) (w 0xf20bfc29d02fe 0x268431e40b98172 0x6ce30b86c50347 0xc3c3d7899f182d))))) (q (q (q (q (w 0xd541ac82d11c76 0x7a60db8c3283ab 0x1cc0ec82251221 0xf4132835b1026) (w 0x4fa039c4a1039e 0xed434180e10632 0x1cc1ad88030516 0x7401e80110cfa)) (q (w 0x1ce05c855b0ab2 0x73c039804711bd 0x128405540478942 0xdec1b1817e80e7) (w 0x20ca055c35b1006 0x1d6427a829f1456 0xdec1aa83590366 0x156400e88030a32))) (q (q (w 0xf435780ab0ab6 0xd6c16884a1039e 0x1ce039883d00ce 0x19c41882d1017d) (w 0x1cc3f984a1039e 0x1d9403e4047808e 0x1e437786f506b2 0x5b40b981450292)) (q (w 0x21c4040801c80e7 0x6341be87b102be 0x1f60238555007a 0x3c30b82d10345) (w 0xf436e89e10e12 0xdea023c067008e 0xd640b68bb3085e 0xaac47e808185a2)))) (q (q (q (w 0x1f403380470ffe 0x1f4023883c80fb 0x16242ed89f0808f 0x1c02381b480fb) (w 0x2e63058d248157 0x13c07e88f11bc5 0x345158e97046e 0xd1405c88c703c2)) (q (w 0xb4400388cb016e 0x3c0b3882f0dba 0x19c44f08067000e 0x11c055803d1096) (w 0x424040882e807b 0x1c465803d0fe2 0x362201ec04700ce 0x11e175832d02be))) (q (q (w 0x2ae01e806705a2 0xda405bc0430fc5 0x185c31e8287170e 0xdec1b18343165a) (w 0x19c3a880ab05a2 0x1d6205cc693007a 0x8643178297032a 0x185c31e86010d56)) (q (w 0xdec1ab8363165a 0x2e40cc84ed06ba 0x1d4416886730d5e 0x182205fc69300ce) (w 0xd841fc87530f42 0x18f42018287170e 0xd0c59686170c82 0x386168837b06c6)))))) (q (q (q (q (q (w 0x1aac27186fd16c1 0x2cb430b863d0c02 0x5cc385836300ea 0x5b45a8835d06f6) (w 0x2fc3f980b90206 0x1d4416880ab0942 0x1fda05cc69300ce 0x5d43fa82a5007e)) (q (w 0x1674300860b0c7a 0x1d4433e856709c6 0xfe168837b0686 0x2c7c05fc99f08ad) (w 0x110c14082870f0a 0x1fcc418870b1746 0x291401f40fd85a2 0x149c0cb83fd01fa))) (q (q (w 0x2ac250803d0172 0x2daa01fc0670ea2 0xa1c42e8609187a 0x2e6320863d0892) (w 0x20f409fcb530efd 0x163459380b90c36 0x1ffc47a81751766 0xb443a8803f11be)) (q (w 0x2ac03384a1007a 0x2c9c0bc813e807f 0xd0c1b481948173 0x8da09fc37b06c6) (w 0x165407d8231125e 0x1f40ba87f50fc2 0x2dac266801d005a 0x159c09f83510986)))) (q (q (q (w 0x180435584e30516 0x112430b86290c7a 0xdec1b18963053a 0x19cc25086af164e) (w 0x1d44168803f0156 0x1a4c01e80671b3e 0xa943d3862681f7 0x13942ce86010c7a)) (q (w 0x159c3a8844909c6 0x19f4168896306f6 0x3ec293819707fa 0xfc2d980670d5e) (w 0x11a45a040fb8d26 0x8f40b6848b0286 0x180435584e30516 0xa7430b86290c7a))) (q (q (w 0xdec1b186930ce6 0x3f20a4c7f305a2 0x52446c819707fa 0x3ec01f80ab00ce) (w 0x128427d803e81f7 0x3ec3ff88df007a 0xc2a01fc0670156 0x7207dc13115fe)) (q (w 0x2a207ecdb9063a 0x4f407f40a9831a 0x3fe2aa865d0d32 0x3fc03380e111e9) (w 0x155401e8011086e 0x66425081cf007e 0x3fc3a780fc81ff 0x5b207ec03f0aaa))))) (q (q (q (q (w 0x2d441ae837b085e 0x19c40f82d10206 0x2ac01f80a90ffe 0x2a607e84a1039e) (w 0x2a4055803d016d 0x2de531855c8153 0x2bbc56a865d0179 0x4ea05ec5550ce6)) (q (w 0xfc01e87ff10de 0x6343ff40fd8156 0x2ae055803f01fa 0x2e8c58f82810ec9) (w 0xb443ee804306f6 0x12840e781bb1106 0x5b40a180bc81fb 0x157440f810305d6))) (q (q (w 0x3f4168837b06c6 0xf401f80a90156 0x133c3d540a980ce 0x740a1817100de) (w 0xed46dc831d0972 0xfc05585550152 0xda413f8968807f 0x231c106817916a6)) (q (w 0xcb41b98321105e 0x2c9c17586751196 0x20ba054c3630686 0xdec05487f10172) (w 0x232c46288c905a2 0xc1a054c067000e 0x13ec3f8832d0562 0x231401e82eb0152)))) (q (q (q (w 0xf60338007007e 0xd8c42586dd0681 0x1c33a82d106f6 0xf601f803d00ce) (w 0x2ac423983450afd 0xb7a01fc6dd1ce6 0x1a140cb8e5f1cd2 0x1f3c2238617165a)) (q (w 0x19f46328e7f0c7a 0x19c01e82d10022 0x227411b40a98d26 0x1d7c3cf85f110d6) (w 0x4fc23683690812 0x2ae168835506b2 0x22ec1b180a9105a 0x19c46086930ce6))) (q (q (w 0x22e41ad880f02be 0x19c168837b007a 0x71411283e48153 0x28543e7868303b2) (w 0x22d41b1817f0a4e 0x57c033803d05a2 0xd6c40780a906f6 0xf446082d1116a)) (q (w 0x1d437740a980ce 0x1cc3b280f71a32 0x1ce1ac8da106f6 0x22ec05487ef105a) (w 0x2a6033803d05a2 0x664734819701c1 0x6840b640bd8d26 0x3861bd842f027e))))))) (q (q (q (q (q (q (w 0x203c5a8835d105a 0x13ec3e788b9017a 0x11c3f78d9f02ea 0x19cc25088bb0152) (w 0x1a4c03382d1116a 0x12e2023c03d1182 0x57c33984e70216 0x11c05b88c08153)) (q (w 0x32ba023c03d00ce 0x27840df82df011e 0x3c28881d7185e 0x39cc01f80b508e6) (w 0x37cc34e83e50942 0x1c5431e40b78aaa 0x12a40a780ab0dea 0x6243a281d51bae))) (q (q (w 0xd641aa836908e2 0x113c1bd835b09ee 0xb446348c7f0892 0x22ec35788c10d26) (w 0x22cc03385330cea 0x20b401e88b5008e 0xda404f40ab807a 0xdec416880f06ba)) (q (w 0x2ac16888b31242 0x27e033803d008e 0x1fbc023810f1165 0x2f0a05ec03d013e) (w 0x20b47028c691362 0x22e405788b717b2 0x258c224844f017a 0x22cc45d82d11c8a)))) (q (q (q (w 0x11c04f87ef116a 0x230434980ab00ce 0x2dc40074047807a 0x1b741bd8363127a) (w 0xf402388c105a2 0x13ac1c7400f80ce 0x123201ec48d1bea 0x57c3244047871e)) (q (w 0x65c07284b680cf 0x4423a867319ba 0xf9404583d2813f 0x82c4af806b12ea) (w 0x4423a8903092e 0x32a055c01d0722 0x2f61ac816d028a 0x1604079816d0ffd))) (q (q (w 0x29c47018cd70286 0xd2c00e83910ce6 0x12b433e809f0dce 0x38f44ba40cb801e) (w 0x57c04e8245097a 0x260a07ec4750662 0x159c271849f0cd2 0x441c8847517f6)) (q (w 0x2ac00e80cb0a4e 0x12b433e86e70696 0x27c46f800f013e 0x7e42fb40ab801e) (w 0x207c64f87fe8197 0x3c00d80aa81ff 0x1f9a055c00f1702 0x106c0c989751326))))) (q (q (q (q (w 0x3fc081c011095a 0x27c53884b70286 0x3c70184750ce6 0x174072841881ff) (w 0x19cc2508ccf096e 0x3fc055800f08ea 0x3c07f80590022 0xf9202ec00f0036)) (q (w 0x33743ff40ab825a 0x149466e898281cb 0x1742ad8559003a 0x156400e80e5001e) (w 0x396007805d0ab6 0xa0c4ba806b0ef9 0x33241058497026a 0x3944818cdd0722))) (q (q (w 0x155400784750ce6 0x1742ad8559003a 0x40c4c140e58022 0x3cc0b68143097a) (w 0x19cc2b384e3093e 0x3374072852708ea 0x156c2ac801d0722 0xf92072c00f00ba)) (q (w 0x4d403589750efa 0xe4466484970416 0x19cc072890319ba 0x742aa800f08ea) (w 0x4402e855b0ab2 0x3c66e88de80d7 0x1ac2ad8559003a 0xbca02ec05d0aaa)))) (q (q (q (w 0x1ae50a8ccb0d6a 0x39633d82af0f65 0x20ea07fc15f0fc5 0x1ddc3e64103823e) (w 0x73c06c81028217 0x14dc72d40d98942 0x40c1b4822d0ad6 0x73c27584e501b2)) (q (w 0xfec45f40d98942 0x47c6c6811f01b2 0x742c580e681b3 0x4e46618cdd191e) (w 0x2412073c4751286 0x200206cc11f01b2 0xfec48241038d46 0x4b61ad881d021f))) (q (q (w 0x4c62b08e570b39 0x741a9831b0699 0x176c03e87610a86 0x1f61da86770b12) (w 0x1ddc08583691d4d 0x42a09cc83b0a6e 0x5b4217856b0892 0x23e40848bb306b2)) (q (w 0x22fc27584e51076 0x23e409c80d9025a 0x4b445f84eb09ca 0x24146708d8c825b) (w 0x4e609687fd117e 0x4ee2b08e650b39 0x1f6474807d0571 0x4e406c84870275)))))) (q (q (q (q (q (w 0x4b43fe868300fa 0x1f209dc4e3120a 0x4ec47986830262 0x1ff448280d909c6) (w 0x272203ec8f3025a 0xe540ff4131836e 0xc641f2801d132e 0xfc40548df30cc2)) (q (w 0x285429384e701ae 0x27cc47481310fb6 0x241c0af869310e2 0x4416885b313ba) (w 0x36407984871076 0x4e4276881d120a 0x35e09687fd00fa 0xfca09dce570d55))) (q (q (w 0x1ddc218413d8022 0x285429385370152 0x4ec474813d0fb6 0x1a4c0af85b311f2) (w 0x241416889dd120e 0x207427584e509c6 0x36403e813909da 0x20ec06b812d0ffa)) (q (w 0x2a65fd82be80fb 0x277441a40d788ea 0xb4439688f7025b 0x15c47a80d909c6) (w 0x1cb4461413980fa 0x4f616884848277 0x11d44bc8bfb10b1 0x4ea0a2c8c1027f)))) (q (q (q (w 0x138c09f413b827e 0x138c0a2813b16ba 0x320a09fc9830277 0xf94336815d076e) (w 0x11d464d8979023a 0x25e464d80e709c6 0x138c336805708ea 0x36409d813f149e)) (q (w 0xda4116413b80fa 0x6a2085c4490216 0x13ac272883d11fa 0x6a4396883e827f) (w 0x138c09f84a1039e 0x8ca09fc4eb09ca 0x4ec09f84a1039e 0x1f609c807d01b2))) (q (q (w 0x137a06cc11111ad 0x1cb447041398666 0x4ee08f84e3171a 0x4fe0af833504b1) (w 0x20ca09dc07d0275 0x5161bd836d04ea 0x62c6fe87ab1a2d 0x2ed410684730c02)) (q (w 0x51400e81e113fa 0x19b40e982390aa6 0x1a420a2c6e105a2 0x5263368db70e5a) (w 0x2d44008b1f0fbd 0x3340a2814903c2 0x11cc2b240cd8dc2 0x33637081d3019a))))) (q (q (q (q (w 0x36409d84df0666 0x4ee02b807d09c6 0x19b402b8015055d 0x1f409d8222802b) (w 0x5161ad88028277 0x29b4168837b06da 0x52627182230e5a 0x5246d581390445)) (q (w 0x2e0c09cc13b00fa 0x1f6c0dd8d008277 0x11cc15d82d51296 0xd62a7803506f6) (w 0xd41318e170fb5 0x20ec1b688dd09c6 0x4ee09d813900fa 0x237409d893d120d))) (q (q (w 0x241409c84e300fa 0x1f609c8d8d0272 0x39a09cc1bd082d 0x25e424b8c9b0716) (w 0x39e008867b08ea 0xf6c01b8a7b0b61 0x2d4c08540378736 0x20ec085cb270ada)) (q (w 0xd6c40e810f117e 0x43e46e88f900fa 0x4ee25f83bd0039 0x219a0a4c011161d) (w 0x443f3414f8022 0x6360088a3682ff 0xc020c9c011123d 0x4418c41958022)))) (q (q (q (w 0x68600884a6832f 0x1a120d1c0110715 0x441b841a98022 0xe600880388367) (w 0x7a0dac01112e9 0x4416d401f8022 0x74e0088216838b 0x3f205bc011016d)) (q (w 0x2bcc3ed40118022 0x20ec1b6803504c6 0x363428880b5120e 0x2e1201ac905021e) (w 0xb444828511016a 0xd66c68035021e 0x92205ac11d010d 0x97c1e0818503a2))) (q (q (w 0xb4412140fd810e 0x746738805a821f 0x84a0eac5110199 0x117c074817f086a) (w 0x2d641cb8c8f0b92 0x47c01a40e988ea 0x7664af80ee83af 0x7e602b8d7d1069)) (q (w 0x73c0fc8619021d 0x4241c3410f8942 0x75c03e810e83f3 0x42c41f410f806a) (w 0x179437180e91186 0x12840e7866d1d32 0x7e446140e98ac2 0xd6c484882101ae)))))))) (q (q (q (q (q (q (q (w 0x43c40080e911da 0x3a601a81d700fa 0x19b474c86e11719 0x444747410f8446) (w 0xb24066411191ae 0x44446a835b102a 0x226a066c03500ae 0x4f4530802d00f2)) (q (w 0x1cf438c86cd13e6 0x7944fe820f0422 0x44406681e106aa 0xb4425081cf00ae) (w 0xd40eb80e9021e 0xb607480350446 0xe1a066c2750ffd 0x83c1088741047e))) (q (q (w 0x1fd41aa81e513fa 0x1fcc00d87ef019a 0x1f4168802d0fee 0xd40eb81cf00ae) (w 0xd2016c0e90942 0x23841118a6d03aa 0x15c074802d11ee 0x20f2016c1d7006a)) (q (w 0x207a066c8c10216 0x27c5fd835b03b2 0x12e2074c4ad08ea 0xebc2ad8e8d062a) (w 0x42c0a088628217 0x15c085c6db0e42 0x73c07480cd0cda 0x29fc74c40cd8942)))) (q (q (q (w 0x22d2074c0cd0cda 0x1c8443788d503f2 0x3a40668057013e 0x1ffa066c0cd0446) (w 0x33402b866d0216 0xd403e81d7005a 0x1f60d484bc805b 0x33601a8d350059)) (q (w 0x15c47b82d10259 0x57c12c40e984ee 0x1aac0d381848217 0xebc661853d032e) (w 0xf2c0c581b4821f 0x43c26c828b003a 0x29bc5da86011dae 0x23b4484882103c2))) (q (q (w 0x1fb400a835b0216 0x19b42b0815f066a 0x2382085c27701d2 0xcd41118c4b027e) (w 0x334074866d0216 0x23d2074c035005a 0xe7a085c0570de2 0x2fec3008665052a)) (q (w 0x8241f2824d176a 0x260c09281a5036e 0x5439088eb03c2 0x57c19a84210fda) (w 0x33407482770216 0x20b200ac035005a 0xe9c5ca402d8212 0x27742d38aac806b))))) (q (q (q (q (w 0x3bc024883b14c2 0xd541ad881d0a2e 0x1447481e511f2 0x8c47989070c56) (w 0x3364828015119e 0x233c47980231209 0x5419d40e9802a 0x249c0c484f68217)) (q (w 0x371c087c56706b6 0x5446788f90216 0x5446789bb0906 0x44606388be8217) (w 0x5446780e90216 0x26dc46e40e98ffa 0x1742066c0cd01d2 0x3a62c4821d0746))) (q (q (w 0x233c08880cd1209 0x7840fd40cd802a 0x474055410b81ee 0x4a429181948157) (w 0x1b94454411d8a2e 0x207445f851719be 0x233c1ad80c7120a 0x4b62b080cd002a)) (q (w 0x20c19282911691 0x74c05582d90436 0x19d470688a1032a 0xd7a041c331013a) (w 0x33a09ec0ab092a 0x10e40c682d9014a 0x22846a2843b087a 0x380422d813d030a)))) (q (q (q (w 0x1a4c198809d0106 0x20c08e81c28107 0x241404e8331064e 0x20e0668561025a) (w 0x54c1c28e651219 0x1a4c1ad881d0a2e 0x144748083120a 0x233c088812d019a)) (q (w 0x1d541284083802a 0x18a476040a587b2 0x21e0ab8086819f 0x31ec09488a110d9) (w 0x54482862b0a46 0x23746c681b9019a 0x1aa2041c0cd0106 0x23aa066c6810ca6))) (q (q (w 0xcfa088c7ff0026 0x17941cb8cb7006e 0x76c079810b102a 0x14c430c856b088e) (w 0x203c08f82d11032 0xde02b8817018e 0x3a6440a81e11db9 0x47c01b88210db6)) (q (w 0x19bc02b8817103e 0x47c0898820806f 0x1f8419a881f0e42 0x544088083006e) (w 0xc9a01bcdab06b6 0xdba04bc1bd012e 0xe84066410b8666 0x15840858222819b)))))) (q (q (q (q (q (w 0x32540f08eda8217 0x42c3378e99102a 0x158411183110dc2 0x20c02b8817002a) (w 0x234201bc35b006e 0xd7c00e40c38186 0x1a343bb410b8b92 0x4b622d801c8227)) (q (w 0x21642b6844700c1 0x20a030c3970b2e 0x49c47b413d823e 0x238c0f086cd0e5a) (w 0x148c077840f0092 0x4fe28b805711de 0xe141c683fd0215 0x1f7c37c89f30ed2))) (q (q (w 0x1b3411b807b00f2 0x12416888ed03c2 0x148c077840f0e5a 0x4fc28b80c703ee) (w 0x76c0b48d1880f3 0xa842988bc705a2 0xdc28b80790e5a 0x4f404180150186)) (q (w 0x1b34068823680f3 0x103c475858503c2 0x31c0778ca70092 0x3be02b88f505a2) (w 0x342030c5e500c1 0x784366823700ea 0x145403088eb0b0a 0x31c01b80ef09c6)))) (q (q (q (w 0x30c02b88f505a2 0x103a030c083002a 0x1e40304075994e 0x4544ab4061827a) (w 0xd44fe8bb5041e 0x238446a81e106aa 0x30c168822100ea 0x145c00a805711ae)) (q (w 0xdc03080830446 0x9bc66f4035827a 0x148c3f1812900c3 0x4f4168803713ba) (w 0x18203ac0350106 0x1cb40cc88010206 0xdc28b80750a46 0x9ba030c083006a))) (q (q (w 0x1d60948499194e 0x138c41e85330ad1 0x2343ee845500ea 0x1ffc04180150186) (w 0xdc01a812100c2 0x225c2b34035802a 0x113c153810e80c3 0x6ac39684e30ada)) (q (w 0xd2445a88bb03ee 0x31c01a88c100ae 0x2a5c00a80830186 0x20c06180c7006a) (w 0x18e42d04075802a 0x31c01a88c100ea 0xd600a80830186 0x1d637085110199))))) (q (q (q (q (w 0x1cb457a8e9711d9 0xb443528c950c02 0x15c2b080d90a22 0x1d475c80f30dc2) (w 0x20c01b8035002e 0x20b453081aa80af 0x31c02b813d0e5a 0xdc28880150186)) (q (w 0x5601a8083002e 0x1f8a01ac67901d1 0x15e3fc80378bf2 0x204203ac79911e9) (w 0x16f203cc81f0056 0x1042041c5bb00b6 0x174464408d800e 0x17446840cd91ee))) (q (q (w 0x87413040e99212 0x20bc02e883e81df 0x231402e88e08207 0x4861388bf6821f) (w 0x4f6465805d1201 0x15e02e80571001 0x1f443eb84f50fa9 0x17c405f8642827f)) (q (w 0x23d406c8816817f 0x34429f889a81b3 0x343268a3b12ae 0x45b2856f03ce) (w 0x1340b9400d8006 0x5062c882fe81a3 0x1752068c0d102d9 0x12c0b841538786)))) (q (q (q (w 0x230a0b4c451035e 0x62646988210536 0xb5450a84550d7d 0x5cc068807e8317) (w 0x3664562407f82da 0x20ca0c6c07511c6 0x63630b818d006a 0x18ea0cac68d1689)) (q (w 0x1d1c2f880ed168e 0x9a431d41a59ce2 0x540c681a5089e 0x8740a9882e831b) (w 0x69e30b883502a7 0x3b435b81950ad5 0x69c73885fb0e8e 0x1fc0798109031a))) (q (q (w 0x38a438186f70316 0x11cc60140ed8bf2 0x23541e18db90317 0x1dda01ac035118e) (w 0x190c270845309a6 0x1ac432881410b26 0xb9c06f80db0d6a 0x1fc0aa82d515e6)) (q (w 0x187c37b870306b6 0x114206dc0d102da 0xd406d836d001a 0x3640b6817300de) (w 0x185c37b835506b6 0x26c09f400d8c3e 0x11340894035806a 0x19040f586030282))))))) (q (q (q (q (q (q (w 0x1dc17380df0c7a 0x1c0c03f815505aa 0x3440b9816d0dee 0x1ae401389bc81b7) (w 0x5cc06d836d08a2 0x20ba06dc72b02da 0x36a089c82d1702 0x1d143a08791001a)) (q (w 0x3607683550e8e 0x1c40b880530141 0x14fc0c7405385aa 0x1d04018807182d2) (w 0xd41b6835505fa 0x1c8c37a805302a6 0x3b406c8e290e0e 0x3408280f706b6))) (q (q (w 0xde453d8e9280a7 0x149c21f82b50d7a 0x185c41e8113105a 0xdb403886bc8143) (w 0x1bd430b8e710142 0x39c43a287410e46 0x41407b80530c2e 0x3b406c800d0212)) (q (w 0x2bcc03f400d86b6 0x1d1437b87030eb2 0x23b402e88c680a7 0x7cc387804480e3) (w 0x1c41d185890012 0xca41b1837b0576 0xbfc406859b05c6 0x99405e80270052)))) (q (q (q (w 0x3440a1806f00a6 0x19e410e816d02e6 0x1c3a004c01506aa 0xe8c2c4800b03e6) (w 0xd40388329056e 0xbfc406859b05c6 0x2f401380770052 0x5cc068814300a6)) (q (w 0xd5433c821d02da 0x3a400a80cd0012 0xf92004c015001a 0x159a005c2ed055a) (w 0x17ec3bb852d0362 0x5c4025800b118e 0xdfc37a84510092 0xd540bc87450e82))) (q (q (w 0x145c4db88c50206 0x624007805d1022 0x3cc084810501ee 0x334074835b0012) (w 0x2fda004c015001a 0x2f94081400b858a 0x5400482c50016 0x25a4608844a8013)) (q (w 0x138c4bc400d9d4e 0x2201ac56701e6 0xd40b64009839e 0x2f6c5c081430a4e) (w 0x12e54a82b8806b 0x26c4299817900c1 0xbec1ad80c7107a 0x103400e40a1802a))))) (q (q (q (q (w 0x38140798873019e 0x8740508393107a 0xefc484835b00f2 0x104c03a884b0786) (w 0x2600a80090942 0x40445c829b102d 0x20d2050c0f30212 0x36e23a8c9b100e)) (q (w 0x39a004c3590011 0xf946be8c7b09c6 0x11d406d8bfb106a 0xb9c06f803c81b7) (w 0x1d9c026815501f2 0x5b40b988b90dee 0x17e406d8bf31b42 0x24050835b01b2))) (q (q (w 0x125a01ec4a1039e 0x118409640a19a12 0xd6c0d180a081b7 0xd623a801b006a) (w 0x371c2b380471949 0x194434686b30ad6 0x37d4117877906f6 0x49c17386cd01be)) (q (w 0xd6c0b68173009a 0x1e3c3b382ef1b42 0x73c2fc802d17e6 0xf400480350942) (w 0x11bc06886ee808f 0x77c1ee83df0ae2 0x1cd41818215017e 0x2c3a287410f0e)))) (q (q (q (w 0x364c0e7835b05a2 0xaf4051400b86aa 0x12840058b5c8143 0x4245ae400b806a) (w 0xf401a80470016 0x297c24d400b8012 0xd623a8bdb0346 0x42401ec0810205)) (q (w 0x5425081cf008f 0x17406680351186 0x2400580150942 0x111c6a2400b86b2) (w 0x20f450f89f50fba 0x6c0a18bad11be 0x128407483b517b6 0x28441e4035802a))) (q (q (w 0x2304040c35506b2 0x23f447a80e9006a 0x2400a84a10016 0x2bec4b080bc8017) (w 0x1f441b38527105e 0x89402486791b26 0xf24288876307ca 0xd6465835b1022)) (q (w 0x12401a80f7024d 0x14441e4876307ca 0xd6465835b1022 0xd541ac80a1105d) (w 0xc1446280351166 0x232c004867d0452 0x5400580750046 0x232c0398102806b)))))) (q (q (q (q (q (w 0xd4011801505a2 0x5400580750012 0x14c421683ce8017 0xb44039883c8047) (w 0x26004800b11fa 0x2e07388071005 0x39c0a18cc308bd 0x19ec23a8199193e)) (q (w 0x2863b68062806b 0x18a051c2fb039d 0xb9c0f585851776 0x1cd403f815500ee) (w 0x1c0c37b87730e56 0x5cc06887450e82 0x18e1aa835902da 0x11d401a80a90015))) (q (q (w 0x48401680628017 0x28c00585f90942 0xba005c009002a 0xb9c06f86cd07f2) (w 0xffc0268b6100c6 0x4246f88173020e 0xd6c41080d71186 0x128402e80a30016)) (q (w 0xba2005c0150012 0xc5a016c0150056 0x2c016802f8bf2 0x232a016c0150146) (w 0x86c2c3403585f6 0xab463b83e50e1e 0x3b0c17f807105c6 0x2f401080270052)))) (q (q (q (w 0x5cc0688143105e 0x234c349851702da 0x92a010c0150056 0xf94332847701b6) (w 0x29c0658da50e1e 0x145c1d98397055a 0x282013c09b0cea 0x231c1c480c50e66)) (q (w 0x3cc0818179004e 0x1a4c6cf87d10042 0x1e400a802b11a6 0x8600a803506b6) (w 0x84013c00f0355 0x2400a800b005a 0x11244a981a48017 0x18643208359089e))) (q (q (w 0x8c5f9877305a2 0x2400a80a3057a 0x2fec07240218016 0x230a011c47510ca) (w 0xd6c4108023008e 0x16cc250805d027a 0xa940a34023802a 0xdec1ac83550eb2)) (q (w 0x1e428b82d100e6 0x8c01a802706b6 0x8400a85610cfa 0x5433e800b0452) (w 0x674517400b8012 0xf82010c10907ae 0x1ba43b380f901be 0x42401087270e5e))))) (q (q (q (q (w 0x1440f88b008043 0xdac02a40238212 0x562014c625041e 0xc0b6815506da) (w 0x188c1d540038002 0xa016c0831ab6 0x1d1437b80011bce 0x16fa000c1cf06aa)) (q (w 0x1bd4028871305ee 0x40f5864d05ce 0x73c3a286f30e4e 0xb2000c35906aa) (w 0x1cf439987450ee6 0xb625080008007 0xb4a023c0d511a9 0x2b14721854706b2))) (q (q (w 0x11c411882d06da 0x73c2d9802d01e6 0x13c580402d8942 0xc5e7805102de) (w 0x12840e7835506b2 0x35e42cc40478b0a 0x3a9c17e87671d86 0x11c082804f8b0a)) (q (w 0x2c25081cf005a 0x1dbc3ca402d8012 0x16ec21586a10a92 0x1af44ee86450d1a) (w 0x1894138836b0d72 0x1461ac8002808f 0xd5400085850046 0x11c01681090003)))) (q (q (q (w 0x2400584a1039e 0x1561d9839c805b 0x231c2c2835500a1 0x2541f2804900aa) (w 0x20445238c7b0792 0x195401a835b1166 0x48400a8637002a 0x42402380008093)) (q (w 0xd402480070003 0x240058015005a 0x41c0268020805b 0x86084816d02e6) (w 0x204c43282af07c9 0xd6c23a867b17f6 0x2d72023c5b3116a 0x2fa023c0470036))) (q (q (w 0x186457a86410806 0x1d143c3804985a2 0x4246c9835506b2 0x5401480a3008e) (w 0x8c36686f480a3 0x8e0f085851cda 0xd541ac874500a2 0x540518029008e)) (q (w 0x8d4535837a808f 0x12403d82cf02d6 0xd641aa87450f0e 0x14600a80290146) (w 0x3dc67683cf1165 0x1444388805101e6 0x1954051835b069e 0x2ea023c015008e))))))))) (q (q (q (q (q (q (q (q (w 0x1b345da840705a2 0x11c0f089f316ce 0x1e1c0118048808f 0xd541ac8d930e8a) (w 0xa405180470212 0x2c33e802d0452 0x230a011c0150012 0xb602e88e10036)) (q (w 0xac032893d11a5 0x5401680270caa 0xfe41ff8052805b 0x840b6817306b2) (w 0x541aa80c7027a 0x4f401e802d0212 0x8c0168109018e 0x2e00a80090016))) (q (q (w 0x8600588fd07a1 0x8e47e80eb1079 0x230446f801b07a9 0x2016c00b0042) (w 0xb404080c711fa 0x2c47e80090042 0x20f429980228003 0x24005800101d2)) (q (w 0xfe40274021802a 0x94037805511d6 0x20f40a58a111c0a 0x237c1ad881f0a16) (w 0x3c06388fd0042 0x2c00080e91212 0x1072011c0150012 0x142c41e8e0501e6)))) (q (q (q (w 0x8c01088df1306 0x40748909001e 0x600a80090016 0x26410805d1021) (w 0xeb2005c00f1185 0x11c453e84a9029a 0x12a010c3e30a76 0x40a84023876a)) (q (w 0x300c54a8094805b 0xf0c6dc83b508e6 0x1efa01ec0010fe2 0x149c02d82630586) (w 0xd64721885502b2 0x1ffc288836d1ce2 0x1fe401e87f70c32 0x543f8805d1002))) (q (q (w 0xb600087e3005a 0x8744ca861704b9 0x20043f1802d0fe6 0xed41e1801500ba) (w 0x1fda01ec0010fe2 0x1fcc29c803d1c86 0x1fc402e8801005a 0xb600087e3002a)) (q (w 0x5401680010119 0x1efc2938262805b 0x1f8c1b68ccb0062 0xb40f081510a22) (w 0x1ffc00a805d1002 0xd642f840318002 0x2bd467e8e710806 0x8c3fb86190052))))) (q (q (q (q (w 0xb416880310fea 0x402e88010fe6 0xac3ff4023802a 0x401187f1111a) (w 0x400a8057002a 0x5404680010fe2 0xf0c0c540018002 0xd6c06c4023813a)) (q (w 0xd6c20288108053 0xc7a016c0010866 0x4e4151884d01fa 0xcc410e815f04aa) (w 0xc6000801500ba 0xa2011cdb90045 0x2014c02d0062 0xa446b802d04b6))) (q (q (w 0xb61fa884a8053 0x25c3ee8e171079 0xa4178802b0662 0xb2018c0150002) (w 0xc401486af0942 0xd6c01c8078805b 0x1c00584a10662 0xbc401680150002)) (q (w 0x61a016c0010052 0xc60008183016a 0xe610f80690ba5 0xa4250802d00e9) (w 0xaec5284029802a 0x274198821d04a2 0xb5a016c0010786 0xed436b83cd0732)))) (q (q (q (w 0x117c706403d8786 0x234c1c180cf0d16 0xb41988679043a 0x2741e1803d11a2) (w 0x1e744c1402d8002 0x5240228e0d019e 0x87433c838307d2 0xb401584830662)) (q (w 0xf0c000809d002a 0xa401683c301de 0x28c017402d8b66 0x230c3a488d2807b) (w 0x11e00a802d001e 0x11c01e802d1095 0x5401685b30052 0xc2014c00104b6))) (q (q (w 0xb60008327010e 0x260c00081b70525 0xc600a802b0ac2 0xc421984051305) (w 0xac0008331005a 0x474534402d802a 0xb4198809d11a2 0x104447402d8002)) (q (w 0xbc00a8029005a 0x54016884b006a 0xc421286548063 0x401680151096) (w 0x10401788d28063 0xb442580311196 0x2312017c0150052 0xb4018802f084a)))))) (q (q (q (q (q (w 0x17e2016c001002a 0xbe01684a1039e 0xcc401482591171 0xb433d801102be) (w 0x11a437540118002 0x44522852709ce 0x614079802f1006 0xb40af8331013a)) (q (w 0x6d41fb40118002 0x59c08c812506ee 0x57c198809d030a 0x204c70b89fe8053) (w 0xa4008809d08ce 0xaa41ad8001005a 0x27423380290022 0x2008c02d0002))) (q (q (w 0x22014c02d0052 0x44014802f86b6 0x4601680150942 0x137470680f10369) (w 0xa6701855f1ba2 0x5402e8bfb0156 0x57c23a8cc31906 0x20b2016c67b0002)) (q (w 0x444ee82311a1a 0xe144a2820d05a2 0x11a426c85df0882 0x2245fd869d076e) (w 0x19ec00a805d0022 0x32018c00102be 0x17e43e18dc706b2 0x3b42006c011057a)))) (q (q (q (w 0xf606085f906b6 0xddc0498181001a 0x2f2426184dd01e2 0x139c66185270abe) (w 0x57c33d805d02ce 0x5425081cf0002 0x1f0a006c02d0062 0xf400885f900d6)) (q (w 0x3423e81970302 0x12840e7800102be 0x17e4246882c801b 0x136423485df070a) (w 0x4940da81a1097a 0x5402e80010232 0xc607984a1039e 0x3401885f90289))) (q (q (w 0x73c000815f0cf6 0x177a006c02d0942 0x136423488b51472 0x1f407981291222) (w 0x332c3e981310352 0x174418836d1b56 0x44000815f0cf6 0xa2006c00d002a)) (q (w 0x19ec23a8c831986 0x5402e800102be 0x15ac6e385fe8053 0x1ddc1fe817e805b) (w 0x149c29b84b91a16 0xd647538b53005a 0xb3c1bd836906ca 0xa446181310fbe))))) (q (q (q (q (w 0x40af867b0022 0x23842508103039e 0x1284017801500ba 0x9944614029802a) (w 0x23840e780010252 0x54250810300ba 0x54250802f0052 0x1e5c06c400d801a)) (q (w 0xe9429381990ac2 0x1d3c1bb8a950d06 0x59c09d8089038e 0x6e40af81810cf6) (w 0x72014c001001a 0x40dc857b03d2 0x39347248070803b 0x2b420f8a950406))) (q (q (w 0x1284008813b10da 0x604037867b002a 0x2b6c00081b902be 0x144401981ad003a) (w 0xef402e801101d2 0x40dc815f0cf6 0x3401480150942 0xdb451d8df4803b)) (q (w 0x149c6bf883d11d6 0x1ee46b5853d04da 0x4404481b5134a 0x3cc00083e502ba) (w 0x7408c8125001a 0x5425080e90002 0x14f41368d7e8053 0x19ec1de8019036a)))) (q (q (q (w 0xf940008cf502ba 0x6e4165817b0052 0x7408c8125001a 0x57c4e440198002) (w 0xc4c40b401d8002 0x245c069803b05ae 0xef422e801b097e 0x740af867b0002)) (q (w 0xdb466589ff0f82 0x76008835b0002 0x1f0400e80990001 0x441ad836d1996) (w 0x640a2800d0032 0x6400a84a1005e 0x2fec2b9819a801b 0x20f200cc4730d3a))) (q (q (w 0x3400a882f0056 0x10cc46585f9003b 0x2014c00d0002 0x1f440db8ecd0026) (w 0x1e409485171b3e 0x234c34980010866 0x3446888b30052 0x72014c35b002a)) (q (w 0x220c469401d93ba 0xb4445988d1003a 0x29a40148011001a 0x2774013401d801a) (w 0x120c008801505a2 0xc5c00688d1003a 0x34468801d0906 0xe642a6841a803b))))))) (q (q (q (q (q (q (w 0x2640c081570a96 0xa4a014c1b70252 0xac0008029001a 0xce2016c015003a) (w 0xf240f0801f05ba 0x4400081670222 0x3403c801d0056 0xa43ee401f802a)) (q (w 0x403c802d003e 0x5400e802b001a 0x2ccc461400186b6 0x740038001001e) (w 0x600882d1002a 0x1ffc47e85f90085 0x3600080e90026 0x2bc03a810d1079))) (q (q (w 0x23f43ff800d0942 0x2342006c0010026 0x4600688df0036 0xf4a00ac0131249) (w 0x3cc0378cb7157e 0x11cc00a816d02e2 0x237c0088397039a 0x3600987ff001a)) (q (w 0x4d445186650615 0x40c840118002 0x76000805e802b 0x2bd422782850be1) (w 0xb447388cfd057a 0x163405780750c32 0x7e000801d002a 0x8042d1824b07c9)))) (q (q (q (w 0x4d41568cbb0616 0x41cb82eb0a2e 0x8c4163863c8053 0x1cdc14f861d0b06) (w 0xd745a880e10eb2 0x111c1cb80291022 0xdec1a1836312c6 0x234c33a869305a2)) (q (w 0x7c05780750056 0x3401587f1002a 0x400e80350026 0x409a8cec803f) (w 0x35a43008af48053 0x6fa016c2d11926 0xf94305803f0216 0x82c09b8d6911a6))) (q (q (w 0xe5c6768c93005a 0x19405780750052 0x5400e801f118a 0x4006802b0026) (w 0x40994005800a 0x16002800d8bca 0x162009c00100d9 0x30a00ec0010036)) (q (w 0x23c1f2401f818e 0x41844029810a 0xbe0008306805b 0xc32018c0010615) (w 0x409a40338002 0xee000811a806b 0x4aa01ec0010245 0x409b403f8002))))) (q (q (q (q (w 0x11e00082ea8083 0x1d32024c0010e7d 0x43ab404b8002 0x146000875a809f) (w 0x211a029c0010f89 0x45c340558002 0x166000811680af 0x72a02dc00102e9)) (q (w 0x42a0405f8002 0x19600088e480c7 0x64a034c0011239 0x4490406b8002) (w 0x1c6000892280db 0x24ca039c0010e61 0x449d40778002 0x1ee000894680f3))) (q (q (w 0x2ba03ec001068d 0x4363407f8002 0x21600081b28103 0xac2043c0010e49) (w 0x419b40898002 0x24e000880a811f 0xcba04ac0010659 0x409740978002)) (q (w 0x28600088aa8133 0x10a053c00104d5 0x414640438002 0x2ae00082c08153) (w 0x712056c00103e9 0x419540af8002 0x2ee00081ee816b 0xdd205ec0010531)))) (q (q (q (w 0x404840bf8002 0x30600082528123 0xb32061c00101f5 0x403340c58002) (w 0x19e11189048003 0x32e425801f0c55 0x2372005c00b117d 0x3c46940cd821e)) (q (w 0x3c40040cf919e 0x3c46e40d18ffa 0x7440ac40d391c2 0xbd206ac61910aa) (w 0x39c43208af5050a 0x54168858d057a 0x2d7400540d78c32 0x389206cc005002a))) (q (q (w 0x36606c80df812e 0x14e40e48a4500ad 0x277406b883481c3 0x1fe00a82d100fe) (w 0x12840e780b9107d 0x35e002800f002a 0x34740dd80c30f55 0x2c7c288820d0fbe)) (q (w 0xd7414080090462 0xdec1b184a1008e 0x541688005001e 0x24386883e8013) (w 0x406880d7019a 0x3c074837b06c6 0x12840e7867b000a 0x1fc00a82d101b2)))))) (q (q (q (q (q (w 0x25403280ae8013 0x12840e780b880cb 0x1943fe801501b2 0x20ec004807f120e) (w 0x2403f800501a6 0x1574762870e80cb 0x241c34980650dba 0x37c03f8009120a)) (q (w 0x5653080148013 0x32a032c0c70015 0x2c03fc84b004e 0x340048005002a) (w 0x54004882e802b 0x1400a882c8013 0x1400a89ae800b 0xda002c00d0012))) (q (q (w 0x18c1f240098026 0x1041f2400d80f6 0x2b40164015807a 0x1ec1f2402d8082) (w 0x11c05a80c1005a 0x73c02d8008807b 0x90400e8005007a 0xba44624009839e)) (q (w 0x260e78009003b 0x15a057c2e10965 0x2f245228a7504fa 0x3fc191836306f6) (w 0x15e33d80470bf2 0x61401d803f07c9 0x30405a815f013a 0x1f8a01bc037013b)))) (q (q (q (w 0x1f82036c5f900da 0x15e02b8a45012a 0x2f4613817d0101 0x15b205cc67b012a) (w 0x1f84276835d015e 0x149c29a80b90fea 0x17e407f806d00ae 0x15e0028b6f057a)) (q (w 0x124036ca8b040d 0x2540008073007e 0xda057c0050cf6 0x9f4070403780ae) (w 0x15e02189dd14ea 0xdc02b85390085 0x1fca01bc009039e 0x15e3f980af013a))) (q (q (w 0x2d403b804f07c9 0xd5c001404f8182 0x235c1fc82050b0a 0x204191821d06c6) (w 0x5b40b98143009a 0x2d40278813047a 0x23540e7867b008e 0x15c5c6800502ce)) (q (w 0xe00486af006e 0xe00188cb0039 0xf9402080ad0065 0x289c021400980f6) (w 0x2d410d8008803b 0x18432c877a8013 0x1ca01bcdc7018e 0x2343fe404d812e))))) (q (q (q (q (w 0x23a438888ea809f 0x67c03a4057800a 0x12844828061966e 0x14c459b4077816a) (w 0x67c479407b816a 0x2d403b802b00f6 0x13a03bc0030a62 0x454010407b8026)) (q (w 0x32437680370eda 0x15c7228bd9085a 0x14c41688bc70942 0x86001807700f6) (w 0x2d7425080b500c1 0x14c40638021117e 0x26402640218006 0x186036804a806f))) (q (q (w 0xdc0268041014e 0x1408f84a10d5e 0x2cda01bc0210006 0x128400f8701012e) (w 0x8433e80030a62 0x2e3408f4021806e 0x84001839311ba 0x1ac10e8bc48007)) (q (w 0xf9423e816104aa 0x2d4060809100c6 0x8600280470cf6 0x81a01bc015029d) (w 0x6b40618031051e 0x32018c005006a 0x3604b804700be 0x8c0de8af30fad)))) (q (q (q (w 0xf92011c0030fda 0x28423280a90b8a 0x232457983c30fa2 0x8e001836d0046) (w 0x1efc239809b07b1 0x2bcc1da8db90786 0xdb401187f10fee 0x6411340238006)) (q (w 0x20409d83bd0112 0x2f404e807302ee 0xc3f6867b02be 0xfe406a4019812a) (w 0x20bc1b6802304f6 0x144638095039e 0x8200cc01914aa 0x23c00c87f11a7a))) (q (q (w 0x8741e180b28033 0x9ec73880828047 0xd630c858507f2 0x23ac01a802311e9) (w 0x73c060803d0042 0x29840214023800a 0x8e00c80230083 0x1360a18a5d005d)) (q (w 0x232433c821d064a 0x232c4638019006a 0x1405a80470046 0x8aa00cc02314aa) (w 0x373408a8e7112ae 0x15c17d83f9006a 0x6425086190cfa 0xd63da808e8047)))))))) (q (q (q (q (q (w 0xf94055801d009d 0xc94017806301c6 0x11c33e80b5043a 0x128401180750cf2) (w 0x2ef40f1401d8032 0x1bbc37c87410ed2 0x39fc31e86b5085a 0xd0c15e82fb000e)) (q (w 0xdec01a8e4517b2 0x128402b82d113ba 0x8e00e867d0032 0x239c6e0842d0de9) (w 0x391401186050c06 0x27741a1803517b2 0xbec15e82d106f6 0x19f400c84a100ae))) (q (q (w 0x2940f6401d803a 0x1abc1e1821f0772 0x218447940238116 0xd600c801d1076) (w 0x2d40018023006d 0x19c06388bf006a 0x6400e80030ac2 0x4c020804e8047)) (q (w 0x6406388bf0046 0x312c0334013803a 0x25c00e80030ac2 0x2002001c0130cde) (w 0x372009c7f100ba 0x4a00cc49f0722 0x1a2c03840138006 0xf4004802d11a6)))) (q (q (q (w 0x7600180b5008e 0x74005802100fd 0x76001808f0026 0x74250802b004d) (w 0x296a00ec003011e 0xc82011c3e500aa 0x24400486750e1e 0xc05a804711a6)) (q (w 0x1cc10d80928013 0x19d405a8047064a 0xac02680031212 0x2d401e801d0012) (w 0x540114009808e 0x8448440158cea 0x2c007800711a6 0x122004c0030012))) (q (q (w 0x86c190870f0176 0x2d4023802d002a 0x8448240158cea 0x244838015019e) (w 0x1400185b30b16 0x241c00a8064803b 0x742d9858b0012 0x56a00ac0050006)) (q (w 0x144127401d817e 0x8610e80b5015a 0x8200ec0b50039 0x8746a487ab0786) (w 0xc05a804711e6 0x5941e180388043 0x8433a803300a6 0x241c38780bb003a))))) (q (q (q (q (w 0x23cc10e8d491aa2 0x5400480b5008e 0x162004c11f0006 0x14cc7028025085a) (w 0x10c0048e450296 0xf9c1bd40158332 0x3d458286590eca 0x207c021835d1c0a)) (q (w 0x760048e450146 0x230c02280871001 0x25401740218006 0xac00980238132) (w 0x1ff2009c08f008e 0x23c02380790046 0x2a009c0210026 0x4e0018013113e))) (q (q (w 0x24001823b00b5 0x12c4834021800a 0x4c02288e10042 0x16c08740218006) (w 0x8e0018009000a 0xe4c00a802b0039 0x237a00ac0130046 0x1402d88c5013e)) (q (w 0x25fc00640238012 0x2400a82d1120a 0xe444f683e4801b 0x36c1ec83db0732) (w 0x1f452d84770052 0x19d4349858b05be 0x96002800900f2 0x148c65d8291040d)))) (q (q (q (w 0x4600280090022 0x1262013ca0d0011 0x2c200cc45f0032 0x116c6a2829d0882) (w 0xa61f583b10c52 0x1bc0148a5d0031 0x70401383631422 0x52c50f87db004a)) (q (w 0x1e4349801102ce 0x3403c883b0012 0x4c01080150046 0x234c4db80e8801b) (w 0x206a008c01b0006 0xc402181bb0296 0x7400480470a16 0x3400980110056))) (w 0x23 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,135254360178841),(1,127),(2,229),(3,8120885333),(4,40),(5,136353669955668),(6,15034130516),(7,17114497145),(8,14295179348),(11,16913473761),(15,16711860309),(29,10268876947),(31,10268876933),(35,179),(45,1026874047126118425),(48,9372067511108811915305),(51,16912416864),(52,139646432673816),(57,1507476),(60,17114833145),(66,135253286133909),(71,2064408),(74,1515673),(75,2039993),(91,77078356169950323996295209),(92,999917325045121065),(98,140202833797273),(99,712789),(101,117661972234325),(102,1117015861346697302),(103,1117010369560166486),(104,1117009266022006808),(129,69277353426974),(177,614087781132846627121720786985),(299,9371959387881565306942),(322,901165),(498,9798992004),(528,1148536114828746900),(619,1040449723772059783),(623,1139547610023649464),(902,32039670450031172285358105),(1014,118209849327769),(1231,7248404528),(1243,140204712927445),(1314,53332622876701),(1489,1787975784061984793),(1498,59380540940324),(1604,1139547610023633080),(1663,13503584176538181550119),(1882,1116976830026424440)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2752164 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x158448389b700cd 0x4600680110006 0x4400b80971911 0x1e4005400d801a) (w 0x2304001800d1186 0x16c066400b801a 0x3600480050006 0x1a2008c4830015)) (q (w 0x57c05c8527148a 0x2400580031002 0x1c067800d019a 0xc008800b120e) (w 0xd8c12b87ec8027 0xc04a867b0002 0x4c4838007019e 0x4e00580110006))) (q (q (w 0x8c45da899f19fd 0x1ea40ee8605050a 0xc1688ba30e1a 0xdec081800b0012) (w 0x23b4003890105a2 0x2c00280090006 0x44483801301a2 0x135c0b140078006)) (q (w 0x21401d83e51d6a 0x1ff404a8421007e 0x19d402388cf001a 0x140048007001e) (w 0x31c005400d8022 0x2dc033400d801a 0x3c0068561018a 0x32c0088009000e)))) (q (q (w 0x440058007001e 0x1cc01f8060800f 0x16c40083350002 0x1c33684a111c2) (w 0x600180050012 0x404b84df002d 0x16c0474001800e 0x1400480790942)) (w 0x1c03c867d00ce 0x2c003801f0002 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h16 h27 h28 h30 h32 h33 h36 h44 h52 h56 h58 h59 h62 h64 h79 h91 h100 h108 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752164 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3939,(R u1 Z3 1),(R u1 Z3 1)⟩,Z929,(R u37 Z1907 37),Z2753⟩,⟨⟨Z172,Z4028,Z172,Z172⟩,(R u30 (R u21 Z1081 21) 30),Z2112,(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z471,Z4160,Z471,Z471⟩,Z1322,Z2361,Z3353⟩,⟨(R Z613 u108 108),(R u101 (R u65 Z1703 65) 101),(R Z2487 u108 108),Z3670⟩⟩,⟨⟨⟨Z35,Z3960,Z35,Z35⟩,(R u91 Z979 91),Z1957,(R u56 Z2815 56)⟩,⟨⟨(R Z272 u5 5),Z4082,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1141 21),Z2170,Z3187⟩,⟨Z492,(R u91 Z1389 91),Z2379,Z3446⟩,⟨(R u30 Z690 30),Z1758,Z2579,Z3814⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3981,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1027,(R u101 Z1999 101),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨⟨Z353,(R Z4122 u62 62),Z353,Z353⟩,(R u56 Z1189 56),Z2222,Z3240⟩,⟨Z511,Z1447,Z2399,Z3521⟩,⟨(R (R Z826 u79 79) u96 96),Z1811,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3896⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4005,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1057 21),(R u100 Z2050 100),(R u121 Z2942 121)⟩,⟨⟨(R Z429 u137 137),Z4140,(R Z429 u137 137),(R Z429 u137 137)⟩,(R (R Z1234 u96 96) u120 120),Z2325,Z3302⟩,⟨(R u91 Z554 91),(R (R u30 Z1525 30) u62 62),Z2435,Z3633⟩,⟨Z898,(R u37 Z1876 37),Z2682,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3943,(R u1 Z15 1),(R u1 Z15 1)⟩,Z933,(R u37 Z1913 37),(R Z2778 u62 62)⟩,⟨⟨(R u100 Z176 100),Z4033,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1103 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z475,(R Z4167 u62 62),Z475,Z475⟩,(R Z1338 u122 122),Z2367,Z3380⟩,⟨(R Z617 u108 108),Z1732,(R u121 Z2516 121),Z3742⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3964 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,Z989,(R u37 Z1961 37),Z2849⟩,⟨⟨Z288,Z4090,Z288,Z288⟩,(R u85 Z1157 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3207 u94 94) u122 122)⟩,⟨Z498,(R u91 Z1393 91),Z2383,Z3489⟩,⟨(R Z721 u94 94),Z1785,(R Z2588 u122 122),Z3821⟩⟩,⟨⟨⟨Z88,Z3990,Z88,Z88⟩,Z1036,(R u56 Z2019 56),(R u57 Z2925 57)⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z4126,(R (R Z378 u16 16) u136 136),(R (R Z378 u16 16) u136 136)⟩,Z1194,(R u37 Z2284 37),Z3247⟩,⟨Z517,(R u30 (R u21 Z1456 21) 30),Z2404,Z3557⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1848 100),Z2630,Z3900⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4012,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1062 85),Z2064,(R u121 Z3026 121)⟩,⟨⟨(R u65 Z441 65),Z4145,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1256 u27 27),Z2336,Z3317⟩,⟨Z567,(R u32 Z1561 32),(R (R (R Z2459 u16 16) u64 64) u176 176),Z3641⟩,⟨Z904,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u100 Z2689 100),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3951,(R u65 Z22 65),(R u65 Z22 65)⟩,Z946,(R u101 Z1934 101),Z2799⟩,⟨⟨Z181,Z4041,Z181,Z181⟩,(R u85 Z1109 85),Z2150,(R Z3129 u62 62)⟩,⟨Z480,(R u91 Z1369 91),Z2371,Z3415⟩,⟨(R Z644 u5 5),(R u100 Z1749 100),Z2548,Z3749⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z3972 u79 79),(R Z61 u130 130),(R Z61 u130 130)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1972 37),(R Z2856 u120 120)⟩,⟨⟨(R Z298 u69 69),Z4102,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1167 85),Z2207,Z3226⟩,⟨Z502,(R u91 Z1428 91),Z2388,Z3496⟩,⟨(R (R Z746 u16 16) u143 143),(R u100 Z1797 100),(R Z2593 u122 122),Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3997,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1040,Z2026,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z404,(R Z4131 u62 62),Z404,Z404⟩,(R u56 (R u32 Z1200 32) 56),(R u37 Z2291 37),Z3259⟩,⟨Z530,(R u85 Z1493 85),Z2411,Z3599⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R u100 Z1865 100) u108 108),Z2642,Z3908⟩⟩,⟨⟨⟨Z146,Z4016,Z146,Z146⟩,(R u85 Z1068 85),(R u57 Z2076 57),(R u121 Z3036 121)⟩,⟨⟨Z455,Z4149,Z455,Z455⟩,(R u121 (R u91 Z1274 91) 121),Z2347,Z3322⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R Z1579 u27 27),Z2470,Z3647⟩,⟨Z921,(R u101 Z1894 101),(R u37 (R u21 Z2710 21) 37),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3955,(R u65 Z27 65),(R u65 Z27 65)⟩,Z969,(R u101 Z1938 101),(R u56 Z2811 56)⟩,⟨⟨(R u100 Z185 100),Z4045,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u21 Z1130 21),(R (R Z2166 u108 108) u122 122),(R u121 Z3143 121)⟩,⟨Z486,(R u91 Z1379 91),Z2375,Z3424⟩,⟨Z671,(R u100 Z1753 100),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3757⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3976 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1016,(R u101 Z1995 101),(R u56 Z2875 56)⟩,⟨⟨Z333,Z4117,Z333,Z333⟩,(R u85 Z1171 85),(R Z2218 u108 108),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z506,Z1435,Z2392,Z3505⟩,⟨Z816,(R u100 Z1801 100),Z2613,Z3870⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4001,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1048 21),(R u100 Z2042 100),(R u121 Z2938 121)⟩,⟨⟨(R u1 Z414 1),Z4135,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1220,(R u101 Z2313 101),Z3263⟩,⟨Z542,(R u32 (R u30 Z1511 30) 32),Z2420,Z3610⟩,⟨Z883,(R (R u100 Z1869 100) u108 108),Z2675,Z3912⟩⟩,⟨⟨⟨Z155,Z4024,Z155,Z155⟩,Z1076,(R u121 Z2100 121),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z463,Z4156,Z463,Z463⟩,(R u30 Z1294 30),(R Z2355 u62 62),Z3327⟩,⟨Z603,(R u32 (R u30 Z1608 30) 32),(R Z2483 u108 108),Z3663⟩,⟨Z925,(R u101 Z1901 101),(R u101 (R u85 Z2736 85) 101),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3940 u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,Z930,(R u37 Z1908 37),(R u56 Z2765 56)⟩,⟨⟨Z173,Z4029,Z173,Z173⟩,(R u21 Z1083 21),Z2117,(R Z3100 u122 122)⟩,⟨⟨Z472,Z4161,Z472,Z472⟩,Z1328,Z2362,Z3357⟩,⟨(R Z614 u108 108),(R u101 (R u65 Z1704 65) 101),Z2488,Z3690⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3961 u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u91 Z980 91),Z1958,Z2823⟩,⟨⟨Z284,Z4084,Z284,Z284⟩,(R u21 Z1142 21),Z2181,Z3198⟩,⟨Z495,(R u91 Z1390 91),Z2380,Z3447⟩,⟨(R (R Z693 u16 16) u142 142),Z1763,Z2580,Z3816⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3982,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1029,(R u101 Z2000 101),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨⟨Z363,Z4123,Z363,Z363⟩,(R u32 Z1190 32),Z2276,Z3241⟩,⟨Z512,(R u30 (R u21 Z1449 21) 30),Z2400,Z3522⟩,⟨(R (R Z827 u79 79) u96 96),Z1817,Z2623,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4006,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2052,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z434 65),Z4141,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1235,Z2329,(R (R Z3314 u96 96) u120 120)⟩,⟨(R u91 Z558 91),Z1553,Z2437,Z3635⟩,⟨Z899,(R u37 Z1879 37),(R u100 Z2683 100),(R Z3919 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3944,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z934,(R Z1931 u166 166),Z2796⟩,⟨⟨(R u100 Z177 100),Z4037,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1105 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3105⟩,⟨Z477,(R (R Z1339 u94 94) u122 122),Z2368,Z3385⟩,⟨Z618,(R (R Z1733 u33 33) u36 36),Z2537,Z3745⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3968 u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,Z990,(R u37 Z1969 37),Z2850⟩,⟨⟨Z291,Z4094,Z291,Z291⟩,(R u85 Z1158 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3209 u94 94) u122 122)⟩,⟨Z499,(R u91 Z1422 91),Z2385,Z3491⟩,⟨(R Z722 u94 94),(R (R Z1787 u33 33) u36 36),(R Z2589 u122 122),Z3823⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3992,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1037,Z2020,(R u57 Z2926 57)⟩,⟨⟨Z400,Z4127,Z400,Z400⟩,(R u56 Z1195 56),(R u37 Z2285 37),Z3252⟩,⟨Z519,(R u85 Z1487 85),Z2406,Z3559⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1850 100),Z2636,Z3901⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4013 u62 62),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1064 85),(R u57 Z2067 57),(R u121 Z3027 121)⟩,⟨⟨(R u65 Z446 65),(R Z4146 u62 62),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 (R u91 Z1265 91) 121),Z2340,Z3318⟩,⟨(R (R (R Z586 u16 16) u28 28) u140 140),(R u32 Z1562 32),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3642⟩,⟨Z906,(R u101 Z1889 101),(R u100 Z2693 100),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3952,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z957 u27 27),(R u101 Z1935 101),(R Z2802 u120 120)⟩,⟨⟨(R u100 Z182 100),Z4042,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1112 85),Z2152,(R u121 Z3132 121)⟩,⟨Z481,(R u91 Z1372 91),Z2372,Z3417⟩,⟨Z651,(R u100 Z1750 100),Z2551,Z3752⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3973 u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1985 101),(R u56 Z2862 56)⟩,⟨⟨Z308,Z4114,Z308,Z308⟩,(R u85 Z1168 85),Z2209,Z3227⟩,⟨Z503,(R u91 Z1429 91),Z2389,Z3500⟩,⟨(R (R Z748 u16 16) u143 143),(R u100 Z1798 100),Z2594,Z3865⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3998,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1041,(R u56 Z2027 56),(R u121 Z2935 121)⟩,⟨⟨Z405,Z4132,Z405,Z405⟩,(R u56 Z1201 56),(R Z2299 u173 173),Z3260⟩,⟨(R Z533 u27 27),(R Z1496 u94 94),Z2413,Z3602⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R u100 Z1866 100) u108 108),Z2644,Z3909⟩⟩,⟨⟨⟨Z147,Z4017,Z147,Z147⟩,(R u85 Z1069 85),(R u57 Z2080 57),(R u121 Z3037 121)⟩,⟨⟨Z459,Z4151,Z459,Z459⟩,(R u121 (R u91 Z1277 91) 121),(R Z2352 u62 62),Z3323⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R u91 Z1592 91),Z2471,Z3649⟩,⟨Z922,(R u101 Z1895 101),(R u37 (R u21 Z2716 21) 37),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3956,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z970 91),(R u101 Z1939 101),(R u56 Z2812 56)⟩,⟨⟨(R u100 Z186 100),Z4047,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1131 21),(R (R Z2167 u108 108) u122 122),(R u121 Z3144 121)⟩,⟨Z488,(R u91 Z1381 91),Z2376,Z3427⟩,⟨(R u30 Z677 30),(R u100 Z1754 100),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3773⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3978 u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1018,(R u101 Z1996 101),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨⟨Z336,Z4118,Z336,Z336⟩,Z1182,(R Z2219 u108 108),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z507,Z1436,Z2394,Z3506⟩,⟨Z818,Z1808,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3871⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4002,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1050 21),(R u100 Z2044 100),(R u121 Z2939 121)⟩,⟨⟨(R u1 Z417 1),Z4136,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1230 u96 96) u120 120),(R u101 Z2316 101),Z3291⟩,⟨(R u91 Z546 91),(R u32 (R u30 Z1512 30) 32),Z2425,Z3612⟩,⟨Z894,(R (R u100 Z1870 100) u108 108),(R u100 Z2676 100),Z3915⟩⟩,⟨⟨⟨Z158,Z4025,Z158,Z158⟩,(R u21 Z1077 21),(R u121 Z2102 121),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z466,Z4157,Z466,Z466⟩,Z1296,Z2356,Z3328⟩,⟨Z605,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R Z2484 u108 108),Z3665⟩,⟨Z926,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2742 85) 101),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3941,(R u1 Z9 1),(R u1 Z9 1)⟩,Z931,(R u37 Z1910 37),(R u56 Z2766 56)⟩,⟨⟨(R u100 Z174 100),Z4031,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u30 (R u21 Z1084 21) 30),Z2126,(R (R Z3101 u108 108) u122 122)⟩,⟨⟨Z473,(R Z4165 u62 62),Z473,Z473⟩,(R (R Z1336 u94 94) u122 122),Z2365,Z3359⟩,⟨(R Z615 u108 108),Z1712,(R u57 Z2490 57),Z3691⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3962 u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u91 Z982 91),(R u37 Z1959 37),Z2824⟩,⟨⟨Z285,Z4086,Z285,Z285⟩,(R u21 Z1144 21),Z2185,(R Z3205 u122 122)⟩,⟨Z496,(R u91 Z1391 91),Z2381,Z3449⟩,⟨Z708,Z1765,Z2583,Z3817⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3983,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1032,Z2009,(R u57 Z2923 57)⟩,⟨⟨(R (R Z374 u16 16) u136 136),Z4124,(R (R Z374 u16 16) u136 136),(R (R Z374 u16 16) u136 136)⟩,(R u56 (R u32 Z1191 32) 56),(R u37 Z2278 37),Z3245⟩,⟨Z513,(R u30 (R u21 Z1452 21) 30),Z2401,Z3524⟩,⟨(R (R Z828 u79 79) u96 96),(R u100 Z1845 100),Z2626,Z3898⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4007,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1060 85),(R u100 Z2055 100),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z437 65),Z4142,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1242 57),Z2330,(R (R Z3315 u96 96) u120 120)⟩,⟨(R Z560 u79 79),(R u32 Z1556 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3637⟩,⟨Z901,(R u37 Z1880 37),(R u100 Z2687 100),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3948,(R u65 Z19 65),(R u65 Z19 65)⟩,Z936,(R u101 Z1932 101),Z2797⟩,⟨⟨Z178,Z4039,Z178,Z178⟩,(R u85 Z1106 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨Z478,(R (R Z1340 u94 94) u122 122),Z2369,Z3388⟩,⟨Z619,(R (R Z1734 u33 33) u36 36),Z2541,Z3746⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3970 u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,Z992,(R u37 Z1970 37),(R Z2853 u120 120)⟩,⟨⟨Z293,Z4098,Z293,Z293⟩,(R u85 Z1159 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3210 u94 94) u122 122)⟩,⟨Z500,(R u91 Z1423 91),Z2386,Z3493⟩,⟨(R Z723 u94 94),(R (R Z1788 u33 33) u36 36),(R Z2591 u122 122),Z3824⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3995,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1038,(R u56 Z2021 56),(R u57 Z2927 57)⟩,⟨⟨Z401,Z4128,Z401,Z401⟩,(R u56 (R u32 Z1197 32) 56),(R u37 Z2287 37),Z3257⟩,⟨Z521,(R u85 Z1488 85),Z2408,Z3560⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1854 100),Z2639,Z3905⟩⟩,⟨⟨⟨Z139,(R Z4014 u62 62),Z139,Z139⟩,(R u85 Z1065 85),(R u57 Z2070 57),(R u121 Z3028 121)⟩,⟨⟨(R u65 Z447 65),Z4147,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1268 121),Z2342,Z3319⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R u32 Z1563 32),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3644⟩,⟨Z908,(R u101 Z1890 101),(R Z2695 u120 120),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3953,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z962 u27 27),(R u101 Z1936 101),(R Z2803 u120 120)⟩,⟨⟨(R u100 Z183 100),Z4043,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1128 u94 94),Z2161,(R u121 Z3137 121)⟩,⟨Z483,(R u91 Z1373 91),Z2373,Z3420⟩,⟨Z654,(R u100 Z1751 100),Z2560,Z3753⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3974 u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1986 101),(R u56 Z2863 56)⟩,⟨⟨Z317,Z4115,Z317,Z317⟩,(R u85 Z1169 85),Z2211,Z3231⟩,⟨Z504,(R u91 Z1430 91),Z2390,Z3501⟩,⟨(R (R Z749 u16 16) u143 143),(R u100 Z1799 100),Z2606,Z3866⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3999,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1044 21),(R u56 Z2031 56),(R u121 Z2936 121)⟩,⟨⟨Z406,Z4133,Z406,Z406⟩,(R u56 (R u32 Z1202 32) 56),(R u101 Z2304 101),Z3261⟩,⟨(R Z538 u27 27),(R u32 (R u30 Z1501 30) 32),Z2414,Z3604⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1867 100),Z2645,Z3910⟩⟩,⟨⟨⟨Z149,Z4021,Z149,Z149⟩,(R u85 Z1073 85),(R u121 Z2093 121),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z460,(R Z4152 u62 62),Z460,Z460⟩,Z1288,(R Z2353 u62 62),Z3325⟩,⟨Z592,(R u91 Z1597 91),Z2477,Z3651⟩,⟨Z923,(R u101 Z1896 101),(R u37 (R u21 Z2719 21) 37),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3958,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z971 91),(R u101 Z1940 101),(R u56 Z2813 56)⟩,⟨⟨(R u100 Z187 100),(R Z4048 u62 62),(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1133 21),(R Z2168 u122 122),Z3155⟩,⟨Z489,(R u91 Z1384 91),Z2377,Z3428⟩,⟨Z678,Z1755,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3774⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3979 u62 62) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1022,(R u101 Z1997 101),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4119,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u32 Z1187 32),(R Z2220 u108 108),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z508,Z1440,Z2395,Z3517⟩,⟨Z821,Z1809,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3872⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4003,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1052 21),Z2046,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z420 1),Z4138,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1232 u96 96) u120 120),(R u101 Z2317 101),Z3293⟩,⟨Z547,(R u32 (R u30 Z1514 30) 32),(R Z2430 u79 79),Z3613⟩,⟨Z896,(R u37 Z1873 37),Z2677,(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4026,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u30 (R u21 Z1078 21) 30),(R u121 Z2106 121),Z3052⟩,⟨⟨Z469,(R Z4158 u62 62),Z469,Z469⟩,(R u30 Z1305 30),Z2358,Z3351⟩,⟨Z608,(R u101 (R u65 Z1692 65) 101),Z2485,Z3666⟩,⟨Z927,Z1905,(R u101 (R u85 Z2745 85) 101),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3942,(R u1 Z10 1),(R u1 Z10 1)⟩,Z932,(R u37 Z1911 37),(R u56 Z2769 56)⟩,⟨⟨Z175,(R Z4032 u62 62),Z175,Z175⟩,(R u30 (R u21 Z1085 21) 30),Z2135,(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z474,Z4166,Z474,Z474⟩,(R (R Z1337 u94 94) u122 122),Z2366,Z3378⟩,⟨(R Z616 u108 108),Z1729,(R Z2511 u33 33),Z3694⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3963 u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,Z985,(R u37 Z1960 37),Z2832⟩,⟨⟨Z287,Z4088,Z287,Z287⟩,(R u85 Z1156 85),Z2188,(R (R Z3206 u94 94) u122 122)⟩,⟨Z497,(R u91 Z1392 91),Z2382,Z3488⟩,⟨Z710,Z1782,Z2586,Z3820⟩⟩,⟨⟨⟨Z87,Z3984,Z87,Z87⟩,Z1033,Z2011,(R u57 Z2924 57)⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z4125,(R (R Z377 u16 16) u136 136),(R (R Z377 u16 16) u136 136)⟩,(R u32 Z1193 32),(R u37 Z2281 37),Z3246⟩,⟨Z516,(R u30 (R u21 Z1455 21) 30),Z2402,Z3525⟩,⟨Z830,(R u100 Z1847 100),Z2627,Z3899⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4008,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1061 85),(R Z2061 u120 120),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z440 65),Z4143,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 Z1245 57),Z2333,(R (R Z3316 u96 96) u120 120)⟩,⟨Z565,(R u32 Z1557 32),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3639⟩,⟨Z903,(R u37 Z1885 37),Z2688,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3950,(R u65 Z21 65),(R u65 Z21 65)⟩,Z943,(R u101 Z1933 101),Z2798⟩,⟨⟨(R u100 Z180 100),Z4040,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1108 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨Z479,(R u91 Z1368 91),Z2370,Z3412⟩,⟨(R Z643 u5 5),(R (R Z1735 u33 33) u36 36),Z2547,Z3747⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3971 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1001,(R u37 Z1971 37),(R Z2855 u120 120)⟩,⟨⟨(R Z296 u69 69),(R Z4100 u62 62),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1166 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3211⟩,⟨Z501,(R u91 Z1424 91),Z2387,Z3495⟩,⟨(R (R Z745 u16 16) u143 143),(R u100 Z1796 100),(R Z2592 u122 122),Z3825⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3996,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1039,(R u56 Z2025 56),(R u57 Z2928 57)⟩,⟨⟨Z402,Z4130,Z402,Z402⟩,(R u32 Z1199 32),(R u37 Z2290 37),Z3258⟩,⟨Z525,(R u85 Z1490 85),Z2409,Z3598⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1863 100),Z2641,Z3907⟩⟩,⟨⟨⟨Z141,Z4015,Z141,Z141⟩,(R u85 Z1066 85),(R u57 Z2074 57),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u65 Z450 65),Z4148,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1271 121),Z2344,Z3321⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1569,Z2465,Z3645⟩,⟨Z920,(R u101 Z1891 101),Z2700,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3954,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z967 91),(R u101 Z1937 101),Z2806⟩,⟨⟨Z184,Z4044,Z184,Z184⟩,Z1129,(R (R Z2164 u108 108) u122 122),(R u121 Z3138 121)⟩,⟨Z484,(R u91 Z1375 91),Z2374,Z3422⟩,⟨(R (R Z670 u69 69) u79 79),(R u100 Z1752 100),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3975 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1987 101),(R u56 Z2869 56)⟩,⟨⟨(R Z323 u5 5),Z4116,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1170 85),(R Z2217 u108 108),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z505,Z1434,Z2391,Z3503⟩,⟨Z814,(R u100 Z1800 100),Z2610,Z3868⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4000,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1046 21),(R Z2033 u36 36),(R u121 Z2937 121)⟩,⟨⟨(R u1 Z408 1),Z4134,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1214,(R u101 Z2310 101),Z3262⟩,⟨(R u91 Z541 91),(R u32 (R u30 Z1503 30) 32),Z2416,Z3608⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R u100 Z1868 100) u108 108),Z2646,Z3911⟩⟩,⟨⟨⟨Z152,Z4023,Z152,Z152⟩,(R u85 (R Z1075 u69 69) 85),(R u121 Z2096 121),(R u121 Z3039 121)⟩,⟨⟨Z462,Z4153,Z462,Z462⟩,(R u30 Z1293 30),(R Z2354 u62 62),Z3326⟩,⟨Z602,(R (R Z1603 u79 79) u96 96),(R Z2482 u108 108),Z3661⟩,⟨Z924,(R u101 Z1898 101),(R u37 (R u21 Z2720 21) 37),Z3933⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3959 u62 62),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z972,(R u101 Z1941 101),(R u56 Z2814 56)⟩,⟨⟨(R Z270 u5 5),Z4049,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1140 21),(R (R Z2169 u108 108) u122 122),Z3186⟩,⟨Z491,(R u91 Z1388 91),Z2378,Z3430⟩,⟨Z689,Z1757,Z2574,Z3810⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3980 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1026,(R u101 Z1998 101),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4121,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1188,(R Z2221 u108 108),Z3239⟩,⟨Z510,(R Z1446 u96 96),Z2398,Z3519⟩,⟨(R (R Z824 u79 79) u96 96),Z1810,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3895⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4004,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1053 21),(R u100 Z2048 100),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z421 1),(R Z4139 u62 62),(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1233 u96 96) u120 120),(R u101 Z2320 101),Z3296⟩,⟨(R u91 Z548 91),(R u30 Z1517 30),(R Z2432 u79 79),Z3632⟩,⟨Z897,(R u37 Z1875 37),(R u100 Z2681 100),Z3917⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4027,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1080 21),(R u121 Z2109 121),Z3096⟩,⟨⟨Z470,(R Z4159 u62 62),Z470,Z470⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2359,Z3352⟩,⟨Z612,(R u101 (R u65 Z1698 65) 101),(R Z2486 u108 108),Z3668⟩,⟨Z928,(R u37 Z1906 37),(R u101 (R u85 Z2746 85) 101),(R Z3938 u62 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
