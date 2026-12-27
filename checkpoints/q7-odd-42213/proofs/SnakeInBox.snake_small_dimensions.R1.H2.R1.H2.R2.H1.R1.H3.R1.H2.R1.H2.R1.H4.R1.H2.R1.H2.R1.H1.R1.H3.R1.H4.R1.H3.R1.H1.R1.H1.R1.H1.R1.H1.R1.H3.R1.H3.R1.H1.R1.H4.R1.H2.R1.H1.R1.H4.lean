import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2639507 : Store4 := (node (node (node (node (node (lf 57349) (lf 1925293) (lf 14966972615) (lf 1153058410315186360)) (node (lf 918828892453707908) (lf 797232803100295312) (lf 14967087323) (lf 3277083)) (node (lf 1286173) (lf 4094124085) (lf 1892455) (lf 15771762704)) (node (lf 125906229502117) (lf 125907840311429) (lf 8855504637150434525356) (lf 131953475846196))) (node (node (lf 1597587) (lf 12685025453) (lf 7583965201) (lf 68727664902236)) (node (lf 7674638247921714299016) (lf 33538661834773) (lf 6241755165) (lf 3309867)) (node (lf 990895282853224588) (lf 139100906021045) (lf 9076870068535266164902) (lf 131951865233436)) (node (lf 56628540137479) (lf 5436399685) (lf 1080995317913796782) (lf 15302418532))) (node (node (lf 2617319431) (lf 7449600047) (lf 1744981) (lf 8188051518)) (node (lf 29139004465171) (lf 34088551858198) (lf 1135028616360984732) (lf 3277139)) (node (lf 270353) (lf 12819325111) (lf 1117024664621449384) (lf 15302156388)) (node (lf 8486285992611741450374) (lf 1794255) (lf 9445818464107209818288) (lf 15772319828))) (node (node (lf 9740061023700435124228) (lf 3288703017) (lf 122060287918278) (lf 3350935)) (node (lf 14497022088) (lf 12416622761) (lf 106993846205060452603936802) (lf 3342703)) (node (lf 55528357437477) (lf 811075) (lf 68726792429645) (lf 116559507521576)) (node (lf 101716705222821) (lf 14832738501) (lf 2056371) (lf 16643981419)))) (node (node (node (lf 548871) (lf 1532067) (lf 16040714383) (lf 1024123)) (node (lf 11745222791) (lf 3959857203) (lf 14698569883) (lf 3195173)) (node (lf 3394345040695296950284) (lf 68723570860085) (lf 60480052543526) (lf 10469269532)) (node (lf 8412526040113757855906) (lf 1026932878448541828) (lf 7584211047) (lf 13087719478))) (node (node (lf 2483101701) (lf 15906218149) (lf 131955422773452) (lf 141304224522429)) (node (lf 1204243) (lf 32988906012692) (lf 105181121517887267174711324) (lf 3350935)) (node (lf 14966546575) (lf 139100905971869) (lf 128108608659625) (lf 11275624488)) (node (lf 100617059377319) (lf 4698177544) (lf 62129856946225) (lf 1925187))) (node (node (lf 4765048839) (lf 12819226791) (lf 50583239802948) (lf 17249042680)) (node (lf 46732801187861) (lf 855785096552530086) (lf 1827035) (lf 3195235)) (node (lf 10805813393) (lf 4228358177) (lf 876643) (lf 1925155)) (node (lf 22542605918217) (lf 1053962173398220994) (lf 1007699) (lf 126459138850916))) (node (node (lf 9731907717) (lf 3288670225) (lf 135254830104774) (lf 3178773)) (node (lf 1270046982634954770) (lf 4228358203) (lf 59930162274341) (lf 85771570872336)) (node (lf 55528894341157) (lf 1859779) (lf 110016382146554406048989228) (lf 15771959336)) (node (lf 101716705222793) (lf 8707854109071898083468) (lf 1126035161941164210) (lf 136355548954736)))) (node (node (node (lf 1106053) (lf 3288703013) (lf 7583965263) (lf 1007675)) (node (lf 26940249612297) (lf 12282405043) (lf 6241869909) (lf 3211559)) (node (lf 121506572230797) (lf 4094009373) (lf 131407277777095) (lf 100066027552796)) (node (lf 30239724216359) (lf 5302181895) (lf 7584210991) (lf 12214689846))) (node (node (lf 11074084997) (lf 8707709976289488437388) (lf 5704933395) (lf 1139548160517701820)) (node (lf 1812127763) (lf 103916265447589) (lf 139103053717709) (lf 3227975)) (node (lf 122056529363086) (lf 1564735) (lf 136905372803301) (lf 12215148598)) (node (lf 127005875314855) (lf 630851) (lf 62129789599792) (lf 16107724912))) (node (node (lf 13355835527) (lf 16040583343) (lf 990910679573217476) (lf 3187075)) (node (lf 10182981059645083369476) (lf 1107989974287311014) (lf 6376005665) (lf 3178861)) (node (lf 417827) (lf 4161241120) (lf 1925347) (lf 16107462768)) (node (lf 22542538801160) (lf 7315529805) (lf 679987) (lf 138553766936676))) (node (node (lf 9887797121270329483268) (lf 91882494582086001678942224) (lf 16711885013) (lf 3326229)) (node (lf 10537361555) (lf 8254906427) (lf 59380406452260) (lf 98965710602256)) (node (lf 88255274414894044026257412) (lf 6778691653) (lf 132507057823949) (lf 100067638165556)) (node (lf 8560118005452542083208) (lf 7449747535) (lf 2023655) (lf 8560118005452542083208)))) (node (node (node (lf 1204359) (lf 4094009381) (lf 7583965261) (lf 1135045110511911098)) (node (lf 114908697059469) (lf 12282388627) (lf 6241820749) (lf 3162411)) (node (lf 990879889489084556) (lf 68723570810925) (lf 9076870068535266394310) (lf 125354795368476)) (node (lf 56628540153895) (lf 13893165191) (lf 110620845065368920025317422) (lf 138550679928886))) (node (node (lf 13221798021) (lf 7449485359) (lf 14295916691) (lf 8255168575)) (node (lf 3025491222364862709779) (lf 103366241173668) (lf 1135028616763703500) (lf 3244363)) (node (lf 122058542629006) (lf 516151) (lf 1117024664621465828) (lf 1597603)) (node (lf 127005338427527) (lf 1679555) (lf 141303419314353) (lf 16913031292))) (node (node (lf 1140924423) (lf 3288719401) (lf 14564352199) (lf 3260675)) (node (lf 14564139145) (lf 136901614297269) (lf 6308888608) (lf 3211631)) (node (lf 1466531) (lf 1597507) (lf 62129722662989) (lf 98967321215016)) (node (lf 101716705222823) (lf 14027432133) (lf 2023635) (lf 136354877866086))) (node (node (lf 95118293049477) (lf 97318390276241) (lf 8255152219) (lf 3277079)) (node (lf 120409073885339) (lf 12819325107) (lf 1062977070778040484) (lf 116557896908816)) (node (lf 99517145063557) (lf 55531042021381) (lf 132507057627309) (lf 125356405981236)) (node (lf 483373) (lf 14027448519) (lf 141303956300009) (lf 483373))))) (node (node (node (node (lf 155653) (lf 1433763) (lf 16040714439) (lf 1153058410315055288)) (node (lf 9731956871) (lf 1080961229026328744) (lf 14832853203) (lf 3293467)) (node (lf 33537319477269) (lf 4094124061) (lf 61029808365607) (lf 131951059927056)) (node (lf 125905692565637) (lf 125908377182341) (lf 9298240007368015970476) (lf 136351522422836))) (node (node (lf 873787397950718084) (lf 15906250925) (lf 7583965201) (lf 68727664902204)) (node (lf 7674638256168252850316) (lf 29140480991253) (lf 8389369885) (lf 3326251)) (node (lf 14966595739) (lf 139100906021021) (lf 9076870067985174806694) (lf 136349911810076)) (node (lf 88858040197222780681601030) (lf 4765294601) (lf 1080995317913600174) (lf 15435874371))) (node (node (lf 4764803079) (lf 11879702695) (lf 51132995625029) (lf 7382745150)) (node (lf 46731190509587) (lf 30239925518358) (lf 1826911) (lf 3277149)) (node (lf 1319069) (lf 12819292335) (lf 1925227) (lf 15435874339)) (node (lf 8486322024707295297670) (lf 1925327) (lf 9445818464106941382832) (lf 131955623329876))) (node (node (lf 9731907719) (lf 62125695672361) (lf 135254830153938) (lf 3211529)) (node (lf 118759605141640) (lf 16711622837) (lf 15504023779) (lf 3252619)) (node (lf 29139809902597) (lf 1614019) (lf 68726792429613) (lf 125355600674856)) (node (lf 97318121808009) (lf 15906480325) (lf 1859795) (lf 16644923512)))) (node (node (node (lf 286739) (lf 1925307) (lf 8781650092566125265038) (lf 8389615707)) (node (lf 13892706439) (lf 3557187603) (lf 16846119067) (lf 3227941)) (node (lf 3394471143134332141580) (lf 4094074925) (lf 56631426072614) (lf 10940022812)) (node (lf 8412490009117514285188) (lf 1026937276495052932) (lf 62129856897103) (lf 116560447045686))) (node (node (lf 2483200005) (lf 12684992653) (lf 114912791199888) (lf 1153060609606910172)) (node (lf 1543675923) (lf 29140413874196) (lf 139103053766869) (lf 3227973)) (node (lf 14966841499) (lf 139100905906333) (lf 136905372803303) (lf 12080021539)) (node (lf 96218610196615) (lf 5369282568) (lf 62129722499121) (lf 1597547))) (node (node (lf 11208302727) (lf 11745419407) (lf 50583239802900) (lf 17249042672)) (node (lf 46732801122309) (lf 9076653869361651925158) (lf 1827023) (lf 3228003)) (node (lf 1335331) (lf 4228259873) (lf 1007723) (lf 1335403)) (node (lf 26940786663433) (lf 1679437) (lf 1007667) (lf 15772450916))) (node (node (lf 11342520453) (lf 7583703081) (lf 16711885013) (lf 3227925)) (node (lf 1270064574820999186) (lf 4094124083) (lf 59380406698052) (lf 9663963152)) (node (lf 55528894275589) (lf 1613893) (lf 110016824881924623630434348) (lf 131952670539816)) (node (lf 128105521225897) (lf 1695823) (lf 16712130791) (lf 138554572243056)))) (node (node (node (lf 1204357) (lf 4094042157) (lf 7583965263) (lf 16980599003)) (node (lf 44533509398537) (lf 12550840499) (lf 8389369947) (lf 3227943)) (node (lf 121508719730843) (lf 8389107757) (lf 128108608413863) (lf 10469531676)) (node (lf 25841275035655) (lf 6912794631) (lf 7449927759) (lf 15772074038))) (node (node (lf 13221568645) (lf 1433647) (lf 12470404363979179180050) (lf 1153060608667254972)) (node (lf 3422740499) (lf 846777897163571364) (lf 121510330736797) (lf 3342663)) (node (lf 122058542678170) (lf 4228341815) (lf 132506789388457) (lf 548899)) (node (lf 127004935774343) (lf 745549) (lf 62129655382064) (lf 16643981379))) (node (node (lf 13356032135) (lf 16040452239) (lf 120960776315090) (lf 3195139)) (node (lf 152833659912198) (lf 1107989974220161190) (lf 6241787937) (lf 3244397)) (node (lf 811043) (lf 34088887386144) (lf 2056427) (lf 16644333688)) (node (lf 26391030841352) (lf 6241755205) (lf 67076786634802) (lf 15435915366))) (node (node (lf 86321394720901) (lf 97318524493969) (lf 1794139) (lf 3162391)) (node (lf 12550643867) (lf 4501284810151336230938) (lf 130307766132901) (lf 100065222246416)) (node (lf 99517413531813) (lf 5704818693) (lf 132507057823917) (lf 12080144436)) (node (lf 8560118009301034123400) (lf 6375989319) (lf 16577781943) (lf 8560118009301034123400)))) (node (node (node (lf 1335431) (lf 7315234853) (lf 5436448785) (lf 2072701)) (node (lf 114908697043081) (lf 12550824083) (lf 8389369941) (lf 3195179)) (node (lf 990895282853224602) (lf 68723570810909) (lf 9076870068535266394278) (lf 126454307012636)) (node (lf 56627600613383) (lf 127007486173319) (lf 132507192058063) (lf 14227767363))) (node (node (lf 882795696314450053) (lf 4228243495) (lf 1794259) (lf 7449862207)) (node (lf 12013756563) (lf 103366442524836) (lf 995415378645057692) (lf 3260747)) (node (lf 1318945) (lf 516143) (lf 1080992019110461608) (lf 14227767331)) (node (lf 127005875298439) (lf 1794253) (lf 9445818464107210014928) (lf 125358553464916))) (node (node (lf 2751537159) (lf 62125695688745) (lf 14967054535) (lf 3293443)) (node (lf 12349341832) (lf 12416639145) (lf 6174670880) (lf 3244399)) (node (lf 1859747) (lf 565315) (lf 62129722662957) (lf 100066832859176)) (node (lf 97318121824393) (lf 14832771277) (lf 2023603) (lf 138553901154406))) (node (node (lf 112710479093893) (lf 132503030833321) (lf 6376087635) (lf 3293463)) (node (lf 14698111123) (lf 12819325083) (lf 1044961022799544484) (lf 125353990062096)) (node (lf 125906229469349) (lf 97926681115943859833552900) (lf 139104127590605) (lf 126455917625396)) (node (lf 10994736881380318609442) (lf 14966989007) (lf 141303956185305) (lf 10994736881380318609442))))) (node (node (node (node (lf 548869) (lf 1532079) (lf 13893165199) (lf 1121531562716496056)) (node (lf 11745239183) (lf 1466419) (lf 14832853147) (lf 3326235)) (node (lf 51129505521685) (lf 8389107771) (lf 61029808136231) (lf 136349106503696)) (node (lf 125906229436549) (lf 1026937276964839618) (lf 9298226494919463764140) (lf 138550545711156))) (node (node (lf 1089541) (lf 12684992677) (lf 132505178595473) (lf 68727664771132)) (node (lf 7674638256168252850312) (lf 33538661720085) (lf 68725718556749) (lf 3178801)) (node (lf 14966841505) (lf 103915996946589) (lf 132506789404901) (lf 138548935098396)) (node (lf 88859811084653856798556166) (lf 5436383241) (lf 1076488969238724782) (lf 15436636262))) (node (node (lf 2617434119) (lf 12819243183) (lf 51132995624981) (lf 67077592039486)) (node (lf 46732801122323) (lf 34088551759894) (lf 778331) (lf 3293533)) (node (lf 10805813393) (lf 105015844192430) (lf 893035) (lf 15436374118)) (node (lf 1384489) (lf 1794243) (lf 9445818463007429755056) (lf 136353669906516))) (node (node (lf 92918464454791) (lf 3288702993) (lf 135254427451590) (lf 3293449)) (node (lf 118759605141640) (lf 16711622825) (lf 1876069) (lf 3187075)) (node (lf 55528894308389) (lf 1630403) (lf 110016824881924623630630988) (lf 126455112319016)) (node (lf 128104984289445) (lf 13758931085) (lf 1859763) (lf 16912449643)))) (node (node (node (lf 548883) (lf 1053944579064430754) (lf 1712209) (lf 8389615675)) (node (lf 13892968591) (lf 3959873587) (lf 9224371956933029675162) (lf 3309861)) (node (lf 103914654638235) (lf 4094074909) (lf 60480052314150) (lf 92369446043676)) (node (lf 8412526040113556504708) (lf 1630279) (lf 62129856897071) (lf 125356540198966))) (node (node (lf 4630683653) (lf 15906349229) (lf 1728595) (lf 1153060609606910140)) (node (lf 3422724115) (lf 32988905898004) (lf 121510733455517) (lf 3293509)) (node (lf 14966841487) (lf 1135011022429913260) (lf 132506789404841) (lf 12080930868)) (node (lf 127005338443943) (lf 5369266184) (lf 62129789829200) (lf 1925315))) (node (node (lf 13355786375) (lf 16040452263) (lf 46734747664404) (lf 17249009904)) (node (lf 10182836931262867980292) (lf 1107989974287311026) (lf 6376104017) (lf 3309923)) (node (lf 303139) (lf 4094042145) (lf 1941739) (lf 1925283)) (node (lf 26940786647049) (lf 5436448837) (lf 811091) (lf 131956697071716))) (node (node (lf 11342585993) (lf 62125695639569) (lf 1777877) (lf 3277077)) (node (lf 1270064576834273307) (lf 8254890043) (lf 59380406698020) (lf 10939924496)) (node (lf 88253503491431971867082756) (lf 5704884293) (lf 110016824868412175078228012) (lf 136350717116456)) (node (lf 6789194545579406164104) (lf 5436465223) (lf 2040055) (lf 138555109113976)))) (node (node (node (lf 1335429) (lf 3288702989) (lf 663629) (lf 16980598971)) (node (lf 2951695242168969052168) (lf 12148170899) (lf 6241869853) (lf 3309863)) (node (lf 121508719730829) (lf 8389107741) (lf 127008828350631) (lf 13087506460)) (node (lf 56628003282983) (lf 12027736546106338197510) (lf 7449927727) (lf 131953610063926))) (node (node (lf 11074117765) (lf 3288719399) (lf 1745107) (lf 8255299679)) (node (lf 5570224147) (lf 103366442524850) (lf 139103053717661) (lf 3162443)) (node (lf 999903581619568782) (lf 516155) (lf 136904835899561) (lf 1597475)) (node (lf 100617059360903) (lf 12175328519692063703106) (lf 141303419363565) (lf 16644595832))) (node (node (lf 891803995215036551) (lf 8781505959783715618958) (lf 118761551708356) (lf 3227907)) (node (lf 152835740327942) (lf 101717107974313) (lf 6308986960) (lf 3309933)) (node (lf 1351843) (lf 4161142816) (lf 1941613) (lf 16912449571)) (node (lf 26391030824968) (lf 7315497029) (lf 2056439) (lf 15772467302))) (node (node (lf 95118293082253) (lf 132503030849705) (lf 6376104027) (lf 3211543)) (node (lf 14698127515) (lf 12819341499) (lf 128108474179749) (lf 9664225296)) (node (lf 95119098552453) (lf 6778560517) (lf 139104396091597) (lf 13087703092)) (node (lf 8560118009301034107016) (lf 7449731143) (lf 2023607) (lf 8560118009301034107016)))) (node (node (node (lf 1597575) (lf 7315365933) (lf 925777) (lf 68727732019293)) (node (lf 6493974569610265067656) (lf 6863008549520194945170) (lf 6241820701) (lf 3244331)) (node (lf 8117414157133615939724) (lf 95509714816837451367415836) (lf 8781695141208057757862) (lf 10469859356)) (node (lf 30239724199943) (lf 15503777927) (lf 132507192058031) (lf 14228676692))) (node (node (lf 1105927) (lf 7449468967) (lf 1728659) (lf 8188182622)) (node (lf 14161240211) (lf 1499191) (lf 1135028616763703452) (lf 3293515)) (node (lf 2214830097) (lf 4228341815) (lf 1117020816129425576) (lf 14228414548)) (node (lf 6715398561535624495238) (lf 1925325) (lf 9445818464107210014896) (lf 126458065109076))) (node (node (lf 2751537157) (lf 3288719377) (lf 14967005383) (lf 3318163)) (node (lf 14496825480) (lf 136901614297257) (lf 1859683) (lf 3285391)) (node (lf 1351717) (lf 581699) (lf 68727060930637) (lf 11274838056)) (node (lf 128104984289447) (lf 15906513101) (lf 2056419) (lf 16107044971))) (node (node (lf 112711552966797) (lf 132503030833297) (lf 8255168603) (lf 3326231)) (node (lf 14698373275) (lf 9224227824150620029082) (lf 1062975421309026468) (lf 126453501706256)) (node (lf 125905424130181) (lf 125908377247941) (lf 139104127590573) (lf 12080472116)) (node (lf 1433773) (lf 16040730831) (lf 141303956185273) (lf 1433773))))) (node (node (node (node (lf 155655) (lf 1925295) (lf 16040845519) (lf 2056315)) (node (lf 13892722831) (lf 3691421747) (lf 16846151899) (lf 3178789)) (node (lf 51131384569869) (lf 33539064504349) (lf 60480052543558) (lf 138548129792016)) (node (lf 6641602578041397330052) (lf 954875284410613892) (lf 1957999) (lf 12214362166))) (node (node (lf 1409359877) (lf 11611185293) (lf 132505178579089) (lf 68726725247036)) (node (lf 7674638256168252833928) (lf 32988906012708) (lf 68725718556701) (lf 3277117)) (node (lf 12819062927) (lf 139100905971885) (lf 136904835916005) (lf 11274616867)) (node (lf 88859811120685952352403462) (lf 5369282628) (lf 1974385) (lf 876611))) (node (node (lf 4764917767) (lf 16040468655) (lf 51132995510293) (lf 141304224751857)) (node (lf 29139004465157) (lf 105015777091751) (lf 778319) (lf 3318163)) (node (lf 1319057) (lf 4228358193) (lf 909419) (lf 876579)) (node (lf 26940786663461) (lf 1925339) (lf 1007715) (lf 138552693194836))) (node (node (lf 11342520455) (lf 7583703085) (lf 135254830153926) (lf 3293453)) (node (lf 1269787) (lf 1116994424628740264) (lf 59930162520101) (lf 3219847)) (node (lf 55528088969221) (lf 1728707) (lf 110016824881924623630630956) (lf 11275165736)) (node (lf 128104447385737) (lf 15906480269) (lf 1728691) (lf 16913358972)))) (node (node (node (lf 9518817198302440767492) (lf 1417261) (lf 663631) (lf 1007707)) (node (lf 927837190414786694) (lf 3691405331) (lf 1810525) (lf 3326245)) (node (lf 103914386186381) (lf 8389107765) (lf 135805726957799) (lf 98966515908636)) (node (lf 1368103) (lf 6912860231) (lf 7584211023) (lf 126456051843126))) (node (node (lf 4630814725) (lf 15906218125) (lf 6107603027) (lf 1153060609606779068)) (node (lf 5570207763) (lf 101716973740197) (lf 139103053766813) (lf 3211591)) (node (lf 104464343318670) (lf 1135011022429847708) (lf 136904835915945) (lf 12214255651)) (node (lf 100616656707719) (lf 647245) (lf 62129789829168) (lf 16107044931))) (node (node (lf 11208351879) (lf 12819226767) (lf 50583239688212) (lf 3162371)) (node (lf 10182981046450943836164) (lf 1107986675685277862) (lf 6376103969) (lf 3342691)) (node (lf 319523) (lf 4161241136) (lf 1958123) (lf 16107044899)) (node (lf 26391030841380) (lf 6241787981) (lf 811059) (lf 136354743648356))) (node (node (lf 756683911430455428) (lf 7583703057) (lf 2040025) (lf 3293461)) (node (lf 1270064576834265106) (lf 4228341787) (lf 55531914428452) (lf 92368640737296)) (node (lf 88255274378863047984037892) (lf 6778626117) (lf 139104396091621) (lf 138549740404776)) (node (lf 8560118009301034123428) (lf 6376005711) (lf 16712130743) (lf 8560118009301034123428)))) (node (node (node (lf 1597573) (lf 7315267629) (lf 7583965261) (lf 16846119099)) (node (lf 2951695242168969035784) (lf 12550856883) (lf 68725718605909) (lf 3326247)) (node (lf 846764701413228684) (lf 33538661785629) (lf 131407143297191) (lf 116558702215196)) (node (lf 30239321546759) (lf 15503843527) (lf 7449731119) (lf 136351656640566))) (node (node (lf 13221601413) (lf 4228259887) (lf 14698586323) (lf 8255299647)) (node (lf 3422773267) (lf 101167217918116) (lf 139103053652125) (lf 3195211)) (node (lf 122058542678158) (lf 4228309039) (lf 136905372803241) (lf 1335363)) (node (lf 127005875364007) (lf 1695949) (lf 141303419314385) (lf 16912449603))) (node (node (lf 1122313) (lf 1450033) (lf 120960776315076) (lf 3252619)) (node (lf 14564139169) (lf 12416639157) (lf 6308986912) (lf 3342701)) (node (lf 1368227) (lf 4026925088) (lf 68727060930661) (lf 16912769148)) (node (lf 97318121824421) (lf 7315628109) (lf 2023651) (lf 131956831289446))) (node (node (lf 112710479126669) (lf 132503030849681) (lf 6241869907) (lf 3227927)) (node (lf 120407060603027) (lf 12685107355) (lf 1062977070778040516) (lf 13087408144)) (node (lf 125905692598437) (lf 55531042086981) (lf 139104396091565) (lf 116560312827956)) (node (lf 385069) (lf 7449862223) (lf 2039929) (lf 385069)))) (node (node (node (lf 1335443) (lf 11879686309) (lf 663569) (lf 68726792364093)) (node (lf 7674566190327676371080) (lf 1482805) (lf 8389369933) (lf 3260715)) (node (lf 990895282651873420) (lf 103916399665309) (lf 9076843046387410583718) (lf 15771861020)) (node (lf 56628540203047) (lf 1035941177349128326) (lf 131407143362735) (lf 15301640259))) (node (node (lf 1543577607) (lf 4228243471) (lf 14698569875) (lf 8188182590)) (node (lf 115460667555987) (lf 34088551858214) (lf 1135028616763637916) (lf 3342667)) (node (lf 270365) (lf 4228309039) (lf 1117024664621465768) (lf 15301640227)) (node (lf 8486322024707362447522) (lf 1695939) (lf 8892402629997261095088) (lf 14227955796))) (node (node (lf 2751602697) (lf 7583703087) (lf 1108007568621060294) (lf 3326211)) (node (lf 14497022112) (lf 16711622839) (lf 6913040483) (lf 3309935)) (node (lf 29140078370853) (lf 680003) (lf 68727060930605) (lf 13087604776)) (node (lf 128104447402121) (lf 14027432077) (lf 2056403) (lf 16108052592))) (node (node (lf 918828891648401540) (lf 132503030800529) (lf 4501428942933745877018) (lf 3244315)) (node (lf 981886983818403986) (lf 1548349) (lf 1062977070777794724) (lf 9664552976)) (node (lf 99517413499013) (lf 117111747289221) (lf 139104127393965) (lf 15772057652)) (node (lf 1417379) (lf 14027448463) (lf 1153058410315186392) (lf 1417379))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb2616485db05a1 0x1902168c2910599 0x89c08b47ef8c12 0x172422447f1844a) (w 0x172432047f38c42 0x176c2f2851a8feb 0x1fe62c4863e8fef 0x19043fdc5cb0581)) (q (w 0x1ffe14382c08ffb 0x119a400c0f1022d 0x1de2230c4610bb2 0x119e3c087850ade) (w 0x1f0c3e3856f0f75 0x20162ea862a9007 0x1db2403c6e70d6d 0x13ba404c2e105c6))) (q (q (w 0x15bc27b480b8b9a 0x1d641728782901b 0xce432048099012 0x20460d98054901f) (w 0x34a409c143025d 0x50c06d48158cea 0x20660a18130902f 0x19ea40dc2870555)) (q (w 0x1784316465d8cba 0x1a8436386bc8cf7 0xb3a40ec1fb076a 0xa5415a481f835e) (w 0x7ec33086a29043 0x208e21a84528d47 0xb32412c1af0591 0x173c27748278532)))) (q (q (q (w 0x20ae194862e9053 0x372416c33106a9 0x1b8c33b482f8286 0x20c625a84528cef) (w 0x20ce3ac82db0ee1 0x20cc17082d70eb5 0x1c3416d87109067 0x19f6330867c906b)) (q (w 0x8a41bc21f0419 0x1e423dac7530f6a 0x18ca41cc76705b6 0xad241dc4b70aea) (w 0x1554319483d8652 0x21063078640907f 0x210e2ec85e7059d 0x7ea422c5d10899))) (q (q (w 0x162432146a18d42 0x212620185a4908f 0x212e24083e10791 0x213621f80f70919) (w 0x1cc4427c5f5059d 0x20f2428c15702b2 0x594156483d8522 0x215614382a890a7)) (q (w 0xd5242bc4a30c49 0x216e19c885984d6 0x114a42ec6090c49 0x1862425c4551096) (w 0x121e1038205090e 0x212e21a884b08c5 0x217e16f82e30ee1 0xafa430c2df0f15))))) (q (q (q (q (w 0x59415348638672 0x219e30b85e890cb 0xaa2434c31b054d 0x201c36c486b8ba2) (w 0x21b62cc8807876a 0x1a74437c6e30ca9 0xc9c1064871801e 0x21d62aa85b290e7)) (q (w 0x1ae2190c32110e5 0x21be1da800f10de 0x1232439c287054d 0xd4a43bc0f5095e) (w 0xd4e31d863105fe 0xad243cc57b09f1 0x173c15f487b85fe 0x21fe14382be90fb))) (q (q (w 0xc8e191832b0419 0x59427748818242 0x4c417d83449107 0x198432f4885826e) (w 0x198614a80be8cbf 0x221e22485cd09d5 0xad41a082250419 0x222614882d1056e)) (q (w 0x332445c2970bd1 0xa3c224844b06e6 0x194433482bf0ba2 0xc1418a81fb0d32) (w 0x126c3108625043a 0x73a446c3390c12 0x12242f4488f82ca 0x224614b820c8913)))) (q (q (q (w 0x21fa449c6090c41 0x184c2f448958672 0x1274064844a912f 0x226e0ae82aa9133) (w 0x136a44ec30f0551 0x88c2dd489f883a 0x7640de48a18b86 0xc3c1ab48a38486)) (q (w 0x229e20e83aa914b 0xc3c454c55f0c45 0x22b62d486229157 0x1362457c4c908c5) (w 0xdc422748b18846 0x22d61b884489167 0x195632b8655001d 0x195e15585d10895))) (q (q (w 0x161245bc30f0c49 0x16162de85c307ba 0x219a45cc0f30265 0xe40c348678876) (w 0x22f61b887789177 0x1e3245fc6a30dc1 0xf5431048c186e2 0x6dc44882cc9187)) (q (w 0xa443bf489182ae 0x231e0d6820c918b 0x472464c3310c7d 0x21c40fd411d81e6) (w 0x232e20f84da90e3 0xe9a466c5cb0551 0x1a740fd48cf883a 0x23462e384ea8d3b)))))) (q (q (q (q (q (w 0x83235cc6b90769 0x1892192c325063e 0x235622488d38b92 0x222a46bc371074d) (w 0x76410681bd0c2a 0x55c2e188a10486 0x236620e88d69143 0xaaa46dc26b111d)) (q (w 0x89415a48dd908a 0x238624e889e91bf 0x48205dc0bb0539 0x3cc17e48e380e6) (w 0xb6616c82d085fb 0x1902472c57d09f1 0x23a643188e78b96 0x3a475c4990891))) (q (q (w 0x135a327c6510c9e 0x126c26b4651893a 0x228e0ab88a291db 0x22fa477c49d0e21) (w 0x19041208599066a 0x123c22948bf8c7a 0x23ce1c184fa91e3 0x74247ac30f0c45)) (q (w 0x1d405148f782ca 0x23ee2e5862491f3 0x9f405148fd8552 0xa6407880be91ff) (w 0x240e1cb884a9203 0x27405280770851 0x4fc1aa49058292 0x17c37889050e1e)))) (q (q (q (w 0xce41cb88a700ae 0x191c125878104d6 0x20244518785037a 0xb7c42f82e305ca) (w 0x14c1c685f702ae 0x238609f88e09147 0x228c483c46f0c09 0x17fa451c5130bd6)) (q (w 0x144c2f588a308de 0x144c2f589069147 0x16c453490985be 0x2436034809e9217) (w 0x1812487c0f11031 0x22ec27b491188e2 0x13ea45dc57b10f2 0xa740098187070e))) (q (q (w 0x22ec1e486130bd2 0xa7421d83c8853b 0x22543ca429d9176 0x22543c648bb91b2) (w 0x191c1c6818f1176 0x81c2ff884b053a 0x14c0de81fd040a 0xa7c237860505ca)) (q (w 0x218214ec15706ca 0x63c14e88bb912a 0x14c0de82071096 0xd94237860505ca) (w 0x144c2f5839702ae 0xa7648488a30a2a 0xa743cc818f1129 0x17a214ec8a31212))))) (q (q (q (q (w 0x38a05ec0ff017a 0x32415448a3828e 0xeaa489c31b11b3 0x155c310491580ae) (w 0x246616f8906922f 0x118c21d843d01fd 0x92409b81390286 0xb940de82050496)) (q (w 0x14c0ab846f0c0a 0x17ac26189091237 0x203c388491d8a26 0xa1405d89131026) (w 0x246c22e84870bd2 0x6f4102824b0492 0x55c237860505ca 0x182414f861b00a6))) (q (q (w 0x144c2f5891d1212 0x135a22ec29d0a2a 0x1e2a243c4a3027e 0x244e0c78911112a) (w 0x122205ec6190179 0x2ec0a180bd0916 0x92c1248139026e 0xb940de8205040e)) (q (w 0xa7c02981571226 0x212c407878a8177 0x2f6200836508de 0x6f4244c2e51221) (w 0x2ec05e82070f82 0x14c2f581571212 0x182430d85150a26 0x118a05dc45d053a)))) (q (q (q (w 0x122e23880bd886a 0xd9448145158f82 0x212e2f584710c33 0x212c23788bb0c09) (w 0x117405d84c30a2a 0x2ee28985eb031e 0x243222ec26906ad 0xbdc196451580e6)) (q (w 0x212e078813085ef 0x223245dc2e30c09 0x217c17281bd0466 0x14c0ab818f05be) (w 0x22ec302877d0e56 0x18643bb488d88de 0x11bc45d877f111a 0x2ec14e85130bd6))) (q (q (w 0xa760a084da8177 0x126c42e46198846 0x240e304880e911b 0x115a484c5eb0bfd) (w 0x10d422a445786d6 0x244e16f82cc921b 0x170e2e183dd0b79 0x191628385c70c89)) (q (w 0x18b42f0821f0565 0x214052421f8446 0x246e2c4863c8447 0x17ac29384e30a3d) (w 0x247e21e8464923b 0xdac27e49218bea 0x249626f85089247 0x168a493c053059d))))))) (q (q (q (q (q (q (w 0x89c09049298806 0x164c2ca881c9257 0x24be271851a925b 0xb34498c2490381) (w 0x38a499c5e71086 0x249c49849358096 0x24c623282cf059a 0x141a49bc5890a11)) (q (w 0xe8422449398b8e 0x24f6304863c9277 0x188a498c8511261 0xe34291493f8aae) (w 0xb3a4a1c5871283 0x1812289c4650a26 0x9524a2c5eb0a4e 0xe342854255810a))) (q (q (w 0x252601882ba928f 0x1f9a4a5c56f0c59 0x16243de494d8c5a 0x91441b494f8f86) (w 0x25461b583ac906f 0x3a4a9c5f10a45 0x17c428f465f8cbe 0xeb24aac4e30a4a)) (q (w 0x21409b495780be 0xb4412482ce92b3 0x237c15b495b8522 0x63c19882c891bf) (w 0x257e2c485ae92bb 0x18c24b0c4df0a15 0x256c44449638c0e 0x1c1c13687ea9113)))) (q (q (q (w 0x259e15e885092cb 0x148a4b4c4e30a31 0x182431f496b8b0e 0x1e6418a871092db) (w 0x25c62ee84fc92df 0x6fa4b9c3710fa1 0x153c2d241bf82ae 0x16862a785a08b4b)) (q (w 0xe121cfc365073d 0xd8c1c3438586c6 0xe261b18388870f 0x6f21c5c3630715) (w 0x55c0e141bd82ae 0x7060ab81c08387 0x16022d1c54f0b45 0x15342c145818a9a))) (q (q (w 0x62e0aa818a8b07 0x6320c3c155030d 0x5540c4418d82aa 0x21262a788488313) (w 0x244216cc5ef05b1 0x11b448649758bda 0x20de0aa883692ef 0x1592494c54f1251)) (q (w 0x15142b645658a8a 0x15ae2a2856a8adb 0x159a2b4c5450ad1 0x53c0d145678a8a) (w 0x69e0a781a68347 0x10ca0d2c14f0349 0xd6c1bd443386be 0xe561ae839486f7))))) (q (q (q (q (w 0x16620b6c14d02d9 0x152427045998a8e 0x5be0a6816e89c3 0x244a0b8c14d02e1) (w 0x52428a49138bde 0x87e193821e8a2b 0x24ca193c5f31121 0x17c428945d98bb2)) (q (w 0x22462a3892c8a27 0x3a496c2bd1261 0x194c007465b8cb6 0x3e32c800e8ca7) (w 0x7ea32cc69903f5 0x1a7c0fd46998d36 0x1a6e35a83b483f7 0xed234fc6b70769))) (q (q (w 0x1af41da46b58d76 0xed635f83b48d6f 0x1382219c6c10865 0x1b3c27046bb8d96) (w 0x1afe36484e08d7b 0x19ca270c6cd09c1 0x1b9432c46738dca 0x1a6e372869a8cb3)) (q (w 0x194a344c6e70d11 0x1b9c34c46538dce 0x1a7e373869e8d33 0x19aa35fc6e70d7d) (w 0x1b8c345466b8dc6 0x1a4e37186928d17 0x1ac2355c6e30d55 0x1b8c35d46b18dc6)))) (q (q (q (w 0x3e36e800e8d77 0x1ad20fdc6dd03f5 0x1b1c33246b58dba 0x199e36386668ccb) (w 0x1a0a337c6c70cdd 0x1b1c35646838d8e 0x1b0636386c48d5b 0x1ada32dc6c70cb5)) (q (w 0x1aa434746b78d8e 0x1a1635486848d1f 0x19c234bc6a90d2d 0x1eb401146718d52) (w 0xefe1df80228d53 0x8a1b3c3670045 0x1cd4011436386c6 0x1b1e3d580228d8b))) (q (q (w 0x8a1acc3590045 0xda4011436586ca 0xee61dc802286d3 0x8a1e2c3c50045) (w 0x1e8401146c98ebe 0x1b363ce80228d97 0x8a367c7b90045 0x1e2401146dd8f62)) (q (w 0x1b963d280228dc7 0x8a373c7750045 0x1c5401146f78dee 0x8601083c88047) (w 0xf2238ac7390791 0x741e44017802e 0xf263a68714803b 0x1b12354c74d0d51)))))) (q (q (q (q (q (w 0x1d2c36346c58296 0xd6639b83588d8f 0x1af21b4c15b06d1 0x54c27046bd82a6) (w 0x1afe0a986be89c3 0x1b2235dc1530d75 0x1d0436546c98e52 0x1b3639e86cc8d97)) (q (w 0x1b72367c7570d9d 0x1cc437146dd8ea2 0x1b963a286e48dc7 0x1bda373c72d0dcd) (w 0x1c2c01146ed8dda 0xc9e19382c88047 0xaaa37bc5f51259 0x59427847158b9e))) (q (q (w 0x1ce641482a68e6b 0xc3c392475f82ca 0xa244384775861a 0xab415481630516) (w 0x7401087b48f13 0xd5a3cec7e3002e 0x17cc28f47a1861a 0xa5415b47a58362)) (q (w 0x16243bd47ab82f6 0x9bc1aa47ad8f02 0xc3c18a870e8f63 0x210c0d783668f73) (w 0x24b60d8851a9053 0x24c649f85cb10c9 0x148c499c5870c7d 0x203a49fc5dd0c0e)))) (q (q (q (w 0x93c04e49798c22 0x10742d9497b848a 0x10c4217886e92fb 0x25fe20e83ac90df) (w 0x173415d815d09dd 0x211415449818892 0x6540cd88709307 0x16240cc8508832b)) (q (w 0x1314420487189be 0x104c20c83b49083 0x261e2f08630930b 0x11924c4c5590b59) (w 0x664492498b8bbe 0x15142a385ae931b 0x53c0a681ce931f 0x132421d88769323))) (q (q (w 0x10f405f48778c26 0x3c44cac2951327 0x266624883b4932f 0x266e35b86d50ad9) (w 0x11224cec28f0581 0x131426b499f8922 0x20fa4d1c4911343 0x15c0ea483f891e)) (q (w 0xc740fd86a6934b 0x1a9e24a89a0863b 0x142a4d0c4c30c81 0x13243ce49a78332) (w 0x162428349a98996 0x13a42d949ab89be 0x172c15f44e983aa 0x184424c881c935b))))) (q (q (q (q (w 0x190c32084d50b1e 0x123c22549af9082 0x15542d649b18c62 0x20c03a809c9367) (w 0x26de20c84da936b 0x1f924dcc55709d5 0x26ee2a2854b0c46 0x18824dec0830d9d)) (q (w 0xa342e949bf8a96 0x270e26584609383 0x1e724e2c60d0c49 0x8e431f49c78966) (w 0xd6c22449c9846e 0x8e432149cb86be 0x1b442b549cd846e 0x85c1e889cf8d36))) (q (q (w 0x15144e749d18a8a 0x8d44d689c8939f 0x196435249ad846e 0x275610b856a93a7) (w 0x142a12ac34304a9 0x15144df49d78b9e 0x53c0a681d0937f 0x276e109862693b3)) (q (w 0x27762b08377110d 0x142a4e2c3051389 0x137c27649df808e 0x113c1bb886e89db) (w 0x277a4f0c9cb0896 0x137c27549df808a 0xf4c1eb84f093c7 0xae42f0862e93cb)))) (q (q (q (w 0x275435186d693cf 0x151c31e49d58a8a 0x184432049e98a96 0xf5c27549eb866a) (w 0x27be26f89de93db 0x18f24f8c2ff06a1 0x27ce26384d907e2 0x174a4fac33506a1)) (q (w 0xeaa30ec61d09ce 0xe41b149f7881e 0x27ee01581d093f3 0x5c010801d0d95) (w 0x276e10b89da93fb 0x11824fcc15513f1 0xf4444349ff8986 0xe344ff4a01879a))) (q (q (w 0x280e263864093ff 0x28162a2854909d5 0x42a503c6110c7d 0xf8425f40ef81de) (w 0xf8401d4a0988aa 0x283608880a29417 0x7426584250262 0x10940514a0f8106)) (q (w 0xe5c2054a11810e 0x132c04384250b36 0x28560c782d29427 0x285e1e683d10fe5) (w 0x286635b86d50ad1 0x1b842cc4a1b843a 0x287e35886b8943b 0xc144fa4a21872a)))))))) (q (q (q (q (q (q (q (w 0x96413086a093eb 0x289619d83549447 0x289e2ce81b70a35 0x2072514c5f508c5) (w 0x10bc2244a2b93d6 0x12dc257879c945b 0x28c630a8630945f 0x1122519c4df09dd)) (q (w 0xf841c44a35885a 0x4c51bc45308aa 0x11541b583a89473 0x28f600b83889477) (w 0x28fe229845507c2 0x290625183150c49 0x1ada4a3c94708d1 0x1ae2521c4c7098a))) (q (q (w 0x267a522c4c7098a 0x11ac229499f885e 0xfe42144a47886a 0x106e20d84da9493) (w 0x11a2525c41f09b1 0x178c28f4a4d871a 0x126c3cc4a4f88d2 0x260417f88d494a3)) (q (w 0x1ff619c87fc94a7 0x147c28c824d0379 0xaf442885d894ab 0x296625b812094af) (w 0x48252dc43d06cd 0x2140514a5d80ee 0xfcc26c4a5f84ee 0x1a3c0b64a61874e)))) (q (q (q (w 0x29862078a6094c7 0x29c04180730dc9 0x29960a28997014a 0xdbe1b7856109d5) (w 0xe9a533c9cb0f35 0x9c2534c35d06b6 0x67c15f49d393a6 0xfb42834a6b866e)) (q (w 0xe341d343ed87e2 0x29be10d816c94db 0x100e2888403073d 0x14462f6846f0c05) (w 0x12f626083bb0979 0x16b2260c13f0ca1 0x162449e4a718b12 0x29d62b7862a94e7))) (q (q (w 0x1b2253bc37114a5 0xdc41d44a7981e2 0x29f6026839e94f7 0x13aa4b5c96b0c85) (w 0x145c0e04a7f8aaa 0x136228bc053049a 0x1a40724a81883a 0x2a1603186c89507)) (q (w 0x1192543c6470c05 0x10041cf4a899086 0x1194546c4631517 0x17b4548c43d151f) (w 0x2a5603188a29527 0x2a5e2c5838f0a0d 0x62e15b88df0315 0x237e2b9818109f1))))) (q (q (q (q (w 0x2a6628c80bb0a35 0xed254dc4e309f1 0x1802338c40f0ce2 0x1a406d4a9d8a62) (w 0x2a8621a8464953f 0x170254ec6471539 0x2a62551c555081a 0x2a962f5852709c6)) (q (w 0x273a553c58f0c79 0x201454e4aa98436 0x1a2c35c48058ade 0x2ab61b884ee9557) (w 0xd5a557c2430381 0x112a558c31313b6 0xafa559c47508f6 0x24c255ac14f02a2))) (q (q (w 0x126c4e54931861e 0xad414a89f8956f 0xd741d44ab98576 0x269c3ae4abb86b6) (w 0x1ebc29585370f46 0xd6c1ae83a7083a 0x4fc44f4abd86c2 0x22b6456863e957f)) (q (w 0xd7c560c2870ba5 0x11b42294ac386c2 0xd6c1ae88ce958b 0x2b2619c8350958f) (w 0x2b361868acb827e 0x2b3e31882ff1591 0x15542b784eb0f3d 0x13aa568c36106b6)))) (q (q (q (w 0x2202569c36106b6 0x1ea439b8073010a 0x2b5656387ae9103 0x19bc03880d10211) (w 0x1ccc51182690cce 0xec400680050f4e 0xb840bd82ba8cdf 0x34c33b869c95af)) (q (w 0x1e9c39987ff0602 0x2b1256cc00d0012 0x2b763cd8adb886a 0xad256fc48f093a) (w 0x19bc3ae8ae185c2 0xb041428adf0892 0x7ec18e867901a6 0x243d3873306be))) (q (q (w 0xbfc073835b001a 0x84c4d68ad90ee6 0x2702337c35106aa 0x27061b0835f05da) (w 0x265c14289f90571 0x1e6c38985d312ee 0x2adc18a86090ee6 0xd7c4d6866f15b2)) (q (w 0xd5410982ff06c2 0x272337c3511382 0x484440832304ee 0x299c563848f0f5e) (w 0x11b43cd8ab70f6e 0xd64039806901ba 0x50438986f501e2 0x1ea439b813b027e)))))) (q (q (q (q (q (w 0x220419c866e9103 0x15c1d4466f8f0e 0x2b7e1ad835d1103 0xaa2571c1d70a35) (w 0xa1c572c0c9061a 0x2ba62f8846495cf 0x2bae1b0835b1105 0x299a576c229030d)) (q (w 0xd744d34aef893a 0x25843d149a786c2 0x2bce25a863095e3 0x26b44e082130639) (w 0x181c2e94af586a2 0x2be61b0835f15ef 0x18aa57dc339069d 0x10042324afd95f2))) (q (q (w 0x12c45234aff88c6 0x2c0e24e89ca9603 0x2c160a3806d01b5 0x2c1e22983e108a9) (w 0x1bd2504ca0908a5 0x9a41aa4b099196 0x17ac29585fe9617 0x2c3e19c863e961b)) (q (w 0x1fe2484c5271211 0x2af43c34b118672 0x2c4e1cc8460957b 0x122a4d3c9a70eb9) (w 0xb944d3448b8bda 0x1e1c2f6846f0c0a 0x101c2d149a7957a 0x2c5628f85190372)))) (q (q (q (w 0x11bc2f185ed08c9 0x2adc3db4b17873a 0x17fc3cd86471633 0x2c6e2f68465086a) (w 0x2c6a58ec56f09f1 0x2c542304b1b88de 0xe7458b8b1b08de 0x19bc55e89a70f46)) (q (w 0xce416049a78bda 0x2c4258ac287157b 0xe642344b178c12 0x127456c831c9637) (w 0x272c4d689c10426 0x1e9c399835506a2 0x107c0384ad98672 0x114c24784db0212))) (q (q (w 0x19b4333830d01a2 0x270410981fb0d42 0x1ccc1aa8351135a 0xec400680050f4e) (w 0x11b421a833901ce 0x11b441887130f36 0x186c56c879b086a 0x10d42368830801b)) (q (w 0x272c2698a6880e3 0x4fc38980710f36 0x1e1c4d38649001a 0x2c1c242801c81a3) (w 0x130c23084530732 0x11b421a87a91206 0x1c409f87128213 0x3608487b7001a))))) (q (q (q (q (w 0x2bf2084c5df0c5d 0x18cc1948773050e 0x1c4c56387af15a2 0x1edc4e5848f093a) (w 0x19bc006879b156e 0x1352006c0d10f0e 0x130c48140d1881a 0x1ccc57a83548763)) (q (w 0x372333c3390f4e 0x5ec15b466d95be 0x269e02b80dc8cdf 0x180a454c3131151) (w 0x10ec23149c185c6 0x2b4617285109397 0x189a56cc26b0b61 0xc3c1534adf861e))) (q (q (w 0x2bf6172860495eb 0x2c7e2f6852f08de 0x2c862138077014d 0x1e9e3d3873313a5) (w 0x11524e9c15d09fd 0x4fc3d04b2388da 0x2c9e09f8350964b 0x2c2609d81471611)) (q (w 0x2c24336c46d0cd9 0x1ac1ac4b09891e 0x11243cd4b2980ce 0xd6c1af848f1612) (w 0x2cae0de851a9613 0x107c37a81470cd9 0x19b61ae835b074e 0x2cb63db8ab70f36)))) (q (q (q (w 0x3419481430235 0x2b4e2aa8ad2965f 0x2cb45848af90c61 0x2b4e5698787050e) (w 0x5043d3c2110f4d 0xd441a782a715d6 0x1c4c30883230466 0x1ea439b88d91586)) (q (w 0xce42d38287165a 0x2b7456982ff0f0e 0x2cba46ccad51612 0x23643b98b2d1612) (w 0x2364577871291b3 0x1e7c5848adb0f36 0x46c09d866691b3 0x1e6c58187130652))) (q (q (w 0x2c24006829f15b6 0x363c38b2d0c36 0xd3c11a81c70f4d 0x2b3c19c88950282) (w 0x18c430882ff054e 0x1dcc1438ac315f2 0x15bc5848787001a 0x2b1c59688d90f5e)) (q (w 0x199e21d88ae801b 0x2c623c3c2df0c09 0x1e6c56387af0ade 0x1c4c0a486f48f4f) (w 0xd741d38651083e 0x374457c13b06b6 0x2b0e14882ce91b3 0x13da563c299059d))))))) (q (q (q (q (q (q (w 0x2b3e2f184fb15da 0x2aec569c05701c1 0x133402b88d895bb 0x11045338a691576) (w 0x1bd40a380dc91b3 0x1d7455d805700be 0x2b760068add05b6 0x13dc56e846d0f4d)) (q (w 0x149456a47a789c6 0x4ec41647a78f4e 0x20b600680db0592 0xb4a576c4d306a9) (w 0x174c1428aef8bea 0xd841af83310c6e 0x199434a4af9801a 0x72c04981a300c2))) (q (q (w 0x3415e8009000a 0x63c11e8af915da 0x299c285850714d2 0x11041b0835d1576) (w 0x14236879a800b 0x1e9c3d18add000b 0x24e0d88af08013 0x1d72332c6470c01)) (q (w 0xb5c16d877315d6 0x1c4a576c00d0f4f 0x12743db8773107a 0x345338ab715d6) (w 0x24c3ae4a678f36 0x63c006835d14ce 0x7b412b882c8127 0xa6459484ef02ba)))) (q (q (q (w 0x299c049875d059e 0x25dc006836106b6 0x1e7c576800d0bea 0x14c1cf40098012) (w 0x20b613481d48127 0x382533c1b1059d 0x1345444aeb8066 0x2442576c5f50096)) (q (w 0xd3a578c5ef05be 0x2f257cc33104ae 0x22bc06d40bd8bea 0x15c2248a69099a) (w 0x1e6c1ad835f1576 0x4ec07148af8cda 0x343d388ae9577 0xbc6178834e8f4f))) (q (q (w 0x61a581c693034d 0x48401c8227844e 0x138c29282ff09f2 0x134c2b787a306ae) (w 0x35c5348ad5000a 0x123c16d800915ba 0x2264389835b0892 0x2adc3db82d70ee6)) (q (w 0x1e9c3cf866d0f36 0x2b56006835f115e 0x1d401b818709f1 0x1e8c05384e30a4a) (w 0x3645348005081a 0x1ebc2b782570012 0x52455b87b704d6 0x1d7456a82690dea))))) (q (q (q (q (w 0x1e7c44c871305b6 0x1dcc336879b0f4e 0xd7c00688af05ae 0x16336879b11b2) (w 0x7400b80210d99 0xe7452d40098f82 0x19b62f8846108c6 0x1bd61ce80831021)) (q (w 0x24623cfc0770231 0x146a3d3c5f50a62 0x17cc44547af8be2 0xcf419f881c9023) (w 0x22be01c81869117 0x13e446cc4f7044a 0x1e9627187a49233 0x296e10683231461))) (q (q (w 0x29a606280cb0cbd 0x83256ac49b11a9 0x18ac1168add85ea 0xc6c42b4b098c5e) (w 0x14a43d248578c12 0xa9c10d86268f4b 0x54457a4b198632 0x52c4444af5829a)) (q (w 0x2cb62f78b298e92 0x50c39588690e11 0x54416f80df165a 0x218c3974869829a) (w 0x5440a78869165b 0xb7c596486988de 0x1caa596c151029e 0xc34198872f05b2)))) (q (q (q (w 0x53c1ab835510c6 0x4ec0a1870902a2 0x1c9a597cb2d01be 0x9ac598c6eb00da) (w 0x2cb40708b2f04de 0x1d54323874f08de 0x50c384486990d2 0x2cbe57a872a965b)) (q (w 0x24da599c26b1321 0x1c9a49bc153029e 0x11c422a4b339666 0x144e28986f6966b) (w 0x2ab237bc48f10b9 0xb2259bc153029a 0x24ba59cc1a90686 0x21ec1a84b3b836e))) (q (q (w 0x17d416b8b2890f7 0x5440a788629653 0x2ca65948b3d8e5e 0x276259fc5e7056d) (w 0x843624b4180ae 0x18c25a1c017003a 0xd5c247855505fe 0x108c0a084db0b66)) (q (w 0x19437a442384de 0x2d161ea83a68deb 0x10ca5a3c48f09a9 0xb8c28844338d6a) (w 0x2d2e20e85b09693 0xb8c483c5ed120d 0x13242658b42969b 0x176c15b4b4f8e92)))))) (q (q (q (q (q (w 0x2d4e1708b0496a3 0x36a219c4770865 0x2ca45974b5580ce 0x17ac2958910965f) (w 0x17bc16e86049223 0x2d6618682a696af 0x16025adcb370e7d 0x36a1f3c3e7045e)) (q (w 0x26da2c0c7271682 0x54415549b78932 0x2d06594872b029a 0x1e1a5aec2ff054d) (w 0x9cc11147878bde 0x2d86186870896bf 0xbf25b1c5f31675 0x6c41cf4b65852e))) (q (q (w 0xc3c4464b678802 0x17fc2988b5a911b 0x2d6e43485ed08de 0x1d5418688310e11) (w 0x5340a88af5054e 0x11ac21a8b290e56 0x1d5257acb5b0e76 0x2b445994b5b965e)) (q (w 0x21a64348af50e9e 0x20fa57ac7491685 0x111c219483f85fe 0xe9c2e9858f07a6) (w 0x130c1c6863d09aa 0x177c303846308ca 0x54c00581510baa 0x2e20e87470e66)))) (q (q (q (w 0x118406e838d1229 0x135426d84c30276 0x1074005862f091e 0x54415582a705fe) (w 0x2e594872b029a 0x74439344338e9e 0x37406f805705b6 0x50c399c14d029e)) (q (w 0x544153830d0e12 0x1cbc594872b029a 0x2d743164747956a 0x2ca4395814d02a2) (w 0x88414049158aea 0xf6c21382430c66 0x14c28b88a10b86 0x119416682d305b6))) (q (q (w 0x24542ee85df0bc2 0x1cbc5a785f50aea 0xcc421987490672 0x32459644338e8e) (w 0x2ca43958b410e66 0x17d423184350e76 0x10cc3a383390e5e 0x170e01c83868867)) (q (w 0x13e427b8733896e 0x185440847478c66 0x146459d8459041a 0x15542be85ad0b0e) (w 0x24dc3a184e30e8e 0x1cfc3a4814b0bea 0xa9c17f841d166e 0x54415580c90e12))))) (q (q (q (q (w 0x10cc236873b029a 0x1d1a0a5cb290e56 0x155431684598bba 0x1cbc55a83470b66) (w 0x32417f87090296 0x5340a882ab054e 0x11b439d8b370e7e 0x2ca43958433083a)) (q (w 0x11644a5414b8e9e 0x32438482a705fe 0x1cfc0a5856f1682 0x10cc236873b166e) (w 0x2ca4395814d02a2 0x11b459b873a8297 0x52c294873f0016 0x1d0a005c74f1666))) (q (q (w 0x2e3a7800b126e 0x2cdc39f8b5d1295 0x118c2ef84350e76 0x1cac0a681510bea) (w 0xd1e59e800b1652 0x1d0a219c5f51679 0x252c29285df128e 0xa9c59b82ff0e7e)) (q (w 0x54c0a68151029e 0x2c0a58b290e56 0xd1c236873b0866 0x1c2441d8b4e8297) (w 0x2c594872b061a 0x1d5415382ff0296 0x544594872b029a 0x21a4326400b965e)))) (q (q (q (w 0x2bdc318400b8016 0x54c0a8848f088a 0x21c03b8af48297 0x103405280a710ee) (w 0x95c1a686eb09b6 0x1c9c4ec81cf00be 0x1c2406b82db01b2 0x53c431872f0192)) (q (w 0x53415382ff0296 0x2cdc39f856f02a2 0x2c594872b1682 0x16020a9c46d0e76) (w 0x107c3758143160a 0x2644598434789b6 0x4ec1a6814101b6 0x3243848153068e))) (q (q (w 0x53415382ff0296 0x2cdc39f856f02a2 0x2c594872b1682 0x2e5ad846d0e76) (w 0xa642318b67059d 0x1ac362843d1242 0x17d416d80e115da 0x5440a788630e5e)) (q (w 0x5245b0414b8016 0x2c02f86eb01ba 0x1c9c4ec8057054e 0x2ca439581510296) (w 0xd84270400b829a 0x5361b086ba8297 0x1afa0a7c3610d79 0x17ac54c415186c2))))))))) (q (q (q (q (q (q (q (q (w 0xd1e2fa8aa082a7 0x207a1b0c6471009 0xb8433744338bea 0x138616d8b5488b3) (w 0x27722c0c5ab13a1 0x17d454445ab894a 0x1aee00c8a928cdf 0x24fa35ec5451335)) (q (w 0x51450746bf8baa 0x14742eb85208d8b 0x116614a84588a3b 0x2802290c4391471) (w 0x129450b46eb879e 0x29a44cc84488e13 0x1054207805b10de 0x2c06583a70752))) (q (q (w 0x124424c83b48e4f 0x135420a886e8e57 0x29a4261872b0892 0xe341c7839308d2) (w 0x1cbe00580cb0e4e 0x1cd239dc4df1105 0x1cfe3af88b5107e 0xf9e31983e70241)) (q (w 0xb0a3a1c16b0555 0x12bc41547478332 0xf842e147498c26 0xd8427b84f90e9f) (w 0x29a439543618ade 0x1d5600588b5089a 0x201617482eb057d 0x8e411b887d0a11)))) (q (q (q (w 0xe427a83889023 0x207e3e589fc89eb 0x68a41dc5cd0895 0x50c07f483f8082) (w 0x1122434c1370272 0x33243ec4a51186 0x2286005864f0cd2 0x1c0a461c21102e1)) (q (w 0x15aa48ac41d083e 0x173427784eb0436 0x24de24d84d49243 0x11ee23b847b09a9) (w 0x24fe11a823d0b61 0x1af24a3c5c9154d 0x26462d685b1042e 0x2b724ccc3130c49))) (q (q (w 0x46408d824f0456 0x34a115c1331032 0x266e16082bf008a 0x1182290c7ab0a41) (w 0x1fec31f47ab809a 0x13641e784d693a3 0x17b432385fe93b3 0x22fe00588be93bb)) (q (w 0x26ba448c00b1121 0x2c3c449af8016 0x65600581948f13 0x3a327c00b0c9d) (w 0x2c329400f8016 0x21be005886e8ca7 0x195232fc00b0cbd 0x2c32d46558016))))) (q (q (q (q (w 0x1a8600586a08cb7 0x1a72351c00b0d45 0x2c32c469d8016 0x1a6600586988cb3) (w 0x27820fdc00b03f5 0x2c51549e18016 0x2076005881c93fb 0xc72500c00b1445)) (q (w 0x2c4ea431d8016 0x222e005888a93ab 0x2172005c00b14d1 0x17b45434a0f861e) (w 0x19c0d781f2942f 0x196c34a81a49447 0x28e616d87989457 0x1a82361c6b50d85))) (q (q (w 0xe4c2854a698cb6 0x1fde3fb82ce9513 0x138c0d885290a35 0x2a6603681ec9527) (w 0x16fa553c41f0e0d 0x196c3464ab58b4a 0x1b40714add82de 0x68a57ac14915db)) (q (w 0x38a0d1c69d0d26 0x197c1da469380ce 0xd5c1998a0095ef 0x48c0904b2986a2) (w 0x594155411f823e 0x2cb62f0862a8247 0x8b6117822d0241 0x256a117c157118d)))) (q (q (q (w 0x1eac06e48c785ae 0x19b41cf846092b7 0xaa40158adc965f 0xfbc2d64add854e) (w 0xa9a598c58f0c7a 0x2ac4504b3382d2 0x2cee11c8598966f 0x129e25380c911f9)) (q (w 0x299a57bc36d15ed 0x17bc5434a678be6 0x2d0630487f8967b 0x18b24a0c18f1281) (w 0x13e25a1c54d0aa6 0x15341de84f70b86 0x63c28d4b4f8aa2 0x2d6e2f98a9296ab))) (q (q (w 0x123c24d86330fcd 0x13fc3e54b5d8a9a 0x29b61b58a6c96c3 0x752496c5f31259) (w 0x7945714b6782ca 0x14620f2c5510a9e 0x153c571c51b00a6 0x2d0c3f34b698aa2)) (q (w 0x2db60cc887e96d7 0x87418488910c7d 0x1f9c42e86090c42 0x1ea4224836d1686) (w 0xeb40ae892296df 0x2dc62a8854d03aa 0x48209ec13d09b5 0xb2c3c94b738972)))))) (q (q (q (q (q (w 0x2dde2af881c96eb 0x1a825bcc19903a5 0x17d42f44b7b8612 0x2df62a88553086a) (w 0x17cc1694b7f8522 0x1f9c579871e9703 0x13e445784f695e7 0x15442a682011707)) (q (w 0x2e1e06287c0970b 0x136a413c8270d51 0x1444344b89891e 0x13c4344b8b8032) (w 0x18c43f34b8d8032 0xdc43e54b8f891e 0xdac1b88b609723 0xb5c15b4b618a9a))) (q (q (w 0x3145c9c77f0522 0xed4437865f089a 0xe9c20a899f081e 0x57423687c116c2) (w 0x74c0e7805b00ba 0x95c1c687a90a86 0x2da40de818f0ed2 0x153c2a8851b040e)) (q (w 0x17c428c4b698be2 0x2caa5cac5510a9e 0x81c2a785f1073a 0x1f2a595cb950aa2) (w 0xb5c3bf8165170a 0x73c02b814701c6 0xa043b4825703a6 0x2e545b482070402)))) (q (q (q (w 0x2cac2f9851b031e 0x372595c54f0aa2 0xc545b54b698292 0x4fc12b835705fe) (w 0x8041418b2b0b72 0x2d9c3bf4b95840e 0x10f414c851305ae 0x2da402b806906ca)) (q (w 0x95c3a68b950e3e 0x14943e582810ed2 0x2cac10382010506 0xca43f34513873a) (w 0x126c5ae877f0e3e 0x113422487550186 0x103c1da886f0cbe 0x267c02d805d082a))) (q (q (w 0x1f041b883a9074e 0x150c1c6851308da 0x1f2c2dc87690f52 0x8041418b2b0a4a) (w 0x5945c940c3840e 0x1f2c12b81cf02ba 0x153c0618523031e 0xa0c29285f30aa2)) (q (w 0x1da459582070402 0xbfc1878b6a8187 0x1d361478abc8a27 0x1d7c39f830f0fcd) (w 0x20ac24d87e696d7 0x154c2478b950e3e 0x8041418b2b0b72 0x17444314b93840e))))) (q (q (q (q (w 0x5943bf8b93116a 0x17c4291818f039e 0x1e4c12b85510a9e 0x2cac29287cb0186) (w 0x1da410382010506 0x228459b874c9727 0x1743d4844d172a 0x1da41b883a900b6)) (q (w 0x2e4c1c680c30f26 0x80414185250f96 0x218a3a6cb2b040e 0x17442e684ef0392) (w 0x2dac3a64b9586e2 0x2e4c1c683a9172a 0x30c3c985b906e2 0xa0c59585250f96))) (q (q (w 0x1d363b482070402 0x1e4c5b5c25715f5 0x11b42314b938186 0x2e562f884c3086a) (w 0x2d0c3f383390fde 0x1d343e08b9305fe 0x2cac2dc80c30f26 0x30e10382010506)) (q (w 0xd523a6c25706a9 0x6c43c98b2b8672 0x30c12b85f10a36 0xe9a5c9c5510a9e) (w 0x79428c838d16c2 0x153c5c984d10be2 0x235a0f2c0c30aa2 0x17c42918b93871a)))) (q (q (q (w 0x1f7c20e85510a9e 0x14a429681dd0f96 0x30c5ca87c103ca 0x155c31587e683cb) (w 0x193426a85b3091e 0x14b43e587df083a 0x15342a9852f0a52 0x2e5e0f280c304ae)) (q (w 0x24b62a8854f1259 0x15442a78b970f5d 0x1ebc0c788e88f5f 0x24b43c981e50672) (w 0xaca061cb970186 0x210c23141e5850a 0x1a4410c86988f5f 0x19345a0894c925b))) (q (q (w 0x504380827f0fbe 0x1f542fb854d0aa6 0xd5417f894d8186 0x2e5e12b833915f6) (w 0x2e665cb85f50f25 0x2b825cdc2db0591 0xc3c5794ae185fe 0x15342a982ff061a)) (q (w 0xa141438b7495e7 0x13e40ae81e1054e 0x15442a6834f0662 0x2bcc5a741e184ae) (w 0x2d2a0f0cb9903c2 0x150c40e89cf0b1a 0x30c3ea82570f52 0xe3c1f683a696eb))))))) (q (q (q (q (q (q (w 0x1f5426f8b7507db 0x113c21783d70186 0x13bc27582a5089a 0xc2c06187d509be) (w 0x2bcc3e0830f0602 0x2bcc3e0837116eb 0x1e4a0f0c1e10f96 0xd3c1988b9b0672)) (q (w 0xb2a0f0c25703c2 0x2bec3c982d50522 0x1dfc5cc825715f2 0xb5456142cb83c2) (w 0x2b0e015816c85ab 0x4ec57cc2e101b5 0x7843bf825706aa 0x252403386a8973b))) (q (q (w 0xce45ce41e983d2 0x1e4c570829503d2 0x2e6416582ff05aa 0xd3a0f0c1e10efe) (w 0x16245a541e9861e 0xb565a787ca8597 0x2526180830b0d45 0x2b860f0846f0fc5)) (q (w 0x18125ccc30f15f5 0x1f8c57082e50bda 0x66444741e183c2 0x34624780d095c3) (w 0x2e760cc89d710c5 0x20725cfc65f0d65 0x23145774ba18626 0xd5438f83310f42)))) (q (q (q (w 0x231612b813b028a 0x1f045d1c3710e75 0x1dfc5c28af30f96 0xcc45778ba58522) (w 0x1da412b835706aa 0x2e9e06187d503c2 0x2e1415381650f95 0x2bbc14282910efe)) (q (w 0x2ea63b483310692 0x1da40618ba50fa9 0x1f045d182d4974b 0xb3c16b877f15e6) (w 0x2e9c5d4834f174a 0x7843b482570bea 0x20525d2c0c30faa 0x17414788158ca6))) (q (q (w 0x2de4162886300b6 0x2e943c981990672 0x30c3ea87690f52 0x13520f0c25703c2) (w 0x1a2c34e4ba58986 0x182c24b8620974f 0x1e4c0cc82be9753 0xaec15c82d7050a)) (q (w 0x2d0c3f3830f0efe 0x1f5412b834f05fe 0x275c15f4b438186 0xb7c28849d78332) (w 0x81c10082830b72 0x2d243bf4bab83c2 0x95c5d5879315c2 0x16e43b480c30faa))))) (q (q (q (q (w 0x80414185310f96 0x2d2a570c1e1040e 0x14dc3ef858904ae 0x30c3ea81e115c2) (w 0xce4164879295c3 0x2e5c3f14bab8662 0x4ec1aa4b9795c2 0x1d3619c874c975b)) (q (w 0xbfc3bf815d03c9 0x2bec4318b6d039e 0x1da40cc833904ae 0x79606187d5172e) (w 0x16e40e7815d1685 0x7ac3b482830332 0x81c100833903ca 0x30c3ea81e104ae))) (q (q (w 0xa4416b82ce83cb 0x252c3f3830f0efe 0x17d406185530a7a 0xa0c2dc81e50f26) (w 0xbfc0f082070402 0x2d0e5708257069e 0x29f62328a7d01b9 0xdac236872f0f81)) (q (w 0x5943e584fd14fa 0x144c15382a902ba 0xa142f382910efe 0x2d0c19888c505a6) (w 0x1da414082830b72 0x150c1e182070402 0x7843d485510a9a 0x1e4c2fa80c30faa)))) (q (q (q (w 0x25343f141e583ca 0xd541a782ff15c2 0x95c0f281eb1756 0x76c0e041e183c2) (w 0x14c1a341db8096 0x13e20f2c1c1037e 0x15442a681dd03ae 0x123c1a941d783c2)) (q (w 0x16ec26d84d90c92 0x1c04215841f0282 0x24942c487df04fe 0x154c0ee81d70f96) (w 0x15341e183bd0a9e 0x17dc0f0818f04ae 0x7920ebc0c30faa 0x30c10381d708da))) (q (q (w 0xe1c27e41eb83c2 0x7040e7801102ba 0xef410381dd0ed2 0x63c12b85510a9a) (w 0x2d3c0f580c303c2 0x2dd43e5428383d6 0x163440e43478506 0x198c0a0806086a7)) (q (w 0x10543298357075a 0x5ac4378431068e 0xdc41c984ef0eaa 0x95c3d48543038a) (w 0xfd426f81eb0f82 0xa0c3e58961124a 0x7840c780c30faa 0x63c12b888f0ed2)))))) (q (q (q (q (q (w 0x5ae14187cb03c2 0x76c09d82d701b5 0x76e10380c303c2 0x1a8c395863b09ad) (w 0xd5c1aa824105d2 0x6fc0e7816103b6 0x5ac3bf81d70ed2 0x95c3d48543040e)) (q (w 0x24941fa81eb0f82 0x1f5414187cb12c2 0x5860f0818f0186 0x1d3409d846f1269) (w 0x30c10382bd0386 0x7840ec81610fc6 0x7742378b5682d7 0x1f8c0b5879303c2))) (q (q (w 0x11bc54a416b82c2 0x80416f81c10502 0x784103816b037e 0x30e0b087e30186) (w 0x188a0b0c46b03c9 0x66444a416b8c12 0x1e4c3b4877f037f 0x241c16f82e505c6)) (q (w 0x15442a781530faa 0x766521864083af 0x118c23080530bb1 0x107426a41db8f5e) (w 0x504576870083bb 0xe344d541e18276 0x1f2c26c84c308c2 0x17ec0f0841d0a6a)))) (q (q (q (w 0x1f5429b87df0a22 0x7860eb87690a5e 0x26820f2c13b01bd 0x81c0b0848b1756) (w 0x75c29581e1038a 0x144432387e70c12 0xd145c541618fbe 0x179c1cf892703d7)) (q (w 0x81c261846308c2 0xa061e383c30416 0x14440eb85fb03c9 0x58447687c083cb) (w 0x17ec14086470fce 0x1f7c29585110bf2 0x1dfa0b0c1e503ae 0xb2416c818f11b6))) (q (q (w 0x78419883390f26 0x9ac3e5835502c2 0x1f520f2c16103c2 0x5840f0826b0596) (w 0x58429381e482c3 0x156440e416183ae 0x11bc06f41e18ab6 0x5860b0813b03cb)) (q (w 0xe7a140c2ff069d 0x2db43ea428380a2 0xce417287690a56 0x1e4c171877f03ae) (w 0xd3a16cc16105be 0xb643ef834784d6 0x1da43bf83390a26 0xb7c17282e30f26))))) (q (q (q (q (w 0x5860eb81610bfa 0x29da0ebc3710899 0x29bc27542d98936 0x164c31e451189de) (w 0x125c5164513898e 0x196436845d986e2 0x85c2b489c90bf3 0x2174311835707ae)) (q (w 0x17ee4fa86090a86 0x13ba2fec65b1401 0x136a397c16706f2 0x1d3620a83ad07a6) (w 0x1f043c9828516f9 0x268c23b880f0ba6 0x281a23bc4d708f2 0x65c32a4755866a))) (q (q (w 0x9ac2d947e38d3a 0x23b60cc87d4918b 0x241e30683090c45 0x249626f83711371) (w 0xc4c493c267069d 0x16c410b85ac929b 0x29be1eb85ac9373 0x184414480eb05e5)) (q (w 0x150c35a881d0d02 0x126426d4ae18f52 0x2d0e12f881c95db 0x2d3e04e81110261) (w 0x2dd62a8854d09f9 0x1f525bec6990d21 0x2df40d24b978be2 0xcec19a86a096fb)))) (q (q (q (w 0x2ebe49c87f89757 0x6525a9cb530e01 0x7540e9816302be 0x1fe25d8c7a90a86) (w 0x2e043ea4bb38c22 0xcd40e98bb1031e 0x20ba5c0c34f0662 0x249416a4bb180c6)) (q (w 0x1f040b087d50a7e 0x107c38042d58fbe 0xdc43af492589b2 0x1c0413487a0976b) (w 0x4ec0a181470e3e 0x2ee62e38508976f 0xeaa5ddc5891236 0x14945c24bbd80be))) (q (q (w 0x2f0603580da977f 0x2d4a5e1c13f09b5 0x127c20d4bc58282 0x1364209872a8837) (w 0x104e3d4854309ae 0x2f1e1a781c710fd 0x2f2611d82410a11 0xd441358bc50ed1)) (q (w 0x1aa25e2c7df069e 0x12c0348bcb932e 0x50406d871f0e02 0x1f9a5e6c13b027e) (w 0x2f341a84bcf907a 0xb5c16882cf0662 0xed25e8c5f50522 0xf5c0a785d308f6)))))))) (q (q (q (q (q (q (q (w 0x16cc2c4858f0c6e 0x59420e8b4b09aa 0x53e3d48543054e 0x73c0b1805b0ca9) (w 0xa2c1698b81031e 0x1a8c34e814f050a 0xcc42fa87a90a86 0x2f443bf89eb04d6)) (q (w 0xa1450a414f8676 0x53a23dc2a7039e 0x17d4135847b02be 0x53e5e8877f0662) (w 0x1ac06d813b1501 0xb2414c81af0d52 0x53c3b482db059a 0x53e3ef83310bea))) (q (q (w 0x179c3e0846d14f9 0x63c0ca8aef018a 0x17d43d485430786 0x11b45c341958faa) (w 0x15c02d80dd0caa 0x1c438f4a158f52 0x1f9c39584950f82 0x27642fd840f076a)) (q (w 0x74c1a584d709b2 0xcc43d48195142a 0x1a8c5db814f0b4e 0x2f443bf89eb0d3a) (w 0x2a220cac5430676 0xaa43c485cf0336 0x2e1429287d5032a 0x58c0b2815f0f96)))) (q (q (q (w 0x1dfc0a787a90a86 0x65619d876917a2 0x276435184770769 0x173c1a5826113e6) (w 0x654153847b0b96 0x1ea42a189eb0676 0x2f443bf83310bea 0x160427541958ed2)) (q (w 0x126c24884df08ef 0x1f043e5840f06e2 0x14cc1ab84d709b2 0x3840fa813b08da) (w 0x1f540ae806b01b6 0x6bc0d882a70d52 0xb3416482850532 0x30c3d4819505b6))) (q (q (w 0xcc45e8877f0bea 0x10544a8414f829e 0x21042c989fd16ea 0x1f543d485430c86) (w 0x5940e687cb177e 0x98447382a702ba 0xd3c13587df04b2 0x1da45e8877f029e)) (q (w 0x5045828700832b 0x6540e6c2db06a2 0x27dc59d414f829e 0x1a8c29186e1071a) (w 0x27ac321818f0396 0x153c28085f111d2 0x98419c85510a86 0x664474419584b2))))) (q (q (q (q (w 0xce40ca87d5092b 0xce45e285a7069e 0xa9a0cac14f0f26 0xa1c1a7887f038e) (w 0xce40ca877f0b03 0x19e20cac14f0f26 0xac007c99b001e 0x21fc15380450156)) (q (w 0x1dfc14388550ffe 0x504380806d15f2 0xce43d483510276 0x1e4c0ca87690bf7) (w 0x14943e5414f829e 0xea445383710fbe 0x17c4291851b071a 0x153c0c781990faa))) (q (q (w 0x2e441d641958aa2 0x1c04354841f08b2 0x15c035806d00ce 0x1c7c24d8bce8dc3) (w 0xb3c5e6865109ae 0x2dfc14882d70f82 0x126c18e48a78bea 0x194426b821304b2)) (q (w 0x25463b4854306aa 0x1cc09080d1014d 0x1c7c4cb80d18d52 0x1c041ce813b027e) (w 0x17c2f8852306aa 0x6543ea80570396 0x15442a7818f0332 0x1da40a782ff0186)))) (q (q (q (w 0x27de45387930672 0x74c02d805d1029 0x20141478951069a 0x1ea44fb82c5057e) (w 0x1e4c19c8769029e 0x2f2a40ac77f114e 0x1c7c380803300c6 0x4ec09f814101ba)) (q (w 0x25dc56d848f09ae 0x1dfc40a87c108da 0x260416c8b8e902b 0xe244bb87c106e2) (w 0x1f2c2a683bd0aa6 0xbfc56b82bb02f2 0x1dfc40a82e1029e 0x154c21689b085b3))) (q (q (w 0x9644ea48158a9a 0x148c0c781cf11b6 0x11243938499071a 0x13c43ea85cd0e2a) (w 0x5941b88ba31106 0x1ea42a885430a9e 0x190c42088908e2b 0x10743ef85250faa)) (q (w 0x135c26a8349082a 0x154c5c28631091e 0x1c9e17f87a90a9a 0x1f2c5d18b970e29) (w 0xc04185829f0e4e 0x2bcc3e0830f0fce 0x1c563b482d9029e 0x10cc0f682851135)))))) (q (q (q (q (q (w 0x19c06182db035e 0x1c9e21e89008867 0x14cc3ef489b8d52 0x7b409d8413031a) (w 0x10cc0d78a230016 0x226c01e806709c2 0xa7c06187a90402 0x524492418d85b6)) (q (w 0x2f040c641af8276 0x113a0c6c1af05b6 0x123c06581ed86e6 0x3c433a811b0ca6) (w 0x104e05487a901a6 0x20c02a845b1109 0x10ce10381410e02 0x124420782351039))) (q (q (w 0x135c26c89d906aa 0x34244dc7a90a86 0x1c0403680dd0866 0x11444d81410826) (w 0xce443f87ff031e 0x30c0d7818d0f26 0x1c7c180830b05fe 0x53c57987c1061a)) (q (w 0x16ca068c71505b2 0x2f3443d414f843a 0xb5c16882cf0662 0x2dd20c6c5f50522) (w 0x22cc22787cb06d6 0xb0415f8045166e 0x1dfc3d48285055e 0x22d41b8880a835f)))) (q (q (q (w 0x5740c287cb055f 0x123c01281af0572 0x1dfc31884bb0202 0x11041de85530a9a) (w 0x23b415f41af878e 0x17a42348285073a 0x34426185510aa6 0x228459b899c85b3)) (q (w 0x205438ac44906e6 0x40424787a9085a 0x154c2a686310976 0x202e1e38441077a) (w 0x7442e883a30891 0x5740cc8b9d057e 0x176c2f882b90faa 0x1aa401e880b05b2))) (q (q (w 0x123c25d8997035e 0xf1c1de85530c62 0x1dfc19c84410a9a 0x65402f8700835f) (w 0xa1409082bf00e6 0x154c23185e901ae 0x202e06884c30aa2 0xae445a81850f95)) (q (w 0x16f240ac5e7085a 0x192416a81850a7a 0x202c2ed85f10572 0x30c2a6854f102a) (w 0x11041e384b90672 0x6bc3f3849b077a 0x5843bf818d0f26 0x1c5422542d58ed2))))) (q (q (q (q (w 0x6645cb453d8f52 0x174421682bf05b2 0xb54354803d0a7a 0x126c19c8101132e) (w 0x6343c981af0fce 0x2c9a16ac7690efe 0x1f9c16a871f062a 0x1e4c19c8769035e)) (q (w 0xafa0d7c77f031a 0x172c3fd853d008a 0xca43f3862511a6 0xd4409f84cf0e3e) (w 0xce43bf80d105fe 0x72c5d680da85ab 0x65619c819500ae 0xa3c02d805d0bf9))) (q (q (w 0xafc0e881cf051a 0x150c15d815d032a 0xb540d783390f52 0x1da43bf818d0f26) (w 0x2dc450a8982831b 0xec3e5869d06d6 0x11ec0ae816502be 0x136c1a481af8696)) (q (w 0x484053848f081a 0x23c012806900e6 0x150c1e182070d52 0x3c419d83350186) (w 0xcc45db81370266 0xb5606885f50986 0x2e2c57785e708d1 0x130c1e3820b171a)))) (q (q (q (w 0x207216cc0d10bea 0x133c24c835704c2 0x11ee06887a90a86 0x103423d81af09b5) (w 0x1a403982ff014e 0x1aa404782d5004a 0x4cc09b80f105b2 0x131c19a833b176e)) (q (w 0xf0c1038331098a 0x34426180c30a86 0xe1401d40258bea 0x18b42db8b850312) (w 0x1cc03480a70852 0xf0c1de85530402 0x1aa40a180c30a9a 0x50458541898e4e))) (q (q (w 0x1cc0c48b72835f 0xf1c1de87270d52 0x2d745b741898286 0xdb45b0886f0b6e) (w 0xeac1d387d500ba 0xb1c02a838d073a 0x103406d84c5098e 0xb640c38905014a)) (q (w 0x18c008803d0106 0x150c1e182010312 0x110406880c30f52 0x6bc3808143053e) (w 0x6263b4818d004a 0x112c1b680c515c1 0x1314263842d0892 0x130c1e1839f08d2))))))) (q (q (q (q (q (q (w 0xb1e08085f501a2 0x440c3838716e9 0x1f2c5c28525058e 0x98412c87df176a) (w 0xd441a784cf04d6 0x804012818905fe 0x11043b480d1077a 0x2262012c18d053e)) (q (w 0x21fa0c4cae50ba2 0x1e4c1738339032a 0xa7c0c4871f004a 0x960b08769031a) (w 0x130c05e8b9d0f25 0x3443ea838d08da 0x11b423084630be2 0x1da401287c1086a))) (q (q (w 0x205a012c0d10986 0x58601282e10dc2 0x4840a0841f1711 0x1ac036807f0e02) (w 0x1fe1de820101b6 0x73419884e1104d 0x36c03f806b05fe 0x942fa82db0286)) (q (w 0x14cc0be84f880ff 0x13ba0bec5510a9a 0x22d445985cd054a 0x5f43e58371031b) (w 0x484053848f0852 0x30c1e183bd00e6 0x2212061c06b05fe 0x81c35480c3011e)))) (q (q (q (w 0x104c06884c30786 0x50c43f804505fe 0x1e4c2fd83390ffe 0x5843bf802500fe) (w 0x206c1b8816e8187 0xc05a80c5089a 0x196433a86871336 0x10cc1aa82350d32)) (q (w 0x50c0618067105e 0xc043ff887f031e 0x17ec19c82870616 0x5843bf807f0f26) (w 0x1fe01281c50a86 0x9426d841f16a5 0x1fc38f849d027e 0x940c4877e804b))) (q (q (w 0xe7a012c07f0e3e 0x118c2f881eb0786 0x10d423680bd08c2 0x82c10380250f82) (w 0x9606884c3078e 0x16c203fc0cb0ca9 0x112205ac3f707de 0x24f2061c37713da)) (q (w 0x171c31f40d187ea 0x5f6198896c82c3 0x65631886070c79 0x174a0e6c60d0c45) (w 0x16b43ee41eb8a06 0x2de446181d08403 0x152c47a42078332 0xb5c41e420b8a8a))))) (q (q (q (q (w 0x73618281cc858f 0x1a7216ac26b131d 0x257442342d99606 0x6ec28f43bd9776) (w 0xf0e01389fa8377 0xf1e013802b03a9 0x152209c2d70f31 0x174a219c08300c6)) (q (w 0xab223dc54b0a92 0xed2270c15f0616 0x190c32083f50c1e 0x14f62c886428a07) (w 0x1522a1c57d09f9 0xba4320454d8106 0x1adc0a5454f8c22 0xa8615083568297))) (q (q (w 0x206a2a8c1c90759 0x1cfa2a9c0cb02c6 0xd411345fb86e2 0x57c18b82ac844f) (w 0x1aa62678350862f 0x13da16ac2d50fb9 0x2b643f546e18a4a 0x1c562be81868e03)) (q (w 0x1b8238fc3ef074d 0x119c3c086e189c6 0x83239fc7790ef6 0x94193420d804a) (w 0x1da60128888864f 0xc8a2c2c0250b09 0x941924323804a 0x1dfe0128836864b)))) (q (q (q (w 0x5a190c0250641 0x9400e4017804a 0x860128020803b 0x28fa362c0250d89) (w 0x9451e4793804a 0x1f060128b088f53 0x8aa3e5c02514b5 0x94117422b804a)) (q (w 0x8be4df87e4804b 0x5c60e7821b02e1 0x1a823eac0170dcd 0x8437147df866e) (w 0x167412a47e7802e 0x1b3a12ac1b704ee 0xfcc38f480b8042 0x8400e87d48e3f))) (q (q (w 0x5dc2b984f88fab 0x55415b48158a66 0x15cc27f481782b2 0x7d2413c53302ee) (w 0x1b2241bc38700d6 0xea41ec0170042 0x172c153487b80e6 0x5c00e880a9113)) (q (w 0x2b74108834e9017 0xc2c350489b854e 0xc5438648a78602 0x23b644486249187) (w 0x18b2480cabf0e21 0x51c37449258afa 0xc8c31949518286 0x263e0a1870c92bb)))))) (q (q (q (q (q (w 0x2724cec2730139 0x9ec10649b1810a 0x3cc10649d584ea 0x48408d807513db) (w 0xd0410649f78646 0x22402a49fb8686 0x740114a158356 0x22c2511c0170042)) (q (w 0x89431948b18282 0x28fe078822a947b 0x20f252dc30b1665 0x743f3483d803a) (w 0x2a262c685b08fcf 0x2afe19b825f06a9 0x2b5e40d815d09f5 0xd6e1ad837315ed))) (q (q (w 0x18fa1e7c3cf074d 0x7c51f4ae18b22 0x1e944948a92947f 0x2d6c3d647a58be6) (w 0x86c1534a938b0e 0x18fc2d4834e95cb 0xc3c31188ab1756 0x2cec1a74af38c12)) (q (w 0x22e41064af78c7e 0x27241a748b993f6 0x2c0e2c885ae95f3 0x5ba584c3230241) (w 0xaac1548b0b8432 0xb3c0ab87689667 0x5dc4724b3b8522 0x2d762ce851a96a7)))) (q (q (q (w 0x22d25b0c1411195 0x1944da4b6f893a 0x2dc619482ba936b 0x8325b9c5891271) (w 0x15f41064b758492 0x2dfe122813696f3 0x1892468c8d1122d 0x19c3674b818936)) (q (w 0xf8c2c14b8580d6 0x146a5c3c4fb09f2 0xe1a5c4c63f0b0e 0x9e44da4b8b90f2) (w 0x16340cf8508936b 0x2dde2ae8b76971b 0x28aa5c7c1410de1 0x945ae4a2b927e))) (q (q (w 0xcec57c4b91841a 0x2c0e12f8b0295f3 0x2b525cbc02f1305 0x142a5d6c30f06e2) (w 0x2f025dac3a90082 0x90c0e14bb78286 0x2efe2c7881c8387 0x125e25284971039)) (q (w 0x36a5e0c5f90ad1 0xd0c1694bc585b6 0x2f3607a81189797 0x7be0aa815703dd) (w 0x292a534c1a114d1 0x183c48d4a4b8282 0x2f462ee8b52979f 0x8323d8c1410f61))))) (q (q (q (q (w 0x5ba5e9c27904e6 0xccc3ef4ba7974e 0x2f5617f81208fbf 0x2a92322c8910c89) (w 0x14d42ff4bd79252 0x24b649681a497b3 0x22125edc4990895 0x2f762cf84070812)) (q (w 0x1f225efc41f12ad 0x1e525f0c52b0a62 0x61a5f1c78d0a62 0x1c5427d4be5844a) (w 0x15dc106471589ee 0x88e13b822297cf 0x8323fbc5f30fed 0x24644a54b6596ca))) (q (q (w 0x191c2b785d50bae 0x12bc31849198a62 0x27ec09b494b8c26 0x2a6e2928a9a97d3) (w 0x180e2f782df0c05 0x38a5f5c9fb064d 0x64446d4bed85be 0x2fbe16f80de91b7)) (q (w 0x2de25dfc591177d 0x27ec5b24b798c2a 0x18aa5b2c6310afa 0x1e3a5f8c57b096e) (w 0x2fce2c38589154a 0x20725fac1911129 0x2de43194bf78512 0x74a5bcc3230c5e)))) (q (q (q (w 0x18ca0cdc05b0336 0x15fe191820d0afe 0x1c525e5c1b71795 0x2e2e00a81551716) (w 0x239238ac3870e29 0xd3a51ec57d147a 0x9ac5a54bf9914e 0x2ff612f88a697f7)) (q (w 0xa9a1a9c58b06a5 0xd2426b458b82be 0x30064d280dc97ff 0x74a5e5c5f31795) (w 0x11b405e4c0380b6 0x289e2f98a26817b 0x22821afc35f10dd 0x17c4527486f800a))) (q (q (w 0x1ebe2fa87ae9143 0x1cfa527c005166d 0x15145bb473f8c36 0x7862a281e0966f) (w 0xd4a1b0c53106c1 0x50c11543538a8e 0x20460cf88108457 0x140a5bbc33d140d)) (q (w 0x27a445f435d86ba 0x208619488208a07 0x129a45fc1451369 0x27a41ae431b8636) (w 0x129e1918b6486bb 0x4fc4dac49d09b5 0x175c1b04b658e32 0x18545f34361953a)))))))))) (q (q (w 0x2a76191862f0c66 0xb4a1b0c3610f29 0x22e25f3c5d50bc2 0x4ca4acc9fb12b2) (w 0x8143e54c0581ea 0x30265f98bfa980f 0x1c42605c06901b9 0x303e3b88c0d8192)) (q (w 0x1c62608c0c90e35 0x2dfc4424c138192 0x30565dc87f896ff 0x1a8a586c6471619) (w 0x233260bc26704be 0xf641c348cd8692 0x138c46c8a9a9833 0x11b3))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,981901280825409620),(5,15089819494550180372486),(6,1491011),(7,19949563667631989871132676),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(18,1040433780048076967),(56,16980287645),(63,119989023840511190087385094),(73,126457663250599),(90,62128782958640),(93,136904701436071),(94,14899912887),(97,454917444139106381),(104,68725785616455),(119,5719867316400044381368080398434316),(132,1153060607593439420),(142,8117414171977224265868),(143,1004423675800428684),(145,454892702778335252),(158,50582903824401),(165,262474119626695511910847709250),(166,218259904036963),(167,508950742452011053),(168,216060880781411),(169,1121527164670107874),(176,7382786110),(181,8389492796),(182,10773132750418941878276),(183,10773348923201055662084),(184,722989929860829607499663720452),(190,12818817134),(195,810742502202318980),(196,5704687645),(197,8412544059460740776068),(198,3726656680788855595061),(202,9335115471767988977758),(205,56628070391815),(209,262460819745340580137078677510),(210,10847144907794660253702),(211,10847144912193109417990),(215,4161085457),(221,74357498236005667501957255),(222,819750800968704134),(223,56628540252201),(224,1035923583082487942),(225,1035927981732978822),(230,8389492795),(235,55531042127892),(236,14942412197138493095998),(237,609136020754362183841819721890),(238,7584071772),(240,279807395833728110513388732462),(242,16711614624),(244,68723637919792),(245,4501505510174120886311),(246,50583239294981),(247,1044936280432255139),(253,1806001728584532012),(256,1080924390957080656),(259,722988116472113698553806782468),(261,8389484597),(262,102266259734690),(271,9445872477612233072813),(273,8892267488468502978696),(275,98967322140813),(277,999920074428227738),(278,1067474069577007261),(279,16912310364),(298,1085494516071653521),(320,12684083248),(321,126457663250575),(334,6174670865),(336,238718821018632213),(343,55531511914532),(355,139100503318685),(356,104465954168998),(357,7584145456),(360,1107989974287311029),(362,16107003945),(364,262474118076966323544475885574),(376,67623992123440),(379,1135011022027194523),(382,9224227824150620029085),(395,238715522013962260),(397,68725181423645),(398,307041168527758110209454997532),(400,1139514621721690274),(401,1139514621251829917),(402,851279847053607069),(403,1040435979876753580),(419,62126568210473),(425,279808000370424893023302664236),(428,80273342496835),(429,32039855016569794759639046),(430,1837520330114523198),(431,32039670540121858879045636),(432,626472923960237079812343988278),(433,887298196832829572),(434,896305396087570564),(435,950348591616016516),(436,124804368744580),(439,68726255534157),(445,11953940565911115702276),(450,125358554316997),(451,116561924366468),(452,125358017388676),(453,125358554259588),(458,1468229558850871302),(463,126457663250566),(472,14966300727),(474,15053020595190753755202),(476,923326993851793540),(478,828762944334258270),(479,932334193106534532),(481,22542538678277),(482,986377388634980484),(483,26391030702085),(484,119860593524899),(487,51132458647620),(499,633901773527669423098173849757),(502,56631426146372),(513,131407277514886),(521,1135008823070654518),(525,68724644380689),(529,139104999055377),(537,108862792409223),(555,120960776314949),(556,125906229469331),(558,32988100558865),(560,14899937478),(563,8744567407048492089396),(571,2515268884362746138711126616588337),(573,7181320242),(579,8389378077),(580,1121531562716471465),(581,16711925973),(586,463922442826866729),(587,2535563671855448907461402672087084),(595,626473226191728011716364353693),(606,138553297895580),(608,6308929565),(624,29140078370836),(628,34155881006742070077235208),(630,59380540940324),(634,128106796458149),(641,4501510013224797978668),(648,88255311515560969450618884),(649,8188125263),(650,936835043887792261),(651,131404995559591),(654,1071984270166769830),(656,7969952807730374058131),(670,62128715710511),(673,9335083949869669654692),(678,891803995416363143),(679,6308732987),(680,360325356336767013),(681,382836208453361669),(690,13429788193594314358860),(691,13429788193594314358828),(692,13429734148748914294828),(693,13429788193594314162220),(694,13429788191944442740780),(703,633901772789696058665725083805),(704,279256165937225769),(705,1135039063399170220),(706,633901471333153050184327233708),(709,270245118056177705),(716,13503521126143398363182),(720,131957436235950),(721,131957436039342),(722,131407076245678),(725,68726255427661),(737,116561924366501),(748,68726255476821),(764,1643872141999194156),(765,77380586962747861326274601),(766,262463237744567271133242507268),(769,140754200232119),(780,7584055313),(782,37782953708079925550268453),(802,2089320949107142866874870161424428),(807,1751936540138848260),(808,51682751021085),(809,1769950938648330244),(810,1787965337157812228),(811,414377898519330836),(812,1751958533056086060),(813,1823994134176776196),(814,3318039),(815,1842008532686258180),(816,115460868882579),(818,9335174032860353724600),(819,16510574808),(821,3252501),(822,1040453574210109572),(823,972886383512707238),(824,10219973647879052558402),(825,3186967),(827,3252503),(829,1153060608666992819),(830,3350807),(833,3318043),(834,3350811),(836,3219749),(837,3252517),(839,3350821),(841,972878685924491399),(843,3350823),(844,1769972931565568044),(845,14352044320389790793794),(846,1783483730447679532),(847,14499618272979467206722),(848,1819512527466643500),(849,1842030525603495980),(851,6107168797),(852,52233043951676),(853,3252549),(854,3318085),(856,3252551),(858,14794766178158820032578),(859,14942340130748496445506),(860,14610298737421724516418),(861,136904634466451),(862,307042076661112988414421516332),(863,1130530513351917630),(864,3318109),(865,12876304794493026664514),(866,596753900130786247992189001863),(867,80273342496875),(868,756685010740740136),(869,1026900988382969956),(870,954843394345042004),(871,1134987379439861884),(878,1080944183911415920),(880,1085497268072390852),(881,819735405523927094),(882,1035908187637710950),(883,810728206269186100),(885,55531042119757),(886,657604719426961424),(890,127004935594119),(891,14832083004),(896,9298239945237286486057),(900,68725181653069),(906,5132024103121443089840328007811204),(911,6375989316),(915,12282208403),(917,15053020596840490975298),(919,454917444138770437),(921,9335047913376136339613),(922,486444289657053225),(924,454900949786730532),(925,463926291520200745),(927,76471790025011701868167220),(929,454892702778163205),(931,463901001544704022),(932,1153060607526084765),(934,5167644680),(935,121510263562405),(938,901179),(943,454900949786730537),(948,1107986675685302434),(954,138548934582325),(959,105015844151461),(963,136904768684215),(964,2150098844208105591415721020260358),(969,8412697201091874013390),(974,1117012568181407864),(975,8117490718327281238161),(976,29140279623709),(978,8855477612800871088297),(979,136905372770487),(980,1026940575633998021),(981,122060287320199),(982,1080990366486618164),(983,999917876881580198),(984,7583809553),(986,1116972980930379896),(988,98966516506685),(992,77380587633858430155210914),(997,76473265944715673285705885),(1002,981897982156111924),(1007,1819512527802261548),(1009,17613609726801645310645872814238875652),(1011,981897982156128310),(1015,8389378110),(1016,779213455983091866),(1017,563009333223923780),(1018,6308913214),(1019,8781695141205239062694),(1020,67077793439806),(1021,67624126308374),(1022,6308683798),(1023,34088551882774),(1024,846764701413171340),(1025,8744711522236567945300),(1026,33539064520742),(1027,13540387581146570522690),(1028,101712879058984),(1029,1135026966690889852),(1030,9335137996365948010692),(1031,8188051511),(1032,56628540219439),(1033,104464141992078),(1034,1085493419445690537),(1035,12349513891),(1036,122056328036494),(1037,30240126828564),(1038,262470492037476332793191841836),(1039,1026940575633997924),(1040,1139511872942481555),(1041,14765719765),(1042,855785096552456327),(1043,1085493417432424617),(1044,63777626210742465494925444),(1045,9445872513898734067869),(1046,22542404427784),(1047,14496800904),(1048,1139529467276443805),(1049,101708449873960),(1050,833251696594714652),(1051,574468258824014915266424414372),(1052,101712006660136),(1053,54432000286740),(1054,981897982156013608),(1055,10846928735012546469897),(1056,745534),(1057,116010826260646),(1058,46733808001044),(1059,62129319952446),(1060,131407076188334),(1061,999887088743768206),(1062,9224371956933029240979),(1063,101167352135846),(1064,12349366326),(1065,454896551270359060),(1066,32989040254996),(1067,8389042205),(1068,62126568054816),(1069,62126098292768),(1070,8389361724),(1071,136901613240372),(1072,1121512867863625782),(1073,3691397158),(1074,454896551270432809),(1075,1108009767845454002),(1076,8191336257911895769230),(1077,45633759518740),(1078,2271904730338006202848682145497134),(1079,1918587496001439842308),(1080,508963389520142377),(1081,32989040255012),(1082,130299711848496),(1083,16980336797),(1084,9335097462319832735908),(1085,7231862353554427674757),(1086,563017029335531597),(1087,34088551882790),(1088,9194487876),(1089,454917442998018089),(1090,999899184512630926),(1091,486444291267928132),(1092,67623992074276),(1093,262470492037476332793527459884),(1094,8389304373),(1095,454892702644117542),(1096,33551491928950896100589612),(1097,8389492828),(1098,3691421734),(1099,9335160511064878760114),(1100,46734747541533),(1101,2028404387190916764624879892971526),(1102,68723033915412),(1103,7584055328),(1104,1044962122042753190),(1105,118759605018760),(1106,68723033899040),(1107,1819512527668027438),(1108,68727664943149),(1109,563017031214342189),(1110,4612235519708495314993),(1111,887308094182588581),(1112,7584071697),(1113,55531511914516),(1114,55531511914578),(1115,68727664771125),(1116,67102135280663800927486109),(1117,1121531562716496053),(1118,1026919676791791668),(1119,779215654804922503),(1120,1026920776303419446),(1121,756690507694317608),(1122,62129655382057),(1123,135252212621487),(1124,12818792558),(1125,6174277649),(1126,553977392339886100),(1127,7583875140),(1128,4612194984565687418948),(1129,68725651431484),(1130,563000536661000252),(1131,55531042111558),(1132,596758434119240263244606505128),(1133,4169419054460850004009),(1134,382843355278901268),(1135,8892375604550803300525),(1136,7583997981),(1137,8117414157133615865989),(1138,9335097462319832473764),(1139,6308741171),(1140,51681207705638),(1141,46734747738180),(1142,563000534983155748),(1143,819740900330217526),(1144,118761551708253),(1145,8560320698775009263749),(1146,68727664902197),(1147,454892702174330888),(1148,62870636653085369849487502),(1149,68725651243059),(1150,563000534983155732),(1151,72845455256526777146785932),(1152,819740901672452150),(1153,8389378103),(1154,72543150028155974629572744),(1155,68726724976693),(1156,1153058409308528856),(1157,62127104925703),(1158,14497259716),(1159,122056327979150),(1160,1121528813870293176),(1161,136901949841586),(1162,16107307089),(1163,563017031214735452),(1164,76473745681695617137934504),(1165,67077793439838),(1166,1121523316177813670),(1167,135254427353235),(1168,110016824881920224040419396),(1169,1062975421308764229),(1170,9445872513899338105005),(1171,62126568210477),(1172,131957435981998),(1173,8117414164280978440349),(1174,2150187976193350061137708989063174),(1175,9076870068535266418854),(1176,563012082606710825),(1177,16040017982),(1178,972878685790273671),(1179,68725785665616),(1180,67627347927110),(1181,414377900465856583),(1182,8389509214),(1183,62127776063527),(1184,9076870067985173766183),(1185,9076838540034976899143),(1186,1121523316177961144),(1187,62128715882575),(1188,1842030525804879918),(1189,1139540462795194525),(1190,68727060545581),(1191,1080990368634101844),(1192,10804756496),(1193,1071983720075411622),(1194,1085494519158849702),(1195,43985028849681),(1196,67102135271651103980363921),(1197,122060287508615),(1198,77380587570808034231074973),(1199,62129655570480),(1200,56631627399206),(1201,1139540462862303355),(1202,9298239956233342033961),(1203,12349530275),(1204,9076870068535266418886),(1205,74357461319984126634999870),(1206,8389509182),(1207,1135007172124975158),(1208,1130533264211607716),(1209,1135032458745126981),(1210,136904768659640),(1211,1745092),(1212,6308716599),(1213,7047444454062500708488),(1214,7584186416),(1215,7583858696),(1216,56826302738913760392159300),(1217,382843355748802580),(1218,15053052129185043718210),(1219,1139540462862303411),(1220,508967237811044429),(1221,138005219836102),(1222,495452590638030889),(1223,92369781587996),(1224,2515298598550835422096582739853378),(1225,11946639507),(1226,12147966099),(1227,12147990675),(1228,68727664771117),(1229,1252034784960856082),(1230,52896740328292604724740232),(1231,6107603012),(1232,14966276158),(1233,6107602976),(1234,75319768064036),(1235,14496825353),(1236,136354408792184),(1237,62129320009798),(1238,3691388975),(1239,2292174756913860326284892473507884),(1240,6494042131851214160008),(1241,130299712094288),(1242,46734613151773),(1243,62128111853600),(1244,62129789599789),(1245,16912310332),(1246,9297816618419400769660),(1247,8389484636),(1248,1153058410315055285),(1249,14497210566),(1250,8389361723),(1251,74961555258889419034435704),(1252,8187682863),(1253,135254830178520),(1254,6308634671),(1255,307042983687519092713074475052),(1256,60477300727830),(1257,1062977070777794597),(1258,1085469776657326242),(1259,463909248687333417),(1260,6308864032),(1261,68725651152941),(1262,1139547611097530584),(1263,56631425687559),(1264,262473817100029646078455365636),(1265,59380540940356),(1266,55531578957860),(1267,9445872497403912167588),(1268,876638),(1269,770107),(1270,783720904035377307),(1271,56631627014151),(1272,12684083232),(1273,8187928608),(1274,8389091360),(1275,76472675441733133845897361),(1276,108312969494662),(1277,105015642783906),(1278,262471701406026817888745537580),(1279,14496292935),(1280,1819512527466668073),(1281,8187928638),(1282,7181475908),(1283,7382483003),(1284,9298140916629932490908),(1285,8154384208672582598789),(1286,547232368000732618430704918670),(1287,8389361717),(1288,8892262985418631422092),(1289,132506654990481),(1290,891808944829300871),(1291,1139547611097399480),(1292,2271899778577775274351287710793772),(1293,2271899778577775274351287710793789),(1294,15053047628335000698926),(1295,12064648055249806393410),(1296,262474119257666047147430658054),(1297,981897982155915292),(1298,3221610528),(1299,8892375605650314944687),(1300,122060287918263),(1301,2292164849161604518157858751168516),(1302,50583642480708),(1303,9335169515514481582200),(1304,1139540462862303419),(1305,56631627382820),(1306,116004651442244),(1307,1026939476592181380),(1308,1135008822265348150),(1309,972894631593820168),(1310,77380587552798587014054061),(1311,999920074294010003),(1312,8389607453),(1313,1824016129577287746),(1314,1783483732930953282),(1315,16711909589),(1316,131955422757063),(1317,770065),(1318,135254830104647),(1319,1918587497101152796676),(1320,1135007167897313334),(1321,55617265986633109827395652),(1322,609136625549358428175966994566),(1323,8486452634595120971910),(1324,9334975842585475784844),(1325,55528894382125),(1326,8117490733720645378193),(1327,8892267488468502978700),(1328,5302157344),(1329,15089670863666976956420),(1330,569515288892408961709351436390),(1331,1040432681274720425),(1332,17614360195764928077432756408097587204),(1333,56628540227631),(1334,13356277840),(1335,508967237274173517),(1336,62129655570512),(1337,68727060881502),(1338,9445872513900143747292),(1339,6789217039383924539477),(1340,6198813159129051332648),(1341,55531042029576),(1342,9076834030940744958112),(1343,130298906689604),(1344,7584071712),(1345,972878685320388741),(1346,6198763614035793444904),(1347,9335174032860353593528),(1348,508963388110798895),(1349,126458804101254),(1350,9076834030940744900742),(1351,1108011966667571334),(1352,1108011966667055238),(1353,72543998609921208654618676),(1354,118759605018759),(1355,62129319985231),(1356,6789194545579406164113),(1357,1085497268072390820),(1358,77380587593326032367927453),(1359,101165808361605),(1360,135254427476166),(1361,9445818464103182475345),(1362,136905171460325),(1363,138548129792081),(1364,307042983687519092713074475045),(1365,10810269458237556883522),(1366,55531914567716),(1367,1035925232349929606),(1368,68725651120160),(1369,52232909922324),(1370,596758434119235748101247860910),(1371,8389304387),(1372,887312493034512518),(1373,118759604944929),(1374,3691397142),(1375,62126098341920),(1376,549493036112338997),(1377,10773132750418941878293),(1378,14765695186),(1379,1107986675685179539),(1380,4026982432),(1381,4026982429),(1382,3691421725),(1383,70126147096801536703266948),(1384,17181909161),(1385,14497021961),(1386,68725181546556),(1387,70126147164355522724274196),(1388,62129789599785),(1389,1802453),(1390,2028404386586195586886435954900998),(1391,68726725247029),(1392,67077793103919),(1393,9076870068535266394247),(1394,490925348289396781),(1395,46732935602205),(1396,127008090243270),(1397,118760477753477),(1398,46734613520416),(1399,104465887019174),(1400,136904768659639),(1401,1819522976518586421),(1402,972878685924466833),(1403,110621214004751793209720892),(1404,8187772975),(1405,4026982448),(1406,1121531562716496041),(1407,135254427451599),(1408,139104932765901),(1409,7584186415),(1410,12349415569),(1411,118761551708365),(1412,76472675441733133845897356),(1413,10773348932546904498180),(1414,1139547611097522392),(1415,8188182583),(1416,67077793439799),(1417,122060287893639),(1418,3691421718),(1419,68727060881463),(1420,563000534513369133),(1421,1108007568218382471),(1422,9335137996365948010660),(1423,16711999657),(1424,72845344589573134576918664),(1425,14295908548),(1426,3557163037),(1427,4161241117),(1428,14905446626106859135008),(1429,3691380768),(1430,1153060608667254963),(1431,8191327259507123339396),(1432,67077793480783),(1433,88255274419400942389723140),(1434,136903493566660),(1435,309519165997544756919495245870),(1436,101167352111273),(1437,135252279746741),(1438,9335174030109896540343),(1439,116010826244260),(1440,68727060881470),(1441,2292174755704676234238832587186220),(1442,59928753053766),(1443,14831829072),(1444,17181909173),(1445,7584202800),(1446,16712007861),(1447,549712177088217126524649848968),(1448,135802035544228),(1449,9335097462319832473769),(1450,9076870068535266394151),(1451,1121523865061089449),(1452,29140413874205),(1453,1071983720276615337),(1454,74357830281905344559308966),(1455,7674633757517434462344),(1456,753681),(1457,8781695141208258961583),(1458,1026906483659022416),(1459,454892702644117512),(1460,118757793079432),(1461,11878760503),(1462,463904850171043881),(1463,55531042127901),(1464,1139511872942538909),(1465,67627549253702),(1466,860289794953240738),(1467,7382458423),(1468,77380587539282836839481501),(1469,122106119944511073196294188),(1470,262474118076930293647676858374),(1471,999899184713957518),(1472,68727664713788),(1473,71335183677961894102401192),(1474,1135000024628928636),(1475,76171182117838041390612644),(1476,74357498236005665353973822),(1477,626467786025566783426163703971),(1478,508963389318815791),(1479,98965710602273),(1480,4990069519723467428909853051265186),(1481,109408185655376),(1482,15503892575),(1483,3136216737647807332357),(1484,68723168157744),(1485,104465886945446),(1486,56629546901545),(1487,1472713363241877508),(1488,2535563670948496279326199804018734),(1489,463926292661051433),(1490,14966030416),(1491,262473513614020486333089488900),(1492,68726725238869),(1493,222108462866476),(1494,68726255427637),(1495,508967237945180222),(1496,118757793079431),(1497,62129319690299),(1498,463924642387099655),(1499,101166412439685),(1500,67627347927078),(1501,62129319952422),(1502,43985163067409),(1503,279808000481105357465559973932),(1504,277331515939669825596911108140),(1505,6174670877),(1506,100616656650376),(1507,2287666511357753499685),(1508,56631426015279),(1509,127005875388591),(1510,990912325283455116),(1511,62129319952475),(1512,9335183032362221281449),(1513,837766848812695697),(1514,990879889488969789),(1515,9187559539626888192174),(1516,9445854497301805596841),(1517,46734747738132),(1518,1076487318427582624),(1519,4563738641),(1520,1121528814003601508),(1521,9187527987483609169974),(1522,851279296895164548),(1523,138001461469350),(1524,8191178622027722653838),(1525,1040432681274671266),(1526,1121515066753286280),(1527,136903694672032),(1528,9445872513899338244253),(1529,9187509973085166886966),(1530,30240126918697),(1531,2150158270771006118239079124811820),(1532,14905446627206236602414),(1533,7584202793),(1534,14905478176593420918833),(1535,51683221037117),(1536,972865483663810596),(1537,26391030841351),(1538,999919526551486621),(1539,76473265944722820111286429),(1540,9187509973085166420009),(1541,118757994406021),(1542,6715317451105015078933),(1543,6715425576530815139861),(1544,8486204891529061244949),(1545,8412417914134711410709),(1546,508967237945114662),(1547,1842034377115516977),(1548,116562259910788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2639507,get4 s2639507 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2639507 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xda207ec0fd0919 0x306e00e8021002e 0x2b723d2c2510f49 0x69a56ec1f90602) (w 0x12c441e41a78082 0x15dc3184c1d8956 0xd522bbcbeb0646 0x2fae5d5835117fa)) (q (w 0x129a5fec087026d 0x9141064c1f8466 0x308e1338baa9843 0x1f062ee815b0f81) (w 0x1a823d2c7a516b5 0xd5a612c3030622 0x2e2611c3511846 0x7dc4534c278516))) (q (q (w 0xaa20fbcbeb1846 0x14b43c04beb8512 0xab410883569847 0xc2c42a4c298616) (w 0x17743038b889857 0x841b14b898baa 0xe0c1be83c9003a 0xd4419a8a0086fb)) (q (w 0x12c43ea4c2d86ae 0x57c34e4c2f8956 0x19a40674c31854e 0x27da067c0050c9e) (w 0x9ac59249f7828a 0x30d6250881c9867 0x27a61bc05b0cb5 0x115c3af4c398106)))) (q (q (q (w 0x28763518a1c88af 0x2c12491c5551245 0x20d638686e9106a 0x236261dc1c10591) (w 0x30f62b788d98a4a 0x17fa61fc30d0e21 0xdd427745ff9232 0xe6c291491982ce)) (q (w 0x180a0dcc59f0372 0x16942e0439b88e2 0x17066128b288b4b 0x1054594c4a109b5) (w 0x310e12c83549883 0x20b219bc5c1066e 0xcec62145c180be 0x310e13b820c905b))) (q (q (w 0xc8a622c5df0c59 0x63c5dd4c479796 0x6e60dc883c9893 0xd5c1a882670fbd) (w 0x2ca620c8b289897 0x12a2542c0691509 0x18c06d46c38d86 0x1741ba897e989b)) (q (w 0x313e20784d886eb 0xc46188826106ad 0x166631e82410b31 0x14fa628c5c90fea) (w 0x57427e84ff09c6 0x16cc0ea836b0aaa 0x13fe136805f12ae 0x30924abc2d71675))))) (q (q (q (q (w 0x2afe35b8c4b157e 0x1bb2625c64d0c65 0x6c0aa81571532 0x80254cc01f002a) (w 0x2afa100c5450a8e 0xe342864b299652 0xf741ec84f698a7 0x2b7262bc42918ab)) (q (w 0x2b944af4add8512 0xd42572c2670616 0xd3a62cc3350606 0x2ac0674c5b8676) (w 0x9c432c86a4819f 0x1a9619a881c84e3 0x25fa12ac25513ed 0x13a620e826b09d2))) (q (q (w 0x317609f81410dd1 0x39262fc3390eb5 0x51c06f4c6192a2 0x319624284b898c7) (w 0x8063ee841d0401 0x2ab2633c46f0f0d 0x24c1644c6982ca 0x5c01086c698d7)) (q (w 0x23d43be4c6d803a 0x31be2a5854505ae 0x82c3be817d05a1 0x1f9463785f50a8e) (w 0x15dc25b801682fb 0x8040c4871d10ee 0x1df43a581b7072e 0x14c36385e105a2)))) (q (q (q (w 0x17d416682990592 0xf0420288688417 0x11a43df820b0126 0xb240be84c3017a) (w 0xb3414b82990bce 0x152c46489e90bea 0xa8422540938a8e 0x10b40a082690ba6)) (q (w 0xe5c50984690dfe 0x48424784b7002e 0x22e40e086c700f2 0x1d2c125804f0646) (w 0x1efc2fa85490a96 0x13e0a18877017a 0xbfc105c14108b9 0x1ec12a81210dfe))) (q (q (w 0x1b1c1cf8017096e 0x179c2348051080a 0x4dc078804f15de 0x1c7443b81430266) (w 0xcc405e87bf0312 0x27a431f82d50986 0xb5c41c82db0efa 0x152c3a5817d0126)) (q (w 0x13e3c885f50a8e 0x25a2049c4c30c85 0x10b4234417d8b36 0xa86435844a8497) (w 0x1e1418a84a310b9 0x1f8a168c2e30e1e 0xf542b445498322 0x1bfe54584648aef)))))) (q (q (q (q (q (w 0x2d5a3f1c2dd01c1 0x1b3414c82cf03be 0x17bc3f1806b00ce 0x14c0de41df85ba) (w 0xd123f1c51b0a32 0x56c2f4483984a2 0xdc44f1486b82b2 0x25a62fa84649193)) (q (w 0x2a2e1fc801d073d 0x18ac4c5c5d51315 0x131c2c7864296af 0x162e18c858a98df) (w 0x177c30389a108c5 0x27145d049a18baa 0xa6405f48d591aa 0xd9c22f4c71887a))) (q (q (w 0x19242e24c7386ca 0x11041c345c58a5a 0xf24265813298eb 0x1b34255834501fe) (w 0x80c0ff832f18ea 0x3fe1f083630412 0x3fc19486f70d9d 0x117437640ff85fe)) (q (w 0xbfc07f813b028e 0xcbe565802281ff 0x1b3456a86cf0652 0xdac17f80ff15b6) (w 0x13fa07fc6e30d92 0x1b5c2b644218842 0x10644c4445d8d46 0x17bc39e87688833)))) (q (q (q (w 0xc34593476985be 0x31d629384fa9313 0xb7c23789a501c1 0x149c3dd826b02ca) (w 0x1da43bb852f0ec2 0x1fda4d2c52b0f86 0x7f40db832704a2 0x26964d28c66864f)) (q (w 0x2cf263bc05f03a9 0x2cf63e382df08de 0x37c0a188570e2d 0x1da459e877705be) (w 0x3124164476988de 0x76a59ec6430662 0x1cf44a78b3d0986 0x26943de82df0bde))) (q (q (w 0x11bc0ef87690f86 0xedc1ec8ab483b7 0x31a42e681d683bf 0x2ab405e86cc8bdf) (w 0x24cc32185c70986 0xcc41b4851b0b0e 0x5640ab85f305a6 0x7be29b81ee8ed3)) (q (w 0x254e0ad815712a5 0x9be12b826f1531 0x24c43a08527170d 0x56c0aa81ff0c36) (w 0xce449949a58ea2 0xb7c4284a998c12 0x6c00a801f0dc6 0x1d1454c851a90a3))))) (q (q (q (q (w 0x2a662f6815b02ae 0xb940f782571731 0x1b7444a81990e52 0x1b9c4288a99162e) (w 0x6c00a801f1176 0x1b220f7c46f0bda 0x2c5c36e8537037e 0x2a6600d8015003e)) (q (w 0x14ac29789a50d91 0x5400f8a990e8a 0xb8c40b49a58036 0x7bc4d2872d102f) (w 0x2db437241ef90a2 0x14d44a286c9134b 0xce400d8015003e 0x14ec1378b4a9533))) (q (q (w 0x9be3a885010b12 0x13c42e3855903b1 0x1c439e83711106 0x219459288a70e16) (w 0x766135816511b6 0x9bc3a2852f0d92 0x18143a88a990d96 0x17b43a58737150e)) (q (w 0x1b9c143833908de 0x7c00a801b102e 0x1cdc0ec426f90a2 0x1b9c14383390e96) (w 0x1b243a88851102e 0x7c00d801505ca 0x14be5eb891c83b3 0x7c4d2820302ae)))) (q (q (q (w 0x1d0419c801b002a 0x214440b86e703b2 0x6c00a82e50d92 0x2c344d241d9803e) (w 0x9bc17286c903b2 0x7bc3ab88170dce 0x7c23788510672 0x21ca0ecc01b002a)) (q (w 0x7643a941ef861e 0x9be2b78a9a83b3 0x2ac2a485c71231 0x206c52d8933140e) (w 0xa1c19c8895162a 0x7c0b287690dc6 0x1d2c39b801b002a 0x56c2f8851b0b0e))) (q (q (w 0x72453d476982ae 0x10d4431873d155a 0x24cc43585cb0b8e 0xe3428d83391712) (w 0x56c0ab85f10a3e 0x214616b8966902f 0x1da439688170dc6 0x24a413786cb0d92)) (q (w 0x17c428d851f0406 0x7c0aa815702b6 0x259a3b4c01b002a 0x10d4435481785b6) (w 0x22d426683a690d7 0x1724435873d06e2 0xce43218b891266 0x1b2c3b488170dc6))))))) (q (q (q (q (q (q (w 0x80c0aa892904de 0x146c2c3851f071a 0x7c00a87570be2 0x1da60ab815b0036) (w 0xb4c48cc3390dc5 0x56400f891d8662 0x17c4494c01b002a 0x146c2c3896d02ae)) (q (w 0x1da40ab815b0be2 0xae439647698e8a 0x564499c2ff061e 0xf4c1e749a582aa) (w 0x11b44d0886a879f 0x6c00f80150d9a 0x7c0ab8159123a 0x247253dc01b002a))) (q (q (w 0x1d142f8815702b2 0x2a6600f801b002a 0x10742d98923074d 0x1494364875104d6) (w 0x6c00a801f0a52 0x27f23a8c15b02aa 0xd441aa882d0426 0x248445a84d3099a)) (q (w 0x1adc29686d50d92 0x107420786eb0dba 0x1d443658371074e 0x6c00a801f1082) (w 0xe343a8c74b0e6e 0x126c499885c9247 0x29ec0aa81591246 0x1da43a285f112a6)))) (q (q (q (w 0x24744b649239532 0x6c00a8159003e 0x2476287858702ae 0x1a7a499c33913a1) (w 0xe541e486af0796 0x1fec43480470812 0x82410186e3068a 0x5400f874b0e6e)) (q (w 0x2c5ed42038036 0xe5435786b30d3e 0x1b72204c74b0e6e 0x23dc135874112aa) (w 0x1024021804903a6 0x205c16b86c90dce 0x11a421d820312ce 0x1724263873d0ea2))) (q (q (w 0x18fc321884110d6 0x143c48e81570d7e 0x161c3b484030e8a 0x6c00a801f1246) (w 0x100e0ab89288407 0x100c32184c30405 0x1da43a2850f0b0e 0xb8415b42039246)) (q (w 0x2f2201c15502b2 0x11b421a85f50dfe 0x269437b84528813 0x54366846d086a) (w 0x8a287c01b003e 0x143c3ab8071159a 0x5436684090dc6 0x80c280801b003e))))) (q (q (q (q (w 0xae416b80fe8a1f 0x1cb415b84550806 0x1b3421a846d0a1e 0x5400f815502b2) (w 0xe345ce40ff8036 0xcbc371440388c2 0xbfc00f801b002a 0x984146881c865f)) (q (w 0xfdc23a84a504b2 0x217457d886312da 0xca43ab83391206 0xb843648199065e) (w 0x56415c82b705fe 0x80c3a5873702aa 0x54371872d01fe 0x23a2197c01f0036))) (q (q (w 0x66419c8b9d13fe 0x1cb4428832e8a1f 0x5542b784fc865f 0x56c5c5853f02b6) (w 0x554446875682ab 0x110428085f7070e 0x80c5d18741053e 0x5440b86c901fe)) (q (w 0x45a0adc01f0036 0x1dc21380a3024e 0x9a413586ed0dba 0xd3c385813b04ae) (w 0xc3c18d832d06a2 0x7c10481ff0c36 0xcc414f801b002a 0x28c093811883ff)))) (q (q (q (w 0x9a406486ed0e16 0xd3c4c1813b04ae 0x6c00a801f06a2 0x50c09042098662) (w 0x82417f830d0e16 0xdac1ec83e507c2 0x56c0ff875702aa 0x205c3648ba30e82)) (q (w 0x55c0ac85f505a6 0x7c10185010bee 0x3fc220801b002a 0x6fc3714155853e) (w 0x7c00d801502aa 0x6c00a86c90406 0x32c0074157803e 0x1912007c287018a))) (q (q (w 0xce4521835d1082 0x1a8c1e5874b0e6e 0x2154180830b114e 0x1b8c1438a6b0e96) (w 0x56600f801b002a 0x229c32d81a11129 0xb0a0adc74b0e6e 0x19540b781a113de)) (q (w 0x1d2c39b869d0d16 0x21fc0d0800e83ff 0x8440ff83330413 0x21cc0ab81c50e6e) (w 0x56406280cb02b6 0x3fc101828714d6 0x76419781550dc6 0x2bec00f801b002a)))))) (q (q (q (q (q (w 0x56406280cb02b6 0x1b8c07f828714d6 0x764101832f02aa 0x55e00d8015003e) (w 0x3fc39b820910a9 0xcbc0aa86e30672 0x5400f81d90406 0x21dc1e441598036)) (q (w 0x7fe218899a82b7 0x1c2a03fc0c500fd 0xc3c3ab830d02b6 0x55e0ab832f02b2) (w 0x3c00189e11665 0x2db443f81a11336 0x1a7434588a70cba 0x1d2c35187370e56))) (q (q (w 0xa1c535815707d6 0xc2c0aa82030dc6 0x3fc19781590602 0x6c00a801f03b2) (w 0xcbc0aa86e30672 0x6c00a801f03b2 0x6841c9850c802b 0x7e218844a8037)) (q (w 0x1fca07fc3f9073d 0x2bea0aac36d0aba 0x55e3048339115a 0x1adc1338bf90dcd) (w 0x123c24c89af1056 0x190426a85910c0e 0x1b3c4208c6f0c86 0x1934366841d0fde)))) (q (q (q (w 0x1194261846d08de 0xd941ac86c708d2 0x5662d3801506ce 0x1124016800f149d) (w 0x171c2e489df0896 0x211c3fc89d1099e 0x25b436780710d9a 0x17c437186e50b12)) (q (w 0x4fc51181590bea 0xee41df83c506b2 0x17d448c4159802a 0x2cb4623863282b7) (w 0x155436786e503b3 0x16cc247849b0b12 0x193420e84d51696 0x288c236846f0d9a))) (q (q (w 0x11a423284c3027e 0xf142d383390dc6 0xd9c1dc83bf06ca 0x5640ad834b002a) (w 0x556252815482b3 0x130c101c1591501 0x20744db86cc8413 0xd541f9897704ce)) (q (w 0x171c23e8a6b0a0e 0x16243fc8a070b96 0x5641b183590d8e 0x11a20acc203002a) (w 0x1b92101c36706ca 0x17d42f886e302b2 0x56600a82090406 0x5640ad820908d1))))) (q (q (q (q (w 0x56600a836706ca 0x8b427e82251255 0x14640d8854082b7 0x104456c42098a46) (w 0x32c0b7422d8b1e 0xc0414482a70552 0xbb4304831c865b 0x2c1c27a845485db)) (q (w 0x2192199c2bb065f 0xccc30243c991f6 0x5f61cb817c8667 0x1aea23ec26b03a9) (w 0xffc04e44a58a4e 0x9ac0f444f5814e 0x157621a8b3483d3 0x191621a80391669))) (q (q (w 0x1194240840106f9 0x1afe2f884350cda 0x1bfe1d389ff09a9 0x1c2e25984ad002d) (w 0x1cde10e821706ad 0x48239ec143147d 0xdea17bc11905ee 0x138c63a43cd879a)) (q (w 0x1d2e264837c8e8b 0x17fa3a8c4ad08a5 0x2b222ffc5310c8e 0x1c2426d4769862a) (w 0x290c35047f38936 0xedc1e084be8ff7 0xfec1ed87d4897f 0x245c3bc48178902)))) (q (q (q (w 0x214645a87789057 0x1dc2435c6091055 0x3fc23048ad962e 0x245e1d8866c91f7) (w 0x217a48cc4c31235 0x21c62fb880910e2 0x122a48ec53713b9 0x24743c088470986)) (q (w 0x2a3a48ec78508d6 0xce43b882dd104a 0x11ac21a891d0662 0x2a3a48ec5010bda) (w 0x209416685e708de 0xcc419c877105ba 0x31ca412c5010bda 0x50c5db873d0d26))) (q (q (w 0x1cb4247846f05ca 0x209432184c30bda 0x227c24e870f0b12 0x2bd2349c91d0eee) (w 0x1c3c378846f05ca 0x297a412c13f0282 0x248e03b891d884e 0x2b42494c0871109)) (q (w 0x209434987810c8e 0x2c7c3bd46938f0a 0x21c430246938d26 0x2bfc6178a46904b) (w 0x17b43c2846f086a 0x1e043d68bfa90e3 0x21c426087769257 0x17fc42849538e1e)))))))) (q (q (q (q (q (q (q (w 0x21c43bb849d0f0a 0x118c21686930e1e 0x11bc4a984c30bda 0x254e34987591256) (w 0x254c586889f0f01 0x4fc4388777093a 0x21c63c2870f08de 0x1bfa44fc0710eed)) (q (w 0x161c55288bd083a 0x11bc038877715b2 0x1e0420e88710f0a 0x1d6237fc6930eb2) (w 0xe524a9c69317f6 0x107446b897f00b6 0x22f434f86af12cf 0x1df43b984910932))) (q (q (w 0x163c552889f0ef2 0x1e1437f89530b0e 0x1d643c0850110e2 0x11bc58646ff8d26) (w 0x1bfe3c286ff113f 0x1d6423785ff1255 0x17fe37f87850d26 0x1de43bd85ed1049)) (q (w 0x1a4c37f853b0f02 0x75a412c46f0bfe 0x11dc1d649539242 0x218a23bc4df06aa) (w 0x1cac22749a5851e 0x1dcc4d2865f10de 0x11dc02e805b0efa 0x164c0cc87731082)))) (q (q (q (w 0x269a23bc339131a 0x15d45ab498d8276 0x118426587d5096e 0xe341d449a790ee) (w 0x22f423b898d134e 0x40442f80710eee 0x1de4349875910e2 0x191c37f877b0bfe)) (q (w 0x17b4412846f150e 0x84427644778f0a 0x11da2ffc55b12be 0x1522349c41d126e) (w 0xcc05346ff851a 0xe161c2838b07ca 0x1dda412c41d0b59 0x109c3ea46938d26))) (q (q (w 0x98e13185b290e3 0x45a4afc49b0f09 0x1afc22a498d81e6 0x5f222ac43508a6) (w 0x15c4370417d8be2 0x4e00984548d7f 0x148a4d3c5f508d1 0x22f43d6857d16ea)) (q (w 0x1cb43c084490b5a 0x2e3a4e8c5550eee 0x178c31689d1084a 0x44c17d85df085a) (w 0x1034098813708d2 0xff409d8817091e 0x117a17dc3ff07f2 0x26ca1fec43508da))))) (q (q (q (q (w 0x17542f8862d0f5a 0x1e04326811305f6 0x1c3c21284b50262 0x10340a0813f0de2) (w 0x4ec40b83ff0bee 0xbee247840d09b6 0x1c3c247840d1785 0xbec1ed87d5095e)) (q (w 0xffe0238a4e85f7 0xbfc0988099022d 0x1e140a4848510ba 0xf04215848f102e) (w 0xbec25e83db0972 0x17c423689ca9367 0x205c1fc83fc93a3 0x1f521fec9b30be2))) (q (q (w 0x205c4d983fd13a2 0x20c09843fd87b6 0x11b423080ff81fe 0xff417d8817097a) (w 0xbd408b49b38276 0x269c1278099068a 0x26cc07f88190266 0x10943ea84850906)) (q (w 0x136c09d83db102e 0x266247840d07fa 0xfe425c846d08c1 0x205c04c842b0782) (w 0x22b204cc2fb07b6 0x12e421a845f0bea 0x205c2148a490782 0x1dec04c878107b6)))) (q (q (q (w 0x3fe17d878507fa 0x10a41e0846d0971 0xbec1ed809901fe 0x17b423789ca8133) (w 0x11ac21a845e81ff 0x51409a424f8bda 0xfe412784b8826b 0x1f52127c3db0782)) (q (w 0x11dc30d824f01fe 0x2643c183db102e 0x93e2c48bae8133 0x273c2b585970bf1) (w 0x31bc2c881e085f7 0x13ac277821b05f6 0x123407a870e85f7 0x136426d84c3093a))) (q (q (w 0x132426587d487fb 0x117e0a083548857 0x10b458789a70ee1 0x10ac23044838b92) (w 0xd0414b82d2891b 0x1cb413b827d041a 0x3cc3bf42778bea 0xb4e0a18819026e)) (q (w 0x5f22fcc36d11d5 0xcec351417d8a4a 0xfd4321863d0c22 0x131c20786d7074e) (w 0x1df43b989cf0ad6 0x1d1a40bc61b0b4e 0x1dc41ca816d01a6 0x269c359868d0cea)))))) (q (q (q (q (q (w 0xe3432f865b0ca6 0xe9c01584c30086 0x10c422784d5075a 0x126437585d1085a) (w 0x86c40b83af0186 0x267c3b98aad09d6 0x16662cc86408187 0x1c1ca83a7099a)) (q (w 0x19a435886d9019a 0x1d1e34d86b90d3e 0x103c31e83f5074d 0xe541d44817898e) (w 0x1d1c3588001004e 0x75c24e88170d72 0x173426f85f9116a 0x22f44cf80c30b8e))) (q (q (w 0x1de42d3877d0ee6 0x1d1e0318c388187 0x10d42368c2f08a5 0xe52456c0c30eee) (w 0x23ae1d383ad0086 0x13524acc14512b1 0x20724d9c4c7081e 0x2e3420c89d196ee)) (q (w 0x17fe2c484df0bfe 0x2b1a4f0c39d15d1 0xe3451d49ef8bea 0x10d4258848d891a) (w 0x1232511c46d00ae 0x123602b846d086a 0x217424684b30f71 0x208c5118785091e)))) (q (q (q (w 0x232c378448d88da 0x114c09d8147091e 0x11b421a848d01ba 0x1ee62f88462891b) (w 0x13c2411c9030ee1 0x153c5d048cb8432 0x1824320893d0482 0x28544f681308a9f)) (q (w 0x22fe0a28083117e 0xd524f6c4ad1799 0x17fc4c84a158426 0x1eb420e8b4118de) (w 0x1dec3be87730f02 0xce40d745ff9082 0x2940a480809447 0x9442d14a3b8142))) (q (q (w 0x138c2948b52947f 0xdc1f2838694f7 0xf96172876e806f 0x88617a82211841) (w 0x6ea17ac1590db9 0x80a0ddc5f3073a 0x10ec44b42038986 0x225e2f989568dbb)) (q (w 0x13da2a1c1810a85 0xdc4443495786fa 0xfdc23a886c951f 0x190431f82390b52) (w 0xf5c30d89bb069e 0xc3c42e860911ea 0x1dfe14b877e8b53 0x189c11b83d11039))))) (q (q (q (q (w 0x2ac44e2835706a2 0x1b843a7826e9377 0x310440e474f8ade 0x172c4314a9998b2) (w 0x2bdc1eb88069563 0x11d4304885d0c46 0x1fbc1fb86090c4a 0x2d1c317480792da)) (q (w 0xd3c17f864d083a 0x169c2fb8b4b0c6a 0x2ad630487850c0e 0x18de55a86371695) (w 0xebc208845d0b59 0x105c5378448875f 0x2a4c1d7881d06da 0x9ac133825f0eb2))) (q (q (w 0x1844304860f0c6e 0x169c3b9877d0b92 0xebe3bc848d0eee 0xc4c1a782170c45) (w 0x224c1e88b44882f 0x90449e4623879e 0x3fe26480fe8c6f 0x15fa549c14911c5)) (q (w 0x151422e457f896e 0x28762a38a1c88bb 0x8220efc3e303bd 0x2bfc53e42098be6) (w 0x3e002800e94fb 0x2ca22a7c9e90a9d 0x26fc4dd4ab5827e 0x10860e284209377)))) (q (q (q (w 0x5de0bb8837104d 0x2b7c476855513a5 0x20de187836b088e 0x16fc28d82430fc5) (w 0x2b1e00b82f493a7 0x52e23d814b0ba5 0xc640b5821b10e5 0xd9c4b486e288f7)) (q (w 0x11d4312496986ca 0x10545764ad18c16 0x484112803a95d3 0x8961ed83d905ee) (w 0xf665a6846f0949 0xbae17582e90581 0x6140bd8c1913a5 0x1b8454d84e30be2))) (q (q (w 0x9442d044a58a4a 0x9461cc81370816 0x24f2068c3f301a1 0x8322d0c3f107de) (w 0x274e2f28297102a 0xf361d583cd0751 0xa72576c1431809 0xbdc3838aa7091e)) (q (w 0xe1217bc1fd010a 0x8941c0808f17a6 0xec00883b706fe 0xee106807902ea) (w 0xd44047c48f17a9 0x1c1c553814109b6 0x1e401d880b010e 0x4dc19c8757041a))))))) (q (q (q (q (q (q (w 0xb8451c80f315da 0x4cc0788b8501b6 0x202c03d82f68077 0x2bb409b803b011a) (w 0x3c45c280db05c2 0x1ec43f5403b8266 0x19242e285a480f3 0x83403c857913aa)) (q (w 0x2f541a840798eae 0x28e419c807907b6 0x2bb4045801d00fa 0x3cc3ab8089041a) (w 0x2e1406d82e50282 0xec36780830e0e 0xee09b813301e2 0x37a03cc0ff1015))) (q (q (w 0x25cc1d6407b85c6 0x2263d58b2e80fb 0x23604e88011379 0x1b3c079843f0cc1) (w 0x21c041820d1016 0x1dc03a8757010a 0x46c2408818844b 0x294212880b01ea)) (q (w 0x2360468077044a 0x88c21284c91015 0xcc41a7826b0fd6 0x45403b88130456) (w 0xbfc0a38757021e 0x2dac04e4225810a 0xbfc1928085044a 0x484112c1470eae)))) (q (q (q (w 0x2dfa115c14707b6 0xbde0a3880b07f6 0x3d408b82211025 0x36c173822b05ee) (w 0xaf43b785f70eae 0x8ae0a3809f013a 0x834405817f1415 0x48436780f301ea)) (q (w 0x1d5c1928801022e 0x49c094803a82ff 0xf6c5b580a685ef 0x51c08b82ff0232) (w 0xe16022800e86ff 0xcc42bcc7ff10fe 0x27b424087c70076 0xbfc42a837f1016))) (q (q (w 0xb9c17b81170232 0x51c06d817f0f0a 0x17dc0418087010a 0xce45e3403b857a) (w 0xbfc192878510e6 0x1b3c3b780f1022e 0x1d5c01d806900da 0xee0418085028e)) (q (w 0x1f420bfc8db114d 0x1af217bc7db1746 0x18c367432589c2 0x2d2c3f5437f80d2) (w 0x17c426484688b4b 0x14845c245c58876 0x2822290c2e101ca 0x10e433080fb01e2))))) (q (q (q (q (w 0x11d408386c281f7 0x136c04b874d07e6 0x9a410584d90756 0xdfc3838aa70282) (w 0x1f9406e805701f6 0x14843b784410f6e 0x3845758088812f 0x120425f89770eae)) (q (w 0x25c0a184351412 0x2e743b7408995b6 0xe343ed808905c2 0x2f423085f10f32) (w 0x10d450484810cce 0x22604b814315b6 0x22201dc03b0455 0x51c626408988da))) (q (q (w 0x2a9c22c807c812f 0x1f1c02b806d170a 0x1f617080db0112 0x50c55389b50e49) (w 0x2243e3813b160a 0xd6a03ec2e100fa 0x113c225842f0862 0x1c1c553829c81f7)) (q (w 0x41e00c80db06fe 0x1692115c3f50755 0xfd43ed895512ca 0xa44427429d871e) (w 0x1ac410383948873 0xa7439586b90d1e 0xeac4b9837106e6 0x124424c8aa717be)))) (q (q (q (w 0x1e6438387b70fca 0xdfc026804b0872 0xa7c08380db00ae 0xf400c807d0ede) (w 0x1532025c0890f8e 0x63c0cc87db073a 0x2922083c33911d2 0x2042a68225011a)) (q (w 0x2740fe824907be 0x2dfc4428137014a 0xb5c08384c30106 0xce40d7870706fe) (w 0x6403e876f0022 0x2a6200cc04b0826 0x4fc263882d0622 0x1cc01d404b8982))) (q (q (w 0x1c944cb86cf06fe 0x288c42087070096 0x1dbc00c87b70fca 0xce404487c700fa) (w 0xee01886ce8033 0x2063838aa70279 0x1e6420985f51675 0x11bc03d40198032)) (q (w 0x2cfa00cc0190fda 0x118c3d5843d0076 0x4ec55384d88077 0x11bc00c803b0986) (w 0x62a01dc2e30bda 0xdfc034829507b2 0x1fb4171807d0076 0x11bc17180e08077)))))) (q (q (q (q (q (w 0x20201dc7ed0076 0x50c0a38725093a 0x6604487c70032 0x113c0eb83d706bd) (w 0x1f6464807b86e2 0x17341b7872f06bd 0x222c33e899a8103 0x17442178431076a)) (q (w 0x2364b087788113 0xd4c2e982ed05e1 0x2b44b384df0b1a 0xd7c32f86b116de) (w 0xfd403d83b50d72 0x1ddc1b888d7133e 0x16c2ac855b091a 0x13a41ba88c515b2))) (q (q (w 0x9ac3b9877d083a 0x41e2468776815b 0x9f4621413d8936 0x21ac3258bd88317) (w 0x11dc24d861b0b4e 0x1e0429b8afc840f 0x12343bb85ed040e 0x4f609e8476840f)) (q (w 0x896261890308ed 0x14ac0e081431269 0x180c166864b0492 0x319c33784650bce) (w 0x81c2f6861b05be 0x130c243870f08ee 0x70623b82250ee2 0x135a112c0ad0f01)))) (q (q (q (w 0x2da214ec4c3027a 0x1c3c45e838d1102 0xa740a0813f0de2 0x12343bb81c109ca) (w 0x1e043d388228383 0x11dc24684c30d26 0x136a0e0c1c10ef2 0x1aec1b38069171e)) (q (w 0x4f42f6872d08c6 0xa7620e81c10f56 0x1e0420e813d09b5 0xbc65bf890485db) (w 0x4fc3788b690e1d 0x149c14e82ed0282 0x81c3ac80ad0ef2 0x10b445a429d8f02))) (q (q (w 0x1de4246877708c6 0x4f42f6829d0a62 0x4f4428429d8382 0x10b409e844885db) (w 0x1ddc0e085ed08c6 0xc4417413d891a 0x4f41b584fb159e 0x178c30282d105da)) (q (w 0x11dc30d8463085a 0xa740e082070bda 0x12e209ec48d0eee 0x3920e0c3b70782) (w 0x11bc09e40e58286 0xed42b48ba8827b 0x1cdc0b542078dae 0xb4603a88fe853b))))) (q (q (q (q (w 0x2a6a176c7551039 0x15c43738b830306 0x17144d387d5087a 0x138c29281bb02fa) (w 0x1de4456822486a7 0xf665ff87ee86df 0x8963bc80c30449 0x12e025813f0d4d)) (q (w 0x2b64540863b06a9 0xbb21efc26b083a 0x22bc530820f10da 0x1e0439f826f06d6) (w 0x20b457489a307be 0x71428087730efa 0x952176c4e50eee 0xf7e39687810e9e))) (q (q (w 0x1abc0c7868902e1 0x16c1c683950a46 0x14044bf83a700ba 0x2dc2e94171883a) (w 0x194c521872b08fe 0x1a5434b869f02a2 0x16c0d3835f0d22 0x13f40ae81d5039e)) (q (w 0x5c41b5836d06e6 0x163c2c385910aaa 0x9ac20e8ad9118a 0x50437883df075e) (w 0x138c025870f05da 0x1dcc3be822509ca 0x1ddc2f98501057a 0x2cda05bc13d0f06)))) (q (q (q (w 0x54620e8ad90b22 0x28641a9838d0c45 0x130c26281510f02 0x1dcc3be89b307b2) (w 0x26644e28b81038a 0x18243bb849b1126 0x54605b878509ca 0x22d401584310199)) (q (w 0x291433588b3055e 0x5443bc85ab07b2 0x182424d8b81062a 0x1dcc3be80b70f0a) (w 0x308a05bc48d0eee 0x161c5ad87f710d6 0xb2424d83310c7e 0x20cc304848d0eee))) (q (q (w 0x2dc3ac81b1057a 0x30c19389d282a3 0x12343bb872d0a5a 0x1d6415e883314ce) (w 0x101c51f41a7816e 0x235c1c6820908d2 0x1e043d2841d0ef2 0xb2442185e5034e)) (q (w 0x1e14246877714ce 0x20cc09e85f302a2 0x2dc3ac81b1057a 0x2e6c4958758816f) (w 0x1eb43bd850d031e 0x20ca0a8c0b70b4e 0x269c2f382cd1256 0x69e2fa80b7057a))))))))) (q (q (q (q (q (q (q (q (w 0x181c3c28bf106dd 0x246c53988330e1e 0x132c21583bd0982 0x169c32682bd0986) (w 0x82609e80b70ef6 0x83c5a585f91685 0xcc44fd884118de 0x1df439681a70906)) (q (w 0x169c3d687550ee6 0x5420d3c209016e 0x69c1c6824f0662 0x2a8a0a8c0b70ef6) (w 0x30c46483a70c92 0x69e09e8779117a 0x14cc41381df02ed 0xd044fd89d5034e))) (q (q (w 0xe34220877b0e5a 0x2dc16d8b391092 0x63c4e9808c82ef 0xe340bb82cd1736) (w 0x17d405b877b0e5a 0x2142046c2db1672 0x27ec3878815093a 0x10f441482cd176e)) (q (w 0x269c2f3842d0bc6 0x17d439682db011a 0x8944af88b4811b 0x82c37841778ef2) (w 0x18c40fe82ff12b2 0x126c3c28467094e 0x69e272872d091e 0x23e40c180830dcd)))) (q (q (q (w 0x56c2b9809909fa 0x1bc41b5895904fa 0x5dc0d38b610892 0x177c21685e3087a) (w 0x50c0a887810e5a 0x18c028809c8133 0x1d413e8a11073e 0x2ef2028c14312b2)) (q (w 0xe3402886f1083e 0x12c387809908d2 0x1df4396808d0eb2 0x5443c080b70ee6) (w 0x2a4437340518bea 0x9da046c1431816 0x26605b827f155e 0x4b406c806d1875))) (q (q (w 0x23404c80a3014e 0x109c03b8a5f0e8e 0x1c3c0a18a4b0de2 0x144261842b0982) (w 0x5443c080b70bea 0x26ec26d4051820e 0x2662518315011b 0x2de11a82390a19)) (q (w 0x127c26a83d10c41 0x286404488b4820f 0x174437844e825b 0x188c21883ad0086) (w 0x4b42fc841506da 0xce450188410ee6 0x1894310821d0efa 0x1dc430487770936))))) (q (q (q (q (w 0x126c42e831500a2 0x4b63ac85a70eee 0x1dec2f88525125d 0x2c3c0c781990b0e) (w 0x1dc42e885c910c6 0x6644d2415180a2 0xdcc334873f019a 0x112c224869b06d6)) (q (w 0x30c27281510bf2 0x1dcc3bb804b0b4e 0x26cc19c88410efa 0x20120a8c0510ee2) (w 0x9843bd831d0332 0x20b41aa835105da 0x1dc43c2804b0672 0x1df43b9877700a2))) (q (q (w 0x1dec61e86308097 0x133c40784950c0e 0x5442b7848f0096 0x1dc43bb83390186) (w 0x4b43ac878500a2 0x1af44e2881c8097 0x5c44d7836d099e 0x138c2c38591043a)) (q (w 0x24ac5a588c50be2 0x31bc4208355083a 0x1df4135833915f6 0x1de43bb87710ee6) (w 0x1d640258781015a 0x17440ff404b80a2 0x4b62af8262815b 0x2242025c48d0095)))) (q (q (q (w 0x14cc3bd87790b56 0x1bc413f85bd0a5a 0x1dcc4e28b610c92 0x155430d87770096) (w 0x8742c3813d1126 0x123430486251126 0x14a45aa880482a3 0x164459b85f109c6)) (q (w 0x5443c087ad1056 0x1894449896d0b0e 0x26cc02587730c12 0x54602887711082) (w 0x138c28c8a6d09ed 0x5c62c387ad0be2 0x18fc0bbc5c90bf1 0x13940b88991034f))) (q (q (w 0x210424687770ee6 0x2220efc781083a 0x1de42ac88b50ab6 0x1443b887730efa) (w 0x12343c089b30eee 0x1eb40d385fe83ff 0x1dc40ff81df0a52 0x26cc3bb804b00a2)) (q (w 0x69e2aa8151091a 0x2b20ffc0c30f09 0x8262b386d10ce6 0x82410b821d15f5) (w 0x69c0ff84e50b4e 0x1ddc028877102a2 0x1b442b24209891a 0x139410485f90d36)))))) (q (q (q (q (q (w 0x1df40d385a703fe 0x21044d987770ee6 0xd6a0d3c151091a 0xd6a0ffc0ab13be) (w 0xb1416081a1051e 0x1cfc27b84dd03fe 0x1de4233836b0a66 0x1df445a844b0892)) (q (w 0x1ddc02580510ee2 0xd7a0ffc5a70f0a 0xe9c1d48415004e 0x14144aa877a8413) (w 0x8243bc818f071a 0x1141ad80fb151e 0x10c415f82c10c7e 0x1df40ff85d10b92))) (q (q (w 0x123442089b30eee 0x69c0a880510ee2 0xafc14286dc83ff 0x15ec1cb818f0faa) (w 0x14a40ef85190a36 0x1eb43bc85f109c6 0x10742d68a8f0b0e 0x1e140d381ff0f02)) (q (w 0x12c028877102a2 0xce424689b30eee 0x2e420a8c0510ee2 0x17c42718a7b180e) (w 0x18c40868136834f 0x18fc26186070272 0x161c41c82530c86 0x81402887710672)))) (q (q (q (w 0x4e62128870821b 0xa34402808903d5 0x290c350861116ee 0x117c1328351098e) (w 0x4e437881411496 0x9d408685bf10ee 0x12643b9877d0466 0x1dec02887710672)) (q (w 0x1e1424e870f034e 0x123c24687770936 0x436396804b02a2 0xc8c3e58bd10c61) (w 0x123c025872d021a 0x1274387849b0f0a 0x30c246877702a2 0x5443bb849b0f0a))) (q (q (w 0x15bc061410d891a 0x30a09cc49b0f0a 0x1e1409c810d0a66 0x12c0a887770936) (w 0x31bc51040c3891a 0x14044bf80430672 0x1de429c88bd11ae 0x124424c87730efa)) (q (w 0x1443b881510eee 0x1e0420e813d091a 0x85c22e410d8186 0x16c45bb85ad067e) (w 0x14a409cc7ad0bfe 0x126c24c810d09ca 0x1dc402581510eee 0x1e0420e848d00a2))))) (q (q (q (q (w 0x140409c410d8186 0x1e0420e80510ee2 0x5c410b8b4a8273 0x1e0420e855508ba) (w 0x1dc419f833d09ca 0xe5c3ea413d80a2 0x161c0b885190af6 0x107443b813d0b5a)) (q (w 0x138c2f887850f02 0x4f627281390ef6 0xff407c813b0235 0x1f5419186150876) (w 0x146c1cb81ad004a 0x26442bd85870a32 0x29ec09e8c6f03be 0x4e43bd85f109c6))) (q (q (w 0x12643b9872d09ca 0x127438787850922 0x54424787770936 0x1e0420e848d0096) (w 0x2882012c10d0186 0x1df42ff8c6f0a02 0x1e0402887710ee6 0x235c4bf80430672)) (q (w 0x10740128779117a 0x126424880c30f02 0x1dc4246877702a2 0x4fc04c402580a2) (w 0x75c1c6824a8097 0x1014141405191ae 0x664558863e8133 0x149446f40c38672)))) (q (q (q (w 0xcf417940f989c6 0x1f1a086c611051a 0x1b41734139893a 0x207a09ec0dd01be) (w 0x102a0a8c4cb0992 0x29204dc04d0136 0x91404d805507f2 0x5c603b81508137)) (q (w 0x213414d811505f9 0x207c10686cb0c2e 0x1d0404380850106 0x5c4039807700ea) (w 0x4560b88145026e 0x83441c82490135 0x221204dc74113f6 0x1d044fd809b040a))) (q (q (w 0x207c07a81308137 0x5c403b81450136 0x1b2a04dc075022a 0x1cc0a2809b1096) (w 0xbe405f409b82e2 0x207c10686cb087e 0x21c0428083024e 0x1dc03981150136)) (q (w 0x286204dc74100ea 0x18fc1fb881d15c2 0x26cc07d40bf8fde 0x123c42e87d081eb) (w 0x45c08c82ff0646 0x26c0a28741010a 0xfec40f411581e2 0x88424080a307b6))))))) (q (q (q (q (q (q (w 0x4c43a081170232 0x3c404d8145022a 0xec4638878c822b 0x21419187d10266) (w 0x1d040a280f1025e 0x5140788117022a 0x107449b41158136 0x5420b8c4c3024f)) (q (w 0x26c0a28747084e 0x5c43e681150d96 0x1934121895c82e3 0x69e22d846f00aa) (w 0x262c12183230c61 0xb2c3e4405580aa 0x95c0d38055073a 0x20c3a08063120a))) (q (q (w 0x5442d384b70996 0x5441ee81150d96 0x26c3a381710fa2 0x15608a86cb028a) (w 0x1f34213857507d1 0x54425b838b00aa 0x110404d81710fa2 0xe9c4a185b080ab)) (q (w 0x5465b9891a822b 0x222a0b8c28f0dfd 0x182423d87ef020e 0xb0c11d8a68834f) (w 0x136a0efc2870ffe 0x2ae448641ff87de 0x886483881c8413 0x89624d84a30e2d)))) (q (q (q (w 0x1152121c2e51289 0x1914479424b8e62 0x92e29384e30496 0x149c27185b502a5) (w 0x7f42d187e284c7 0x13e41f182630b06 0x29541cb89090e8a 0x17ac27185270022)) (q (w 0x98c29742778486 0x9dc0c281831706 0x4452a85171212 0x90c2f584e30a4e) (w 0x1bcc13685ae8023 0x4412382530142 0x155401a80310b0e 0x160c1ee875b0f2a))) (q (q (w 0x60c5c1890904c6 0x61427185270486 0x149c271815304ee 0x169c32589088023) (w 0x1c4408f866c8143 0x217c14f831b11b2 0x13dc01b838707c2 0x2a9405087950b6a)) (q (w 0x1e64125878b0022 0x2424398852709c6 0x1d6a008c243128a 0x1e545f9824317f6) (w 0x4600889090c8e 0x2862d181fd1705 0x30b2008c46f0021 0x319a121c82d114e))))) (q (q (q (q (w 0x5a008c0110a4e 0x61c2b8829710ce 0x7da123cb83041a 0x2bfc3f3424b9486) (w 0x11c42f580ff1602 0x1d6c4988799086a 0x1e5442f80110f1a 0x31dc3794253963e)) (q (w 0x303c0a48c0084c7 0x1e340b2878b0bde 0x11bc171875b04d6 0x9ac131801110be) (w 0x2c7c3ad885f02ca 0x94c008878d0f2a 0x10745c9846484a7 0x1bcc0a480e284c7))) (q (q (w 0x1c444bf8bdf00ae 0x2304131842d16de 0x2c7c3ad85eb08de 0x94c008878d0f2a) (w 0x9b621a8a3684c7 0x441368aeb0ab9 0x94c131878b08e2 0x98e18986a284a7)) (q (w 0xf22136cc630e05 0x219213bc457091e 0xb7c129427d861e 0xe5c26584688507) (w 0x179c05d84648537 0x11bc2f589130592 0x1ebc05d84608587 0x49416140bb88de)))) (q (q (q (w 0xa0c23780df0176 0x16c04040bb84a6 0x92040c371075a 0x1e342e88b4d04fa) (w 0x126c05d852b0892 0x443c6878b06e2 0x11c4187827684a7 0x9de12980110f1a)) (q (w 0x2ec13b885f1221 0x11bc45d425384a6 0x12243c58bad004a 0x1e3405d852b0bd6) (w 0x46129875b0022 0x2ec008889f0f31 0x12bc25b80088023 0x9de385845284a7))) (q (q (w 0x9f62cd83970a39 0x2ec008852b18cd 0x2ee143889c8023 0xae208bcc65022d) (w 0x18c1b34283852a 0x2342161c0dd1816 0xb8c01242ed8aae 0x10d4235845085e7)) (q (w 0x9de13b8a3685f3 0xaaa110c8ab0441 0xce458a8895070a 0xc9e0ae82fd850e) (w 0x19b219ec30b177d 0x5c416240938126 0x5c615e800d0582 0x16021a9c3390021)))))) (q (q (q (q (q (w 0x824012436f861e 0xe1606485ee8413 0x1d421c5c0170e29 0xce41b74395886e) (w 0x217424d87608753 0x4400a8916875f 0x4ec60543b188de 0xc43a243bd88de)) (q (w 0x24c437d80dd0066 0x11bc1d883bd0dde 0x940a0813b163e 0xef63258b488763) (w 0x921d8c61b0762 0x192c19c8b4906de 0x2c7c00883b10ed6 0x186c1de43b18c36))) (q (q (w 0xf261878ac8877b 0xec400883bd004a 0xef624d8a528763 0xf461d8852b1699) (w 0x28c09486f70231 0x302c21380770cda 0x9f423780ff107a 0xdbc0c786ef0e1a)) (q (w 0x2c9c2958015112a 0x95c1a881410276 0xf44012830f069e 0x4458f83b106a6) (w 0x9f61cb89c28147 0x216c3e6436f88de 0x443b1846f161a 0xec658f80a30fa2)))) (q (q (q (w 0x1bec60580550cd9 0x4ec09f81410e32 0x15623780150762 0x207c02a8b010f75) (w 0x1561b780a30fa2 0x2821d8c37d0ab9 0x1f1c2bd80a1961a 0x11bc5a683b10012)) (q (w 0x138c1b780a3163e 0xec602a8aa50a4e 0x2821e8ca230df1 0x149c27185eb1176) (w 0xe0404940a18af6 0x2c7c050864b0d7e 0x161c0088339002a 0x24e2378909154a))) (q (q (w 0x2d34049838b1015 0x138c29383b10882 0x28c58f836f00aa 0x166c03c405581fe) (w 0x2ab43e340798146 0xdac441409382ca 0x54c26e8093121a 0xec012852b00f2)) (q (w 0x2c7c3b780550bee 0x1e4c04940798146 0x28627285e309ba 0x9da049c1610125) (w 0x54c2c38093086a 0x1c9429584e50142 0x44143835316b2 0x2c7c3b7805502ca))))) (q (q (q (q (w 0x1e41db83bb0146 0x28c2fb803b004a 0x10d457f827680f3 0x30cc39284e50bd6) (w 0xec01280790fd6 0x28c02a876f0bee 0x2da43834093963e 0xdc40ea8bdf00ae)) (q (w 0x30cc39280930f8e 0x59403c87eb04d6 0x17dc3b7803b004a 0xee02a80a3163e) (w 0xc42f389e100dd 0x37c07082b50292 0xc6171832916e2 0x3140658c3702fd))) (q (q (w 0x5942f7886503aa 0x1be15e800d050e 0x1b0a03cc3710ec1 0xbf2049c4d908ea) (w 0x2c7c3b587c302ca 0xec58680550022 0x1541358b668143 0x28c03c83ac8147)) (q (w 0x28402a8b1f083a 0xc406e802500ae 0xc601d8b1f0286 0x2602050c20b04d9) (w 0x9417180a105fe 0x1c841b8849d070a 0x15458f876b0f86 0x13a2050c03b161a)))) (q (q (q (w 0x15401282e315a6 0x1c7403787168147 0x4413580a31866 0x4602a80310142) (w 0x443b088e10e19 0x4601880a1163e 0x2c04255827d0f51 0x1394008890d148e)) (q (w 0x46237803b00aa 0x1dba018c3031039 0x74563403b9186 0x163c59b40558042) (w 0x12bc25b805480df 0x12ac25880548143 0x217408282a88147 0x41618a82870ed2))) (q (q (w 0x54e2ad816909d9 0x22420b0c145153d 0x132407e417f93b2 0xdf422840fd8876) (w 0x1354262899084db 0x37a13bc41d1366 0xad4012427d88da 0xd5405b8c24856b)) (q (w 0x286c44940b7964e 0x182424d86231702 0x16621a9c4c7098a 0x103c266869f0db2) (w 0xa7614e8baa86df 0x310435b863b016d 0xc3c44488f48703 0xee01d885c8717)))))))) (q (q (q (q (q (q (w 0x2c1a1d8cb490049 0xebc1ecc46b086a 0xef21d7c76f061e 0xb8e171876100f2) (w 0xedc1dec4350f25 0x14c43b182e30776 0xebc012846f169a 0x263c5f742e38ede)) (q (w 0x9458b831b0eb6 0x443b2864b1692 0x295a18dc76f0ed6 0x28a43d7846100a6) (w 0x11bc18d876080a7 0x23f2171c3d905c6 0xb0c53e431b861e 0x1bbc23786bb075f))) (q (q (w 0x44394813b0282 0x51c60543b78bda 0xeec5b086ee8777 0x1aec2658b130d92) (w 0x126c00880ff107a 0x1d8423782e30ede 0x202417f833287b3 0x1d6c1e4885d004a)) (q (w 0x11ac2f685f71452 0xcce523848f086a 0x12041e4c4cb1079 0xedc3b7833307b7) (w 0xb8e1ec8a4705c6 0xaa214ac2950049 0xd5c11b8c2917ee 0x124c26b433386a2)))) (q (q (q (w 0xf664ac86ee876f 0x16c2029c2df00a5 0x22221efc5911392 0x1cdc1ab88f50422) (w 0x5cc01243e38616 0xace159802482e7 0x9215bc2b70049 0xaec01242b98572)) (q (w 0xb8617080248577 0x920bcc1790049 0xa4401242d785ae 0xa4e14980248523) (w 0x9218fc31f0049 0x604012417b82f6 0x6160c280248303 0x61a173c29f05cd))) (q (q (w 0xac40124187853e 0xca619480248563 0x921f4cb3b0049 0xc84012421f843e) (w 0xfee4cb80248643 0x921fec9e70049 0x2654012441394ca 0x10ae3a48024884f)) (q (w 0x9221bca770049 0xb1c0124439918e 0x10fe5a88024858f 0x92228cb710049) (w 0x2d3401244559042 0x116614f8be488af 0x92113c29f044d 0x225c012445b8a86))))) (q (q (q (q (w 0x1186252802488bf 0x91a00cc0190049 0xa7c09e4247853e 0xa0e1418024827b) (w 0x9207cc0f90049 0x21143a140259382 0x443de429f86f2 0x3441d543798f8a)) (q (w 0x2e5c15644678b42 0x25041d544718196 0x290c539447783a6 0x20741bb82ec88f7) (w 0xbb62ab8ba9092e 0xc7e149831f0571 0x25a2131c30504c5 0x28cc3dd4377802a))) (q (q (w 0x73c10b816a8907 0x2220b5c15f0632 0x226225844f07aa 0x2b7444d830b16f9) (w 0x23d41eb85688633 0xb2a244c30f0c4a 0x126c56f42cb84d6 0x125619c8578891b)) (q (w 0x125e0a4806d1789 0xc6c187883715a9 0xc4435244a58936 0x129e09f8b27105a) (w 0x90611e824110fd 0xb14023828f01a5 0x19dc0cc89d710c6 0x11e19c869d143a)))) (q (q (q (w 0x224a25fc25b1511 0xa741a845178aaa 0x1476021865e853b 0x21021dbc4c5076d) (w 0x286432c8a430c6e 0x15a44d986d10daa 0x13241e445218c3e 0x11b421a88f08793)) (q (w 0x149e30488b70993 0xb5e2fa82d707d1 0x130c4ad83fb13f1 0x217417f82b9101e) (w 0x2bfc4c785db0c12 0xe5441e82d70eb6 0x2c1c47889770202 0xec293843508da))) (q (q (w 0x10d423688f10c36 0x124e24986b68077 0x149e01d80710edd 0xe3462f80b70ec9) (w 0x270c35b80bd0be2 0x307453083c915fe 0x25dc56d836b07c2 0x11b401d876f086a)) (q (w 0x1c3409f86a71882 0xee3ae87670a4e 0x2de3048b0f0eb5 0x2bbc0d18ae50521) (w 0xcc462f83390092 0x5440c7823b0b96 0x2eec4f5891b0c86 0x68a0a8c5890ece)))))) (q (q (q (q (q (w 0xc045f541a38092 0x126c5ff86408477 0xec3b086091702 0x6544d1817e8a4f) (w 0x5fe17f830b0692 0x1bbc1c988810445 0x994223807f0f96 0x224419986b9041e)) (q (w 0x1d74394876707e2 0x10343b5803b0ec2 0xa9c1088ba6832b 0xd5c0ca863d0b96) (w 0x268c26b84d913b2 0x130438689eb0ece 0xf220cac03b0ec2 0xcac19189591246))) (q (q (w 0x204a1f8c76f0e52 0x27dc04281b514f2 0xfc43188a9317ce 0x11c40ca81410dde) (w 0xcec62f82c702fe 0x1dbc3b587290662 0x13044c7870d13d6 0x5fe3ae803b0ec2)) (q (w 0x15e437783f10eb5 0xca41a882a90282 0x239c303863105fe 0x1c344c7817f0c82) (w 0x1d843b7876b0982 0x149c3b7856f0076 0x5460a8876b09ca 0x41c174821d0a41)))) (q (q (q (w 0x1fbc5c0849b1126 0xcec29e41078c12 0x315452f89f682ff 0x1c3401b8039070e) (w 0x130437086ef12a2 0x1dbc2b7826f1496 0x1d743948767020e 0xec3b084e309ca)) (q (w 0x5443b285250b4e 0x654093876a832b 0x21ca0dac03b0ec2 0x2ac61542e98422) (w 0xce4022831916fa 0x1ff4431817f13d6 0x13943ae8767050e 0x11c60a881950ed6))) (q (q (w 0x27dc2bd81b90d91 0xfec43b8c4b1526 0x1304377870d0652 0x17c427187291496) (w 0x4401d8761032a 0x6d43b781510eca 0x193459641b988e2 0x4462583231796)) (q (w 0x15ec1e4895888e3 0x1bbc38684710afa 0x1d843948a4b0982 0x6e43ad81b50ede) (w 0xec0a88765032a 0x6561f7820682a3 0x2de2c380b70edd 0x2dc0dac4a508bd))))) (w 0x2de3b7803b0ec2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(4,981901280825409620),(5,15089819494550180372486),(6,1491011),(7,3136225745947647451142),(8,2040039),(9,8523427205130032005267),(10,163),(11,119860593524869),(12,16912449588),(13,60480052191239),(14,119860593524871),(15,50583239294995),(16,119860593524883),(17,702641815212294172),(18,1153058410315055156),(24,2150158270771006118243476835762205),(27,14228693133),(29,14295564328),(35,2271904730337120615005309613998121),(37,562999436679594013),(39,876598),(40,9076797938913417756692),(41,9187514498681939615912),(42,131956026753228),(55,309519166071417308204323258414),(56,16980287645),(60,954855486757838888),(61,269902968825057839341090422788),(62,262474421894980846719814647812),(63,14647097636781151133702),(64,309517050082190010890668589097),(68,2211045117894790725774589156491284),(70,37782326469233576113569824),(71,720662261438062653),(73,20605184100366420808196960537222053916),(75,12349218951),(76,15436669071),(77,1026907036435193956),(80,1139542661952815261),(81,1139542661952872654),(86,1252047431223722039),(90,62128782958640),(91,76171145224350993684430888),(93,68723168157716),(94,14899912887),(95,170161456398450072011575910210939197538348),(97,60480052191273),(103,3099179117818564100100),(104,8389255239),(114,118759605117064),(119,5719867316400044381368080398434316),(122,477432143740567558),(124,1085494519158644788),(125,3911124121526621863942),(126,137453719216315),(127,2040027),(130,68723168157725),(131,37783064411066215040720962),(132,1153060607593439420),(134,32989308706842),(138,609136323133165821067845468208),(139,623988580773703691752726306956),(142,8117414171977224265868),(143,1004423675800428684),(145,454892702778335252),(147,68727060807765),(150,563012081197359145),(154,8191210138978240045198),(156,1135023662652170269),(158,9150557938145746362421),(165,2474706541639984282934696663859250),(166,218259904036963),(167,508950742452011053),(168,1031445272221958184),(169,508963389520125997),(170,68727060734029),(171,68727060529207),(172,80273342496881),(173,69219342092158518741434525),(176,101165607035013),(181,562979093499682854),(182,10773132750418941878276),(183,10773348923201055662084),(184,32038821863774984626946052),(185,95119098552372),(187,8255086669),(188,92919806599220),(189,125905424130100),(190,132506655170767),(191,7584071727),(192,125905692565556),(194,125905155432500),(195,774711505958502453),(196,5704687645),(197,1085469776657268881),(198,3726656680788855595061),(202,555361594274298060806707824004571190542380),(205,56628070391815),(209,262464748901864310168371920935),(210,10847144907794660253702),(211,309517049823958109107152937013),(215,4161085457),(218,8560329707621517860949),(221,1044962122311065735),(222,819750800968704134),(223,56628540252201),(224,138553297895631),(225,1035927981732978822),(230,8389492795),(235,55531042127892),(236,633901773380108981307044020381),(237,136903426236500),(238,7584071772),(239,17614360195764928077464281604348329988),(240,279807395833728110513388732462),(242,16711614624),(244,563012079989465129),(245,4501505510174120886311),(246,50583239294981),(247,68723168157732),(251,1819516378978623520),(253,1806001728584532012),(255,52232976982048),(256,1966187),(257,9076527747678075912287),(260,7969952809929598353460),(261,4026867729),(262,102266259734690),(271,9445872477611964604468),(272,170161456479584663999728471862468642512942),(273,8892267488468502978696),(274,116558702551133),(275,92370050850869),(277,61028264697864),(278,7583948841),(279,16912310364),(285,3959857172),(288,61026586763311),(289,1819512527131058208),(291,22473275229579145545815103704177794232331713921077),(293,34156065541740651082063904),(295,62129319755838),(296,594280740282901604388851269767),(297,9335047913376740253780),(298,626470506182420855094754123921),(305,1842040974185308206),(310,69219120722233432773116110),(311,1139543212379906212),(312,277330607474187983474303238160),(315,37480869867665103541338178),(318,14295695520),(320,12684083248),(321,103365100068916),(328,12282388532),(329,12550823988),(330,12013690932),(333,135255434084559),(334,1819522976048447520),(335,454910295165534213),(336,414377898989232148),(343,55531511914532),(344,103916265316404),(345,846777896962129972),(346,103366442500148),(347,101167016476724),(348,103366039732276),(349,103366442385460),(353,7969943788435081937041),(355,139100503121972),(356,104465954168998),(357,7584145449),(360,72845455256526777952116878),(361,999896435129557134),(362,16107003945),(363,1499188),(364,262474118076966323544475885574),(368,12416524340),(369,138555176583208),(371,1116994424628641845),(372,270246217769164845),(373,33539064520726),(374,20771479608898339994623588610886451244),(376,4868328012520238656247890067964040),(377,16711622708),(378,131951194325124),(379,76170813164884434866315305),(380,136903963353284),(381,168798499181412505082586394165698686861370),(382,46732935602212),(392,24741763350557),(395,238715522013962260),(396,1182078347344515509260360530214406964056834054),(397,68725651185684),(398,307041168527758110209454997532),(399,102815344336948),(400,1139514621251829812),(401,1139514621251829917),(402,20605244964928205628136989178802282516),(403,90715413995573),(404,139100905775156),(406,88255274563521079140515880),(407,1049457474729033893),(409,2150158270771006118242927549612052),(411,14905446623357140467741),(414,2292187139941215088357867507892277),(419,62126568210473),(425,309518863655454434163341967426),(428,80273342496835),(429,32039855016569794759639046),(430,1837520330114523198),(431,32039670540121858879045636),(432,626472923960237079812343988278),(433,887298196832829572),(434,896305396087570564),(435,950348591616016516),(436,124804368744580),(439,2474731302254601491366100744110146),(442,62129185300485),(443,972857792854523958),(444,116556286443604),(445,11953940565911115702276),(446,1031444175731146949),(447,1134987380178100348),(448,18445188631978058215374697968135569437),(450,454910295165706269),(451,116561924366468),(452,125358017388676),(453,68726724927524),(458,120411020501149),(461,140754200207543),(463,126457663250566),(468,68723168157737),(471,74357424381440191330664593),(472,17181909044),(474,15053020595190753755202),(475,8389353504),(476,923326993851793540),(477,14496702597),(478,1026940576305160398),(479,932334193106534532),(481,22542538678277),(482,986377388634980484),(483,26391030702085),(486,11953940565910712549380),(487,6241755206),(488,954842291477340201),(492,549700692145392866504416231440),(493,1004424226630074408),(495,67077793251375),(497,68723033874464),(498,1135044007711178792),(499,633901773527669423098173849757),(500,135252279746612),(502,56631426146372),(504,4888528711129457519955512354897960),(509,10537295924),(510,9445872497403912028212),(511,2619671861042086060036),(513,999917871444713513),(516,126458132881542),(521,569515288707855945981661855796),(523,68727664525357),(524,62129789771853),(525,68724644380689),(528,9150666050372171538449),(529,139104999055377),(531,10335969332),(533,1153060607525888052),(537,108862792409223),(539,6788964824610048221236),(540,135252212572212),(543,135802035404852),(552,1139511871801630772),(554,1139511871331786804),(555,16712007732),(556,851272699623800885),(557,9335083949869669654580),(558,37480722248663321169739820),(559,15503646772),(560,596759038729724023150413791284),(563,8389255176),(568,626470204135482952112831479965),(571,609138438938087785239549386760),(573,122408351430964670248878146),(574,62125158727688),(577,8412670117363044614180),(579,8389378077),(580,110016861820450416187842604),(581,16711925973),(582,68726725189685),(585,122408351399432324353982530),(586,46732935602197),(587,100616656625809),(594,1044961016020639797),(595,262470492037476332793326018589),(606,138553297895580),(607,508963388110790697),(608,6308929565),(612,1744989),(624,29140078370836),(628,62129185300488),(630,59380540940324),(634,7637744768020833730696),(639,614090803484090946724596883473),(641,4501510013224797978668),(647,118754168463401),(648,88255311515560969450618884),(649,8188125263),(650,936835043887792261),(651,15905824860),(654,15089756444153048276996),(656,20771459333917888289333279611731525676),(676,2150098843603716459575852614696964),(678,891803995416363143),(679,37782400256209871622914109),(680,360325356336767013),(681,382836208453361669),(690,13429788193594314358860),(692,13429734148748914294828),(693,13429788193594314162220),(694,13429788191944442740780),(699,13429734148748914237484),(700,382840056878374933),(703,77380587431177754084917405),(704,279256165937225769),(706,633901471333153050184327233708),(709,562979093835259945),(716,13503566162689428013134),(720,8389271631),(724,563006032944021557),(725,68726255427661),(736,2751758353),(737,116561924366501),(748,68726255476821),(759,454910295165706260),(764,5704925261),(765,77380586962747861326274601),(766,262463237744567271133242507268),(769,140754200232119),(780,7584055313),(782,37782953708079925550268453),(807,1751936540138848260),(808,51682751021085),(809,1769950938648330244),(810,1787965337157812228),(811,414377898519330836),(812,1751958533056086060),(813,1823994134176776196),(814,3318039),(815,1842008532686258180),(818,9335174032860353724600),(819,16510574808),(822,1040453574210109572),(824,10219973647879052558402),(827,3252503),(829,1153060608666992819),(830,3350807),(833,3318043),(834,3350811),(836,3219749),(837,3252517),(839,3350821),(843,3350823),(844,1769972931565568044),(845,14352044320389790793794),(846,1783483730447679532),(847,14499618272979467206722),(848,1819512527466643500),(849,1842030525603495980),(851,6107168797),(852,52233043951676),(853,3252549),(854,3318085),(856,3252551),(858,14794766178158820032578),(859,14942340130748496445506),(860,14610298737421724516418),(861,136904634466451),(862,307042076661112988414421516332),(863,1085494519158907076),(864,3318109),(865,2515281262251981731506388558430236),(866,596753900130786247992189001863),(867,80273342496875),(868,756685010740740136),(869,1026900988382969956),(870,954843394345042004),(871,1134987379439861884),(878,1139545960823349426),(880,1085497268072390852),(881,819735405523927094),(882,1035908187637710950),(885,55531042119757),(886,657604719426961424),(890,127004935594119),(891,14832083004),(896,9298239945237286486057),(900,68725181653069),(911,6375989316),(915,12282208403),(917,15053020596840490975298),(921,9335047913376136339613),(922,486444289657053225),(923,7315234848),(924,454900949786730532),(925,463926291520200745),(926,122060555919507),(933,1031446924510216389),(934,5167644680),(935,9335137995816192155860),(938,901179),(943,454900949786730537),(954,138548934582325),(959,860288146155643045),(963,136904768684215),(964,2150098844208105591415721020260358),(974,1117012568181407864),(975,8117490718327281238161),(976,29140279623709),(979,136905372770487),(984,7583809553),(986,1116972980930379896),(988,127008492945618),(992,9445872501254350430382),(1007,1819512527802261548),(1011,981897982156128310),(1015,8389378110),(1016,779213455983091866),(1017,68725181620256),(1018,6308913214),(1020,67077793439806),(1021,32040039443471537401085996),(1023,34088551882774),(1025,8744711522236567945300),(1027,37783064411067312673112124),(1030,9335137996365948010692),(1031,8188051511),(1032,56628540219439),(1035,8187928644),(1036,122056328036494),(1037,30240126828564),(1038,262470492037476332793191841836),(1042,7584202860),(1046,3154452512),(1047,14496800904),(1048,1139529467276443805),(1049,101708449873960),(1050,702591231368331280),(1053,54432000286740),(1054,981897982156013608),(1055,10846928735012546469897),(1056,745534),(1057,116010826260646),(1059,62129319952446),(1065,454896551270359060),(1066,32989040254996),(1067,8389042205),(1068,62126568054816),(1070,8389361724),(1071,136901613240372),(1072,1121512867863625782),(1073,3691397158),(1074,454896551270432809),(1076,8191336257911895769230),(1078,2271904730338006202848682145497134),(1079,1918587496001439842308),(1081,32989040255012),(1082,130299711848496),(1083,16980336797),(1084,9335097462319832735908),(1085,7231862353554427674757),(1086,563017029335531597),(1087,34088551882790),(1089,454917442998018089),(1090,999899184512630926),(1091,486444291267928132),(1094,8389304373),(1095,454892702644117542),(1096,33551491928950896100589612),(1097,8389492828),(1098,3691421734),(1100,46734747541533),(1104,1044962122042753190),(1105,118759605018760),(1106,68723033899040),(1107,1819512527668027438),(1108,68727664943149),(1112,7584071697),(1113,55531511914516),(1114,55531511914578),(1116,67102135280663800927486109),(1119,549705225506508932574216257671),(1120,1026920776303419446),(1122,62129655382057),(1124,59380540940373),(1125,486444289657118765),(1126,553977392339886100),(1127,7583875140),(1129,68725651431484),(1130,20771337597365468786936038550950920238),(1131,55531042111558),(1134,382843355278901268),(1136,7583997981),(1137,8117414157133615865989),(1138,9335097462319832473764),(1139,6308741171),(1140,51681207705638),(1141,1468229558985146436),(1142,563000534983155748),(1143,819740900330217526),(1144,118761551708253),(1146,68727664902197),(1147,454892702174330888),(1149,1035949974583124102),(1152,819740901672452150),(1153,8389378103),(1157,62127104925703),(1158,14497259716),(1159,122056327979150),(1162,16107307089),(1164,122603734704231),(1166,8892253977669620867212),(1167,135254427353235),(1168,110016824881920224040419396),(1170,9445872513899338105005),(1171,62126568210477),(1172,8191286713917142990993),(1174,2150187976193350061137708989063174),(1177,7382425622),(1180,67627347927110),(1181,414377900465856583),(1182,8389509214),(1183,62127776063527),(1187,62128715882575),(1188,1842030525804879918),(1189,1139540462795194525),(1190,68727060545581),(1191,1080990368634101844),(1192,10804756496),(1193,901257829432690476438627319828),(1195,71335183677961896652873934),(1196,8191178622027722629265),(1197,122060287508615),(1201,1139540462862303355),(1205,74357461319984126634999870),(1206,8389509182),(1207,1135007172124975158),(1208,1130533264211607716),(1209,1135032458745126981),(1210,136904768659640),(1211,1745092),(1212,6308716599),(1213,7047444454062500708488),(1214,7584186416),(1215,7583858696),(1217,382843355748802580),(1218,15053052129185043718210),(1219,1139540462862303411),(1220,4161183773),(1222,846779545021554828),(1223,92369781587996),(1224,2515298598550835422096582739853378),(1225,11946639507),(1228,68727664771117),(1229,1252034784960856082),(1230,52896740328292604724740232),(1231,6107603012),(1232,16846094398),(1233,6107602976),(1235,122059885166775),(1236,136354408792184),(1237,62129320009798),(1238,3691388975),(1240,6494042131851214160008),(1241,753743),(1243,62128111853600),(1244,62129789599789),(1247,8389484636),(1250,8389361723),(1251,74961555258889419034435704),(1252,8187682863),(1253,135254830178520),(1254,6308634671),(1255,307042983687519092713074475052),(1256,2231327526893721222966990631977004),(1261,68725651152941),(1262,1139547611097530584),(1264,127008090243207),(1265,59380540940356),(1266,55531578957860),(1268,876638),(1269,770107),(1271,101167352037523),(1272,12684083232),(1273,8187928608),(1274,8389091360),(1275,9335043388883439165585),(1276,108312969494662),(1277,105015642783906),(1278,262471701406026817888745537580),(1279,14496292935),(1280,1819512527466668073),(1281,8187928638),(1282,7181475908),(1283,7382483003),(1286,547232368000732618430704918670),(1287,8389361717),(1289,132506654990481),(1290,34088954470432),(1291,1139547611097399480),(1292,2271899778577775274351287710793772),(1294,33854018585804027250196524),(1295,12064648055249806393410),(1297,3691323409),(1298,3221610528),(1299,8892375605650314944687),(1301,2292164849161604518157858751168516),(1302,50583642480708),(1303,9335169515514481582200),(1304,1139540462862303419),(1305,56631627382820),(1306,116004651442244),(1307,1026939476592181380),(1309,515044718053547153251739172996),(1310,77380587552798587014054061),(1312,8389607453),(1313,1824016129577287746),(1314,1783483732930953282),(1315,16711909589),(1317,770065),(1318,135254830104647),(1319,1918587497101152796676),(1320,1135007167897313334),(1324,9334975842585475784844),(1325,55528894382125),(1326,8117490733720645378193),(1328,5302157344),(1329,15089670863666976956420),(1333,56628540227631),(1335,508967237274173517),(1336,62129655570512),(1338,9445872513900143747292),(1342,1108011966667571360),(1343,130298906689604),(1344,7584071712),(1345,972878685320388741),(1346,756685011478978600),(1347,9335174032860353593528),(1349,1035947775090065607),(1350,9076834030940744900742),(1351,59380406648917),(1353,990895282651799685),(1354,118759605018759),(1355,62129319985231),(1357,1085497268072390820),(1358,77380587593326032367927453),(1359,101165808361605),(1360,135254427476166),(1364,307042983687519092713074475045),(1365,10810269458237556883522),(1366,55531914567716),(1369,52232909922324),(1370,34156065519223752456855581),(1371,8389304387),(1373,118759604944929),(1374,3691397142),(1375,2292174755704676234238832385720349),(1376,549493036112338997),(1377,10773132750418941878293),(1378,14765695186),(1380,4026982432),(1381,4026982429),(1382,3691421725),(1384,68725852823612),(1386,68725181546556),(1387,70126147164355522724274196),(1388,62129789599785),(1389,1802453),(1391,68726725247029),(1392,67077793103919),(1393,9076870068535266394247),(1395,46732935602205),(1396,5704884256),(1397,118760477753477),(1399,104465887019174),(1400,136904768659639),(1401,1819522976518586421),(1404,8187772975),(1405,4026982448),(1407,135254427451599),(1409,7584186415),(1411,118761551708365),(1412,76472675441733133845897356),(1413,10773348932546904498180),(1415,8188182583),(1416,67077793439799),(1417,122060287893639),(1418,3691421718),(1419,68727060881463),(1420,563000534513369133),(1421,1108007568218382471),(1422,9335137996365948010660),(1424,72845344589573134576918664),(1425,14295908548),(1427,4161241117),(1429,3691380768),(1430,1153060608667254963),(1432,67077793480783),(1433,88255274419400942389723140),(1435,309519165997544756919495245870),(1445,7584202800),(1447,549712177088217126524649848968),(1454,74357830281905344559308966),(1455,7674633757517434462344),(1456,753681),(1457,8781695141208258961583),(1458,1026906483659022416),(1462,463904850171043881),(1467,7382458423),(1468,77380587539282836839481501),(1469,122106119944511073196294188),(1470,262474118076930293647676858374),(1471,999899184713957518),(1472,68727664713788),(1482,15503892575),(1486,56629546901545),(1487,1472713363241877508),(1489,463926292661051433),(1490,14966030416),(1493,222108462866476),(1494,68726255427637),(1496,118757793079431),(1497,62129319690299),(1498,463924642387099655),(1500,67627347927078),(1504,277331515939669825596911108140),(1505,6174670877),(1508,56631426015279),(1509,127005875388591),(1511,62129319952475),(1513,837766848812695697),(1518,1076487318427582624),(1519,4563738641),(1520,1121528814003601508),(1521,9187527987483609169974),(1523,138001461469350),(1524,8191178622027722653838),(1526,1121515066753286280),(1527,136903694672032),(1528,9445872513899338244253),(1530,30240126918697),(1534,999912929481719953),(1537,26391030841351),(1540,9187509973085166420009),(1541,118757994406021),(1542,6715317451105015078933),(1544,8486204891529061244949),(1545,8412417914134711410709),(1546,508967237945114662),(1547,1842034377115516977),(1549,124809201172684),(1551,626473226191728011715559006255),(1554,1819512527667970077),(1555,3025504733163744821267),(1556,29140078297108),(1557,30240126902292),(1560,980480549862111492157183737897),(1561,62125964075037),(1562,2150165702038093076343659325390877),(1567,819740898182479925),(1568,5167644701),(1570,1153060608667181244),(1573,9335169525961855828156),(1574,101165808361607),(1575,6308880416),(1576,13503521121195059208270),(1577,109408789782566),(1579,8855482116403384426702),(1581,4026925103),(1582,10470162465),(1583,100066832932904),(1584,972878683708817424),(1589,8486430124843791220919),(1590,119860593524843),(1591,7583948862)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2639507 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec3b081b50edd 0x6e6467876a836b 0x155427b846106d6 0xe340da84a51126) (w 0x17c427180b70a32 0xec3b0876f0936 0x85c5a58564836b 0xf2c34d86bd0da2)) (q (w 0x13dc27c8039070e 0x23aa103c4e50aaa 0x1a7c357836b0a02 0x9bc01c83870796) (w 0x20943b5856f09ee 0x1d7430d84c5040e 0x6d4271803b0ece 0x91a1e4c151098e))) (q (q (w 0x317c5d5845f041e 0x133422485c90c7e 0xe1c1e58a430792 0x9bc27b803906d6) (w 0x1dac0be859d0ade 0x13142638207104a 0x5443ae87290ece 0x186c01d87610be2)) (q (w 0x91e27181b50b0e 0x32422f84610371 0x1cf4386849d089e 0x13dc27c836b13f2) (w 0x14641c68ae30986 0x17c4123815109c6 0x1d6a0dcc03b0ec2 0x83431d8b63057e)))) (q (q (q (w 0x184c07e8825050a 0x15bc41e876b0dba 0x6e42aa857d0af6 0x146428d8397031e) (w 0x54439481b5048e 0x1bba07ec5f109c6 0x6dc4ac8be70846 0x1dbc5bc81fd0686)) (q (w 0x19340c4888d0e1a 0x1dac0a884c30e52 0xec3b080fd0a4a 0x1c320dac45f0022) (w 0x312c2628329156a 0x148c1cb883d0af6 0xfdc142818f0dba 0x2c5416082c50b0e))) (q (q (w 0x5443ae87671266 0x14943b585f109c6 0x317c3ad801101fa 0x13cc1fe41b9836a) (w 0x2ad438683290c66 0x1d9c32684c5098e 0x443b581510eba 0x6d43ad80fd0a4a)) (q (w 0xf261248522848f 0xc64119864d16f1 0x15b4581423389ca 0xc045be836d0dae) (w 0x2154615844d0d1e 0xc05584311666 0xa1c022870d0466 0x6e4123889515ce))))) (q (q (q (q (w 0x1d7439487670ede 0x14943b5850109ca 0x4401d876101fa 0x6e60da8c5f0eb6) (w 0x22a457083050ff5 0x6e40aa860902ae 0x5443ae876718be 0x1d8407e85250ed6)) (q (w 0x3f60da875b0076 0x1820dac6af11d5 0x113c4bf80270122 0x1264574836d0cc6) (w 0x2cdc10b89910d32 0x1d9c00d88251696 0x10743b285890eba 0x6e3ad803b0ec2))) (q (q (w 0x6e00d846f00a5 0x9c048839300c1 0x198c227897f074e 0x1a6424c836d15d2) (w 0x2d2c59b82171322 0x107426284c7104a 0xec3b0875d0ece 0x54427287650b12)) (q (w 0x2ecc3b2405381fa 0x97c5a54061866a 0x14c3b280918b12 0xa02029c0fd00c2) (w 0x2ee42b78631046a 0x25b431f876f0c0e 0x1654029876b0676 0xca2030c0fd0eca)))) (q (q (q (w 0x2c9c108870d054e 0x17e417f881d069e 0x172c30385c90c62 0x1d843ae87670c7e) (w 0x127408541b98076 0x2564099870d01ce 0x85413286ef028e 0xd2c574881d041e)) (q (w 0x1d843ae87290ece 0x1c32073c3310076 0x50409f86ef07e2 0xbfc07383570276) (w 0x269c0c78c5281cf 0x39c31885df17ce 0x1d540dc833118be 0x4da073c61b0eca))) (q (q (w 0x17842ea82cd01ae 0xdb420a83a681af 0x27ec10788910217 0x26841c6809901ae) (w 0x263a06bc5df134e 0x1d743b3813b0702 0x50413283548267 0x85e50a83508373)) (q (w 0x9145908a8b0445 0x1c3402b8137068a 0x85c268813f0756 0x207409981b90dde) (w 0x11a41c680990216 0x1d94261875d0ece 0x131c262803b0ec2 0x1d7439480d70c76)))))) (q (q (q (q (q (w 0x18ec262803b0ec2 0x130c3b285df0baa 0x2b40f5886281af 0x20cc1f44133851a) (w 0x7e419681330eb6 0x2914346867701ae 0x11a41c6810b1486 0x17542ef86130c2a)) (q (w 0x1d94261875d0ece 0x18ec31a803b0ec2 0xa842bc875a81af 0x1c34377832907e2) (w 0x2c9c09d84cf0282 0x35c31882ff06a2 0x1d8426180e70c76 0x131c262861b0076))) (q (q (w 0x39e06482a081af 0x1840a884e501ad 0x14c3b5856f01fa 0x196c5bd886e81af) (w 0xeb42188103004e 0xdb420a887d15d2 0xe4c10e80fb1432 0x126c5c083531126)) (q (w 0x40e30484c5098e 0x14c03080d70ede 0xec3b0875d0ece 0x3f43b2815109ca) (w 0x272411a8bb880a7 0x35e2f6846280c3 0x10c41c9802710dd 0x42c02583ad089e)))) (q (q (q (w 0xecc1b685f9082a 0x16544b640fd8936 0x5465d586a10267 0x6e62fa843d08d1) (w 0x5bc217836d1555 0x67443f41eb805e 0x1143ff419d867e 0x97c05a41f990fe)) (q (w 0x1b5c207856909aa 0x1a1c34786590d36 0x23b42fc8adf02de 0x2e042e4860b0c1a) (w 0xc6c065830f09ca 0x2d42e58b18816b 0x1d743b3830f1702 0x14c247803b0ec2))) (q (q (w 0x8ce37b8052816b 0x1b24031808305e1 0xfec2aa84fd030a 0x136c261834d0b66) (w 0x7043b5841d024e 0x1d845b086ef0292 0x14c30d84bd091e 0x2d422f84e30076)) (q (w 0x109c36441c18466 0x12e40c28ae3090a 0x149435f84fb016e 0xec029861b0382) (w 0x45a05bc4e3016a 0x45e25e803707c2 0xbfc08b85f1016d 0x2d8437781490466))))) (q (q (q (q (w 0x14c30d84bd091e 0x11ec29040b78076 0x26cc4cc80fd02a2 0x2714304885d1126) (w 0x1d9c05b876501fb 0x14c24784e50eba 0x2d601d8761016a 0x2de064830d0541)) (q (w 0x162404887550035 0x131426180110eca 0x12dc41e83eb09aa 0x139405a876f095e) (w 0x6e20e8053091e 0x42c2eb85e31499 0x16242d68277040e 0x1d743b387650a7e))) (q (q (w 0x2d426a84c50986 0x1074029848f09ca 0x24601d87610b4e 0x10c402180cb173d) (w 0x42c227897f11d6 0x45e20e836d0bf2 0x1934191857d1889 0x1d6c0db88b9134e)) (q (w 0x18ec291818f10fe 0x17c408b82770b0e 0x24428084e3072e 0x136c261813b0036) (w 0x1ca42d3841d09aa 0x1d8424784e50eba 0x12dc41e83eb0076 0x2d43b78053095e)))) (q (q (q (w 0x60c02c83d88037 0xe4c3ad83670756 0x1fc2bc84fd007a 0x10f4224844b06d6) (w 0x1d743948469085a 0x1dac0be87650ade 0x12bc25b883d0036 0x135426180b50ede)) (q (w 0xec3b08053091e 0x195c02c807e8123 0x13f404f815d0dde 0x20641b580570222) (w 0xfe420283a70756 0x15bc3ae8091071a 0x6c3b584db0276 0x1dbc25784b7107a))) (q (q (w 0x123c26a84c3016a 0x16601d876100a6 0x142c41f80ad1581 0x1374234838d0756) (w 0x5f43b280590bc6 0x12dc41e801b0ed6 0x130c05a876f095e 0x291433b8a430d2a)) (q (w 0x14c24784d50ece 0x1663ae803b0ec2 0x162048c07f01f5 0x2440fc875b0bea) (w 0xfac3ae8767148a 0x1dbc25784b7107a 0x14c24784d5016a 0x1d6a02cc03b0ec2))))))) (q (q (q (q (q (q (w 0xe3428289a710fe 0x1642fc810b085a 0x1354261863b0c6a 0x5f43b28595091e) (w 0x12dc41e801b0ed6 0x2d43b78053095e 0x1b2202cc03b0ec2 0xf404fc515121e)) (q (w 0x130c5228091010e 0xec3b0875d0ece 0x1bbc20a840d07d6 0xe6404f40ad883e) (w 0x1bbc26580870816 0x161c02c840d083e 0x14c25784b7107a 0x141a02cc0b50ede))) (q (q (w 0x18f42e385c91276 0x27e01d8761015a 0x15c4d382e701b5 0xd6c2fc83ad085a) (w 0x3ec04880c5148a 0x1d743b3838d0726 0x12bc25b883d07d6 0x131426184db0276)) (q (w 0xec3b0848f09aa 0x29140208090815b 0x2b408583ab0a1a 0x1d9c02c809f09aa) (w 0x1d941f5848f0eba 0x20f400d876b02fa 0x1dbc02984af096e 0x10601d8761016a)))) (q (q (q (w 0x14c402cc46f13b9 0x1dbc00d876b0082 0x26cc0f5401b816a 0xa8410c8899089e) (w 0x6c38680c90cae 0x123c272875d0ece 0x6e01d876100a6 0x1d6c41985f507d1)) (q (w 0x1c3409f8ae88083 0x309204fc03b0ec2 0x290c056c355135a 0x4fc26083391596) (w 0x1d9c3868041013e 0xec3b0801b0eba 0x444542897a8083 0x21c09b8819110a))) (q (q (w 0x263c37783fb07b6 0x6c080848f16c2 0x10425784b7107a 0xb1c05a876f00a6) (w 0x6c05a876f0082 0x181c48c80d68037 0x443b286310bbe 0x2c0c59882ec8083)) (q (w 0x155c30488a9039a 0x27e34f81b480a7 0x2d62ad826712f9 0x1a740eb807f058d) (w 0x5fc4a38c5f0086 0x1d5432183ad074e 0x1e42c784110e3e 0x6c3b180530ede))))) (q (q (q (q (w 0x1d9c3ae803b0ec2 0x28b423a863c80a7 0x16c412f81e10c1e 0x197a06bc7550b5a) (w 0xa403d8511018a 0x1a2426e8aad09d6 0x17c435786b30a32 0x161c2c4876511d6)) (q (w 0xe9c021838d01ae 0x1d843ae8767075a 0x107400d87630076 0x17dc2a0807900a6) (w 0x6c3b1803b0b4e 0x14e00d8763016a 0x115a05ac0cb053d 0x6c2d380110a76))) (q (q (w 0x260a065c0530eda 0x123c02082ff0af2 0x10601d876105c6 0x135426384c513a1) (w 0x317c44a819f0082 0x1d743b387870eb6 0x13ac2ac855502a6 0x443b284df0b12)) (q (w 0x11bc00d8763083a 0x1db4008853b0196 0xec03c85a700a6 0x298a020c01b0ec6) (w 0x113c1da802b054a 0x15842b182af133e 0x126c449885d1366 0x1e43ae87670ede)))) (q (q (q (w 0xec3b0801b0ec6 0xeb4021864e80a7 0x5b4375810b0d0e 0x32e0158431139e) (w 0x26cc15788b5043a 0x13c206bc99f110e 0x1cac4e7868f1586 0x29fc31841518932)) (q (w 0x232a0b6c6070b8e 0x1b444a9417f843a 0x5b440b869b02a2 0x267c30d848f0932) (w 0x113a0a8c17f05fe 0x35e30d815101ae 0x273c0a8c5c7102d 0x13aa0cfc4f109de))) (q (q (w 0x17242e68817139e 0x12640cf82a5089a 0x186c0bf80d7031a 0xdbc47540d7933e) (w 0x232427586af0b8e 0x6d624c89cf0d3e 0xe442b5807f0da5 0x103c2e383a709d6)) (q (w 0x70624c81b5102e 0x34c3ad810d03bd 0x19d44d380eb11d6 0x2c329867f0d66) (w 0xe3402184c300fe 0x1bac08583ad09aa 0x26cc45a89cf085a 0x1ce40b481c1110e)))))) (q (q (q (q (q (w 0x1d9c05a8983018a 0x6c3b1899f0eba 0x22d2075c03b0ec2 0x221c4d9844f0196) (w 0x5b440b40cb933e 0x186c065848f036a 0xdbc04f4169933e 0x171c24c809f902e)) (q (w 0x267c46484eb151e 0x5a610d8168836b 0xabc4f285c7013d 0x6d40b484ef1466) (w 0x267c06b80eb0652 0x1e4080875d0ece 0x1d84020801b0ec6 0x106029861b0076))) (q (q (w 0x273a029c6470761 0x260c226830f085e 0x111446989ce813f 0x11e44e740eb885e) (w 0x3ac224861d0ba6 0x86c04f82a50546 0x3442d083a6813f 0x86c02589ce81a3)) (q (w 0x103c20a82af133e 0x1d7403c8a8f09b6 0x1d8424e801b0ec6 0x104386813f0076) (w 0x23843b0401b8b4e 0x1dac020870d0076 0x7e45be401b8036 0x7142fb84fe8077)))) (q (q (q (w 0x12e2c48c148083 0xeb41d380270a39 0x9c021886e80f3 0x264a075c3ad074e) (w 0xce42d4416981e2 0x7ae528878a83bf 0x4e611281390e49 0x1e62103c8ef0f15)) (q (w 0xdc40da42199126 0x8ce042899c844b 0x289211ac14717f9 0xed414e82631392) (w 0x50420d83b70d6e 0x7d400d42458c12 0x5ee0bd801a83eb 0xada123c5e70569))) (q (q (w 0x253c5a54263852a 0x91c23242778f86 0x1f12026c0e1009a 0x19c00d424783b6) (w 0x11bc00886ba80cf 0xa5606487248503 0x720f8c1f10035 0x1d7a14ec4b10956)) (q (w 0xdc42f78445031a 0x17bc00d418d8bf6 0xcd413086a2853f 0x20b44a4835106ae) (w 0xad61fb8a1c8547 0x155c53842e3961e 0xac06742ed883a 0x33e3ff81f90057))))) (q (q (q (q (w 0x1b8a178c13f0045 0x5241738a9f189a 0xb0c23143198e7a 0x1cf40a4846f0bda) (w 0x9241cc854c8637 0x1dc03188690fce 0x4843718205010a 0xc6419488e313ee)) (q (w 0x524398873d0636 0x4ac08c431990ee 0x18c2095c0770292 0x11bc173431b92e2) (w 0x47c626882f0652 0x27409780f317a6 0x1dc0a480630106 0x21dc26587e70256))) (q (q (w 0x8cc173409d8e62 0x2a4c034846f0652 0x3ce0a48a9f1816 0x46407980f10dc5) (w 0x524398809d13ee 0x21dc26587e700ee 0x2d7c03b8a8a813b 0xc6437a88bf0466)) (q (w 0x18c0a48877013a 0x27da079c73113ee 0x1b8c03680730466 0x3cc04e873d0632) (w 0x1f9a04ec1490e62 0x3ce04e84b7095e 0x47e2bc81f901f5 0x964130828d0cb1)))) (q (q (q (w 0x3340e988630cd2 0x1c000819700b6 0xb141e18a4e8003 0x17c4101896a800f) (w 0x1c0c781990dca 0x841b2811f0002 0x31b400e80171836 0x64d98339002a)) (q (w 0x11a2003c4b504a5 0x2032094c5f50252 0x5fc0e0412b8a66 0xdc4157875f133e) (w 0xd640ac8165053e 0xd8a0bfc01b0d8e 0x8ce4bb8197802a 0x10343f8812905a1))) (q (q (w 0x17d4247820309aa 0x254437186ed0242 0x62417e85c10046 0x57422c8227030e) (w 0x4ac2b784fd0036 0xd940cb836905ea 0x1b3c11986cd06ce 0x5fc3664129802a)) (q (w 0x4ae09486cb0466 0x10c3718339001d 0x1bac0858497075a 0x26cc5b0809f0dda) (w 0x8c273821b0382 0x6240da87391306 0x56436380d7133e 0x71409486cb06e2)))))))) (q (q (q (q (q (q (q (w 0x8cc36683590256 0xa94226400f8d9e 0x1f7c278892106a2 0x298435b89cf0daa) (w 0x296c1b8899f15d2 0x132c589409f850e 0x4a60a48c0a81af 0x19b2095c06910f5)) (q (w 0x15145e0417f802a 0x7062a3886c836b 0x182113c5451431 0x164403740618472) (w 0x8e60a480de80df 0xb0a129c60915f1 0x151403d429f8292 0x22e045825080f7))) (q (q (w 0x6a128c2e50035 0x9e400d42c38a6e 0x9ee13d801a84f3 0x6a0bac1750035) (w 0x14d400d417382e6 0xc66299801a85cb 0x6a196c5290035 0xb7400d43458a5a)) (q (w 0x9fe13f801a85bb 0x6a13ac2750035 0x78c00d427384e6 0x1b6036801a83c7) (w 0x6a035c06b0035 0x5e400d406580ca 0xb6e16d801a82f3 0x6a0d4c1a90035)))) (q (q (q (w 0x6b400d41ab8356 0x6ce0d9801a835b 0x6a0d8c1b10035 0xb8400d41e783ce) (w 0x6e0f9801a85c3 0x61a0dec1c50379 0x71429f4187838a 0xd8e0e2853a83e7)) (q (w 0x10820e2c1c505cd 0x151405f42e78b4e 0x1062d38040817f 0x32a17dca0505f5) (w 0x130401140cb86e2 0x542fa82c70406 0x1b3c11986cd001e 0x171c2fc82fa8047))) (q (q (w 0x203c3fa89eb0c86 0x32a163c33906e2 0x12ec45981010002 0xca41784001891e) (w 0x44e7863115d2 0x17c43728a330436 0xb1c38f82030baa 0x8c37182250aaa)) (q (w 0xd643638371133e 0xefc1e2800f02b2 0x1b2c36780150772 0x11a000c2330d9a) (w 0x218c47483f3051a 0x20445ce80c30672 0x1b1c0cc81cf04c2 0xc6427e815d02b2))))) (q (q (q (q (w 0x15bc27b86e10dca 0x1b3c1b4819705ea 0x17d421c40238002 0xa442f48615041a) (w 0x116c01186e30bea 0x3c0cb83690002 0x6367801506ce 0x3f2007c4c3020d)) (q (w 0x41ac86c70936 0x1b9436684e50047 0x66444a82f50a4a 0xbd418c85250dca) (w 0x41c5fa81028197 0x40ac83590d8e 0x32e06586e281fb 0x1b1c065800f134d))) (q (q (w 0xd9c1b2815906b2 0x32e366800109ca 0x32c1b381971645 0x269c00786cc8197) (w 0x5641ac86c70812 0x3e1b383650002 0x3c37180fd0045 0x25dc366400f8a02)) (q (w 0x3e2728197001e 0x6f44d384c31279 0x147c28c8587049a 0xd9400083690be2) (w 0x1b92011c0cb06ce 0x13ea007c023001e 0x65c252802382f6 0xe2a07ec00106d2)))) (q (q (q (w 0x255c27d855502ba 0xefc1e280fd0d9a 0x65c06580230002 0x61a007c00f06d2) (w 0x32e27b84fb0452 0x17b423782510c09 0x16545e4863e81fb 0x56602d85fc8207)) (q (w 0x1b32011c3190045 0xb840008233086e 0x65c1b480230d96 0x8cc366849b05ea) (w 0x19c407540238002 0x59c0578315019a 0x176445988b515aa 0x16ac24d8371055e))) (q (q (w 0x1b343638359015f 0x8e01180010466 0x54011800f0d95 0x3c5d686ca8047) (w 0x8cc36680018002 0x9c2007c0150046 0x2b4404640239392 0x135c046c4db07de)) (q (w 0x1ac4f7800e819b 0xb6c167416785b6 0x21409a41978bea 0x1364263872a826b) (w 0xf7c40e41bd89b6 0x127c26384cd0407 0x9d4106421b8c12 0x23c3af422584f6)))))) (q (q (q (q (q (w 0x1dc0b28371055e 0x46c1f580f70042 0x126417f830b139e 0x2eb44cf8735091e) (w 0x11f400782af0ebe 0x1402b806900c6 0x1c8c0a4816506e2 0x11b43e285ef0192)) (q (w 0x1d4c12a87e880d3 0x169c625408f8fda 0x52406d81c5011e 0x1f642aa8bdf0e0a) (w 0x1cd424782ff0fda 0xabc3af8bad1746 0x324391816506e2 0x564447408f8bde))) (q (q (w 0x2f7c38240f791ee 0x1f141b8808f00d2 0xc0b7406988da 0x197432c80d30d0e) (w 0xaac45383010616 0x15e416081a10552 0x3a08dc287057e 0x5e010801d002e)) (q (w 0x3a010c035030d 0x2bfc635403580ce 0x5662fa84351542 0x3f20b7c30b124d) (w 0x2a3455040fd85ca 0x8ce1c1890c8453 0x65c00d82970449 0x27fc127424d85b6)))) (q (q (q (w 0xe0c4bb4255908e 0x9d60bc82ba84e3 0x2432114c4350451 0x6c40b3427b8066) (w 0x7d40e181f082cf 0xb3c3bf801a8387 0x1740e942918592 0xce40ab8806857f)) (q (w 0xb3e03680da858f 0x6e0d883450035 0xb6017802d1035 0x1ac0f38263001d) (w 0xb0c332402f80ce 0xa4614881f085e3 0x2aa2099c33b0265 0x137c4648a3307da))) (q (q (w 0xd140d68b5c85eb 0xd6601c818685f7 0xd962b7845f08c1 0x39e392877501cd) (w 0x3a1b4c2071201 0xed21b7c06700d6 0xfb403e4381982e 0x46c26f8371016a)) (q (w 0x1f62bc828714d6 0x2d6062844700f1 0x33208dc213029d 0x1bca066c30f0936) (w 0x38a079c71101e6 0xdba0a7c06d05b6 0x4ec06e42138e4e 0xe2e04380168707))))) (q (q (q (q (w 0x25fc01480271035 0x179415c4027805a 0xf544e7402989f2 0x1e6c27684830e6e) (w 0x8c41ee84288733 0x8c603a80a709ea 0x6c416d81670521 0x6ee19684e30376)) (q (w 0x28aa071c36f01c5 0xaf40068027083a 0xade14982b68523 0x3e40bd82fb041a) (w 0xaca17dc01509c6 0x7fc55f42938526 0xaf4006849d0982 0x9e405341ff936e))) (q (q (w 0x153203ac14500ea 0x1961ce81b300ca 0x7a0d9c3931215 0x52452e401f818a) (w 0xa9c2238550818b 0xc243068b808567 0x7b61e381ec8613 0x2b542c583d50369)) (q (w 0xc3c1438bad091a 0x2b542bb86268767 0x65426d43b78936 0x3a0cac7f309ae) (w 0x7c2a443b980c6 0xaf4006887f0612 0xf1630d849b045e 0x6521eac05b06b5)))) (q (q (q (w 0x1a8c36883b7069a 0x2adc24d89c50cb2 0xf1411b83b2832b 0x126c4ed85530612) (w 0x9640578194846f 0x186c11782bd001a 0x8dc057c49b13b6 0x276c12c8194845f)) (q (w 0x13410441958936 0x8262368adb0c52 0x33e05d80cf03dd 0x5620f7c8111849) (w 0x5a0acc46d05b6 0x128c04642378956 0x23609f8315090e 0x136a184c46d02fd))) (q (q (w 0x52459040938126 0x10d42368b06862b 0xede4db824a8767 0xf1654088770f8e) (w 0x8041e288770fd5 0x217410d8a80878b 0x1efc3e18267066a 0xc3c066835706a2)) (q (w 0x30d21e2c473078a 0x1c5c03082670eaa 0xedc13b87bd129e 0x136c5408201098e) (w 0x269c3ca4267883a 0xf4285839f0342 0x3ec41d84c30742 0x194426d89b3089e))))))) (q (q (q (q (q (q (w 0x1f5c390849d0192 0x80421d83c10f86 0x92a0d0c47304ce 0x804234838d079e) (w 0x107454084db0986 0xe7e0d085f10876 0xcb42718ad70f29 0x22cc1b587cd0376)) (q (w 0x1c8424e80c9089e 0x6842f8839f0f86 0x6e20d0c005078a 0x15c1b783ab071a) (w 0x80424c824a873f 0xe86540841d09b6 0x253c41283d70495 0x2a0426d82010742))) (q (q (w 0x148a1d0c41d000a 0x210c2f28469080e 0x17c416d81b1032e 0xcb43c64197872e) (w 0x161c31a8ac10a32 0x26440a6842d0bc6 0x2d4522805108d2 0x107424d81bd0932)) (q (w 0x11d426185f10a02 0x1a5c0d2887e80a3 0x209435985910c76 0x1d341eb88eb0086) (w 0x53620e83d3079e 0x52c1ef85570441 0x10b40a686c30c12 0x1443c5828708d2)))) (q (q (q (w 0x136c26184750402 0x17c41cb81971502 0xfac00283a10a02 0x25220a5c41d0202) (w 0x2eac1a8835500c2 0x136c05a80619852 0x268c57483b50d6e 0x6963eb87dd07d6)) (q (w 0x21c4ac8b7f0149 0x103448a806d00ea 0x542618143034a 0x21c28a8000834b) (w 0x524265873d0116 0x123c2068915002a 0x60d284d709b2 0x21540eb83731615))) (q (q (w 0x136c05a88eb1036 0x21c28a83668117 0x22c206891500ca 0x130c234842d087a) (w 0x1ac435b868d076a 0xfac4d18ae90d72 0xe5c2f885010fba 0x69600a81970f2a)) (q (w 0x63c265832d1141 0x1f7404f88950f9a 0x1e540d281a7072e 0x1f744d18001032e) (w 0xfac002814b0f86 0x53455f87168003 0xfac0cb820700a2 0x107426d8a8108ea))))) (q (q (q (q (w 0x11d413383970a02 0x1420e8a8109b6 0x62439040518402 0x1440a5c7c3013f) (w 0x60d080170002 0xf2c54082010495 0x182028c0050002 0x6ec3ca414d8fba)) (q (w 0x110c1b8808b0f9a 0x5343eb88eb0be2 0xed452184db016a 0x1ac434589a3098e) (w 0xf2c3ee8005148a 0x256459587948117 0x1dc053807504ae 0x22c206891500da))) (q (q (w 0x1d600a84c30286 0x9e4191811d0419 0x52405387eb04e6 0x123c24d806d00ee) (w 0x136426b840d122a 0x402887c300ea 0x92c5404051802a 0xf2c100814b000a)) (q (w 0xdba000c0510002 0xd140d8824d13de 0x2ccc2e5802280a3 0xdcc1b8835504ba) (w 0x23ac5d58301114e 0x2d40308c290666 0x136c57489a3076a 0x2914521868b0d62)))) (q (q (q (w 0x131c57480050b4e 0x151c587804e80c3 0x22e03080758a96 0x3ca053c2db01b5) (w 0x1e6437982231252 0xce408f414b92a2 0x2544053814a823f 0xdbc39386f28297)) (q (w 0x33408f814b00da 0x107c20684c30202 0x1404584cd098e 0xd52045c00100ea) (w 0x1adc4fe8bab139a 0x16641c98bb4819b 0x84415385cb0b9e 0x30a41ab800b088e))) (q (q (w 0xed426b80cd0616 0x136420786b70dbe 0x27a4005cae91346 0x42d3808b019b) (w 0x914011408b800a 0x182445283e313ea 0x52e0558b328047 0xc069414d8caa)) (q (w 0x1a1c33c89e3029a 0x19640fd869d16fa 0x85c1a889ad0602 0x2af444a833906aa) (w 0x10c053878b050e 0xf4c1e7874d07ae 0x123c39e836f0d86 0x130c3df80050202)))))) (q (q (q (q (q (w 0xe0a184c5098e 0x53618a838b0149 0x103437c806d04fe 0x21dc00184db16c2) (w 0x142d380230f8e 0xe0a184c70f7e 0x8c3e3822313ed 0x1b40a487bf0b4e)) (q (w 0x103c24786f9002a 0x136426b840d083e 0x4002808b0006 0x8e0a2814c8007) (w 0x29a045c06d04fe 0x62441a414d80da 0x107c26684c7023e 0x1d4000800300c2))) (q (q (w 0x42d38005019a 0x13941cc87bc80c3 0xdec16d839f0036 0x31c03c82070422) (w 0x2b2c12b8bab0182 0xc343d083510666 0x290c26188570b4e 0x131c1da8a450d56)) (q (w 0x310435387bf0f36 0x3ba00dc4db0e2e 0xcd45d580c1042a 0x6c1a88333099a) (w 0x1ad4340830d0f42 0x1e6c3df8a43098e 0x6e38b86a71882 0x2b2c0a380a7040d)))) (q (q (q (w 0x1b426b8717061a 0x6c26c841f0df2 0x6001800100c2 0x8c001c425002d) (w 0x18ca00dc27f1642 0x18617f834d10ea 0x2763cc809d0de5 0x1f4120892d10a9)) (q (w 0xce402286430af2 0xa1c55e82fd112a 0xdbc053407d93d6 0x17d416682990183) (w 0x53437e40c785b6 0x27bc06040cd8362 0x190c1078891019a 0xb6c063833113f6))) (q (q (w 0x27a44f5807d013a 0x123c26784910932 0x22340a080050276 0x2dfc5a740cd802a) (w 0x3cc04e806d010e 0x132c08087990de6 0x3be080879901e6 0x47c0778213014d)) (q (w 0x3344d981410276 0x3360008075111a 0x3be19f82410c85 0x19d4227802d0ca5) (w 0x140fc899b0af2 0x1be2016c01f050e 0x47e09d8141029a 0x1f0c423816f16f9))))) (q (q (q (q (w 0x1f1c03688770036 0xce448186f9008a 0x4ec0a08abd112a 0x3bc4bc82870f7e) (w 0x2c414840ef899e 0x1844180810d0ff2 0x2af444a80450672 0x10640a540b1850e)) (q (w 0x20742c4865b0d0e 0x2c45be86a10cb2 0x1074013816f127e 0x1f1c43b801b0f86) (w 0x11442080cf00da 0x2af444a83390df2 0x1efc080813b0282 0x3bc4d982870f36))) (q (q (w 0x334000811f0f16 0x18f44668642804f 0x31740a68710808b 0x4013813b027e) (w 0x1f4267802c8163 0x409f871d0672 0x1c5a03ec0b1004e 0x4013807d027e)) (q (w 0x9e26589588003 0xed422480b50899 0xf2c1c7805d06be 0xe1c4cf83a7075a) (w 0x315c28a407d86d6 0x25640c380850996 0x2c600a8a3d16f2 0x25640c183870195)))) (q (q (q (w 0x2c405084b70996 0x540ae85c10e06 0x132c11a87028197 0xdac4fd805517be) (w 0x32c27d88e510f2 0x32e00a879510ee 0x13e427b87330161 0x231437e878f0aaa)) (q (w 0x32c20e82e70596 0x17dc326800103e6 0x27ec08989248163 0x4dc09883430f82) (w 0x15426589a70132 0x178c3ca814310ee 0x32e00a85dd17e2 0x44c26583430269))) (q (q (w 0x18ac31680550646 0x1bf43c7855510ee 0x107417382cb118a 0x542fb864d17e2) (w 0x405885dd0196 0x1f2058c5f70c9a 0x1f627c84f70072 0xbbc262849108fd)) (q (w 0x1af41af8611140e 0xeb41b6837308ba 0x137454b85090396 0x20944dc855500fa) (w 0x6cc2c484bf1696 0x1f620e84e5000a 0x152065c4b70189 0x15ec2be8877004e))))))))) (q (q (q (q (q (q (q (q (w 0x10743804027802a 0x2c43ed87eb0b12 0x63202ac88d0002 0xb2c3e480b18c9a) (w 0x223417b40cd8bee 0x1f5c5d187cc819f 0x402a80cf019a 0x1f630d807c80ab)) (q (w 0x26cc446829501f5 0x1f60d9807d0272 0x10bc183836d0405 0xa8422789b30b92) (w 0x304424e83171132 0x1420e807d0e36 0x207203ec5f703e6 0x10bc183836d0206))) (q (q (w 0xa84227883b0b92 0x32418b88991366 0x1f439087d7093a 0x40278055000a) (w 0x304c24e80f480fb 0x3360d98ba30e32 0x33e38d83850f91 0x33c5d180cd0f99)) (q (w 0x13c000805500fa 0x148c124888480ab 0xe5c043807d846a 0x2b6407985870996) (w 0x1bcc0a486f30be2 0x107408080550002 0x163c2238324819b 0x9ac4628ad9022a)))) (q (q (q (w 0x2de40db84e309ca 0x17c424784910932 0x33e00a861b083a 0x161c02d826b08ed) (w 0x131452289910122 0x14044d984d5022e 0x3be20e84e309ca 0x3bc2fb864d019d)) (q (w 0x186c2f8804f000a 0x420e8041019a 0xc92020c05509c6 0x1cac2488499016a) (w 0x2314066c58f01de 0x223420e84e50e02 0x13c00080050082 0x1c0a020c0550be2))) (q (q (w 0x18bc01382ff0416 0x2f2c1a18be7165a 0x33e00a8b79036e 0x3be2ef832b0c59) (w 0x1c0c234802712b2 0x2845b084cb072e 0x17dc32680cf091e 0x33e00080150be2)) (q (w 0x1e54067888d0fd5 0x1caa020c0550082 0xabc05a85c7102e 0x33e0b285ef1106) (w 0x76207ac78d1182 0x5bc35e40fb802a 0x45c26a84c50c76 0x15542c780fb091e))))) (q (q (q (q (w 0x19340c688c515b2 0x186c20e85010bee 0x14027841d01ea 0x3d600080550082) (w 0x22343e88973019d 0x4002841d01ea 0x67a067c041009e 0x13c44cf875f043a)) (q (w 0x5941b882af13ca 0x1406787cd175a 0x1382020c0410002 0x33456c40cf816a) (w 0x336272841d118a 0x10bc08b83070405 0x22644d982a10b92 0x107424e80c9062e))) (q (q (w 0x17c444680cc8193 0x40028055009e 0x3340588718819b 0x17dc064888d0e4a) (w 0x14040278001000a 0x10404f804100aa 0xfcc11f881c8083 0xc0418583ab1566)) (q (w 0x292c5748095054a 0x6bc2e0805f083e 0x1560a082690416 0x132c087891d002d) (w 0xd0c0428959025e 0x21dc0a283230656 0x132c5f44095802a 0x514212808705a2)))) (q (q (q (w 0x2dfc506409f802a 0x132c21280870262 0x1e64379809d01e6 0x13c446805512a2) (w 0x10400080050202 0x133c151872a8163 0x33c39540c9898e 0x126424885931122)) (q (w 0x172c1598bb8819b 0x190c31e80450692 0x2c4f584d3019a 0xa8c1da40cd8192) (w 0x33e262841509a2 0xdc0ad80210635 0x8631881210bba 0x3d61d383d50755))) (q (q (w 0xe4c234835b1469 0x131406780f5071a 0x40e4d9801f0986 0x1ae4500819b0121) (w 0x24433f410d8d6e 0x11fc1a580e90336 0x434217860f1082 0x2c4f584d5082a)) (q (w 0x33400f89b30206 0x21dc065801681d3 0x1bf4065c09f012a 0x181c60f41038fb6) (w 0x13842cc86fb103a 0x1adc05a86df0bde 0x1264248848f0e56 0xdc584410d802a)))))) (q (q (q (q (q (w 0x138c29286e1144e 0x2ab201bc0150aea 0x1bec0b2837102a2 0x4341f58017006e) (w 0x32400589eb09a6 0x3a40818951091e 0x2c42d381010bea 0x15438388770082)) (q (w 0x22340008005009e 0x5f401b8016821b 0x594157410f8e9e 0x43408786fb0227) (w 0x40c4a8870710ee 0x169c08085f501d2 0x13c002888d00aa 0x15602080b10002))) (q (q (w 0x15bc01b85c30dc1 0x35405c403784de 0x8f42e58c0306b6 0x166462888eb103a) (w 0x1abc07684e1008a 0x19f405a86df1402 0x1cac35b869f0d0a 0x134c4f584990922)) (q (w 0x2e602780c90016 0x195406a80ed184d 0x110c02d865d0d06 0xeac350869d06e6) (w 0x1141fa8597074e 0x30c2022c04f09c2 0x172c19d834900fe 0xe9c40b835d0722)))) (q (q (q (w 0x2e40228447016a 0x32400589eb09a6 0x11602784910932 0xd9c0e8815d0255) (w 0xd6c1d1803d0092 0x6e4216844906d6 0x33c07a838d08d2 0x542fa84c3098a)) (q (w 0xde3a78036807b 0x64c0ea815f13f9 0x28040488c0300b6 0x1264f586b70d72) (w 0xd2c1d2815f03a9 0x183c420899f0a06 0x2c26a84150092 0x11400f89b3007a))) (q (q (w 0x400280e900aa 0x40402085a7009e 0x24e201ec0b10bea 0x1262898593071e) (w 0x27c04a80c5002d 0x13c066804480ab 0x169c0008005093a 0x33c03c40458082)) (q (w 0x83c1e58503076a 0x11240c383870b92 0xdac01c899f089e 0x3a438d86e104de) (w 0x1c4438c856f0bea 0x140c4888d01ce 0x44c00f85a7009e 0x114020803d1366))))) (q (q (q (q (w 0x134c1d5401f8002 0x71c4a4835506ba 0x32417e85810392 0x8045fa8339112a) (w 0x8aa01ec499000a 0x72400581c109a6 0x32417e80cd0c86 0x2fd403a8339112a)) (q (w 0x4002803d0b4e 0x2e24c8491003e 0x7c00583390059 0x1f1c2498af28017) (w 0x15541eb858f01f6 0xb2c4628ad90f7a 0x17dc3e1864d083a 0x1be200fc48f0f7e))) (q (q (w 0xc6c1b58bdf0196 0x5743dd88030f8e 0xaac09182ff061e 0x169c00580010552) (w 0x27cc3a68092805b 0x1be40a0805f083e 0x1efc080861b0196 0xc3c4298488807b)) (q (w 0x1a8c36b803d0f8e 0x2c3df80050676 0x10600084e10b4e 0xd44187803d0f8d) (w 0xa2402088e7099e 0x7c247802d0b96 0xb600080050016 0x32c31c8a4b0df1)))) (q (q (q (w 0x2c0008005007a 0x6bc02a86f8807b 0x2c0008877007a 0x162c43281b4807b) (w 0xf0c07b81b48083 0xa2c577818f02d6 0xcc419a8041050a 0x10630488f5061e)) (q (w 0x94c02086a90fdd 0xf43e3830f093e 0x1400f85a7005a 0x123c00587bf0002) (w 0x164412d8b4a803f 0x2c00f878a805b 0x20742c785ac803f 0x834318820f0aaa))) (q (q (w 0x178414b81a90646 0xcd419882cd0592 0x7da01ec0150676 0x12642488c6f0d6e) (w 0xd3c2c889488083 0x31bc39583810c86 0x11626784990922 0x4437e846f029d)) (q (w 0x4ec0a084cf108e 0x1415e804f0082 0x1264248848f007a 0x107415e804f0bea) (w 0x2de41f3403d800a 0x50c06383430646 0x54247803d0c9a 0xdbc5f6403d85b6))))))) (q (q (q (q (q (q (w 0x1fa423782810286 0xcf4321403d807a 0x38a02ac23b06a2 0x50c23782510502) (w 0xa041b780e480bf 0x133c4bc804480f3 0x1e5a020c041008b 0x34020807f80be)) (q (w 0x10419c807e8083 0x1fa201ec03d0402 0x15201ec03d00be 0x10624c84910496) (w 0x156128806d01c9 0x162020c3390081 0x165c32140598586 0x6f203fc339098e))) (q (q (w 0x8ec4a4881d081e 0xd52048c8550616 0x6c049c70504ba 0x50c06980a906de) (w 0xb0419c819d10ee 0x1cac33e8339050e 0x1ecc3f0809100fe 0x124424c803d00b2)) (q (w 0x2b2415282fc80ff 0x21dc00d407f80fe 0x4ec0a0870500da 0xf402c807f0037) (w 0x1fe01e80590f2e 0x2461988143018d 0x24e04880cb0125 0xd42028c01500a1)))) (q (q (q (w 0x190a04ac7e11292 0x25204fc4c70b26 0x1f6404f872b0126 0x1f8403f809100a2) (w 0xb6c01e80590f66 0xf402c801b00fe 0x107c0458704807b 0x1c43e24051881a)) (q (w 0x1b040fb407f807a 0x16403f408b8952 0x22c2628bce8123 0x22e20e87bf14de) (w 0x50437c846f00a9 0x40430d808a80ab 0x444a787c306f2 0xf403f80550122))) (q (q (w 0x2b6c3e2403d80e2 0x123c391849d00ab 0x22c4630407f807a 0x290c5d582548117) (w 0xa040a9836f0116 0x11bc07e82510e32 0x1c6c38e87130932 0x16424e87210022)) (q (w 0x91c565820680b3 0x1fc02c8717061a 0x123c03f8a47007a 0x16626487c4807b) (w 0x1fe01e87ed0936 0x1802045c48f148d 0x1e2c3dd82dd05ca 0x17b458b82ed0c96))))) (q (q (q (q (w 0x22c24d87c306f2 0x1e2048c03d00fe 0x24409c83e508de 0x1e601e807f0116) (w 0x22e161825112e9 0xf4045805f0271 0x1d2a01ec07900fe 0x6fc0f540798996)) (q (w 0x291c1bc824700ff 0x123c30d849b00aa 0x6fc3cb4055807a 0x11f402b808e8117) (w 0x584007408f82ca 0x7140788091812e 0x15ec03b84710232 0xf22049c0150292))) (q (q (w 0x1cf443483970b3e 0x21404989a90f3a 0x17c443b89f7040a 0x1f3c042c01509c6) (w 0x111c5ef8705011e 0x1c8c02a87ed091e 0x1fa401e8059093a 0x24e54087e8811f)) (q (w 0x2563d987e10191 0x24c0a080850e09 0x23c2f787cf012a 0x1543f6803d091e) (w 0x1f6402c849d0e46 0x1c1406581c4810b 0x50c0348bdf01be 0xe41958186811f)))) (q (q (q (w 0x9bc2b786e10042 0x1fb40a1808f0f9e 0xf424784470882 0x16424e872300aa) (w 0x5741b588dc8043 0x1f3c137856f0dc2 0x1543f6803d0bde 0x1f64042802100b2)) (q (w 0x84165803c8043 0x32452540858fd2 0x1ecc3f080cb0e0a 0xf402c849d0e46) (w 0x22c02a87ed010a 0xeba010c03d0042 0x11bc14086fd0292 0x1c6c2f6844717be))) (q (q (w 0x16600a8011093a 0x112042c46f17dd 0x2143c780410672 0x127438d80590286) (w 0xf42478a4706f2 0x443eb87a30fa6 0xd6427b40418042 0x15bc53a85dd163a)) (q (w 0x1642f787c917c2 0x127438d8a9d03fa 0x1043238a4706f2 0x15401e848f0fb6) (w 0x10600a80210022 0x6fc022c1db0f15 0x1c452387c680b3 0x1e3202cc059091e)))))) (q (q (q (q (q (w 0x1e4008836315e2 0xbe424581bf1356 0x123c2f68aa1071a 0x1e43e6408b88d6) (w 0xbe41b5808b0e76 0x1c5a045c48f0916 0x16404587c31866 0x1040108055007a)) (q (w 0x5241bf80dc80b3 0x11bc1408bdf0e0e 0x23e0a180848117 0xb2c04781bf0f29) (w 0x24c16587208127 0x8401e8059093a 0x6fc43040598082 0x122c03c82f88127))) (q (q (w 0x2f8a03cc7c70fa2 0x191c4ee8603037e 0x1e603c846f0b4e 0x25617c836b0e75) (w 0x24e2378a170126 0x1e404980950f8d 0x8402a803d091e 0x27203cc0590082)) (q (w 0x14c40df88c117be 0x123c32389dd0c06 0x1e9c03f409388de 0x22a03fc0930882) (w 0x1fe049807f12e6 0x11bc30181bf040d 0x110403f81390c8e 0x84020805900f2)))) (q (q (q (w 0x1e2a010c03d00aa 0xce412a403d837e 0x1560a180de8083 0x26c202cc2db01bd) (w 0x126c3e1407984e6 0x101c234407f8fd6 0x22e2f883970a32 0x24e25984ad002d)) (q (w 0x1884217836d044d 0x83204ac44b089e 0x541914097802a 0x2c600a8320813f) (w 0x15fa05ac015077d 0x544ac40b9802a 0x33600a89f68193 0x62a009c0150025))) (q (q (w 0x5414f40d5802a 0x5600a822481c7 0x2bfc33380a304d9 0x4c00740a3886a) (w 0x39602087968027 0x4a073c46d0779 0x10d423689e10466 0x3a656687228027)) (q (w 0x3b621a829d1589 0x3b43f688570e45 0x17d421a846d15fe 0x3b607487970812) (w 0x3b401080b70f89 0x100407340ed8e46 0x2f40098aa10cce 0x8405b87c508da))))) (q (q (q (q (w 0x1e5c07685f10e46 0x26440c401381d2 0x26621e80f108d2 0x1cc1fc854d0f69) (w 0x2dfc078897b014a 0x21c11a8131110a 0x2e2052c1430996 0x1dc03c809f023a)) (q (w 0x1b40528a2f0f3a 0x1fb40c7870510ee 0xce444688950f62 0x1f1400981430f2e) (w 0x264060407788da 0xd042fa80b91352 0x4c0a180c70686 0x29650787ec8133))) (q (q (w 0x1fa401080770132 0x1dc02c80e480ef 0x1f643f480130286 0x1fa43ec82cb0c9a) (w 0x29f421e80e280b3 0x21dc02884da80ef 0x29400980210036 0x32c3cb401b8042)) (q (w 0x2d843828013037e 0x8400d80a50042 0x22343f640518fb2 0x14602880588133) (w 0x1e404f898d012d 0x9e40ba823080b3 0x1cc03c8059013e 0x2843cf879c80b3)))) (q (q (q (w 0x1ed421e80f10536 0x1ec4382806500b2 0x17c405387970672 0x1ec202cc8770fd2) (w 0x59c38287970672 0x196028806700da 0x4c0a1805900a1 0x1f1404c87e900ca)) (q (w 0x19406e405988da 0x1fa400980590286 0x31bc40e401b8036 0x113c180842f06da) (w 0x15e427082a10896 0x1ecc010833917ea 0x11b43e287e90fc2 0x11a407780c880b3))) (q (q (w 0x3ec05083970996 0x1934013c5f1004e 0x1c1400980590f2e 0x14403487cf16c2) (w 0x16601080a50042 0x840948ba502fd 0x4c02887e9083a 0x19430c870480cb)) (q (w 0x6c02c80210fd2 0x2b6c57f89c680b3 0x1962f88667086a 0xdc13783270f2d) (w 0x50c02c80510f9e 0xde00980710f8a 0x6e00d80210225 0x4c03887c5006e)))))))) (q (q (q (q (q (w 0x1962368064806f 0x4c03284a50f89 0x1f3c02885250fda 0xdc03287c50036) (w 0x4e02c80510026 0x6e2a58b11009d 0x2d201bc7550345 0x11bc070405181ae)) (q (w 0x4c140836f04a2 0x20c44c4871a80b3 0x19621a846f0022 0xce403281e90fb5) (w 0x1e3a032c1bf0022 0x192a034c0110596 0x2bc41cd83630146 0x17b4032806900db))) (q (q (w 0x1bf2032c01108de 0x1ec438d895100ee 0x443de8339016e 0x1940df846f0bda) (w 0x1e3c047871a80cb 0x52404240698022 0x2f0c165806880e7 0x4c02c841d00ca)) (q (w 0x6fc3eb40658042 0x254404240698022 0x76a03cc0b716c2 0x1a43ca807900da) (w 0x19423785ed0022 0x16602c80130042 0x1e6438380730e49 0x944161860480cb)))) (q (q (q (w 0x72034c46f0bda 0x10d41148aff160e 0x3fc23785ed0022 0x1f2408987bc803b) (w 0x1da036c33916da 0x2dc60686f312a2 0x1e2c5f185ef16c2 0x11bc2f6801100da)) (q (w 0x7403485a70a62 0x2db41d487da80db 0x283c3cc40738672 0x4403689dd00e6) (w 0x192036c06908de 0xaf450780b716c2 0x1b416f8a8703b6 0x16423785ed003a))) (q (q (w 0x1c5a009c0210026 0x1f0a010c0130016 0x1ef202cc0130016 0x1f1a032c0130016) (w 0x1662036c0130016 0x1ada039c6db148a 0x31043538a43189e 0x2bea042c13f00f3)) (q (w 0xd42047c30b05d2 0x4fc18680851756 0x7e424a802a8133 0x2c5408280bb10e6) (w 0x8da04fc30f0672 0x26142d940a38962 0xec44a40a583c2 0x132c5fe403b8672))))) (q (q (q (q (w 0x2d658d800e814f 0x2104037821b1125 0x38205bc96d0fde 0x4f205cc2db02ce) (w 0x292c05dc6f3028e 0x278405c84630986 0x17dc2f8846d086a 0xac15440b98026)) (q (w 0x10d43dc402b854e 0x2e5432140c188da 0xac180803b047a 0x23c43181f900ea) (w 0x110428087ff159a 0x405c8339050e 0x140ef878e8077 0x50c09e86f2811f))) (q (q (w 0x2342898711048a 0x17dc304809f011e 0xec03a800508da 0x176c0b4408f8026) (w 0x50c06e8a7d06de 0x2b3421a846d0e4a 0x2d844a8409f8076 0x11b422980dd091e)) (q (w 0x266c054836f086a 0x1c6c53588a70cba 0x7e4015809f00e2 0xa1c19c8acd162a) (w 0x23c01d80750882 0x17dc13280ba8057 0x4fc1ab80990026 0x1e640388711187e)))) (w 0x1403a808f0056 0x15c00108da 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14227513384),(1,1085487370991141009),(2,67),(3,1139532215585316948),(4,981901280825409620),(5,116556353413173),(6,1491011),(7,9798992004),(8,2040039),(9,983093),(10,132503634845736),(11,14631420108),(12,16912449588),(13,7584178279),(14,2040021),(15,7822126618921042100277),(16,116558701961244),(17,72845824349043035194138760),(18,1153058410315055156),(19,633901773527682938844522717329),(20,8707908163811157508148),(21,12214247464),(22,7583686697),(23,1049439877441421352),(24,2150158270771006118243476835762205),(26,80273543823400),(27,272378847796684326289291935783),(29,15502581800),(30,7822239199015517724713),(32,118754839945271),(34,136903425425462),(35,2271904730337120615005309613998121),(36,843855),(37,62129319690278),(38,9076770965151053570100),(39,876598),(40,118761148530820),(41,139104932995124),(42,14497022109),(44,131955623329845),(47,16711393320),(48,77380587498691610012000289),(50,126458065109045),(51,9195020328),(52,16712081448),(53,9195003944),(54,138552693194805),(55,37783101327077308130410554),(56,16980287645),(57,980485387484067534061703888962),(58,107),(59,9076834030937389113489),(60,1824016127630770205),(61,32946955209650384962371588),(62,334877398268874283739493194260200178196622),(63,1135039061720694877),(64,309517050082190010890668589097),(66,222658218704925),(68,2211045117894790725774589156491284),(69,1044962122311286991),(70,8389148701),(72,101165607043217),(73,121510330744989),(74,20771662165439751357913012604575776788),(75,12483674284),(76,477417847942119453),(77,1026907036435193956),(78,8117387133884368863248),(80,1139542661952815261),(81,139103053717710),(82,67792919959789739183063204105399173166),(83,113812205469841),(86,122105418770077888763133981),(87,37783064316465881035448361),(88,139100905914420),(90,9076797998844989292676),(91,37783101304535668614447148),(94,14899912887),(95,20771662158012111048373215666358403116),(96,15503966421),(97,60480052191273),(98,990904630581108881),(101,1139543209158090897),(102,1139531663682019473),(103,32040039465996133144633385),(104,8389255236),(106,132503634845841),(117,2951785325157370994706),(121,9334980342879453675536),(124,1085494519158644788),(126,16711983144),(131,37783064411066215040720962),(132,1153060607593439420),(133,5704884294),(141,62127776178221),(147,68727060807765),(148,118757793079429),(150,563012081197359145),(153,8389451823),(156,138552693456989),(170,68727060734029),(171,68727060529207),(172,1035945025035755560),(176,101165607035013),(182,9335043396577402855492),(184,32038821863774984626946052),(185,95118829191208),(187,8255086669),(188,90718635196456),(189,125905154768936),(192,125905692565556),(194,125905155432500),(202,37783064411066214436446249),(213,96218475716648),(214,127005338427432),(215,4161085457),(223,56628540252201),(224,277332120254960645426268094510),(225,574473698252265853157117050920),(226,1116994424627699753),(230,8389492795),(238,7584071772),(241,97317853143080),(242,16711614624),(243,128104178720808),(245,1135023666544484406),(246,414377898183827461),(247,122105418954725473485463581),(248,8560118003803140194344),(250,8560118009300698333224),(255,34156065519227600009166877),(259,954863187030417462),(260,9482765999846660177972),(267,4161118240),(268,1135007168904003638),(271,9445872477611964604468),(273,8892267488468502978696),(275,277331515718263861816842534956),(278,7583948841),(279,4612190468318588969001),(284,118759605117073),(285,3959857172),(289,1819512527131058208),(290,563008232772616209),(295,62129319755838),(296,16711622696),(305,101166076813364),(311,1139543212379906212),(312,15369674885),(314,846777893941313576),(315,1080990368633880624),(317,118761551110277),(318,14295695520),(320,2039955),(321,103365100068916),(329,846779546632224820),(333,135255434084559),(344,103916265316404),(346,33854018585813373099032620),(347,102816686571572),(348,103366039732276),(349,103366442385460),(351,26391030841349),(355,4612163456067411869751),(357,7584145449),(359,101165808361512),(361,999896435129557134),(362,16107003945),(363,1499188),(364,262474118076966323544475885574),(365,12416639016),(368,12415565864),(369,302091223272145661583155380268),(373,33539064520726),(376,9335174032860353331240),(377,16711622708),(378,2515296120555173560501327949758530),(381,74357830277400642600730664),(388,127008492920964),(392,24741763350557),(396,132506789388328),(398,307041168527758110209454997532),(399,102815344336948),(404,139100905775156),(406,128108608659496),(407,1049457474729033893),(411,14905446623357140467741),(419,62126568210473),(425,309518863655454434163341967426),(432,626472923960237079812343988278),(433,1080992019110461481),(434,76473450493252543580897332),(436,954863187030581302),(442,62129185300485),(443,972857792854523958),(446,1031444175731146949),(448,279806488733480985624857493553),(449,14496628769),(452,125358017388676),(458,120411020501149),(472,17181909044),(473,1745101),(476,80274080735364),(477,14496702597),(483,26391030702085),(486,11953940565910712549380),(488,954842291477340201),(499,633901773527669423098173849757),(500,135252279746612),(509,10537295924),(510,9445872497403912028212),(511,2619671861042086060036),(513,999917871444713513),(521,569515288707855945981661855796),(523,68727664525357),(533,1153060607525888052),(537,108862792409223),(539,6788964824610048221236),(543,135802035404852),(552,1139511871801630772),(554,1139511871331786804),(555,16712007732),(560,596759038729724023150413791284),(563,8389255176),(595,262470492037476332793326018589),(608,6308929565),(624,29140078370836),(628,62129185300488),(647,118754168463401),(649,8188125263),(651,15905824860),(679,37782400256209871622914109),(704,279256165937225769),(706,633901471333153050184327233708),(725,68726255427661),(736,2751758353),(809,1769950938648330244),(810,1787965337157812228),(814,3318039),(819,16510574808),(829,1153060608666992819),(848,1819512527466643500),(849,1842030525603495980),(851,6107168797),(854,3318085),(859,14942340130748496445506),(862,307042076661112988414421516332),(866,596753900130786247992189001863),(885,55531042119757),(891,14832083004),(900,68725181653069),(915,12282208403),(935,9335137995816192155860),(964,2150098844208105591415721020260358),(984,7583809553),(1015,8389378110),(1018,6308913214),(1020,67077793439806),(1027,37783064411067312673112124),(1046,3154452512),(1056,745534),(1068,62126568054816),(1070,8389361724),(1071,136901613240372),(1073,3691397158),(1083,16980336797),(1086,563017029335531597),(1090,999899184512630926),(1097,8389492828),(1098,3691421734),(1105,118759605018760),(1107,1819512527668027438),(1113,55531511914516),(1114,55531511914578),(1120,1026920776303419446),(1122,62129655382057),(1130,20771337597365468786936038550950920238),(1131,55531042111558),(1140,51681207705638),(1141,1468229558985146436),(1144,118761551708253),(1149,1035949974583124102),(1153,8389378103),(1167,135254427353235),(1168,110016824881920224040419396),(1189,1139540462795194525),(1190,68727060545581),(1191,1080990368634101844),(1192,10804756496),(1197,122060287508615),(1201,1139540462862303355),(1206,8389509182),(1207,1135007172124975158),(1211,1745092),(1213,7047444454062500708488),(1219,1139540462862303411),(1224,2515298598550835422096582739853378),(1228,68727664771117),(1229,1252034784960856082),(1231,6107603012),(1238,3691388975),(1241,753743),(1243,62128111853600),(1247,8389484636),(1250,8389361723),(1253,135254830178520),(1264,127008090243207),(1272,12684083232),(1274,8389091360),(1281,8187928638),(1289,132506654990481),(1295,12064648055249806393410),(1297,3691323409),(1304,1139540462862303419),(1307,1026939476592181380),(1309,515044718053547153251739172996),(1312,8389607453),(1313,1824016129577287746),(1317,770065),(1319,1918587497101152796676),(1324,9334975842585475784844),(1328,5302157344),(1342,1108011966667571360),(1345,972878685320388741),(1354,118759605018759),(1357,1085497268072390820),(1373,118759604944929),(1375,2292174755704676234238832385720349),(1381,4026982429),(1382,3691421725),(1389,1802453),(1396,5704884256),(1397,118760477753477),(1405,4026982448),(1407,135254427451599),(1411,118761551708365),(1415,8188182583),(1427,4161241117),(1445,7584202800),(1456,753681),(1458,1026906483659022416),(1467,7382458423),(1486,56629546901545),(1493,222108462866476),(1496,118757793079431),(1518,1076487318427582624),(1519,4563738641),(1530,30240126918697),(1537,26391030841351),(1540,9187509973085166420009),(1554,1819512527667970077),(1568,5167644701),(1573,9335169525961855828156),(1581,4026925103),(1582,10470162465),(1591,7583948862)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2639507 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x37c0ac81250179 0xb6c01d800108da 0x6fc38d40018056 0x1e2a015c0010e22) (w 0x2b343c5403b87a2 0x2c01e408f8e2e 0xf6009800100ca 0x26204fc14304f9)) (q (w 0xac04cc13f0622 0x7140028075013e 0xf400980010bee 0x292c03c89508057) (w 0x37c261813b0486 0x403a80050182 0x4c00085f7038a 0x8e4047402b8056))) (q (q (w 0x714015800b0076 0xae00980010bee 0x2a4007839d0865 0x1604453865d1336) (w 0x2fd419c8161031e 0xec0478287112a 0x2c01e878b0f7e 0x17dc0e2802b08da)) (q (w 0x5a015c0130002 0x10d457f8667160e 0xdda01ec02b0bea 0x1be40948bb10e4e) (w 0x2c15e801f16c2 0x1404c40798026 0x1e4010408f8002 0xaf4027803d011e)))) (q (q (q (w 0x96462d403d8056 0x33c26b40798002 0x44d9800509b6 0x1eec35180a48133) (w 0x16413b8027005a 0x1b442080cb0c9a 0x17dc187834d0692 0x2d8437c89b3000a)) (q (w 0x23c010801f0132 0x8ec01582bd009e 0xf4236800b09c2 0x19204fc0130002) (w 0xf343268393004e 0x1b435687bb0196 0x1a840b2816300b6 0x1e4156878910ba))) (q (q (w 0x17dc11d84e1013e 0x7c5b086f9000a 0xaf4027808f0042 0x11b400580010056) (w 0xb62013c013007a 0x16c02c802d0596 0x1b40e781d50196 0xc2c180834d054a)) (q (w 0xaf40278001061e 0xd1c31d8b4a80b7 0x32c02c81dd04d6 0x9c02d885d00da) (w 0x7c5b086f90132 0x13c005808f0042 0xf4236802b057a 0xdf2000c0130002))))) (q (q (q (q (w 0x143c38d400b872a 0x309425340138e22 0x1d43538085003f 0x4fc26d8415105a) (w 0x1c423680050026 0x2b6c05183eb091e 0x2bfa009c0010032 0x11b40bd82e1087e)) (q (w 0x3a010c001086a 0x17c44f08397123e 0x9c0098020804f 0x9c400c8adb0146) (w 0xb5c000846d086a 0x402940138002 0x1c84165871a804f 0xbcc2f682088057))) (q (q (w 0x194a01ec0010762 0x11c33a8261057e 0xe4c14680b301a6 0x2e742ca8863058a) (w 0x1406185930332 0x17c414d404f8672 0x5c24089ca80a7 0x842368adb087e)) (q (w 0xecc000817b05c2 0x256c141800e8043 0x6bc26182ff12a2 0x11b447887ef10ba) (w 0x43048a41086a 0x16ec06088fa80b3 0x15544a8832f12b6 0x6bc02c84c30b0e)))) (q (q (q (w 0x29043f7896d1126 0x11b447882710c12 0x16619c8013086a 0xc24201806f0fad) (w 0x217426184c5060a 0x343f7896d1126 0x23c41388339057a 0x164009843508da)) (q (w 0x4c30d86490042 0x27d417189028043 0x1bda02cc609105a 0x16e30d845312de) (w 0x16c00583fb00a1 0x4c4bb827108da 0xb5a005c001086a 0x8400580658002))) (q (q (w 0x8600084568017 0x96000864b0049 0x92036c5310041 0x1b42f680130c36) (w 0x2e005846f0016 0x114c1fd80510125 0xa2009c001086a 0x417040258002)) (q (w 0x7d415b801480a3 0x418c817b00ce 0x3c03581c2802b 0x10fc17d801500db) (w 0x418c817b04c6 0xa4c04b401580a2 0x7c410f81ab0162 0x19e000806703ea)))))) (q (q (q (q (q (w 0x9d40f881ad0161 0x19c007806d00d6 0xe02033c00104c6 0xd4426284a10606) (w 0x190c63784db1696 0x253c20e8339027e 0x1efc3e1878b0e2e 0x4fc0ff406b801a)) (q (w 0x2140f7835480db 0x1f5c390813f1596 0x5dc4c840798672 0x107463785890ff2) (w 0x23c036871a811f 0x1b619c884100f2 0x1a9c620841d1321 0x1e544d98589027e))) (q (q (w 0x1b4103878f0e22 0x2c272806b00ea 0x1144033832d001a 0x1934028817b0032) (w 0x1fa033c001002a 0x186c42e81eb02ae 0x2c15d82ff00d7 0x1440bd80670002)) (q (w 0x1ef200ac001002a 0x11a033c7bf009e 0x30c09989990a26 0x126c4e289bf0c12) (w 0x2c2d3801900ce 0xffc0b840478002 0xc4c1a9808900db 0x240c44989b303da)))) (q (q (q (w 0x26fc02382c70672 0x1394033849b015e 0x2c00c808d0b4e 0x133c28b40478002) (w 0x105c2c3805908c2 0x182419c8903161e 0x428085a70016 0x400c800d008e)) (q (w 0xdb421880ea808f 0x254113870910fa 0x18240838313098a 0x1e4410c885d1366) (w 0x234023878b03d6 0x169c006800b09ca 0x19e00a80010032 0x161c1588963161d))) (q (q (w 0x1e63a7836504de 0x104a027c075009d 0x19ec03b85b701b2 0xa415c80d50bb6) (w 0x51c2b78329063e 0x21419b40298002 0xc1114077827e 0xca40a380cd018a)) (q (w 0x132c16940038002 0xc25b80170d8a 0x614007808300c6 0xca44a583fb0052) (w 0x13c37e80770e36 0x288c03a856f0b4e 0x2c2b780790002 0x28c404b40038002))))) (q (q (q (q (w 0x3e42ce82b10053 0x2c3a7836504de 0x1bca03cc0010ade 0x16dc06c8b610046) (w 0x9453e85b9091e 0x176c2f3867b130e 0xca44a581430572 0x8e00080790ade)) (q (w 0x3104353882d003d 0x28ea00fc13f010a 0x12dc21284cb05a6 0x274079808300c6) (w 0x6142e0800f0de6 0xfec011815d0302 0x1e3c024801f0e22 0x3403c80030f22))) (q (q (w 0x5403380010c36 0x8e2d3804e8007 0x8c3e980770e35 0x42b78a9b08a2) (w 0x961fd80908047 0x288c03b86fd0e36 0x18e000804f0fa6 0xd942ce80b10051)) (q (w 0x8c0c080630e9e 0x169c00680470ade 0x1bca011c0010016 0x2345b08711004a) (w 0x4006801903d6 0x1c44024801e804b 0x3454d84510f1e 0xa6000856f0f22)))) (q (q (q (w 0x11e00084550121 0x1c4410389b3003d 0x5742e086f3008e 0x8c3c880250052) (w 0x54001800d0016 0x25b44e2806e8007 0x252011c49b1126 0x6540f6835300da)) (q (w 0xc1405b87c300fe 0x240c0358a03082e 0xb5427283390c12 0x2c0068019011a) (w 0x177c02940298002 0x1842aa862d0142 0x1c5c13b835505fe 0x1dc1358347118a))) (q (q (w 0xb5419c87c3083a 0x22c00b40498016 0xff4062810909e6 0x138c21583291896) (w 0x2f7403e40638002 0x28404384cb072e 0x1f5c27185f100c6 0xa4326804f0e06)) (q (w 0xc511810112a2 0xffc0444063802a 0x123c08582eb03da 0x46c03086bd063a) (w 0x186c20e802d118a 0xd54016c00104d6 0x186135834718de 0xb54272810100c6))))))) (q (q (q (q (q (q (w 0xa402483391082 0x3400a80030c9a 0x1dc030872080c7 0x1934272804900c6) (w 0x210416a800d0052 0xa600180150672 0x177c26581850169 0x18b405082b90baa)) (q (w 0xca41fd8c4b0cf6 0x131405f40498002 0x4b44e284db0692 0x1824035812702aa) (w 0x1c44024801903d6 0x23142c78555003e 0x1e54135841d1696 0x1934014878b0f22))) (q (q (w 0x54006800b09ca 0x2afa001c0010006 0x1dc0154015936e 0xce40d787030472) (w 0x9c3ee82f308de 0x3f400c8011001a 0xd82013c0010006 0x2c00c802710be)) (q (w 0x115a005c0010006 0x9e00080030a62 0x186c013864b0761 0x2e00080030016) (w 0x3f2013c0010575 0xc005833910b2 0x11bc02a802a8053 0xc00882f301fa)))) (q (q (q (w 0x409f800b0b4e 0x302407e40298052 0xe014800b0006 0xca2005c0010571) (w 0x41f440298002 0x12600083fa8057 0xec202ac0010639 0x421b40618002)) (q (w 0x19e0008a4e80c7 0x1152035c00108a1 0x400c406d8002 0x1be00082f28033) (w 0x13203cc00101d5 0x40bc404d8002 0x20e000817280fb 0x9d2017c001005d))) (q (q (w 0x4a41dc40018002 0xc4c15a408b81ba 0x201c3f7896d060a 0x93c01b804a811f) (w 0x19400140378b12 0x9ec4a880dc8007 0xecc2368389035e 0x1824520805112ee)) (q (w 0x12e00183390032 0x176c62e89f10015 0xe2457f80390776 0xecc23680710146) (w 0xce421a8adb12ee 0x2b4593400b8006 0x2c0254039810a 0x11b45758a368017))))) (q (q (q (q (w 0x12e001843512ee 0xfac00f400b8016 0x3403880a30e22 0x12c0288adb0f22) (w 0x4c13d80dc803f 0x7c00c805b0286 0x2e21a800b08da 0x21dc00380c50011)) (q (w 0x195403940078052 0x224c02e828f0ac2 0x133c0e98c0310c6 0x280c02c8259047a) (w 0x240c4b68417011e 0x1c5c00387c70c12 0x1ef401d8a1300ee 0x1efc3dd800d009e))) (q (q (w 0xc3c583390f86 0x1f401a80da8013 0x14403580490286 0xce409f80388027) (w 0x15c2338244803f 0x4c06d86f90f8e 0x1c5c02481430122 0x1e2c0048051003e)) (q (w 0x26006800b0f7e 0x22000c001001d 0x73405b400980ca 0xe0a005c557129a) (w 0x10741c484db0066 0x25dc1d9846d091e 0xce001800915b6 0x2214098811112f5)))) (q (q (q (w 0x132c053808701b2 0xf9c02480470116 0x1f1c38b80070052 0x340a3800b003e) (w 0x169c19c87b10df2 0xc3dd87bf0f16 0x242d3864d0066 0x7045bb400780ca)) (q (w 0x5b4320400980aa 0x1e2005c48f099e 0x22cc21887f509a2 0x7c38c4033916a) (w 0xbd400440358006 0x85c5748a61135a 0xce4420835506a2 0x3172004c371003e))) (q (q (w 0xd4004813b059e 0xd602880190026 0x20c0f181e70b09 0x9144a8802701b6) (w 0x192450182ff0b0e 0x126c046885d12da 0x1d401a861b0c12 0x1440038339001a)) (q (w 0x1fc03140278006 0x7c39080130032 0x110402880270f9a 0xc0038075001a) (w 0x23044908448804f 0x131c37586b70daa 0x4fc35384c109b6 0x186c00982070e22)))))) (q (q (q (q (q (w 0x9c3c68051004a 0x1c00680750882 0xfc03340278006 0x6441e382c503a6) (w 0x8bc0478a030112 0x126c04689990c42 0x13c19c80750c12 0x284c52c8016806b)) (q (w 0x1f2401488770136 0xc4a887190df6 0xbfc0e58afa802f 0x134c00588e9075a) (w 0x240198339099e 0x288c19c801706e2 0x10b402940098032 0xf9c24780a1116a))) (q (q (w 0x19343eb87210052 0x7c4a880090f9a 0xc00c8a23001a 0x1d4006804f006a) (w 0x2212004c027000e 0x109426580870446 0x20b426880808017 0x34446a88b50a9e)) (q (w 0x640f5885d0b56 0x24406c800b01e6 0x2f7c4cf86f30116 0x1c4402481431182) (w 0xc3c6800d0882 0x1bac01884a68017 0x130441684db098e 0x127409f86a70622)))) (q (q (q (w 0x243c687950016 0x1c03a800d004e 0x544a840098006 0xb3c374400b8276) (w 0x8c00c8013003e 0x31bc03a80510016 0x2e19c88410f62 0x1e200ac13f0059)) (q (w 0x10c03d81710156 0xdc4462811b11ae 0x5420e84e906ea 0x8c1aa8019027e) (w 0x1934005826b068e 0x31bc03a800d0b4e 0x1c19c88410012 0x9400983688017))) (q (q (w 0x156450f401380a2 0x8b416588c511d6 0x4c460899f083a 0x34220800b0f1a) (w 0xc00380750012 0x2624e8b60800f 0x1a4003c065000d 0x2c32580608017)) (q (w 0x1c01e800b800e 0x17b4237804c801b 0x94403680290002 0x1eec3e6841d16ca) (w 0xc12885ed05e2 0x4e02f80068003 0x2401788a30e05 0x1f0c390846f0042))))) (q (q (q (w 0x11bc55d401584a2 0x2d2c12f8036802f 0x15642ad8a431756 0x1141b884eb09b2) (w 0x8401780170082 0x162426f800508de 0x17b41788015083a 0xbc400a801b04a2)) (q (w 0x3400082510bda 0x600980070016 0x2401788a30df9 0x1c6c3de846f0042) (w 0x3412880110002 0x1a000c013000e 0x74003400580de 0x1c0a181e48013))) (q (q (w 0x2a0c007400b800a 0x288c3748951152a 0x1892006c6091482 0x1824015801912de) (w 0x11bc2f6800d0032 0x191c00c81390502 0x44010836300c2 0x4002800b0006)) (w 0x9000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h12 h28 h32 h36 h44 h48 h52 h58 h59 h63 h64 h74 h75 h76 h79 h100 h107 h122 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2639507 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1064 85),(R u101 Z1995 101),(R Z3100 u122 122)⟩,⟨(R Z298 u69 69),(R Z1229 u96 96),(R u101 Z2304 101),Z3446⟩,⟨Z671,(R u32 Z1501 32),Z2594,Z3913⟩,⟨Z927,Z1757,Z2802,Z4046⟩⟩,⟨⟨(R u65 Z32 65),(R u85 Z1104 85),(R u36 Z2030 36),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z402,Z1294,(R u48 Z2344 48),Z3524⟩,⟨(R Z723 u74 74),Z1533,Z2645,Z3957⟩,⟨Z956,(R u36 Z1819 36),(R Z2854 u127 127),Z4088⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1144 21),Z2117,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z465,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2381 u112 112),Z3703⟩,⟨(R u48 (R u32 Z797 32) 48),(R u79 Z1591 79),(R Z2699 u100 100),Z4002⟩,⟨Z985,(R u101 Z1895 101),Z2909,Z4119⟩⟩,⟨⟨(R Z162 u12 12),(R u32 Z1193 32),(R u107 (R Z2218 u75 75) 107),Z3328⟩,⟨(R u76 (R (R Z615 u74 74) u75 75) 76),(R u76 Z1434 76),Z2511,Z3825⟩,⟨Z896,(R u37 (R u1 Z1678 1) 37),Z2770,Z4023⟩,⟨Z1026,(R u101 Z1936 101),(R u121 Z2941 121),Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u85 Z1069 85),(R u101 Z2000 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u79 Z343 79),(R u57 Z1242 57),(R u101 Z2320 101),Z3489⟩,⟨(R Z693 u142 142),Z1507,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3941⟩,⟨Z931,(R Z1761 u100 100),(R u63 Z2811 63),Z4052⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1109 85),(R (R Z2058 u100 100) u112 112),Z3200⟩,⟨Z406,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2354,Z3613⟩,⟨(R u79 Z765 79),Z1545,Z2677,Z3982⟩,⟨Z967,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2863,Z4092⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1166 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3313 u96 96) u112 112) u127 127)⟩,⟨Z478,(R Z1388 u75 75),(R u107 (R u79 Z2421 79) 107),Z3767⟩,⟨(R u76 Z814 76),(R u32 Z1609 32),(R u37 (R u21 Z2719 21) 37),Z4006⟩,⟨Z992,(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57),Z4141⟩⟩,⟨⟨(R u76 Z178 76),(R u32 Z1199 32),(R u107 (R Z2222 u75 75) 107),Z3412⟩,⟨(R (R Z639 u5 5) u15 15),(R u21 Z1449 21),Z2560,Z3896⟩,⟨Z901,(R u101 (R u65 Z1704 65) 101),Z2776,Z4029⟩,⟨Z1032,Z1957,(R (R u121 Z2945 121) u122 122),Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1077 21),(R u36 Z2017 36),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z370,(R u121 Z1265 121),(R u48 Z2330 48),Z3500⟩,⟨Z706,(R u32 Z1514 32),Z2626,Z3945⟩,⟨Z941,(R u36 Z1772 36),(R u63 Z2815 63),Z4059⟩⟩,⟨⟨(R u65 Z64 65),Z1128,(R u57 Z2074 57),(R Z3209 u122 122)⟩,⟨(R u1 Z417 1),Z1325,Z2372,Z3645⟩,⟨(R u79 (R Z772 u75 75) 79),Z1553,Z2684,Z3986⟩,⟨Z971,(R u37 Z1874 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4096⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1170 85),(R Z2164 u122 122),Z3318⟩,⟨(R Z483 u12 12),(R Z1392 u75 75),(R u48 Z2444 48),Z3810⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u101 (R u85 Z2745 85) 101),Z4010⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1908 37),(R u57 Z2928 57),Z4146⟩⟩,⟨⟨(R Z270 u5 5),Z1205,(R u76 Z2265 76),Z3420⟩,⟨(R u79 Z645 79),(R u21 Z1462 21),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3901⟩,⟨Z908,(R u36 Z1726 36),Z2791,Z4034⟩,⟨Z1039,(R u37 Z1961 37),(R u121 (R u107 Z3039 107) 121),Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1081 21),(R u48 Z2025 48),(R Z3155 u127 127)⟩,⟨Z383,(R u121 Z1277 121),(R u48 Z2340 48),Z3517⟩,⟨(R Z719 u74 74),Z1518,Z2641,Z3953⟩,⟨Z945,(R u107 Z1809 107),Z2829,Z4063⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1133 21),(R u121 Z2100 121),(R u63 Z3227 63)⟩,⟨(R Z429 u137 137),(R (R Z1339 u74 74) u122 122),(R Z2376 u112 112),Z3665⟩,⟨(R u79 (R Z776 u75 75) 79),(R u63 (R u32 Z1560 32) 63),(R Z2694 u100 100),Z3992⟩,⟨Z981,(R u101 Z1890 101),Z2903,Z4100⟩⟩,⟨⟨(R u36 Z148 36),(R u32 Z1187 32),(R u107 Z2198 107),Z3323⟩,⟨(R u76 Z611 76),Z1424,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3820⟩,⟨(R u85 (R u65 Z873 65) 85),Z1659,Z2765,Z4017⟩,⟨Z1020,(R u101 Z1932 101),(R u121 Z2937 121),Z4151⟩⟩,⟨⟨Z290,Z1220,(R u37 Z2284 37),Z3427⟩,⟨Z654,(R u85 Z1484 85),(R Z2589 u122 122),Z3907⟩,⟨Z923,Z1732,Z2795,Z4042⟩,⟨(R u21 Z1046 21),(R u101 Z1985 101),Z3083,(R u21 Z1046 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1065 85),(R u101 Z1996 101),(R Z3101 u122 122)⟩,⟨(R u79 Z331 79),(R Z1230 u96 96),(R u101 Z2307 101),Z3447⟩,⟨Z683,(R u32 Z1503 32),Z2607,Z3914⟩,⟨Z928,Z1758,Z2803,Z4047⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1106 85),(R u48 Z2031 48),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z403,Z1296,(R u48 Z2345 48),Z3525⟩,⟨(R u79 Z754 79),Z1536,Z2646,Z3958⟩,⟨Z957,(R u36 Z1822 36),(R Z2856 u127 127),Z4089⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1156 85),Z2122,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z466,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2382,Z3746⟩,⟨(R u79 (R u76 Z804 76) 79),(R u79 Z1596 79),Z2700,Z4003⟩,⟨Z988,(R u101 Z1896 101),Z2910,Z4120⟩⟩,⟨⟨(R u76 Z172 76),Z1195,(R u107 (R Z2219 u75 75) 107),Z3352⟩,⟨(R u76 (R Z616 u75 75) 76),(R u76 Z1436 76),(R u121 Z2516 121),Z3854⟩,⟨Z897,(R u101 (R u65 Z1692 65) 101),Z2771,Z4026⟩,⟨Z1027,(R u101 Z1937 101),(R u121 Z2942 121),Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u85 Z1073 85),Z2009,(R u57 Z3111 57)⟩,⟨(R u79 Z344 79),(R u57 Z1245 57),(R u101 Z2322 101),Z3491⟩,⟨(R Z695 u142 142),(R u32 Z1511 32),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3942⟩,⟨Z932,(R Z1762 u100 100),Z2812,Z4054⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1110 85),(R (R Z2059 u100 100) u112 112),(R Z3205 u122 122)⟩,⟨(R u1 Z408 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2361,Z3635⟩,⟨(R u79 Z766 79),Z1546,Z2678,Z3983⟩,⟨Z968,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2875,Z4093⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1167 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3314 u96 96) u112 112) u127 127)⟩,⟨Z479,Z1389,(R u107 (R u79 Z2426 79) 107),Z3769⟩,⟨Z830,(R u32 Z1614 32),(R u37 (R u21 Z2720 21) 37),Z4007⟩,⟨Z995,Z1905,(R u57 Z2925 57),Z4143⟩⟩,⟨⟨(R u76 Z181 76),(R u32 Z1200 32),(R u107 Z2252 107),Z3415⟩,⟨(R (R Z640 u5 5) u15 15),(R u21 Z1452 21),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3898⟩,⟨Z903,Z1712,Z2777,Z4030⟩,⟨Z1033,Z1958,(R u121 Z3027 121),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1078 21),(R u48 Z2019 48),(R u121 Z3137 121)⟩,⟨Z372,(R u121 Z1268 121),(R u48 Z2332 48),Z3501⟩,⟨Z707,(R u32 Z1515 32),Z2630,Z3947⟩,⟨Z942,(R u36 Z1775 36),(R u63 Z2823 63),Z4060⟩⟩,⟨⟨(R u65 Z65 65),Z1129,(R Z2086 u43 43),(R Z3210 u122 122)⟩,⟨(R u1 Z420 1),(R Z1336 u122 122),Z2373,Z3651⟩,⟨(R u79 (R Z773 u75 75) 79),(R u32 Z1554 32),Z2686,Z3989⟩,⟨Z972,(R u37 Z1875 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4097⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1171 85),(R (R Z2166 u74 74) u122 122),Z3319⟩,⟨(R (R (R Z534 u12 12) u15 15) u43 43),(R Z1393 u75 75),(R u48 Z2450 48),Z3813⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R u32 Z1630 32) u64 64) u160 160),(R u101 (R u85 Z2746 85) 101),Z4012⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1910 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4148⟩⟩,⟨⟨Z284,Z1214,Z2276,Z3422⟩,⟨(R u79 Z647 79),(R Z1470 u157 157),Z2580,Z3902⟩,⟨Z920,(R u36 Z1727 36),Z2792,Z4036⟩,⟨Z1040,(R u37 Z1969 37),(R u121 Z3040 121),Z1040⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1083 21),(R u48 Z2026 48),Z3158⟩,⟨Z392,(R u121 Z1280 121),(R u48 Z2341 48),Z3519⟩,⟨(R Z720 u74 74),Z1519,Z2642,Z3954⟩,⟨Z946,Z1810,Z2838,Z4081⟩⟩,⟨⟨(R Z87 u74 74),(R u21 Z1140 21),(R u121 (R u107 Z2102 107) 121),(R u63 Z3231 63)⟩,⟨(R u65 Z449 65),(R (R Z1340 u74 74) u122 122),(R Z2377 u112 112),Z3666⟩,⟨Z777,(R u63 (R u32 Z1562 32) 63),(R Z2696 u100 100),Z3995⟩,⟨Z982,(R u101 Z1891 101),Z2906,Z4116⟩⟩,⟨⟨(R u36 Z151 36),Z1189,(R u107 Z2201 107),Z3325⟩,⟨(R u76 (R (R Z612 u74 74) u75 75) 76),(R u76 Z1428 76),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3821⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1666 1) 37),Z2766,Z4018⟩,⟨Z1021,(R u101 Z1933 101),(R u121 Z2938 121),Z4152⟩⟩,⟨⟨Z291,Z1221,(R u37 Z2287 37),Z3428⟩,⟨(R u79 Z657 79),(R u85 Z1487 85),(R Z2591 u122 122),Z3910⟩,⟨Z924,Z1737,Z2796,Z4043⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1986 101),Z3095,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1066 85),(R u101 Z1997 101),(R Z3102 u122 122)⟩,⟨(R u79 Z334 79),Z1235,(R u101 Z2311 101),Z3449⟩,⟨Z684,(R u32 Z1504 32),Z2613,Z3915⟩,⟨Z929,(R Z1759 u100 100),Z2804,Z4048⟩⟩,⟨⟨Z35,(R u85 Z1107 85),Z2047,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z404,Z1305,Z2346,Z3545⟩,⟨(R u79 Z760 79),Z1543,Z2674,Z3959⟩,⟨Z959,(R u36 Z1831 36),(R Z2858 u127 127),Z4090⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1157 85),Z2124,(R (R u63 (R Z3237 u59 59) 63) u191 191)⟩,⟨Z469,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u63 (R u48 Z2385 48) 63),Z3747⟩,⟨(R u79 Z805 79),(R (R Z1601 u96 96) u127 127),(R u37 (R u21 Z2710 21) 37),Z4004⟩,⟨Z989,(R u101 Z1898 101),Z2911,Z4121⟩⟩,⟨⟨Z173,(R u32 Z1196 32),(R u107 (R Z2220 u75 75) 107),Z3357⟩,⟨(R u76 (R Z617 u74 74) 76),(R u76 Z1440 76),Z2541,Z3866⟩,⟨Z898,(R u101 (R u65 Z1698 65) 101),Z2774,Z4027⟩,⟨Z1028,(R u101 Z1938 101),(R u121 Z2943 121),Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u85 (R Z1075 u69 69) 85),Z2011,(R u57 Z3112 57)⟩,⟨(R u79 Z346 79),(R u57 Z1248 57),Z2325,Z3495⟩,⟨Z700,(R u32 Z1512 32),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3943⟩,⟨Z934,Z1765,Z2813,Z4057⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1111 85),Z2064,(R Z3206 u122 122)⟩,⟨(R u1 Z414 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2362,Z3639⟩,⟨(R u79 Z770 79),(R Z1548 u96 96),Z2680,Z3984⟩,⟨Z969,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4094⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1168 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3315 u96 96) u112 112) u127 127)⟩,⟨(R Z480 u12 12),(R Z1390 u75 75),(R u48 Z2437 48),Z3773⟩,⟨(R u21 (R u1 Z836 1) 21),(R u32 Z1620 32),(R u101 (R u85 Z2736 85) 101),Z4008⟩,⟨Z1001,(R u37 Z1906 37),(R u57 Z2926 57),Z4144⟩⟩,⟨⟨(R u76 Z184 76),Z1201,(R u107 (R u76 Z2253 76) 107),Z3417⟩,⟨(R (R Z642 u5 5) u15 15),(R u21 Z1456 21),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3899⟩,⟨Z904,(R u36 Z1723 36),Z2778,Z4031⟩,⟨Z1036,(R u37 Z1959 37),(R u121 (R u107 Z3028 107) 121),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1079 21),(R u48 (R u36 Z2022 36) 48),(R u121 Z3138 121)⟩,⟨(R Z378 u136 136),(R u121 Z1271 121),(R u48 Z2333 48),Z3505⟩,⟨Z717,(R u32 Z1516 32),Z2636,Z3948⟩,⟨Z943,(R Z1791 u43 43),(R u63 Z2824 63),Z4061⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1130 21),(R u121 (R u107 Z2093 107) 121),(R u63 Z3225 63)⟩,⟨(R u1 Z421 1),(R (R Z1337 u74 74) u122 122),Z2374,Z3661⟩,⟨(R u79 Z774 79),(R u63 (R u32 Z1557 32) 63),Z2688,Z3990⟩,⟨Z979,(R u37 (R Z1888 u5 5) 37),Z2887,Z4098⟩⟩,⟨⟨(R Z139 u75 75),Z1180,(R (R Z2167 u74 74) u122 122),Z3321⟩,⟨(R (R (R Z537 u12 12) u15 15) u43 43),Z1422,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3816⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2753,Z4013⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1911 37),(R u121 Z2935 121),Z4149⟩⟩,⟨⟨Z287,Z1215,(R u37 Z2278 37),Z3424⟩,⟨(R u79 Z648 79),(R u85 Z1475 85),Z2583,Z3904⟩,⟨Z921,(R u36 Z1728 36),Z2793,Z4037⟩,⟨Z1041,(R u37 Z1970 37),(R u121 (R u107 Z3041 107) 121),Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1085 21),(R u48 (R u36 Z2028 36) 48),Z3166⟩,⟨Z400,Z1282,(R u48 Z2342 48),Z3521⟩,⟨Z721,Z1525,Z2643,Z3955⟩,⟨Z953,(R u107 Z1811 107),Z2839,Z4082⟩⟩,⟨⟨Z88,(R u21 Z1142 21),(R u121 (R u107 Z2106 107) 121),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u65 Z450 65),Z1341,(R Z2378 u112 112),Z3668⟩,⟨(R u48 Z792 48),(R u63 Z1566 63),(R Z2697 u100 100),Z3996⟩,⟨Z983,(R u101 Z1892 101),Z2907,Z4117⟩⟩,⟨⟨(R u36 Z157 36),(R u32 Z1190 32),(R u107 Z2207 107),Z3326⟩,⟨(R u76 (R (R Z613 u74 74) u75 75) 76),Z1429,Z2488,Z3823⟩,⟨Z883,(R u37 (R u1 Z1672 1) 37),Z2767,Z4020⟩,⟨Z1022,(R u101 Z1934 101),(R u121 Z2939 121),Z4154⟩⟩,⟨⟨Z293,Z1224,(R u37 Z2290 37),Z3430⟩,⟨(R u79 Z660 79),Z1496,(R Z2592 u122 122),Z3911⟩,⟨Z925,Z1755,Z2797,Z4044⟩,⟨(R u85 Z1060 85),(R u101 Z1987 101),Z3096,(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1068 85),(R u101 Z1998 101),Z3105⟩,⟨(R u79 Z335 79),(R u57 Z1239 57),(R u101 Z2316 101),Z3488⟩,⟨Z691,Z1506,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3916⟩,⟨Z930,(R Z1760 u100 100),Z2806,Z4051⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1108 85),Z2053,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z405,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2348,Z3602⟩,⟨(R u79 Z764 79),Z1544,Z2675,Z3981⟩,⟨Z962,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2859,Z4091⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1159 85),Z2135,Z3301⟩,⟨Z476,Z1372,(R u63 (R u48 Z2390 48) 63),Z3756⟩,⟨(R u79 (R u76 Z808 76) 79),(R u32 Z1608 32),(R u37 (R u21 Z2716 21) 37),Z4005⟩,⟨Z990,(R u101 Z1901 101),(R u57 Z2923 57),Z4122⟩⟩,⟨⟨(R u76 Z175 76),(R u32 Z1197 32),(R u107 (R Z2221 u75 75) 107),Z3378⟩,⟨Z618,(R Z1442 u96 96),Z2548,Z3868⟩,⟨Z899,(R u101 (R u65 Z1703 65) 101),Z2775,Z4028⟩,⟨Z1031,(R u101 Z1941 101),(R u121 Z2944 121),Z4159⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1076,(R u48 (R u36 Z2016 36) 48),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R Z349 u69 69),(R u57 Z1251 57),Z2329,Z3496⟩,⟨Z705,(R u32 Z1513 32),Z2625,Z3944⟩,⟨Z936,(R u36 Z1771 36),(R u63 Z2814 63),Z4058⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1112 85),(R u57 Z2070 57),(R Z3207 u122 122)⟩,⟨(R u1 Z415 1),Z1316,Z2365,Z3644⟩,⟨(R u79 (R Z771 u75 75) 79),(R Z1550 u96 96),Z2682,Z3985⟩,⟨Z970,(R u37 Z1873 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4095⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1169 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3317⟩,⟨(R Z481 u12 12),(R Z1391 u75 75),(R u48 Z2439 48),Z3774⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u101 (R u85 Z2742 85) 101),Z4009⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1907 37),(R u57 Z2927 57),Z4145⟩⟩,⟨⟨(R Z190 u100 100),(R u32 Z1202 32),(R u107 (R u76 Z2259 76) 107),Z3418⟩,⟨(R (R Z644 u5 5) u15 15),(R u21 Z1461 21),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3900⟩,⟨Z906,(R u36 Z1724 36),Z2790,Z4032⟩,⟨Z1037,(R u37 Z1960 37),(R u121 Z3029 121),Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1080 21),(R u36 Z2023 36),(R u121 Z3150 121)⟩,⟨(R Z379 u136 136),(R u121 Z1274 121),Z2335,Z3506⟩,⟨(R Z718 u74 74),Z1517,Z2639,Z3950⟩,⟨Z944,(R u107 Z1808 107),(R u63 Z2826 63),Z4062⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1131 21),(R u121 Z2096 121),(R u63 Z3226 63)⟩,⟨(R u1 Z423 1),(R (R Z1338 u74 74) u122 122),Z2375,Z3663⟩,⟨(R u79 (R Z775 u75 75) 79),(R u32 Z1558 32),Z2691,Z3991⟩,⟨Z980,(R u101 Z1889 101),Z2902,Z4099⟩⟩,⟨⟨Z141,Z1182,(R (R Z2169 u74 74) u122 122),Z3322⟩,⟨(R u76 Z610 76),(R u76 Z1423 76),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3817⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2764,Z4014⟩,⟨Z1016,(R u37 Z1913 37),(R u121 Z2936 121),Z4150⟩⟩,⟨⟨Z288,Z1218,(R u37 Z2281 37),Z3425⟩,⟨Z651,(R u85 Z1481 85),(R Z2588 u122 122),Z3905⟩,⟨Z922,Z1729,Z2794,Z4039⟩,⟨(R u21 Z1044 21),(R u37 Z1972 37),Z3052,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1103 85),(R u48 (R u36 Z2029 36) 48),Z3178⟩,⟨Z401,Z1288,(R u48 Z2343 48),Z3522⟩,⟨(R Z722 u74 74),Z1532,Z2644,Z3956⟩,⟨Z954,(R Z1814 u100 100),Z2851,Z4087⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1143 21),(R u121 Z2109 121),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R Z455 u74 74) u75 75),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2379 u112 112),Z3670⟩,⟨(R u48 (R u32 Z793 32) 48),(R u63 Z1571 63),(R Z2698 u100 100),Z4001⟩,⟨Z984,(R u101 Z1894 101),Z2908,Z4118⟩⟩,⟨⟨(R u36 Z160 36),(R u32 Z1191 32),(R u107 Z2217 107),Z3327⟩,⟨(R u76 (R (R Z614 u74 74) u75 75) 76),(R u76 Z1430 76),(R u57 Z2490 57),Z3824⟩,⟨Z894,(R u37 (R u1 Z1677 1) 37),Z2768,Z4021⟩,⟨Z1025,(R u101 Z1935 101),(R u121 Z2940 121),Z4155⟩⟩,⟨⟨(R Z296 u69 69),Z1227,(R Z2299 u173 173),Z3445⟩,⟨(R Z669 u69 69),Z1500,(R Z2593 u122 122),Z3912⟩,⟨Z926,Z1756,Z2799,Z4045⟩,⟨(R u85 Z1061 85),(R u101 Z1988 101),(R Z3099 u122 122),(R u85 Z1061 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
