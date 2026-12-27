import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126456722931776) (lf 57349) (lf 57349)) (lf 819750800968704134) (lf 14966989007) (lf 2023651)) (node (lf 92919001391241) (lf 35737416622121) (lf 123159866687640) (lf 1157564758318907584)) (node (lf 117110136283283) (lf 828762948696850582) (lf 15504023779) (lf 3326257)) (node (lf 10335977612) (lf 140750441873584) (lf 132507057823949) (lf 83572547584016))) (node (node (node (lf 4630814725) (lf 131955623329876) (lf 4630814725) (lf 4630814725)) (lf 101716168335497) (lf 12396644407632502292496) (lf 16577781943)) (node (lf 1216014783430647814) (lf 91882494582086001678942224) (lf 68725718556749) (lf 3178765)) (node (lf 47832447000599) (lf 864792845495992488) (lf 9003074085041038983332) (lf 3293509)) (node (lf 1297089473536073744) (lf 56630687948871) (lf 69826572574799) (lf 100065759117336))) (node (node (node (lf 4764803079) (lf 138553766936676) (lf 4764803079) (lf 4764803079)) (lf 12483674284) (lf 712723) (lf 1153060609606975724)) (node (lf 2951623176328392572936) (lf 132503030800529) (lf 123710025195735) (lf 3277079)) (node (lf 118209782145171) (lf 68723839311917) (lf 1908841) (lf 3293521)) (node (lf 125906229469349) (lf 181425459019852) (lf 131407143362735) (lf 117659019165736))) (node (node (lf 7305658333200028598407) (lf 4228259887) (lf 51682885550102) (lf 1153061709118554334)) (node (lf 1220629) (lf 32988905898004) (lf 9371954918371161194702) (lf 3211559)) (node (lf 119309428007061) (lf 11732696719620923932718) (lf 128108541542568) (lf 3342687)) (node (lf 56628540203047) (lf 14027432077) (lf 141303419363537) (lf 139650057355316)))) (node (node (node (node (lf 1106053) (lf 1736788) (lf 1106053) (lf 1106053)) (lf 22542605918217) (lf 16040714439) (lf 1859763)) (node (lf 1155085) (lf 62125695688721) (lf 6241869851) (lf 3195139)) (node (lf 99516071190661) (lf 1107986675685179542) (lf 59380608049220) (lf 3309885)) (node (lf 1212556) (lf 55530505150469) (lf 132507057627309) (lf 105562780467216))) (node (node (node (lf 11074084997) (lf 125358687682646) (lf 11074084997) (lf 11074084997)) (lf 8560118009301034123428) (lf 123709085573265) (lf 16980598971)) (node (lf 11745239183) (lf 132503030849705) (lf 12839492372788973043788) (lf 3162383)) (node (lf 10256777044238822162438) (lf 864792845361676440) (lf 60480119693382) (lf 3293511)) (node (lf 29139809902597) (lf 1468229558850871302) (lf 69826438094895) (lf 117657945423896))) (node (node (node (lf 4764917767) (lf 139653412798566) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 6241820693) (lf 140754468897004)) (node (lf 114910844559501) (lf 8855301943827363070096) (lf 140202833862871) (lf 3277083)) (node (lf 118209782145159) (lf 11658900734477227950124) (lf 7584161895) (lf 3277139)) (node (lf 125905692565637) (lf 14631420108) (lf 1974385) (lf 131952670539816))) (node (node (lf 22541666164743) (lf 3154436111) (lf 122609976533143) (lf 141304359002337)) (node (lf 29138736029701) (lf 1098979476296319124) (lf 53332689952801) (lf 3326247)) (node (lf 972878684850667668) (lf 35738356260913) (lf 68727060930661) (lf 3260781)) (node (lf 10847144907794660253702) (lf 1062963875027648652) (lf 141303419314353) (lf 117659958689846)))) (node (node (node (node (lf 1409359877) (lf 1884262) (lf 1409359877) (lf 1409359877)) (lf 216195324652584968) (lf 16040714383) (lf 16980549813)) (node (lf 95117487743109) (lf 35737416605713) (lf 16846119067) (lf 3293443)) (node (lf 14295408773) (lf 101717107974297) (lf 130307766132933) (lf 3277119)) (node (lf 10335993998) (lf 125908377247941) (lf 139104127393965) (lf 123154966773776))) (node (node (node (lf 13221601413) (lf 139652339056726) (lf 13221601413) (lf 13221601413)) (lf 8560118009301034107016) (lf 132505178579089) (lf 1144052860663316666)) (node (lf 13892706439) (lf 106114751766697) (lf 69825498701915) (lf 3178773)) (node (lf 10268893319) (lf 12550824091) (lf 128108608413863) (lf 3244363)) (node (lf 55528894275589) (lf 127007486173319) (lf 140203907735783) (lf 131951596797976))) (node (node (lf 10134560903) (lf 11879686309) (lf 134154915848388) (lf 8523726910)) (node (lf 936845489248256136) (lf 12550856883) (lf 17114603743) (lf 3293473)) (node (lf 18143619768329) (lf 35738356211759) (lf 62129454227497) (lf 3244381)) (node (lf 1026919682631049348) (lf 7315529805) (lf 62129856716849) (lf 1474612))) (node (node (lf 9739988966106397196292) (lf 4058562945784431820814) (lf 1108004270018969750) (lf 141304358772929)) (node (lf 10182836929063844724740) (lf 1499191) (lf 53332622835744) (lf 3260715)) (node (lf 1269907) (lf 35738289143856) (lf 68727060930605) (lf 3211631)) (node (lf 127005338443943) (lf 7449747535) (lf 9445818464107209818288) (lf 131953610063926)))) (node (node (node (node (lf 2483134469) (lf 117661971955796) (lf 2483134469) (lf 2483134469)) (lf 468400752277356552) (lf 53331750412305) (lf 17114783975)) (node (lf 13758472325) (lf 62125695639569) (lf 68725718605909) (lf 3178761)) (node (lf 30238247673875) (lf 106115288703145) (lf 9003074085041039229092) (lf 3178821)) (node (lf 35736342700049) (lf 116561924366468) (lf 1957999) (lf 138548129792016))) (node (node (node (lf 7231862348606289805445) (lf 138553498501216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 163831125229612) (lf 712789) (lf 8389492796)) (node (lf 44532435656713) (lf 132504104607917) (lf 69825364451415) (lf 3293461)) (node (lf 118207768879239) (lf 68723839311931) (lf 8781695141208057757862) (lf 3178833)) (node (lf 99517413531813) (lf 126457663250566) (lf 140203907735727) (lf 100066832859176))) (node (node (lf 13355835527) (lf 15906218125) (lf 134154714382484) (lf 141304358887647)) (node (lf 172051) (lf 33538661720085) (lf 140202699579599) (lf 3227941)) (node (lf 17593863946248) (lf 69823216672815) (lf 128108608659625) (lf 3162463)) (node (lf 30239321546759) (lf 6241755149) (lf 508967238280806448) (lf 125356405981236))) (node (node (lf 92919001325703) (lf 16040452263) (lf 123709622509721) (lf 141303419248833)) (node (lf 99516071190675) (lf 3691298838) (lf 140752589668568) (lf 3211569)) (node (lf 14698111123) (lf 141300197695665) (lf 13429734148748914294828) (lf 3342703)) (node (lf 100617059360903) (lf 6375989263) (lf 2056437) (lf 116561118134336))))) (node (node (node (node (node (lf 155653) (lf 131954281152576) (lf 155653) (lf 155653)) (lf 1035923583082487942) (lf 16040730831) (lf 2023603)) (node (lf 756688309476966532) (lf 62125695688745) (lf 123159866671256) (lf 1157563658807279808)) (node (lf 10268876933) (lf 1107986675685277862) (lf 15436906723) (lf 3178813)) (node (lf 10335977612) (lf 140750441873584) (lf 132507057823917) (lf 92368640737296))) (node (node (node (lf 2508919334607006007301) (lf 138552693194836) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 101716168319113) (lf 12396716465226540220432) (lf 16577650871)) (node (lf 9731956871) (lf 91882494649641645491191824) (lf 12839366271999406669900) (lf 3195149)) (node (lf 47832446984211) (lf 864792845495992472) (lf 1892455) (lf 3342661)) (node (lf 1351717) (lf 56630687883271) (lf 69826572574767) (lf 105563317338136))) (node (node (node (lf 1543626759) (lf 139653278580836) (lf 1543626759) (lf 1543626759)) (lf 1417261) (lf 1522266157846528018) (lf 140754468946164)) (node (lf 2951695233922430500872) (lf 132504104607889) (lf 140202833862875) (lf 3293463)) (node (lf 12282159239) (lf 68723570810925) (lf 62129454243941) (lf 3342673)) (node (lf 125905424130181) (lf 1695949) (lf 140203773255855) (lf 123156577386536))) (node (node (lf 1122313) (lf 3288719375) (lf 122610110881991) (lf 1153061708850118878)) (node (lf 29138736029715) (lf 101716973625493) (lf 1843297) (lf 3227943)) (node (lf 119309428007049) (lf 11732696719620923899950) (lf 131957033582760) (lf 3178861)) (node (lf 56628540137479) (lf 15906480325) (lf 132507191877809) (lf 105565330604086)))) (node (node (node (node (lf 1204359) (lf 1753174) (lf 1204359) (lf 1204359)) (lf 57727112241189) (lf 13893165199) (lf 1126035163149254834)) (node (lf 1206988890464952324) (lf 35737416605737) (lf 778331) (lf 3227907)) (node (lf 117108257235077) (lf 1107986125593821334) (lf 59380608049188) (lf 3326269)) (node (lf 10403111055) (lf 55531042021381) (lf 139104127590605) (lf 1179664))) (node (node (node (lf 13221568645) (lf 126458199326806) (lf 13221568645) (lf 13221568645)) (lf 8560081976655523119240) (lf 132505178595473) (lf 17114816731)) (node (lf 13892722831) (lf 106114751783057) (lf 12839492374438441812044) (lf 3211535)) (node (lf 10268893331) (lf 1531963) (lf 60480119693350) (lf 3342663)) (node (lf 55528894308389) (lf 1468229559387742214) (lf 13503521126143398363182) (lf 123155503644696))) (node (node (node (lf 4765048839) (lf 138554572243056) (lf 4765048839) (lf 4765048839)) (lf 4094009381) (lf 5704818709) (lf 2089087)) (node (lf 792713258540826760) (lf 12282405043) (lf 15101321431) (lf 3326235)) (node (lf 1253401) (lf 11658900736126696718380) (lf 62129454243881) (lf 3293523)) (node (lf 125906229436549) (lf 1679437) (lf 62129856946281) (lf 139649252048936))) (node (node (lf 13745036271621) (lf 7449468967) (lf 1108007568621101254) (lf 141304359002305)) (node (lf 46730922074117) (lf 9002839869819446395028) (lf 53332555735073) (lf 3162411)) (node (lf 972878684850667656) (lf 35738356260897) (lf 62129722662989) (lf 3309933)) (node (lf 10847144912193109417990) (lf 1695823) (lf 9445818464107210014928) (lf 123157516910646)))) (node (node (node (node (lf 2483101701) (lf 1966192) (lf 2483101701) (lf 2483101701)) (lf 468400752277372964) (lf 8781650092566125265038) (lf 16443547861)) (node (lf 11611021453) (lf 62126769446957) (lf 137453853434010) (lf 3318163)) (node (lf 14295670933) (lf 106115288719529) (lf 130307766132901) (lf 3309887)) (node (lf 14899429526) (lf 117111747289221) (lf 1080994217999302828) (lf 125353990062096))) (node (node (node (lf 11074183301) (lf 125359358771296) (lf 11074183301) (lf 11074183301)) (lf 385069) (lf 132506252353681) (lf 2072701)) (node (lf 13892968591) (lf 97318390276241) (lf 53332690001999) (lf 3195157)) (node (lf 12282175639) (lf 16845856923) (lf 131407143297191) (lf 3260747)) (node (lf 10773132750418941878276) (lf 127008023044231) (lf 132507192058063) (lf 138548666662936))) (node (node (lf 11208302727) (lf 15906250925) (lf 118761551593620) (lf 8523595838)) (node (lf 936845489248239752) (lf 12282388627) (lf 140202699612375) (lf 3326241)) (node (lf 18143619751945) (lf 69823350956087) (lf 7047258153) (lf 3277149)) (node (lf 1368103) (lf 6241755205) (lf 62129722499121) (lf 116560312827956))) (node (node (lf 9740061023700435124228) (lf 11879702695) (lf 1108007568553853078) (lf 141304224686305)) (node (lf 10182981044251920580612) (lf 34638307581975) (lf 53332488618016) (lf 3309867)) (node (lf 1532059) (lf 35738289143840) (lf 68726792429645) (lf 3244399)) (node (lf 100616656707719) (lf 6375989319) (lf 9445818464106941382832) (lf 138550679928886)))) (node (node (node (node (lf 4630618117) (lf 123159530176596) (lf 4630618117) (lf 4630618117)) (lf 128104447402149) (lf 62128917192781) (lf 17114783959)) (node (lf 13758734477) (lf 62126769446929) (lf 53332555767885) (lf 3227913)) (node (lf 47830433718291) (lf 106115288703129) (lf 8707908163813707907236) (lf 3195205)) (node (lf 53328528744465) (lf 125358017388676) (lf 69826572574823) (lf 139647641436176))) (node (node (node (lf 1105927) (lf 139653010145376) (lf 1105927) (lf 1105927)) (lf 1433773) (lf 745557) (lf 8389361724)) (node (lf 44533509398537) (lf 132503030833297) (lf 69825364418639) (lf 3162391)) (node (lf 118209782161559) (lf 68723570860085) (lf 9076843046387410583718) (lf 3211601)) (node (lf 95119098552453) (lf 647245) (lf 132507191861423) (lf 105564391079976))) (node (node (lf 11208417415) (lf 1062946280693858444) (lf 1761367) (lf 9445881521099734106334)) (node (lf 188435) (lf 4026966052) (lf 14967038159) (lf 3309861)) (node (lf 17593863929864) (lf 11732417495893935570990) (lf 132506789404841) (lf 3211615)) (node (lf 56628540153895) (lf 3984911095072614285324) (lf 508967238012370992) (lf 126455917625396))) (node (node (lf 84122371432581) (lf 16040452239) (lf 123709622493337) (lf 1157564759124345056)) (node (lf 117108257235091) (lf 34088551759894) (lf 140752589668560) (lf 3244337)) (node (lf 14698373275) (lf 12953518256) (lf 13429788193594314162220) (lf 3252619)) (node (lf 127005875364007) (lf 7449731087) (lf 2007267) (lf 117660629778496))))) (node (node (node (node (node (lf 155655) (lf 138551351017536) (lf 155655) (lf 155655)) (lf 1384489) (lf 14027448463) (lf 2056419)) (node (lf 756688309946753158) (lf 35737416622097) (lf 6376104027) (lf 3162371)) (node (lf 12147957909) (lf 1107986675685277846) (lf 1876069) (lf 3244349)) (node (lf 1261716) (lf 1613893) (lf 139104396091597) (lf 98965710602256))) (node (node (node (lf 9463472261) (lf 139652204838996) (lf 9463472261) (lf 9463472261)) (lf 128105521160357) (lf 12396716473473078771728) (lf 17114833147)) (node (lf 96216999387271) (lf 106114751783081) (lf 12839492374438441861204) (lf 3260685)) (node (lf 47832446984199) (lf 833265998702641304) (lf 61029942616103) (lf 3162439)) (node (lf 29140078370853) (lf 1468229559387799623) (lf 69826438291535) (lf 1245208))) (node (node (node (lf 2617368583) (lf 131956831289446) (lf 2617368583) (lf 2617368583)) (lf 3288703013) (lf 1744981) (lf 140754468946156)) (node (lf 97316511015053) (lf 8855234388183685070992) (lf 15101321435) (lf 3326231)) (node (lf 14429642887) (lf 11658630518499585720364) (lf 7047274597) (lf 3162451)) (node (lf 99517413499013) (lf 1794253) (lf 1080995317645164718) (lf 125355600674856))) (node (node (lf 13745036271623) (lf 7449485359) (lf 135804250415303) (lf 1148555360443678942)) (node (lf 46730922074131) (lf 828761849185206420) (lf 53332690051153) (lf 3260711)) (node (lf 828746454143238280) (lf 11732696719070832541742) (lf 131957033566376) (lf 3195245)) (node (lf 10846928735012546469894) (lf 13758931085) (lf 141303419347121) (lf 1490998)))) (node (node (node (node (lf 9798992004) (lf 1835104) (lf 9798992004) (lf 9798992004)) (lf 26940786663433) (lf 16040845519) (lf 16980549861)) (node (lf 1207006484530044932) (lf 26941055115281) (lf 16846151899) (lf 3252619)) (node (lf 117110136316053) (lf 106115288719541) (lf 57181383196708) (lf 3211583)) (node (lf 14966546583) (lf 1459212463857246212) (lf 139104127590573) (lf 116557896908816))) (node (node (node (lf 10000375941) (lf 131955757547606) (lf 10000375941) (lf 10000375941)) (lf 8560118005452542083208) (lf 132506252353741) (lf 17114816699)) (node (lf 113811198713999) (lf 132504104607919) (lf 1826911) (lf 3293455)) (node (lf 100615582834835) (lf 4228358203) (lf 57181517430822) (lf 3162443)) (node (lf 55528088969221) (lf 127008023109831) (lf 13503584177088541343790) (lf 125354526933016))) (node (node (node (lf 2582715319200744800263) (lf 139654083887216) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 7315234853) (lf 51132995510293) (lf 69826438225983)) (node (lf 936828446616682632) (lf 12550840499) (lf 140202833862863) (lf 3178785)) (node (lf 18143619768341) (lf 35738356244535) (lf 7047274537) (lf 3342675)) (node (lf 810742502202318980) (lf 5436448837) (lf 62129856946257) (lf 100067638165556))) (node (node (lf 22541666164741) (lf 4228243471) (lf 999917878962077846) (lf 141304358904033)) (node (lf 46732801155093) (lf 1098977826827436180) (lf 53332622934096) (lf 3195179)) (node (lf 972878684850651272) (lf 35738356162593) (lf 62129722662957) (lf 3342701)) (node (lf 100617059377319) (lf 5436465223) (lf 9445818464107210014896) (lf 125356540198966)))) (node (node (node (node (lf 4630585349) (lf 2064508) (lf 4630585349) (lf 4630585349)) (lf 468396903785332744) (lf 1712209) (lf 16443547829)) (node (lf 13758505101) (lf 35737416572945) (lf 53332555817045) (lf 3326211)) (node (lf 117110136283269) (lf 106115288719513) (lf 130307497435301) (lf 3326271)) (node (lf 14899429518) (lf 125907840311429) (lf 1135039063399170220) (lf 126453501706256))) (node (node (node (lf 13221666949) (lf 126458870415456) (lf 13221666949) (lf 13221666949)) (lf 483373) (lf 1080987069898670284) (lf 68726792364093)) (node (lf 927837190414786694) (lf 132503030833321) (lf 69825498701911) (lf 3227925)) (node (lf 14429659287) (lf 137451504287898) (lf 9076870068535266394310) (lf 3293515)) (node (lf 10773348923201055662084) (lf 126458200178887) (lf 132507192058031) (lf 139648178307096))) (node (node (lf 13355786375) (lf 11611185293) (lf 134154915848340) (lf 69826371108926)) (node (lf 1204243) (lf 12550824083) (lf 14967070935) (lf 3178789)) (node (lf 17593863946260) (lf 69823350956079) (lf 7584161833) (lf 3293533)) (node (lf 30239724216359) (lf 7315497029) (lf 508967238281003088) (lf 117659824472116))) (node (node (lf 84122371432583) (lf 16040468655) (lf 123709622509781) (lf 141304224686273)) (node (lf 10182981059645083369476) (lf 4161200166) (lf 141302345490649) (lf 3326251)) (node (lf 1794203) (lf 35738289045536) (lf 68726792429613) (lf 3285391)) (node (lf 127005875314855) (lf 7449731143) (lf 9445818463007429755056) (lf 139650191573046)))) (node (node (node (node (lf 2483200005) (lf 125358553464916) (lf 2483200005) (lf 2483200005)) (lf 101716705222823) (lf 53331750395921) (lf 17114783927)) (node (lf 918828891648401540) (lf 91880723694654925561987088) (lf 68725987057749) (lf 3293449)) (node (lf 30238247673863) (lf 101716973658265) (lf 9003056068993060733092) (lf 3227973)) (node (lf 53330676293657) (lf 125358554259588) (lf 62129856897103) (lf 92369177608216))) (node (node (node (lf 1543577607) (lf 126459138850916) (lf 1543577607) (lf 1543577607)) (lf 1532077) (lf 696339) (lf 68726725247036)) (node (lf 44533509529617) (lf 106114751733905) (lf 12913153249393756520526) (lf 3211543)) (node (lf 12282159251) (lf 35738221977645) (lf 9076870068535266164902) (lf 3244369)) (node (lf 125905692598437) (lf 745549) (lf 140203773452495) (lf 1376296))) (node (node (lf 13355901063) (lf 1433647) (lf 6376054855) (lf 1153061709118619886)) (node (lf 10134659219) (lf 4026966036) (lf 17114587351) (lf 3326245)) (node (lf 119307280507017) (lf 96114251527134608856891438) (lf 132506789388457) (lf 3293535)) (node (lf 56627600613383) (lf 14027432133) (lf 508966138500743216) (lf 131953475846196))) (node (node (lf 92918464454789) (lf 1071953480082833550) (lf 123159866687700) (lf 1157564759124345024)) (node (lf 12147925139) (lf 101717107859607) (lf 1153045214564909264) (lf 3260721)) (node (lf 12550627475) (lf 17181450424) (lf 13429788191944442740780) (lf 3187075)) (node (lf 127005338427527) (lf 4058707078566841466894) (lf 2007219) (lf 123158187999296))))) (node (node (node (node (node (lf 141838207991812) (lf 139650862661696) (lf 141838207991812) (lf 141838207991812)) (lf 26940786663461) (lf 14966972615) (lf 2056371)) (node (lf 756688309946753156) (lf 62126769446959) (lf 761947) (lf 3187075)) (node (lf 14295441557) (lf 9076626847213796245654) (lf 59930162274341) (lf 3277117)) (node (lf 1261708) (lf 55531042086981) (lf 139104396091565) (lf 100065222246416))) (node (node (node (lf 10000343173) (lf 123159664394326) (lf 10000343173) (lf 10000343173)) (lf 6789194545579406164104) (lf 132506252353743) (lf 16980599003)) (node (lf 113809185431687) (lf 97318524493969) (lf 12839492374438441861196) (lf 3293453)) (node (lf 10256777027746147745798) (lf 864792845495894168) (lf 61029808136231) (lf 3227975)) (node (lf 55528357437477) (lf 1468220762757849094) (lf 69826438291503) (lf 116558433779736))) (node (node (node (lf 2617434119) (lf 138553901154406) (lf 2617434119) (lf 2617434119)) (lf 4094042157) (lf 6241820741) (lf 139105000128748)) (node (lf 97316510998665) (lf 8855301943827497287824) (lf 123710025162959) (lf 3244315)) (node (lf 14429905047) (lf 11658900736126696767532) (lf 57731273498665) (lf 3227987)) (node (lf 125906229502117) (lf 1794255) (lf 1144046262788145326) (lf 126455112319016))) (node (node (lf 22541129293831) (lf 4228243495) (lf 135804250415255) (lf 141304359002353)) (node (lf 46732801122323) (lf 1098979476296319140) (lf 53332690051105) (lf 3309863)) (node (lf 972861642219094152) (lf 1581121) (lf 1941613) (lf 3244397)) (node (lf 10847144912193109426215) (lf 15906480269) (lf 141303419314385) (lf 116560447045686)))) (node (node (node (node (lf 1089541) (lf 1867876) (lf 1089541) (lf 1089541)) (lf 26940786647049) (lf 14966972559) (lf 16980549845)) (node (lf 9731940485) (lf 62125695672361) (lf 14967070875) (lf 3260675)) (node (lf 12147925125) (lf 101717107974313) (lf 486445941139210276) (lf 3244351)) (node (lf 14966546575) (lf 1459221259950268420) (lf 130307497500845) (lf 117657408552976))) (node (node (node (lf 11074117765) (lf 138552827412566) (lf 11074117765) (lf 11074117765)) (lf 8560118009301034123400) (lf 123709085556881) (lf 16846119099)) (node (lf 11745222791) (lf 132503030849681) (lf 53332690034775) (lf 3326223)) (node (lf 118207768879251) (lf 34088887476250) (lf 495453140528185382) (lf 3195211)) (node (lf 55528894341157) (lf 118211393151111) (lf 13503584176538181550126) (lf 126454038577176))) (node (node (node (lf 9597689991) (lf 139654889193596) (lf 9597689991) (lf 9597689991)) (lf 7315365933) (lf 50583239688212) (lf 8523726942)) (node (lf 936845489248256140) (lf 12148170899) (lf 15101321423) (lf 3244321)) (node (lf 13745439023113) (lf 69823350956091) (lf 7584161893) (lf 3178845)) (node (lf 1026915284316102788) (lf 6241787981) (lf 62129856946225) (lf 105565196386356))) (node (node (lf 22541666230281) (lf 7449600047) (lf 1108007568621101206) (lf 141304358904001)) (node (lf 46732801122309) (lf 1098979476296204436) (lf 53332622934048) (lf 3244331)) (node (lf 155037179535378) (lf 35738221944865) (lf 68727060930637) (lf 3162479)) (node (lf 96218610196615) (lf 6376005711) (lf 8892402629997261095088) (lf 126456051843126)))) (node (node (node (node (lf 1409392645) (lf 2080894) (lf 1409392645) (lf 1409392645)) (lf 468400752277372936) (lf 62128917192783) (lf 16443416757)) (node (lf 11610988677) (lf 62126769446953) (lf 68725987057755) (lf 3350935)) (node (lf 1237015) (lf 101717107875993) (lf 9003074085041039229124) (lf 3350935)) (node (lf 14899396750) (lf 125908377182341) (lf 1135037413527748780) (lf 131951059927056))) (node (node (node (lf 13221798021) (lf 131956428636256) (lf 13221798021) (lf 13221798021)) (lf 483375) (lf 1080978823360118928) (lf 8389492828)) (node (lf 1187857) (lf 106114751766673) (lf 69825498701903) (lf 3277077)) (node (lf 100615582834823) (lf 35738222026805) (lf 9076870068535266394278) (lf 3342667)) (node (lf 10773348927599370608644) (lf 117661570228358) (lf 140203907735759) (lf 98967321215016))) (node (node (lf 11208351879) (lf 15906218149) (lf 1098997070629994644) (lf 141304358985967)) (node (lf 1543675923) (lf 1482805) (lf 17114587355) (lf 3195173)) (node (lf 13745371906056) (lf 69823216705591) (lf 132506789404901) (lf 3342685)) (node (lf 56628003282983) (lf 7315628109) (lf 508967238281003056) (lf 123157382692916))) (node (node (lf 92918464454791) (lf 11745419407) (lf 119311441764505) (lf 141304224555201)) (node (lf 10268876947) (lf 4161200150) (lf 123709958062288) (lf 3178801)) (node (lf 12550627475) (lf 35738154827808) (lf 13429788193594314358828) (lf 3309935)) (node (lf 127004935774343) (lf 7449862223) (lf 2023669) (lf 1572928)))) (node (node (node (node (lf 4630683653) (lf 126458065109076) (lf 4630683653) (lf 4630683653)) (lf 97318121824393) (lf 62128917192721) (lf 16577781975)) (node (lf 1216014783430656015) (lf 91882494649641645491191848) (lf 68725987057741) (lf 3326217)) (node (lf 47830433718279) (lf 106115288604825) (lf 9003074083391570215076) (lf 3260741)) (node (lf 53330676293649) (lf 1630279) (lf 62129856897071) (lf 98966247473176))) (node (node (node (lf 2617319431) (lf 131956697071716) (lf 2617319431) (lf 2617319431)) (lf 1532079) (lf 745559) (lf 1153060609606975724)) (node (lf 1771031555610981269512) (lf 132504104607913) (lf 12913288357382577635406) (lf 3227927)) (node (lf 14429642899) (lf 68723839311925) (lf 9076870067985174806694) (lf 3260753)) (node (lf 99517145063557) (lf 745551) (lf 140203773452463) (lf 116559507521576))) (node (node (lf 13356032135) (lf 3288719399) (lf 6376054807) (lf 1153061709118619870)) (node (lf 801725406134829203) (lf 3557064724) (lf 17114587343) (lf 3162407)) (node (lf 119309428007063) (lf 11732696719620923932726) (lf 131957033582820) (lf 3318163)) (node (lf 30239724199943) (lf 15906513101) (lf 141303419363565) (lf 138550545711156))) (node (node (lf 92919001325701) (lf 1450033) (lf 119311374647448) (lf 1157564759124213952)) (node (lf 14295408787) (lf 100617327796375) (lf 140752589619408) (lf 3309873)) (node (lf 10403094669) (lf 17181450416) (lf 139104396091621) (lf 3219847)) (node (lf 127005875298439) (lf 14027448519) (lf 2056439) (lf 125357211287616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21463f785490fe1 0xc0618086030611 0xbba184c0ed02a9 0x714172c2e50bfa) (w 0xb2c18242ef821e 0x43c0df82e490a7 0x215e1f2809c90ab 0x191632485f90c89)) (q (w 0x1a324c0ed05b9 0x148242cc06900da 0xbd228dc51b0bf6 0x8e4290c35903aa) (w 0x1a3436a86ef036a 0x1c342868b0d0e 0x180c304853690b7 0x217e090815490bb))) (q (q (w 0xe6a430c59b0ca1 0x114422a857f006a 0x218e30786270c7e 0x219626784c50791) (w 0x183c433c6250c7d 0x21ae30d846e90d3 0x3f40c0486d826a 0x4c4006486f82e2)) (q (w 0x1dd437248718256 0x208c2bf881c8dcb 0xc6c3dd48739042 0x19ac3214875863a) (w 0x43422a48778c4a 0x21ee2dc827c90f3 0x200c3ff857f10d1 0x21a63fc8805100e)))) (q (q (q (w 0x1da243ec77f0e5d 0x190a3b4c7530eea 0x2206334887f8c4a 0x220e406847b1011) (w 0x202a442c5490bb5 0xc12443c80d08f2 0xc5c3f148898c3a 0xc7c3dc488b8f76)) (q (w 0x1e8a445c88b062a 0x222c3d0879d0626 0x223631183049117 0x1e8a447c4cb08dd) (w 0x21d643a879d0632 0x194a43cc61710f1 0x180c174489186a6 0x225635e81269127))) (q (q (w 0xbd244bc2b10481 0xe0a134c26d04d2 0x159c3234899857e 0x227608687d09137) (w 0x15fc322489f9012 0x1a4e34986c29143 0x1f4a361c1d305e9 0x1cd2451c6110c1e)) (q (w 0x8e41e086f30ebe 0x229e16782e8914b 0xfec32748a98202 0x22ae308864287f7) (w 0x1bd611c86970de9 0xc12456c1f30601 0x18a412048af85a6 0x21b626e886c9163))))) (q (q (q (q (w 0x115235fc77b0d7d 0x1a5c36248b38c1e 0x22d62c286448d8b 0x22de3d8854f0f59) (w 0x22aa45cc35306e9 0x5c406f48bb8c4a 0x3fc45fc2d3117b 0x230e0f683009183)) (q (w 0x44c462c2cb05d1 0x1912464c60f118f 0x19d41c148cb8ace 0x132c23648cd857e) (w 0x1bce3798238919f 0x14a20bcc1790925 0x188c18348d18b36 0xb2c30882e891a7))) (q (q (w 0x4dc096800c91ab 0x23661d6880a91af 0x3246dc35305e9 0x237e08188dd81ee) (w 0x5b2470c29b06ed 0x123c27048e38206 0x65c0c8840709c3 0x239e317860a91cb)) (q (w 0x23a61e0887d0ee1 0x23b61aa88eb8b56 0x1a2a477c6250cb5 0x1c37788f18ef6) (w 0x1c478873091e7 0x1dec39848f18782 0x23de0ba849291eb 0x1a5247cc58b0a31)))) (q (q (q (w 0xb3c06f46958d2e 0x23ee168860a8d2f 0x84a453c0fd114d 0x23fe2a888fd8356) (w 0x2352480c2d10481 0x189c3054903821e 0xffc2c483c8920b 0x17aa483c5f30bda)) (q (w 0x165c484c5f304a6 0x87410045978bd6 0x18b4120490b84e6 0x243e19f8376921b) (w 0x18e2488c12108c1 0x173c31c49138ae2 0x245e08b8158922b 0x18da48cc41f09e1))) (q (q (w 0x1a2c003491b8ace 0x9cc1bf491d8d1a 0x24860b98192923f 0x248e40785691025) (w 0x18ea492c06f02b1 0x1bd43bc4927867e 0x24ae08b81549253 0xc12496c3d50c6d)) (q (w 0x24be0fd89019202 0xb9a498c0e1089d 0x7c412049338596 0x24de13f837a926b) (w 0xb7a49cc173030d 0xaf41bd493b81da 0x23ce4798238927b 0x1f92377c6ef0471)))))) (q (q (q (q (q (w 0xf0249fc7bd03ea 0x181c17647318e62 0x18ac26b88f69283 0x23fe14b88fe9287) (w 0x1e2a4a2c09304b5 0x23c0c44947883e 0x1a3434588589293 0x1a362c685188d17)) (q (w 0x1a163438685000d 0x1182343c1710325 0x135c3324859822e 0x5624a6c62b1297) (w 0x5d41e4494f823a 0x254e168833492a3 0x24a24aac6250cb9 0x194c13785ab069e))) (q (q (w 0xe5c28e49578c9e 0x256e2b4863692b3 0x11ba4aec0e902b5 0x5c40c2495f895a) (w 0x258e04980ce92c3 0x114a4b2c2bb019d 0x12d43e54967872e 0x3fc45e49698f82)) (q (w 0x1f8c0fa87ba92d7 0x34404a843492db 0x1ec066496f8196 0x25ce08b816492e3) (w 0x182a4bac1750309 0x18e2198c3330662 0x1d6a199c5710686 0x12fc3adc3c110fa)))) (q (q (q (w 0x25c6047897090fb 0x2d24bbc62d0cc9 0xa541bb497984ee 0x64c205895092f7) (w 0x13da4bec865032e 0x159c2eb497f87fe 0x17cc1ef85ec9303 0x261605480d09307)) (q (w 0x6224c3c59b0c9d 0x16fc12049898126 0x188c0a084709317 0x188c264865e931b) (w 0x2646037878a931f 0x147a4c9c4d10cbd 0x1dfc38d4995870a 0xb340e782e68e37))) (q (q (w 0x68c172423d847a 0x266620485c6932f 0x266e2d285a71149 0x13f24cec5010a6d) (w 0x131c27e499f8996 0x130427c44fd884e 0x9cc09b82029343 0x18e24d1c303060a)) (q (w 0xe7c29f49a58ad2 0x15a428749a78b32 0x74c08b83069353 0x5ac01381689357) (w 0x26be08282e4935b 0xba24d8c0a904f9 0x7ec18149b38c0e 0x26de2cc864e936b))))) (q (q (q (q (w 0xc0a4dcc1730669 0x11d423749bb8c3a 0x9c01482e4937b 0x263e338898e937f) (w 0x20424e0c1730309 0x15fc32049c38a9a 0x20842cd881e938b 0x272602a853a938f)) (q (w 0x115a4e5c4ad032d 0x182417349cd821a 0x185c4e649cf8bf6 0x27461ef84fe939b) (w 0x20fa34ac695000d 0xc1a4e9c5550aa6 0xa643cd49d583fe 0x2a40cb49d7909a))) (q (q (w 0x18540e582ea93b3 0x277613c830293b7 0x214a4efc4270be5 0x132443549e18c42) (w 0x27962cd85d693c7 0x65a4f3c5990cc9 0x6224f4c30104ee 0x187442949eb805e)) (q (w 0x27be486865c93db 0x27c602980570195 0x27ce40982990f15 0x24324fac5010a69) (w 0x16e6331865f0b72 0xe3c1e088f50e39 0x204a47ac5690ade 0x4cc44449f78aaa)))) (q (q (q (w 0x18642dc49f98596 0x27f6302851e93f7 0x198a4ffc90d0cbd 0x73a330c6610bfe) (w 0x215a331c02f04aa 0x15c4bc48578062 0x27b618689ec92f3 0x23e24fcc31113f1)) (q (w 0x183434648f98c1a 0x256630989588d1b 0xfea497c621125d 0x1a440034a018976) (w 0x1a2634480068d23 0x8e2003c68f000d 0x1bb411c468f8dd6 0x8e637882388dd7))) (q (q (w 0xf02376c72d0781 0x1ccc1e046f18e5e 0x1cbe39a83c08e5b 0x110a1e0c7370781) (w 0x1d1c22147338e96 0x1cde3a484428e6b 0x110a3a3c74d0885 0x1df435444438e8a)) (q (w 0x1aee3be86ba8d53 0x1c9236fc77d0dbd 0x1df43ac47258efa 0x1d263be876e8e8b) (w 0x1bb2347c77d0d1d 0x1df422146ed8efa 0x1a8e3bf86a28887 0x1b5a359c77f0d65))))))) (q (q (q (q (q (q (w 0x1dfc3b246d78efe 0x1a263bf86888e97 0x1bc2375c77f0dd5 0x1dec34d46f18efe) (w 0x1ad63bd86b48d37 0x1b8a36cc77b0db1 0x1dec38e46e38ef6 0x1c9e3bd87268e3b)) (q (w 0x1c7a39ac77b0e69 0x1dd4352471f8eea 0x1bf63ba86fc8d4b 0x1a39fc7750e7d) (w 0x1dd411c40078eea 0x1cb63ba872c8473 0x1a9a34ec75f0d39 0x1d7c35646a78ebe))) (q (q (w 0x1ae63af86b88d5b 0x1c82368c75f0da1 0x1d7c39447218ebe 0x1d063af87408e53) (w 0x1d723a6c75f0ea9 0x1d7c34847558ebe 0x1cbe3af872e8d23 0x1c52399c75f0e65)) (q (w 0x1c5c35747158e2e 0x1b7638b86dc8d5f 0x1ba2365c7170d95 0x1c5c34f46e98e2e) (w 0x1c2e38b870a8d3f 0x1c02369c7170da5 0x24bc18047018e2e 0xf161e288628e2f)))) (q (q (q (w 0x143a3acc1ab05bd 0x6ac16d475d8356 0x1d962a9880e8ebf 0x7d43b7c6210a75) (w 0x160421685ea8eeb 0x1dee1ea88a48bd7 0x1df63ee859b0fb5 0x1f623bfc29b06e9)) (q (w 0x21323ecc7dd0a9e 0x1fc2431c8430a9e 0x203a497c7ed0a9e 0x153c4104a038a9e) (w 0x153c4224a05903a 0x1bc10c4a078a8a 0xe1422c4a098532 0x14fc2cc86509417))) (q (q (w 0xcc1734a0d8c0a 0x8f611e82cd141f 0x622508c7190719 0x28561728a138cc6) (w 0x285e21e843b11e1 0x229250cc41b09e5 0x94c4584a1b865a 0x23ca458c6450c86)) (q (w 0x197a50ec1d703ba 0x16642eb4a1f8c4a 0x288643389550ace 0xba40198257039d) (w 0x1914321860705ce 0x68c0e982129447 0x289616589330606 0x289e34787030691))))) (q (q (q (q (w 0x8f6166823d05d1 0x28a615b82ab0481 0x902515c1191239 0x76c2954a2d8126) (w 0x14fa518c59b145f 0x69c3794a338b8e 0xd6417983570426 0x28de2588652946b)) (q (w 0x28e620b841b0781 0x177425b856b0781 0x28d451b8a3909e2 0x1a408c86950d22) (w 0x28d60ad815500da 0xd5c37980d90d21 0x6b40ec81d505ee 0x53410c8217034e))) (q (q (w 0xbcc0ab4a3b82a6 0x3f40064a3d842e 0x13b424383c0947f 0x29061ab864d0dea) (w 0x290e27485d10c9d 0xbb42c986070c8d 0x6243318093012a 0x15ac2ea4a458c22)) (q (w 0x12c4326872f148f 0x1bcc52184ed096e 0x3845224a4386ae 0x1952524c5c9040a) (w 0xbea2e8c4e90ba2 0xf22525c157041a 0x12c43274a4d8156 0x1c3608128949f)))) (q (q (q (w 0x294e44d85dc94a3 0x2956375870d06c9 0x18a452bc2cd1371 0x296e1bf8a2914b3) (w 0x29760ac82f3042d 0x186c5104a5f80de 0x173c103850a9443 0xbd440e85c9140a)) (q (w 0x176c32684f094c3 0x299614b837694c7 0x299e20b841b142d 0x15b42b585a11481) (w 0x1a453385dd0bb6 0xd6451d8a3d00da 0x290621d8a389477 0x1a45334a698dea))) (q (q (w 0x76450b4a6b80da 0x85c51e801d14db 0x105c20d8a6b0432 0x9040fe806094df) (w 0x18c05181450766 0x1bd451e800d0486 0x18a4070810f01fa 0x12543238a450782)) (q (w 0x193441e84ed0936 0x176c2b3859b0b42 0x28ec3c98a6f0bba 0x66c30885c9040a) (w 0x23ca538c35706b2 0x69c0d681d901ca 0x28f610c8217147a 0x29ce31384d511ed)))))) (q (q (q (q (q (w 0x5c4167813f01bd 0x5fc4f84a7581fa 0xc3453887e494ef 0x29ee514878694f3) (w 0x29f653d86231449 0x29e411e837b14e2 0x29e630882050336 0x3ac53fc069142d)) (q (w 0xd5c1ac8a35147a 0x28d6531841b082e 0x2a060478a750019 0x1e4c06980d10146) (w 0x298c20f8415146a 0x28a2541ca5d00c6 0x2a0c3c98379047a 0x107c3088205146a))) (q (q (w 0x2942541ca7914c6 0x85c07580e5008e 0x32542c15b02b2 0x34c068808f0146) (w 0x105453a8a8500c6 0x8f453e4a8794c6 0x1e1a53ec20506f2 0x107c1bd8a87061a)) (q (w 0x298c20f8a7d14c6 0x202453c8a830c22 0x29f6335881694f3 0x2892541c0a70791) (w 0x29f2512c623061a 0x53417b4a7994f2 0x2a262748652950f 0x2a2e0d6856b11e1)))) (q (q (q (w 0x2a36397876b0af9 0x2a3424d83d5089d 0x2a1c0ab81191516 0x86410b824d03b2) (w 0x54417b4a8b8c66 0x176c2d08a8b151f 0x2a2e51b8a890bba 0x86410b81ad14d9)) (q (w 0x29fe0368a7e94db 0x3ac072811d0d29 0x552548c15b02b2 0x1a52549c11901ca) (w 0x2a4454ac06d00d2 0x12dc1e04a979526 0x28e427984f10936 0x28dc54dca971533))) (q (q (w 0x2a7e08c82f6953b 0x85c0d681d90d2a 0x2a5654f8a950432 0xcba545ca8b1539) (w 0xd2c0028a9d82de 0x1ba438586f503d6 0x28dc2b583c10d96 0x28943f646cb849a)) (q (w 0x8643658216944b 0x168c512856b14fe 0x17742ed859b0b42 0x184431982d71512) (w 0x51c18246cb86ce 0x188c165830d144b 0x2a8e06d81549543 0x1b4034869501ca))))) (q (q (q (q (w 0x1b2c51b8a99150a 0x202453c86cb9516 0xefc1a58a9c94f3 0x16bc38486f30d92) (w 0x7640ea8691000e 0x86410b81ad03b6 0x1de454f863305ae 0x29e453e46c9952a)) (q (w 0x28d651d8a3494f3 0xcc0e7825106f5 0xb2c186893305d2 0x81451a8a3b8fd2) (w 0x2a2c51d4a359052 0x81453c8831146a 0x28ee33588090c22 0x106c20b8a7f14b9))) (q (q (w 0x29ea53cca7114c6 0xdf41bf830d14b2 0x12c42774a598336 0x29fc5424a95892a) (w 0x106c54ec41714ff 0x29e452c8a63154b 0x15544048a3b0d96 0x84c4d581548d97)) (q (w 0x298e186837c9357 0x1b2c51a8a8b0fd2 0x15544048a3b0c22 0x28d626e8a1e8d97) (w 0x296c3cd4a798c36 0x2aa630d8a1e954f 0xd8a555c8cb0bb9 0x2a9a1afc35f046e)))) (q (q (q (w 0x113a1b1c6111442 0x2a1c5338a218042 0x29ac10c821703b2 0x2a5c5204a6789d6) (w 0x2aac20f83629483 0xd8c43f883086c7 0x155451d86110d96 0x19942cc85da86c7)) (q (w 0x2a3c36446cb94de 0x299c2ee85db0ada 0x674312864b0d96 0x85c53585da8d93) (w 0xc2c33281d30b32 0x1b243f182cb028e 0x1fec3ff861b09ba 0x29fa364c625033a))) (q (q (w 0x1b2e20b841b1482 0x184431286c914a6 0x1b262aa880906c6 0x285a51dca711515) (w 0x17742ed856b0b42 0x85c009806914d6 0x74c1854a418426 0xb2c0a38a4114cf)) (q (w 0x201c51d87e30c46 0x28ee0ce87fb0ffe 0x1a0451d86cb1555 0x15542e484e30d92) (w 0x190a1b1c3631012 0x28c0cb46c98c52 0x28ee24d8a188d97 0x1164522825910ad)))))))) (q (q (q (q (q (q (q (w 0x184408986470312 0x172410286071483 0x62433182ec94d7 0x29ac538c6110226) (w 0x44c5224a6b840a 0x29fe32684ec948b 0x2906520860714e1 0x73a538c66b14f1)) (q (w 0x6b41c64a8b84a2 0xd8a547c5090a16 0x3844d5436394d6 0xc3449982e90346) (w 0x1bb43a784a89357 0x188c16589aa954f 0xbb401b839a9357 0x191422c860707c6))) (q (q (w 0x2ab630881130c86 0xd4452e868b0ddd 0x2abe0ed852c8d17 0x1844558c11308a9) (w 0x2ad628385dc9567 0xf0455bc5a10c9d 0x1bd424d849509ce 0x11ba521c3571486)) (q (w 0x54410a4ab9822e 0x292c52489f29577 0x12b42e4846f022e 0x194c24188110c3e) (w 0x138c0a58a311486 0x292e2aa828f0506 0x17462e8835714d1 0xf042be85a10ba9)))) (q (q (q (w 0x29a63b6849b092a 0x247455ec1d905f1 0x113c07580e5029a 0x193439785d507aa) (w 0x29a427684b1096e 0xd5c37a86f30dde 0x2afe241846e94d3 0xbd40ed883d0c3e)) (q (w 0x194c25682f7022e 0x52c52585d114d2 0xa3c141863309c6 0x19ac1bf45d18aaa) (w 0x29a63358a1e9497 0x1fdc4f9866b14b5 0x174414b85c9102e 0x1b2e0a286ca8ba3))) (q (q (w 0x2b0605180930195 0x1f92561c30d0609 0x2b1e3fb8ac59542 0x2b263ff8aa10fd9) (w 0x17462e88297158d 0x285a563c30d06f5 0x47422783870716 0x194c17b84e7096e)) (q (w 0xa3c1418a431492 0x290c52588309487 0x1fec3c78ac70fd2 0x9fc2aa85d11052) (w 0x20241b182970532 0x9fc56387e48ba3 0x292614b8a438fee 0x292e5638a4b0fe9))))) (q (q (q (q (w 0x205a54dca951535 0x1fdc54d861110ee 0x20241b18a49052e 0x47451543638ba2) (w 0x6b4515c2f90ba3 0x166c2ea4a49842a 0xd8e53583629537 0xdfa535c49d0c6d)) (q (w 0x192c33d8acb84fe 0x13ca566c4e30b92 0x15a45354acf893a 0x20143ff87f915a3) (w 0x2b3614b8acd15a7 0x2b5634787030689 0xc343f98ad10fd9 0x2b5e1b1827f06f6))) (q (q (w 0x9fc56b8ac70fcd 0x2b661968ad495af 0x62256dc2f70c76 0x28c0068a81021e) (w 0x2b6a56eca75032e 0x210c26e8add022e 0x205424e8ad10f26 0xa0c14b829905ae)) (q (w 0x2b644d24adf851e 0x18dc27585d514c2 0xa3c14182970aaa 0x286a56cc81d0ad2) (w 0x13c42ea8a6107ee 0x286e14782830aaa 0x143c0ad801f1239 0xbd4103820d03b2)))) (q (q (q (w 0x1cc437a832d153e 0x269450d84171472 0x2b6431b849f092e 0x2b7c411881d0ad2) (w 0xa0c2aa82d715ae 0x2b4c1b18acd051e 0x2afa50dc363052e 0x20f430f82f7022e)) (q (w 0x13b42cd84ad0c9a 0xd9c56484e30bb6 0x29845378a8894c3 0x2b44564849d0296) (w 0x32a530c3670aaa 0x604176818b0052 0x5140068a81021e 0x28a42fc860715ba))) (q (q (w 0x186c53a89770cca 0x8e43884a6f89ba 0xcb4544c3611503 0x175c2e48922957f) (w 0x29844218a6f0b32 0x66c40a8ad10f26 0x2a843f94a618aaa 0x176c1fb84f094df)) (q (w 0x10ec566ca390782 0x28ec5378ad3952e 0x2b445698ac894df 0x29bc24e84f30836) (w 0x155450d836314c2 0x13ca530c80906ce 0x69c2854a6f953a 0x2b3438583490ada)))))) (q (q (q (q (q (w 0x28ec16b8a6f092a 0xdd451d832d15a6 0x2104402819d06ee 0x67456887fe94df) (w 0x2a9655284f2953b 0xd045528a930d15 0x1ffc1bb83750672 0x29bc24e8a9d15a2)) (q (w 0x18dc24b8acc8d17 0xd0420d826f0dea 0xdd42ee85d70672 0x1fe42b4819d06ee) (w 0x29843458823103a 0x1a2e2aa83631436 0x286e1f280310735 0x44c530c18908b2))) (q (q (w 0xcb43284a6f8c2e 0x1cbc43e86f3153b 0x1a2e537868a954b 0x864287806d0719) (w 0x2b3626d846c9593 0x2062568c61b0cc9 0x15a431b849d14de 0xd8c345882f1052)) (q (w 0x984132865086c7 0x98413286548d17 0x219e335886695a7 0x15ec3b1843b0dd9) (w 0x13cc27783d107de 0x1bb454a8a4a95af 0x108c39c8743152e 0x19d45544a4b84fe)))) (q (q (q (w 0x1bc225815a95b3 0x292e1f783871496 0xc9a56ec6f10e75 0x2b7e17282ed0596) (w 0x1a40ac80470429 0x2b8e3338aa895c3 0x296a572c66f06fd 0x66c409878b0cea)) (q (w 0x15ec3a586f894b7 0x9241e88ae78546 0x67452d87f695d3 0x1d8c2bd4a5b902a) (w 0x9241e88aeb8dda 0x13cc525850895db 0x2a5440b4a4b89de 0xfbc2b38aed10ce))) (q (q (w 0x184452584f309de 0x292e1248ad690cf 0x2b7454a8ae3102d 0x219c3fb82950846) (w 0xfbc1c38813095a 0x292c28484f309de 0x219e1b18a5b102a 0x2082525c06d0429)) (q (w 0x19d41bf4a5b9482 0x9fc1028a5b15af 0x296c53787f894b7 0x9245754a5b833a) (w 0x2bc62d5864e95df 0xa8c579c68f0ded 0x2bde00f850e95eb 0x219c1b18a5b1029))))) (q (q (q (q (w 0x2be656e842294b7 0x2ba457c83cd0a11 0x15ea57dc3670d16 0x1a543914afd8492) (w 0x2c0600f8aff871a 0x2c0428781ad11e1 0x2bae06b811d15d6 0x2c0e165830d05d1)) (q (w 0x3d2575c4b115d5 0x23ba582c6850d62 0x187c2d88b078cce 0x2c263f887ef0fea) (w 0x2c2e0ac820d05f1 0x2a3a586c01f02b5 0x1cec38d874b15fa 0xfbc57c4b0f8846))) (q (q (w 0x12c41f78afa9623 0x56457587e495f7 0x1bc146841d02b6 0xa361f78aa115f6) (w 0x1422575c3ef161d 0x2bac57dc3cd07a2 0x27cc56c881695d7 0x13cc1468aeb016e)) (q (w 0x1fda146c4ef095a 0x2bec5874ad9852a 0x219c1b1828d15b2 0x296c27984ef07de) (w 0x5240a0800c851b 0xa36146881490cf 0x15cc15187010781 0x12dc31b868b048e)))) (q (q (q (w 0x1fc2380c63b0962 0xdec18687f515ca 0xbea52dc19d0fee 0x2b6c575c26104be) (w 0x1be412f82a295b7 0xe2c2838689042a 0x53408c811d089e 0x18dc1248adb02a2)) (q (w 0xb5c3808adb94b6 0x2c4e0cd819d04fe 0x15cc58ac48b10f9 0x2c6613082f4962f) (w 0x18ec55f8a9f0885 0x2c6e12482a30dee 0x2c76130825f05e9 0x18dc58b83bf1636))) (q (q (w 0x66c589870114b6 0x13ca589c27f033a 0x18dc2b984b11622 0x2a9429685aa9623) (w 0x39409480470092 0x2c44037815b02b2 0x1b0431d82470d16 0x12c439787770e5a)) (q (w 0x13cc1f786370ae6 0x13cc1f783c1152e 0x2a5e31b85730962 0x91c34583391149) (w 0x2c463968736954b 0x1bc0ad815901ae 0x15cc54b8aa50e02 0xd8c31d84b10c6e))))))) (q (q (q (q (q (q (w 0x108a380c4f307de 0x1bfc3a086370ae6 0x91c31e4a978546 0x108a58bc575154b) (w 0x18ec1a287070e7e 0x15cc1c38508963f 0x1bcc3a084229643 0x2c9619c863a9647)) (q (w 0x13cc1f78b17152d 0xfbc16b8b1e952f 0x15cc31b4b1f89e6 0x2a5c11b8b1e964f) (w 0x2a5e5898b27162e 0x13cc59383ef1645 0x2c5c54b8281164a 0x2b944094a979626))) (q (q (w 0x2a5c56c8b1f902e 0x9fc1b18b130e02 0xcb457a4701851a 0x2a5e31d865315a6) (w 0x2b6a56cc4dd100d 0x66c0ce827f05ae 0x108c1df8b1a95b7 0xa8c31b86ff0e82)) (q (w 0x66c0ce8b1d162e 0x2a5c56d8a5b164e 0x13bc276819d0336 0xd8c1468b170e02) (w 0x2c243f9428d84fe 0x2a5e024852c8e03 0x2b6e132825f0a55 0x56a584c5b1108d)))) (q (q (q (w 0x285a589c06d01d6 0xb9258bc44f070e 0xfdc2944b1b861a 0x1b45864b2387e6) (w 0x56406b8694961b 0x2ca610781ad02b6 0x201a54bc047152d 0xe32595c80514f2)) (q (w 0xf4457e4b2d879a 0x1c8c596850f165f 0x2cc648e86950ece 0x17ca599c4dd109d) (w 0x6b457b4b358b62 0x1a145948a4a95ef 0xbb2525c7630eda 0x2c6c4028b378c22))) (q (q (w 0x18444994b1b8596 0x38458d4b39861a 0x27b44274b1b82b6 0xef42114b399672) (w 0x184443b4b3b877e 0x2cf63f987e30fea 0x1fcc3f186750fe1 0x68c1078b1a967f)) (q (w 0xf4c1eb850e9683 0x2d1607284a89687 0x1cc4396891d0ea6 0x2d0c577850a968f) (w 0x12142738b411693 0x3642214b41896e 0x55c5a5c449090e 0x7e451689f0969b))))) (q (q (q (q (w 0x29d456f810f001a 0xc3440287890c22 0x2d3408b88530616 0xa8c57a86f70656) (w 0x52c0d18245041e 0xb2c311827f040a 0x92457349f195a6 0x188c0a3830a95cf)) (q (w 0x142a5a7c2cb169b 0x27c4573cb4315ce 0x27c656983630336 0xa8c0ad8b4b0ded) (w 0x142c5698245041e 0x2d462788ad315d2 0x2c6a5a9c61115bd 0x299c10a4b1b80de))) (q (q (w 0x56408b8b1b0346 0x2d044f88b5100de 0xa3459f86230596 0x4643444b3f86c6) (w 0x56437c8b55823a 0x91410781ad0546 0x3041ec808c96af 0x1a1435586a10142)) (q (w 0x56408e81190d12 0x91410781ad16ae 0x139424284b71692 0x81c17c43d989ce) (w 0x6b415186f916aa 0x1c7c1c646a1848a 0x2b9a355c4a90ea6 0x1a86345819b0d42)))) (q (q (q (w 0x1a2c5748b570a15 0x2a3c22685088e3f 0x2ca45258723165e 0x28da547c3cf040e) (w 0x2a3c10a8b4905e6 0x56c08e8119151f 0x1c7c037841902b2 0x1a2c1ec86a109e2)) (q (w 0x1c7e1468363167e 0x27c43f98a590fc5 0x139c38f83630d42 0xdfc3f146a1851a) (w 0xf624f8c27f1682 0x190a1ecc9f10d16 0x184417689f18c0e 0x38458d87f314b3))) (q (q (w 0x2cc2574c06f02b6 0x2c6e57b850f089a 0x2cbc3b186bb0251 0x2ba40d18ae11636) (w 0x1bc0ac815b01ae 0x1aec08e8a8e8d77 0x10640ac815b01ae 0xf642788b5100de)) (q (w 0x1a8438f828d06c6 0x1a861eb8aee87b3 0x83c0ad80e115bd 0xd9c102814b0346) (w 0x142c30886bb833a 0xd8c24284b70d42 0x1db238fc3d9051a 0x3d2547cafd0dea)))))) (q (q (q (q (q (w 0xd3c51b4ae9892a 0x2c6e2858a8f0d42 0x2c6c594c3f10c9d 0x1c7c27886bb079e) (w 0x67414683630c22 0xf661ec828b0502 0x205235dc34f0ca5 0x19ac40143d987b2)) (q (w 0x19d4426471f8cce 0x21f238fc71f100e 0x292452d4b1b890a 0x66c13f82a30df6) (w 0x2c74103820f048a 0xbe237dc27f14b6 0x292615186f916aa 0x14221d5c3ab07f9))) (q (q (w 0x213a58ec3d307ae 0x1c7c42588050cde 0x97c55d8aea8e3f 0x66c52d86fb15ce) (w 0xd8c1ec828d04fe 0x2cf45508b2a8df7 0x22ec4034abb8e3e 0x2cf459c880515cf)) (q (w 0x126c5824b2f8e3e 0x1c35b8ae90782 0x56c08c811d0d2a 0x245c5974b3182b2) (w 0x2cbe2d88660922f 0x212c42788471666 0x19842cc8a2e9673 0x29644278b331672)))) (q (q (q (w 0x83c48b815b01c2 0x208a48bc71f0346 0x11343554b3d8c2e 0xcbc385834a8d57) (w 0x92457e8a8f0eda 0x2cc45a48af70912 0xbcc12f815b1686 0x2bfa1a5cb0b042a)) (q (w 0x1d9c57e850f089a 0x4645a18ae1123a 0x12a2244c15b1616 0x2c4c57b8afd0ed2) (w 0x56c1a583bf0912 0x142a1a5cb4305ae 0x834525848995fa 0x2d0c58581190696))) (q (q (w 0x1bec48b8abb15c2 0xd2e1b1828d07b2 0xb2c0708b371029 0x2ba437846fb8e02) (w 0x1ace211873b0d66 0x1c02385c36716a5 0x1bea380c7f509ba 0x294454b870b1666)) (q (w 0x8140a580d701c2 0x6b40d183d906c6 0x674107815902b6 0x2d0c58d46fb8696) (w 0xe3457e850e8e17 0x39439d871b0e96 0x1c2c27886b30846 0x56403681551686))))) (q (q (q (q (w 0x292c3a68b448d67 0x1aac2878afd0ed6 0x1b410686b3077e 0x2d0c570815902aa) (w 0x2cb424a86f08d67 0x1c6c3a58afd0a1e 0x1da65a184230e76 0x122634a876d0911)) (q (w 0x13c248bc15b01ae 0x204a385c70b0ed2 0x205440b87698cce 0x2a3e43f88169497) (w 0x14b45258b390c22 0x205a55dc3f31497 0xfb45254ae989ba 0x8343858abb09e2))) (q (q (w 0x1acc5a18ae1122e 0x83616b819d052a 0x834385cb0d0a19 0xf6414683630df6) (w 0x28d2106c34b033a 0x1bba37dc61b0cce 0x3841724917869a 0x28d60d1820f02b6)) (q (w 0x13c2244cb430911 0x12a41df8485161e 0x143c57e876b0e9a 0x4642448b13161a) (w 0x28d45708b430d66 0x52c10682f1064e 0xa341b1820505ae 0xa540ce836707b2)))) (q (q (q (w 0x36c0ab420d8696 0xa8c37b84431696 0x1a2c24b849d0336 0x1064578434b848a) (w 0x23415180c109ca 0x1adc3a486a50dfa 0x3d40218a970d62 0x5640ad80d7160a)) (q (w 0x91410781ad0696 0x10e345849f093a 0x56c06b870b1609 0x13c21a5cae102b2) (w 0x18e21ecc4b71652 0x194a244c575048e 0x290c57a86a586ae 0x1ace345819b09ce))) (q (q (w 0x1bdc151806f0695 0x10c35983d90dda 0x125c24f849d05ae 0x1ac2021c4890d16) (w 0x56c06b80f50dda 0xa8e10781ad02b2 0x18d41a5c34f06e5 0xf64151850b114a)) (q (w 0x127416b8043033a 0x12243458497093e 0x1cac1d583c08087 0x2b6c54f811d0d2a) (w 0x984132826315d6 0x13ac2738a5b1492 0x125c24f827f0336 0x6b410382450086))))))))) (q (q (q (q (q (q (q (q (w 0x205c4f687e484c7 0xeae26e87f48547 0x1fda244c2cb1585 0x35c582811d0546) (w 0x98c0ac815b022e 0x83c24e804305ae 0x110c3584263835a 0x5640ad80d701ea)) (q (w 0x83c0d68263033a 0x3d624e849705ae 0x32131c1ff1021 0x43c00642a3806e) (w 0x2b8406d8a508d67 0x1ade0ce870b033a 0x55403680d91609 0x127416b86b702b2))) (q (q (w 0x143235bc19d15c2 0xdca385c11915fe 0x85428782f30c6a 0x2c2c385806d161a) (w 0x127c0ce8ae10d6e 0xa3410680f5093a 0x2c7c3fb40f586c6 0x83402180f504fe)) (q (w 0x10e4078363051a 0x253a07ac1010019 0x7410a420d80d2 0x1ade1248aa4851b) (w 0x1bac38683d906c9 0xdd4196870b914a 0x44c241474986ee 0x253e2fc8adf10d6)))) (q (q (q (w 0x197c33285b10d05 0x98c101894f13db 0x186c3f282cb0616 0x21f41f9852d102e) (w 0x16c43324a35895a 0xc2c1318203129e 0x186c26e87e50596 0x253e0898ade84c7)) (q (w 0x204a521c8250c2e 0xfb42968a4304c6 0x1bc51a84f115f2 0x99c10982170346) (w 0x45c3a4825d06aa 0xd9c10284e30296 0x14b4131474986ea 0x185c57c83ed1042))) (q (q (w 0x290c51a8adf09e2 0x99c10981470346 0x1f94385825d06aa 0x5640aa806f01c2) (w 0x814271814b0e92 0x18cc1ba832d06ce 0x127c24b83770682 0x1c2e127850a84c7)) (q (w 0xcb45134749834e 0xddc3a4837506ee 0x6b40368218946b 0x121459d84f09487) (w 0xf3c25f84f09493 0x1d3452484a90776 0x1c1c38487450e7e 0x1bc39fc3490e06))))) (q (q (q (q (w 0x8cc1aa8267042e 0xddc1ba832d05ae 0x98e16b8263146a 0x4643a2c20905f1) (w 0x1bcc38c86911592 0x18d41a08a430d1e 0x29243554a35893e 0xbcc38d81550e76)) (q (w 0x84c2878b431592 0x1cfc52181a7049e 0xd441a9806f146a 0xb5c131820d14ba) (w 0x98e1bb8375065a 0x12741968749144d 0x7fc35946ab85ae 0x2b7c3218667108a))) (q (q (w 0x205c40a86110c4a 0x3940aa81170616 0x1a1431182cb01aa 0x1c0c03481a30e02) (w 0xd2454282130a56 0x8cc137835504ce 0x81416b814b0d56 0xddc1ba832d06ce)) (q (w 0x10c131849d1486 0x11340aa46ab86c6 0x93c109850f05e6 0x1c3838349034e) (w 0x12743558a93041a 0xdd41968a4304c6 0x10c1b182d706ee 0x11363088b3c84c7)))) (q (q (q (w 0x2022244c6230911 0xf6439846ab94de 0x205443b88170d67 0x201438f8ae68e03) (w 0x205430889aa8e37 0x98c02187f70fca 0x1c6a39fc6ab093a 0x1ace106891d0d66)) (q (w 0x2a4c106891d0e01 0x184440a47019626 0x2c4c54986b30e02 0x127424d84950e7e) (w 0x98e1b182630d56 0x1162359c19d0fed 0x284c56f47018226 0x1cfe161837e8e37))) (q (q (w 0x204c3c587498cea 0x127435989ab902a 0xd8c131819b0d56 0x28d6256846c84c7) (w 0x108c072891d0e79 0x2926034806f162e 0x28d608b839f1469 0x56410b8047142d)) (q (w 0x2bec1f78b131492 0x10c1b184f309de 0x2fa524c6ab04c6 0x12dc32940bf8142) (w 0x296c5a78a7a9497 0xcac19682f71496 0x1c14109834503a6 0x18ec48e824f0a0e)))))) (q (q (q (q (q (w 0x2c5c227843d0c6e 0xb5c034815302a2 0x296e521819b033a 0x18ec525832d1479) (w 0x754572881714da 0x204c3c58ac50586 0x66c52d82171642 0x1aac359819b1356)) (q (w 0x98c02183631492 0x98e15782408087 0xd8e055842b019d 0x10ac2d983ad0825) (w 0x32355c4db0156 0x199c43f49ab828a 0x203a524c611147b 0xf4431b40438086))) (q (q (w 0x16e415c837e94b7 0x1dac2bc4a5d8cde 0x1de42d54a6d8e5e 0x2a1624e84ee94f7) (w 0x10e40587650085 0xd2a549c26f06e9 0xa2c379434b8672 0xd541ba4aa58502)) (q (w 0x16d40fd85369577 0x2b1626f83c89587 0x2b52564c1131605 0x1992570c35706b2) (w 0x199c32f4ae78c0a 0x1aec4524af18c4a 0x2bfe314864695fb 0x27ba585c66f0b71)))) (q (q (q (w 0x27be33782b9055a 0x14b2564c6171591 0x76c2a38a2f07ea 0x2c3e39583a6961b) (w 0x190258dc08f019d 0x69c2874b1f8c52 0x196c30285349663 0x12dc258872e966f)) (q (w 0x12dc25887309673 0x12fe24284be9677 0xf2259ec5990ca9 0x2d0626a8b3f89b6) (w 0x19925a2c1471111 0x10742794b498812 0xae415682409697 0x2d4630382ea969f))) (q (q (w 0x2d4e08b839f08e5 0x6025aac49d0fe5 0xdda5abc2ed0cc6 0xd4c17b4b598682) (w 0x283e50782e896b7 0x6222cbc5b70b2d 0x2a40674b5d812a 0x44c1744b5f855e)) (q (w 0x2d8e05180ca96c3 0x2d963e2830f0fd9 0xbb2575caeb06e9 0x2b6c1ba4b678226) (w 0xad4154824096d3 0x2db61f1839a96d7 0xe9a591cb2309e1 0x1c843b54b6f8096))))) (q (q (q (q (w 0xbd2390c579071e 0xbe25b8c35103c2 0x1a442e88b7383c6 0x14a25bac6f30dde) (w 0x2c8c5bbc3f107da 0x2de614883769647 0x113a5bdc4d308d5 0x18e25bec38b01d6)) (q (w 0x10241dc4b7f867e 0x1a3c3b185789703 0x2e161a983729707 0xdf25c3c4c50325) (w 0x5c40064b898cee 0x275631089d49717 0x27ba5c6c67106f9 0xee24f7c6190b62))) (q (q (w 0x4d44474b8f80aa 0x14c4e4488f88f2 0x2e462c0851a9393 0x2e4e3e2854f0f91) (w 0xdf25cac1f90601 0x1d40064b978cea 0x2e6e20f85dc9733 0xee25cec41f09e5)) (q (w 0x325cfc46f080e 0x9d41624ba180f6 0x2e8e0f0852a858b 0x2e960b4805102d9) (w 0xe3e3428719071d 0x191a5d3c09301a5 0x15244f24ba98b1a 0xade15b837a9757)))) (q (q (q (w 0x14625d6c61705d1 0x18ea5d7c583038e 0x140428c4bb1893a 0x40c03d81649767) (w 0x2ede0a1800c976b 0x16c1014bb9827a 0xff650083fc9777 0x142a500ca2906f5)) (q (w 0x11d422a4bbd8346 0x2f0602b8196977f 0x142a5e1c14908e1 0x43c51f4bc58a86) (w 0x2f260c68182978f 0x2f2e1a086b706ed 0x269244cc3191131 0xd422a4bcd867e))) (q (q (w 0xb3c1514bcf88a2 0x5525e8c2e505d2 0x2f4422c4bd3833a 0x245648a865097ab) (w 0x19845ebc27b032d 0x21e623d887897b3 0x65a5edc33d06ed 0x16c432d4bdd8166)) (q (w 0x11dc4364bdf8c32 0x25fe263897e97c3 0x16dc5f1c4cd0cc1 0x2f9e30f847097cb) (w 0x11625f4c5bd0a7d 0x133c5ee4beb8a2a 0x2fb6268866097bb 0x2fbe2db84df0cc1))))))) (q (q (q (q (q (q (w 0x6d25f8c60f0c8d 0x162c3234bf38db2 0x11bc203847097eb 0x2fe60ce84ee97ef) (w 0xdd25fdc08102c9 0x1742374bfd852a 0xebc2364bff88d6 0x300e19f86489803)) (q (w 0x14d40fe840d0b8d 0x5142394c058a76 0x30262bf8518980f 0x302e2bf85850735) (w 0x2242606c131032d 0x41c0b34c0f896a 0x304e0cd89189823 0x115260ac3af08e5))) (q (q (w 0x11dc60bc60f020e 0x30460988c109833 0x271260dc41509d9 0x159c5f849c58c1a) (w 0x307e0588196983b 0x1912610c5ff17fd 0xafc2fa49d193a2 0x309601881829847)) (q (w 0x1a5a613c06f02b5 0x2c7a614c12f01f2 0x4e46004b1f8afe 0x1652615c4c71803) (w 0x140428e4c2d84b2 0x30c633b8642985f 0x30ce08b806302cd 0x21da61ac35306e1)))) (q (q (q (w 0x2ffc0064c378c1e 0x183c1ee84509873 0x244e1a089129877 0xb6a61ec2970bb5) (w 0x2540694c3f867e 0x100c2f64c418862 0x311635a87049887 0x1582623c5bb0bd9)) (q (w 0x16dc2f94c49840a 0x313609a81669897 0x1152627c3b908d5 0x1dfa628c10d08ee) (w 0x13542374c53833e 0x315e33988a098ab 0x2e5a62cc6230615 0x199c31f4c5b862a))) (q (q (w 0x317630686250afe 0x114262fc61d0cc9 0x7d41834c618c1e 0x3196311846e98c7) (w 0x319e165861505d5 0x18540e080f905d5 0x31ae37181ea98d3 0xcd2636c61d0615)) (q (w 0x704633417d82fa 0xcfc1b94c6f861e 0xf0c213859698e3 0x243452b45978cda) (w 0xaec1578c738482 0x31de30f846e98eb 0xb9a2e3c2750b8d 0x225a63cc1c1059a))))) (q (q (q (q (w 0x18841814897854a 0x31f630c853498f7 0x31fe1eb84850781 0x229247dc62111f5) (w 0x732640c35706b2 0x9ac0f24c83806e 0x1dd2642c5290a5a 0x19d43224c878a02)) (q (w 0x2bfe57f82409913 0xbda645c1010d2d 0x186c5bd4c8d8242 0x323e1a1863a96f7) (w 0x8aa648c47d02d1 0x324e03e81bb0566 0x321a64ac58f0a3d 0x2af40da4c878ab2))) (q (q (w 0x1bbc34886d9024a 0x10442e24c978de6 0x12d43294c9984f6 0x32761ee85ee9937) (w 0x26d2464c30f1191 0x7ec4ce49b58c42 0x327e0e3868c933b 0x32862d8861912a9)) (q (w 0x328e14d841f14a5 0xe62652c35310c1 0x12d43274ca787c6 0x31e630a8c789953) (w 0x10241db4cab8632 0x5342304cad8a6e 0x32b66568774995f 0x164a658c2d10605)))) (q (q (q (w 0x28e2659c3e704b2 0xdf234fc0730d3e 0x183c3214cb5863e 0x2041538984996f) (w 0x32ee20084fe9973 0x2fe265ec3cf0951 0x50c0cb4bf9896a 0x2676310899c997f)) (q (w 0x193a660c2d11371 0x45c3048461134e 0x269e31083010606 0x6741bb4cc3896a) (w 0x331e09a8168998b 0x1912664c5450a59 0x10b42fa4ccb8b0e 0x183c5df4ccd8b0a))) (q (q (w 0x33461f2839a999f 0x62422986131435 0xc541be4a1b88aa 0x5d4318860a99a7) (w 0x30b61f38c2c99ab 0x3142650c6671941 0x19d445a4c518c2e 0x1c0630b870099af)) (q (w 0x2a5a66cc5450a55 0x183458f4cdb8a8a 0x2f0e3118bc2963f 0x31a2618c6111861) (w 0x150c4684c69863a 0x23462a2850a8a87 0x2c9a576c5d315d9 0x1c7c4344b278942)))))) (q (q (q (q (q (w 0x2bc630e8af090d3 0x288a5b0c61716c1 0x19bc1be4a238c22 0x2f5630b8bd499bb) (w 0x27b2506c5ff1419 0x2404349ed8c32 0x8ec1644085810a 0x180429e4087858e)) (q (w 0xb3c63442c78a72 0x14e62a38a2e8593 0x20f229ec4a114b5 0xf02634c54d0aa6) (w 0x143266fc4950936 0x2fac52c4ce18356 0x338e0898beb8c8a 0x1e92672c9c30f79))) (q (q (w 0x51c3f14ce79322 0x33ae2a28ce099d3 0x1914676ccb30311 0x35c54b88f299df) (w 0xb7c16d8261065a 0x76c17a82f90426 0x84c12382da99e3 0xb7a678c1db19e2)) (q (w 0x33c610a8cf10022 0x33ce0d581db0a8e 0x85267ac1b105bd 0x23ba67bc1dd00d2) (w 0x76c17c4cf98cd2 0x33f631388aa99f7 0x1912281c5030c15 0x11fc27c4cff87c6)))) (q (q (q (w 0x340e30e8a1e9a03 0x14aa682c32d05e9 0x4840ab4d0784ca 0x56406b8b009a13) (w 0x154c3e54d0b82b6 0x343e1d088f09a1b 0x3d2688c56b0a11 0x48c17c40f5822a)) (q (w 0x345613585ae9a27 0x345e34286b101e1 0x6da68cc245036d 0x48417c4d1b8daa) (w 0x347e23d816c9a3b 0x1992690ca031025 0xa941bd4d238b7e 0x4c40b24d258636))) (q (q (w 0xb3469282409a4f 0xc6c17281b905d2 0x32692c617021a 0x262c29f4d298256) (w 0x107c409498b8c32 0x32ee65d84f89a57 0x34b630d84c908e5 0x13b2697c42d09f5)) (q (w 0x176a698c4870916 0x3182699c25f04d6 0x9245464d3588ea 0x1cda69bc5d50bb6) (w 0xd0431d4d398916 0x2de60cc8b789a77 0xbdc17a8047024d 0x14402a846c9a7b))))) (q (q (q (q (w 0xf542b688a49a7f 0x193a6a0c50d0a16 0x1cac1d44d438972 0x12e425d88a49a8b) (w 0x352621483c89a8f 0x19a46814d4b885e 0x13c41e784ee9a9b 0x16842d288449a9f)) (q (w 0x1a4437381e89aa3 0x1fb42a287ee9aa7 0x32f439687529aab 0x1a4437381e49aaf) (w 0x2be414888a49ab3 0x356e42e83068523 0x14040fa85590a6d 0x142c1ea857a9abb))) (q (q (w 0x1a622bdc1ab19c2 0x357e0398ce18d0a 0x35860da86910db5 0x358e37786e303c9) (w 0xdcc1bb834d1549 0x359e167800c9acb 0x35a60f0835905e9 0x35ae311814108dd)) (q (w 0x35b611780290451 0x6226b7c47909fd 0xc44429425984b2 0x4e469f81669ae3) (w 0x35ce09d8c649a7f 0x35d6376874f0945 0x35de63b83b908d9 0xb6c16e801d1ac1)))) (q (q (q (w 0x35e6129837e9ac3 0x35ee328826b05e9 0x12646becc81114a 0x35fe1a1833b0942) (w 0x168432783ef0ba9 0x360e0d782da9b03 0x14ea6c2c30f1265 0x361e30f81f70766)) (q (w 0x1cc268bc0d71a2d 0x16aa6c4c4b3095e 0xc444ed4d8b84ca 0xf7c27b4d8d8212) (w 0x318e3108c629b1f 0x364630b811508b1 0xcd630286090669 0xeda6aec6211ab9))) (q (q (w 0x41c0b44d9380aa 0x365e2ab85369b2b 0x4345d28bd11399 0x17c29a49cd8c2e) (w 0x1c9c1d44bd18a6e 0xecc6034d998e62 0x366e1db853e980f 0xbd26cec13b060d)) (q (w 0x76c10b4d9f83b6 0x2e760cd8b9c9b43 0x10826d1c0ed02ad 0x15c44524add95ba) (w 0xc0c5dd83049b4b 0x369e03782169777 0xb7268fc10b1a3d 0x186432e4da98676)))))))) (q (q (q (q (q (q (q (w 0x351634a8d448cbb 0x2166185839f10b1 0x145a6d5c6210a7e 0x2d6a641c5191906) (w 0x183c5e74dad8242 0x2fee0838bfa9b5f 0x358c6c1c33d1b05 0x36ce16583029b63)) (q (w 0x592385c24b0e15 0x51c1804db5826a 0xcdc19e86f49b6f 0x61c01681849b73) (w 0x36ee0ed88da805b 0xce46dec3411149 0x225634488949b7f 0x14b2038cce100e1))) (q (q (w 0x6741ba4ce18746 0x370e36c86ee9b83 0xc026e2c4990c6d 0x180c1734dc78276) (w 0x24a42d64dc98bee 0x37362cf88a49b97 0x2f12493c49d124d 0x1b9a6e7c5690356)) (q (w 0x125c4cd4dd18d22 0x15b42b588a49ba7 0x375e09a8c769bab 0x2dd26ecc0590771) (w 0x37760748ddb81c6 0x24426efc5d10ddd 0x38c4784911896a 0x12dc2d2864e91e3)))) (q (q (q (w 0x132c23a84f69bc3 0x379666d86909bc7 0x25ae169813d12d5 0x14326f3c0e502ad) (w 0x33220d6c1ad0716 0x5520eec1dd0746 0xd3c328438b8ba2 0x37ae03784209bd3)) (q (w 0x24726f6c267042d 0x13ca6f7c6ef03b2 0xa5c1b84df187ae 0x37d624286369be7) (w 0x13bc27884971471 0x46c08f86949bef 0x37ee19d86389bf3 0x22926fec30f10a5))) (q (q (w 0xa4c1b84dff848e 0x6746384e018682 0x1cb43a984a698e3 0x380e18983828ea7) (w 0x484702c03f05f1 0x382624088b29c0f 0x1772705c6eb0dc1 0xf3c2ea4e0d879e)) (q (w 0x26f21e7c56f0c6e 0x382c0f449bd828e 0x26f631189bc9c17 0x383e51c856f0ba9) (w 0x38461aa834f0de5 0x1912709c02b08a5 0x4444b34e158cee 0x386601881889c2f))))) (q (q (q (q (w 0x386e3478703068d 0x24725a5c49f1695 0x11f40b54e1d824a 0x33860f18ce09c3f) (w 0x3886133826f0a55 0xdc417a820705b5 0x34f400386c09c47 0x389612785dc8d83)) (q (w 0x2ff2678c1ab19e1 0x183428c4bfd833e 0x38a6077891c9c4f 0x38ae034811f02ad) (w 0x38b61fb83ef0bb5 0x35323bfc1990efd 0x8410c4d4d89a2 0x287e3348a1e9c5f))) (q (q (w 0x65c02b82770405 0x19cc3214e3198da 0x38c62688e309c67 0xf2271ac3f50c9d) (w 0x19b43304e37899e 0x38ee2ba86389c73 0x85410c825f03d5 0x38fe03481569c7b)) (q (w 0x3402720c6771445 0xb2c6364e438cee 0x201a722c7e3100e 0x1942723c7e31a06) (w 0x346410b4e4986a6 0x5cc0c84d19842a 0x39361238e1a9c97 0xb82727c67706fd)))) (q (q (q (w 0xc2a728c33d035e 0xdfc2ff88b1123e 0x394e30686770c86 0x278272ac3411c75) (w 0x19a445d4e578622 0x18642df89549177 0x1f946a6881692ab 0x16c426888ee9cb3)) (q (w 0x41450a48ef8c32 0x235272dc7d10636 0xb1a72ec1050622 0x27e43f54b3d967a) (w 0x398618888c49cbf 0x18e2731c1b70425 0xc541804e658672 0xe0e33b83829ccf))) (q (q (w 0x39a61d081d71149 0x38ba635cc6b0ddd 0xc541824e2f802a 0x39b60ff853a9cd7) (w 0xa32737c5ff0609 0x7410c428d8022 0x1d40304e718022 0x18545814e738146)) (q (w 0x69419e82e09607 0x39de12482189ceb 0x394e729860d13e1 0x216e0d581a510b5) (w 0x194a73cc0a300c1 0xfd46a24e7b865a 0x16c42808c7c9cfb 0x10b41e44e7f8aae)))))) (q (q (q (q (q (w 0x39ae30e8e6a9d03 0x3a0e14782830ddd 0xb6a742c3d70af9 0x6a416f4e878676) (w 0x282745c0ef1d13 0xc6c172426d84da 0x2fd65fa83c89d1b 0x199202bc0570405)) (q (w 0xf22208c1970822 0x26c0c44e8f8c4e 0x19cc33a87fc9d23 0x3a5633c8cd29d27) (w 0x177274bc91d0ecd 0xf5c7064e9987aa 0x1d4e71684850ea6 0x383651c8e990781))) (q (q (w 0x1ffc534c61d14d1 0x28742954e998fda 0x19ac62f87e29d37 0x18c10b4e9d8c4a) (w 0x16c432e4e9f83a6 0x14042d88d969d43 0xb6431e4d978c32 0x3a960ed852e9d47)) (q (w 0x145a72fce5f0f55 0x27e44034ea78c0a 0x155c28b4ea98f46 0x3ab609182f69d57) (w 0x1772757c31b06f9 0x76434a4eb1852e 0x3aae2808eaa9d67 0x6da1d4c7290751)))) (q (q (q (w 0x19c47574eb5849a 0x3aa675487e29d6f 0x3275cc67906f9 0x397c41d4c0d981a) (w 0x50c1804e5f8fae 0x3af61a886f29d77 0x265e2b489970a15 0x11c75fc03d042d)) (q (w 0x9ac13386509d83 0xf9c12c85929d87 0x18440c48a490c8e 0x22ec3e84ec58c4a) (w 0x380e15f8e029177 0x1462763c31f0f79 0x3b262ae81bd0b06 0xdf2765c89706f5))) (q (q (w 0xdea766c31f0cd6 0xa944584ecf863e 0xe0e30883831da3 0x18f2449c5f71125) (w 0x23c01c4ed38aea 0x3b5619f863c8073 0xdc2617c559185d 0x3b5e16d8d61048a)) (q (w 0x3b6619b833d0de5 0x1f5a76dc13d0019 0x65a76ec7ab01da 0x18643308edf9932) (w 0xf7c27d49ff93fe 0x24c04a85929dc3 0x348a771c1890c8e 0x2f644ff4d238c32))))) (q (q (q (q (w 0x2f6619e88a493ff 0x30ba772c33906e5 0x32a617c6150382 0x7d464c4ee78152) (w 0x3bae03281589dd3 0x902456c1371159 0x6140498eed82e6 0x3ba43324eef8312)) (q (w 0x4cc3338301032e 0xc5c312861d1a06 0x3ba636a81b49a07 0x361630a81c11b09) (w 0x3b2a778c31306f9 0x17f44dc4ecb82e6 0x3bd620f87889de7 0x2052562c4d71589))) (q (q (w 0x67c48c4ef7893a 0x3bee169800c9df3 0x318a77ec60d1101 0x167c2ed4eff85a6) (w 0x3c0e1658c629e03 0x3c161a8828706e9 0x1dd24e0c9c10481 0x7a2783cc630c12)) (q (w 0x344c7568f0984ce 0x3b2e76581849e17 0x3bc21c1c6770705 0x1e46934f0d8cee) (w 0x7a41d486e69a4f 0x39407586948753 0x3c4612283769e1f 0x592789c5a30ca1)))) (q (q (q (w 0x173c1b84f1581c2 0x18e41998e110ca2 0x362c1b84f17867e 0x109c27d4f198ca2) (w 0x24841204f1b8ce6 0x19e433988049e3b 0x3c8634583709e3f 0x2662791c5a30bad)) (q (w 0x2f5e3ba853717ae 0x1fda783c55b1e0d 0x18347534f258cee 0x3a9e4e2855d0afe) (w 0xd6a793c8b510c9 0x3cae3758f298e1a 0x6d2796c0790019 0xc7c6484f2f8496))) (q (q (w 0x3cce5a7837e9e63 0x5a279ac11718d9 0x266429b4f378266 0x3cee08f86909e73) (w 0x279a79ec24f15a9 0x32640ca49e7895a 0x364e6c9822e9e7f 0x14da7a0c1bd0d19)) (q (w 0x133c78d4f438b6a 0x2b0603b8ac09e8b 0x9027a3c6731389 0x1a341204f498b1a) (w 0x8c41398c79139e 0x1fc796422d845a 0x8b60e0822c98f3 0x329a791c68b1e45))))))) (q (q (q (q (q (q (w 0xd628e8519006a 0x2b02653c25d0481 0x167c5d14ac18566 0x36962b78da49747) (w 0x3d2e2ee83f10bad 0x8b27a6c5c30cc9 0x31e6164855d18f2 0x21742048b6b1b25)) (q (w 0x7d46318f0705a2 0x364e1aa8f2098c7 0x1992783c599058d 0x108a790c1971932) (w 0xfc2964f4f833e 0x3d4e0e982f89ea3 0x3d5625084991149 0xbe47abc267157d))) (q (q (w 0x225a7adcc8d1eb3 0x6644704cb19962 0x3d7621684fe91c3 0x60a78ac0631e29) (w 0xe8c6874f5f82ea 0x23ce0f188f29a1f 0x176a783c39f1e0d 0xcf40da4f61883e)) (q (w 0x9027b1c2dd05be 0x370c0da4f65854e 0x3da63488e109ecf 0x3af27b5c5fd0c85) (w 0x1ac6fc4ebd869a 0xb447a182409edb 0x3dbe310830b0c12 0xcb47b8c24b1c35)))) (q (q (q (w 0x3dd608189489ee7 0x216a7bbc3a30a51 0x1641db485b8352 0x3dee48e8e829ef3) (w 0x309a492c19b1249 0x1b8c7414c278336 0xc027bece3d0432 0x198c4a04f7f84f2)) (q (w 0xdc67f83989283 0x15fc2ab85170a32 0x20ca01bc5010c1a 0x30227c0c7c30aa6) (w 0x274c5c94c098c1a 0x2e4e4fb87bc93a7 0x2132686cd0d1085 0x14da7c1c7cb0aaa))) (q (q (w 0x154c3d64f858b7e 0x225c49a82289f0f 0x140465581c11e82 0x3e2633a8b929957) (w 0x204a7c5ccb50f79 0x18a44a94f8d8cea 0x3ce429d495382e6 0x3e3e2c283c89e73)) (q (w 0x1922768ced106fd 0xdf2797c93b1e5e 0x7d46614f91864a 0x152441e4f938626) (w 0x2c7c5a74f95907e 0x90449a8f849f2f 0x170429b4f858c32 0x18a41e48241126a))))) (q (q (q (q (w 0x9027ccc5ff0c4e 0x2b0c3228f9b8b0e 0x3e7632186050c52 0xeda7cfc2af1309) (w 0x18846ad4fa18286 0x5ee0bd84929ab7 0x142a249ccc10481 0x189c3234fa38a8e)) (q (w 0x3e9e13985ee9f4b 0x2eca783c1d31e0d 0x10642784bb38aae 0x3eae099816a9f53) (w 0x3eb6037819902b5 0x3d227d7c6911db1 0x16342494f498c52 0x162c31f44938c8e))) (q (q (w 0x18fc3028c829f63 0x3ed642d82da9f67 0x5627dbc3d11519 0x3d243224fb980d2) (w 0x7ec1854f498c86 0x3ef62c686449f77 0x3b627dfc64d0bb5 0x16fc4ce4fc1850e)) (q (w 0x37362ce8dcc933b 0x3b7e0998edf18bd 0x3eea7e1c1a505b5 0x3f1e3038fc58c42) (w 0x2cc057827b1b35 0x35ce23b8d7284f7 0x36ba6c6c2cb1b19 0xc5c4564d9b88ea)))) (q (q (q (w 0x36be1878f02915b 0x264a671c61519c5 0x19cc6664f038ce2 0x38ce3088e32999b) (w 0x3ec2561c6211585 0x15346d04fb18c1a 0x3f2630f84729b43 0x31e21c1c3190705)) (q (w 0x18347a44c79863a 0x375e2658dd69e93 0x32c27e5c3191d95 0x15646554cb186f2) (w 0x9de13b827a9957 0x15ea13dc1e11a0d 0x181c737457b8a8e 0x39be0028f0a9a0f))) (q (q (w 0x3e62631c55b18c5 0xfbc55b4f0b8c0a 0x124e30684929f33 0x2db2453c611114d) (w 0x116428a8bd50012 0x184417486070c8e 0x2ab2004c11305ca 0x11e46eb4aad99c6)) (q (w 0x338e07b896097ab 0x265a655c3191955 0x1ec5cc49978a9e 0x19143148f9a9baf) (w 0x3d041204f9b8c86 0x3f3624986050c52 0x2f5e0fa862117ad 0x3f3e2ff86070615)))))) (q (q (q (q (q (w 0x35127e8c6050c8d 0x175a7e9c5a10b36 0x276478e4fd5849e 0x36660ec8d9893b3) (w 0x16ba7ebc54b0425 0x5d40c94fd99252 0x3d3626f8f4c9fb7 0x29627eec07b02cd)) (q (w 0x10a427d4a139426 0x6244a086469fbf 0x284c339861119da 0x284e2e083b69283) (w 0x1ef27f0cfa50791 0x3e1c3ce4fe38eca 0x1f0c2aa88369f0f 0x3f9e1ee83989fcb))) (q (q (w 0xc127f4c667102d 0x21227f5c6010c12 0x20427f6c8430a8a 0x2f1c46a4fef8a8a) (w 0x1844364824091ab 0x3fc67f7880e8d93 0x3e527f9c6051389 0x17ec3214a07940e)) (q (w 0x15243ed4f958c0a 0x15244084ff58fba 0x8d419b8d609fef 0x3fde7fb88129ff3) (w 0x23b27fdc5491025 0x23b6329864f07b2 0x5527fece1106e9 0x121c3974fff8236)))) (q (q (q (w 0xdca801c4172003 0x11047e950059c22 0xfc0f550078c9e 0xdfc15588b083d7) (w 0x208465088248557 0x3ff65528ffca013 0x402434884b50d76 0x83c170500b8872)) (q (w 0x341c321500d86ee 0x3daa808c60f201f 0x55408b83050c0e 0x21fc3fa50138c42) (w 0x2a9476c837506aa 0x403408d8691066e 0x38ac0ad815500da 0x404c3e687e70c1e))) (q (q (w 0x183c43f47cd8872 0x55408b900ea027 0x1f343df87b90c1e 0x1f3621c83670652) (w 0x1e2c807c60f0555 0x10e46138809202b 0x406634a8a38a02f 0x12d480dc4f1087e)) (q (w 0x1f3480b87f6a03b 0x3e443f147cd8f7a 0x25546618806a02f 0x1d643ff8f4903f6) (w 0x25560ce87cf0652 0x1e341bf89531451 0x3e6c156837e9987 0x181c25a8daa855b))))) (q (q (q (q (w 0x190c3cd827503f6 0x3e54155837f1162 0x10e4661860f10ee 0x1e0a4aac19b12aa) (w 0x25543df87bb201e 0x405c0cd819d0872 0x40623e6c7cd033a 0x1b408d9009095e)) (q (w 0x5545fc84ef09e6 0x10e43fc8e2b02b6 0x12cc63f85d692ab 0x15541ba901b04de) (w 0x39d476c900b050e 0x255434a8691201a 0x1b471587d30ff2 0x10e40aa811b02b6))) (q (q (w 0x342408bce92ab 0xc1418082d303fe 0x405e30783290c42 0x406638b85870c8d) (w 0x2554271845b202d 0x20fa4aac155022e 0x175a80dc7dd0eb2 0x1a4437982871526)) (q (w 0xcdc3e489d30ace 0x406424986470026 0x8ec30382df05ba 0x4062549c7170486) (w 0x2a4c44486811a0e 0x10e43df860f09c6 0xf408b811b0f76 0x25543db815b02aa)))) (q (q (q (w 0x205a4aac7cd0652 0x1b408d8813203a 0x19d4715815b02aa 0x4c16f4a938cd6) (w 0x55401e901d2033 0x1f243e58fff02b6 0x19d43358a930f6e 0x1ede3f287cd12aa)) (q (w 0x25561708e7b1ef9 0x28e2549c4391011 0xb727bec4ed087e 0x3a142ee8e831cf6) (w 0x24743b18f7d09d6 0x6ac25a86850d2a 0x12d44aa81a50352 0x15542918633102e))) (q (q (w 0x46c0a888130fa2 0x1acc715866b0cea 0x11824aac7cd0f6e 0x208441284b5200e) (w 0x193c2208e7c9d0b 0x18cc38f84b508c2 0x3f4c3274f7d8a46 0x110440b84b508c2)) (q (w 0x25540ab806d1efa 0x1acc715866b033a 0x1ace3de87cd0f6e 0x1e923dbc5cd0c9d) (w 0xa0455d46b38d66 0x353476c88250f9b 0x206c3fc8691201a 0x190c303830492ab)))))))))) (q (q (q (q (q (q (w 0x1b44aa860f0c42 0x46c08b83290872 0x1efa7bec15b023e 0x45c21c8f7d2022) (w 0x199c41d4f7d8652 0x220480b4fd38ce6 0x3ff27ffc60f102e 0x39d48068691066e)) (q (w 0x3da41ba4e939d26 0x1fdc73a8813052e 0x255422d8fff1d26 0x46c08b806d0872) (w 0x25567be815b023e 0x3a4e1b98fc106e9 0x25543de4f7d9c22 0x5543f287d10d66))) (q (q (w 0x3d243ac881c92ab 0x20ea7e0c7170476 0x220440b4ffda026 0x7ec7a44fff8c1e) (w 0xca48088fc0a00f 0x403630384929f83 0x6ac0e9881d060e 0x155414b8219042e)) (q (w 0x19cc38b88210476 0x407e310881b0ff2 0xb7c24981ab107d 0x340ff83070c0e) (w 0x1e5c04981890222 0x230431087170476 0x85c0e98300a043 0x19cc8108555052e)))) (q (q (q (w 0x405e1948199202e 0x1fda71ec1a91c79 0x116c7e0901f202e 0x25540a884390d66) (w 0x32a7e0c329022e 0x124c12985651392 0xc1c30386090c8e 0x44400681ff0146)) (q (w 0x24c80881890ce6 0x1e14808c23b1182 0x1f3c3eb81990e2e 0x45c7e087d31146) (w 0x255419484390d66 0x7fc0064fc18c42 0x6243038111060e 0x264440780930926))) (q (q (w 0x8ec31088c10eb2 0x62280bc3290e2e 0x3480fc08f0222 0x50c09e89912043) (w 0x3f040ab8a93202e 0x404438b4fc18fa2 0x332808c60f0c42 0x405e0ba818b1a96)) (q (w 0x23c08880630306 0x404408b8bb902ae 0x1eec3e181990f06 0x10e43598fc10f7e) (w 0x1e0e3f289550652 0x133c4aac0ab032d 0x404646090209f83 0x2ac0cb840101a1))))) (q (q (q (q (w 0x162c1c8851ea043 0x3f1c45850238c1e 0x2032812c37f0c86 0x45c81250278d66) (w 0x403a812c6770c1e 0x40940ab8ce70cee 0x93412285dca01f 0x409c80787bca04b)) (q (w 0x1faa807c7831526 0x1e0c80783251712 0x8aa359c7a50d66 0x3f144cc45c78b8e) (w 0x3e5430385370eea 0x1e0e0fa86210c86 0x32b60fa86211959 0x4440c4803108b1))) (q (q (w 0xf641aa8bd8a01f 0x353c21f865305ba 0x3e725ecc4b50d76 0x194441d50278c42) (w 0x45c0aa819d06d6 0x3e5429b85991f9e 0x21fc0fa86210c86 0x24ac3c1502985ba)) (q (w 0x3842815c87f033a 0x40ac3eb502d8526 0x14da813d0272052 0x12d432785991f2a) (w 0x21fc3fe8621100e 0x2f62813c1f5204e 0x10e440d9009033a 0x6745ec8816a053)))) (q (q (q (w 0x161c7e78646a057 0x25243c8502f9ede 0x2ee40aa81110332 0x1724814902f022e) (w 0x40a6333902b03ea 0x12d46a7843f11d9 0x40a43eb87e1033a 0x23b629185c90cce)) (q (w 0x28141598ca30f19 0x3e140d18f410456 0x31b430482d105be 0x189432581f52012) (w 0x8ac1298bf0a013 0xb4416f8f850346 0x31b431281f50c12 0x18c804902983ea))) (q (q (w 0x6740aa815b022e 0x45c0319028a013 0x2722815c15502b6 0x31b481490110c12) (w 0x2ee2808c1f50c42 0x40468089029a03e 0x206c81581990f22 0x2562804c4392012)) (q (w 0x32815c5010386 0x328c3c28c931582 0xb4c7c28f410fb2 0x24ac636860905a2) (w 0x40243eb87dd033a 0x7d447686810c4a 0x21623ecc6b3204e 0x193c2cc82c710ba)))))) (q (q (q (q (w 0x294a42cc621096a 0x153c13f82b31dea 0x68c7a08e990456 0x217416f8f850cb2) (w 0x18c636860905a2 0x1c7c0aa815b022e 0x216440386250c66 0x40443c448ed83ea)) (q (w 0x10e43fc88ed0336 0x1ff40fa8859100e 0x1acc81387d90f9e 0x55479a88248fb3) (w 0x206c3fc819d17b2 0x1f642fe860f1146 0x1f6635981f50872 0x23b63218f451d1d))) (q (q (w 0x2f660fa8fcf0c85 0x7d474cc6210615 0x68c20485c69deb 0x182442e82df0eea) (w 0x18c77a85c783ea 0x56c08b8bd90ce6 0x1746564f3582aa 0x116c5ec8f950eea)) (q (w 0xf242628d0097b3 0x171c4e48caca013 0x116c77a86210c12 0x8ac0b98f648b8f) (w 0x25240478033030e 0x324e3c6800d1926 0x50c7b2d00f0019 0x50c0fa8c93027a)))) (q (q (w 0x45c0ab8063027a 0x2f6433984390b8e 0x171e6a68f350332 0x2f6631086731f39) (w 0x1e123c1cd4d0f05 0x4f40cc800d203e 0x31823c2c92b0286 0x2f5c27a886507c6)) (w 0x3bd430386090c8e 0x2f643c287831a9a 0x171e21c85c70fa6 0x3c1c0411a89)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(4,139102516609205),(22,1261701),(26,73753035317191154599231637),(27,9445872508951670333652),(28,7231862348606625349765),(33,8412530502476195242009),(43,1035923583082487951),(56,885524789128048197636),(66,92369178460297),(67,1080969475564830864),(95,5476443726140886613743508215889926),(122,117110136283270),(188,137453853434003),(189,137453853434043),(190,137451504287891),(214,468429892288323589),(238,463926292795170823),(245,10847144912193109417993),(262,247720521641435143),(278,76473118411300978417803400),(284,220455974060076),(286,9003038031501988372648),(300,15906218132),(305,1085469776657350801),(308,3691372559),(310,1216014784571498502),(315,9076838540038198648975),(317,468430989786751023),(326,468396903785209861),(328,2271852729299684337512623165022254),(337,108312969494662),(341,1153060609203904657),(342,1153060609204297921),(347,106115221528721),(354,8855513613009849483408),(355,1071984270166769830),(356,1031423831812808851),(370,101167217803412),(375,101167217877125),(384,101167352037526),(388,382835107532316694),(408,1108019663919866011),(409,68727060471853),(410,15235244186),(421,572025876515348512),(431,1432213955031851062),(433,1085481321462112396),(449,1139534413736353961),(453,14646962510098753290244),(455,3689691126247949647876),(468,30830486412029407640477702),(469,1004420926618452022),(480,224306412503116),(482,9445872508950864920789),(487,563012083211108429),(492,69825498570784),(509,69825297244175),(510,38387453479846891496267846),(520,9408965512753544028310),(545,1751949738842423314),(550,134702322122836),(580,968380035039142038),(585,1139548160047636654),(607,12913288357382778961998),(624,9371954918370892693659),(638,9445818456959042117839),(641,9224480056518964445362),(653,1062977070777794724),(656,69822679736361),(668,495452590638030889),(670,68725181653069),(673,572019281996062790),(701,901257829432699492432431382569),(715,77078319244940828349309135),(732,9445881518900375175340),(739,2821376421756536334853945141442723394388959252),(744,1787959290313760772),(757,77380144857964065217847501),(802,17181941996),(804,46733271146521),(814,1153061709118554343),(816,140754603065566),(817,125355601207437),(834,213856219611140),(835,14899396755),(836,216055242866692),(837,8523227183),(838,9335097462319832473764),(839,213858904293420),(840,222652312633348),(841,3318039),(842,224851335888900),(843,815236205016940691),(845,3252489),(846,3318025),(847,2292152472784079615701248995540996),(848,37480832969669508069965873),(849,3219725),(850,69825297080375),(851,3318029),(852,3186959),(853,1085494518219399313),(854,3318031),(855,3350799),(857,626467481986069718775355588628),(858,3252501),(859,68725651152941),(860,3318037),(861,69825297129531),(863,3252503),(864,25994192765690842093502468),(865,11207688247),(866,3350807),(868,1153060604975890604),(869,122060220276871),(872,3318049),(873,3350817),(875,3219749),(876,3252517),(878,3350821),(879,3186983),(881,3252519),(882,3285287),(884,3350823),(885,216057927548972),(886,213861052039244),(887,217707194990636),(888,216060075294796),(889,222105241501740),(890,224854020571180),(893,140204713058519),(894,3285297),(896,14295793845),(901,57181383139373),(906,3350847),(907,1040432681274671254),(909,73752887576580636745597076),(910,3252549),(911,1157494381789184064),(912,33853944789819434383802372),(914,3187015),(915,3252551),(916,3318087),(918,220458121805900),(919,222657145061452),(920,217709342736460),(921,1824007332880351250),(922,1787978535861387282),(923,1801489334743498770),(927,140753663172753),(928,3318097),(930,247720521976954889),(931,1837518131762462738),(932,139104395731089),(933,3219821),(934,3318109),(937,37480869840641306955325488),(938,3318111),(940,55528894308372),(941,192970331111500),(942,3984965149812410720297),(943,55529364168745),(946,15301681193),(948,141304359002224),(951,8560329705973257527462),(954,8560329705973257527465),(957,32946549349750620708782124),(958,8855473082259450224692),(959,508942496181723153),(961,3763487110841554247684),(987,572019282398658641),(998,571992889958408224),(1004,2821360088036628571763316260743963818475069460),(1064,1080990366620786742),(1065,1107986675685302422),(1066,101167217844357),(1067,108313439240333),(1068,70126220757660545743331415),(1069,314454301432251563378183651334),(1070,1071984270166614182),(1071,391843406298685460),(1072,69826572509246),(1073,1144046262049292393),(1074,15101321420),(1075,118209782145156),(1076,58033088479516708349575232),(1077,1148539965267435670),(1078,140202229817497),(1079,12147908748),(1080,10268893316),(1081,8744711522236567945300),(1082,833265441161150488),(1083,140204713083073),(1084,123709353795737),(1085,9408924941870836269198),(1086,4649007398023202455628),(1087,140754603188468),(1088,140204713083105),(1089,119307280056404),(1090,508967237945262128),(1091,119307280056406),(1092,1148519072331612310),(1093,833201119059836952),(1094,968375087236792470),(1095,135255031472281),(1096,69825297129527),(1097,135802035544212),(1098,3172948079714691497988),(1099,106115355779241),(1100,1153054008711487657),(1101,139105000128621),(1102,117108257234996),(1103,84122639433780),(1104,140754468872421),(1105,139104663273524),(1106,3320765255823988736044),(1107,139100570427539),(1108,1098995419416273043),(1109,140754468946101),(1110,100616656593031),(1111,1107986675685048467),(1112,1153060609203773614),(1113,139102718173332),(1114,140754468872397),(1115,1080989265095893016),(1116,571992890495336480),(1117,140204712927284),(1118,97866602414227),(1119,100615381483667),(1120,117110270509203),(1121,828762948495548566),(1122,1098979476430561428),(1123,1098995419416289461),(1124,1139527815995498665),(1125,17181941869),(1126,1139543209829400745),(1127,1013428677844189334),(1128,59380540940324),(1129,7932928714643804045462),(1130,1139511873076895878),(1131,100615582834820),(1132,127007486173270),(1133,69823350890534),(1134,84122639843460),(1135,10268876934),(1136,508942496047505425),(1137,972878684850552965),(1138,9371954913422083276942),(1139,9076897086833690108082),(1140,201766424133708),(1141,33854018585810625662386222),(1142,9445872510601608831180),(1143,9445881522748665946337),(1144,222852783928994738480156295172),(1145,255033179546521786635035754500),(1146,37783101318059662709923844),(1147,16779034843),(1148,9335097462319832735908),(1149,9224471042172615352503),(1150,3837377660034230853670),(1151,4169419059958408093734),(1152,9076626847213527859350),(1153,1139511873076895877),(1154,9335160520960953245874),(1155,633898146676441616215547707565),(1156,9445818464106941382829),(1157,833265998501306502),(1158,140204578291884),(1159,562985691106377760),(1160,4685909891719534927897),(1161,68727060570157),(1162,4686036006802215632945),(1163,14610114074992051601452),(1164,508960090515308561),(1165,15905824860),(1166,218254266122244),(1167,140750441799847),(1168,14899699862),(1169,131956697178221),(1170,436871705521209361),(1171,563003285440045109),(1172,201764276387884),(1174,68725651382341),(1175,1080989267109158966),(1176,81919790981188),(1177,1098979476430561444),(1178,1040433780048076967),(1179,12953518129),(1180,1532044),(1181,46732801245209),(1182,106115221495953),(1183,127004800630824),(1184,9335079445719279796372),(1185,2089179),(1186,1062946280693858449),(1187,79172421296209),(1188,9933299845),(1189,1148555360443678939),(1190,140204243271899),(1191,73752334174258425459146904),(1192,13826097307),(1193,16980074679),(1194,122059683446929),(1195,38387527302855831509803052),(1196,8560320698775009263749),(1197,68727060865116),(1198,238708374114467845),(1199,1108004270018576479),(1200,1212563),(1201,936845491127328910),(1202,8892267487367984693388),(1203,1031443076219043973),(1204,9371909852130196578344),(1205,14295687315),(1206,8523260544995784310824),(1207,72543814246061062355009672),(1208,936832844864536709),(1209,828746454008922135),(1210,1794196),(1211,1148553160883421371),(1212,113260906021007),(1213,292766963879641105),(1214,123708749963414),(1215,1013428677844263111),(1216,1067415241476603952),(1217,9445818464106941358256),(1218,936845491261546632),(1219,69826572509278),(1220,11611046033),(1221,77077544414117043620905126),(1222,972895730301067411),(1223,9408965501208202059959),(1224,79167588868105),(1225,1153061709118619873),(1226,9003074083391569952837),(1227,6789217052029919043685),(1228,1144046262788087982),(1229,38387490413869084560539692),(1230,9408884439714383716527),(1231,1153045214162247888),(1232,1153045214363582679),(1233,609136019352261012153253036185),(1234,68727060865084),(1235,69822255308813959751778391),(1236,4612194982366663966756),(1237,118207634620548),(1238,972878684850667653),(1239,101167217803417),(1240,1071953480082833553),(1241,1130537659238097044),(1242,1040432681274720431),(1243,16040058974),(1244,16778748082),(1245,1148519072331612326),(1246,1013431976379195575),(1247,101167217582213),(1248,11678351508),(1249,15435898921),(1250,1153060609606951141),(1251,8855473099851636269140),(1252,9076843046387410083975),(1253,10067492959),(1254,972894629849899161),(1255,124806919266468),(1256,1153060607929024717),(1257,131956697530473),(1258,8523224525002509566087),(1259,9372026932528314458153),(1260,122057334636689),(1261,8449437547608159715461),(1262,9076874545743393079471),(1263,77380144857964064949264560),(1264,1040432681274744982),(1265,1148541614534877334),(1266,4685981960860727042096),(1267,1148555360442638431),(1268,999900284628361366),(1269,11074175109),(1270,77078319285472674971369664),(1271,1148550411634352305),(1272,140754468896947),(1273,131951059410985),(1274,9076870068535266418886),(1275,16106987561),(1276,140200014946457),(1277,9445881516150925017260),(1278,9261364533069014925476),(1279,9445881515600564813974),(1280,106115355836561),(1281,15301746793),(1282,1080989269122424916),(1283,131956832239721),(1284,4169432557562009690129),(1285,134154713989189),(1286,9261305965378909757502),(1287,1098979476296319109),(1288,1747442840008957956),(1289,8818584116408188526726),(1290,1026921882258309268),(1291,382848854380298244),(1292,508960090381459488),(1293,14497259668),(1294,31131979875570177766735876),(1295,1148557009711014110),(1296,414377897445457925),(1297,9445872501801690243240),(1298,1108003718182658226),(1299,4575067281746565644332),(1300,106115355779217),(1301,1787959291186192388),(1302,102266259513485),(1303,495453140528062505),(1304,4685981958661636284457),(1305,5152341178370925285344435263357094),(1306,972895723387936791),(1307,69825498669118),(1308,1837530776884428881),(1309,508960089911697440),(1310,140204713083121),(1311,99515802632324),(1312,9335133490566223274152),(1313,3837377657284981891077),(1314,76473413554718501061853329),(1315,4169459613798752714829),(1316,140204713058485),(1317,69825498570814),(1318,119860458823823),(1319,69826371133531),(1320,3173083187703512612868),(1321,76473782561602588541321264),(1322,4648863265240792809516),(1323,16778748085),(1324,1153060604975808660),(1325,68725651415117),(1326,1148553161084747969),(1327,257510570782376071020819980305),(1328,134155721154708),(1329,140750441865397),(1330,508942496047636512),(1331,1107986125593690151),(1332,1148557008100139191),(1333,68726725288021),(1334,33853944789827131569438764),(1335,15302566069),(1336,140204712845505),(1337,16980336855),(1338,14429888659),(1339,6494006100305684603015),(1340,140754603188439),(1341,15053047628335000698926),(1342,141304224292990),(1343,4685972947613352853567),(1344,175375997321260),(1345,981896878684758151),(1346,563003286044188704),(1347,279253415681531925),(1348,4648867771589467684908),(1349,1026918033095172228),(1350,37480722248671019093557292),(1351,140754468896894),(1352,15089819488501457166344),(1353,1736791),(1354,572010485097603104),(1355,57181517045767),(1356,123315119582646988293447712),(1357,4685981960860727042128),(1358,69826370838587),(1359,34088551653395),(1360,118210453495989),(1361,17593863929875),(1362,1819489987478298665),(1363,4575211414528975290444),(1364,1153061709319749847),(1365,9445872438574402109488),(1366,140754468642997),(1367,468430990793433129),(1368,134154915848373),(1369,139102718173365),(1370,34155991781788153232621605),(1371,69826572435535),(1372,1108007568621101079),(1373,571992890025566240),(1374,30239321407495),(1375,4648867771589669011500),(1376,95119098388615),(1377,8892375605650314944687),(1378,17114587340),(1379,106115154485424),(1380,117110941868213),(1381,17181450289),(1382,972895730905170070),(1383,563003285440167968),(1384,1148555359906676951),(1385,69825296998447),(1386,2361457992901419450412),(1387,139104395731120),(1388,1004420927289540672),(1389,57181517258799),(1390,3542180230654153293840),(1391,73751559361460586662789268),(1392,38385756239766226439929900),(1393,1148557009375445207),(1394,140203907358896),(1395,1148553160883462366),(1396,14967038078),(1397,2398355982998862823446),(1398,4575283472122811891761),(1399,37480832969667857997201457),(1400,1148557009375445175),(1401,167679415926828),(1402,33852284393686771224117264),(1403,3984965149810598518789),(1404,4132476041012858945552),(1405,57181383303245),(1406,314465183056012789434441646124),(1407,1139544861982441644),(1408,3099395315889445421062),(1409,1031430429822328980),(1410,3099287203109908037636),(1411,9408979023553701462238),(1412,9408974517205159870566),(1413,9408947495606255362220),(1414,463926292258414633),(1415,1837515932202229766),(1416,3320801289020396634130),(1417,382828510462550021),(1418,567505785623003212),(1419,30528771529027799841030148),(1420,30239858483238),(1421,936845489248256133),(1422,57181383401549),(1423,1153060609002873019),(1424,563007134804648013),(1425,468430992605569056),(1426,68725651284027),(1427,68726255427661),(1428,69825297260623),(1429,9445701345220748083264),(1430,1459212464192790532),(1431,1153061708514517214),(1432,3984965149812410654761),(1433,1135029716073300092),(1434,77380661380308928101482672),(1435,633902378211985201893505482950),(1436,1824027674583752780),(1437,1783495277937418316),(1438,70126220825214540153864254),(1439,122610177990860),(1440,14967038156),(1441,468429892825489444),(1442,1148536114828992690),(1443,2515249074903823188992562502352900),(1444,9408965512753544028359),(1445,563003284902903825),(1446,118209782366374),(1447,132504104681649),(1448,9261364504478491115668),(1449,1108007568552812567),(1450,9297978721614351212598),(1451,73752887527039391577096340),(1452,562985690770808864),(1453,69823350890518),(1454,13758529681),(1455,1085481871150817420),(1456,117110337872050),(1457,792713258406576263),(1458,8412548563055132721192),(1459,1098995419214921892),(1460,3837386673831494934560),(1461,132503634845865),(1462,130307430326404),(1463,1468220762757849127),(1464,56629211357231),(1465,56628539998215),(1466,255033179546521786634096230404),(1467,57181517520975),(1468,292766964148019217),(1469,1148538315999994054),(1470,454914145603756037),(1471,68726725025845),(1472,131407076188294),(1473,33853944789819433645621292),(1474,571992890830938144),(1475,123709756227734),(1476,139103321989304),(1477,10402971780),(1478,140202833617080),(1479,126457663250569),(1480,8892375604549394137252),(1481,16107503721),(1482,828762948495392903),(1483,139104395731128),(1484,689131017068421252),(1485,4169450606599229276177),(1486,508960090381033489),(1487,74357424381469331006079110),(1488,689131017068421254),(1489,508963939410173999),(1490,972878684850651271),(1491,936845491127328904),(1492,1139548161054646445),(1493,572019282331623472),(1494,959367887847833748),(1495,73753367372096930460377261),(1496,68725986992188),(1497,9003096605238333579428),(1498,828746454143213701),(1499,100615448576132),(1500,12282159236),(1501,74357424237336549335089320),(1502,90716957900901),(1503,1099002018566676628),(1504,122056999092359),(1505,972895730301067399),(1506,508966138433806372),(1507,12147925126),(1508,122605681148044),(1509,563000535318634528),(1510,563012082606809141),(1511,134154915848325),(1512,9076870068535266394247),(1513,436884899660742676),(1514,127008694263961),(1515,5152326320672602221560673210802326),(1517,292763116058812448),(1518,123708951093398),(1519,9445881521099398504670),(1520,140202162692249),(1521,1153061708313141455),(1522,1153061708514468047),(1523,1040450275608412310),(1524,77078097838972647616594086),(1525,77380587606841781669765268),(1526,140754603065569),(1527,140754603090127),(1528,139105000063189),(1529,14647165178680061501444),(1530,9335178535359664046286),(1531,1108004270019043478),(1532,4685909894469454929945),(1533,7859141730650706591889),(1534,436884902143926289),(1535,1108007568621101191),(1536,8191327264457945718919),(1537,562996687028002841),(1538,5152341178370962201361577613508743),(1539,1108012516826079367),(1540,9335137996365948010660),(1541,1139543212782297220),(1542,999883239714832516),(1543,572010484829003831),(1544,972894627769155719),(1545,508960090515251217),(1546,9076798001593768394887),(1547,139102718173337),(1548,139102651064473),(1549,114905475432540),(1550,139104999874669),(1551,122059683446919),(1552,1130525566757953671),(1553,77380144848956864553558185),(1554,108312231313541),(1555,436871705521192977),(1556,968373436022988947),(1557,8302007728900203028615),(1558,138554573168781),(1559,1040457421158785193),(1560,1139548159779283125),(1561,972861642083852297),(1562,571992890830938160),(1563,140204712829121),(1564,9076798002144061046916),(1565,1139529467276435661),(1566,4169459613797343305769),(1567,68723839246372),(1568,1085480221950484616),(1569,77380144848956864620781744),(1570,2597141),(1571,77380144848956864486310063),(1572,128108541542441),(1573,77380661380308926557970608),(1574,972895727280881800),(1575,74357424408491479600316550),(1576,118211795656857),(1577,508960088569397265),(1578,1108005919353659542),(1579,139104396026081),(1580,968374537145335958),(1581,1139543209829392537),(1582,140204713058533),(1583,1148555359906676919),(1584,139102718173380),(1585,72846303991414949198241942),(1586,999917878961954966),(1587,8449437548707872800916),(1588,126459138875433),(1589,30829748465705265861550086),(1590,1148518522240155798),(1591,1031424932129874068),(1592,4612122903329531928601),(1593,140199880671404),(1594,1148550408278778001),(1595,1040453574210543766),(1596,9335137994713458876569),(1597,1040432681274720422),(1598,9408911461862038323398),(1599,1837528577726980174),(1600,38386715538020300621275180),(1601,604186074354943536044875022504),(1602,88859885128351824077979654),(1603,1040457421293019305),(1604,139104396083393),(1605,959366236768223379),(1606,47832917008409),(1607,68725651185709),(1608,67707742059747067812823188),(1610,73752924623204367514050724),(1611,2028456379463456432012563258163204),(1612,131957436235919),(1613,69825498636350),(1614,72846562344937562689806512),(1615,9335097462319832539309),(1616,140204713058535),(1617,626473226744648405331644784657),(1618,572019281995767863),(1619,12483657775),(1620,69826371133527),(1621,9335092958717990576297),(1622,70126220951341721758015622),(1623,3468379737510098706453),(1624,77682560577619534850367654),(1625,131957302001805),(1626,140750441750681),(1627,140754468946133),(1628,936844941103145105),(1629,140752589619407),(1630,12839492372788973043793),(1631,122058072768647),(1632,16778748087),(1633,77380587462706800370548752),(1634,436884902009765913),(1635,972895729361297556),(1636,56631627399206),(1637,140754468872365),(1638,9335137996365679403184),(1639,1139534415213011092),(1640,125357547167876),(1641,140750441865369),(1642,628949711360505988118237036699),(1643,139104395829441),(1644,60480052568102),(1645,56631627014151),(1646,140203907358904),(1647,1837521980522930254),(1648,468430991934283783),(1649,1253523),(1650,15436415081),(1651,83572547723273),(1652,968379483134885942),(1653,463926291520200745),(1654,131957302001812),(1655,1153060608935755924),(1656,31435871794153345201283110),(1657,463926290647785513),(1658,55528894136325),(1659,3837386660635610390535),(1660,9408979023553500029150),(1661,56628540153878),(1662,140754468692149),(1663,140754468577477),(1664,9445746397715602505880),(1665,9408979010355669049497),(1666,33539064520742),(1667,138001058816150),(1668,391843405828882440),(1669,25390246427772384673071110),(1670,1144039660952993897),(1671,31133160660864922755940356),(1672,508963939276136516),(1673,47832447107091),(1674,13503584176538181550119),(1675,1918569482702643314692),(1676,722988418703555085364703068164),(1677,14315123789751604518916),(1678,47832447107097),(1679,8301994201055266668677),(1680,16107995241),(1681,1148555359436914863),(1682,959372835650085017),(1683,828755250437587079),(1684,84122774061188),(1685,131947905556497),(1686,1148541614467629206),(1687,1153054010859307213),(1688,6510305360),(1689,508963937866604583),(1690,1139534415213011140),(1691,2515298598550983041090666382344268),(1692,1801492083522568210),(1693,68725651284013),(1694,10256777048639016206354),(1695,8191327264454321799303),(1696,279805884676453592226383380516),(1697,69826371084375),(1698,3763487110841554223108),(1699,38386900045993434027507756),(1700,1013429776953213073),(1701,123709689569425),(1702,140204712927415),(1703,53332622811168),(1704,1080990362929848399),(1705,30829305680793252013326340),(1706,1035953270835454006),(1707,37480131907821365780660300),(1708,16322195845417701916852228),(1709,71939646596753318401589398),(1710,1071983720276615337),(1711,1475820599486753849348),(1712,30225359338369546704797702),(1713,17531416839961858464342022),(1714,14905261978522136944672),(1715,99517815898244),(1716,69825901027375),(1717,999917878961954963),(1718,8560118009301034123397),(1719,1153045214095081625),(1720,1107986125795041430),(1721,999917329071923353),(1722,3542193746401240399948),(1723,8191327264457878585478),(1724,140753394737325),(1725,69823149563951),(1726,38386715538020300285730860),(1727,314474552341826793549437788213),(1728,572019282331631695),(1729,55529699713069),(1730,125906363785385),(1731,8560329705974398263431),(1732,1783478785128718412),(1733,13503521126143398363185),(1734,1031424932129742981),(1735,1067476821644869837),(1736,117111143178373),(1737,69823350931503),(1738,972894629849669782),(1739,1148550411634647206),(1740,252566971723193293342576549927),(1741,1139534415213011077),(1742,74356870835014338048475289),(1743,56629010030633),(1744,463901001410486280),(1745,382835107062530056),(1746,37783101318059662709833774),(1747,3837138962656239230993),(1748,68723436593172),(1749,589329282504676333603024257111),(1750,572004985794387993),(1751,1040432131384615062),(1752,2048684319705342683742564633600006),(1753,1107986675685302438),(1754,968375085223280776),(1755,118209849516198),(1756,1842007985816510510),(1757,572013781887410217),(1758,309512213530320782689804173358),(1759,37782252628212986168188974),(1760,436884902143983641),(1761,161082346160172),(1762,68726725238869),(1763,968375087236694169),(1764,135802035544228),(1765,38085295888475773427105836),(1766,34156250045217882449068076),(1767,4612194981816908029993),(1768,162179173105668),(1769,2576175538225075449395465706487852),(1770,34156176249234388490338350),(1771,84122438606985),(1772,126457663250575),(1773,2089231806845364739541193338298372),(1774,255033179546553312932274577429),(1775,17531453733450004876681220),(1776,69825901371471),(1777,123709488275664),(1778,14942326625993236824068),(1779,382819713698390024),(1780,69826370871355),(1781,831924723608170158328480210953),(1782,3837206520499544596488),(1783,143617668984422448746939432964),(1784,490945691066671136),(1785,508942496182009897),(1786,68726725271643),(1787,15053106176229332729888),(1788,1842020078028251140),(1789,68726724976693),(1790,1107986125795172502),(1791,27203708975711765798461486),(1792,563012080190865453),(1793,1153054008711504041),(1794,30238046232583),(1795,391843405828792327),(1796,9335061425275603714196),(1797,30829748429675369062522886),(1798,1010193228048634083570570797104),(1799,1010196855158192875277879296077),(1800,1819524072808636460),(1801,972894627433619589),(1802,139104060448961),(1803,125908578640005),(1804,13221658757),(1805,4575080794195117850668),(1806,14647106637931078631428),(1807,67707742059747067812823176),(1808,57181517373487),(1809,2398355985748178935849),(1810,4169432579004164341805),(1811,9335115478367811158180),(1812,14647097629632178044934),(1813,391835709247488007),(1814,508963938873499696),(1815,468412297619251205),(1816,77077507516117049700319382),(1817,1139548160853287093),(1818,69825297244231),(1819,123710025187532),(1820,1148550412104376542),(1821,68726255222829),(1822,5963285945831363350983996258435077),(1823,184661330094096391),(1824,76472970819338938235658408),(1825,76472860125375243847475352),(1826,58035117810536893215408182),(1827,77380587507742243063070774),(1828,69826370871351),(1829,12550586510),(1830,4575080794195117875246),(1831,139103321989296),(1832,454899300049461268),(1833,77380587539285586893791382),(1834,68726255263789),(1835,1040432131384483990),(1836,139103321440310),(1837,1026926829188096052),(1838,139100503318681),(1839,8264708851355110244376),(1840,1098978926540300436),(1841,5922721126019523290836145675747332),(1842,68726725025851),(1843,869295344537772182),(1844,2089311044680134223620899460161575),(1845,9408708772937214402710),(1846,74357498236005667501957255),(1847,10847144930335655264275),(1848,468400752277233669),(1849,7305658334849832984711),(1850,292763115857453076),(1851,4021858607171692167176),(1852,7305658333200229924999),(1853,69825297096763),(1854,4095636590559383044100),(1855,1148550411634647238),(1856,1085491219885859022),(1857,1783487578738401321),(1858,5152326314623028769999547864760324),(1859,68723436593188),(1860,29139809763333),(1861,46732801286149),(1862,869294244891926676),(1863,139105066926284),(1864,13758734484),(1865,14905478154053499658272),(1866,1085491218207924377),(1867,200662080077828),(1868,1040432131183263894),(1869,272378244514384152990912233476),(1870,77682892889259078853328950),(1871,752176461297090601),(1872,1153061709118578919),(1873,4612172457768235868181),(1874,4058752127206894788649),(1875,9445872508951535845545),(1876,7084364945110549839896),(1877,9003096605238333579460),(1878,47832917008403),(1879,140750441848985),(1880,4169450606598088564777),(1881,15089684372816524361732),(1882,10773389486384832880644),(1883,1148541612991094937),(1884,132506252222648),(1885,101167352037511),(1886,1819489987813892140),(1887,3837138962656239214599),(1888,468400752277250055),(1889,8523210791),(1890,1148557008502694036),(1891,106115288473640),(1892,9003096601389706879145),(1893,106115221495956),(1894,1148557006153785497),(1895,106114684625049),(1896,1153060609203904681),(1897,563005484933021741),(1898,563009333223759925),(1899,247607655189311302961283088390),(1900,1819489987679658030),(1901,100615448477828),(1902,8264952076524132671509),(1903,77078245453459833969107097),(1904,1153051811836051661),(1905,76473782561672415851741329),(1906,562985691710447648),(1907,792729751416569992),(1908,14315123785353289572356),(1909,144128933447737351),(1910,11678351515),(1911,11678154897),(1912,140750441865385),(1913,16779223227),(1914,1040432131183288470),(1915,138544975421525),(1916,508960090515578897),(1917,100617327526020),(1918,140204712960225),(1919,8523224525001905586323),(1920,4169432591649823129647),(1921,1148555360443572417),(1922,508942495712141344),(1923,1044962114592628775),(1924,10847144917140509089798),(1925,76473819401112418329657513),(1926,1139534413736370345),(1927,1842018978516606982),(1928,292766964148117536),(1929,69826572173359),(1930,828746454142197769),(1931,14905541237437054328885),(1932,906210496284201208260703273020),(1933,1139543211977195727),(1934,122057469034646),(1935,1157557610485874752),(1936,77078245480486929828659350),(1937,572019282331631663),(1938,141304224555072),(1939,1153060609002840287),(1940,14462535618802949210158),(1941,2361467000100808409132),(1942,761192459464155268),(1943,88255274563517779733061636),(1944,554661822953488520715588255892),(1945,140753663172794),(1947,972878686863958164),(1948,628947897750361596845895303334),(1949,14942254526617757040644),(1950,4021678471983831351342),(1951,1080995317645295770),(1952,9335097462319832473769),(1953,74357830281905344559308966),(1954,139104395993295),(1955,1139548160853319905),(1956,140754468774062),(1957,508966138500735024),(1958,1148555360443424943),(1959,831929559901757939104627564577),(1960,468430990793056263),(1961,11207630870),(1962,37782363340203724858834988),(1963,4648867771589668995111),(1964,38083524784862569146187798),(1965,311987186397950438710744129558),(1966,1153054010859258061),(1967,14698053772),(1968,4169459613798484017169),(1969,88255274473445787185610756),(1970,134154713972870),(1971,30225285519868054475153412),(1972,38385793133245025526792196),(1973,140754468946099),(1974,15089828479207433445385),(1975,72846340961463739788607638),(1976,4575080794195117850661),(1977,4575080795294830805029),(1978,10268844165),(1979,495453140528324615),(1980,117661570228367),(1981,34154294447124747430969348),(1982,122106193763014764449333280),(1983,1076461478293659798),(1984,1026943871617933408),(1985,1144046258022760553),(1986,77077581330138582339649705),(1987,1026913084218613784),(1988,1157564205408518249),(1989,140750441619496),(1990,141304224292976),(1991,1139543212782469326),(1992,9445602260535012032664),(1993,69822587350208935791173719),(1994,17181941987),(1995,9445872508951535820977),(1996,69826572329039),(1997,1153060609204297902),(1999,1085481871150817416),(2000,963883583311110295),(2001,486445391383175204),(2002,139104597410011),(2003,72846562344937562890952871),(2004,436900846203306001),(2005,972878686863958152),(2006,292756517445337105),(2007,19647295310230786880356356),(2008,1153060609606852813),(2009,5192923329947888935605785563857064),(2010,314454906005850848931621257222),(2011,37480722248671019294900268),(2012,184665178586136583),(2013,9076838516396282732694),(2014,140754468774061),(2015,38387564205351728073662512),(2016,123708950888593),(2017,32988905971753),(2018,1040432131183337622),(2019,1130530512345358486),(2020,1040453574143295638),(2021,106115020169364),(2022,9335097462316946800809),(2023,138000991568022),(2024,139104597410019),(2025,1157564208629399648),(2026,4169459613796068098093),(2027,4169428057811008667684),(2028,38085258954455229361668140),(2029,14899962006),(2030,7969682573058819367045),(2031,1153045214564835473),(2032,1139544861982703820),(2033,15302197353),(2034,1080987067146379360),(2035,116562259910788),(2036,141304224686206),(2037,124806919282838),(2038,1144040764491153513),(2039,15435898981),(2040,15436906601),(2041,1153060609002873059),(2042,1080990366486569012),(2043,16108011625),(2044,30225543832836829366861830),(2045,16106987623),(2046,9445872499604612694112),(2047,139103322153086),(2048,222657346388044),(2049,14942371659795185410124),(2050,14905541204448148553760),(2051,9445872503453977600167),(2052,77379554454056318795350168),(2053,23112570664943390989574572399664790707151210332164),(2054,1139536612088504494),(2055,16376307845),(2057,140754603188437),(2058,1153060607123529744),(2059,8301732974134400483464),(2060,29138400387077),(2061,8855464075059188277268),(2062,314470925711950884159191302148),(2063,14295376005),(2064,932341889956454536),(2065,9335083949870810767524),(2066,508963937866588197),(2068,117110270517393),(2069,8560329707623531487365),(2070,14905541230836763320369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f6435985c70fed 0x19142c290088b8f 0x3f12495c6730f0b 0x353449589991f42) (w 0x183c29b87750812 0x1f642e385fb0bfa 0x1acc0fa862108b6 0x1a044f88e988b8f)) (q (w 0x2f3c5b686468eeb 0x1dd63ba862508a2 0x664006901f0f21 0x50c09e8155033a) (w 0x183c0fa8775022e 0x10e422d84811012 0x1f6604790168eeb 0xb724f8c39b18c1))) (q (q (w 0x9dc5194bd99db2 0x65c00680b100b2 0x156c0fa862108b6 0x13d416986091a9a) (w 0x403c2ac8b6d18c2 0x3bd430386470c86 0x9de1b582dc80b3 0x3408889490f15)) (q (w 0x5540cc813d0286 0x1acc4048059022e 0x46c79d40598872 0xb7467a836b02aa) (w 0xdcc81683769467 0x16430788089927 0x15642ad84390eea 0x1663fb85c70d66)))) (q (q (q (w 0xc4c7788cb106f5 0x1acc02c81f50c42 0x171e00a850c80b3 0x3df464982331db1) (w 0x1f923bac6910d67 0x39e202cc7a500b2 0xdbc5294c9380ee 0x14fc3048c7a9963)) (q (w 0x1184327839f0b32 0x11046a94e998c42 0x92c1968e0a9deb 0x342416e82671c0e) (w 0x48416f8c8d05f2 0xbe4783864e9e6b 0x3fc0064f079222 0xb7c3a28f349e77))) (q (q (w 0x148c68487d10242 0x3fc4b0405980b2 0xbe41ac8ef48e8b 0xb824b0c121191a) (w 0x3c1a77ac33d1e22 0x652783c4b50242 0x100c200827d1dda 0x16602c87a49ddb)) (q (w 0xbe4788c04b08c1 0x7c47cd4f7d824a 0xf245b58ccc9f3b 0x18a431385370b66) (w 0x33362ad85ff0c0a 0x190a7d0c0e119dd 0x40267ce8ccd999a 0x321c656805d17ad))))) (q (q (q (q (w 0xf225ebc5590a02 0xe4429d85370812 0x18a43138459126a 0x1564280860f0bfe) (w 0x404622d8e08995b 0x181430389b71b55 0x3ef46568642936f 0x1640708fa10c1e)) (q (w 0x3e743078ccca02f 0x384808860f202e 0x352404e4ccd80b2 0x19142c684fb0312) (w 0x1f944da8f489a93 0x34bc4764f9d8c0e 0x3e7432148ed8c1e 0xe441e44f9d8c1e))) (q (q (w 0x3e767ce8fa0a02f 0x23b2813c8b50791 0x7ec7cd4f279e4e 0xca47938f9ca05b) (w 0x1a43ba4f2780b2 0x3e7607180e902a6 0x33366668f271019 0x26dc1e48fb119dd)) (q (w 0x340425684cf098a 0x24aa793c1f508b6 0x24ae22d8f271e8a 0x53474c84ad1a01) (w 0x85c16c81d306ee 0xa5c2aa8f9d0432 0x3d143c24e9988b6 0xca43df8e991042)))) (q (q (q (w 0x1f9c40d87f91256 0x38421c845b199a 0x400c359478580b2 0x24ae5fc84f11a9e) (w 0x2162666c4e32021 0x384666485983ea 0x3a663c28059199b 0x24ae0ce84b51255)) (q (w 0xdca793c9b70c85 0x40b47934f9d833a 0x156c42c4f27896a 0x161c4dc8240a007) (w 0x17e42fe89b50c8a 0x208480183291e4e 0x3a643f387f91256 0x1dd23c2c4390f0a))) (q (q (w 0x38c074811f029a 0x26c1cd84588eeb 0x183c4e0900f0312 0x4f44a4800c9257) (w 0x24ac11d89d90286 0x3840cc89498f16 0x116c32584ad17ae 0x1dd477586909d33)) (q (w 0x3a407089490d66 0x3a6440984ad01c6 0x116c32584ad17ae 0x13d44a44bd78fee) (w 0x11841cf88b3190e 0x2526070814d0332 0x1a440ac804108c1 0x1acc07180e90eea)))))) (q (q (q (q (q (w 0x2f5c3fb89491026 0x1e1432586810fca 0x284c29d477580b2 0x27a4304885d0286) (w 0x252631081fb136a 0x2c40ff814300c1 0x405c00680850762 0x1d1422c80970126)) (q (w 0x124c4e086270312 0xe5c00640b18c1e 0x27a4169814308b2 0x2c630780b1136a) (w 0x2c42b289491255 0x2c427a88b28163 0x192c34080e108b6 0x1e143f2832900b2))) (q (q (w 0x2032058ca930eea 0x2c63c280b10ce6 0x118432783f50f05 0x12d407180e9029e) (w 0x1a0480187e48eeb 0x40423c1c64b09c6 0x90c805492b81c2 0x56408b811f0e2e)) (q (w 0x1fe43df819d0eea 0x1e0c1948ccd0fce 0x2c427186810b92 0x192c29184390f0a) (w 0x2c602c80e301d2 0x190c677858d1959 0x183c77887eb1c2a 0x101c20685348eeb)))) (q (q (q (w 0x405c1cb85111a92 0x22cc67f848119de 0x190c7ca862708b2 0x1884307845b0c8a) (w 0x16407087751f22 0x40243f545118162 0x12023bac60f1de2 0x26dc45984ad1e36)) (q (w 0x40b466b86431d1e 0x2c4288860f08b6 0x1dd47c8805901c2 0x4072288c0b10a22) (w 0x38c074811f029a 0x16466685108eeb 0xf2423f8cba8a23 0x6140c4848f07ce))) (q (q (w 0x330a3c1ce151c86 0x1e1621c8775124a 0x21cc0d585530a15 0x322421c86330ace) (w 0x3bc43df87851042 0x14443f387831036 0x164070843908b6 0xaac42b45118162)) (q (w 0x85212cc18904b2 0x19dc40647838356 0x24aa3c2c0b10a22 0x23c5c548578cee) (w 0xec3c681850312 0x1efc3ba8e85124a 0x215c3f388211f26 0x192c07084390f0a))))) (q (q (q (q (w 0x144433a805901d2 0x3ee2058c7d10162 0x96422c4511823e 0x96607086771c2a) (w 0x1dd60908b5b0fed 0x2c23c2c62711ed 0x183c76847758eea 0x21ce72188578cee)) (q (w 0x12b44398e091035 0x354c025891108c2 0xbe421c845b040a 0x21ce64683590242) (w 0x24ae0d581a5192d 0x5cc0378a010f21 0x216c13f81850432 0x1f0c7f2837b03b2))) (q (q (w 0x3df473e49499712 0x252425a89110c9e 0xbe41ab8873064a 0xbc409080e1191a) (w 0x1dd429180e301d2 0x3e424a4c0590162 0xbc4070852310e6 0x16407180e90162)) (q (w 0x2c63ba89490cea 0x48417c8f1112c1 0x2c605887d08eeb 0xddc1b9834f1549) (w 0x220405888169293 0x33ba4b0c80d0c1e 0x206c33488810c1a 0x38421c8961104a)))) (q (q (q (w 0x206a4dac0590162 0x3f4c4b0882511de 0x2c60588439136a 0xbe41a88e071aa5) (w 0xa9c4d848ef82b2 0x258677785bf03e2 0x2a4c02c8ccd0161 0x26d61f68b468163)) (q (w 0x10d2509c6672025 0x166462f4bd79dda 0x330e05887a4992f 0x333634286b101e5) (w 0x3526666801d05b5 0x2202704c4411999 0x10547584e438c1e 0x18fe31f84ff0ace))) (q (q (w 0x3bfa73ec1071985 0x22ca096c317025a 0x39f466184391106 0x3ec085800c9167) (w 0x3a1605180cc9cfb 0x3a3e16f844110b5 0x3a3c55ec1251579 0x39ec22f82f69d1f)) (q (w 0x349a22fce8f06ae 0xf147404d27863e 0x19cc23d84ff1976 0x190c7e38f9a9d33) (w 0x3bfe0708a0a9da3 0xb7253dc6f514f5 0x183c1564d499a92 0x3c9e27a81969e23))))))) (q (q (q (q (q (q (w 0x26527c8c8b31525 0x18345d949958ace 0x3ee665d83c89f27 0x26da7e3c10719dd) (w 0x12d43078643200e 0x400e0998300936f 0x9f243dc0a910f5 0x48467d45bb8b76)) (q (w 0x3bfe77f875ca00f 0x40840c884e1032d 0x68c46844e18152 0x402e55687e0a013) (w 0x2fbc1e4500f986e 0x4076492878aa023 0x27147538627202d 0x11641c2875c938b))) (q (q (w 0x1d6407086450ace 0x2f7a810c60f1d4f 0x311c120502d8986 0x18143148f4116d6) (w 0x1a425b5c55d0afe 0x311e07180e91c0e 0x1bca817c6e30ee5 0x5641a8834d188e)) (q (w 0x4846468d8302aa 0x183c5e789f0988f 0x2f3e5b589c493e3 0x17040fe83b10a7d) (w 0x39061868e4083fb 0x27c64f88c3b09fd 0x33c261dd01718c1 0xd5c3794c6183b6)))) (q (q (q (w 0x40c661b87f699e3 0x1ef2524ca490fb5 0x2002819c54518c2 0x3c443dd50359e22) (w 0x40e67888806a06f 0x11046668e4d1ce1 0x2af425a85211cf6 0x1d643af90391c9b)) (q (w 0x330c0a590370aa6 0xb5c21c8633206a 0x40d47c88834a06b 0x23427c8c2d72066) (w 0x40ce3de81ab1196 0x1f943fb8c5b1985 0x3e4481982d71022 0x3c443ff4c5ba026))) (q (q (w 0x34347534c5b98b6 0x3436607860f0f96 0x2c0400f80e31c11 0x77446883d50eb2) (w 0x10e43de81ab19d6 0x330c0998ed09603 0x343458088110fca 0x316c16b90130c1e)) (q (w 0x1f0c7c090209603 0x1f42580c80f1602 0x2c065808c5b955a 0x1f3a686caad0f3d) (w 0x2c342d64ea7955a 0x336229cc7710a72 0x3822768cfa3040e 0xd5c7da4f919ce2))))) (q (q (q (q (w 0x3ed63298abd0882 0x84a580c8a11601 0x3b42819c21903d6 0x164a768cbab0b36) (w 0x2ab466150359af2 0x1f244c387c71f8e 0x116c61b89690f96 0x3bfc3ac50378f76)) (q (w 0x40e68058eff8c1e 0x21dc32288430ace 0x40ee4e990370c1e 0x183c81d887f100d) (w 0x40f64c3883ca077 0x1643be8eff2036 0x116422880e102c2 0xdf46bc859319fe))) (q (q (w 0x159c25a89d30c9e 0x40dc556860f0c8a 0x3a9a02ccb012076 0x1ffc32285671dfe) (w 0x2c044e9903700b2 0x1f443af880e80b3 0x90c8008e108efb 0x1ee46d581fb0482)) (q (w 0x261c44885990f8e 0x181c31486530c9e 0x353c1ec86431f2a 0x3f1c3ce47b989de) (w 0x1f2c4b487b9033a 0x183c22d87c92026 0x189481c88428f3b 0x183c32286430ace)))) (q (q (q (w 0x229413785d68f73 0x274c3dc4969951a 0x10fc6ab47b98f3a 0x353c6d5c3d91af3) (w 0x18cc753c4ef09e2 0x1ee47e3c4b50872 0xdac556877ca003 0x1ee480084b50ca6)) (q (w 0x16658080590f3a 0x183c3dd88770f95 0x275c5cd879a8efb 0x19142b382ab109a) (w 0x404c7c188070c1e 0x1e5a3becb010efa 0x2c04409479d9a56 0x3ed4726845e8f73))) (q (q (w 0x1f2e25a855508bf 0x405243bc2ab0f29 0x1df425a87b91232 0x2e6e0ff8c7a93af) (w 0x18cc5c984b508bd 0x1f7222fc7c90872 0x334c3f8845f1d5e 0xaac3cb445f8296)) (q (w 0x183c22f87b10336 0x1f2c66987e488bf 0x52c21c86330f7a 0x1f2475787d08f93) (w 0x1ebc0cd88768f93 0x12d43078cc3130e 0x2c0422f87c9155a 0x117e3fb89d70efa)))))) (q (q (q (q (q (w 0x2a3a3bec60f17d5 0x26dc40847c98c1e 0x193c2cd88910fca 0x117c3dc87c9096a) (w 0x43422c405980b2 0x159c2b18fb288bf 0x1ee630785231756 0x3ff23e4c8b31069)) (q (w 0x350c6a0487780b2 0x1ee20ebc59b03ae 0x163445988351596 0x2c0402c88370c8a) (w 0x1f5c77f883310ee 0x1ff43228aad0ace 0x2c0402c8fe50f86 0x159c5d587c8936f))) (q (q (w 0x20dc4db829710ee 0x2c0402c82d70f86 0x16455686450fae 0x183c0838a6080b3) (w 0xdcc1498ebc8f87 0x375c27047c986ee 0x26de0898ec490ef 0x1644ebc6750fed)) (q (w 0x2d0c5534a6189c6 0x2b2e60e88d0951f 0x1f3c580c1130e35 0x341c5f84beb8c1e) (w 0x273618d89cc9a57 0x210a6a0c07502c9 0x2fc2726c7ff0cd6 0x1b46fc4eaf99da)))) (q (q (q (w 0x5640348b469dff 0x25727c1cdf902aa 0xe842944fb380da 0x1622cec59d1f6b) (w 0x2be253ec4e314fa 0x2a9c27784ed0336 0x21146a88fb49fcb 0x66c3cb8a451986)) (q (w 0x35463d889d307b2 0x6ac67583d511a1 0x291466187dd108a 0x1ef46a7819b0f2e) (w 0x3ff653087c30f62 0x35447fe843f1fc9 0x1f0c21c86330f62 0x1eba6a8ca6114fa))) (q (q (w 0x3f965208cc3130e 0x1d643ae80e91659 0x330c3db8ed10fb6 0x13b438c8a410872) (w 0x10e43198aa70dda 0x1f0c53e8d511fca 0x2adc3de8a6113a6 0x14223dbcd5114fa)) (q (w 0x106c2b584ed07a6 0x274c6a8843f0f6e 0x174c52147b794c2 0x200467588d1165a) (w 0x26dc5f58cc30356 0x2a9c37684ed0e32 0x200c4e984390c66 0x1643de8a610d02))))) (q (q (q (q (w 0x1f0c3db87a309c6 0x29f64db8cc28e33 0x1c626a8c59d1002 0x1643408d51087e) (w 0x1f0c3db880309c6 0x2faa38cca6113a6 0x106c2768a8f0356 0x1a046a88719077a)) (q (w 0x10e431987b71006 0x138c02c87bd0f86 0x40f238cca6113a6 0x19ac52088431986) (w 0x1f0c38c883f0ffe 0x1c66271805914c2 0x343dbc0a3197d 0x1fd45ce879b203e))) (q (q (w 0x21240d58c61151e 0x29043a28cc30fc2 0x10e4319866b0f6a 0x12bc25984b5095a) (w 0x200460e8bc49483 0x29145f58cc30356 0x10e45538b9d0f12 0x18943d184af0966)) (q (w 0x12d438f8a410d02 0x274c3e187190c66 0x138c02c8a610f7a 0x2914661880097d7) (w 0xa6474e8789200e 0x15ac2ea85dd0b32 0x1a043d18beb0836 0x29843e189d31482)))) (q (q (q (w 0x12d438f84ad0f7a 0x138c02c86330e32 0x16438c84b51c9a 0xfc7c8471989c6) (w 0x6ac3ac88fd0432 0x13b40cf8af893a7 0x10e43198aa709de 0xf22520c5c90e32)) (q (w 0x29bc3e84a618856 0x290621f8a4097d7 0x290458e8afb09d9 0x2faa57dc7bd0aa6) (w 0x12a43a68aa513a6 0x154c21c863309da 0xefc1dd814b0f7a 0x16433388170d76))) (q (q (w 0x2ca438c8afb09c6 0x1643338afb102e 0x3b143e844a989c6 0x26dc3ee49d3913e) (w 0x10e43198d7895f7 0x318607087589653 0x189421c89d31d5e 0x138c02c83670d02)) (q (w 0x12a63de87190952 0x1d7a4e9c4b51fd1 0x32fe47f8d331db2 0x204c65f89b70fa1) (w 0x1a0425784b30e5e 0x154c25489d306ce 0x1ef438c84e300b2 0x35462b58eb09a67)))))))) (q (q (q (q (q (q (q (w 0x12a44e98d331026 0x16438c87bd0aa6 0x99c76c4d3389c6 0x227c7574e4d91fe) (w 0xa5c53283751c9a 0x12cc21c872f1026 0x274c3408625095e 0x16438c83670f7a)) (q (w 0x12a469984e909c6 0x3a7420d88129d3b 0x16425489d31a66 0x3e0c1e044a989c6) (w 0x13cc49284229a67 0xf0469987391bf2 0x3d3c27647398dda 0x5474b4d3389de))) (q (q (w 0x2124675857b1a16 0xb5c3af833d1986 0x1c6a2bdc4390c66 0x15ec3f0811306ce) (w 0x118408f811b0c1e 0x13c41ec83ed0f6a 0x172425487bd0e32 0x290427180590cce)) (q (w 0x1c6e3078b008af7 0x330c3d785a51f69 0x15ec0ce87b50e36 0x154c38c83671482) (w 0x16433384a90f7a 0xf343ae457b89c6 0x1c6c276879f07a2 0x15ec6a7819d163a)))) (q (q (q (w 0x1ef42a9871906ce 0x2bbc57b457b8952 0x1ce40368a4302b6 0x253c3f0471b8aa6) (w 0x1ce630781a30356 0x13cc1e883cd0a1d 0x1c6c39c8a8f0ebb 0x12cc25787b5033a)) (q (w 0x1724333857b096a 0x138c02c84390c66 0x1ef42a9871906ce 0x2b2c422457b8952) (w 0x2bec16b81ab1986 0x1a0431287bd0952 0x16438c83670af6 0x2ca4278473989c6))) (q (q (w 0x3e443ac4a4189de 0x330c3cf87af03ba 0xa5c520819d136e 0x12a42a984390e72) (w 0xd9c2bd86810f7a 0x77627180590e32 0x1e5c4228a451985 0xfb41f884190a52)) (q (w 0x1ce63d8819d09e2 0x13c40ce8a7d0f5d 0x1a0439c84170b3a 0x1ce6271805906ce) (w 0x1ec4520c41b1aa1 0x1ce40ee8d4f033a 0x12a43de85530e32 0x67438d41dd8af6))))) (q (q (q (q (w 0x39343cf471b8f62 0x1ce63c0872f148a 0x2cb41a4856d1661 0x1cbc38e87031c9a) (w 0x12bc2598d890dda 0x13cc39c8a43065a 0x2a9c14b8a6506ea 0x183c254871b1946)) (q (w 0x1641b386810c4a 0x15ec259855309c6 0x77425787bd0e32 0x1e7a1a4c6330872) (w 0x6742748cbf136e 0x18cc38d872f0692 0x1a043de84a90aa6 0x16438c83670af6))) (q (q (w 0x77425784b309c6 0x6ac4a787dc83bb 0x1d721a4c60f0346 0x1ec40ce83491686) (w 0x15ec0ee8a4106ce 0x1c643de85530952 0x9bc2d541dd901e 0x221a4c6530c9e)) (q (w 0xadc38b44a98636 0x1fda2bdc315056f 0x16ae27180591f1a 0x407c04988d70e2d) (w 0x1c6618a81070312 0x177409985671a55 0x1c644f9878b083e 0x1f443e587e5062a)))) (q (q (q (w 0x18cc4c384a91022 0x16ac2e4814b0872 0x16433588170f7a 0x19ac40b84b509c6) (w 0x12a63fb84e300b2 0x330a2d5c4b5130d 0x16ac40887199566 0x116c40b88130902)) (q (w 0x138c02c86750cd6 0x162254c7f70952 0x200a38dc4e31f12 0x1c6c3dd855513ae) (w 0x12a627180590952 0x1c6e271876900b1 0x13c46a78dab102d 0x1c6c21c863309de))) (q (q (w 0x1d7625a88168e73 0x255238dc71b0e72 0x35e239cc3c9158a 0x13c46a78769882e) (w 0x1c6c21c863309de 0x1eee4e988128e37 0x84c2eb81db1a29 0x93c38a877706ca)) (q (w 0x28e439782330496 0x294c20d832d12d2 0x299434083750c4a 0x1ef43dd85c9052e) (w 0x1c6c25a84b3095e 0x138c02c860f0c66 0x12a41b381dd0a0a 0x4cc460887686cb)))))) (q (q (q (q (q (w 0x41c77787e5055e 0x116c40b878b181e 0x199c2548365033e 0x1c6e40984e300b2) (w 0x30323ddc89b1d61 0x191c2c58745158a 0x2a43dd841512e2 0x18940cf878b1dde)) (q (w 0x138c1b385c90d02 0x138c02c81070c1e 0x12a41b287bd0e36 0x6743d2471b83ba) (w 0x67438d87a48f77 0x255a1b2c4a906ca 0x1f9472e8c830486 0x12a430783d9181e))) (q (q (w 0x148c2bf85c90a82 0xd9440b8ce50a02 0x77427180590cce 0x17bc2158fe08e37) (w 0x1e2c77782af0b6a 0x145c1c8871b033e 0x15fc0838ce50a02 0x150425481dd0c1e)) (q (w 0x7761b28b9306ca 0x116c67284810e31 0x7760ee836509c6 0x77425a8fe91725) (w 0x166271805906ca 0x10542f985b51f35 0x403a0eec67509e2 0x19d465a42af8cea)))) (q (q (q (w 0x12a62cd8d4286cb 0x3bba38cc36500b1 0x1fda38dc1071972 0x1c7c80947cb981e) (w 0x2306509881690ef 0x1e2a4abc0090fa1 0x1f9418b813317f6 0x1c6c3c54969833e)) (q (w 0x274e409841f0e37 0x308a3b4c7691025 0x15fc3fb89d78cea 0x303c40b4a418aba) (w 0x2904522cc5d1487 0x10544e98a4180b2 0x1fda4e9c05909e2 0x29163e18719148a))) (q (q (w 0xc7e18f81071d95 0x3409881ef1925 0x32c1ff808f19c6 0x3bbc05482a712de) (w 0x41c38d878b0102 0x291418f87f7033e 0x1f0c02c84e313a6 0x4cc4618fcc948b)) (q (w 0xc5c3b4855d14a7 0x13c42778d4f0fca 0x1f0c02c84390c66 0xc7c3fb4769948a) (w 0x164522876912d2 0x1da615e8ece863f 0x25a63e88d250fed 0x382a522c1231c39))))) (q (q (q (q (w 0xbdc17c8351069a 0x2a3e18e800894fb 0x12d421c863310d1 0x3d4a434c5c90a0a) (w 0x2bbe13e8acb822e 0x1fda57bc6050a7d 0x2a9a57dc0591d9a 0x10e4319880f163a)) (q (w 0x13cc18f84af0966 0x2ac57781969603 0x9fc3c583c91dde 0x177408387850b32) (w 0x328c1e583d70baa 0x2c0462e8813154e 0x183c21c863309e6 0xc7c25784b3095a))) (q (q (w 0x1f22577cafb0c4a 0x106c782872f1db2 0x12cc5778a131026 0x1f2657d831f095e) (w 0x25bc0cb8acb1dd9 0x20411d80a9054e 0x41c3c5871b1dde 0x138c3e4819f1426)) (q (w 0x2bec18f84ad00b2 0x16454787d08e37 0xc7c25a88170e36 0x1c6c68187e48e37) (w 0x205c02c831f095a 0x21da18fc31f096a 0x1a5238dc64b0c66 0xb743e4c0e901c6)))) (q (q (q (w 0x1c5638a8361065a 0x1e9243bc4811565 0x10fc65e4a8f863e 0x14a2559c4f109de) (w 0x328c2d6845d88ba 0x1d3c55984b31abe 0x354c34486850ee2 0x3a407183511c0e)) (q (w 0x2f4c646815905f2 0x10e43198a8f0242 0x192c02c82050c1e 0x40c43dd90310c4a) (w 0x21dc3e845ad863e 0x16b418f84e308b6 0x16b47e387b48b5b 0x19d444c4771863e))) (q (q (w 0x1e7c43a800890ef 0x353c21f89b48f3f 0x226623084f109de 0x35841e98c7f0a11) (w 0x106c11a832d09e6 0x1c34398871f06c2 0x247434a837f04ce 0x38c44b82f90d12)) (q (w 0x6143f08173191a 0x12cc25788071f96 0x381c0088899096a 0x4840aa815901c2) (w 0x16410286330ee2 0x19d478847718b5a 0x22644c387b09133 0x12d416b8cc30f5e))))))) (q (q (q (q (q (q (w 0x1e7c18f85ad0f6a 0xc7c3d18059040a 0x26d638f8f108f3f 0x3cd2559c633100e) (w 0xfd42938d4501d2 0x26d44264acb8096 0x18cc565864f100e 0x11842208059040a)) (q (w 0x1c7c80549b58242 0x40bc0f44aef8c66 0x193c1fa85270692 0x16410289b515de) (w 0x2bbe09084610096 0x13b42ea83d70781 0x1c544248a390742 0xb5c5658cc30c9e))) (q (q (w 0x99c230843f0096 0x110409082f9191a 0x1f840898fca8e2b 0x261c1d447e1900e) (w 0x2bbc38a87e1156e 0xbe423082670096 0xc7c02c8205191a 0xea63cf81210b5a)) (q (w 0x32c33a83e117ad 0x28c0e982ab01a2 0x3417c80771582 0x1e6c3a282bd203e) (w 0x66c1d484b5100e 0x183c3b8879f0242 0xea62d6805909c6 0xea42d68c0f0f69)))) (q (q (q (w 0x36b440b4715863e 0x16b41d487150ee3 0x16b6189893c8753 0xea43f247158f36) (w 0x10fc5918d568f3f 0x25740d885c69583 0x10e43198ac08b8f 0x204427784f11a9e)) (q (w 0x2132560c31f1986 0x317c3f24ab39566 0x11742cc8625095a 0x2b043ae83a91582) (w 0x2b0618f8cc31022 0x14ba565c6671559 0x282c2844aef873e 0x282e30786470ace))) (q (q (w 0x2bee00980150a1d 0x16456088c90f3d 0x2b040ce90309583 0x24f43cb4b01951e) (w 0x233618988cd0626 0x66c0ce80590fee 0x2c763cf8a8f1582 0xc4c4c3893d0f35)) (q (w 0x24f44c38806927b 0x67402c8b01163a 0x1e7c5478ac10336 0x233438f8e46927b) (w 0x40a479048cd8c66 0x189430e8a690f12 0x2c0438a88069603 0x12b425a88cd0b92))))) (q (q (q (q (w 0x20042d687948e2b 0x1646618715127a 0x66c0ce83a9063e 0x23243cf8a8f1582) (w 0x1e9218fc0590f3e 0x3fec1d4c7f70e32 0x330c3d745ad863e 0x204c02c83650e2b)) (q (w 0x24643c543658b5a 0x1c541b280590ed2 0x1fdc61b875d0b5a 0xc7c2a48ab286cb) (w 0x15244da82f88b5b 0x350a38cc121063e 0x105455385f30b32 0xf6427884ef1a9e))) (q (q (w 0xafc33a85ad096a 0x150402c84390c66 0x12d438c45ad863e 0x16b44268ff510a2) (w 0x52c058831f0a92 0x21ca2d6cc3706ca 0x212407080e901c6 0x16b43f787db1e6a)) (q (w 0x2c402c8205186e 0x1c622d6c3650296 0x200c3ff88690e36 0x20043f185490a8a) (w 0x52c05885ad0f9e 0x3fc21b2c31f06ca 0x16b618f8c5d0a46 0x1c6618f85231fee)))) (q (q (q (w 0x328418f8c5d1fe1 0x1e7e7fb831e8e37 0xc7c69089d30fc9 0x2146690831e8f9f) (w 0x21a61ef83dd0a2d 0x41c4e04873886a 0x14047a086251a46 0x1643e784ad10a2)) (q (w 0x1c6c3cf831f0a82 0x355238ac7190e2a 0x1c662918fed181e 0x13c420a8a410fc9) (w 0xc7c1b287190eba 0x1f9238cc31f1ff6 0x1c561b287151486 0x23ba2d6c5ad0e31))) (q (q (w 0x3cd417b80e901c6 0x1c663f787db0242 0x1c642a485ad1025 0xd9438a814b0162) (w 0xd9618f8059040a 0x1647f88c790f49 0x1fda2d6c31f0a46 0x16b43b8805910ee)) (q (w 0x16b63f283651596 0x77238ac9690f49 0x1620eec2bf096a 0x1c561b282d70e2a) (w 0x3c1a38cc8771001 0x201a38dc31f0a82 0x16438c871b055e 0x7743f742af85ae)))))) (q (q (q (q (q (w 0x1c5415787e30fea 0x150402c860f1596 0x7762d68365063e 0x290c16b8ca11491) (w 0x1f940ee85ad06ca 0xabe783886283bb 0x16b67fb8cab0fed 0xc741648f2d0459)) (q (w 0x182a116c5410f4a 0x189430c8f85059a 0x327c1168f07102e 0x21443cf85012056) (w 0xc7c2a080590c1e 0x7761b281dd0fca 0x1fda164cff1063d 0xb241b2c57f1912))) (q (q (w 0x3c1c43b87e28e2b 0x2c416b8acb0fc2 0x16438a83a90296 0x2302058c31f0a82) (w 0x2c605887e5181e 0x26dc15743a98f3e 0x24bc3e18cc3116e 0xea4058831f0a82)) (q (w 0x162c3b4809c855f 0x41c656818917e2 0x40ac6618f410fee 0xea415785ad0a02) (w 0x2c418f854100b2 0xea64b0878a855f 0x32b41d486810c85 0x34842808f41020e)))) (q (q (q (w 0xd9c2a084e30c1e 0x7741578ff7033e 0xea602c831f0162 0x330c45b902b0459) (w 0xabc0ce8ff70752 0x150402c81dd0162 0xafc3fb40b1863e 0x318c09b800d1ada)) (q (w 0xc5c09681f50a82 0x21dc42c8806825b 0x150422d812d1986 0x2c438a8ca1063e) (w 0x1504529412d80b2 0x16405882c9062e 0x12d475341dd863e 0x77462e88170f76))) (q (q (w 0xb2409684390c66 0x150442c8816825b 0x2c40968ca1063e 0x7763cf812d80b2) (w 0x330a096c12d10a1 0xedc02e8daf115a 0x4b46ae8c870812 0x116c02c80b103ba)) (q (w 0x1ef4810880e80b3 0x16440640b18ce6 0x7763398aac825b 0x4b467280b10fa1) (w 0x19cc556812d18ae 0x232c2ea40b1825a 0x261c25684fb082a 0x30dc40b88130b36))))) (q (q (q (q (w 0x2c440887f71726 0x8b60968f25025a 0x167419b81d7102d 0x23fc0d5875f2026) (w 0x1ef440987d1101e 0x2ab411680b11726 0xabe312863e83af 0x350c25d82431f6d)) (q (w 0x261c3dc8bab187a 0xabc40b82c98b36 0x204c3d2829708f6 0x2e4c30786330f7a) (w 0xb2472c42af8a0a 0x1ef44098297200e 0x2c45c98633055e 0x75c282822d025a))) (q (q (w 0x37a473441d7955a 0x15ac2a1852b1a86 0x205c2cd8ed10ada 0x2e4c3de8813101e) (w 0x75c334822d0162 0x2e410c42af825a 0x93c126842106ee 0x3e643788a8d0e76)) (q (w 0x350c5d58c3d07a2 0x204c40b859b052e 0x19a415785050f7a 0x2e4c02c863303ae) (w 0x2c6116812d0162 0x204205cc60f129d 0x37ac10c40b18162 0x2a34378824d0e76)))) (q (q (q (w 0x2eac2ed83d11f32 0xc2a0ebc59b1a86 0xe0c3e8422d8286 0x2c442b812c855f) (w 0xd4c40b42c98fee 0xe0e4308812863f 0x3a64721831f102e 0xc7e3d2812d0592)) (q (w 0x26b40b580fb1e59 0x3ec00643a99e6e 0xea207dc9ad02d2 0x11ec3f28133062e) (w 0x16b61228baa8753 0x358c6ea82931755 0x16742958d430746 0xd541a7859b0a86))) (q (q (w 0xc7c1d487a48a87 0x116218fc12d0162 0x336c6d843a98222 0x117231fc52708c2) (w 0x7743e847158c9a 0x1c667ff812c83bb 0xe8c2208d831ed1 0x36b4327863f0a5a)) (q (w 0x9da31fc355069e 0x18fc13bc5c701d2 0x12b4476463f8e2a 0x77431f86730ca6) (w 0xb240968719040a 0x3fc440780b1063e 0x38c074869083bb 0xdac6c182dd1d7a))))))))) (q (q (q (q (q (q (q (q (w 0x356238acce1188e 0x1c6e29585290746 0x1cee48e843f0e61 0x1d7608f83a308c1) (w 0x11041e483cb0e75 0x1cee41d84df09ae 0x20ec39d8c970e35 0x110413b87eb1c42)) (q (w 0x1cee38a859d0eba 0x1c6a3b4c0e31465 0x794373876904ee 0x388429585290746) (w 0x1994256873a83cb 0x1fac30e81e50b32 0x79641d86250e2a 0x7943eb81131415))) (q (q (w 0x16441d8625040a 0x2f640708ee283cb 0x1dfc3c884410d22 0x9de41d8625106e) (w 0xe243a084211961 0x3a42868bd905ba 0x167413b81b10b8e 0x20dc3bf883b0c4a)) (q (w 0x1c6c2568c9684ef 0x9dc00280010eba 0x1fac41d8625040a 0x167c60e85d684ef) (w 0x32343078277050e 0x16441b883b0c4a 0x9dc46487d684ef 0x20dc0f28c8d0fd6)))) (q (q (q (w 0x7745038fff00b2 0x79618f80b10592 0x79441988811085 0xe0a0f2c0590c1e) (w 0x204a13bc2050c7e 0xe0e6d682050a86 0x21843f888c90fb9 0x203c6d682770706)) (q (w 0xc7c0ee8a0703ca 0x3d1a0eec0b10592 0x27120f2c673179e 0x117432742779886) (w 0x79438c88130b36 0xb2605881dd025a 0xb2218fc1130fa1 0x77409681e51fee))) (q (q (w 0x13ea058c8110162 0xc9c00441dd899e 0x22ca004c36705e2 0x8b202cc0b100b2) (w 0x29bc02c41e583fe 0xc3c3108db2845b 0x35c66642c983ea 0x191c28a82ec8707)) (q (w 0xf240fe86c88713 0x4542c5858d001a 0x19142ff86270202 0x1fdc33b8c310efa) (w 0x2c4116850100b2 0x21e400443a3825a 0x74c5dc830a8013 0xb2c0d181cb0426))))) (q (q (q (q (w 0x2e4c40982970172 0x243f2862118ae 0xd9c02c88790f7a 0x4b411680b10746) (w 0x217413a822a8013 0x3449a82411392 0x2e630182cf059a 0x2e40898389185d)) (q (w 0x408c7a0902b1e16 0x156430785010382 0x2c4116800900b2 0x16657982a08013) (w 0x14cc058c4090b89 0x19847e7847304f2 0x90205cc61d0cbe 0x18b45618535120e))) (q (q (w 0x27bc32e86050c56 0x14a2096c66f0b62 0x4544ed422d8a9a 0x9e623a846a84eb) (w 0x27d21c4c19f12f5 0x19e427d43a38b66 0x14560ea8dee88bb 0x9022a1c3d50af1)) (q (w 0x19e4701459d8576 0x15a42a885d68b8b 0x3a428a8a2a8aa3 0x13c05a45c781c6) (w 0x5740c98191081e 0x2d62fc8ef2809f 0x14dc29a805f0401 0x17fc30189b882bb)))) (q (q (q (w 0x19765ff83b88c7f 0x230a2c9c60d0b25 0x186c78146c98626 0x1c6601e815a8e2b) (w 0x1e1238dc05f0615 0x10e43ea473b8982 0x13143c247698fa6 0x3b43ac87c08ee3)) (q (w 0x10e441487a91de2 0x183466988ab0ed2 0x1cec3138cb70c86 0x31843df477d8cee) (w 0x20742478ef1030a 0x1da4306877d0f0a 0x22ac39d8cb70c86 0x3852247c6770c4e))) (q (q (w 0x207c0d588d10ace 0x22ac66187690e77 0x1da6004845b0cee 0x20723bec0090fa5) (w 0x3bc400487bf0ed2 0x183432147698cee 0x75a3b4c6770ed2 0x9fc7cb88210a9a)) (q (w 0x1efc282863306fe 0x1e9c412881f1de2 0x138c5318cc30012 0x75e3b486250cee) (w 0x3bc43df873b1039 0x75c531877d1986 0x2e220ebc0090cee 0x11d44f8473b861a)))))) (q (q (q (q (q (w 0x183c12c47698cee 0x1f543e088290eb2 0x131c78d42598ed2 0x33b41f3c3e70792) (w 0x1d640708e150312 0x20643df87d3103a 0x123c0eb873b04b2 0x131c6b58c3884b3)) (q (w 0x188c23a8d9b1876 0x964404848f1016 0x202a0ebcf0d03ae 0x75e0eb82598872) (w 0x13ea39dca1d042d 0x1d643e847698996 0x3c3472087bd101e 0x6241f38cee8efb))) (q (q (w 0x19dc70a877d01c2 0x394a1f3c1d7091e 0x75e33b81d7028e 0xf9a247cce70f79) (w 0xc545c441d783ae 0x186c67c41d783ae 0x1df61ff83c887cf 0x11e43c2c4cb09f1)) (q (w 0x11aa3dcc6770f3f 0x4d40b547bf8bee 0x1f3e2ff84708f87 0x1f4e25b85a10ca9) (w 0x1f562de83ad18f9 0x1f5e0ac801102a9 0x351a3eec1e31a39 0x1bba3f0c3410672)))) (q (q (q (w 0x287a428cbcb164a 0x1a0242bc61b0992 0x216632286470c4a 0x218e73f805f1b2d) (w 0xf0243cc3431f85 0x5450b4881892e 0x5540ad844f007a 0xfc020852c915b)) (q (w 0x2be2459ccdb02b2 0x36f2142c285050e 0x2efa460c63b164a 0x37a461c6170226) (w 0x35d2464c2d30282 0x1f9a466c4b90976 0x23b63f488d18872 0x15f2477c4390ff5))) (q (q (w 0x291a2bec6f50eda 0x4cc72b492f8836 0xb5c44f82e8926b 0x253e1688b4e927b) (w 0x206a4b0c33f05b9 0x84a4b4c4390012 0x69e0d38fa30492 0x25ee50b8a9705f1)) (q (w 0x3e4a4dac33f06e1 0xf5c6ba49b78afe 0x1d6e3ad84bc938b 0x15421f3c4c907cd) (w 0x162c28f49d3852e 0x191c2c58cec93df 0x3bc36049f1947a 0xfcc45246c181ce))))) (q (q (q (q (w 0x186c205847293eb 0x39c7144a07832e 0x287e1ff83b89417 0x1942519caf30539) (w 0x2dbc2944a4186ae 0x125c31b4a438a56 0x29260a38c6c948f 0x30d2529c74d0945)) (q (w 0x128a48ac353122a 0x1d340768a6f887e 0x2a9e6168188951f 0x233a556c14713b1) (w 0x11ca467c479026a 0x3ac3484ab389ba 0x1c9c52140e581ca 0x602521c7310e4f))) (q (q (w 0x11ec2294ac18126 0x117e30b845e9587 0x276c0e5830d15bd 0x322a4edcc6f0596) (w 0x38b455b4acb8662 0x4360868bac9603 0x2da258ec0e30d11 0x12744274b299c42)) (q (w 0x26ce30889b2965b 0xe8a598c49f09e5 0x101406543a3875a 0xa5c7eb4b6981a6) (w 0x26d614b89b496df 0x26aa38ec71d0719 0x305c42749ab827e 0x1024206846c975b)))) (q (q (q (w 0x2f3e08387b4977f 0x14b4294826b1b95 0x93c12483768a5b 0x2fee280876e97af) (w 0x2bca606c33b0a29 0xa82579c2a1069a 0x1a4437c811f1dd6 0xdcc13086f30dd6)) (q (w 0xfbc211411f86ee 0xbda211c4f309de 0x2d3c33d4c179eb2 0x308e260846e983b) (w 0x33aa617c4d5202d 0xcfc5d64c31870a 0xe61cb8038975b 0x39e2561c1071585))) (q (q (w 0x28c47284e104e6 0x91c12282e089c3 0x30ee2658d769873 0x13ca59ac66d1669) (w 0x114a621c49d0a7a 0x16847aa4c478722 0x14a41cf847098c3 0x28ec5918a4298c7)) (q (w 0x1c9e39386ee9487 0x85a637c9ab18ed 0x102c6ec4c79852a 0x2eac1228bc498fb) (w 0xecc5e1456d8ada 0x2f1626e8a5c9787 0xf2263fc2991b4d 0xcc466a4c878862))))))) (q (q (q (q (q (q (w 0x2f1630d8bc49913 0xe8a06fc2d501bd 0x160475543a38c3e 0x2dea64bd0171917) (w 0x188c2394b7b8cba 0x218c1db4c9f828e 0x145417c4cab9cfe 0x19bc5ef4cad887a)) (q (w 0x32d679f86649963 0x56a570c35315c1 0x5e03580c1002e 0x3e5a060ca9716e5) (w 0x186c32f4b738cea 0xbfc2394cb78cd6 0x290e54a8a4285ff 0x16dc26c861b160d))) (q (q (w 0xe8e2ab83a2960f 0x361a65cc0751d09 0x285a65ec5010ab2 0x3645884cbf81d6) (w 0x186c5854cd58916 0x2f9e1d98be699db 0xc1a5c2c19d1709 0x33e631182d30282)) (q (w 0x3cea681c10b1c25 0x92c2874d0b8222 0x22941a0835a8a1f 0x194c327826f1cf6) (w 0x1cc21adc72f0e26 0x2d7c2ce4d158ba2 0xdd22cec08f1636 0x33a569ce1115a6)))) (q (q (q (w 0x24e45144b5f8146 0x34ae315865e9273 0x3516309839708b1 0x3052597c66f165d) (w 0xd4c5fe4c15828a 0x118c23286649aa3 0xc41f2839888c7 0x1f4408287a488cb)) (q (w 0x2c760748b1c9aab 0x2e3e5fb8b8f08e1 0x25764ae80e92031 0x6426abce4b1451) (w 0x5cc1858d5992f2 0x123c0ab4d5d85a2 0x35ae0a3846e891f 0x15da6b6c0150719))) (q (q (w 0x2d222bbc68f0ec6 0x12925a4c3b7080e 0x1a5a252c4ab077a 0x12ae16582e905fa) (w 0xc2c2048141076d 0xb2c005876f0a6e 0xd2005c6210a02 0x40406e89e105c6)) (q (w 0x1884198800b0956 0xbb2005c6150a02 0x7ec12081c701fa 0xb8e00586150596) (w 0xb8c16580dd0615 0x71c17642e38c42 0x3f12204c615076f 0xb8c2048241027a))))) (q (q (q (q (w 0xbb2005c2cb0016 0xc2a171c1cb006a 0x12ae0ff876f00ba 0x3416585010c42) (w 0xb2c28082e30016 0x18545d742e38c2a 0x72c4ac800c8d2f 0xb2c28084ab001a)) (q (w 0x2e31082e30016 0xb8e31083b31cd9 0x12ae00585571025 0x72c1e4839513dd) (w 0x50462c476f8c2a 0x43c17649ef8596 0x27bc5d7c00d0396 0x2c29886150596))) (q (q (w 0xe5428f49ef8766 0x326bac6150396 0x27bc12c4d7799f2 0x96440449ef9012) (w 0xc2c02e8eda9af3 0xb2c5b382cb0396 0x188400585310c2a 0x3eec12049ef93de)) (q (w 0xedc5b3c2cb0c42 0x185408082cb1596 0xede09e85010c42 0x32520f2c62103c9) (w 0x202a565c615038e 0xb2c0f24c958012 0x369e09b89d49b0f 0x3408a8d8d13b5)))) (q (q (q (w 0xede1db86151b0e 0x276e165830d1735 0x324f0c30d13c1 0x276c4f080dd141e) (w 0x1854165830d1606 0x27560a489d481bb 0xcc42488d2d0c61 0x2634464860b0906)) (q (w 0xc446d3800c8663 0x84a248c2cb1b1a 0xb2c31081a314ce 0xb2c176800b0a82) (w 0x202c14b81470c2a 0x398419846318872 0x18c425543318282 0x140431083308957))) (q (q (w 0xedc4f786150596 0x340ff830a8663 0x188417681cb0c63 0x1f0419886150596) (w 0x51c00584390ab2 0x156421c84ab0f82 0x2e1db88090016 0x188407e810f0c61)) (q (w 0x3e424843318596 0x2e198800a81f3 0x202421c81471015 0x2e1db800b0663) (w 0x2e00580dd0fed 0x37618880f91189 0x3e63d384390f51 0x372198c3b70661)))))) (q (q (q (q (q (w 0x33fc56540dd8c2a 0x13d42638b670792 0x182c23984830c52 0x3746bc8905131a) (w 0x2c4f783b70662 0x188428082cb0c2a 0x24143b786308923 0xb2c30a800b0662)) (q (w 0x2e24886210a02 0xcc46bc84c708e5 0x2c31089ef076e 0x14fc0ff8bae8957) (w 0x2c2558483177e 0xedc19880dd1af2 0x1404165861513de 0xdea005c4910c42))) (q (q (w 0x405c28b40dd862a 0x3b440443318c26 0x18841d88be8876f 0x1214475449183fe) (w 0x194413285cf07ee 0x2dfc1eb83710ca6 0x2292132c33f0c76 0xdcc31e826107a2)) (q (w 0x12ae5e58b2506ee 0xdea27ac32d1e79 0xf5c47446318636 0x121431d86391e32) (w 0x194432983f70c76 0x23260988d408f83 0x18540e58d6705d1 0x5341b948e985ca)))) (q (q (q (w 0xbdc78482f8920b 0x276e65f844e931b 0x24a66c5868b1251 0xd041b882490c71) (w 0x194c137864e93c3 0x299e0b9819493df 0x22a2581c66f17dd 0x132c4de48a98c2e)) (q (w 0x22360a3888c937b 0x281a096c61d0259 0x44401c4a0789be 0x15ee099857a8073) (w 0x69a4f8c62513e1 0x38c16f41a78a8e 0xab633a82ac8a8f 0x123a575c35115d5))) (q (q (w 0x1014776448f8296 0xa161428290880b 0x22ca148c62318c5 0x3b43ef48b38a8a) (w 0x131427d4b678f66 0x14dc139815c9737 0x18ac816415d8bde 0xd045bc4baf8cda)) (q (w 0x2f2e30e85b8977f 0x181448682730a6d 0x19c427d42738c32 0x2e00587d097d3) (w 0xb6a18ec31d0fa1 0x318e1a18639049a 0x1d3c6d284a30c6d 0xafc7f14cbf8dda))))) (q (q (q (q (w 0x121431d4cff9a42 0x350621c881c890b 0x1fe26b3c2450a15 0x2c6410948ef91de) (w 0x361e09c800c9633 0x3a326d3c32d05ed 0x13245ff4dab8212 0x19cc3224db18c36)) (q (w 0x36f607f84549b67 0x72c0e08fe702b9 0x3aac5d985010c3e 0x55a0aec6150aae) (w 0x30ea075c06d01d6 0x233c23c816b00aa 0x2440f4c3b826a 0x15f42ea4dcb8872))) (q (q (w 0x3766245875a8afb 0x38d26e5cdcb1055 0xfbc32743f387e6 0x3b241204deb87e2) (w 0x384e0a48c589bdf 0x37be30482d11bdd 0x15fc4eb867504ed 0x339415f8ff10a82)) (q (w 0x9bc29742779fee 0x135c7ed49d784ce 0x38a626284f89c3b 0x22e232ec65d0f7d) (w 0x24323dfc1990536 0x152c4f24e358b7e 0x149e293864e93cb 0x262a720c48108a9)))) (q (q (q (w 0x2d2630386091692 0x32d631581751969 0x135e31584d70cbd 0x3812723c1a90d29) (w 0x137c2704e4b807a 0x2d462fc8b509c9b 0x278a469c2cb11a5 0x211a4f1c479025e)) (q (w 0x394e0e981db1b2e 0x362a72bc95d1f5d 0x17446a98773052e 0xecc2394773823a) (w 0x12b43b9800f001a 0x34143528de91496 0xd4c54f8a2714ea 0x45c423861f048e))) (q (q (w 0x2d6c08e8e570fbe 0xd4c54f8b85105e 0x36b40ce88b90d16 0x1f7e46c83c88ee7) (w 0x228c3218627141a 0x362c2e48a3b0d02 0x1ba437887790796 0x292c0e981e90dc2)) (q (w 0x1dcc5138d051bd2 0x36b4325836709c6 0x47472b8247146e 0x2a7c45c868b16b6) (w 0x148c0ce8b8506a6 0x369424f86369147 0xce45258929114a 0x148c45189298ca2)))))))) (q (q (q (q (q (q (q (w 0x91c1a98a370d16 0x228e5c2819d1172 0xd4c51b868b1251 0x324c3ca4929848e) (w 0x362c1e4829b075e 0x3437887790796 0x7a400786e10dd2 0x37a452581d31aa6)) (q (w 0x1dcc5138a731a0a 0x1f6c3e38a751252 0x91c51b8dad1056 0x2d6c08e8e57022e) (w 0xd4c54f88b90d16 0xebe451819d170a 0x34f2374c5450a11 0x10f41e08c810d8a))) (q (q (w 0x3bfc0ad46f18876 0xa2c5ac477382aa 0xf0451c8b308f8f 0x1f6e6fb84b3095e) (w 0x15d62ba870b0c71 0x176a385c4b513dd 0x2842451c4ed13ce 0x137432d49298dda)) (q (w 0x28360ce8ace93cf 0x28462b48a471471 0x2eea598c39308a5 0xaec13149dd93ba) (w 0xf042bc8dc484c7 0x2f5c31c4b598eda 0x18dc27a863a970b 0x2eee3098bb289eb)))) (q (q (q (w 0x37ba4b2c09312c9 0x27240064c938bfa 0x37de0f2800c9bdf 0x23ea5d4c60d1751) (w 0x2e247dc241121a 0x14cc33240b9828e 0x1894341453388e6 0x39660818fdc9caf)) (q (w 0x13ca730c5fd0c8d 0x296c27644ab8956 0x19d47994a5b893e 0x39b64868c5e9cd3) (w 0x1b263648c930609 0x32aa649c3510d1d 0x16042f74b039606 0x3a662588da49d2f))) (q (q (w 0x17542ed82491465 0x288e4508a229467 0x36366c688d710a5 0x337258cc1d51631) (w 0x116266ec7d10636 0x32844154e9d8c1e 0x24b61e9892c9d4f 0x2dd2762c14f0429)) (q (w 0xecc4c54ec98232 0x3b2e1468b049317 0x3b3628085570d2d 0x38e2767c6191a55) (w 0x2041904e398b62 0x245a76dc16702d2 0x1ae40798ead06a2 0x740da86db0db2))))) (q (q (q (q (w 0x245e7be8e088d73 0x9041e48e4d0019 0x65c0b9817502e2 0x25404988710322) (w 0x39364b58bb69c13 0x1d140068145032d 0x2545a080a9011e 0x3b8e60787ec9d5b)) (q (w 0x170c13e80c90825 0x1eb43f68dad1086 0x21c4726805d00b6 0x2a43a2800d0792) (w 0x65c0ba8095011e 0x3ab441480a9030a 0x1eb46d687ec8193 0x23c2708e091c9a))) (q (q (w 0x138642188290152 0x138406380531361 0x10344328ac51d5a 0x32404a89750792) (w 0x344b58ee2818f 0x21944218833018e 0x3ab441480c9158a 0x24c4e0808f012a)) (q (w 0x6444388e40818f 0x1eb2064c173016a 0x1fb40c888711a3a 0x14c006896b02e2) (w 0x28a4068827d03a6 0x100441480c90482 0x23c4328b41081a 0x2544ba83c90156)))) (q (q (q (w 0x32604980c70ffe 0x14402d840501a1 0x65c5148171001a 0x1ffc0648a67032a) (w 0x25d41e480ab018e 0x31e04780950126 0x17846598bf10cf5 0xf242468ac510ca)) (q (w 0x2bfc33d40c98802 0x8ac19244019966 0x90405a84010bce 0xdfc1bd80c904fa) (w 0x14404981d101a2 0x41c5ad87ff00b6 0x210c4328e4d0fda 0x64408b8113158a))) (q (q (w 0x3fc00680a3032a 0x254063817f011e 0xcac74787c480b7 0x1ffc02d8a29057a) (w 0x210c41487ed16b6 0x2b145a081171c9a 0x38404a81950322 0x28c08987d102fe)) (q (w 0x23c06380ff001a 0x2d044148d4100b7 0xb544dc40c7812a 0xf24120800d0c5e) (w 0x24c05580a90146 0x20a2064c08f012a 0x5c400681450872 0x23c0648195032e)))))) (q (q (q (q (q (w 0x16e063805b103a 0xfa2063cc1b019d 0x2f9a064c4310b0a 0x1ca41d340cf8272) (w 0xb562698d2a83a3 0x8421f4c543089d 0x3b1416f440185b2 0xd5c08c811d10b6)) (q (w 0x12360ed82f519f6 0x3202270c4c511ed 0x150e631865314b6 0x169c0f0827b04e1) (w 0x1742134c35904d2 0x10e4410427192ba 0x36a41b045858012 0x1cbc687871301d2))) (q (q (w 0x118421f83a114b6 0xbe40f08c8d0882 0xcec31d45e18242 0x369c1338f708bcf) (w 0x1c82389c2f905ee 0x2bdc33247c587aa 0x84283872090cb 0x26e616f8637089e)) (q (w 0xbdc17c826711e5 0x3cc46938d2891e7 0x1c82533ce8d037e 0x113c3ac81a9125a) (w 0x1274647863705be 0x64c20781908e43 0x2bde18687d0881f 0x20c460dc4391049)))) (q (q (q (w 0x34a653187d09967 0x34ae02980510601 0x20ac704c439103d 0x18fe31f8d5c9c9b) (w 0x340a18d5d1e65 0x1cfa6aec62112d6 0x16042b04e8f8cf2 0x2d3a2b0c5f30be2)) (q (w 0x340a185610c7e 0x16647478d5d12d6 0x12b426888170c9e 0xf0c33c85c509f6) (w 0x2640c44561885a 0x158431fc1110be3 0x309422c45619026 0x50c247800d01c2))) (q (q (w 0x5d42fc8193022e 0x13ec219896b11ee 0x1e9433c85c5098a 0xf2421381dc8b8b) (w 0x204c2b086790b8a 0x11ca0eec8131d2a 0x10cc247811712fa 0x1e9433c8d2f08ba)) (q (w 0x298c3e880ed0996 0x188c40986791de2 0x20243d284391016 0x2a843e841dd83ba) (w 0x204c74a81dc88bb 0x22344a7837a83bb 0x171618a82590ac3 0x4cc38b82b906f5))))) (q (q (q (q (w 0x171440948f7862a 0x253e47b88128b8b 0x20244becac90fa1 0x9140d58a6c94c7) (w 0x18c0e98217042a 0x125c09981650602 0x18e43de863b093e 0x20446728a631bc2)) (q (w 0x253c5cb8815102e 0x203418a88130b8a 0x38bc50e4c2583ba 0x203c67588fd0882) (w 0x18043118c831016 0x268c2f485e50bee 0xcec1a1827f0572 0x1ef416b8c2506f6))) (q (q (w 0x298c1be866f020e 0x2e5c40a881119ca 0x202418a8813129e 0x2d3c06e45c58b8a) (w 0x171640985c505a2 0xc542f2c2bf06f5 0x203a2e2c8130b8a 0x1ef445085e98eb2)) (q (w 0x253e33a8ef10cea 0x19d418688771445 0x3b444c8808861b 0x1e9418687d1129e) (w 0x21de3098458861b 0x253e0c28173169d 0x288e07089a386fe 0x288c39f8c270f15)))) (q (q (q (w 0x20343d28e030f7a 0x7e405385ba9447 0x7e4052827c814f 0x204c2e28a22814b) (w 0x3ca452545bb83ba 0xb7419d88a50dd6 0x12dc2d4864e9447 0xd6c05189ca8b53)) (q (w 0xc4c36449cb8f16 0x18e44e58c270f7a 0x188c0a485a914da 0xd9c511870b1016) (w 0x205c24b849f05e2 0xc3440a85bb0cde 0x1e940ee880d1026 0xb822d4c5050b8a))) (q (q (w 0x1b261a18639049a 0x1ef42f2c3130bc9 0x16a440787591397 0x171418688150d92) (w 0x309c3de45a99026 0x288e16182bf0f16 0x1e2c80f896b0019 0xdec18987bd184e)) (q (w 0x288c2d4849d1012 0x17143d2830d102a 0x16a640981dd101a 0x1e0a531c5e51025) (w 0x346a2880f1fc6 0x1a40ac804712d6 0xf641e086950076 0x28b40c447838f7a))))))) (q (q (q (q (w 0x28c052819102e6 0x166480f800d0286 0x1e2c327896b0586 0x298c3c1819b09ce) (w 0x16a407080e901c6 0x20242dd866f102e 0x205424f849d092e 0x7744068813061a)) (q (w 0x4072052c5c50f4a 0x1c2c1208a510126 0xcec1a186f304ba 0x2b940b988170c76) (w 0xbc43488189030a 0x65a161c03b0f7a 0x120426d80b3028e 0x5cc12084530792))) (q (q (w 0x25d404b80310132 0x3404cc189030a 0x38c404896b0586 0x205440687a501da) (w 0xf22161c94f061a 0x24c04a8241014e 0x309c04c878b001a 0x5d40b887211012)) (q (w 0xb0c0c4818502e6 0x204c1868815129e 0x17143d281dd101a 0x120204cc7bd014a) (w 0x24c04a89d9167e 0x309c1c2878b08a6 0x50c39080231012 0x2240ba8171001a)))) (w 0x1b40d48189030a 0x205404c800f01d2 0x7744068813061a 0x8e3de85c50f4a)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(4,16980287575),(5,127008962437172),(11,2951623180726640427013),(17,7121267463552605487157),(22,1261701),(26,73753035317191154599231637),(27,9445872508951670333652),(28,8449568142649289932933),(33,8412530502476195242009),(39,8006670638997772042377),(43,1035923583082487951),(44,33852062992223840661471248),(45,125354057506916),(56,885524789128048197636),(66,92369178460297),(67,1080969475564830864),(82,869295340913401909),(88,1080995317645107374),(90,2007227),(92,9445881515600565166263),(95,5476443726140886613743508215889926),(96,57181517307911),(99,53198086258413178867925084),(100,9335137981520325779596),(103,1040450275608043655),(110,106115154444441),(111,842257802781163667),(114,1824004580007124998),(117,382828509992763397),(122,117110136283270),(124,117661972496408),(125,7969952807728494854278),(134,959367887847833753),(143,152460957053539787164830354272960368492548),(150,9408924972660920164535),(174,4888650045273899197649841059971253),(188,137453853434003),(189,137453853434043),(190,137451504287891),(211,463926289976598566),(214,468429892288323589),(232,1824005133320118278),(235,139103321989303),(238,123708011634800),(242,127005875388551),(245,10847144912193109417993),(254,9076838540037728886919),(262,247720521641435143),(278,60480052314153),(284,220455974060076),(286,9003038031501988372648),(300,1753173),(305,132503634845841),(306,4686036000755103023157),(308,572014334193360943),(310,1216014784571498502),(312,14646962521644095184919),(313,77078282337941882249027756),(314,8449568153646822473861),(315,1139537163857698921),(316,9076811516241478590662),(317,468430989786751023),(322,277325772619590373231521382449),(326,468396903785209861),(328,65289927183382873105039463),(337,108312969494662),(341,1153060609203904657),(342,139104597450945),(343,1139534413736255540),(347,8523265057949247258769),(354,8855513613009849483408),(355,1071984270166769830),(356,127005875413161),(362,1153061708849963223),(369,8560329705974398378119),(370,101167217803412),(375,101167217877125),(383,74357129229051205103542439),(384,101167352037526),(388,382835107532316694),(390,1139543209829392536),(398,101716168220724),(399,14295408692),(408,71335183677961896652873934),(409,68727060471853),(410,15235244186),(420,13503588680687564865614),(421,572025876515348512),(429,314474552378742799696000426038),(431,1432213955031851062),(433,1085481321462112396),(434,139104396025920),(449,3099161103420054618116),(452,436884902009708561),(453,14646962510098753290244),(455,3689691126247949647876),(465,1085494519158989007),(468,134154714382469),(469,1004420926618452022),(471,38387158345440414719606809),(475,116551789518869),(480,224306412503116),(482,9445872508950864920789),(487,563012083211108429),(492,69825498570784),(499,1148557009174143191),(500,901254202544546668358113001492),(505,8523472967),(509,69825297244175),(510,38387453479846891496267846),(512,18438074320190232779202568),(514,941366133386477734),(516,1031423832416952468),(519,13892796566),(520,9408965512753544028310),(529,101553901355201108105232400),(545,1751949738842423314),(550,134702322122836),(558,118210453495860),(559,117111143178393),(561,9408965508355162038471),(562,14228693133),(578,68725852823612),(580,968380035039142038),(582,38387232159432809629687833),(583,756683903913345044),(584,9408879933364500881543),(585,1139548160047636654),(594,1567320846489067604),(596,572019281995980887),(597,309514329667076999896604573728),(607,12913288357382778961998),(619,140754603131099),(624,16779059419),(634,4612100384781706362926),(638,9445818456959042117839),(641,9224480056518964445362),(647,3984965149812410785837),(648,391835709717291015),(650,17531453724441157293981700),(653,1062977070777794724),(656,69822679736361),(659,572013783833698343),(662,311994743660251719870328553516),(665,631424986976108392361214926998),(668,970583076095590595141503926313),(670,68725181653069),(673,314474552489441285133971152949),(675,29139474259987),(680,4612194985665198686249),(688,1085485720649793719),(694,572019281996062765),(698,68726456885293),(699,37480832969673354212917292),(701,1040437629076840593),(702,20605326119329653072569700807524859948),(706,139104327958615),(713,9335156015163040694444),(715,77078319244940828349309135),(718,8892267494514810273925),(725,572019281996030039),(726,4685981960860659458085),(732,9445881518900375175340),(738,106115154255984),(739,982941922646356913473246666773),(744,1787959290313760772),(752,20937876489857849469331680205572841497),(754,132504104657065),(755,68725651234869),(756,125347882672148),(757,77380144857964065217847501),(760,13758529669),(792,106115020226713),(799,14295867525),(802,17181941996),(804,46733271146521),(814,74357977846845786507894990),(816,140754603065566),(817,125355601207437),(834,213856219611140),(835,14899396755),(836,216055242866692),(837,8523227183),(838,9335097462319832473764),(839,213858904293420),(840,222652312633348),(841,3318039),(842,224851335888900),(843,8892375604550803300525),(845,3252489),(846,3318025),(847,2292152472784079615701248995540996),(848,37480832969669508069965873),(849,3219725),(850,69825297080375),(851,3318029),(852,3186959),(853,1085494518219399313),(854,3318031),(855,3350799),(857,14905541230836763238432),(858,3252501),(859,68725651152941),(860,16617114724940539780477124055878795285),(861,69825297129531),(863,3252503),(864,212951378718396210410770571270),(865,11207688247),(866,3350807),(868,68723033874452),(869,122060220276871),(872,3318049),(873,3350817),(875,3219749),(876,3252517),(878,3350821),(879,3186983),(881,3252519),(882,3285287),(884,59380540940356),(885,216057927548972),(886,213861052039244),(887,217707194990636),(888,314462765019906119438325612568),(889,222105241501740),(890,224854020571180),(893,140204713058519),(894,3285297),(896,14295793845),(901,69825498636335),(905,4575080794194916450326),(906,1148555359034204353),(907,1040432681274671254),(908,144128933514870791),(909,9076694401208206672007),(910,1787975236655292420),(911,1157494381789184064),(912,37783064370525569305354260),(914,3187015),(915,272378244514510272473317359660),(916,3318087),(918,220458121805900),(919,222657145061452),(920,217709342736460),(921,1824007332880351250),(922,1787978535861387282),(923,1801489334743498770),(924,1148537765438341265),(925,2109625631959061982451267304226820),(927,140753663172753),(928,3318097),(930,1745043),(931,1837518131762462738),(932,139104395731089),(933,3219821),(934,3318109),(937,37480869840641306955325488),(938,3318111),(940,55528894308372),(941,3542202753600629358668),(942,463922444504342535),(943,55529364168745),(946,15301681193),(948,140752589611216),(951,76473007717344430653874309),(952,16980386011),(953,15089828488004130512916),(954,314467601055266492132563820548),(957,32946549349750620708782124),(958,119860794851527),(959,508942496181723153),(962,140752589619415),(974,1080943082923106385),(975,140752589611161),(987,122058072793223),(988,1139534415212847257),(989,83569393803297),(991,4685981937217938071569),(992,38388006963242141405921340),(993,972895729361297544),(994,4132561619850535206916),(995,562985690569449504),(996,1842001386330562566),(997,864760953953771575),(998,571992889958408224),(999,1130522268155822230),(1001,572019281593229374),(1002,9408884439714182652111),(1003,17593863946245),(1004,8301732974134400450693),(1005,15053106176229332672544),(1006,463918594066161671),(1007,1040451374381850710),(1008,314474552415622775944287592494),(1064,14610384306913283522592),(1065,1107986675685302422),(1066,101167217844357),(1067,140204712927447),(1068,9335151511563346378944),(1069,314454301432251563378183651334),(1070,1071984270166614182),(1071,391843406298685460),(1072,69826572509246),(1073,1148550411634647175),(1074,77078097870500594793889958),(1075,118209782145156),(1076,9003056068993060839629),(1077,1148539965267435670),(1078,140202229817497),(1079,12147908748),(1080,10268893316),(1081,604187283280763150677002821838),(1082,833265441161150488),(1083,125908377174164),(1084,68723033874473),(1085,9408924941870836269201),(1086,4649007398023202455628),(1087,140754603188468),(1088,15053106167432971141196),(1089,119307280056404),(1090,508967237945262128),(1091,119307280056406),(1092,1148519072331612310),(1093,833201119059836952),(1094,118209849516210),(1095,135255031472281),(1096,69825297129527),(1097,135802035544212),(1098,3172948079714691497988),(1099,106115355779241),(1100,139104395894977),(1101,139105000128621),(1102,117108257234996),(1103,84122639433780),(1104,140754468872421),(1105,5172633493303925987132044978290736),(1106,3320765255823988736044),(1107,139100570427539),(1108,117110337872019),(1109,140754468946101),(1110,27808430148951556166459412),(1111,1107986675685048467),(1112,1153060609203773614),(1113,463926289104052231),(1114,140754468872397),(1115,1080989265095893016),(1116,571992890495336480),(1117,140204712927284),(1118,97866602414227),(1119,100615381483667),(1120,37782326469233576784699438),(1121,123709488275637),(1122,1098979476430561428),(1123,1098995419416289461),(1124,828746454008995975),(1125,17181941869),(1126,38386936975519726260879436),(1127,123709488152729),(1128,116560447070262),(1129,7932928714644005372054),(1130,1139511873076895878),(1131,100615582834820),(1132,127007486173270),(1133,69823350890534),(1134,84122639843460),(1135,10268876934),(1136,508942496047505425),(1137,972878684850552965),(1138,9371954913422083276942),(1139,9076897086833690108082),(1140,1031425481885515910),(1141,33854018585810625662386222),(1142,117661972742198),(1143,117661972824128),(1144,222852783928994738480156295172),(1145,31131979925111421794402308),(1146,37783101318059662709923844),(1147,1085494516742807705),(1148,9335097462319832735908),(1149,77078024051996351167578284),(1150,3837377660034230853670),(1151,4169419059958408093734),(1152,9076626847213527859350),(1153,1139511873076895877),(1154,2398355985746165424149),(1155,633898146676441616215547707565),(1156,9445818464106941382829),(1157,833265998501306502),(1158,140204578291884),(1159,562985691106377760),(1160,4685909891719534927897),(1161,68727060570157),(1162,4686036006802416959543),(1163,28412966872745217947246596),(1164,508960090515308561),(1165,15905824860),(1166,218254266122244),(1167,140750441799847),(1168,14899699862),(1169,131956697178221),(1170,436871705521209361),(1171,563003285440045109),(1172,3320792278522472734724),(1173,1764713253186938012756388855562244),(1174,8389238853),(1175,4169459613798752854093),(1176,81919790981188),(1177,1098979476430561444),(1178,127005875413145),(1179,12953518129),(1180,106114751537292),(1181,46732801245209),(1182,9002839869819446304852),(1183,127004800630824),(1184,9335079445719279796372),(1185,2089179),(1186,1062946280693858449),(1187,79172421296209),(1188,14905541204448148529184),(1189,1148555360443678939),(1190,140204243271899),(1191,132504104607892),(1192,13826097307),(1193,16980074679),(1194,122059683446929),(1195,139102516609076),(1196,8560320698775009263749),(1197,68727060865116),(1198,29139205824517),(1199,1108004270018576479),(1200,68723839246356),(1201,936845491127328910),(1202,1085481871016599694),(1203,1031443076219043973),(1204,139103254085719),(1205,14295687315),(1206,8523260544995784310824),(1207,72543814246061062355009672),(1208,936832844864536709),(1209,828746454008922135),(1210,1794196),(1211,1148553160883421371),(1212,113260906021007),(1213,257522661147511988966958350340),(1214,117110941868084),(1215,1013428677844263111),(1216,1067415241476603952),(1217,9445818464106941358256),(1218,936845491261546632),(1219,69826572509278),(1220,11611046033),(1221,631419243840523382536120090759),(1222,10847144912742462439430),(1223,9408965501208202059959),(1224,79167588868105),(1225,1153061709118619873),(1226,9003042556540749717573),(1227,6789217052029919043685),(1228,1144046262788087982),(1229,38387490413869084560539692),(1230,9408884439714383716527),(1231,1153045214162247888),(1232,1153045214363582679),(1233,140753663172756),(1234,68727060865084),(1235,69822255308813959751778391),(1236,4612194982366663966756),(1237,14429642884),(1238,972878684850667653),(1239,101167217803417),(1240,1071953480082833553),(1241,1139548706783535252),(1242,4612194960923569856553),(1243,1139543212379906212),(1244,309518863138878035657555804180),(1245,1148519072331612326),(1246,123709488275639),(1247,101167217582213),(1248,11678351508),(1249,15435898921),(1250,4021822604766240997454),(1251,8855473099851636269140),(1252,9076843046387410083975),(1253,132504104656936),(1254,972894630453878937),(1255,124806919266468),(1256,1153060607929024717),(1257,4612194985665198825513),(1258,8523364137141049639047),(1259,468430990793498671),(1260,122057334636689),(1261,27808430148951558582378502),(1262,74357756485896009057452200),(1263,77380144857964064949264560),(1264,68723839320109),(1265,1148541614467260563),(1266,4685981960860659482665),(1267,9445881521099734106327),(1268,999900284628361366),(1269,11074175109),(1270,77078319285472674971369664),(1271,8523595823),(1272,1148557009576632468),(1273,131951059410985),(1274,28715308972093318854197292),(1275,16106987561),(1276,140200014946457),(1277,9445881516150925017260),(1278,9261364533069014925476),(1279,9445881515600564813974),(1280,106115355836561),(1281,15301746793),(1282,1080989269122424916),(1283,140202162643094),(1284,4169432557562009690129),(1285,1787975784867209222),(1286,4612122914325856264217),(1287,1098979476296319109),(1288,15053106176229601189969),(1289,140204713058517),(1290,1026921882258309268),(1291,382848854380298244),(1292,508960090381459488),(1293,14497259668),(1294,31131979875570177766735876),(1295,126457864577158),(1296,414377897445457925),(1297,8892199935569375207444),(1298,1108003718182658226),(1299,4575067281746565644332),(1300,106115355779217),(1301,1787959291186192388),(1303,495453140528062505),(1304,4685981958661636284457),(1305,2292184663456304618860934349520912),(1306,972895723387936791),(1307,69825498669118),(1308,1837530776884428881),(1309,508960089911697440),(1310,140204713083121),(1311,99515802632324),(1312,69826370822199),(1313,2576145827361938065877155711721504),(1314,1787976884513071108),(1315,68726725288027),(1316,1148536114761842854),(1317,69825498570814),(1318,119860458823823),(1319,69826371133531),(1320,3173083187703512612868),(1321,14942295096402295554124),(1322,4648863265240792809516),(1323,16778748085),(1324,1153060604975808660),(1325,68725987065933),(1326,1148553161084747969),(1327,257510570782376071020819980305),(1328,1085487370991141009),(1330,508942496047636512),(1331,554661822953488527313731788948),(1332,1148557008100139191),(1333,68726725288021),(1334,33853944789827131569438764),(1335,12839366271999205343308),(1336,140204712845505),(1337,16980336855),(1338,14429888659),(1339,6494006100305684603015),(1340,140754603188439),(1341,33854018585804027250196524),(1342,30830006724624797642440710),(1343,4685972947613352853567),(1344,175375997321260),(1345,981896878684758151),(1346,563003286044188704),(1347,279253415681531925),(1348,4648867771589467684908),(1349,1026918033095172228),(1350,37480722248671019093557292),(1351,1002760449472315026431040233493),(1352,15089819488501457166344),(1353,1736791),(1354,572010485097603104),(1355,57181517045767),(1356,123315119582646988293447712),(1357,4685981960860727042128),(1358,69826370838587),(1359,34088551653395),(1360,118210453495989),(1361,17593863929875),(1362,1819489987478298665),(1363,138554573168788),(1364,1153061709319749847),(1365,9445872438574402109488),(1366,999917327058567313),(1367,468430990793433129),(1368,134154915848373),(1369,1148553159339720854),(1370,34155991781788153232621605),(1371,69826572435535),(1372,1108007568621101079),(1373,571992890025566240),(1374,47832447131655),(1375,4648867771589669011500),(1376,95118091780241),(1377,123709353918617),(1378,17114587340),(1379,106115154485424),(1380,117110941868213),(1381,8449626711987857039533),(1382,972895730905170070),(1383,563003285440167968),(1384,1148555359906676951),(1385,122106193677446371126640672),(1386,2361457992901419450412),(1387,139104395731120),(1388,1004420927289540672),(1389,57181517258799),(1390,3542180230654153293840),(1391,73751559361460586662789268),(1392,4685756755037546512428),(1393,1148557009375445207),(1394,140203907358896),(1395,1148553160883462366),(1396,14967038078),(1397,292764215503224854),(1398,4575283472122811891761),(1399,896276805966422054),(1400,1148557009375445175),(1401,2271790826856705208398020044193808),(1402,33852284393686771224117264),(1403,106115288719412),(1404,4132476041012858945552),(1405,486445941138726917),(1406,314465183056012789434441646124),(1407,1139544861982441644),(1408,572019282062991408),(1409,9408924972111030304961),(1410,3099287203109908037636),(1411,1148557009375387855),(1412,9408974517205159870566),(1413,9408947495606255362220),(1414,463926292258414633),(1415,1837515932202229766),(1416,3320801289020396634130),(1417,382828510462550021),(1418,567505785623003212),(1419,30528771529027799841030148),(1420,468404600970747940),(1421,936845489248256133),(1422,1769943792292634630),(1423,1153060609002873019),(1424,563007134804648013),(1425,468430992605569056),(1426,68725651284027),(1427,68726255427661),(1428,468430990457823264),(1429,9445701345220748083264),(1430,9372080965826292457557),(1431,1148550411634589889),(1432,972894631258914949),(1433,1135029716073300092),(1434,77077913376038260135559344),(1435,633902378211985201893505482950),(1436,1824027674583752780),(1437,1783495277937418316),(1438,70126220825214540153864254),(1440,14967038156),(1441,468429892825489444),(1442,1148536114828992690),(1443,2515249074903823188992562502352900),(1444,5172623585253866492178130500108422),(1445,563003284902903825),(1446,118209782366374),(1447,132504104681649),(1448,1130504673687797908),(1449,1108007568552812567),(1450,9297978721614351212598),(1451,73752887527039391577096340),(1452,1010196855121254340687550840876),(1453,69823350890518),(1454,13758529681),(1455,936845489248239751),(1456,117110337872050),(1457,792713258406576263),(1458,8412548563055132721192),(1459,9297969744653746610197),(1460,932341889620869256),(1461,77380587638373577205080233),(1462,130307430326404),(1463,4169428067156857503780),(1464,56629211357231),(1465,1139543212245393585),(1466,255033179546521786634096230404),(1467,57181517520975),(1468,292766964148019217),(1469,631423777459952433327488295118),(1470,454914145603756037),(1471,68726725025845),(1472,131407076188294),(1473,33853944789819433645621292),(1474,562985691576115232),(1475,123709756227734),(1476,139103321989304),(1477,10402971780),(1478,140202833617080),(1479,9076834030941080043657),(1480,8892375604549394137252),(1481,16107503721),(1482,828762948495392903),(1483,139104395731128),(1484,689131017068421252),(1485,140752589643984),(1486,508960090381033489),(1487,74357424381469331006079110),(1488,689131017068421254),(1489,508963939410173999),(1490,972878684850651271),(1491,936845491127328904),(1492,139105000005805),(1493,572019282331623472),(1494,628938829810234465041041039413),(1495,1148550411634614491),(1496,68725986992188),(1497,9003096605238333579428),(1498,828746454143213701),(1499,100615448576132),(1500,12282159236),(1501,8892393620049025999012),(1502,90716957900901),(1503,562985690569318417),(1504,122056999092359),(1505,1040450275608289415),(1506,140203907539137),(1507,12147925126),(1508,122605681148044),(1509,9445881516150320717996),(1510,563012082606809141),(1511,1144031413340717080),(1512,9076870068535266394247),(1513,436884899660742676),(1514,127008694263961),(1515,59927746158624),(1516,1819489987142729748),(1517,292763116058812448),(1518,123708951093398),(1519,9445881521099398504670),(1520,140202162692249),(1521,1153061708313141455),(1522,1153061708514468047),(1523,1040450275608019079),(1524,1148541614937473217),(1525,15302565940),(1526,140754603065569),(1527,140754603090127),(1528,139105000063189),(1529,14647165178680061501444),(1530,9335178535359664046286),(1531,1108004270019043478),(1532,4685909894469454929945),(1533,8560329707622524969126),(1534,436884902143926289),(1535,1108007568621101191),(1536,8191327264457945718919),(1537,562996687028002841),(1538,5152341178370962201361577613508743),(1539,1108012516826079367),(1540,9335137996365948010660),(1541,1139543212782297220),(1542,2535452245765937192140834678652932),(1543,572010484829003831),(1544,972894627769155719),(1545,508960090515251217),(1546,1108007568553926791),(1547,4648867770489754714134),(1548,139102651064473),(1549,139652204838999),(1550,77682855991259633280303281),(1551,122059683446919),(1552,1130525566757953671),(1553,9076811514592278274198),(1555,436871705521192977),(1556,968373436022988947),(1557,8302007728900203028615),(1558,138554573168781),(1559,8449613206687674122437),(1560,887265758219247657),(1561,972861642083852297),(1562,571992890830938160),(1563,140204712829121),(1564,29140346839060),(1565,1013428127484280985),(1566,4169459613797343305769),(1567,68723839246372),(1568,1085480221950484616),(1569,563003285440143392),(1570,2597141),(1571,1031443076219510932),(1572,128108541542441),(1573,77380661380308926557970608),(1574,972895727280881800),(1575,74357424408491479600316550),(1576,118211795656857),(1577,508960088569397265),(1578,1108005919353659542),(1579,139104396026081),(1580,968374537145335958),(1581,140754468642868),(1582,140204713058533),(1583,1148555359906676919),(1584,2576175538829833489089161882615852),(1585,8389042221),(1586,999917878961954966),(1587,8449437548707872800916),(1588,126459138875433),(1589,30829748465705265861550086),(1590,1148518522240155798),(1591,1040453574210543748),(1592,4612122903329531928601),(1593,140199880671404),(1594,1148550408278778001),(1595,1040453574210543766),(1596,3837215523849904463880),(1597,1040432681274720422),(1598,15436669071),(1599,4169432557562143907857),(1600,38386715538020300621275180),(1602,88859885128351824077979654),(1603,1085487370991157393),(1604,76776087812561766127648923),(1605,9003096602489420095684),(1606,47832917008409),(1607,68725651185709),(1608,67707742059747067812823188),(1609,14351859657960319279148),(1610,16980295893),(1611,604187585475324561788092661965),(1612,131957436235919),(1613,69825498636350),(1614,72846562344937562689806512),(1615,122060220711095),(1616,140204713058535),(1617,626473226744648405331644784657),(1618,572019281995767863),(1619,12483657775),(1620,69826371133527),(1621,9408924972111030304974),(1622,25691813736845591783325700),(1623,3468379737510098706453),(1624,9408965510005369061569),(1625,139652339761278),(1626,9408947495057036656859),(1627,9408979025751449460929),(1628,936832844864520327),(1629,140752589619407),(1630,1040457422433755271),(1631,2535581003922877761965156278419502),(1632,16778748087),(1633,1139537711398584407),(1634,436884902009765913),(1635,972895729361297556),(1636,56631627399206),(1637,140754468872365),(1638,3099161102320341663748),(1639,1139534415213011092),(1640,125357547167876),(1641,140750441865369),(1642,3505268729757492150293),(1643,139104395829441),(1644,60480052568102),(1645,56631627014151),(1646,1148550409083887668),(1647,1837521980522930254),(1648,468430991934283783),(1649,1253523),(1651,83572547723273),(1652,968379483134885942),(1653,463926291520200745),(1654,9408924967162288283820),(1655,1153060608935755924),(1656,14905541203348301398060),(1657,463926290647785513),(1658,55528894136325),(1659,3837386660635610390535),(1660,968375087236694163),(1661,56628540153878),(1662,140754468692149),(1663,125357279027305),(1664,9445746397715602505880),(1665,972894627769163909),(1666,33539064520742),(1667,138001058816150),(1668,391843405828882440),(1669,14295408774),(1670,9445872493553204494360),(1671,31133160660864922755940356),(1672,508963939276136516),(1673,47832447107091),(1674,27203708975708465048772612),(1675,1918569482702643314692),(1676,722988418703555085364703068164),(1677,14315123789751604518916),(1678,47832447107097),(1679,8301994201055266668677),(1680,16107995241),(1681,1148555359436914863),(1682,959372835650085017),(1683,869287647083921543),(1684,140750441865268),(1685,101167351799943),(1686,1148541614467629206),(1687,1153054010859307213),(1688,6510305360),(1689,831929559901816493596499083329),(1690,1139534415213011140),(1691,2515298598550983041090666382344268),(1692,1801492083522568210),(1693,68725651284013),(1694,10256777048639016206354),(1695,8191327264454321799303),(1696,125358553464919),(1697,69826371084375),(1698,125908376780933),(1699,38386900045993434027507756),(1700,3099323249499515797510),(1701,123709689569425),(1702,140204712927415),(1703,53332622811168),(1704,4685909879623900274705),(1705,30829305680793252013326340),(1706,9999646744),(1707,869292044929081486),(1708,927833342795235472),(1709,71939646596753318401589398),(1711,1475820599486753849348),(1712,30225359338369546704797702),(1713,17531416839961858464342022),(1714,14905261978522136944672),(1715,486445941139054637),(1716,69825901027375),(1717,1108007568621101239),(1718,1459212463857246217),(1719,1153045214095081625),(1720,1107986125795041430),(1721,999917329071923353),(1722,8707894651364148945029),(1723,7932928714642998476932),(1724,1753300),(1725,69823149563951),(1726,38386715538020300285730860),(1727,314474552341826793549437788213),(1728,572019282331631695),(1729,55529699713069),(1730,125906363785385),(1731,968358042658816132),(1732,1783478785128718412),(1733,13503521126143398363185),(1734,9076829509747119399065),(1735,1067476821644869837),(1736,117111143178373),(1737,69823350931503),(1738,972894629849669782),(1739,1148550411634647206),(1740,252566971723193293342576549927),(1741,1139534415213011077),(1742,74356870835014338048475289),(1743,56629010030633),(1744,463901001410486280),(1745,382835107062530056),(1746,37783101318059662709833774),(1747,33539064520726),(1748,68723436593172),(1749,869294244891926661),(1750,572004985794387993),(1751,1040432131384615062),(1752,1148541614534877319),(1753,139104396083425),(1754,968375085223280776),(1755,118209849516198),(1756,1842007985816510510),(1757,572013781887410217),(1758,134154915848339),(1759,37782252628212986168188974),(1760,436884902143983641),(1761,161082346160172),(1762,68726725238869),(1763,968375087236694169),(1764,135802035544228),(1765,139103657705574),(1766,34156250045217882449068076),(1767,4612194981816908029993),(1768,162179173105668),(1769,2576175538225075449395465706487852),(1770,34156176249234388490338350),(1771,84122438606985),(1772,432397796801888332),(1773,2089231806845364739541193338298372),(1774,255033179546553312932274577429),(1775,17531453733450004876681220),(1776,69825901371471),(1777,123709488275664),(1778,14942326625993236824068),(1779,382819713698390024),(1780,69826370871355),(1781,8523489359),(1782,3837206520499544596488),(1783,74357498236005664011919492),(1784,490945691066671136),(1785,508942496182009897),(1786,68726725271643),(1787,1040432131183100036),(1788,1842020078028251140),(1789,68726724976693),(1790,1107986125795172502),(1791,27203708975711765798461486),(1792,563012080190865453),(1794,30238046232583),(1795,391843405828792327),(1796,126458065109079),(1797,30829748429675369062522886),(1798,1010193228048634083570570797104),(1799,1010196855158192875277879296077),(1800,1819524072808636460),(1801,968374537145335943),(1802,139104060448961),(1803,125908578640005),(1804,13221658757),(1805,4575080794195117850668),(1806,17114554518),(1807,67707742059747067812823176),(1808,57181517373487),(1809,2398355985748178935849),(1810,4169432579004164341805),(1811,9335115478367811158180),(1812,140752589643992),(1813,391835709247488007),(1814,508963938873499696),(1815,468412297619251205),(1816,77077507516117049700319382),(1817,1139548160853287093),(1818,1148555909729673388),(1819,123710025187532),(1820,1148550411634614494),(1821,68726255222829),(1822,5963285945831363350983996258435077),(1823,184661330094096391),(1824,9003020031948831785108),(1825,140204712927445),(1826,58035117810536893215408182),(1827,15089675365617135403014),(1828,69826370871351),(1829,3691061255),(1830,126458200227942),(1831,139103321989296),(1832,454899300049461268),(1833,631425591254541697852643811367),(1834,68726255263789),(1835,9482775009796506255552),(1836,972861642219069573),(1837,1026926829188096052),(1838,139100503318681),(1839,8264708851355110244376),(1840,139105000063155),(1841,5922721126019523290836145675747332),(1842,68726725025851),(1843,869295344537772182),(1844,139104395731130),(1845,9408708772937214402710),(1846,9408911456361258533036),(1847,10847144930335655264275),(1848,468400752277233669),(1849,7305658334849832984711),(1850,292763115857453076),(1851,4021858607171692167176),(1852,7305658333200229924999),(1853,69825297096763),(1854,117108257235078),(1855,1148550411634647238),(1856,1085491219885859022),(1857,1783487578738401321),(1858,936828446482432135),(1859,68723436593188),(1860,29139809763333),(1861,46732801286149),(1862,869294244891926676),(1864,13758734484),(1865,14905478154053499658272),(1867,72846562326921515114274992),(1868,2576175538829759720132764454305838),(1869,272378244514384152990912233476),(1870,139102516707476),(1871,752176461297090601),(1872,1153061709118578919),(1873,4612172457768235868181),(1874,4058752127206894788649),(1875,9408979020803109339222),(1876,7084364945110549839896),(1877,9003096605238333579460),(1879,9335178533160573640852),(1880,4169450606598088564777),(1881,15089684372816524361732),(1882,10773389486384832880644),(1883,1148541612991094937),(1884,132506252222648),(1885,101167352037511),(1886,1819489987813892140),(1887,3837138962656239214599),(1888,468400752277250055),(1889,8523210791),(1891,106115288473640),(1892,255033179546521786634096271364),(1893,257516917532217056534332588038),(1894,1085494519158710445),(1895,1153061707843354843),(1896,4685981960860659916841),(1897,563005484933021741),(1898,563009333223759925),(1899,247607655189311302961283088390),(1900,1819489987679658030),(1901,534848132126051355842718105745),(1902,8264952076524132671509),(1903,77078245453459833969107097),(1904,1153051811836051661),(1906,562985691710447648),(1907,792729751416569992),(1908,14315123785353289572356),(1909,144128933447737351),(1911,11678154897),(1914,292763115857379348),(1915,138544975421525),(1916,508960090515578897),(1917,100617327526020),(1918,140204712960225),(1920,4169432591649823129647),(1921,1148555360443572417),(1922,508942495712141344),(1927,1842018978516606982),(1929,69826572173359),(1930,828746454142197769),(1931,14905541237437054328885),(1933,1139543211977195727),(1934,122057469034646),(1935,1157557610485874752),(1936,77078245480486929828659350),(1937,572019282331631663),(1939,1157548813856194702),(1941,2361467000100808409132),(1943,88255274563517779733061636),(1946,30830818381368988665061396),(1948,628947897750361596845895303334),(1953,74357830281905344559308966),(1954,139104395993295),(1956,140754468774062),(1957,508966138500735024),(1958,1148555360443424943),(1960,468430990793056263),(1961,11207630870),(1962,37782363340203724858834988),(1963,4648867771589668995111),(1965,311987186397950438710744129558),(1966,1153054010859258061),(1967,14698053772),(1968,4169459613798484017169),(1969,88255274473445787185610756),(1970,134154713972870),(1971,30225285519868054475153412),(1973,140754468946099),(1974,15089828479207433445385),(1975,72846340961463739788607638),(1976,4575080794195117850661),(1977,4575080795294830805029),(1978,10268844165),(1979,495453140528324615),(1980,117661570228367),(1981,34154294447124747430969348),(1982,51682885427207),(1983,1076461478293659798),(1984,1026943871617933408),(1987,1026913084218613784),(1989,140750441619496),(1991,1139543212782469326),(1994,17181941987),(1998,436884902144081945),(1999,1085481871150817416),(2000,1153060608935755797),(2001,486445391383175204),(2002,139104597410011),(2003,72846562344937562890952871),(2004,436900846203306001),(2005,972878686863958152),(2006,292756517445337105),(2007,19647295310230786880356356),(2008,1153060609606852813),(2009,238713322386694149),(2012,1153045214296473804),(2014,140754468774061),(2015,38387564205351728073662512),(2016,123708950888593),(2018,1040432131183337622),(2020,1040453574143295638),(2021,106115020169364),(2023,138000991568022),(2024,139104597410019),(2025,1157564208629399648),(2026,4169459613796068098093),(2028,38085258954455229361668140),(2029,14899962006),(2031,1153045214564835473),(2037,124806919282838),(2039,15435898981),(2040,15436906601),(2041,1153060609002873059),(2043,16108011625),(2044,30225543832836829366861830),(2049,101167352037529),(2050,14905541204448148553760),(2051,463918594066292761),(2052,90716957892709),(2054,1139536612088504494),(2056,1153061708514410700),(2059,1031444175731146949),(2060,29138400387077),(2063,14295376005),(2066,508963937866588197),(2067,1153060609002782926),(2073,727940178934492593807220351012),(2074,9445813959957289730241)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x65c0bf84ad018d 0x3405181430322 0x309c4b581110f16 0x38439088091446) (w 0x2034409830d102a 0x2942e287a503ba 0x204c2f280230f7a 0x202455082588047)) (q (w 0x8e01187d11592 0x39a2044c969104d 0x374a04cc81312a6 0x1740cb40a5893e) (w 0x31e07488f0814f 0x2522161c3370c91 0x3582186c7cd1db2 0x10d22d4c2dd01c6))) (q (q (w 0xe541e445bb8806 0x130e2618ece8bcb 0x407c390c7450019 0x23c659c86b28f07) (w 0x13fa4a4c1ab0a15 0x5145f344ff885e 0x25a61a086f492a7 0x1f42511c7730fb5)) (q (w 0x330c40540438086 0xeb41634a2d902a 0x249c02142c78b66 0x2a8629e88a494c7) (w 0x2b26167810105d9 0x2cfe0b38e591731 0x3b925cccb310791 0x39bc0794c25869a)))) (q (q (q (w 0x330e26e8c6e9907 0xb7c360c0470d81 0x33961a98b5b11b6 0x1b0617b86c105e9) (w 0x35765ad81171f91 0x388a5f1c5bd17c5 0x361c63b4d61867e 0x30361a18c0c9b0f)) (q (w 0x4bc63b4dd385b6 0x4d45664d879b0e 0x39c0778c0c959b 0x396605481949c07) (w 0x2b0672c8ac118e5 0x10da72cc0fd02e2 0x3a3e4a88183011e 0xe2a74ac5a11b49))) (q (q (w 0xe2e1068b131e1e 0x74c705825d1e71 0x374c17c4ead8a46 0x3b162e882f69ba7) (w 0x21e416e85c70ddd 0x3b8e26588289d9f 0x324a5b7c1db16dd 0x13540bd4c93869a)) (q (w 0x19142c9864282f7 0x3bb680b84508b27 0x1a1e26e813f0d0d 0x5a2778c171081d) (w 0x1f42779c10708ee 0x137c2084a0f941e 0x3bfe5a78ae48823 0x115a783c4df12a9))))) (q (q (q (q (w 0x17e422c4f098bf2 0x21d643a87d09e17 0xd6a786c507089d 0x13b2640c6531902) (w 0x32fa788cdeb096e 0x29041e784bb06b2 0x350e6a1864f0ca2 0x258c0658055143d)) (q (w 0x3842065cc7d0126 0x3d7c1e44963970a 0x3b44564a1f8726 0x23c50f8458970b) (w 0x230e46187d0943f 0x1f422dcc4dd0b71 0x135c1e44105820a 0x134c5bd4bef97de))) (q (q (w 0xb3c3e84b7b878e 0x63e0c78060859f 0x62278cc49709dd 0x17e44fe41138226) (w 0x325e3098c9693fb 0x176a792c3cf0781 0x16a2794c5a30d16 0x3cb6199833b134a)) (q (w 0x1f42798cfbf06e9 0x9345d5431b8636 0x2f5e5eb8b7e9757 0x1f42799cd2f0791) (w 0x7143e849cd939a 0x6e60dc87d0838b 0x1f42173c2e70fa1 0xbbc3e842eb85d6)))) (q (q (q (w 0x214e42987d085df 0x1f42174c2e90fa1 0xb943e842ed85da 0x21be43787d085cb) (w 0x1f4242ac8550fa1 0x3f43e8410f821e 0x40608087d081fb 0x1f42084c1090fa1)) (q (w 0x18443e84115822a 0x185e30b87d08c23 0x1f4230ac6150fa1 0x6fc3e843198632) (w 0xc3e18787d0837f 0x1f42188c3110fa1 0xb343e842cb8596 0x7060e087d0859b))) (q (q (w 0x1f420e3c1c70fa1 0xb5c19441cb8396 0xc9616b83248653 0xc82191c2d70645) (w 0xb5c0e6432185ae 0x22ae45587d0839b 0x1f42499c9330fa1 0x240c3e848c5918a)) (q (w 0x26fe4df87d09207 0x1f424fcc9f90fa1 0x29d43e849cf939e 0x8f611e87d094eb) (w 0x1f42226c44d0fa1 0x1c043e844898912 0x2b7e56f87d08e03 0x1f42563cac70fa1)))))) (q (q (q (q (q (w 0x2d843e84a5994b2 0x285650a87d096c3 0x1f425abcb570fa1 0x30a43e84b6596ca) (w 0x319e63387d09853 0x1f42628cc510fa1 0x33f43e84c7598ea 0x349669287d099fb)) (q (w 0x1f4207ac0f50fa1 0x37243e84d919b22 0x35c66b887d09b93 0x1f426fecdfd0fa1) (w 0x38cc3e84e5d9cba 0x391672287d09c67 0x1f4275bceb70fa1 0x3aa43e84997932e))) (q (q (w 0x3b7616b8edc9d53 0x1f425e3cbc70fa1 0x31cc3e84daf9b5e 0x36166c287d098e7) (w 0x1f42449c8930fa1 0x26bc3e84f379f96 0x28fe51f87d0935f 0x1f424a0c9410fa1)) (q (w 0x23543e848a7914e 0xb2616487d091ab 0x1f4249ec93d0fa1 0x3a343e84935926a) (w 0x43608687d09d1b 0x1f4222fc45f0fa1 0x22a43e849b39366 0x18c631887d09153)))) (q (q (q (w 0x1f425b3c2d716cd 0x2b2c3e84d759aea 0x1dbe3b787d09597 0x1f4234bc6970fa1) (w 0x23a43e844098812 0x9d613a87d091d3 0x1f420aec15d0fa1 0x2d443e848d391a6)) (q (w 0x36ae6d587d096a3 0x1f426c6cd8d0fa1 0x231c3e84a6794ce 0x3b6e16b8eda918f) (w 0x28b2564cac90fa1 0x3b343e842d785ae 0x396672c87d0945b 0x1f42560cac10fa1))) (q (q (w 0x295c3e84ab19562 0x44e08987d094af 0x8623e8c0131275 0x38fa766c5550532) (w 0xfdc3ad4e3f823a 0x68279dc6510ca6 0x17440ab4f3d9412 0x3d0671788f49e7f)) (q (w 0x23d27a3c0ef05b9 0x14846ef48f58876 0xd5c42d4ddf85f2 0x17d41ee851a90b7) (w 0x3a474445f58b02 0xbd41ab8dde9d13 0x2dd26efc1a9034a 0x1a2c6ff4f4f9482))))) (q (q (q (q (w 0x36042eb8df5065a 0xf3c32786510c72 0x19dc4e88fb89beb 0x199472b866093a3) (w 0xb343054dff8c32 0x2ef4172460b8c5a 0x3d544ad4bbd8ad2 0x26264c48c729caf)) (q (w 0x3a6e6e681a91d35 0x11d4776c6131dd9 0x3d7e23d84549eb3 0x3ad24b4c33912d1) (w 0x370e2b485711b86 0x350a75ac5691be9 0x9246b34d439952 0x18ac269865a9acf))) (q (q (w 0x302c69a465b8c36 0x1fca605cdb31b36 0x208c41c882f137a 0x3e0e0eb87e49ed3) (w 0x1fdc7c2c815101a 0x405a7c4c35506b2 0x11d469a8bf71846 0x3e4600580429f1b)) (q (w 0x3e4e2fb860305d5 0x26e6227892d1371 0x30444a4f97893a 0x375a7ccc43d05f2) (w 0x3e6e0b4816b01ee 0x267a73bc1a51ced 0x4d4239499f87fe 0x113c1ea86f09f6b)))) (q (q (q (w 0x28420e80169f6f 0xcf470540178542 0x15e2050cff91dae 0x18ec5bf857987ae) (w 0xf644524ed7867e 0x3eee03482189f73 0xba2774cc931dd1 0x9bc17a4fbf820a)) (q (w 0xa0c2ed8fc384d6 0xb3c45e4fc78aaa 0x3f2623e8ba4917b 0x3f2e1a98d9f14f5) (w 0x3a1c6fd81ab0af1 0xa0c7804235846a 0x3c060cd878e8af3 0x146a02ec05d0e35))) (q (q (w 0x1dd238dc583038e 0x12d468e89110a4e 0x1804573452781d2 0xd6e52d835a8c03) (w 0x24742788b4b1b11 0x1226433848895cf 0x1dce3b985110f91 0x13443368d2f17dd)) (q (w 0x3f360e28ade97df 0xf224b1c96306e5 0x17dc32e4fd7992e 0x2f963368be48cbb) (w 0xbb27eec43f11d5 0x23c1b14fe1838a 0xd2c7dc436398ea 0xddc24f84970492))))))) (q (q (q (q (q (q (w 0x18ec5bf819d1b26 0x12c478c4249867e 0x231e18888c69e33 0x12c6b14fb98c2e) (w 0x358e31584e08097 0x3f8e047810f0311 0x2ebc33685eb0791 0xb6a2f5c5570b62)) (q (w 0xfbc5ac4fe5848a 0x14640d1893a9fcf 0x26564ca844e9fd3 0x35aa360c0ed0d81) (w 0x169c3284fed8c46 0xbec0ef8ad49feb 0xbd27fcc11d1b4e 0xbda0efc35903be))) (q (q (w 0x22b27fdc2f5008e 0xbb21e6c44f079a 0x166c52148ad9262 0x290e3148a569263) (w 0x143a52bc0ef19e9 0x18d4227450f849e 0x32ee33b8cba9ffb 0x32527efc4cf1fbd)) (q (w 0x32ee65d8fff88ea 0x1e9465d87b91af1 0x19065b58640a003 0x247c19288970809) (w 0x2e2427d858d047e 0x101633b8e151e92 0x2e5c2bf86410649 0x277a320c60d0cee)))) (q (q (q (w 0x3fc46908cff0b66 0x111c28445b38a82 0x159c40781b1162e 0x1c4c70a8405023a) (w 0x131c0a583eb05e2 0x3b416f82dd04b2 0xd9c8008cbb1012 0x242c72744058c66)) (q (w 0x140465e8b890a76 0x3fdc5c9861f11b2 0x19dc2d985410c82 0x202421c8259080a) (w 0xbc465d90010296 0x335c3b883c8880b 0x225c1bf4447880a 0x190c1be8629064a))) (q (q (w 0x14ee307867705e2 0x19142c9858d2069 0x101433b83c90c4e 0x3b8c27d4405888e) (w 0x1014322858b07be 0x1912202c45b0cee 0x40d432245939dc2 0x141433b84cb0b26)) (q (w 0x202412c8447080a 0x189c4e844058a76 0x19dc307847b0c86 0x10143dc82591012) (w 0x101418d8b88880b 0x189c7ff89d08a77 0x202420286771156 0xc640df82e48b67))))) (q (q (q (q (w 0xabe20282ae8c83 0x11ca321c58b0791 0x132c2c984fb0efa 0x2504070848f022e) (w 0x17fc30882ab0f4a 0x123e33b88ab0c4e 0x105421489f30bb9 0x2e4c40984c709f6)) (q (w 0x123c2bf858b0792 0x22ac32286270ace 0x101433b82af0f7a 0xabe2d982590a76) (w 0x354a202cffb1c15 0x35c53e448f9ff6 0x57c239453b800a 0xd646bd415f88d6))) (q (q (w 0x3ecc348830c8b27 0x16ce0888a1e861b 0xf3c6f483551a8d 0x244c2cd8861130e) (w 0x169425d83fc8cef 0x7e462c43fd9bd6 0x1a0468647718292 0x242e6c287bc8efb)) (q (w 0x19ea4e8c90d1145 0x1a1c1bf81930996 0xd4c13249df82e2 0x46408e8684943f) (w 0x368c01f898c8d0b 0x1b5436f868505f2 0x318c678498d9e5e 0x2d543f34a7d86b2)))) (q (q (q (w 0xf242f28b90962f 0x2d562078d588bcb 0x1fa25b5ccf70619 0x1ca5c8c2af03ae) (w 0x2aea65dc1290006 0xf044b189690d16 0x67c5a58f190e5e 0xc6c23b8cc692c7)) (q (w 0x8c43de4abb913a 0x32f630882e88463 0xba2678ca750019 0x1ef22fdc5fb0c12) (w 0x9fc31841c18382 0x68c0828e8c99ff 0x1ef40318cff0432 0xac55d839899ff))) (q (q (w 0x14045d9851d0b02 0x15043b289c30c2a 0x2aee3de85551026 0x33741678c891851) (w 0x140430f89c9001a 0xa43b289c30c2a 0x15042aa88131576 0x18cc3de880b19fe)) (q (w 0x2aee22e87e49393 0x1e72378cf110de1 0x4146da479d928e 0x202c18d89c9128f) (w 0x6242c5809c9393 0x26cc0e581c70c8e 0x184418d8105135e 0x2764e488151cb6)))))) (q (q (q (q (q (w 0x28024d9c1cb1b55 0xc6c04e8fbf059a 0x2764e488150c22 0x27604e81051e6d) (w 0x8424e4c13b1ae1 0x2e9c6394bb3803a 0x18c25d3cf9f18ea 0x299a545ce8d1516)) (q (w 0x299e04e845b1a4a 0x19ec00680091f91 0xdec1be82cd169e 0xc6c545861505d2) (w 0x2a2e533809d08b6 0x2a2c454812b1921 0x2a2e18d809d08b6 0x185c004823d1839))) (q (q (w 0xdec0b6837d08fa 0x116c54589b3137e 0x8f6533831b013a 0x2a2e2fc860705d1) (w 0x3504409831b132d 0x32f440a810d19ba 0x27418d82e90c2a 0x6040c68164821b)) (q (w 0x6360e78663137e 0x2e9423e901708b1 0x9440c689b3001a 0x299c318894b09be) (w 0x224c04e845b0cca 0x3a3475b831b1516 0x63608682cf0bfa 0x18c450082510589)))) (q (q (q (w 0x3a3475b831b14ce 0x63466e810d059a 0x225c167817c821b 0x1904693837b001a) (w 0x28520bec31b1516 0x5f418d82e90c2a 0x20845de881c831b 0x2745c488150872)) (q (w 0x27618d817d1726 0x2e920bec47b1399 0x90409880af1e4e 0xb3c4d981c7001a) (w 0x3a340c682cd06fa 0x8f40be809d0636 0x43411e409d821a 0x41418d809d1d72))) (q (q (w 0x1e603c87bc813b 0x3d7a086c42d1add 0x18146584131820e 0x2cba0bec4d90faa) (w 0x31041e4418d89ba 0xb1607a82ec847b 0x279a18dc3151b8d 0x357a26cc6250c36)) (q (w 0x5540ad8119023a 0xd3c14586f48c63 0x1f346dc837306ee 0xae615c825a8c83) (w 0x3924331c3f714f5 0x252e7c48f12912f 0xe0a4cbc56f1535 0xbdc7fd8383803a))))) (q (q (q (q (w 0x273618789029367 0x279e24c84a11e75 0x80a50ac9f90f5d 0x2ab40cb823b0146) (w 0x12045cc4a6789ba 0x2e264fc87a49537 0x38c202bc0a900ad 0xc3c4444b938596)) (q (w 0x206a5c9c2cb1726 0x209c04a84390226 0x3c1c6fe8a670792 0x2e4c3c88c6d1c3a) (w 0x6740cc861d0596 0x3f846394a679712 0xc3c42a800c9727 0xf746c8847e90ab))) (q (q (w 0x2e961e484f909f6 0x17e45d285c31725 0x43c268899317da 0x9f43ec80869327) (w 0x72c6398b570166 0x43c17681c50052 0x622043c5f90cae 0x3d346398097812e)) (q (w 0x264c1b3810f010e 0x52c2688bef196a 0x21c2f883c8810f 0x43c42a82cb05fa) (w 0x4f40068bef196a 0x134430e81470286 0x2e240ce8a67101a 0x27745458c5e810f)))) (q (q (q (w 0x2154006810f010e 0xb2c2688143027a 0x674533880d0c3a 0x17e47e640879712) (w 0x25dc62f825d0482 0x39947a585991fb2 0x192c1b3856913a6 0x187448987bd052e)) (q (w 0x207404781128167 0x148c21c80b30f26 0x13445e382c90016 0x208217ec2cb03ca) (w 0x1e5c21c808f0226 0x134471c82fd0227 0x20543de81130aaa 0x35342688e390592))) (q (q (w 0x343d281991016 0x4cc0f28147027a 0x1672089c0870596 0x18b40c58363190e) (w 0x2cc4f68ac1106e 0x43c41c89431792 0x2ee404780891f02 0x6640ce87911066)) (q (w 0x51c005852306ce 0xbf604381130592 0x2cc3d883631535 0x244a18bc9102a) (w 0x10e43c087a7011e 0x2f1c72f8f87033e 0xbf43d687a9001a 0xbc40f2813d0592)))))))) (q (q (q (q (q (q (q (w 0x2c291864b0596 0x27e40898147010e 0x5c404b800c8167 0x13440c98f1d178e) (w 0x25e16581e51f8a 0x1e02089c0870166 0x1eac5e3819f1312 0x21bc7f1800c8593)) (q (w 0x6640ce87910126 0x7947e28c730592 0x21c05982cb0226 0x10e43c6408793f2) (w 0x17dc17440b38f1e 0x44e1658053060e 0x4240b28029135d 0x32164c1330622))) (q (q (w 0x4140b28113117e 0x44e16481330622 0x3a12164c2cb16c1 0x6441e4817f085e) (w 0x17fc27080531f82 0x66405983010146 0x43c5dc8bc70f4a 0x44c31182c91126)) (q (w 0x26fc3ec81808593 0x6060878853011e 0x2cc0c08bb910a5 0x44c3d281990592) (w 0x214a0c0c2cb16c2 0xb240c082fd828e 0x1e040ce87908303 0x6640cf87aa8593)))) (q (q (q (w 0xbf631182fc8b3b 0xb2c5b084391035 0xbf43d2819d104e 0x1ba20c0c1810226) (w 0x65a17ec573125a 0x15e0a38c5900ae 0x36ca2fbc1130f49 0x10245f546578b0e)) (q (w 0x132c02b46e9863e 0x15e2c2882d0f2e 0x50c2658bc118b1 0xb2c4a08bc71af2) (w 0x18142b1868c8b0b 0x1614249800b038e 0xb2c11d86570dd2 0x193a2c2c181061e))) (q (q (w 0x32cc4ec859b095a 0x162c5f846578166 0x2f740fc83c91f9e 0x195c18f89751382) (w 0xb2c0f288110286 0x195c5f58d788caf 0x15e16581e500ae 0x2b7c0c2802f1715)) (q (w 0xbe3088bc70312 0x15c26587711e39 0xbe165802f0286 0x36cc7a286271f1d) (w 0xd9c2c2802f1c66 0x6041878113010e 0x2e1a017c5f70332 0x61202bc14702ea))))) (q (q (q (q (w 0x64207ec17101fa 0x6145e38bb90146 0x5fc5af41819fc6 0x3f041e44585978e) (w 0x62404a800d0286 0x5d40b982630b0a 0x3f47f184330302 0x17dc0cc878a8303)) (q (w 0x2d741e441818302 0x3f7c18f8b9b0b0b 0xd9c043802f0cfa 0x28c0ca46578302) (w 0xf240068175098a 0x3f7c32b842f1d1e 0x60433e831f12d6 0x5d61b38087005e))) (q (q (w 0x15e26280571a01 0x13fc217876908fd 0x44c7ef80570792 0xbc0c080870cfa) (w 0x6643c5817506ce 0x105427d402f8bee 0x21e1ce80c880af 0x17dc0ce802f1019)) (q (w 0x27344338dae805f 0x44e22d8f910f7a 0x2ffc0068d9b1019 0x1fa400488ec82eb) (w 0xf6478c8afc8303 0x186c09a8ab2832b 0x10be04e87a4873b 0x5ea23fc6171591)))) (q (q (q (w 0x187426b417b8c5e 0xb262ce82c8898b 0xb5217fc60305fd 0x4f445f42d58c36) (w 0x135e0888b98827b 0x2ac21e1c3c3192d 0x186c5bd44ff8c2e 0x17de3088fbe8b3b)) (q (w 0x3632317c625196d 0x186c2dc46578622 0x15e62a585788b73 0x3a52346c33f1279) (w 0x185c16246e98b46 0x14ce30c8532858b 0x24aa1d0c3a107f9 0x18cc55343fd8352))) (q (q (w 0xac615887bc8ed3 0x1ef2159c2b30f79 0x6ec3de42b5856a 0x6e60dc87bc8377) (w 0x1ef2152c2a50f79 0xafc3de42bd857a 0x15762ae87bc857f 0x1ef22acc5590f79)) (q (w 0xc4c3de455b8ab6 0xc6618c87bc8627 0x1ef2160c2c10f79 0xa9c3de42a98552) (w 0x87610e87bc854f 0x1ef210fc21f0f79 0x1fc3de40818102 0x1f603e87bc80ff)))))) (q (q (q (q (q (w 0x1ef203bc0770f79 0xc5c3de41bf837e 0xc3e18787bc862f 0x1ef2112c2250f79) (w 0x7bc3de41ed83da 0x7c60f887bc83df 0x1ef20fbc1f70f79 0x6f43de41f583ea)) (q (w 0x70e0e187bc837b 0x1ef2110c2210f79 0x86c3de42238446 0x7ce0f987bc8437) (w 0x1ef218ec31d0f79 0x89c3de42298452 0x8be11787bc844f 0x802115c22b0f79))) (q (q (w 0x8141014201840a 0x73e10281ce8407 0x2120e6c2050399 0x8141934085840a) (w 0x15961028564864f 0x20a2b1c2050ac5 0x8141944083840a 0xc9610283248653)) (q (w 0x277a102c2050641 0x10e46a14321827e 0xd0c73b86388ee3 0x18540e0851c8f23) (w 0x145c12b81cc8f7b 0xafc11745178a3a 0xafc763838090a7 0x333242ac66f0703)))) (q (q (q (w 0x3ff432440d981b2 0x21be076893b0a0e 0x4012449c31306f5 0x147a45fc199177e) (w 0xafc572451f8c26 0x24f63648f2a9257 0x21424a0c5110619 0x1a4448e8aa5046a)) (q (w 0x3ecc3b682dd01c6 0x1db619f87730a22 0x12aa02cc68b00b1 0x13bc27983ef090a) (w 0x296c1fa8fdc8957 0x12d43858ca91222 0x3a480c815687eb 0x7d42ad822a90a3))) (q (q (w 0x88c6bb49938582 0xc4c42940298052 0x336c01f8da28447 0x188c18b8d9c90a7) (w 0x27363428712937f 0x34a4eec1f5044d 0x24604882b300fa 0x14ca4efc61705d9)) (q (w 0x299e7338e6b0c0e 0x181c2fc810f1fc1 0x2ac62df8dfe9537 0x337a559c43d0d21) (w 0x2b2627984f1096e 0x12dc2728f291149 0x112c16f4adf893e 0x902225c1ab19d6))))) (q (q (q (q (w 0x6d25abc2b50552 0x1a3c09386d50006 0x3b6419b833d0d26 0xbdc0f182dd05be) (w 0x3ed2093c2f50d82 0x186c26e819718fa 0x199c45a4b7b826a 0xea61c983a8916b)) (q (w 0x26ee0fa83131375 0x80a5c3c2bd01a5 0x24e45af4b898146 0x198471a865e9727) (w 0x2e6e31c882e9733 0x20a5d2c31f05c9 0x1fc68f4083804e 0x3eac695800c977b))) (q (q (w 0x5b401588d69783 0xc5456181071b2a 0x243d34ac388f6 0x7d44d34bc98f66) (w 0x2fbe03c800c934f 0x6d260ec0091011 0x321e16e8c29803a 0x25220ddc1bb044d)) (q (w 0x52418049498ad2 0x1240ab4c8983e6 0xcfc3af40418082 0x325e2a989489923) (w 0x399a06fc17701bd 0x11c209bc13703e6 0x70c4ac4177973e 0x25524acc5590a02)))) (q (q (q (w 0x31f40cb495589b6 0x422236c46d173f 0x32c60b3816b040a 0x32d608481bf05c9) (w 0x156028805508e1 0x5ac238c0791cf9 0x7046334cb782d2 0x32f6152824098cf)) (q (w 0x237c006807f02c9 0x336e2a988fc999b 0xa0c2a8826b11f9 0xac403f81ba8aa3) (w 0x182416988fb001a 0x26ec09b81f50bfa 0x7c16f41bb9d8e 0x37ec544401f8042))) (q (q (w 0xff247dc5690666 0xff616f82dd0676 0x15bc7438e470781 0x8fc5a44cdd9b4a) (w 0x26ec09b81f50476 0xbd209bc6190376 0x2fea11fc28b1d7a 0x29925a4c1f50ab2)) (q (w 0xbc18882cb0d1a 0x2d8e03b8b628d1b 0x27d25fdc3551fe9 0x1944294864f1c42) (w 0x12d43ae49f59336 0x1ff40c688348ebb 0x22267fc8371076 0x19c57a4d0194e2))))))) (q (q (q (q (q (q (w 0x184443f4d0d842a 0x2242698aa89a3f 0x20e40448b07204e 0x9040dc82309553) (w 0x21da692c1ef00a6 0x38645b64877a02e 0x156c0f88f4296db 0x34ae1578f829a4f)) (q (w 0x1fe415781d70fcd 0x350e30d888e9a83 0x30225e5cccb1795 0x332e2ae81c11fe6) (w 0x35362bf800b02b9 0x35662ae81c10a35 0x186c2648db1189d 0x405c2c08d58989f))) (q (q (w 0x2cd448482729abf 0xe544fe42738b62 0xf220e4c58f0392 0x3c0a1cacbe30986) (w 0x130e30c89bb0c0e 0x13e22c7cd250451 0x11d43c2490988f6 0x27f60548b889377)) (q (w 0xf2259ace291c6d 0x43627e89a1021a 0x11ec4848f5d1669 0x6f42c18bba89fb) (w 0x268626e8ede9213 0x18342c681bd0a31 0x2cd603f800c837b 0x95c118407980f2)))) (q (q (q (w 0x18944d0425784a6 0x1e25c4c7e50d06 0x4cc444816b05a6 0x2e2423e8181062e) (w 0x1374790447d8d06 0x1a447494b898c3a 0x187426e846e9777 0x1f94692c1470906)) (q (w 0x11f66bc847d1adf 0xc3c0f9814911a5 0x2e626e80b88293 0x11f66bc87e508fa) (w 0x2052469c2471c49 0x2dec6bc4d71924e 0x35ee0dc89ae9aef 0x251e3c58081128d))) (q (q (w 0x2574184833d1d91 0x2dc4324819d0586 0x2eea6c2c8110f4a 0x36144044bbb953e) (w 0x203423e8d770fee 0x23c2dd80cc88fb 0x2f1c006806313e2 0x326408b814502b2)) (q (w 0x184431286651e42 0x23e26e8a750c36 0x1e2a066c36b1761 0x18943088ca3011e) (w 0x16ee7fb819d1026 0x32661f7843b10f9 0x16ec40a8a85141a 0x1e94405819d1476))))) (q (q (q (q (w 0x11f432584391026 0x11f63fb88091aee 0x19846108b8108d5 0x2032235c61b0cbe) (w 0x1274255447d88fa 0x16ee40a84ab867e 0x1d9e0da86d90ecd 0x2e0621c86fb1015)) (q (w 0x35de16080810479 0x29d45f7cbef02c9 0x32d44058d5510e2 0x11f45c085bb063a) (w 0x35da2ddc4390296 0x202c3c58b0714e6 0x16ec0cf843908fa 0x281c70e83c89703))) (q (q (w 0x2e065c08d709aef 0x2e04405831d128d 0x16ee21c85bb033e 0x2c1c2ce88b50791) (w 0x22d426290108b3b 0x3614333859d0302 0x16762dd848308fa 0x16744a3c6671a3d)) (q (w 0x3bd4764447d88fa 0x67401787a08b3b 0x13cc64c84ee9703 0x127421c8d859886) (w 0x16e42ef8ad09b1b 0x1ef46ac871b0c0a 0x6222efc55d09ba 0xe14232844f01c2)))) (q (q (q (w 0x1eec6c6471b893a 0x16ec23e864b102a 0x70418e89ae88fb 0x1fdc23e88088b77) (w 0x3ba46f288f288fb 0x2f5c1b9834d1d7a 0x20323ddcc3f067e 0x384626447d88fa)) (q (w 0x23ce03c847905ba 0x20521aeca8106b9 0x10e44058a8190ae 0x202c4f188f2989b) (w 0x1e92479c33f0872 0x313419f88f30c92 0x5b2479c47d0fee 0x11e40828d3f166a))) (q (q (w 0x2a0a59ac9e3063a 0x2a0e5af80d1012a 0x13240cb8c7d1a59 0x2b0403e87d896bf) (w 0x29d42648145001a 0x31360a28b5e8fb3 0x1f645af4d3f978e 0x181c5684d3f9a7e)) (q (w 0x26b4600800c9ab3 0x278c18e81351876 0x202c26484e3110e 0x300669f878a93c7) (w 0x23cc4f187a511c2 0x10e440588130fee 0x132459a49e388fa 0x203c80482e4966b)))))) (q (q (q (q (q (w 0x242c40a8bc71246 0x1f9445d8149061e 0x34fe40884391016 0x5543c5806501c9) (w 0x2f1c08b87d902b2 0xdac75e8c4d16be 0x3002032c4391016 0x20541a080650efe)) (q (w 0x2cd43d28d3f1176 0x1fdc409880b13c6 0x202423e843911e6 0x1d9e3b38ed680cb) (w 0x312a3ecc6fb1029 0x7042fa83c9084e 0xf222fac66d0aba 0x19b46978d6317ca))) (q (q (w 0x1944f1c4c911e7 0x19621c880b08fa 0x21fa23ecbc705c9 0x35ec6394b358cda) (w 0x1944044be5863a 0xac415289d080cb 0x35ba4e8c37b04fe 0x29c441c4c0196f6)) (q (w 0xac41528c729897 0x2052626c31906f6 0x35ee0328d3f94e2 0x15bc00f80c1071d) (w 0x18dc21e844f10de 0x204c3d2849d01da 0x30044088c4d101a 0x1947fb8b7b1af6)))) (q (q (q (w 0x35ee032885510df 0x35ec24184dd08d5 0x11ae032886f0cde 0x32f2437c3131719) (w 0xdfc3168cbd8562 0xc645c64d7b8cbe 0x35ee3388d7a9b1b 0x11ac26480650c36)) (q (w 0x19c405c40659012 0x2024032825888d7 0x26e664789b880cb 0x1fca6c8c29b1ec1) (w 0x134c5e54d95924e 0x199c58388b50792 0x9c61388154960f 0x376a5e5c6830171))) (q (q (w 0x331416e834d0526 0x6744ae8f051f3a 0x29543b38e868527 0xdcc130896101d2) (w 0xcfc0ce8bd7198a 0x367662e88288ecf 0x368e19f8439102a 0x323a39cce1d0e71)) (q (w 0x3b526d5cbd709ce 0x36ac48b4daf8ae6 0x258461f801d0d72 0x22cc1d38c849b57) (w 0x3af40e8852c9b63 0x7467ce8b79069a 0x3e740e88d6715e5 0xe1c68841d186ee))))) (q (q (q (q (w 0x3d2c55085dc95e7 0x18244564aa19b8a 0x185428d8519070a 0x2ca40e848ad8ace) (w 0x7460ce8b231166 0xce44b48b0f0a59 0x21fa0e8c1d10682 0x209a296c66b0c1a)) (q (w 0xaf41bd487f8872 0x5547b6815a961f 0x36a41a18f669a23 0x28626b3c2dd05be) (w 0xecc6664a19893e 0x333609a839d19c6 0x2da412d83df0869 0x21b212dc09301a6))) (q (q (w 0x26c666818902c2 0x24841208a730792 0x137455887a5026a 0x116c46c839c82c3) (w 0x249c40a8161073b 0x20343fb80650f4a 0x2f4c08b886a82c3 0x52c24184dd01da)) (q (w 0x9640b087f7101a 0x10d6159825a82c3 0x120c3258ae910d5 0x146c232818890db) (w 0x30fc07081a3154e 0x58477e87b312c2 0x5846a180650ab2 0x2f3442b87b291b3)))) (q (q (q (w 0x23644098bd50f5a 0x2a0242bc16100ca 0x1fdc0b088571806 0x1bba0b0c4391016) (w 0x7245c5485784e2 0x387448683c90326 0xbe408b8b3313da 0x136246cc64b0fe6)) (q (w 0x16c440a84d98cce 0x249c4064a8180ca 0x2a060b08a8116d3 0x33360fa885d1491) (w 0x31ea540ca810fed 0x156c0fa885d062e 0x2a0412c4db38b62 0x9cc3ea8e809503))) (q (q (w 0x19b42648bdf0c0a 0x2a0412c8dc7975e 0x58603281610ab6 0xc4c540c1f51b6d) (w 0x58403287e51b6f 0x118c234816a9bcb 0xac410f890d0cca 0x14d40f88ec706f6)) (q (w 0x58210fc6190a6e 0x4d449044639a7e 0xdf415886590482 0x3b1c10f85bf06f6) (w 0x28844c6421f8a02 0x2c3c3ce44699276 0x1966763861913a2 0x11a24e8c92314d5))))))))) (q (q (q (q (q (q (q (q (w 0x1964234c7a501da 0x127429189d10a0a 0x87c23446599026 0x19642a08a030a9e) (w 0x148c231849d1026 0x20346f2816100ca 0x4ac03c421f84b2 0xf22095c16902da)) (q (w 0x16c4337865b02fa 0x159c535881482fb 0x156c40685ed1942 0x87c15f866f0b62) (w 0x35ea10fc16100ca 0x87c12c86190992 0x3210fc06502c2 0xb340dc821b1316))) (q (q (w 0x229c4d78cb50bf6 0x19418e81050bee 0x16fc5e8421b843e 0xb340dc800d0482) (w 0x229c4d78cb50bf6 0xc7430c81050bee 0x87c03288150436 0x185401a82e48437)) (q (w 0x118e28085590382 0xb2c18781f518f5 0x11a610f80650fca 0x70430a891b0a31) (w 0xb3417545ed8a02 0x185469380350482 0x156c2808a2d0382 0xba45078a3e8bef)))) (q (q (q (w 0x1f421a8c728bf7 0x2ba46618ab1037e 0x189421acca30f16 0x204c32585410c22) (w 0x196640a880d0fee 0x134c3058ab10481 0x6f43ea88f90792 0x184430c85010382)) (q (w 0x189432584348cb7 0x1fdc69088130c22 0x120c32c865b101a 0x2054032821f0436) (w 0x3af405d83748437 0x10641e0872f1522 0x17b205dc41d033a 0x1944e884358ab2))) (q (q (w 0x1c122f6c49d043e 0x86a32cc3450db2 0x2cda10dc80d0bda 0x251c40a45ed8c32) (w 0x349c3028d228cb7 0x13745f287058c32 0xaa448689ec9317 0x37142b385ef056a)) (q (w 0x105425683ef10fa 0x67450684ef1886 0x12742ad85b10c96 0xaa44c587a48553) (w 0x1fdc32d894708b6 0x2034032821b043e 0x86e10f8c4d04b2 0x5f2154c31908c5))))) (q (q (q (q (w 0x19bc2d8855b1306 0x51473c417d857e 0xad61d981f700ee 0x2d44231cd2318e5) (w 0x22ec40a494785de 0x14ca4c1c21f0436 0x181c0e982f9022e 0xe6401582ed0456)) (q (w 0xd41f1859504a6 0x70430a85190a3a 0x94e03285010ab2 0x17e4303822505d9) (w 0x7c469186010a6e 0x89630c8c730b7e 0x2efc0cc8f051541 0x89228ece650536))) (q (q (w 0x2f1c0df89470122 0x1e2c6a582b5001a 0x248c6b18a750a3a 0x2f543fb88130f4a) (w 0x11a41298d210992 0x19426488bb1306 0x10e4405821b043e 0x8963368d1e8123)) (q (w 0x365c2fa821d0bed 0x3a8210ecbaf0c32 0x165c1e4842d04e6 0x2ebc3368225043a) (w 0x87c03280910ab6 0x87c10d8d8d0436 0x26cc64986b080cb 0x2022048c01d01e6)))) (q (q (q (w 0x15a4614406580ca 0x1bd47328e871b52 0x1f6c5eb82870dba 0x3ce19f819d198a) (w 0x36ac0d7853b0121 0x7d418d8136835f 0x1b8c737891c826f 0xbe446f89728437)) (q (w 0x3d5a0fbc1d303ee 0x564273863b191e 0x99c6a98e071efa 0x87607480e305f2) (w 0x87e2ad85b11999 0x6be61f81af12c1 0x89661f8bcd1dd1 0x27ec2f68b57120d))) (q (q (w 0x16c430c84d112ee 0x94e3368baf0ab6 0x7c405482a704f9 0x392c10d44698b7e) (w 0x30940ac87d70dde 0x4840cc8bbf1e0a 0x14767bf8c5e8437 0x222456880b105fd)) (q (w 0x26843f240b18602 0x2c229dcd6f0c4a 0x14ec12c40b18a3a 0x21fa2cbcd710a77) (w 0x1a0c2cb87eb0172 0x3c8205cc3670a76 0x189467d853b822e 0x165e30d84dd1022)))))) (q (q (q (q (q (w 0x174473a8f050ddd 0xb0c0ce83091626 0x165c05c45bf81da 0x18c70f459780ca) (w 0x3e467d8da1022e 0xa5c2df85971b96 0x2e41b382f1040a 0x137429d40f980ca)) (q (w 0x20b429dccfb0c36 0x2e403280f9108a 0x22207cc4390c4a 0x189407c88350a76) (w 0x2aba044c0650172 0x35c207cccfb16a6 0x3c5476e453b8112 0xa5c4b081171b42))) (q (q (w 0x20d441b883919f6 0xbc410280890a76 0x22603283670172 0x22405cca710fed) (w 0x1f8a29dc4391016 0x2243fd85979796 0x2c22f6c4390a76 0x10ec74d40b18c0e)) (q (w 0x27f44bc45f58ade 0x2e2450381971f9e 0x28a406e46b1828e 0x228a444ce6b05a2) (w 0x181c3c78299083e 0x15540998e6b1112 0x17d2451c61d00ca 0x24ec6d4843d0686)))) (q (q (q (w 0x1ea40768bb114d6 0x23b440a849d1146 0x10e42aa853b1802 0x1ac22f6c5ed00ca) (w 0x17b440845f589ba 0x21ae241886a8bdb 0x33ec08b8b7b10d9 0xe3a436c5ed00ca)) (q (w 0x113c21e838f8ade 0x29ac74487591c7e 0x12745bd87af01da 0x19429d886d108e) (w 0x6a47cc486d8bda 0x2afa451c1db05be 0x22545d8804913ae 0x21e421c88a301de))) (q (q (w 0x155421e8cfb1b3e 0x4741c7844e8093 0x1240768a6b1d12 0x12746e78cfb087a) (w 0x17b443688151056 0x224032864b0872 0x1ff2024c8130a76 0x17d4032438f9a02)) (q (w 0xe9a29dc04910fe 0x15e44eb872b07da 0x46408e8abf0d2a 0x2dec3d586491d12) (w 0x367c67d8c4b10f2 0x10e443f853b0fd6 0x20d441b87fd0a9a 0x19432580890092))))) (q (q (q (q (w 0x19426486b08093 0x2d7a044c0490fca 0x1240448cfb022e 0x12612c881100ca) (w 0x21642fe853318d9 0x37fc2cc85d70ace 0x12414b8a690c4a 0x1f9409d80650aaa)) (q (w 0x13743f28a690fee 0x4ec5334089902a 0x22426e86331796 0x17a2044c0490fca) (w 0x191c0c4860d01c2 0xe741e485910136 0x2ac453989210482 0x189403283670092))) (q (q (w 0x82416f409b826a 0x26e04d881487db 0x26d448780cd1019 0x137403282970136) (w 0x203c7d087588137 0x1943fb852d0cd6 0x2ec229dc8150136 0xa0c75f45798676)) (q (w 0xbd417c8a89112a 0x21e421e85790a2a 0x155422d864b0a76 0x224745809b0296) (w 0x179c377408980ca 0x203204dc43d123a 0x14cc18040898112 0x120c6b587e48a67)))) (q (q (q (w 0x22402484dd0c32 0x1942df87a48a77 0x2e605c853b0112 0x1e6408b89211401) (w 0x19246138713100a 0x2d9c59982df0b7e 0xc9432580b90f66 0x194044853b05e2)) (q (w 0x2e606684aa8113 0xf403881511709 0x85c20b841b083e 0x2e454482831f8e) (w 0x10f428a82f505f2 0x22424e857910f2 0x14ec74585550c96 0x226409880d00ca))) (q (q (w 0x2e60448bd50091 0x54614b88cb0bad 0x1fdc4c782af0fc9 0x18941f3859902a2) (w 0x1942aa80890cd2 0x181c2994151902a 0x1f941f3cb45028e 0x19426483670652)) (q (w 0xc945c687e28a67 0x14ec23587f68a77 0x19404480490a66 0x3afc17c40498172) (w 0x3af428a846b8d22 0x26d47a380e7069a 0x21e414b833f12c2 0x1942aa804902a2))))))) (q (q (q (q (q (q (w 0x5445c687f682a3 0x2e402482f1064a 0x964409808900ca 0x137409a8f208093) (w 0x22640a86250c36 0x29cc4f8839d0791 0x20540448611020a 0x182c12040898092)) (q (w 0x1e2c0ce808e8173 0x18943088ca30f4a 0x19402480890aaa 0x93c5948a26811f) (w 0xcb456885990bae 0xa5c2aa8a6506ea 0x23e047880c82a3 0x105c127843b1519))) (q (q (w 0x19821cec8850bae 0x28ec1ce85991666 0x10c0ce8cc50a0a 0x20e43d988470d06) (w 0x192c1b38297011e 0x1942aa845b0092 0x14b43fb408f8112 0x2243d2845b0086)) (q (w 0xe3c047804900ca 0x175a047c815011e 0x14ce6ff85991136 0x31cc17784831985) (w 0x10c29683271562 0x12403287a51f22 0x1374047808908b6 0xd9c31285328113)))) (q (q (q (w 0x19426e8555052e 0xe3c0248611011e 0x3612044c8150112 0x23e24e845b0c96) (w 0x167c0098dc31541 0xa5c5178b6f1b42 0x1e843d785551c02 0x127459280cd16f6)) (q (w 0x224047802f033a 0x3e21c7c04900ca 0x3e42cb452d8aaa 0x18cc2aa861b1002) (w 0x14cc0248aba8a67 0xe3e0328089071e 0xe3c30d852d1021 0x1fda1c7c4dd00ca))) (q (q (w 0x23c044452d813a 0x113c2e98f40811f 0x14ce2aa849d14d6 0x14ee296802f0fc9) (w 0x13b41fb856f1629 0x164624e8c3d1d62 0x14ce20b843b0a65 0x39c417b8ec11a2d)) (q (w 0xa5c06685910a66 0x3362aa845b0c96 0x14ce24e899514d5 0x14ec0a580cd0a59) (w 0x23c04480650092 0x330a066c7a50113 0x124241878b1fc6 0x23c0cd838f0112))))) (q (q (q (q (w 0xbc1d54089819a 0x43c4f582ec811f 0x342418bfe819b 0x226044880c871f) (w 0x273c01a453b9a86 0x132435887e48b23 0x25a2cbc0650112 0x2242cb87e5028e)) (q (w 0x3e440840978092 0x25c264861b0b2f 0x167e04480650aaa 0x34b22dfcbc711d1) (w 0xbbc23145d38766 0xbbe5e3800d1516 0xbbc231c1450ba5 0x2240248a750992))) (q (q (w 0xbc429d83270b3e 0x239a04bc065012e 0x118c00642ef859a 0x2e6453a87151536) (w 0x132430d80970ce2 0x204c02480890b3e 0x45c39c404984b2 0x2b3c20b8a168113)) (q (w 0x25e51d820d1626 0x84c0a981a30a65 0x1244044463842e 0x13264d68bc08093) (w 0x1c2299c7730fb5 0x4c038453b8352 0x33845b78da11a26 0x167e2aa829703b6)))) (q (q (q (w 0x4c0cf841f15cd 0x2dbc6d0859f1a26 0x155414b81db19c2 0x99c4e98e628b3f) (w 0x1b744b48e7104de 0x33143ed8a230682 0x155414b8dc1033a 0x17a60cc8a5e8ba7)) (q (w 0x17b60368e711a11 0x244c1a684410a29 0x17d4689846a8beb 0xa5c2f689131d7a) (w 0x11ae09082f70aaa 0x85a2fac02f06e9 0x2052305c2fb1866 0x328440a46699d4e))) (q (q (w 0x19ae03280491386 0x4cc20884c50791 0x18743128667116a 0x1f643f488150f52) (w 0x336c3ec8da28823 0x331477a8a5504ce 0x104416180ed033a 0x10e4024864b101a)) (q (w 0x104402444c580ca 0x317440a47158872 0x19421c80490086 0x209c37d88388e57) (w 0x12426287150e56 0x34fc59544c58872 0x10e4262880b0e3e 0x131602485c90c96)))))) (q (q (q (q (q (w 0x7240064715924e 0x218c2ab899d121a 0x1c5440641c993da 0x1cae1a08ed28e2b) (w 0x2d6413386dd1cc5 0xd0462183ef14aa 0x2c4c5678a850a0a 0x2c945318cc5033a)) (q (w 0xbc6c24773893a 0x116c24e864b0fca 0x1ea23ccc4c50e2a 0x192c21c877313f2) (w 0x1943f280490b92 0x2c4fc87ac8ee7 0x10e441547b3942a 0x3e42436c0650a9a))) (q (q (w 0x154c3d9886d0872 0x1e643f287730a9a 0x203438a8065098a 0xd0c710835c8e2b) (w 0xd7624e85790c76 0x20043d7866f19a5 0x1e6609687f68ee7 0x1ece3f1809d0f41)) (q (w 0x21b632b809d0ffd 0x21fe024866f1a51 0x1f9401187991001 0x2972011c5410a9a) (w 0x186c32587e30756 0x64c0b881c88757 0x1ffc6748ad91aee 0x6360c683ab0c96)))) (q (q (q (w 0x23f410c826703d5 0x6343b941c98356 0xd0c1f4418d8756 0x6345d88a6b01da) (w 0x1242e4835d0392 0x1c343a5849d0c66 0x1c541af87110dca 0x63626280650c96)) (q (w 0x1e640e4cbc51001 0x6342a0854d03d7 0x1c5402480650756 0xd761d58048831b) (w 0x18ec125806d036d 0x14140e98213042e 0x3aa467480431c8a 0x194325835d10fe))) (q (q (w 0x1b5c0c6802308b6 0x194325835f0e1a 0x127438a80490b92 0x8e4068259098a) (w 0x33ec01e843d1129 0x211a0c6ce8b1b42 0x16047d3435f8df6 0xf242fc886911b2)) (q (w 0xe8c4318d970aae 0x25344f686011ca6 0x16c46508b331082 0x194325818d06be) (w 0x8c1b382f10092 0x14521d5c61b08b6 0x1d6447e8d8301ce 0x39d442b44c59d16))))) (q (q (q (q (w 0x13141d580ed033a 0x8c1a8834d00ca 0xeae024866b0cb6 0x13ca262cc931a35) (w 0xdac62184ef1fce 0xd441a686f51762 0x310439c4601893a 0x1ebc3ca813518ea)) (q (w 0x1b5e69d86008cd7 0x172401183ab093a 0x6b44bd46fb8092 0x2292388c1db161a) (w 0x13bc27983ef0876 0xd441a68bb106d6 0x1cac38acb21093a 0x8c1d5849d0df6))) (q (q (w 0x1b5e2a986d68df7 0x17241d5849d0df6 0xeae01180650092 0x33ec0c681a51d91) (w 0x84c0098351069a 0x6366d0854d03b6 0xd3437585390989 0x69c6ce44c586a2)) (q (w 0x84c009818d098a 0x20542a68da103b6 0x172432584390cd2 0xeac01180650092) (w 0x69e38a8600831b 0x84c63981d310f5 0x18f43c7824d18ea 0x69c12183410712)))) (q (q (q (w 0x249c24e83ab0872 0x1242e48023031a 0x63424e86d700ca 0x8c03280490b92) (w 0x2f1453c8804831b 0x69e2e4864b0e3e 0xeae02484391016 0x3b44dc44c5831a)) (q (w 0x10f4745803d112a 0x2ec416c89b88a73 0x145417c85390422 0x3a2c2bc843d10f2) (w 0xfa45354539893a 0x19640db43e9893a 0xcb47ab82130c03 0x39c422746599762))) (q (q (w 0x3c3453546699c5e 0x35c17c46d7893a 0xd1462280f081af 0x3d5c10986d701ae) (w 0x14140218bb1065a 0x127433485390cb2 0x93e127863681e3 0x3c41a2c49d1762)) (q (w 0x18062a9860081e3 0x127453587c5089d 0xf40a788948cb3 0x84432c80d7195a) (w 0xcb429c8f570c02 0x35e07885531762 0x5601080150421 0x5422780111765)))))))) (q (q (q (q (q (q (q (w 0xcb406b8ad503aa 0xd1429c849d1762 0x1242e4864b08b6 0x13140c6802300ca) (w 0x12845c1401184b2 0x203200ac63b0c72 0x119415c40118022 0x8e4f180488043)) (q (w 0x71c01040d79016 0x862c48c491596 0x46008843901ad 0x1240328dc71385) (w 0x104206bc80b0a82 0x3c6024880d1b82 0x1ce462080a31741 0x4d463a8e59032e))) (q (q (w 0x2ff40478b810f0e 0x3c419f802f0fd6 0x194325837506e2 0x23e21c80110092) (w 0x1fda078c1a70091 0x53e0248bc5011e 0x20546508d9f06bd 0x63603280110092)) (q (w 0x1e543358a751bad 0x58c62041a78f5e 0x35543c58a8b18ea 0x11cc24183ad0792) (w 0x69c4f6862b08de 0x2ff417b811701f2 0xd9c30d80491b82 0xdc40c6833f0c66)))) (q (q (q (w 0x20340a7801100ca 0x2c2433040f989ba 0x1c7c26e8ae31b3e 0x19402485c90c96) (w 0x15e421e8514831b 0x8434b41a785ea 0x181431580430792 0x198432f87af0b6e)) (q (w 0x20043378ced013a 0x8630d804900ca 0x84108cb2f0fed 0x33fc24e8669034e) (w 0x1242e4864b1b3e 0x3e40c680650872 0x1ff2010c011029e 0x137401040f9978a))) (q (q (w 0x2aa433388388043 0x10e4010880a829f 0x12433385b88043 0xdc41a088151016) (w 0x8412184390022 0xeac24e8c8e8573 0x12407c880a86bf 0x92c31d44118872)) (q (w 0x33a472281d30426 0x194325835d10fe 0x10441d5835f093a 0x8415c84391016) (w 0x10e40c6880a86bf 0x93e127863a831b 0x8400883450319 0x202c07c835f0572))))) (q (q (q (q (w 0x8c21c80490572 0xdc2010c4391016 0x154c00880491b46 0x1f920c6c0650042) (w 0x44047818d0bea 0x1240f587e4811f 0x964032854d0a82 0x192047c021011e)) (q (w 0x1b0c6cb418d9386 0x7ac3b2806483d7 0x840088049031a 0x10e406b4011811e) (w 0x3652008c0110042 0x2052010c7eb18ba 0x2da40248021160e 0x23e024865b0043))) (q (q (w 0x2ec41b78c430845 0x127459286f30e82 0x186c32b8d2481af 0x8404780d70fd6) (w 0x19414a82810516 0x8600880490b92 0x1dcc50e80670429 0x3b407782d91416)) (q (w 0x2bd43b183e91762 0x1242e486ef0d1e 0x179c00886b7087a 0x2002033c49d00ca) (w 0xd740338adb15ca 0x19e008827f0092 0x21fc56c8ce910d5 0x186c325835d10da)))) (q (q (q (w 0x84078850500ce 0x86024802101f2 0x35a047c7d90091 0x35e1458281052a) (w 0x3492077cc911065 0x1fac077861b1392 0x1724032808f01ae 0x3be01080110092)) (q (w 0x1dca0c6c44b0fdd 0x6ac49d818d0896 0x19e024806500ce 0x1ecc325887f1d51) (w 0x194033818d8086 0x3bc07880f90872 0x10e440580490042 0x2f4a010c0651386))) (q (q (w 0x19e34880e50232 0x3e62077cc5d0091 0x20a46798043035a 0x20ac40a81db01de) (w 0x84024814f011e 0x2a22047c43900ca 0x15e40d38261124e 0x3be24e86b71d16)) (q (w 0x1242e480d70021 0x2afc5d840f180ca 0x1adc0ed827b05ea 0x72402440f9893a) (w 0x69e5938710829f 0x3c440580f9029d 0x10e403280110c96 0xd341b4801481e3)))))) (q (q (q (q (q (w 0x9ec6cf87fd0516 0x20d44138bc5034e 0x172421c808f01e2 0x19401080110092) (w 0x23e62e88468043 0x31a404780d7029d 0x124008854d0b92 0x84406825900ca)) (q (w 0x1242d884d88043 0x10e44058021102a 0x18ac64583c8811f 0x105474b40f18bf2) (w 0x12b426984ed0792 0xf242c18c9c81f3 0x27b4315890d01e2 0x18cc1ae812d133a))) (q (q (w 0x12742ab83a301f2 0x4413f80210b62 0x23c06b880b0092 0x10e42e480650022) (w 0x2f143ff40f18092 0x1f9406e87a481f3 0x3e40d5893b0fee 0x23c06b880b04fe)) (q (w 0x1242e480650022 0x3c40c680f10872 0x1242e4806501ae 0x37604784390022) (w 0x842d8891b02b9 0x3bc40582f1093a 0x4404780dd0c96 0x8621c804900ca)))) (q (q (q (w 0x10c078c42f0fed 0x37407780d70042 0x1242e480650c96 0x203404784390022) (w 0x8679f86ee8023 0x202412c80230021 0xd3419f8ece8023 0xa043b6402386a2)) (q (w 0x8f2032c19d198a 0x3ea203dc36300f6 0x3af421f872f0966 0x67c3e38bfd1696) (w 0x3764d98c3e811f 0x2f4a077cbe10021 0x3e60ce8b710b3a 0xcf419b895d1bb6))) (q (q (w 0x1e941498b71033a 0x4b6409880d1022 0x53e07787e50fee 0x2fc41f185c30791) (w 0x1c0418f89891286 0x1e2c30d86650c4a 0x4430786251946 0x3fdc341814f1026)) (q (w 0x53e3fb880d09ba 0x3206ec0dd12c1 0x1c020c6c07700fa 0x12fc49183eb202e) (w 0x192c27984f10baa 0x69e409845b0022 0x203c0e0831f13bd 0x1bd43aa81a71422))))) (q (q (q (q (w 0x181c2cc89131d7a 0x441a6865f0cc2 0x3c143258ae90c36 0x27fa0d3c813102a) (w 0x1e2c08b84730196 0x370462982f704fe 0x6745748a79034e 0x204c3f287a5025a)) (q (w 0x53c16a861b0c96 0x1fdc4068ff701de 0x186c0a38f20825b 0x4b45e5812d0c4a) (w 0x2e2c0c1412d89ba 0x310404a807700fa 0x3bc3d2414f8582 0x3404a8b628307))) (q (q (w 0x1eaa0d3c5b30792 0xcdc07c41c997c2 0x3e60ce895d05ba 0x257407187bb1021) (w 0x67440a87e512c2 0x19944b2890c83d7 0x16dc21580ab04fa 0x53c17c83c903a6)) (q (w 0x1eec164814d0582 0x38407180e91286 0x20d43f5883912c2 0x186c0088a1303d6) (w 0x7ae0c1814b025a 0x4b210ac3970bbd 0x1574115423d8fb2 0x357c5f5427b8382)))) (q (q (q (w 0xa4e00889430792 0x203c59488b303a1 0x305400682151fe2 0x192c53a829307d6) (w 0x1724008861b08b6 0x8f4408819d0fca 0x20340f58183025a 0x1fe03f88e283a3)) (q (w 0x7ae03c88e30019 0x186c13c83ff1bc5 0x440968475189e 0x31f405383b8825b) (w 0x351447d880e814f 0x341338111042b 0x45c0a282f705f2 0x205434380a708e6))) (q (q (w 0x4430d864b0fca 0x204c096862f06ce 0xbe41338214814f 0x3408b811105ee) (w 0x20543438c15140e 0x29c31788130fca 0xd9c008861b0c96 0x2c418240a7825a)) (q (w 0x4b418981470c36 0x29e0968c4d014e 0x2192058c5bd1bfd 0x11cc08b82f903a6) (w 0x4b630d85bd075a 0x250c006863f0791 0x186c10acc070d0e 0x1f94053812d0022))))))) (q (q (q (q (q (w 0x31b41d98efa847b 0x7d430d886708e6 0xe4c4a183c88527 0x183c149811108b2) (w 0x2f2c008823d014e 0xeb464f4293847a 0xa4e11e80a70526 0x29c149831307cd)) (q (w 0x4411e89bd047a 0x7460e887f6814f 0x7460e88bc5014d 0x27b211eca131029) (w 0x25841ee80e11e16 0xf242c487f70bde 0x1f643f2812d1286 0x440be855b1426))) (q (q (w 0x186c4bb824116ae 0x74405387050b62 0xa4e74883c882fb 0x250c4ef86090faa) (w 0x25dc12081b9063e 0x7442d8855b0e0a 0x44053861b02fa 0x6e60888d4482fb)) (q (w 0x51c0e8cb9f193d 0x29c10f817d0573 0x19b44dd417d82fa 0x29e00880a702fa) (w 0x5f619f819d14c9 0x33ec08b8b9f08e5 0x1f9440880a70c36 0x8e0118d60843f)))) (q (q (q (w 0x186c3f2812d0429 0x327a096c011043e 0x17c40064215873e 0x301c4b58d771a16) (w 0x4b430d86b1028e 0x8f410fc0a70022 0x844408423d8022 0x259c4078cf31922)) (q (w 0x2ffc097800d0216 0x1f943d2847708de 0x87c05380110c36 0x8c3fb410b847a) (w 0x42c5e280a70fca 0x327a085c21f047a 0x1e2c065caad0196 0x1e94662827f052a))) (q (q (w 0x1fdc19f83e71ae6 0x440858d730652 0x87c5e2823d014e 0x4401181c88217) (w 0x14741f382028393 0x2d14180860700be 0x35cc1948147193e 0x2f143fe81c90fd6)) (q (w 0x284c0858839014e 0x255a02fc011043e 0x20545f0810b864e 0x72602f80a70022) (w 0xbc40981511021 0x1e943128af10226 0x7246b988150fee 0x44e02f80a70022))))) (q (q (q (q (w 0x44e089862f1029 0xc9c18f8a8b0cbd 0x4434181830296 0x44c319805f0c36) (w 0x100c6ac4151814e 0x60e0e58b1b05da 0x1c0443e83eb202d 0x116c27984f1092e)) (q (w 0x320e4c0110c96 0x28a40a2818b1636 0x2b045ae81731aee 0x250c0e484150f3a) (w 0x2864008831f14ea 0x140456580b88393 0x31f405490170792 0x186c2398197140e))) (q (q (w 0x72440940b98c2e 0x27422d87a50086 0x60c00641c9814e 0x62c1e481451452) (w 0x2b045ae80b902e6 0x1e2c18f8a751286 0x1e9402181c90336 0x29c22d8151013a)) (q (w 0x44c008805f0c2e 0x185c1b185b282a3 0xa542f48bfc8307 0x340a280b88317) (w 0x2e64a18a750306 0x62c4e18a8b13d9 0x1fdc18f80b90f16 0x5443198011064e)))) (q (q (w 0x3bc22d87a50086 0x29c3f2811300be 0x28b44e185968173 0x1e9402180b91616) (w 0x116c0a887e501de 0x2e602f80a70c36 0x3be57b82750911 0x74c6738c790f15)) (w 0xc7c2048a49155a 0x3e444e180430596 0x35cc05387a508b6 0x1138022)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,220453289377796),(4,16980287575),(5,127008962437172),(8,2089172),(10,309518863434025932041151168556),(11,227504470936384110036926869848439179156593069816594437),(15,4630945797),(16,143617668984422439949571260420),(17,4611978782643293855769),(20,64986515060305552884154408),(22,1261701),(23,100609676443681),(26,73753035317191154599231637),(27,9445872508951670333652),(28,8449568142649289932933),(32,39034340671495),(33,8412152194057900466201),(36,17114726612),(37,21460573363691889757585447),(39,8006670638997772042377),(42,1108004270018470023),(43,140752589668433),(44,38387527104672706611970064),(45,125354057506916),(46,1107994922022486151),(47,1148541065181716533),(50,2535578528344919880065531448205337),(51,1002760751408522934170427637764),(56,885524789128048197636),(59,79723788034088),(60,84122438541352),(61,631422265859748855400482512948),(62,79723788017704),(63,972878684850528296),(64,84122371432488),(65,684629066171596841),(66,83572548509737),(67,626470506071704373948964765828),(68,140201423937559),(71,37782510923156366763040785),(72,207993573673852650741372723218),(75,309519165554800368506267500569),(76,139101174423664),(77,309512818251381413798393987076),(78,12953264180),(80,16949685348168987959431456621718552582),(82,314474553005990655443782287404),(83,140202632470568),(88,77077876478042664597053632),(89,117661972430864),(90,2007227),(92,9408848405968622895201),(93,1967616586453945731687391428812817),(95,5476443726140886613743508215889926),(96,57181517307911),(99,27203708975707365537128454),(100,9335137981520325779596),(101,8486502191233452343441),(102,134152365056052),(103,1040450275608043655),(107,37783064370525570110726185),(108,378315564247990276),(110,37782031208729609245204504),(111,102814404739219),(114,1824004580007124998),(117,382828509992763397),(119,69218936232262051143499828),(120,4295393304),(121,309519165554809381203885752345),(122,117107988676660),(124,31133418816191216807518228),(125,7969952807728494854278),(126,1204276),(128,117107988783156),(130,10268876852),(132,84122639835188),(133,76472417268391889783390249),(134,9445818456959042117785),(135,10000310324),(137,77077212323175868637126708),(138,117107988668468),(143,152460957053539787164830354272960368492548),(147,140212952265871653763376019686322193367064),(149,972878684850651176),(150,140202632470710),(152,134155519828121),(155,9408879915220948164648),(158,12282134675),(164,968374534258720808),(167,1085480220071436328),(174,4888650045273899197649841059971124),(175,9076798001593164701849),(176,9408794346271694823464),(186,626472017007635983251549601888),(187,9076834030941080043654),(188,137453853434003),(189,14698602683),(190,37783101264002721608179737),(192,139102583701558),(198,80274080735272),(199,67404920101851525834408071),(202,2576175533993502944759949472137248),(211,604180633487675385131123744808),(214,468429892288323589),(215,20771256480105547841791388050602131480),(220,15369674885),(221,77077544265490008775008296),(222,9335097462319832473640),(223,90718635196456),(224,125905154768936),(225,125905155432488),(226,95118829854772),(227,125905692565556),(229,125905155432500),(230,774709854475821097),(231,1026915284114505769),(232,1035949974515802262),(235,139103321989303),(238,123708011634800),(239,69822679736327),(242,127005875388551),(245,7969822186296400986152),(246,100617059360808),(247,96218475716648),(248,127005338427432),(249,100616522227752),(250,127005875298344),(251,69822255236749219491930152),(254,9076838540037728886919),(256,819750800901324841),(258,864792845494951977),(262,247720521641435143),(266,122060220588103),(269,2535581005736155725341618063220753),(270,11510719329407093002720260123383462845039585181717),(272,101716033871912),(273,72846340790326953545629736),(274,2535580994552706405153664621936644),(275,6789194543930004275240),(276,8560118009300832780328),(277,8560081975006121230376),(278,60480052314153),(279,8560118009300832550952),(280,8560118009300698333224),(282,110016861775403971802210345),(284,220455974060076),(287,14905261975772955222054),(292,4686035998006323879961),(295,8389361709),(297,1148550411634614312),(299,8744801627218558124072),(300,1753173),(301,72543814110951425541546120),(305,132503634845841),(306,4686036000755103023157),(308,572014334193360943),(310,1216014784571498502),(312,14646962521644095184916),(313,633902378396466153429483135184),(315,1139537163857698921),(316,9076811516241478590662),(317,72846230033291969760231464),(322,277325772619590373231521382449),(326,468396903785209861),(328,65289927183382873105039463),(329,119860593270932),(337,108312969494662),(338,106114751782952),(339,97318524297256),(340,8523427202929665671208),(341,1153060609203904657),(342,139104597450945),(343,139103321989175),(344,106114751766568),(345,97318390079528),(346,1040449721154461736),(347,8523265057949247258769),(348,126458737123511),(350,106114751537192),(351,132504104607784),(352,132503030603816),(353,382841706414252057),(354,959364588171739188),(355,8892375605649576943782),(357,12282388532),(358,12550823988),(359,12013690932),(363,1040449171868319797),(369,8560329705974398378119),(370,101166076821556),(371,1098979476094877748),(372,1098979476094746676),(373,9002839868169239298100),(374,1098976176620339252),(375,9076897086833690107956),(382,68726389776461),(383,8191322751510859112615),(384,101167352037526),(388,382835107532316694),(390,314456416978594864540265103366),(391,101717106917416),(392,101717107744820),(393,106115288719400),(395,101717107744808),(396,106115287646248),(397,968380035039019161),(398,101715093651496),(399,14295408692),(400,9298239995270636372115),(401,864792845495762997),(402,833265996822650921),(403,864792845495762985),(404,864792843481686057),(408,71335183677961896652873934),(409,68727060471853),(410,15235244186),(420,13503588680687564865614),(421,572025876515348512),(429,314474552489441285133971202102),(434,139104396025920),(448,1153054008711258152),(449,3099219650765100589062),(452,436884902009708561),(453,123627312153226566145671193),(455,609134207365628273689512525956),(458,1153061707843379404),(462,168798831569548518877923318079601510948912),(464,69825901289551),(465,1085494519158989007),(468,134154714456197),(471,38387158345440414719606809),(475,116551789518869),(480,224306412503116),(481,8892371100950639321293),(482,9445872508950864920789),(486,27808430162463454560198676),(487,563012083211108429),(492,69825498570784),(502,238713322856415241),(505,8523472967),(506,314474553042879639991171342361),(509,69825297244175),(510,309511305987302251089151295506),(512,18438074320190232779202568),(514,252558508504491638653163208743),(516,1031422182813761588),(519,13892796566),(535,12952436760),(538,8523427155094131867688),(545,1751949738842423314),(547,9335137992515239993397),(550,134698496589876),(558,118210453495860),(559,117111142948916),(561,2721002650422062042545067707386490254522589209),(562,14228693133),(564,1148544910317723688),(565,37783101218966725468692505),(566,1035949974583173270),(568,959350843269783592),(574,101166076706868),(575,117108995416116),(578,68725852823612),(582,38387232159432809629687833),(583,252558508393770638515388956676),(584,9408879933364500881543),(585,1139548160047636654),(594,1567320846489067604),(596,572019281995980887),(597,4612122914324849532960),(609,9408879932813805543464),(612,7969822202789545296018),(619,981903480318443653),(624,16779059419),(634,4612100384781706362926),(638,1153054010859233433),(639,14497259572),(641,9224480056518964445362),(647,468429891147636781),(648,391835709717291015),(651,604184865318429929678664278057),(653,1062977070777794724),(655,8707894651364685938852),(656,69822679736361),(659,314466089639593440526574231573),(662,10268180532),(665,309519165554809374606010613785),(668,2535578528344883076646627797499945),(669,131234037019068516830590083078),(670,68725181653069),(673,314474552489441285133971152949),(675,29139474259987),(680,37783101295547710209122345),(684,128108608659496),(685,132506789404712),(686,132506789388328),(688,1085485720649793719),(689,131957033582633),(690,131957033566249),(694,572019281996062765),(698,68726456885293),(699,37480832969673354212917292),(700,563003285439995957),(701,1040437629076840593),(702,20605326119329653072569700807524859948),(706,119860593066129),(711,574460400068223070638363279400),(712,604184865318366872688959594548),(713,8523276335),(719,2535581006038756214211439914983448),(724,30225359338369546704855046),(725,572019281996030039),(726,4685981960860659458085),(733,125904349462568),(735,125906430509108),(738,106115154255984),(739,982941922646356913473246666773),(744,1787959290313760772),(745,309519165554809381203818651673),(752,20937876489857849469331680205572841497),(754,72846340952475784269037701),(755,68725651234869),(757,9408924972111030395086),(758,31435281291173554540453893),(763,609139345632466079587206856744),(765,1098979476094631988),(773,4381379328774874665698753148952614),(776,16980549684),(778,16443547700),(779,16443416628),(792,16624205903355981229850628),(800,15090008645184774283296),(801,1139541013222342862),(802,17181941996),(804,46733271146521),(812,309518863434079988979635224580),(814,9039940546092263465166),(817,33854018585813373099032620),(827,38388006967746843095261249),(834,1751930493294796804),(836,216055242866692),(837,8523227183),(838,4949361075591410827854677457403945),(839,213858904293420),(840,222652312633348),(841,3318039),(842,224851335888900),(845,3252489),(846,3318025),(847,2292152472784079615701248995540996),(848,37480832969669508069965873),(849,3219725),(850,69825297080375),(851,3318029),(852,3186959),(853,1085494518219399313),(854,3318031),(855,3350799),(857,14905541230836763238432),(858,3252501),(860,16617114724940539780477124055878795285),(861,69825297129531),(863,3252503),(864,3173222820734921252885),(866,3350807),(868,68723033874452),(869,122060220276871),(872,3318049),(873,3350817),(875,4612140935321770827796),(876,3252517),(878,3350821),(879,3186983),(881,3252519),(882,3285287),(884,38388006967750691788636218),(885,216057927548972),(886,213861052039244),(887,217707194990636),(888,2576106207839850581579533864239128),(889,222105241501740),(890,224854020571180),(894,3285297),(896,14295793716),(901,69825498636335),(905,4575080794194916450326),(907,1040432681274671254),(908,144128933514870791),(909,954871431287283797),(910,1787975236655292420),(912,14295285892),(914,3187015),(915,272378244514510272473317359660),(916,3318087),(918,220458121805900),(919,222657145061452),(920,217709342736460),(921,1824007332880351250),(922,1787978535861387282),(923,1801489334743498770),(924,140201423978641),(925,2109625631959061982451267304226820),(927,140753663172753),(928,3318097),(930,1745043),(931,1837518131762462738),(932,139104395731089),(934,3318109),(937,37480869840641306955325488),(938,3318111),(940,55528894308372),(941,3542202753600629358668),(942,4685936918815997894663),(943,55529364168745),(946,15301681193),(947,20937876512141676981414615878400802841),(948,131957301346429),(951,76473007717344430653481012),(952,38388006967750141697253431),(954,314467601055266492132563820548),(957,32946549349750620708782124),(958,5152358509531216967696757092155416),(959,508942496181723153),(961,14295376006),(962,140752589619415),(968,4612154421928712806408),(974,131951059804241),(975,140752589611161),(987,122058072793223),(988,1139534415212847257),(990,8560320698773867495464),(991,4685981937217938071569),(992,38388006963242141405921340),(993,972895729361297544),(994,4132561619850535206916),(995,562985690569449504),(996,1842001386330562566),(997,864760953953771575),(998,571992889958408224),(999,1130522268155822230),(1000,382835107062423557),(1001,572019281593229374),(1003,17593863946245),(1005,15053106176229332672544),(1006,463918594066161671),(1007,1040451374381850710),(1008,314474552415622775944287592494),(1064,29138736037893),(1065,31133566480214698580189191),(1066,1148550409083887656),(1067,143617669242685874626925633556),(1068,9335151511563346378944),(1069,314455812589526081664652034054),(1070,1071984270166614182),(1071,391843406298685460),(1072,69826572509246),(1075,118209782145156),(1079,1148541612991111208),(1080,10268893316),(1081,604187283280763150677002821838),(1082,833201118925619224),(1083,1031444175731146900),(1084,68723033874473),(1088,15053106167432971141196),(1089,119307280056404),(1091,119307280056406),(1092,9408708772935536656529),(1093,833201119059836952),(1094,118209849516210),(1095,135255031472281),(1096,69825297129527),(1097,106115154444328),(1099,2576143349063675643335792394616876),(1100,139104395894977),(1102,117108257234996),(1103,84122639433780),(1104,140754468872421),(1106,3320765255823988736044),(1107,139100570148916),(1108,117110337593396),(1109,140754468945972),(1110,70126146885084519554785332),(1111,1107986675685048467),(1112,1153060609203773614),(1113,463926289104052231),(1115,1080989265095893016),(1116,571992890495336480),(1118,82473305399348),(1119,122106193817057960447385617),(1120,37782326469233576784699438),(1121,123709488275508),(1122,1098979476430290996),(1123,1098995419348934708),(1124,828746454008995975),(1126,38386936975519726260879436),(1127,123709488152729),(1128,116560447070262),(1129,508963937866719277),(1130,1139511873076510772),(1131,100615582834820),(1133,69823350890534),(1134,84122639843460),(1135,10268876934),(1136,508942496047505425),(1138,9371954913422083276942),(1141,33854018585810625662386222),(1142,117661972742198),(1143,117661972824128),(1144,314470925711986937148620578848),(1145,140203907621086),(1146,37783101318056913930854404),(1147,1085494516742807705),(1148,9335097462319832735908),(1149,311998673001197845845612339246),(1150,3837377660034230853670),(1151,4169419059958408093734),(1152,9076626847213527859350),(1153,1139511873076502580),(1154,2398355985746165424149),(1156,8892371100950303449128),(1157,125906362728488),(1160,4685909891719534927897),(1161,68727060570157),(1162,4686036006802416959543),(1163,28412966872745217947246596),(1164,508960090515308561),(1165,15905824860),(1166,218254266122244),(1167,140750441799847),(1169,131956697178221),(1170,436871705521209361),(1171,563003285440045109),(1172,3320792278522472734724),(1173,140203907358760),(1174,8389238853),(1175,4169459613798752854093),(1176,314470925970277394523854905376),(1177,1098979476430422068),(1178,127005875183668),(1179,12953518129),(1180,106114751537292),(1181,46732801245209),(1182,309504354959009894547738443796),(1183,127004800630824),(1184,314463066513378650913555816466),(1185,2089179),(1186,1062946280693858449),(1188,4612194982366663843881),(1189,572025329981063215),(1191,132504104607892),(1192,13826097307),(1193,127008090284167),(1194,118211392749713),(1195,139102516609076),(1196,1040457422299242536),(1197,68727060865116),(1198,29139205824517),(1199,1108004270018576479),(1200,68723839246356),(1201,4686035998007196393489),(1202,1085481871016599694),(1204,1842040971433844782),(1205,14295687315),(1206,8523260544995784310824),(1207,72543814246061062355009672),(1208,936832844864536709),(1210,1794196),(1214,117110941868084),(1215,1013428677844263111),(1216,1067415241476603952),(1218,936845491261546632),(1219,69826572509278),(1220,1148513572424392756),(1222,252569994295902161458660843524),(1224,79167588868105),(1225,72846303851792363083071528),(1227,38388006967746843095203917),(1228,1144046262788087982),(1229,38387490413869084560539692),(1231,9445746394417134690503),(1233,140753663172756),(1234,68727060865084),(1235,69822255308792517060386856),(1236,4612194982366663966756),(1237,14429642884),(1239,101166076862516),(1240,1071953480082833553),(1241,3099332257799154630677),(1243,1139543212379906212),(1244,4612190472168892964884),(1245,140752589611221),(1246,123709488275639),(1247,7932924208294592192552),(1248,11678351508),(1249,15435898921),(1250,4021822604766240997454),(1251,8855473099851636269140),(1252,1108003718115303476),(1253,132504104656936),(1254,963154829625891898627079741444),(1255,124806919127092),(1258,8523364137141049639047),(1260,122057334636689),(1261,27808430148951558582378502),(1262,69822255308819459793289256),(1263,959364588171853876),(1264,68723839320109),(1266,4685981960860659482665),(1267,38388006891179600975142974),(1268,999900284628361366),(1269,11074175109),(1270,77078319285472674971369664),(1271,8523595823),(1273,131951059410985),(1274,38387232159452052626817068),(1275,16106987561),(1281,15301746793),(1282,1080989269122424916),(1284,4169432557562009690129),(1286,4612122914325856264217),(1287,1098979476094623796),(1291,382848854380298244),(1293,14497259668),(1294,31131979875570177766735876),(1295,4686036000755102965813),(1298,1108003718182658226),(1299,4575067281746565644332),(1300,106115355779217),(1301,1787959291186192388),(1302,1085494519158644788),(1304,4685981958661636284457),(1305,2292184663456304618860934349520912),(1306,972895723387936791),(1307,69825498669118),(1308,1837530776884428881),(1309,508960089911697440),(1310,140204713083121),(1312,69826370822199),(1313,16980074548),(1314,1787976884513071108),(1315,68726725288027),(1317,69825498570814),(1318,119860458823823),(1319,69826371133531),(1320,3173083187703512612868),(1321,14942295096402295554124),(1322,4648863265240792809516),(1323,55531041890309),(1324,1153060603834826804),(1325,68725987065933),(1328,1085487370991141009),(1330,508942496047636512),(1333,68726725288021),(1334,33853944789827131569438764),(1335,12839366271999205343308),(1337,16980336855),(1338,14429610036),(1339,6494006100305684603015),(1341,33854018585804027250196524),(1342,14905541237433698803765),(1343,4685972947613352853567),(1344,1040449723772100648),(1345,8043717261626612711559),(1346,563003286044188704),(1347,279253415681531925),(1348,4648867771589467684908),(1351,1002760449472315026431040233493),(1352,15089819488501457166344),(1353,1736791),(1354,572010485097603104),(1355,57181517045767),(1356,123315119582646988293447712),(1358,69826370838587),(1359,34088551653395),(1361,17593863929875),(1362,1819489987478298665),(1363,138554573168788),(1365,9445872438574402109488),(1366,999917327058567313),(1369,222656808927236),(1370,34155991781788153232621605),(1371,69826572435535),(1372,1108007568621101079),(1374,47832447131655),(1375,4648867771589669011500),(1377,1013427027100229785),(1378,17114587340),(1379,106115154444340),(1380,15053115174631689027616),(1382,972895730905170073),(1385,122106193677446371126640672),(1386,2361457992901419450412),(1387,139104395731120),(1390,3542180230654153293840),(1391,21104030014091880470053096371689832492),(1392,4685756755037546512428),(1394,140203907358896),(1397,292764215503224854),(1398,4575283472122811891761),(1399,896276805966422054),(1401,508963939276202061),(1403,106115288719412),(1404,4132476041012858945552),(1405,486445941138726917),(1406,314465183056012789434441646124),(1407,1139544861982441644),(1408,572019282062991408),(1409,9408924972111030304961),(1410,3099287203109908037636),(1415,106115221299240),(1416,3320801289020396634130),(1417,382828510462550021),(1419,9298113876332685008950),(1420,468404600970747940),(1422,1769943792292634630),(1423,1153060609002873019),(1424,563007134804648013),(1425,468430992605569056),(1426,68725651284027),(1427,68726255427661),(1430,9372080965826292457557),(1432,972894631258914949),(1434,1148557009576927457),(1436,1824027674583752780),(1437,1783495277937418316),(1438,70126220825214540153864254),(1439,7969682573058819375249),(1440,14967038156),(1441,468429892825489444),(1443,2515249074903823188992562502352900),(1444,1040457421293019176),(1446,118209782366374),(1447,132504104681649),(1448,1130504672546816052),(1450,91819556913296),(1451,132503634845736),(1452,1010196855121254340687550840876),(1453,69823350890518),(1454,13758529681),(1456,117110337847348),(1457,792713258406567976),(1458,8412548518521824772136),(1461,21103604058719614348968641140684431378),(1462,130307430326420),(1463,4169428067157797052452),(1464,56629211357231),(1465,1139543212245393585),(1466,255033179546521786634096230404),(1467,57181517520975),(1468,292766964148019217),(1470,454914145603756037),(1471,68726725025845),(1473,33853944789819433645621292),(1475,7674714809115245346856),(1479,9076834030941080043657),(1480,1139534415145738326),(1481,936854835097075847),(1482,828762948495392903),(1483,139104395731128),(1485,1135024761089998908),(1486,508960090381033489),(1489,508963939410173999),(1490,117110337732660),(1491,9408924959461008801844),(1492,139105000005805),(1493,4685981958108189401125),(1494,628938829810234465041041039413),(1496,68725986992188),(1498,828746454143213701),(1499,100615448576132),(1500,12282159236),(1501,2292073236158125441925010654543876),(1502,8301994201055266644008),(1505,1040450275608289415),(1507,10000318516),(1508,684615318920396824),(1511,1144031413340717080),(1512,9076870068535266394247),(1513,436884899660742676),(1514,127008694263961),(1515,562985691106353184),(1516,1819489987142729748),(1517,292763116058812448),(1518,123708951093398),(1519,9445881521099398504670),(1521,1153061707843379407),(1522,1148513572759175208),(1523,1040450275608019079),(1524,1148541614937473217),(1525,15302565940),(1526,140754603065569),(1527,55616233081580814924283944),(1528,139105000063189),(1529,14647165178680061501444),(1530,9335178535359664046286),(1531,1108004270019043478),(1532,4685909894469454929945),(1533,69825901109295),(1534,436884902143926289),(1535,1108007568621101191),(1537,562996687028002841),(1538,5152341178370962201361577613508743),(1539,1108012516826079367),(1540,9335137996365948010660),(1541,1139543211977138389),(1542,309503447969474753250602401796),(1543,572010484829003831),(1544,972894627769155719),(1545,508960090515251217),(1546,1108007568553926791),(1547,4648867770489754714134),(1548,139102651064473),(1549,139652204838999),(1550,16979255380),(1551,122059683446919),(1552,1130525566757953671),(1553,9076811514592278274198),(1554,562985691509088288),(1555,436871705521192977),(1557,8302007728900203028615),(1558,138554573168781),(1559,8449613206687674122437),(1560,887265758219247657),(1562,571992890830938160),(1563,140204712829121),(1564,29140346839060),(1565,1013428127484280985),(1566,4169459613797343305769),(1567,68723839246372),(1568,1085480221950484616),(1569,563003285440143392),(1571,1031443076219510932),(1576,118211795427380),(1577,508960088569397265),(1578,1108005919353659542),(1579,139104396026081),(1580,968374537145335958),(1581,140754468642868),(1582,140204713058533),(1584,2576175538829833489089161882615852),(1585,8389042221),(1586,999917878961954966),(1587,8449437548705657290792),(1589,30829748465705265861550086),(1591,1040453574210543748),(1592,4612122903329531928601),(1594,1148550408010080308),(1595,1040453574210543766),(1597,1040432681274720422),(1599,4169432557562143907857),(1600,314474552378742799696000426028),(1601,48854727042712331440346837525182193668),(1602,88859885128351824077979654),(1603,88255274450927789317357605),(1604,968375087236440104),(1605,9003096602489420095684),(1606,47832917008409),(1607,68725651185709),(1608,563005483121025065),(1610,16980295893),(1611,563012082606710825),(1612,4649007395824112115788),(1613,69825498636350),(1615,122060220711095),(1617,626473226744648405331644784657),(1618,572019281995767863),(1619,12483657775),(1620,69826371133527),(1621,9408924972111030304974),(1622,25691813736845591783325700),(1623,3468379737510098706453),(1624,534848132125929757002572013609),(1625,139652339761278),(1627,7969952807728494854184),(1628,936832844864520327),(1629,5639163528149804608873601035214854),(1630,106115355779112),(1631,2535581003922877761965156278419502),(1632,16778748087),(1634,436884902009765913),(1635,972895729361297556),(1636,56631627399206),(1637,9445872508951534665768),(1639,1139534415213011092),(1640,125357547167876),(1641,140750441865369),(1642,3505268729757492150293),(1643,139104395829441),(1644,60480052568102),(1645,454892702644117542),(1646,20771479616322655425964912011175411718),(1647,1837521980522930254),(1648,468430991934283783),(1649,1253523),(1650,314462765019847561098163421208),(1651,83572547723273),(1653,463926291520200745),(1655,1153060608935755924),(1656,118206493655092),(1657,463926290647785513),(1658,55528894136325),(1659,3837386660635610390535),(1660,968375087236694163),(1661,56628540153878),(1662,140754468692020),(1665,972894627769163909),(1666,33539064520742),(1667,138001058816150),(1668,391843405828882440),(1669,14295408774),(1670,152463781642743466027242173780642995929095),(1671,31133160660864922755940356),(1672,15089828483055858384913),(1673,47832447107091),(1674,27203708975708465048772612),(1675,1918569482702643314692),(1676,722988418703555085364703068164),(1678,47832447107097),(1680,16107995241),(1683,9076883578784056729640),(1685,16980385985),(1687,1153054010859307213),(1688,6510305360),(1689,831929559901816493596499083329),(1690,1139534415213011140),(1691,2515298598550983041090666382344268),(1692,1801492083522568210),(1693,68725651284013),(1694,10256777048639016206354),(1696,1139534415010627648),(1698,125908376780933),(1699,38386900045993434027507756),(1700,3099323249499515797510),(1701,123709689569425),(1702,626470506440724837014913581108),(1703,53332622811168),(1704,4685909879623900274705),(1705,30829305680793252013326340),(1706,9999646744),(1707,869292044929081486),(1709,71939646596753318401589398),(1710,69823657405496341939363895),(1714,14905261978522136944672),(1715,37782621450487975322484740),(1716,69825901027375),(1718,1459212463857246217),(1721,999917329071923353),(1722,8707894651364148551732),(1724,1753300),(1726,38386715538020300285730860),(1727,314474552341826793549437788213),(1728,572019282331631695),(1729,55529699713069),(1731,8523395679932774555780),(1732,1783478785128718412),(1733,13503521126143398363185),(1735,1067476821644869837),(1736,4169459613798484156433),(1737,69823350931503),(1739,1148550411634647206),(1740,252566971723193293342576549927),(1741,1139534415213011077),(1743,56629010030633),(1746,37783101318059662709833774),(1747,33539064520726),(1748,68723436593172),(1749,20771215915286340538450540156099559448),(1750,572004985794387993),(1751,4612140932572455116853),(1752,443777057703374496970986351988159541411865),(1753,9408924972107942797352),(1754,968375085223280776),(1755,1040449724376080424),(1756,1842007985816510510),(1757,572013781887410217),(1758,134154915848339),(1759,37782252628212986168188974),(1760,436884902143983641),(1762,68726725238869),(1764,135802035404852),(1765,139103657705574),(1766,34156250045217882449068076),(1768,162179173105668),(1769,309501634506904309066553769988),(1770,34156176249234388490338350),(1771,84122438606985),(1772,432397796801888332),(1774,255033179546553312932274577429),(1775,38385424153325907137044505),(1776,69825901371471),(1777,123709488275664),(1779,382819713698390024),(1781,8523489359),(1782,3837206520499544596488),(1783,74357498236005664011919492),(1784,490945691066671136),(1785,508942496182009897),(1786,4686036006805437251688),(1787,1040432131183100036),(1788,1842020078028251140),(1789,68726724976693),(1792,563012080190865453),(1793,309510701745762383706624155669),(1794,30238046232583),(1795,391843405828792327),(1796,126458065109079),(1797,30829748429675369062522886),(1798,1010193228048634083570570797104),(1799,1010196855158192875277879296077),(1800,1819524072808636460),(1801,968374537145335943),(1803,125908578640005),(1805,4575080794195117850668),(1808,57181517373487),(1809,2398355985748178935849),(1811,9335115478367811158180),(1813,391835709247488007),(1814,508963938873499696),(1815,468412297619251205),(1821,68726255222829),(1822,5963285945831363350983996258435077),(1823,247720521171632135),(1824,9003020031948831785108),(1825,140204712927445),(1828,69826370871351),(1830,126458200227942),(1832,454899300049461268),(1834,68726255263789),(1835,309519165702374333741468598316),(1836,1148539960636350516),(1838,139100503089204),(1840,139105000063155),(1842,68726725025851),(1844,139104395731130),(1846,9408911456361258533036),(1848,468400752277233669),(1849,7305658334849832984711),(1850,292763115857453076),(1852,7305658333200229924999),(1853,69825297096763),(1855,1148550411634647238),(1857,1783487578738401321),(1859,68723436593188),(1860,29139809804293),(1861,46732801286149),(1868,2576175538829759720132764454305838),(1870,139102516707476),(1871,752176461297090601),(1873,4612172457768235868181),(1874,4058752127206894788649),(1877,9003096605238333579460),(1878,345767763420896643920313983711795510304774),(1879,9335178533160573640852),(1880,4169450606598088564777),(1881,15089684372816524361732),(1882,4686036006805437218917),(1884,132506252222648),(1885,101167352037511),(1886,1819489987813892140),(1889,8523210791),(1890,1787963140617740292),(1891,106115288473640),(1892,255033179546521786634096271364),(1893,257516917532217056534332588038),(1894,508929300297293832),(1895,309503145848709327832360493081),(1896,4685981960860659916841),(1900,1819489987679658030),(1901,534848132125929757003377418293),(1906,562985691710447648),(1907,792729751416569992),(1909,144128933447737351),(1910,1031444175932530894),(1911,11678154897),(1912,13892763795),(1913,968391030222299286),(1914,292763115857379348),(1915,138544975421525),(1916,508960090515578897),(1919,140203907358906),(1920,7895855035226115022873),(1922,508942495712141344),(1923,140201625305233),(1924,1130522268021588116),(1925,138003005079700),(1927,1842018978516606982),(1929,69826572173359),(1931,14905541237437054328885),(1933,1139543211977195727),(1935,1157557610485874752),(1937,572019282331631663),(1938,123315045795677841220386894),(1940,572019282062999599),(1941,2361467000100808409132),(1942,37783101092859337825787910),(1943,88255274563517779733061636),(1944,314470925970241356379577516064),(1945,9445818456959444795598),(1946,30830818381368988665061396),(1948,628947897750361596845895303334),(1949,4685905389770248912958),(1950,5841613771736172951134364904988697),(1956,140754468774062),(1958,1148555360443424943),(1959,2576138397604274131616361812738052),(1960,468430990793056263),(1961,11207630870),(1962,37782363340203724858834988),(1964,8449622215536330580174),(1965,311987186397950438710744129558),(1969,88255274473445787185610756),(1970,134154713972870),(1972,9297717512285738139702),(1973,140754468946099),(1975,72846340961463739788607638),(1976,4575080794195117850661),(1977,4575080795294830805029),(1978,10268844165),(1979,495453140528324615),(1980,117661570228367),(1981,34154294447124747430969348),(1986,106111194366006),(1988,572025328839942191),(1989,140750441619496),(1990,76473634920157584555679894),(1993,1112490274037334068),(1994,17181941987),(1995,37783064370525569305378836),(1997,972878684850667665),(1999,1085481871150817416),(2001,486445391383175204),(2002,139104597410011),(2004,436900846203306001),(2006,292756517445337105),(2007,19647295310230786880356356),(2008,1153060609606852813),(2011,21103705443539299784353635982117109780),(2012,117110270533684),(2013,3837138962656105013255),(2014,140754468774061),(2017,7449534511),(2018,1040432131183337622),(2019,508950742049349673),(2021,21103766337807413642610294070893183017),(2023,138000991568022),(2024,139104597410019),(2025,1157564208629399648),(2026,4169459613796068098093),(2027,8892371100950639321294),(2029,14899962006),(2030,33854018585808976394944558),(2033,9731874868),(2034,32988906004525),(2036,604186074354943536038498705433),(2037,124806919282838),(2038,122060287959223),(2039,15435898981),(2040,15436906601),(2043,16108011625),(2044,158475065629483205501621837831),(2045,4161200135),(2049,101167352037529),(2051,463918594066292761),(2054,1139536612088504494),(2059,1031444175731146949),(2063,14295376005),(2066,508963937866588197),(2073,727940178934492593807220351012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c08980ef0fed 0x2e46b982cb0f4a 0x17c053801108b6 0x26f4096405f901a) (w 0x17e26e805f0022 0x29e43388af0019 0x2e619f8c191071 0x3be4e183c30ec9)) (q (w 0xdcc1ba868b1b71 0x37a089cef51c22 0x34120812f01ee 0x34c7ba80ad0126) (w 0x2b615e8a8301a2 0x37e24e8a731029 0x3b1c096c67b06f9 0x138c47887f714e6))) (q (q (w 0x546409805f102e 0xf240a880df09dd 0x3206fc8131476 0x1e46da8103183e) (w 0x1fdc09a8ce31d8e 0x28ec27884ad11e2 0x1fda0a8c05f102e 0x1e7404086b3015a)) (q (w 0xfac3978151082a 0x204c51d80df078e 0x1e9402f8817152a 0x31943f240ad9012) (w 0x120c2568b3b0ba2 0x17c40b84e30296 0x1a7c27840df822e 0x1f4401e80df1232)))) (q (q (q (w 0xc2451d8a9502b6 0x202440b881301da 0x2b605680df80be 0x3414520859b03d1) (w 0xb744698347046e 0x237c01d8c890fca 0x338c03c8db501c2 0x2cec37184f3093a)) (q (w 0x1fdc7638b390e12 0x17c40b83cb11e2 0x20404a8b8682a3 0x1fdc0a884150f3a) (w 0x205c40983cb11e2 0x1acc3fb415180be 0x25439780d3057a 0x10543ce84170102))) (q (q (w 0x1e9454a815109e2 0x202440b881301be 0x2b605683cb00be 0x59206fc6750701) (w 0x2bf20a8c3170276 0xb720c1c72f15a6 0x1620c5c2df1ee2 0x3420e4c34b12c6)) (q (w 0x44a101cc41149a 0x17c40b815101c2 0xdcc3458ed88227 0x44c3f2835306ea) (w 0x2ce403c80df0fee 0x127424d8ce3102a 0x17c40b84f31592 0x87e07b813c8423))))) (q (q (q (q (w 0x34f2089c11300f2 0x1afc08987e506a6 0x116c59d8b390782 0x17c40b84b70f4a) (w 0x8f616082028227 0x44c20e878b0102 0x2a54255881514e6 0x1e94108843d082a)) (q (w 0x35f2089c05f102e 0x1f94631853d0bce 0xafc06f8893102a 0x84427281130fee) (w 0x17c40b8a95096e 0xa145ed41138f4a 0x1aec2788d4f0306 0x2041608c408307))) (q (q (w 0xfac20c83c90f16 0x37c3fb8a730306 0x13c4277849d102a 0x2a542e487a50226) (w 0x285a06fc05f102e 0x205c25b84f30936 0x44c27283cc8227 0x44e0768817096e)) (q (w 0x1064539823d0f15 0x13c420a85c90306 0x1cc2108c05f102e 0x1f9413886310832) (w 0x205410887f70132 0x44c5428d4f09e2 0x56c03187d1007a 0x2a5406f80ed0612)))) (q (q (q (w 0x172402f8809102e 0x298410140ad815a 0x2aaa06fc2c11882 0x3dac4df411386de) (w 0x23740a8420383e6 0x84618b8081176a 0x1e4006810302a1 0x188c644830505a6)) (q (w 0x5c403c4151862e 0x9d66da8185047b 0x1952142c9370bb5 0x62c164c3591f86) (w 0x8f611e819285ab 0xac415281471201 0x8446838202860b 0xb72101c135062e))) (q (q (w 0x80c3f283530d82 0x204c22d84eb0226 0x205453980df0d02 0x1e2c0408817124e) (w 0x138c02f8367033e 0x80e09a81508227 0xb74362836f1c19 0x1b043e98d3d089e)) (q (w 0x80c3f28353146e 0x37c4098113087a 0x1e2c40a808114e6 0x1e9422d819f124e) (w 0x1e92089c05f102e 0x38413a42038406 0x127435282c90316 0x3b1c02f881709ce)))))) (q (q (q (q (q (w 0x193414242118fee 0x113c00f868884eb 0x3fec69e86c10d7a 0x2d5c1bd4285887a) (w 0x64c13a81731026 0x12b42748135050a 0x3b1c02f881708b6 0x1e9408982110fee)) (q (w 0x28c46f8db48327 0x1e7404082bd01a2 0x20620a87f71d8e 0x204068c2bf06f5) (w 0x1f94108819309da 0x44c3fb8ec70406 0xb52040c0ad0f4a 0x44e273849d0d4a))) (q (q (w 0x3414520859b1aa5 0x64e389818b023a 0x204c7cb87491029 0x64c4ad8d668407) (w 0x113c00f85930406 0x24ec1258113087a 0xaf444987e50c92 0x3b440b87f70f16)) (q (w 0x17c040819d0336 0x205a040c809015a 0x5443f240ad80be 0x29420a8c7a5026a) (w 0x56c01e87d1087a 0x3b422d819d02aa 0x2a047fb415182a2 0x1f943fb89cb0626)))) (q (q (q (w 0x3ab20a8c08102a2 0x3fdc40a8f950c3e 0x64e2a0805f0d02 0x18342bf8fd11811) (w 0x15047f888150407 0xdd4273864e8423 0x148c705868b04d6 0x92c19b81930422)) (q (w 0x1b0467282dd0346 0x249c46d8ffb050a 0x138c22d80ad06a6 0x64e1b381510102) (w 0x8c413f88b9102d 0xc8c0ad81a300c6 0x52c076819d1276 0x150402f83670326))) (q (q (w 0x64e0a882f10102 0x5cc5aa42118fee 0xaf41528f390482 0x140476381bd06f6) (w 0x3b1c30f8135025a 0x17c3d28ff71a42 0xdea096c54109c6 0xafc3d282859d8e)) (q (w 0x4b60408211025a 0x127435285931c35 0x7c4ae844f09ce 0x192449d824b01da) (w 0x148c282898c8423 0x2732164cff71a42 0x3b479786d51f2e 0x1724324893b0496))))) (q (q (q (q (w 0x2fdc1e442d58592 0x1c4c66b8a73022e 0x1b5c3fb88150c3e 0x84416482d51fde) (w 0x192449d8483102e 0x64c096814b01da 0x54404084e300be 0x136c55640819012)) (q (w 0x136c4398970825b 0x3d2455681cd0152 0x1e7428c860d1f7a 0x166c4f28c3d0ace) (w 0x1f944098811052e 0x20430685630f4a 0x138c02f83670d02 0xf2426d81d082a3))) (q (q (w 0x1ec43f8813b14e6 0x8520c9c6051f62 0x166c1e4822d09b6 0x64c3f2881114e6) (w 0x2040a886051f62 0x138c02f83670d02 0x190454c881282a3 0x2040a8819d152a)) (q (w 0x38416f4151815a 0xe6447c8b5d0346 0x2ed47f5860d0a2e 0xf220c9c13b062a) (w 0x162c2c68a73025a 0x27cc3ce85da825b 0x51c14841cd9026 0x166c0e681930906)))) (q (q (q (w 0x1fdc3f288131022 0x2042b184e302a2 0x3fb20a8c815015a 0x261c66984ad0906) (w 0x1fdc3f288131022 0x54431989270cf6 0x54602f84e3015a 0x28720c9ca9d1c35)) (q (w 0x1d6416d80e7153a 0x6ac2b68a570a56 0x204c408880f0b36 0x17c0408151102e) (w 0x25404180d281cf 0x14c41e488731dde 0x3f3c5f38bf71f8a 0x191c1bc86070f9e))) (q (q (w 0x187c09682b70556 0x20e539860d0a02 0x3be45fe864d1b21 0x1e2c096885881a7) (w 0x204c27187f701a6 0x8ec80641518c1a 0x54418a8717111a 0x20c0a842118276)) (q (w 0x3b4613878b028e 0x138c10887a50906 0x23d422740838102 0x9fc0768b011d16) (w 0x1fdc669837f0f4a 0x205424e89270c6e 0x1f9440980830cf6 0x39c04084e300be))))))) (q (q (q (q (q (q (w 0x10f40384083815a 0x151c0ce830c80e3 0x34c10c803f00e2 0x295c0d5829711fe) (w 0x16640e98d5a80e3 0x2dc14c81cd11fa 0x15ec3c540b79026 0x2de09d8315016e)) (q (w 0x1fdc05b893b0f49 0x204c40781ab00e2 0x2b404185650fca 0x65a038c0e70102) (w 0x51c4aa408389b6 0x139c3208cde816f 0x32e446f40d3896e 0x39e04a843116ba))) (q (q (w 0xb7416f81a5068d 0x2dc07383c882a3 0x10640c140e794e6 0x60a0cbc19f09e2) (w 0x39c3d2819d07b2 0x1fdc06981970f16 0x127424a88150132 0x60e02f88170b92)) (q (w 0x1904279841d0781 0x13bc25884b7033e 0x2054073878b033e 0x60c02f8817124e) (w 0x1fdc18a856081cf 0x20403887e501ce 0xf2404a80c881cf 0x315432c80b7102a)))) (q (q (q (w 0x6a43c58385028e 0x309c22781a50356 0x1e9424180ed1276 0x1f94311818301ce) (w 0x1c42e4808109c6 0xf647fd8a1680e3 0x3a2c0c5811306ae 0x326290849b093a)) (q (w 0x4d45ae80830791 0x20e5398eef0152 0x2a61e484ad1fb5 0x34e1a980d30ca5) (w 0x12741ab84490315 0x17c40b852101a6 0x116c06980c90d82 0x3eba064c05f102e))) (q (q (w 0x14841a98e231ff6 0xf546ef86f081a7 0x62c3648a6b181a 0x148416e82df089e) (w 0x39e745843d01a6 0x44e3ce8a7f0399 0x318c31b856f0de1 0x1e940898083102a)) (q (w 0xd5c07380e101da 0x205c064881308b6 0x81c706408380be 0x1f4c34a82df089e) (w 0x3fec17a86c1146e 0x10f422d88130106 0x3a2c02f88170192 0xf240b9840e8107))))) (q (q (q (q (w 0x44e5398cd71cd2 0x380c16c8d0d0135 0x205431d8c630a72 0x3b43d281350226) (w 0x148422d835701ce 0x20c2e480d30fee 0x17c40b80c9087a 0x26dc407409b9d16)) (q (w 0x26e43ac81a3102a 0x367c360881105be 0x32404185c90136 0x1c6040807108b6) (w 0x20e43c875f1705 0x26e16e8f7305bd 0x2022064cda91279 0x181c73040e780e2))) (q (q (w 0xb0405b81a68307 0x156428c419792d6 0x84626d8c2e840f 0x14042ab857f1fd1) (w 0x23245da800c842b 0x34019825a845b 0x61c5b18171031a 0x24c159823b1dde)) (q (w 0x32e26a80ca8067 0x132c6978f1b0791 0x17fc27041878ce6 0x1274402425b9846) (w 0xa9c77342918ffa 0x212c24e88208533 0xa2614485da8557 0x32159cb2d1049)))) (q (q (q (w 0x322215bcd0b1a8a 0x2ea412042c18626 0xc0430382d103da 0xb261898147111a) (w 0x95c013802b08b1 0x7b42af89010306 0xb0418080a703ea 0x188c3078147111a)) (q (w 0x140417182b6814f 0x256400641ed8ab2 0xb0630f8c0704af 0x3d6216ac61f180d) (w 0x3182184c4c1098e 0x10340af43238b46 0x57e30f83ad0a6a 0x43623c86790219))) (q (q (w 0x29e18982c9014d 0x224a164cba30e4d 0xc161898623060a 0xd1619d83430ddd) (w 0xd4c5ad811d1775 0xd7e15388b086bb 0xcc55684db034e 0x65a019c60f14e6)) (q (w 0x60a0cbc60f14e6 0x31449c41a787be 0xeb432140c59aae 0x18dc74487c486c7) (w 0x2ab21b8c0ed089e 0x11c466343798996 0x2fda1c0c13502d6 0xe4e23c813b0c46)))))) (q (q (q (q (q (w 0x5ac0b480f700f1 0xe7e23c8c2a82d7 0x265a1d5c4cb08d9 0xee62588b391472) (w 0x17742eb841b1b99 0x68c0d2851b0ace 0xaec4ec43c38a96 0x147a065c4d50196)) (q (w 0x34553839713d6 0x27bc79542bb9a16 0x3d6a1e3c4b90ca6 0x17e422a43df8242) (w 0x1404309820687cf 0x7d42ac8536840f 0x11045ba43e98a02 0x100e0cd8eea87ff))) (q (q (w 0x18e2206c3971e11 0x3dba207c63b138a 0x2de4708441183ea 0x102c7bc441986e6) (w 0x1e40b2441d91ca 0x145c4ba90168847 0x10c628086131a8a 0x25640188f0b1d5d)) (q (w 0x253c57244498312 0x11be18b89a68897 0xc5c099896b0845 0x7fc73c4471820e) (w 0x59e11e81668913 0x165211ec1f30601 0x12ae11885190562 0x27a41bd82b11201)))) (q (q (q (w 0x340f98eba8973 0x10fc68744bf92d6 0x1104090891110a2 0x131e80f84be898b) (w 0x134e24f84411a1d 0x4aa26ccea30a15 0x149c79a412b820e 0x21dc0fe82b689bb)) (q (w 0x15640de89c10e8a 0x7f630f89750a02 0x1b8411b81e91a09 0x4643818689068e) (w 0x138612587130d0a 0x13ae3778e0b1455 0x1cba276c44919a1 0x1bcc24f84971b02))) (q (q (w 0x142e19d895b0ad2 0x236c45c868b0809 0xb7228ac19d06a6 0x1744363451b920a) (w 0xcbc25882f702de 0xb6c00e86a506ae 0x16b20b7c2dd01c6 0x740718b75049a)) (q (w 0x3f52126c2db05ba 0xee44c3432f848e 0x1b5469884428773 0x12dc327451d836a) (w 0x18841f445278b42 0xce4b580328a73 0x12b40e98aef05fd 0x22340a389870602))))) (q (q (q (q (w 0x5bc76742ff8b36 0x152e03888248a7b 0x2d322afc0711041 0x2540298b93034e) (w 0x136c05183c912de 0x183c06281d11eca 0x69e4b5814714e6 0x1e0c096818303c9)) (q (w 0xa0c6f68f1283a3 0x69e29181a68ac3 0x211a263c313098d 0x17c64a457b9b96) (w 0x342c2fe81e48b07 0x1fea2c4c45308a2 0x163602f882f186e 0x323c3778a891d89))) (q (q (w 0x405c2c445958bce 0xdbc3a986528b13 0x3b4324844f06d6 0x2d241b18fe88b2f) (w 0xd8e30685010ab2 0x16766678bc31a15 0x1fea1aec95d06b9 0x46406945ad9722)) (q (w 0x181c5d445b396b6 0xc1e3108717060e 0x822dbc3050fdd 0x2eac17040219b52) (w 0x350441145b99872 0x14a4025852a8b87 0x14ae2d6882e8097 0x16b62cd832f0b71)))) (q (q (q (w 0x16e62958ccf0b85 0x177e3718e3d1239 0xc0c1bd82d11979 0x19c45f642d18626) (w 0x13443db87828bd3 0x167623a859c8be3 0x19422fac2d50019 0x17e679586530cc6)) (q (w 0xc1c7f4853108e5 0x132c30f812d0c1a 0x2a3c3b543078a02 0x8d66fd823507ae) (w 0x18e470883d7151d 0xcfc132863b0f22 0x366c4338f8c88e7 0x2db474e45318c46))) (q (q (w 0x18064db86750c8a 0x20aa0c3ca73030d 0x20c230dc84900be 0x44412883b00e2) (w 0x1fa402f87f48c57 0xb8c30489d48c5f 0xc4c11182290052 0xa60fa855b057e)) (q (w 0x202111ca730525 0x97c05042939132 0x236c45c8a9f1ff6 0x2865ad814d06a6) (w 0x349c120817b1fad 0x18c61d185011212 0x20ba10ac60d0429 0x207a31fc84f00be)))))))) (q (q (q (q (q (q (q (w 0x1c4411464180e2 0x34e41df83488c87 0x187c31843498e6a 0x19161a18e3a8c63) (w 0x16de41585b71001 0x145c10882d50e41 0x14042ab86130372 0x1a2c76182168a2f)) (q (w 0x196633c89ba8caf 0x27142f3465b8fee 0x382c17a465f9bf6 0x17c3fd4661957e) (w 0x17c41d4667900e 0x13444794669904e 0x1a0e0c689928cd7 0x341e4813f1de1))) (q (q (w 0x8ac03b807d12ea 0x1f619d816e80ef 0x4fe34583551b81 0x146a115c33705b9) (w 0xd4c5ad8ffb1f5e 0x146e07180e904d2 0x1fca343cb711d91 0x92c16f41818302)) (q (w 0xb8c006468985ba 0x88c5f881110c0a 0x51c208858712d6 0x161e1a986c08447) (w 0x1a5e19e8fe51869 0x1a7e1ab89b31d0d 0xe0a358c5a516b1 0x258416d8ffb0b0e)))) (q (q (q (w 0x161e19f835316b6 0x1ade3458ec319b5 0x6e42498b950019 0x321c16d449392d6) (w 0x1aee37786d91c36 0xfa435ecdb71051 0x16641f4c7e50c42 0x139c22787328d87)) (q (w 0x257400f80e90dce 0xbd47fd8d5303d2 0x1a941ab84b1153e 0x54c0a6804c8d8b) (w 0x79c1d2848709de 0x1c9451c809f1672 0x107c20d86a90dbe 0x147436a86db0dba))) (q (q (w 0x16a400e80e3036a 0x149c32482db05ba 0x64c36185b6809b 0x13635d86c5009a) (w 0x27e41981d71081 0x14e442381d71069 0x34e204fc7e5013e 0x1b943aa84bd0876)) (q (w 0xbd47fd81e90dce 0xd5c52083f7153e 0x16e440641e78d4a 0x192416e8f6901c2) (w 0x79c04f8599153a 0x1af2026c04d0d76 0xfa44cc87e51692 0x192c2e485930b6e))))) (q (q (q (q (w 0x1382026c04d04ba 0xb7467a809b1ff6 0x123c17a409f85be 0x375451c85dc83cf) (w 0x34c42e68508874b 0xa741d283bd071a 0x1c8c2d0864d1826 0xe9637586f90dea)) (q (w 0xe944978b390c9d 0x38c0f383570de6 0xe9604f80ed01d2 0x4a21f4ce1b05b9) (w 0x56c01e848f81b6 0x1cc0ab451d82aa 0x1639b800501b6 0xa742ee8507089e))) (q (q (w 0x14740cd84e709d2 0x1cb434d86bf0dee 0xb7c67a87310dda 0x1f9418989dc81b7) (w 0x1228ec15b00c6 0x1a7404583db070e 0x1be437f86fd0d46 0x14740cd84e7053a)) (q (w 0x106c2b585dd04fe 0x39ec0d18a3701b6 0xb7416f809b0b6e 0x1341d283e919ea) (w 0x29c40440058b42 0x17243f282d7102a 0xe9400285b701da 0x33543274005809a)))) (q (q (q (w 0xb74076892f0117 0x13400285270326 0x26e39986f2800b 0x29e2e685cf0185) (w 0xef4046838d0a12 0x1a9c37a87230136 0x2f42eb408d8de6 0xefc399409b8baa)) (q (w 0x23404d856b0116 0x11401f81590342 0x13ac36885d105f2 0x79c1ab86f30dde) (w 0x27c07680e901c6 0x22e38c8154808b 0x7d4046c62105a1 0x27e29588268137))) (q (q (w 0x1402680451f09 0x1162e1881a800b 0x1ca05ec41f0511 0x13a434d815b0116) (w 0x176c67a864f1676 0x2f44978f1304c2 0x3b458840bd8b46 0x176c20b8a4f01c6)) (q (w 0x24bc05e8f1304c2 0x134002894b0b46 0x205c2c68048800b 0x163fb80050b92) (w 0xa6c48c841f1e61 0x56c0458cba809b 0x14e440740bd82aa 0x16643f2881101b7)))))) (q (q (q (q (q (w 0x1f94019878a8513 0x193a019c8151012 0x37c42ea429b91e2 0xa26144829b0836) (w 0x7d40f88eef0f0d 0x3bbc1af89b083e3 0x2064417878f0c1e 0x166440881f10066)) (q (w 0x7c4497829a83e3 0x2f407080ed0512 0x1acc34e8693009a 0x138c0ce83af0d02) (w 0x7c632583670b92 0xa261a9840511b5 0x123a06dc0db0fc9 0x22e04581550d26))) (q (q (w 0xa6e3f2859d1019 0x3da4405829d9012 0xdb455a82e086bf 0x10846ec865306d6) (w 0x36c1af859715e6 0x16642d0808b0332 0xfbc2be40db9022 0xb8624584bd0776)) (q (w 0x1cbc716836f05b9 0xb841af8af30916 0xa2406d808b0c9e 0x1bd437987430ec2) (w 0x22e0f888110456 0x204206dc35303cd 0x36c07681f106be 0x22e04580e901c6)))) (q (q (q (w 0x3bba06dc22b10ad 0x7c6651878f08d2 0x12402f86250c1e 0x67406d80e1102e) (w 0x390c41340db8b92 0x36c40b804900be 0x2f206dc61b0b92 0x1a4c34e8a5518a6)) (q (w 0x20a2170c19d0de6 0xb821b5c84300be 0x58440b42e18456 0xb840b0c35f088a) (w 0x18fc06d861b06ce 0x7c441340db8116 0x17c312860f1c86 0x12607088170092))) (q (q (w 0x22c30d863f01b6 0xd54789408b8b92 0xc2c2b38e6081b7 0x175c0fa86211f9e) (w 0x554137862f022e 0xa1c0ce8dc11e0a 0x10841df873683e3 0x33d42e880070e7a)) (q (w 0x140471342e187a2 0x10ec253430b8ab2 0xb842e8844f0ea2 0xc2c1b58cf50a0e) (w 0x176c0d1856707a2 0x2a7c16f877f0bae 0xd447e182f71ff6 0xa1e31f81f1050e))))) (q (q (q (q (w 0x18fc0f8836702c1 0x186c31f8049050e 0x1724002808b01b6 0x126362818a800b) (w 0x66c3ff87490f25 0x77c270895d0362 0xb740d189b70092 0x18043fb404985be)) (q (w 0x386c045c2db0346 0x3a407081e706ae 0x204c408804901c6 0xd1c0454161800a) (w 0x8dc0ef80070e0e 0x38407480e302c2 0x1440888130092 0x1fdc01487e4800f))) (q (q (w 0x1fec04c87e88117 0x204c003808b02c3 0x205440480051022 0x3b40248814800f) (w 0x111403881608093 0x1fca0b0c8130092 0x58441788050052 0x204c40880070092)) (q (w 0x302c4064007800a 0x1ffc22388328053 0x1c4c08e84e114ae 0x114324893b042a) (w 0xa640a88110052 0x211c40080990fdd 0x1c04f80290116 0x202a003c0051026)))) (q (q (q (w 0x1e0038029815a 0x1f9449f82c70445 0x1162ad88150102 0xebc40988111016) (w 0x20540c3880c8093 0x14024880b1026 0x17c4264005800e 0x140144007905a)) (q (w 0xb041d98c04800b 0x183c28087451eca 0x17c2a080811406 0x12640a85c90c3e) (w 0x204c3fb82931029 0x12640880050092 0x280c3f2896b03d9 0xcdc0b7409f86ba))) (q (q (w 0x27c40941618a2a 0x5840ce8081008a 0x11640880050092 0x2847fd822b1d59) (w 0x3d8a024c35311b6 0x5e436c800d001e 0x97426086270dde 0x3ce407682c306c6)) (q (w 0x1f9449f829d05c6 0x153c50185010092 0x187c02f85410b92 0x1264068d2b0fee) (w 0x203402481871025 0x12b459e4049902a 0xd4c46d8d5d03a6 0x20440228048813f))))))) (q (q (q (q (q (q (w 0x202c02f8817000a 0x11616b857a800b 0x13b2002c00508b6 0x1164156818903fa) (w 0x202434b860f0fee 0x205c34480e101da 0x36dc3fb404980be 0xea400640a18fca)) (q (w 0xf242fe82d30102 0x29cc26d8c59101a 0xad4556814706f2 0x28419e8b790f16) (w 0x12449f87e50486 0x11440a80051022 0x1a5451b8746800b 0x8240ab811905e6))) (q (q (w 0x203416f8e3f1bbe 0x12674487f7055e 0x3d941cd821105a9 0x11643a2803107ca) (w 0x183c02480e10312 0x17c40b845b088a 0x24ec1058dde8063 0x2034018880900e2)) (q (w 0x1440887f7055e 0x16ca018c05f102e 0x17c40b80311d12 0x18241714031800a) (w 0x1e0c2b281ff1c26 0x1e2c024c5c903a2 0x75c4068099184e 0x63c16a40a18fca)))) (q (q (q (w 0x61404283b303fe 0x51c4b580491eca 0x1405080e10c1e 0xc43f280991022) (w 0x264406855501ce 0xc43f2800503ae 0x341d984888093 0x45c031896b203e)) (q (w 0x1e2c0ce815502b6 0x11c20040a19f5a 0x1e2c0ac8389052a 0x38c777830d1322) (w 0x1c5c11d80a101c2 0x1f9414d819d028e 0x1d9410a89f6808f 0x23fc7dd8c6a8143))) (q (q (w 0x203c14b80db0356 0x51c0c383071026 0x3eb43c582c30fca 0x1c440680a101da) (w 0x1fdc02388090142 0xc400280490652 0x12602f88171022 0x40cc7dd806d1ba1)) (q (w 0x8cc14785550432 0x11c1db40a1834a 0x26419487f71cea 0x6942a387e50142) (w 0x12401880051022 0x1640a805f102e 0x48417c83ed1a11 0x67422089408063))))) (q (q (q (q (w 0x160028044808f 0x2904126832f0325 0x204a022c2690b36 0x1fdc13b80451132) (w 0xc4c17f40458a46 0x205c02287e50132 0x1fdc040805f04ee 0x11600285231016)) (q (w 0x114024c4391839 0x15342468816808b 0x172427181a68143 0x17243fb87e5039a) (w 0x160c050854d0b36 0x1f9206dc005008a 0x28406d87f70132 0x205c00280450b06))) (q (q (w 0x286004880b0b06 0x1924381832d02a1 0x3a24412868501da 0x15346cf8cfb091a) (w 0x106c1ce40db8022 0x15340c982831e52 0x24ec0d582dd0b36 0x153440c80ed0b5a)) (q (w 0x153407341518b56 0x58600280450142 0x60465981510131 0x4406d816111de) (w 0x11600280450142 0x1a5c1b983370d0d 0x257440b835316b6 0xca04cc05f033a)))) (q (q (q (w 0x17242a48681009a 0x17c0ce836709c6 0x111400280450132 0x3d8c5918db08067) (w 0x1b6437180bd00d6 0x1bbc34e86930e52 0x8ac77a815b0de6 0x3054006404d833a)) (q (w 0x28680b8d450422 0x143434882d90831 0xe14050880f1166 0x65c53984590f16) (w 0x1f944098623027a 0x38c07480e10c1e 0x116c0ce813f009a 0x60c5a6404d8132))) (q (q (w 0x15fc0dc800d03e6 0x1f944098ff112d6 0xcc04c8523009a 0x205c0408005008a) (w 0x32546bc403380be 0xcdc6ee40338066 0x3772026cb71067a 0xdcc16d8245069a)) (q (w 0x67407c804d06ee 0xa9c4c2404d96e2 0x2f60088cb28133 0x36e2a6854716d5) (w 0x203c0a38d070925 0x36c0d580e70fca 0x6741b383290a9a 0xcc02280051b76)))))) (q (q (q (q (q (w 0x36c023880a81b7 0x216206dc033008a 0xcdc52a826f1302 0xa5c5328375067a) (w 0x183c4188a3d105a 0x2b405e804d0012 0x15340ce836709c6 0x14022803301b6)) (q (w 0x1fdc695880c8067 0x1044298cc8808b 0x3e2432840bd81da 0x122c44840db8b4e) (w 0x169421283db0782 0x3e40cc895c81f3 0x1294724859b0aee 0x1d3400f8cf50032))) (q (q (w 0x3b646dc86910e82 0x9a454f8ffb0456 0x1a5c28d82df05ba 0xe9a07cc04506a6) (w 0x12e0258c850b4a 0xc000812910a1 0x3d8c11586f30d26 0x4a6115868f0daa)) (q (w 0x4a6094833d05b9 0x1b8437987290095 0x3e4094404b8dd6 0x202209ec04508b6) (w 0x4fe070880d199e 0xfc664413d827a 0x12c54b804102ae 0x11422d822b1ca2)))) (q (q (q (w 0xcc07c813d027e 0x12f4329403f800a 0x1bcc2d287550876 0x2fec1a986971c92) (w 0x394402540418586 0x10409480bd0097 0x2fec01f80ed0586 0x14019804508b6)) (q (w 0x12e115804a807f 0x12a07ccc1d1015 0x1045fd8129017a 0xfc07c843901da) (w 0xfe0028033008a 0x20344078c571025 0xfc2a485450066 0x14c4407403f800a))) (q (q (w 0x34d2020c8090fca 0x203440480411862 0x191a020c0451b76 0x51c306812d1a0e) (w 0x3eb43f2878b101e 0x1146dd804101da 0x2f42a386908097 0x1bcc02581ab035a)) (q (w 0x10407682c31cea 0x106022854d01b6 0xca4020825901f2 0xcc0228367007e) (w 0x2b407c4005800a 0xfe00888168067 0x160028033088a 0x12fa019c5a70c9d))))) (q (q (q (q (w 0x1440a40418626 0x1e2c15a8782800b 0xd1404082710336 0x36dc3f2859305ba) (w 0x12e40588110fee 0x13ac01085d11c09 0x2f616e83451b52 0x28dc3748adf0c6d)) (q (w 0x1206dc6510ca6 0x1e0c3c5404b8096 0x13ac01d811d0806 0x1f4631880b0102) (w 0x12c07480050b26 0x1fdc18287e48097 0x12e02581299016 0x1cc44d28bf31d0d))) (q (q (w 0x149c21f8c811e56 0x3240748a5b0666 0x4b638584b50ca6 0x12d41f98caf07b1) (w 0x3240968fdd027b 0x1c2c654865314b6 0x1402584dd096a 0xa4025c0050492)) (q (w 0x3234090821c825b 0x1864168413f9e6a 0x1fdc40b893f0fca 0x100c3e441519022) (w 0x4fc0a841619a22 0x4fe002804b025a 0x47a0a8c0111049 0x25741a680e301e6)))) (q (q (q (w 0x2f5c638833f1e6a 0xf74562411f833a 0x27b42d8855b0bde 0x81c22983e71246) (w 0x18cc4088481102e 0x37ec07081a30ace 0x47c52a8da91d0e 0x33145eb826104fe)) (q (w 0xd9c19f819d18e2 0x116c21c8151027e 0x14271804b025a 0x30403980208097) (w 0x66c2ae880f19ea 0x15041dc82711026 0x1bcc37a86ef1bba 0x1f46b4868f0d32))) (q (q (w 0x15241dc407398c6 0x28c0bf81908183 0x444006814516c6 0x88403b40a381fe) (w 0x28c4ba814f01be 0x66c3c582bf06f6 0x1cc060881304e2 0x1bd437982df0346)) (q (w 0x1fdc0408ddd0dde 0x1f46318d691016 0x1402581290052 0x1cc124802880e7) (w 0x125c31d4073800a 0x1f2448e83c1068a 0x296c26280c901d2 0x12d412484410ca6))))))))) (q (q (q (q (q (q (q (q (w 0x1de3ae8de10e16 0x139c24f80c710bd 0x10fc2f085950966 0xbe40f081e310a2) (w 0x582051c0770242 0x66c25c87db022e 0xc4c26b878b09be 0x10426389430c3a)) (q (w 0x12043fb88170fca 0x1dc0a8845b09c6 0x12c03980a30872 0x127c4404041800a) (w 0x139c26984608147 0x383c68740c1887e 0x15247bb85290f92 0x31e21f80e301d2))) (q (q (w 0x37e2598b7709e1 0x205c409892b0fed 0x3d440ac40ff80ee 0x28c68787c91bf2) (w 0x38c074849f092e 0x10407f40df81be 0x1060258073000a 0x3cc06f85450ecd)) (q (w 0x36a42f3804d033a 0x2f5c026826114aa 0xcfc0ce8c71198a 0x12c03980770082) (w 0x164c05e4041800a 0x2574094804b8d92 0x18da026c029000a 0x121c327826d014e)))) (q (q (q (w 0xbd439a8d39077e 0x1b4437181e90342 0x400980190d5a 0x1bcc37782390006) (w 0x1b2416f85930096 0xc8400640739b52 0x202c40887f705aa 0x2adc2ec84ad04fe)) (q (w 0x35fc19186351bd6 0x7c039800f089e 0x1b2431982dd0096 0x4a42e480291b52) (w 0x3e0268041000a 0x7e405808b1021 0x37ac06183f907f5 0xa7c1a489b91afe))) (q (q (w 0x1de436886f70342 0x8e400180130032 0x1bd437986ef0d1e 0xb7416f85930096) (w 0x7c0148da90d92 0x14026800f1026 0x196c40440038082 0x286a009c80b001f)) (q (w 0x202c404880d08ea 0x204c009880c8033 0x3b40208018803f 0xe9a001c00301c2) (w 0x1ca4179852f07e6 0x359c53e800110a2 0x388406440199ad2 0x37d42b488610032))))) (q (q (q (q (w 0x6601485490b36 0x1fdc15f867906fd 0x136409880d0097 0x35a47a740198032) (w 0x3a42cd83330252 0x14020801901c6 0x3b4014801f0006 0x10400280030032)) (q (w 0x24fc04687e48007 0x3cd400cc8110fee 0x205c26187e4803f 0x1ce40688110fee) (w 0x22e3fb81dd0fc9 0x1d1412b408d901a 0x1dc401d88111406 0x20243ba864d09d6))) (q (q (w 0xccc646859306ae 0x7c07480ed0032 0x1b6a00cc0050006 0x18e40da856f14a6) (w 0x121c19983df05b6 0xbe413388fb0b2a 0x640398c8d0242 0xc00f80e901da)) (q (w 0x10402680050082 0xd5c42883fe8033 0x32340908d6918c6 0x3cb471086f4803f) (w 0xccc1e78f770782 0x152443084a90b36 0x7c046404d8742 0xf7c16e401f809a)))) (q (q (q (w 0xeec32f404d8d92 0x1c343ab83610946 0x1340768b1d0f92 0x78c0f08595090e) (w 0x3234090885105f2 0x205c43787e4809b 0x7c026880d0fee 0x10400280030032)) (q (w 0x663e48f248007 0x1d3421f86490945 0x18ec31c8f170ade 0x17c43c5401f867e) (w 0xcfc47088170fca 0x7c406843902a2 0x1362a48676803f 0x48442883330449))) (q (q (w 0x2eda00fc01f191a 0x1a0c208880f0386 0x38443c582430c8a 0x994547896b117e) (w 0x204c3f288090ab6 0xf5c6d6801f1022 0x10e419f863b0c72 0x1bd43ab8a6e80e7)) (q (w 0x10e4039822b0d92 0x18ec31c83d71b26 0x94c4094073867e 0x1cc4068811102e) (w 0x140208003003e 0xe8421f840e80e7 0x204a053c439067e 0x203405ec8170cd6)))))) (q (q (q (q (q (w 0x10400f8073014e 0x1f7a00fc0050006 0x187c13c89751662 0x2024265847518de) (w 0x7c070880b1022 0x109c32e407381da 0x378c27c84550cfa 0x202c40484cb08ea)) (q (w 0xd9c00286330c96 0x1cc29180e10006 0x7c014801f01da 0xc4b08041101a) (w 0x26f43f24003800a 0x261a00fc80b0046 0x2044192886104ea 0x10545ff861f0c46))) (q (q (w 0xc246de84f7001a 0x325c40786131c2e 0x1fdc009881313ee 0x11144058475003e) (w 0xd12009c0050006 0x8246ef401f8b8e 0x168425e40218042 0x194c32887550916)) (q (w 0x3762020cf2b0de6 0x168c580864f079e 0x2342aa80410506 0x24ea020cda90d92) (w 0x1b2474585210042 0x3b4601804101da 0xc27180131012 0x2a8c48e4013800a)))) (q (q (q (w 0x193c1e78b3b09d2 0x168c794806d00d2 0x1b2406d8f2b0cae 0x142a020c5551b52) (w 0xccc2aa89a50aa2 0x23679580da80e7 0x7e29e807d003d 0x318c290802105bd)) (q (w 0x28dc3bd40219d12 0x3cac6f08ceb1f46 0x1adc3228e870bf2 0x1b241b8407d8356) (w 0x322053c0ed093a 0x194c019887701c2 0xae425684db09aa 0x1f440785171022))) (q (q (w 0xada019c7e51026 0x37ec24b8cdd0076 0xccc2aa808d0bce 0x3141bf407d8a4e) (w 0x38c03e85611322 0x1cc020867b101e 0x25ac01985c90aaa 0x192c31987e5028e)) (q (w 0x203412487f71016 0x318c00f80208067 0x1554053401f8a42 0xcc07388090aa6) (w 0x4c405880d003e 0x177a009c003000a 0x2184220869100da 0x155406486f30dde))))) (q (q (q (q (w 0xccc71589611b52 0x1bc1e78adc8043 0x15842d18f290976 0x25841e3802113de) (w 0x8619985551b52 0x134532815308e5 0x2ada019c555067e 0x121c32f40418976)) (q (w 0x10421c84e30bce 0xc44b0808a809b 0x8d41eb808280e7 0xcfc31d8b7f1b26) (w 0x7741928eb880fb 0x204c039807d0fee 0x14001801309c6 0x138c018802080e7))) (q (q (w 0x144416c8f3c8043 0x3694366891d0c72 0xccc2aa868f0dde 0xcc07180e90082) (w 0x168c03480188063 0x1341e380310ac2 0xcc02083330aaa 0x216c6e9401989c6)) (q (w 0x646468abd0242 0x1cc01080e901c6 0x6600280030026 0x1dc09e8a5b1fb9) (w 0x863858ca9096a 0xcac3c58a2906fd 0xccc0468c130cf6 0x32401085c90aaa)))) (q (q (q (w 0x11c00f86530fee 0x64406870b096a 0x14319864b0026 0xf4c38e40138006) (w 0x26a41a284d901d2 0x6ac2a885690eb2 0xa200cc555134a 0x4c05e401f8026)) (q (w 0x50c30482ba8043 0x85c0e983010606 0x25ac30e896102a6 0x8c53283290fca) (w 0x18cc1b3833f052e 0x54400c880f0b92 0x155400988170872 0x14001801f0042))) (q (q (w 0x16644f985da8047 0x2fa42f484151a96 0x13444a180230fee 0xc01085550b92) (w 0x3302010c013102e 0x306a011ceff0c5a 0xcfc03240318022 0xdf401183248067)) (q (w 0x204c01987f70cde 0xc0028817101a 0x8e009801f0042 0x31c06085cf0c79) (w 0xb6c0d482dd029a 0x21e42aa873b0a66 0x85a019c2db0352 0x46c48e8a1d1d06))))))) (q (q (q (q (q (q (w 0x11e715855502ae 0x15542a38f7b0425 0x16f41f38664809b 0x3846238ac50792) (w 0x1964a1861905ba 0x54c06085e70065 0x204416e80e3029a 0x14cc16d81a900ca)) (q (w 0xce2228019101e 0x1994685840d0019 0x16242de84df0922 0x25ac30e89430a02) (w 0x405c0a18f0680cb 0xe421f83c3001a 0xb7c031820f0346 0x3a244b58943008e))) (q (q (w 0x287467b804c808f 0x3a2402380e305b2 0x1f9403288110ac6 0x1e2c019833b07be) (w 0x14cc0be880f0336 0x205c40684810032 0x8c2e4855510f2 0x116c0108031088a)) (q (w 0x140018013003e 0x10e45e440038f4a 0x33ec51a8ea4800b 0xe4c61d4013930e) (w 0x7e1398bde8033 0x7aa010cbd50005 0x8e0b5812f0272 0x19e427e40319d8e)))) (q (q (q (w 0x2044010880a8067 0x1fc46b4021901a 0x11e001831702d6 0x13600181f50635) (w 0x7a032c1350005 0xa00fc427099a 0x41c50d40318062 0x2034001807388f6)) (q (w 0x1f60fa900280ef 0x8421c80771011 0xc6d9881680ef 0x236083800280ff) (w 0x7e336801f0bd5 0x21c4053ccb70005 0x11c400140bd977a 0x1ae2061c7e50183))) (q (q (w 0x52c0d740c5a04a 0x2054063c0770006 0x30c22285230012 0xe0c16e40c98052) (w 0x37e001814b05b6 0xc3c781071ddd 0x38c23b8c7681c7 0xdd432a819f095a)) (q (w 0xa2412e825f04d6 0x236c7fd80df066e 0xc17b81170d2e 0xd4c222852300ee) (w 0x32460780c90186 0x326061852300ee 0x202c071c4770061 0x3a606486670006))))) (q (q (q (q (w 0x3a4076c0091029 0x1ad43718c8281e7 0x37e09280de81ff 0x74001814b122d) (w 0x179a088c2dd05b6 0x4446c48361093e 0x37c17b82f904ce 0xb7400e80ff0e1e)) (q (w 0x1dc001814b05b6 0x3fe06487f6803b 0x2c3c03c8171009d 0x198412e810702ca) (w 0x305c08b8125014e 0x3a400e833b0686 0x3cc29184450192 0x7600180ff1d8e))) (q (q (w 0x222c4b690030fc5 0xc0a580c9003a 0x1fc42a87f4814f 0x6ec3f2407f8006) (w 0xa141be82a50cf6 0xc291807709c6 0x32400e888b00fe 0x29c00480030296)) (q (w 0x4dc026883080ff 0x7403f862f0cce 0x19ea00ec0c90006 0x1361bd837d057e) (w 0x1fe763864b09c6 0x1fc03b40a78006 0x743fb80030012 0x1e203fc5230192)))) (q (q (q (w 0x8ba03cc0030e8a 0xc763807903ee 0x1e607f82bf0ab6 0xa074c4770701) (w 0x138c03c867b1f16 0x74325852300ee 0x108a00ec0ff0c66 0x614001887102e2)) (q (w 0x7403f882f0892 0x3fc00181071d8e 0x1e407f800301c6 0x222c03e87e8803b) (w 0x32403f801d0296 0x52c44580e90006 0x7600180c9003a 0x1dc00e80811af2))) (q (q (w 0x31c400401d8a46 0x28c6d74077803a 0x12cc25786f50e5e 0x374088834d1d7a) (w 0x2dc46d58d83067e 0x1dc3fb80030296 0x1de0048815088a 0x19b440989a50189)) (q (w 0x52c27b84f9082a 0x258419f847b088a 0x1e661f84d10006 0x1e47fb866d09f1) (w 0x743fb881709a2 0x2440a800308f6 0x204203bc077101a 0x5cc0274079803a)))))) (q (q (q (q (q (w 0xa9415881650482 0x305c1bd8b0f022e 0x3522027cec706ce 0x4ac027807d8882) (w 0x41c76384450296 0x205c42a8ff719c2 0x13e03c801d0006 0x44416d84e52049)) (q (w 0x204c0278c8f0686 0xc40b88551fee 0x2440a8445003a 0x11ec05e404f80ee) (w 0x3b1c0278079901a 0x30c014800300ee 0x1fdc60787e4809f 0xf5c4664077809e))) (q (q (w 0xcfc31c863b0ca6 0x1f943fb844506a6 0x2440a804f00ee 0x13c053807880ef) (w 0xc03b8ec70012 0x13e6bc880b0182 0x1de3f78a1f1001 0xc23b808d1435)) (q (w 0x13a03fc04f00f3 0x1e12053c07f0102 0x11e465288210ce6 0x2f6205ec0031036) (w 0x1b040938a571566 0x9a47fd8815017a 0x1fc001814b06a6 0x13c22d80a70042)))) (q (q (q (w 0x11e409a83aa8043 0x8405ec7eb00ff 0x13c053801d0006 0x8403f87fc8043) (w 0x13c053801d0006 0x86027845b0052 0xc0a585870179 0x1fdc027845b003a)) (q (w 0x59a03fc021014e 0x11e407081350996 0x1fc333866912c2 0x116c00180a70042) (w 0x306440a4021809e 0x13c001808100ff 0x3fdc62b880c817b 0x8400e8ff1102a))) (q (q (w 0x149432840bd817a 0x7446d807706a6 0x1fdc3f280bd0042 0x76027805f102e) (w 0x3b1c02780e90101 0x13a010c003003a 0x11e440640318062 0x8402780030062)) (q (w 0x221c023401d803a 0x116c0538003003a 0x35443c6401d809e 0xa010c7e70ff2) (w 0x36ec3fc40318f86 0x7432080710fce 0x8147798002808f 0x13e023801d00ca))))) (q (q (q (q (w 0x4d400180cf01f5 0x13c00e82050006 0x8409a8f9a809f 0x814001804f00e2) (w 0x4d476d404f803a 0xb741c480e10f36 0x13c333862b175a 0x7402f845b0006)) (q (w 0x3a2c21e80d2809f 0xd4c71180b91036 0xc3f586690ffa 0x39ca032c01d08b6) (w 0x34f406a800d0766 0x74c7118ed90d26 0x14841a98135176a 0x1f9c3fc802111b6))) (q (q (w 0x11dc038854b008e 0x52c1028065009e 0x17c22d801d0006 0x5dc02a8c108043) (w 0x11e00186230276 0x31544b584d70019 0x4ec5fb80471786 0x39c01086230006)) (q (w 0x11dc0734021901a 0x221c0108003008f 0x8622d80030042 0x11e400e8205198d) (w 0x19f2027c0030042 0x13e427b83c9085a 0x233c23c805f12fe 0x223a02ac4cb0006)))) (q (q (q (w 0xc010804f0c46 0x363c3238054809f 0xecc610865d0792 0x4e446784cb04b6) (w 0x3dc081800d073e 0xc0108479009e 0x1f941d9809e8043 0x150422d89c30052)) (q (w 0x331c001404f803a 0x237202ac01d040a 0x13c0018031004e 0x74102802100aa) (w 0x339410588da804f 0x11dc01487e51012 0x116c001814b004e 0xa8a013c01d0042))) (q (q (w 0x18344db8c8b043e 0x27dc0018927102a 0x15043b2850105c6 0xc600e88091386) (w 0x3bc018888f1019 0x1d941d18c550792 0x7401089f71386 0xc013813b0c46)) (q (w 0x205453983c8809f 0x1d941d189270062 0x221c40489f71386 0xc013804f08ee) (w 0x1fdc00e802108b6 0x166c009801c8043 0x8444c88148027 0x190c1d58838804f)))))))) (q (q (q (q (q (w 0x44a018c003026a 0x9c0188003026a 0x190c41c40278042 0x44c001847708f2) (w 0x840018135004e 0x18dc1e58b82804f 0x136c26a80a30792 0x37841ab846d0dea)) (q (w 0x148443c8d9f19e6 0xc60018135003a 0x3bb4419404f9022 0x11b426584db09aa) (w 0xc09a801d19e6 0x196441a4055809e 0x1724010804f00aa 0x1960188640809f))) (q (q (w 0x193c40d83cb0d61 0x1bd425684cb1682 0x367c679835708da 0x4d400e852110f2) (w 0x43441a40718006 0xc027806500e2 0x221a027c5c90042 0x13c23b806581ce)) (q (w 0x9e013845b0006 0x405c3098bcf08ad 0x132c26d84d50c56 0x17c22d814b08da) (w 0x11dc315404f8006 0x45c1b5804f08f2 0x13e4248cfb19e6 0x17c22d8003004e)))) (q (q (q (w 0xe442284027803a 0x135441b83c90abe 0x11b430687b909b6 0x33cc009883f1096) (w 0x840018135003a 0x20d460c864080ef 0xc03b88470f72 0x1c2013c0270042)) (q (w 0x2044009803100aa 0x116c0324013804e 0x13c009800308ee 0x7402f845b0006) (w 0xeb456640138fca 0x2fdc26b8720804f 0x33c30f813518aa 0x39c00184770026))) (q (q (w 0xc0098bd5101a 0xb4c02384c88027 0xc09d8315111a 0x223c40680130042) (w 0x4e00180130c46 0xdc23b83c50661 0xe8c28086750afe 0xf2c0548a5a8063)) (q (w 0x18dc09a85931706 0x203424e857918c6 0xe8c2a98555021a 0x270c3b28031102a) (w 0xc010854113ee 0x1e4404845b0052 0x1f92018c01d0026 0x27dc4e1803111ee))))) (q (q (q (q (w 0x7400180210026 0x111407c88148027 0x21c2018c0130043 0xde0b4816d1a06) (w 0x3546eb80390019 0x20a40d188c90122 0xe243af82db0f1e 0x1fec083833f12c2)) (q (w 0x111400980030296 0x36201cc01d10f2 0x52c4b08c3f0352 0x1fdc00e8abd0006) (w 0xc400e82050072 0x1ba40414039888a 0x18e452d834f092e 0x326c65484b50c76))) (q (q (w 0x11e19f801d0e16 0xda01cc0390fc9 0x814046800308f6 0xde01c880d003a) (w 0xc0a5869f1b51 0x13e009880a8073 0x15660b8b5d0111 0x10fc23083f30a85)) (q (w 0xff448e828d05e6 0x12d401c84410dde 0x2af443c85211936 0x41c2254065803a) (w 0x13c03288170006 0x27ca038c813088a 0x384738881700aa 0x305c522812307fa)))) (q (q (q (w 0x1c42e48879068a 0xd9c0278065003a 0xc0a5807d088a 0x1114027801d157a) (w 0x107c689853a80ab 0x3f1c0ea8b19042e 0x2af4001814b0506 0x13c0388055003a)) (q (w 0xc019881280ab 0x4c2019c055101a 0x744a4880f0c26 0x1540198003101a) (w 0xce3f28031006e 0xcc01bca93009d 0x1564ba85848067 0x1e2a032c61308a9))) (q (q (w 0x2034018833f0712 0x25947364071803a 0x10ac0fd84070816 0x16c46558d971cfe) (w 0x4cc5ae873880ef 0x11c0018107102e 0x13c40680710066 0x184c00181310062)) (w 0xc400e8c91101e 0x63 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1245237),(2,83571205922840),(3,131949851967574),(4,16980287575),(5,127008962437172),(7,1085491219683508288),(8,2089172),(9,1761333),(10,309518863434025932041151168556),(11,227504470936384110036926869848439179156593069816594437),(12,1013428126007877785),(14,434216),(15,9408924972660920459489),(16,14363041916),(17,972895729361297448),(19,1040450275608486041),(20,1032278),(22,1261701),(23,100609676443681),(24,117104968212533),(25,12214665269),(26,73753035317191154599231637),(27,1736757),(28,4686035990859095662645),(31,1736830),(32,69826572378191),(33,8412152194057900466201),(34,16979329088),(36,2072663),(37,132506251165736),(38,9372081019708805414952),(39,704565),(42,13825638545),(43,140752589668433),(44,38387527104672706611970064),(45,125354057506916),(46,1107994922022486151),(47,2089175),(50,125908578640020),(51,1002760751408522934170427637764),(57,15101239449),(59,77077913371533560258158737),(61,631422265859748855400482512948),(63,118211795427452),(66,83572548509737),(67,626470506071704373948964765828),(69,123702574841910),(71,37782510923156366763040785),(75,309519165554800368506267500569),(76,936844939492393000),(77,127006546518056),(78,12953264180),(80,609135718375328839939080224914),(82,314474553005990655443782287404),(86,1761406),(88,77077876478042664597053632),(89,117661972430864),(90,2007227),(91,118211393020049),(93,1967616586453945731687391428812817),(95,5476443726140886613743508215889926),(101,72846267120461842346066065),(102,134152365056052),(104,132504104665128),(107,37783064370525570110726185),(109,314474553079782135336167489580),(111,3210111804183201357847),(114,1824004580007124998),(117,382828509992763397),(118,14295203927),(120,4295393304),(122,117107988676660),(124,16980295764),(126,1204276),(128,117107988783156),(130,10268876852),(132,84122639835188),(133,76472417268391889783390249),(135,10000310324),(138,117107988668468),(152,134155519828121),(164,968374534258720808),(168,14228111444),(174,4888650045273899197649841059971124),(175,70126220951342273124573337),(186,626472017007635983251549601888),(189,14698602683),(192,117659959001142),(193,16980476083),(195,139104395993303),(198,80274080735272),(202,2576175533993502944759949472137248),(214,468429892288323589),(220,15369674885),(222,9335097462319832473640),(223,90718635196456),(224,125905154768936),(226,95118829854772),(227,125905692565556),(228,21104030011613884070186603238708805664),(229,125905155432500),(231,1026915284114505769),(242,127005875388551),(247,96218475716648),(249,100616522227752),(250,127005875298344),(256,819750800901324841),(257,1139543212447015076),(259,8707903660213207859240),(262,247720521641435143),(264,1031446924644491461),(269,2535581005736155725341618063220753),(275,6789194543930004275240),(276,8560118009300832780328),(278,6789090952341408071825),(280,8560118009300698333224),(286,828762946817548328),(287,14905261975772955222054),(295,8389361709),(300,1753173),(305,132503634845841),(317,72846230033291969760231464),(328,9298167925025503092800),(332,788209658779205672),(337,108312969494662),(338,106114751782952),(340,8523427202929665671208),(341,9298239993615932465245),(343,139103321989175),(345,9372081013107238641757),(347,125908376764550),(350,106114751537192),(351,132504104607784),(354,959364588171739188),(356,2292184663457153268178512712753196),(357,12282388532),(358,12550823988),(359,12013690932),(362,127008492937351),(370,101166076821556),(371,1098979476094877748),(372,1098979476094746676),(373,9002839868169239298100),(374,1098976176620339252),(375,9076897086833690107956),(382,68726389776461),(384,101167352037526),(388,1031448024693006549),(391,101717106917416),(392,101717107744820),(396,106115287646248),(398,101715093651496),(399,14295408692),(401,314474553079813658336079331372),(403,864792845495762985),(407,508967238012215341),(410,15235244186),(421,572025876515348512),(429,314474552489441285133971202102),(434,139104396025920),(444,1013428125940678801),(452,436884902009708561),(453,123627312153226566145671193),(455,609134207365628273689512525956),(458,1153061707843379404),(465,1085494519158989007),(471,38387158345440414719606809),(480,224306412503116),(486,27808430162463454560198676),(487,563012083211108429),(492,69825498570784),(506,314474553042879639991171342361),(516,1031422182813761588),(526,1144037465017344150),(535,12952436760),(536,574474002144067358127267684393),(538,8523427155094131867688),(545,1751949738842423314),(550,134698496589876),(558,118210453495860),(559,117111142948916),(561,2721002650422062042545067707386490254522589209),(562,14228693133),(565,37783101218966725468692505),(567,69822218280196380820168744),(574,101166076706868),(575,117108995416116),(578,68725852823612),(597,2810226050486519311394213959276384946062688296),(634,4612100384781706362926),(639,14497259572),(641,9224480056518964445362),(647,468429891147636781),(648,391835709717291015),(655,8707894651364685938852),(659,69826572460111),(662,10268180532),(684,128108608659496),(686,132506789388328),(694,572019281996062765),(698,68726456885293),(706,119860593066129),(711,574460400068223070638363279400),(712,604184865318366872688959594548),(719,2535581006038756214211439914983448),(733,125904349462568),(735,125906430509108),(738,106115154255984),(744,1787959290313760772),(745,309519165554809381203818651673),(754,72846340952475784269037701),(758,31435281291173554540453893),(762,1040453574142869636),(763,609139345632466079587206856744),(765,1098979476094631988),(773,4381379328774874665698753148952614),(776,16980549684),(778,16443547700),(779,16443416628),(781,126452293746774),(791,100064014549046),(792,8892371100950437994536),(817,33854018585813373099032620),(821,17114734817),(827,38388006967746843095261249),(837,8523227183),(838,4949361075591410827854677457403945),(839,213858904293420),(842,224851335888900),(848,37480832969669508069965873),(850,69825297080375),(853,1085494518219399313),(854,3318031),(855,3350799),(869,122060220276871),(873,3350817),(876,3252517),(881,3252519),(884,38388006967750691788636218),(887,217707194990636),(889,222105241501740),(896,14295793716),(901,69825498636335),(909,954871431287283797),(918,220458121805900),(920,217709342736460),(927,140753663172753),(928,3318097),(931,1837518131762462738),(941,3542202753600629358668),(946,15301681193),(948,131957301346429),(951,76473007717344430653481012),(958,5152358509531216967696757092155416),(961,14295376006),(975,140752589611161),(990,8560320698773867495464),(991,4685981937217938071569),(992,38388006963242141405921340),(995,562985690569449504),(997,864760953953771575),(998,571992889958408224),(999,1130522268155822230),(1003,17593863946245),(1006,463918594066161671),(1008,314474552415622775944287592494),(1068,9335151511563346378944),(1070,1071984270166614182),(1071,391843406298685460),(1072,69826572509246),(1080,10268893316),(1082,833201118925619224),(1083,1031444175731146900),(1084,68723033874473),(1089,119307280056404),(1091,119307280056406),(1092,9408708772935536656529),(1096,69825297129527),(1099,2576143349063675643335792394616876),(1102,117108257234996),(1103,84122639433780),(1104,140754468872421),(1106,3320765255823988736044),(1107,139100570148916),(1108,117110337593396),(1109,140754468945972),(1110,70126146885084519554785332),(1113,463926289104052231),(1115,1080989265095893016),(1116,571992890495336480),(1118,82473305399348),(1120,37782326469233576784699438),(1121,123709488275508),(1122,1098979476430290996),(1123,1098995419348934708),(1127,123709488152729),(1128,116560447070262),(1129,508963937866719277),(1130,1139511873076510772),(1133,69823350890534),(1141,33854018585810625662386222),(1142,117661972742198),(1143,117661972824128),(1153,1139511873076502580),(1157,125906362728488),(1160,4685909891719534927897),(1161,68727060570157),(1162,4686036006802416959543),(1165,15905824860),(1166,218254266122244),(1167,140750441799847),(1170,436871705521209361),(1172,3320792278522472734724),(1174,8389238853),(1176,314470925970277394523854905376),(1177,1098979476430422068),(1178,127005875183668),(1179,12953518129),(1185,2089179),(1186,1062946280693858449),(1192,13826097307),(1193,127008090284167),(1194,118211392749713),(1195,139102516609076),(1196,1040457422299242536),(1199,1108004270018576479),(1201,4686035998007196393489),(1204,1842040971433844782),(1205,14295687315),(1210,1794196),(1214,117110941868084),(1215,1013428677844263111),(1219,69826572509278),(1220,1148513572424392756),(1224,79167588868105),(1229,38387490413869084560539692),(1231,9445746394417134690503),(1233,140753663172756),(1234,68727060865084),(1236,4612194982366663966756),(1237,14429642884),(1239,101166076862516),(1246,123709488275639),(1249,15435898921),(1251,8855473099851636269140),(1252,1108003718115303476),(1255,124806919127092),(1261,27808430148951558582378502),(1263,959364588171853876),(1264,68723839320109),(1267,38388006891179600975142974),(1273,131951059410985),(1274,38387232159452052626817068),(1275,16106987561),(1282,1080989269122424916),(1284,4169432557562009690129),(1286,4612122914325856264217),(1287,1098979476094623796),(1291,382848854380298244),(1293,14497259668),(1298,1108003718182658226),(1299,4575067281746565644332),(1300,106115355779217),(1302,1085494519158644788),(1304,4685981958661636284457),(1305,2292184663456304618860934349520912),(1307,69825498669118),(1308,1837530776884428881),(1309,508960089911697440),(1312,69826370822199),(1313,16980074548),(1315,68726725288027),(1317,69825498570814),(1324,1153060603834826804),(1325,68725987065933),(1328,1085487370991141009),(1330,508942496047636512),(1334,33853944789827131569438764),(1337,16980336855),(1338,14429610036),(1339,6494006100305684603015),(1341,33854018585804027250196524),(1344,1040449723772100648),(1346,563003286044188704),(1347,279253415681531925),(1352,15089819488501457166344),(1353,1736791),(1354,572010485097603104),(1359,34088551653395),(1362,1819489987478298665),(1369,222656808927236),(1372,1108007568621101079),(1377,1013427027100229785),(1379,106115154444340),(1386,2361457992901419450412),(1387,139104395731120),(1392,4685756755037546512428),(1397,292764215503224854),(1398,4575283472122811891761),(1403,106115288719412),(1404,4132476041012858945552),(1405,486445941138726917),(1407,1139544861982441644),(1408,572019282062991408),(1409,9408924972111030304961),(1410,3099287203109908037636),(1417,382828510462550021),(1419,9298113876332685008950),(1423,1153060609002873019),(1424,563007134804648013),(1426,68725651284027),(1427,68726255427661),(1434,1148557009576927457),(1436,1824027674583752780),(1437,1783495277937418316),(1439,7969682573058819375249),(1441,468429892825489444),(1443,2515249074903823188992562502352900),(1446,118209782366374),(1447,132504104681649),(1448,1130504672546816052),(1454,13758529681),(1456,117110337847348),(1457,792713258406567976),(1458,8412548518521824772136),(1463,4169428067157797052452),(1465,1139543212245393585),(1467,57181517520975),(1470,454914145603756037),(1479,9076834030941080043657),(1483,139104395731128),(1485,1135024761089998908),(1486,508960090381033489),(1489,508963939410173999),(1490,117110337732660),(1491,9408924959461008801844),(1492,139105000005805),(1496,68725986992188),(1500,12282159236),(1507,10000318516),(1512,9076870068535266394247),(1513,436884899660742676),(1514,127008694263961),(1518,123708951093398),(1521,1153061707843379407),(1522,1148513572759175208),(1525,15302565940),(1527,55616233081580814924283944),(1528,139105000063189),(1530,9335178535359664046286),(1532,4685909894469454929945),(1533,69825901109295),(1540,9335137996365948010660),(1543,572010484829003831),(1551,122059683446919),(1553,9076811514592278274198),(1554,562985691509088288),(1555,436871705521192977),(1558,138554573168781),(1565,1013428127484280985),(1568,1085480221950484616),(1569,563003285440143392),(1576,118211795427380),(1577,508960088569397265),(1578,1108005919353659542),(1579,139104396026081),(1581,140754468642868),(1582,140204713058533),(1587,8449437548705657290792),(1589,30829748465705265861550086),(1591,1040453574210543748),(1594,1148550408010080308),(1597,1040432681274720422),(1599,4169432557562143907857),(1612,4649007395824112115788),(1615,122060220711095),(1618,572019281995767863),(1619,12483657775),(1620,69826371133527),(1622,25691813736845591783325700),(1624,534848132125929757002572013609),(1625,139652339761278),(1630,106115355779112),(1631,2535581003922877761965156278419502),(1637,9445872508951534665768),(1639,1139534415213011092),(1644,60480052568102),(1647,1837521980522930254),(1648,468430991934283783),(1651,83572547723273),(1655,1153060608935755924),(1656,118206493655092),(1659,3837386660635610390535),(1660,968375087236694163),(1661,56628540153878),(1662,140754468692020),(1666,33539064520742),(1667,138001058816150),(1668,391843405828882440),(1669,14295408774),(1673,47832447107091),(1674,27203708975708465048772612),(1675,1918569482702643314692),(1676,722988418703555085364703068164),(1678,47832447107097),(1680,16107995241),(1687,1153054010859307213),(1689,831929559901816493596499083329),(1691,2515298598550983041090666382344268),(1692,1801492083522568210),(1693,68725651284013),(1699,38386900045993434027507756),(1701,123709689569425),(1702,626470506440724837014913581108),(1704,4685909879623900274705),(1706,9999646744),(1714,14905261978522136944672),(1718,1459212463857246217),(1722,8707894651364148551732),(1724,1753300),(1728,572019282331631695),(1731,8523395679932774555780),(1733,13503521126143398363185),(1739,1148550411634647206),(1740,252566971723193293342576549927),(1747,33539064520726),(1750,572004985794387993),(1757,572013781887410217),(1759,37782252628212986168188974),(1760,436884902143983641),(1762,68726725238869),(1764,135802035404852),(1772,432397796801888332),(1776,69825901371471),(1777,123709488275664),(1779,382819713698390024),(1783,74357498236005664011919492),(1785,508942496182009897),(1786,4686036006805437251688),(1787,1040432131183100036),(1792,563012080190865453),(1795,391843405828792327),(1796,126458065109079),(1800,1819524072808636460),(1815,468412297619251205),(1824,9003020031948831785108),(1828,69826370871351),(1830,126458200227942),(1834,68726255263789),(1835,309519165702374333741468598316),(1836,1148539960636350516),(1838,139100503089204),(1842,68726725025851),(1848,468400752277233669),(1868,2576175538829759720132764454305838),(1871,752176461297090601),(1877,9003096605238333579460),(1880,4169450606598088564777),(1881,15089684372816524361732),(1882,4686036006805437218917),(1886,1819489987813892140),(1893,257516917532217056534332588038),(1894,508929300297293832),(1896,4685981960860659916841),(1906,562985691710447648),(1911,11678154897),(1915,138544975421525),(1920,7895855035226115022873),(1922,508942495712141344),(1927,1842018978516606982),(1935,1157557610485874752),(1937,572019282331631663),(1945,9445818456959444795598),(1949,4685905389770248912958),(1958,1148555360443424943),(1961,11207630870),(1962,37782363340203724858834988),(1993,1112490274037334068),(1999,1085481871150817416),(2002,139104597410011),(2004,436900846203306001),(2011,21103705443539299784353635982117109780),(2012,117110270533684),(2013,3837138962656105013255),(2021,21103766337807413642610294070893183017),(2025,1157564208629399648),(2033,9731874868),(2040,15436906601),(2043,16108011625),(2044,158475065629483205501621837831),(2049,101167352037529),(2051,463918594066292761),(2059,1031444175731146949),(2073,727940178934492593807220351012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc01985c50fed 0x4cc44440478062 0x400c74f816480e3 0x1fdc4f983150266) (w 0xc083801d0066 0x19ea03cc0310b92 0x1fdc18a837d00e2 0xc02780090066)) (q (w 0xc402380790b92 0xc56187f6808f 0xc601880470066 0xda019c01301f1) (w 0x111401940318062 0x29ec1f584308067 0x15043f288790072 0x270c222854d0aaa))) (q (q (w 0x13c083870b1952 0x740188033102a 0x107429a40378006 0x166401b86210266) (w 0x1504009864b1952 0x270c280804f09c6 0xde018801d0006 0x1dc3f280df05f1)) (q (w 0x74c19f83890f16 0x205c5818d970fee 0x4c4fb89c3006e 0xcc40a804f088a) (w 0xc43b2801d0062 0x41c0324033803a 0xc01984451106 0x35e400e80310eca)))) (q (q (q (w 0x1fc01040038026 0x763408c5a8027 0x21da018c00305dd 0x51c00580b70196) (w 0x21841d740338006 0xc645d2403786a6 0x37ba023c1c10073 0x1ef41f184ab1152)) (q (w 0x14042ac820712b2 0xc640e086150c3e 0x2d741ca404f8006 0x30243028bf080cb) (w 0x1c60e0857f0aba 0x17c3be40778006 0x1e600180090f52 0x1e9203ec31912ad))) (q (q (w 0x3d4633407f8026 0x2052040c30f0292 0x72038c00300e2 0x20e001836700be) (w 0x187c044cca51021 0x11d4080830902ea 0xa404184e3199e 0x20e00188130012)) (q (w 0x1c4041807d0fed 0x72038c003102a 0x76001836709c6 0x1faa040c0030101) (w 0xc02f801d1186 0x7403e87e2803b 0x205403880770102 0x2054004880b0006))))) (q (q (q (q (w 0xbc41b3810a803b 0x28202fc3650006 0xc7c38089df0c06 0x1c6001847f14e6) (w 0x1de1cb82110be9 0xadc02a814512a9 0x1e2c001831f14ea 0x204c03881a31412)) (q (w 0x4c03f805f13ee 0x33c2009c01d102a 0xe5c1088c9f00ba 0x1c0400182cb0c46) (w 0x8400987e50006 0x760018c508027 0x202a010c0030b75 0xc45e405d803a))) (q (q (w 0x1c60ea88da80bf 0x1f2c039c0731019 0x307a02ec7a500ba 0x21dc108800d08ce) (w 0x1c040dc80a11436 0xc18f897514ea 0x1fe001842e80fb 0xc33c831f1345)) (q (w 0x17603f805c8103 0x250c7a6901708bd 0x2d447c9881717ca 0xc44e831d0382) (w 0x3104530408380ba 0x17c0068075174e 0x227463a807b10e2 0x1e2a02fc0031286)))) (q (q (q (w 0x2743fb805f011e 0x2c202fc0030026 0x1e2c408805509be 0x17c409808f0b3e) (w 0x27444e88170fee 0x174041802909c6 0x1e9403980030026 0x26240c6809880bb)) (q (w 0xc268831f1cb2 0x19c418f806480bf 0x3b9402c40658006 0x37040ce89e112c6) (w 0xc023405986a6 0x11c02c87f6808f 0x203431888111bc2 0x204c009880b0052))) (q (q (w 0x37d42938e9880b3 0x261c1ab8359101a 0x1ce00988610b36 0x20441d7804f0fed) (w 0x202c0098633101a 0x13e02c85c900e6 0x14043de847f00ed 0x15042a4880b1022)) (q (w 0xc02c81c1009e 0x7246e0404f8052 0xd4c0ce89e11496 0x1ce18c837c80b3) (w 0x17201cc0030071 0x3d4c114404f809e 0x4840e0855d057e 0x2c1203bc0030632)))))) (q (q (q (q (q (w 0x1f5c703807b8882 0x4840ce8bd302b2 0x11c22287f70006 0x11e406805d009e) (w 0xc027c8c31015 0xc02780468107 0x36b43358816811b 0x204c03b87f7011f)) (q (w 0x1de023805d011a 0x17e4a18d4b00bd 0x1f5c42f87dd00f5 0x86c00181210332) (w 0x205c222805f0f16 0x17e04180131b5a 0x1dc02f80390fed 0xc0e0805d008e))) (q (q (w 0x11e6dd88108073 0x225c448405f8052 0xa403bc7cd0696 0x4c02f85230f8e) (w 0x20342198de280bf 0x6740cc880b0f16 0x20b446188368107 0xc02f819d0106)) (q (w 0xa5c45c802880bf 0x224014405f80be 0xc027880c8107 0xe402f819d009f) (w 0x110448e405f80ba 0x14443e386ef0113 0x4845758c250fae 0x23c406408d8026)))) (q (q (q (w 0x204a046c08d033a 0x17c009808d08d6 0x29b202fc03900ba 0x1f4405408d87a2) (w 0x104c2e0824080fb 0x2ac0b983b10126 0x1e0c0c484cf0852 0xc18f8055030a)) (q (w 0xfd4040880c811f 0x401c00988130fee 0x347452d8d988103 0x3422048c911096a) (w 0x26440ec85ed00f6 0x20340478d1d13e6 0x15542e484451022 0x10fc04080410122))) (q (q (w 0xe40018013200e 0x10602e807d00be 0x1fdc5818cfb1021 0x48422d8813102e) (w 0x1f401c805f0082 0xc7c720407b80ba 0x20622d814b0c2a 0xc271805d00fa)) (q (w 0x2460018eca811f 0x1b40d080890d9d 0x31fc048885f02ae 0x4840ed8ce11a26) (w 0x2f8c80b40898aaa 0x3b340d189750a3e 0x6243c58991185a 0x205c338831f00ca))))) (q (q (q (q (w 0x2044280880d0fee 0x4c31984450112 0x17c04780030b92 0x1ec020805d00fa) (w 0x231c3d240398072 0x10600186150fca 0x1e9402ec0031f71 0x10601c804080bf)) (q (w 0x319a01cc0390fc9 0x196001830f063e 0xcc6f089630f15 0x2044014804f0fee) (w 0x25f400580131016 0x2ce2019c003063e 0x261c4898e11079e 0x13c3fb88610b36))) (q (q (w 0x25f400580131022 0xcc40980290006 0x10404080138072 0x182019c00309c6) (w 0x2bc1da8055010a 0x5cc1208bdd03f2 0xc0a1831f030a 0x18544b580cd001a)) (q (w 0x102422d800b0296 0x2034001831f0596 0x10401c80650066 0x2c03289c30026) (w 0x13fa009c0030072 0x22b431b40338006 0x7044e78c088073 0x1e92020c0030aba)))) (q (q (q (w 0x26ba02ac003063a 0x15600180550382 0xaaa01cc0030071 0x18cc31d8b17122a) (w 0x19600189ae80c3 0x3f2a02ac0550f49 0x39245fd8d3b1bc2 0x202424e8029164a)) (q (w 0x204400985c9102a 0x574273891a80f7 0x39244f0859900ee 0x172400983531122) (w 0x3aaa03bc0030a46 0xacc38d807d9236 0x185403d8077104a 0x1f940018013102a))) (q (q (w 0x1664724407780aa 0x4c404407b9a9a 0x4140c182ec8103 0xc2bf86150006) (w 0x2d745308f9e810b 0x22600181051dde 0x2140e5800d00ea 0x36ec3ca8fa514ea)) (q (w 0xc6a8857f0c2a 0xa4001801300f6 0x4402a80770fca 0x16d457f40758026) (w 0x229c11640779a9a 0x1f203dc003020a 0x185440a871b093a 0x202a03ec0030026))))))) (q (q (q (q (q (q (w 0x15fc03b407580ea 0x36ec3d78a2d00fa 0x1e9c3d480110f6a 0x4c30a80750f42) (w 0x1ba203ac00300aa 0x127431b8651164a 0xce406d881280ef 0x20541a9806113c2)) (q (w 0x186014801313ee 0x2d74289815f0791 0x41430a885914b2 0x1f6001850119fa) (w 0x36ec3cb884500f6 0x18427180110d02 0x1d41b380131aa2 0x20a042c13500aa))) (q (q (w 0x2143c5807b00fa 0x1a040308d51026a 0x1d4009801109c6 0xa43d2805506ce) (w 0x1563f280131af2 0x1fea030c00301e1 0x1d600187a9013a 0x15403ec0030a59)) (q (w 0x139469b40558f4a 0x20e2cd8987096e 0x35e2042c5551461 0x24e22d808f8026) (w 0x2a4466f405580aa 0x9ec20a806309e6 0xf642cc81d30be6 0x19fc5138a411a0a)))) (q (q (q (w 0x9fc345824700b2 0xd4c45c83730406 0x6741b3801109c6 0x2042ae81c10b92) (w 0x80a04cc0030026 0x27e001855d0382 0x28345428c431931 0x20404c809f109e)) (q (w 0x2660ce80130022 0x286009809f162d 0x28401c809f0fe5 0x15400980990fce) (w 0x266001855d0382 0x10e40088dad1049 0xf646c540a191a2 0x2a9411f8a4103b6))) (q (q (w 0x28e3bb819d1172 0x28c01fc013007d 0x2041068b1300ce 0x28404c85c9033a) (w 0x285a053c0550026 0x60c2fd83d90076 0x185458b849b0afe 0xee00180130fce)) (q (w 0x1f343f98c431181 0x67427784b7152a 0x15fc0c182e88153 0x12dc1e680e10152) (w 0x2c4c01d84ef09e6 0xc9c05387e70c5e 0x6741b386150132 0x4c02a80a10296))))) (q (q (q (q (w 0x136c1c7403b8006 0x17fc2c5810f0792 0x29cc455885914b2 0xc009861514ea) (w 0x1ac2cd82a08133 0x247437f8a9103d2 0x2cec59c8cdf0dc6 0x1a945208d0507b2)) (q (w 0x91c24e849b144e 0x1bfc150406b8006 0x2ec78780e51472 0x13bc27984b7079a) (w 0x1a2c123811d00d6 0x2a5417b8373153e 0x1ae0ce83531172 0x4c0408011102e))) (q (q (w 0x22e414b80a28143 0x2dbc2d740a3833a 0xcbc469824b07e2 0x155414b8dc11d7a) (w 0x3594051884d1e0a 0x83458980670eee 0x4c00880810142 0x15401d87e5033a)) (q (w 0x14c001847c8077 0xc6415f82290462 0x14e00181c10aba 0x13bc27984b10119) (w 0xc64068406787b2 0x23604f8003100a 0x27e01d8081093a 0x157404f80390119)))) (q (q (q (w 0xc01d80810382 0x2d1c59d8fa8811b 0x8344928c270ba2 0xf6468a8154813f) (w 0x29dc0c840a19626 0x139c327859904fa 0x2bc3c482630142 0x26ac0068aff184e)) (q (w 0x283c53a81c701c2 0x1fec19382e705d2 0x60c45086290cea 0x126c77b857f0c8e) (w 0x10e40a58615092a 0x23402a803b0102 0x2a1c227408d8006 0x28dc5258a6d07aa))) (q (q (w 0x93c31b8ae100ce 0x172428288151762 0xc04680550102 0x23601d87f680cf) (w 0x19c0468b7315ad 0x56a01fc7e5007e 0x1f3c5fa406780da 0x5141d9848312aa)) (q (w 0x34009861514e6 0x1b600180fd1fc6 0x10d2046c0031485 0x173c4ed891d1c5e) (w 0x3fe439888010b96 0x2a7c51b88610ca2 0x15c42b7852715c2 0x2014401863b0c6e)))))) (q (q (q (q (q (w 0x4427188070522 0x1ca050c0030026 0x284271867b0006 0x4401d803f0102) (w 0x27a039c0550026 0x38bc48e409f9626 0x15bc2e7873113b6 0x292c7fc88130aaa)) (q (w 0x2b8454f8a370ca2 0x205431d8637049e 0xec01f80811dee 0x28e001807300aa) (w 0x18ec12781d515a9 0xcac0b9833508c6 0x1e6c1bf827f1452 0xacc5ce8555012e))) (q (q (w 0x1cc051884d109e 0x138c30a867b0142 0x44040803f0076 0x1ce001801300aa) (w 0x4c47786810131 0x2e3c780815a812f 0x120c031818d00a2 0x163c0f78559044e)) (q (w 0x704009814b09c6 0x9041528bc70006 0x181c16782cd1752 0xb941738dc901c2) (w 0x138c30a80970632 0x10e400980110296 0x27a028c0030382 0x18e24d84950336)))) (q (q (q (w 0x1b6408806d0f15 0x52c27180631016 0x126c2aa80830872 0x204c28284950c66) (w 0x138c042806c80c7 0x18c4098b9d0296 0x20401d803f00a2 0x20412c807300aa)) (q (w 0x1f9404084390052 0x18542c882e48077 0x10201fc0030026 0x332a020c003063a) (w 0xec02087ab0ce6 0xc0e240418006 0x15600182e680a3 0x2bda031c00305d5))) (q (q (w 0xc176406d8006 0x20e00182e480e7 0x42204bc003063d 0xc08a40998006) (w 0x28600181b2813f 0x185a051c0030c21 0xc30a40a78006 0x2ae00182ca8153)) (q (w 0x6da057c0030599 0xc0e540b18006 0x2e6001889e816f 0x24ca05dc00310e9) (w 0xc46240bd8006 0x30e00189028183 0x1132062c00314e9 0xc5f540c78006))))) (q (q (q (q (w 0x32e0018a268193 0x10a067c003158d 0xc5b040438006 0x34e0018b6481a3) (w 0x316a06ac003141d 0xc68b40d98006 0x37e0018e5c81bb 0x2f1a071c0031a31)) (q (w 0xc56a40e58006 0x3a600188d481cf 0x24d2077c0031185 0xc57040f18006) (w 0x3d600188a881e7 0x35d207bc0031aa9 0xc3b740f98006 0x2e001800a81f7))) (q (q (w 0x13d207fc00302b9 0xc38041018006 0x41e0018a2c8207 0x255a084c00312f9) (w 0xc22e410b8006 0x43e0018310821b 0x3f8a082c0030209 0xc7fc41118006)) (q (w 0x45600187bc8227 0x27208bc0030381 0xc18e409d8006 0x47e00183188237) (w 0x6fa091c0030589 0xc07e41258006 0xbe001802e81fb 0x2722093c003061d)))) (q (q (q (w 0xc48541298006 0x4b6001868c8257 0x522097c00313bd 0xc15441378006) (w 0x4ee00185be8273 0x33209ec0030bed 0xc2e940cd8006 0x1ec408d80648007)) (q (w 0x10640a81170082 0x3c7c3cf413f9b76 0x274405813f0ffa 0x1e9404084390076) (w 0xabc6dd8802827f 0xec020813f106e 0x1e7c41d4041902a 0x3f4c21c880b18ba))) (q (q (w 0x2cd43da413f8076 0xec054813f0f56 0x1c0208081102a 0x10604084390082) (w 0x12647aa8a6d1cc9 0x16944f080390942 0x1ed428286510b4e 0x45c1a980130022)) (q (w 0x4c2ae80110f6a 0x10604080410042 0x8402080530f45 0x4fe01d880c8083) (w 0xa20a1c105167d 0x2743fb845b1b76 0x32cc46d88ee828b 0x2740a4c1db0022)))))))) (q (q (q (q (q (q (q (w 0x10602081450026 0xdfc673827f042d 0x1e920a2c6790e7e 0x329a020c8130082) (w 0x19cc3cf414d8062 0x9020a9c815029f 0x4c08380ff0b6a 0x5540a987ae82ab)) (q (w 0x15fc339880b163e 0x198a0a9c8150872 0x194c32883390682 0x41430541558f82) (w 0x270c0aa828103aa 0x974100415786a6 0x166429b8bd102aa 0x2dc2f241598ca2))) (q (q (w 0x4d42658c5518de 0x187c1d1855708f2 0x155c30f8158816f 0x11e41a981570a02) (w 0x10409f81530042 0x2dc30d40218102 0x20421c80410042 0x2dc4004021827e)) (q (w 0x4fc04e80410042 0x8604084391016 0xf24250814d1149 0xfdc31b8dc51cca) (w 0x278444885670b02 0xd4c328859901fe 0x41c28080130152 0x4f205bc61f0746)))) (q (q (q (w 0x80205dc0130176 0x3fe29b8bd1123e 0x90425680311e65 0x3fc2cc85b50c9e) (w 0x1e8c05d86790c3e 0x1ea41d1861f016e 0x155c00f84390f6a 0x843d78501020e)) (q (w 0x10404080a902a6 0x156401f401f827e 0x361a010c1170236 0x4d42658c2301f6) (w 0x9c30f84790a02 0x12b455c82f6804f 0x20b423c861f1122 0x200c21c800706a6))) (q (q (w 0x7c42287b1013a 0x1e0408041027e 0x4fc00fcc571029 0x20244f380388063) (w 0xe61a9803b0026 0xc42ae811708b6 0x2dc0234031815a 0xc400f80131012)) (q (w 0xc604780ad027e 0xfe01880530fed 0x76c2a681450fed 0xfc0a58031027e) (w 0x140407f4007800e 0x13ea020c61f0aae 0x132c020837f0bc6 0x1c3fb86791022))))) (q (q (q (q (w 0x23c01f8031027e 0x23ac32740079026 0xc625084990eb6 0x194a003c0070fc9) (w 0x32943fb403f92be 0x1c40a813f055e 0x236a023c8110083 0x39242cc853703a6)) (q (w 0x187c2ac80210f46 0x205415780470a02 0x267c61d4021827e 0x11e408d867d119e) (w 0x18cc09f864b013a 0x843d280070b92 0x14e65280068043 0x128a022c0451029))) (q (q (w 0x3cc080874f090a 0xec6fa85710d1e 0x166c1e7864f1482 0x2de003886106b2) (w 0x40449b8b011ea9 0x1fdc08f80bb8ae2 0xd642cd8a411bea 0x14c02080b710c2)) (q (w 0x204400385c91fee 0x90405780728083 0x6f43df878b0532 0xd400387f7102a) (w 0xf8c1cc802b08ca 0x45405481170a32 0x4c09c80210026 0x8602085010ab2)))) (q (q (q (w 0x4e401080390fed 0x4c08b80410ab2 0x221c013402188b6 0x4fc22d803b0f4a) (w 0x132c16a813a804f 0x205401380468057 0xc9c015813e804f 0x8402380270296)) (q (w 0x4646f3402786ce 0xec01380448057 0x3ac424586e8804f 0x12b46f9833900ae) (w 0x1554328867d0ca6 0x18cc09f864b0b92 0x9c010835306ce 0x2144084035800e))) (q (q (w 0x254201cc0070042 0x34016876901f2 0x14041d983ad01ca 0x74c29f802d818a) (w 0x1404328859905ea 0x172401c80270c3e 0x15c4656403b800e 0x14fc07585991bea)) (q (w 0xd5c2aa81d305e6 0x444365800c8083 0x10463f878b008f 0x187c28080c5005a) (w 0x202404e87a50996 0x8401385550026 0x172409f80390fee 0x23c01d8035000e)))))) (q (q (q (q (q (w 0x54421c8029000f 0x1e3f28013000e 0x8626580c5008d 0x4a2013c12b000d) (w 0x1e94003802d8c46 0x1b6403480e2806b 0xa2c55286ef1566 0xe604080270a0a)) (q (w 0x1a41258ab31c21 0xe41bb82170426 0x2ac1a78b4d03a6 0xbc0408b130f9a) (w 0xe6013854d000e 0xe40038623007d 0x51c0a580130906 0x32a009c007006a))) (q (q (w 0x4c4084039869e 0x116c01480070016 0x4c00f88128027 0x84c12580388027) (w 0x7e1ba8b4d03a6 0x2ac2aa83770f9a 0x9c14b8007005e 0x552009c0ad0026)) (q (w 0x2acc67b8fbb06d2 0x1bbc36c80b10de6 0x1f1c28280151626 0x20401a87cd0696) (w 0x270c0138007005e 0x2e00380270016 0xa5c2aa8fbb1565 0x1bcc36c80b10016)))) (q (q (q (w 0xd2c3e68b130dde 0xbc28280350f8e 0x2b401380070102 0x2e049880b0026) (w 0x4e3fc809d0f4d 0x202a005c00b0fed 0x24c003800b021a 0x2e00e87a4800f)) (q (w 0x2fba00aca730b09 0x1940628105024a 0x2022013c11b026a 0x2052005c80b0016) (w 0xa6003804300b2 0x13ca01ac007101d 0xd428486a115da 0xa8c0914039833a))) (q (q (w 0x15047f8885d05aa 0x74c25685990072 0x34143528a411496 0x1a2c51b82470196) (w 0xd4c0ce88b906e6 0x3140818007070a 0x2c3f280290c66 0x1a5400b872c8053)) (q (w 0x1d1c69c86f70d5e 0x1c0ce80430886 0x91c06586a507b2 0x2a7c3458a37023a) (w 0x5e6e082f706e6 0x5a014c0291011 0xa43f4835300b2 0x1c0058043033a))))) (q (q (q (q (w 0x32005c80d0fee 0x5e05380f501aa 0x49c09b8d0b0181 0x1c053805f0086) (w 0x18a01cc8090053 0xee053809f024a 0x5a005c0390015 0x49c055830103e6)) (q (w 0x2034005880a802f 0x380473280da8017 0x1e440a40398ad2 0x22dc3d683530072) (w 0x7400385c90f42 0x10c01b401d8016 0x743f28007006f 0x255400a401d8016))) (q (q (w 0x4d401c88230172 0x28141a98c530f1a 0x1c40e87e70b92 0x5401b87a6802b) (w 0x1c005801d0fce 0xe406c8814802b 0x1c1a988290a9e 0x1a0400a87e91032)) (q (w 0x2e005864b0b92 0x1c00580c91035 0xa4406400b8fee 0x49c51240158016) (w 0x206c01687a70086 0x2c0558623002a 0x1743d44015800e 0xec5dc8016803b)))) (q (q (q (w 0x209c00e8043024e 0x2c05580151032 0x9c3d2400b800e 0x85c01e80dc802b) (w 0x3edc0ea8e7105f6 0x18dc06b81551496 0x36ec1a9849d1a76 0x50c0b18088802f)) (q (w 0x31409a878b00f6 0x204c6a8881514e6 0x2540888086804f 0x1ebc53986ab0792) (w 0x205401387b10f02 0x11146a88dbb002e 0x1f9400380150016 0x5c3b28014802f))) (q (q (w 0x33ba00ac80d000e 0x1dc40a800701ee 0x5432585c90d02 0x1f940058353146e) (w 0x12dc7d44015901a 0x10c03587e4802f 0x2c00a880d000e 0x44c48e400b8fee)) (q (w 0x2c9c12780f31676 0x2a7a00acb7d0c76 0x18ec127801501e6 0x188c09487a4802b) (w 0x188c0558a24804f 0x9c0218029824e 0x2472005c0070016 0x9e10b8069087a))))))) (q (q (q (q (q (q (w 0x2e405800b1019 0x30c0748bb90479 0x20a01cc127006f 0x13201dc00d024a) (w 0x192c08f810b023e 0xaf45b1403d8016 0xee072803a807f 0x1fa01ec03d1011)) (q (w 0x1c00580418086 0x28ca01ec80d007a 0x2a023c2c916ee 0x3cc329405380fe) (w 0x12745d88015049e 0x29040cd8046802b 0x166c4988ba30ada 0x28ec00b8d36808f))) (q (q (w 0x66c20f859b152a 0x5e0038793107a 0x13608f864b0099 0x20fc00b805b007d) (w 0x11c4084017800e 0x18cc1b380171026 0x1c08f8b971a42 0x47c062803b12a6)) (q (w 0x2740298483009a 0x5e005803d088a 0x2c00b810d0fc9 0x1c0204017901a) (w 0x194c2458f3a807b 0x2c9c31d824f01e6 0xf601e880c807f 0x1bc63f802b1d65)))) (q (q (q (w 0x1cc4369838b0342 0xf4005402b8782 0x10c0264017802e 0xd9c00b8075104e) (w 0x42c01ec0070016 0x1d44138043023e 0x1c0058367002e 0x23465e837a8083)) (q (w 0x10440c8015102a 0x209c021811f1052 0x2c1b3801700ea 0xe401e4015800e) (w 0x209c02180150fd2 0x2c1b3801700ea 0x9440e7400b800e 0x116c44888ee802b))) (q (q (w 0x240058017896a 0x2a004c00b102a 0x37c0c040398f96 0x2c40a800508b6) (w 0x1d0469940058072 0x15d452d8e11014a 0x194c327834f0b4a 0xf601a84b50a8a)) (q (w 0x1f94020c0ab01a1 0x11bc70440438236 0x1e9402187e5096a 0x2c00287f7007a) (w 0x49c02040058072 0x49c01b8814807b 0x2c01c845b0302 0x258c24b8af8806f))))) (q (q (q (q (w 0x296c1ec8bf909e2 0x1fdc00584b5033a 0x2a002c037000a 0x2c549803781da) (w 0x1c2c3e381948087 0x1f92023c4b514b6 0x2c6078047005e 0x1602180050fee)) (q (w 0x27422d84810065 0x1600580050067 0x14021ca930015 0x3f40668df6800b) (w 0x2ac01b864f138e 0x10e406380090302 0x172400584b508b6 0x291c1ad4009800a))) (q (q (w 0x12d42a78d81134a 0x34c02040378ad2 0xdc020c0070fda 0x24002800b0072) (w 0x143c71789288073 0x3cc24b849f051e 0x194c31c86371b02 0x303c3ff8569096a)) (q (w 0x155422280090016 0x11e00380050072 0x1ffc3d6812d0fd9 0x29c2228037000e) (w 0x1c00187fe809b 0xe4023804d006e 0xe00480050016 0x20743f6802f1509)))) (q (q (q (w 0x1c00b84b50ffe 0x240018017006e 0x2c01980050016 0x19a001c80d0086) (w 0x46c01140058122 0x2e001800988f2 0xa00bc0ef0005 0x4c43d44023937a)) (q (w 0xce00180a701de 0x36ec01bc07102a9 0x10e00587a48073 0x36ec0a78bd51089) (w 0x61c3d840478006 0x20540218047009b 0xa021c0031016 0x37c3f84047829e))) (q (q (w 0x202c021804d008e 0x202a021c003102a 0xd4c01c400b8016 0xb43f240398086) (w 0xda016c00b0072 0x10c1b383530292 0x2e019802d0016 0x74c66c843b1335)) (q (w 0x2c9c07883011056 0xbc087834b0266 0xb440c800b11da 0x10c01980351caa) (w 0x1e9a005c07d0f4a 0x15cc31b84a101de 0x2c3d2402d8006 0xc0c388148017)))))) (q (q (q (q (q (w 0x138c5938dd88067 0x194432983f70006 0x202201bc353006a 0xde001803701de) (w 0xca01cc04f1011 0x7d42814037806e 0x340a08cf91a0e 0x188c093813701aa)) (q (w 0x10e00380a30156 0x1f9a023c0290fe5 0x1f92026c00301de 0x2aca027c0370052) (w 0x26f440440539166 0x2512026c003009a 0x7941bc800d00a2 0x159c408878b018a))) (q (q (w 0x9fc14a83690c72 0x5545a681d3004e 0x2c4c37986ef00a6 0x2ac017834b0f9a) (w 0x3954027804d0fca 0xdc01a800b0006 0x49c540400b8066 0x2c2a987e51fe2)) (q (w 0x2e0038035006e 0x2c00184e30089 0x3cec1ab89f4801b 0x15d417e800309c6) (w 0xc005800e804f 0xf240bd8b4e801f 0x19e42658d2f06fe 0xd6401883eb0fee)))) (q (q (q (w 0xfc24c8f3b004e 0xd4590800309c6 0x36005800d001e 0xc00685530095) (w 0xa006c00b006a 0x202c006800b0116 0x3600380c88017 0x2052005c00b1025)) (q (w 0x1448e400f8092 0x14443778c6b0882 0x4bc12a81ce800b 0x25c0538189019a) (w 0x344044027800e 0x3294005c00b0872 0x32c401281888063 0xc44088c6f0132))) (q (q (w 0xd9c23c8009026a 0x202c3d280030996 0x6241f084368013 0x31427b814312fe) (w 0x11e409a88cf020a 0x243f487a10996 0x2600585c90006 0xa012c7a501be)) (q (w 0xc8a00cc10f0032 0x18dc6fa83390682 0x15a42a788191736 0x240058829003a) (w 0x760038025102a 0x12642d185a11b7d 0x18dc6fa86390f4e 0x15a42a7802d0046))))) (q (q (q (q (w 0x205400e80190f5a 0x1c0058009004a 0xc010878a8013 0x1f94004800b0f7e) (w 0xbc402180468013 0x1f3400f8a648033 0x2c00c8555052e 0x66004802f0156)) (q (w 0xe200ec0290011 0xce43e680351cae 0xa5c58083771226 0xc271801d0aaa) (w 0x64004802f0016 0x663fb80099016 0x7634786d50141 0xc27180090089))) (q (q (w 0x8608687f6803f 0x15242cd8eb50ffd 0x2072011c0070016 0x29041ac80170176) (w 0x152443087ed1bea 0x8c08f800b0b36 0x3ad40038009003e 0x7c005859b0a92)) (q (w 0x47c062803a802f 0x204400184cb05aa 0x18200bc0170032 0x6b401540198012) (w 0xc2718b271b8a 0x15542b48d810012 0x138c01c800b003e 0x5c01a80190006)))) (q (q (q (w 0x2401040178fca 0x3c004c80b002e 0x351c4968508801f 0x194c19c83410b46) (w 0x15a42a786390ca2 0xd4c007800b0012 0x5e3f28007101e 0x2421c80411039)) (q (w 0x66003801705e2 0x20c05380b90f4d 0x6c05f401f817a 0x10841c68d6d0002) (w 0x1ab432983690bba 0x1bcc3f087230e86 0x138c4d48b4312d2 0xd0419c80030872))) (q (q (w 0x2400785691e46 0x72000c00b0a9e 0x7c070815b15f6 0x3c8c00081a30106) (w 0x18e46c083390682 0x642b4854f0c6e 0x2421c800b024e 0x600b802f001e)) (q (w 0x43c3d38097025d 0x1b8c81981a3003e 0x1f3433b86ef000a 0xa5c48983770672) (w 0x2ac01780010aaa 0x10e4005801705e2 0x2072000c00f0012 0x1c0048439001a))))))))) (q (q (q (w 0x10e40068012800b 0x24b428740178012 0x10e42718cbf01ce 0x15a47918d810006) (w 0x2c2a78009001e 0x4090843f1b4e 0x3c00585690c72 0x3447640038012)) (q (w 0x116c00280170006 0x3932001c0010012 0x166c01e88ef0136 0x142b4854f1bea) (w 0x3c004845b0016 0x33a00bc0030002 0x2ac06a8055002a 0x1e8a003c00700da))) (q (q (w 0x4e009805d0212 0x2ca00ac0ab004d 0x2d451481d318fe 0x1b400380cf18f6) (w 0x4c00a88ef1c9a 0x2ac000843908b6 0x15a476885550006 0x3c0048017000a)) (w 0x3400888170016 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h33 h36 h41 h44 h58 h59 h60 h64 h78 h79 h80 h94 h95 h100 h110 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4072,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z983 u81 81),(R u101 Z1986 101),(R u121 Z2936 121)⟩,⟨Z184,Z1187,(R (R Z2274 u100 100) u124 124),(R Z3315 u124 124)⟩,⟨Z495,(R Z1388 u95 95),(R u121 Z2516 121),Z3551⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R (R Z1657 u80 80) u95 95),Z2791,Z3895⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4120,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1023,(R Z2033 u36 36),(R u121 Z3040 121)⟩,⟨(R (R Z326 u5 5) u15 15),Z1205,Z2346,Z3372⟩,⟨Z522,(R Z1442 u124 124),Z2593,Z3639⟩,⟨(R (R Z801 u14 14) u15 15),Z1782,Z2814,Z3924⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4146,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u57 (R u41 Z2080 41) 57),(R Z3206 u94 94)⟩,⟨(R Z375 u136 136),Z1227,Z2409,Z3427⟩,⟨Z554,Z1515,Z2647,Z3694⟩,⟨Z924,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2851,Z4024⟩⟩,⟨⟨Z139,(R u21 Z1131 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3261 u95 95)⟩,⟨Z459,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2429,Z3500⟩,⟨Z607,(R Z1577 u15 15),(R (R Z2697 u100 100) u124 124),Z3757⟩,⟨Z954,(R u101 Z1935 101),Z2893,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4103 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,Z992,(R u101 Z1996 101),(R u121 Z2943 121)⟩,⟨Z247,Z1192,(R u37 Z2285 37),Z3319⟩,⟨Z499,(R Z1392 u95 95),(R (R (R Z2562 u49 49) u58 58) u178 178),Z3603⟩,⟨(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110),Z1731,Z2795,Z3903⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4125,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1037,Z2046,(R u121 Z3138 121)⟩,⟨(R u79 Z334 79),Z1215,(R Z2354 u14 14),Z3382⟩,⟨(R Z538 u15 15),(R Z1446 u124 124),(R (R (R Z2615 u49 49) u59 59) u179 179),Z3649⟩,⟨Z897,(R (R Z1788 u33 33) u36 36),Z2826,Z3930⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4153,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1080 21),(R u41 Z2124 41),(R (R Z3210 u94 94) u110 110)⟩,⟨Z395,Z1234,Z2414,Z3446⟩,⟨Z558,(R Z1525 u14 14),(R u60 Z2652 60),Z3703⟩,⟨Z928,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2859,Z4030⟩⟩,⟨⟨Z149,(R u21 Z1141 21),Z2214,Z3293⟩,⟨Z473,(R Z1337 u94 94),Z2444,Z3506⟩,⟨(R Z614 u80 80),Z1608,Z2764,Z3814⟩,⟨(R Z959 u17 17),(R Z1957 u110 110),Z2903,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4107 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1010 u28 28) u148 148),(R u101 Z2000 101),(R u121 Z2979 121)⟩,⟨Z285,Z1196,(R u101 Z2322 101),Z3325⟩,⟨(R u78 Z503 78),Z1423,Z2579,Z3610⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1755,Z2799,Z3909⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4132,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1041,Z2053,(R Z3155 u117 117)⟩,⟨(R u79 Z344 79),Z1219,Z2385,Z3412⟩,⟨(R u79 Z543 79),(R u85 Z1490 85),Z2630,Z3665⟩,⟨Z903,Z1810,Z2837,Z3936⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1103 85),(R (R Z2164 u105 105) u110 110),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R Z404 u80 80),(R u121 Z1274 121),(R u79 Z2418 79),Z3473⟩,⟨Z570,Z1558,Z2660,Z3745⟩,⟨(R Z934 u81 81),(R u37 Z1908 37),Z2869,(R (R Z4038 u36 36) u100 100)⟩⟩,⟨⟨(R Z163 u36 36),(R Z1154 u151 151),(R Z2220 u105 105),Z3300⟩,⟨(R Z480 u14 14),Z1341,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3522⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2768,Z3820⟩,⟨Z969,(R u37 Z1961 37),Z2909,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4114,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1015 u28 28) u148 148),Z2020,(R u121 Z3036 121)⟩,⟨(R u78 Z291 78),Z1201,Z2335,Z3351⟩,⟨Z515,Z1431,Z2589,Z3632⟩,⟨Z794,(R (R Z1760 u97 97) u100 100),Z2806,Z3916⟩⟩,⟨⟨⟨Z87,Z4139,Z87,Z87⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 (R u41 Z2067 41) 57),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z371,Z1223,Z2394,Z3418⟩,⟨Z547,Z1504,Z2643,Z3689⟩,⟨Z920,(R (R Z1814 u97 97) u100 100),Z2841,Z4018⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1112 85),(R (R Z2168 u105 105) u110 110),Z3245⟩,⟨(R u41 (R u1 Z415 1) 41),Z1305,Z2425,Z3491⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1571,Z2677,Z3750⟩,⟨Z944,(R u37 Z1914 37),(R (R Z2883 u64 64) u184 184),Z4042⟩⟩,⟨⟨Z175,(R u85 Z1168 85),Z2256,Z3310⟩,⟨Z488,(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),(R (R Z2484 u80 80) u110 110),Z3546⟩,⟨(R u78 Z651 78),Z1650,(R Z2776 u53 53),Z3825⟩,⟨Z979,(R u37 Z1973 37),(R u121 Z2931 121),Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4075,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z985 u81 81),(R u101 Z1987 101),(R u121 Z2938 121)⟩,⟨(R Z191 u100 100),Z1189,(R (R Z2275 u100 100) u124 124),(R Z3316 u124 124)⟩,⟨(R u78 Z496 78),(R Z1389 u95 95),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3598⟩,⟨(R (R (R u78 Z719 78) u80 80) u110 110),(R (R Z1658 u80 80) u94 94),Z2792,Z3900⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4122,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1029,(R Z2034 u36 36),(R u121 Z3041 121)⟩,⟨(R u79 Z331 79),Z1206,(R Z2351 u14 14),Z3373⟩,⟨Z528,(R Z1443 u124 124),Z2594,Z3641⟩,⟨Z883,Z1785,Z2815,Z3925⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4147,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1076,(R u41 (R Z2086 u33 33) 41),(R (R Z3207 u94 94) u110 110)⟩,⟨(R Z376 u136 136),Z1228,Z2411,Z3428⟩,⟨(R u79 Z555 79),Z1518,Z2648,Z3696⟩,⟨Z925,(R u101 Z1889 101),Z2852,Z4025⟩⟩,⟨⟨Z141,(R u21 Z1132 21),Z2201,(R Z3262 u95 95)⟩,⟨Z462,Z1328,Z2435,Z3501⟩,⟨Z611,(R Z1578 u15 15),(R (R Z2698 u100 100) u124 124),Z3810⟩,⟨Z956,(R u101 Z1937 101),Z2895,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4104 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,Z993,(R u101 Z1997 101),(R u121 (R Z2945 u105 105) 121)⟩,⟨(R (R Z268 u5 5) u14 14),Z1193,(R u41 (R u37 Z2287 37) 41),Z3321⟩,⟨Z500,(R Z1393 u95 95),(R (R (R Z2563 u49 49) u58 58) u178 178),Z3604⟩,⟨(R u79 Z761 79),Z1732,Z2796,(R (R Z3906 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4126,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1038,Z2047,(R u121 Z3143 121)⟩,⟨(R u79 Z335 79),Z1216,(R Z2355 u14 14),Z3384⟩,⟨(R u79 Z539 79),Z1447,(R (R (R Z2616 u49 49) u59 59) u179 179),Z3651⟩,⟨Z898,(R (R Z1789 u33 33) u36 36),(R Z2829 u53 53),Z3931⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4163,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1081 21),(R u41 Z2126 41),Z3211⟩,⟨(R Z400 u80 80),(R u121 Z1265 121),(R u79 Z2415 79),Z3449⟩,⟨Z565,(R Z1526 u14 14),Z2654,Z3704⟩,⟨Z929,Z1905,Z2860,Z4033⟩⟩,⟨⟨Z152,(R u21 Z1142 21),(R Z2217 u105 105),Z3294⟩,⟨Z474,Z1338,Z2450,Z3517⟩,⟨(R Z616 u80 80),Z1609,Z2765,Z3816⟩,⟨(R Z962 u17 17),Z1958,Z2906,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4110 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1011 u28 28) u148 148),Z2009,(R u121 Z2980 121)⟩,⟨(R u78 Z287 78),Z1197,(R (R Z2325 u105 105) u110 110),Z3326⟩,⟨(R u78 Z504 78),Z1425,Z2580,Z3611⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),Z1756,(R Z2802 u117 117),Z3910⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4133,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1044 21),Z2057,Z3158⟩,⟨(R u79 Z346 79),Z1220,Z2387,Z3413⟩,⟨(R u79 Z544 79),(R u85 Z1493 85),Z2639,Z3666⟩,⟨(R Z904 u17 17),Z1811,Z2838,Z3938⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1106 85),(R (R Z2165 u105 105) u110 110),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R Z405 u80 80),(R u121 Z1277 121),Z2420,Z3475⟩,⟨Z576,Z1560,(R u60 Z2662 60),Z3746⟩,⟨Z936,(R u37 Z1910 37),Z2875,Z4039⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1156 85),(R Z2222 u105 105),Z3304⟩,⟨(R Z481 u14 14),Z1358,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3524⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2770,Z3821⟩,⟨Z970,(R u37 Z1969 37),Z2910,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4115,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1019,Z2025,(R u121 Z3037 121)⟩,⟨(R u78 Z293 78),Z1202,Z2340,Z3353⟩,⟨Z516,Z1432,Z2590,Z3633⟩,⟨Z795,(R (R Z1761 u97 97) u100 100),Z2811,Z3917⟩⟩,⟨⟨⟨Z88,Z4140,Z88,Z88⟩,(R u85 Z1060 85),(R u57 (R u41 Z2070 41) 57),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z372,Z1224,Z2399,Z3422⟩,⟨Z548,Z1507,Z2644,Z3690⟩,⟨Z921,(R u37 Z1873 37),Z2842,Z4019⟩⟩,⟨⟨(R u65 Z128 65),(R Z1128 u94 94),Z2170,Z3258⟩,⟨(R u41 (R u1 Z421 1) 41),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R u79 Z2426 79),Z3495⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1574 u15 15),Z2680,Z3752⟩,⟨Z945,(R Z1931 u166 166),(R (R Z2884 u64 64) u184 184),Z4043⟩⟩,⟨⟨Z178,(R u85 Z1171 85),Z2262,(R Z3311 u124 124)⟩,⟨Z489,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2485 u80 80) u110 110),Z3547⟩,⟨(R u78 Z654 78),(R (R (R Z1653 u80 80) u94 94) u95 95),(R Z2777 u53 53),Z3854⟩,⟨Z980,(R u37 Z1974 37),(R u121 Z2932 121),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4077,(R u1 Z9 1),(R u1 Z9 1)⟩,Z989,(R u101 Z1988 101),(R u121 Z2939 121)⟩,⟨(R Z192 u100 100),Z1190,(R u37 Z2278 37),Z3317⟩,⟨(R u78 Z497 78),(R Z1390 u95 95),Z2541,Z3601⟩,⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),Z1712,Z2793,Z3901⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4123,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1030,(R Z2036 u36 36),(R u121 Z3132 121)⟩,⟨Z332,Z1213,(R Z2352 u14 14),Z3376⟩,⟨Z532,(R Z1444 u124 124),Z2601,Z3642⟩,⟨Z894,(R (R Z1786 u33 33) u36 36),Z2823,(R (R Z3928 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4150,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1077 21),Z2117,(R (R Z3208 u94 94) u110 110)⟩,⟨Z382,Z1231,(R u79 Z2412 79),Z3430⟩,⟨(R u79 Z556 79),(R Z1521 u14 14),(R u60 Z2649 60),Z3697⟩,⟨Z926,(R u101 Z1891 101),(R Z2855 u117 117),Z4026⟩⟩,⟨⟨Z146,(R u21 Z1133 21),Z2204,(R Z3263 u95 95)⟩,⟨Z463,(R Z1335 u94 94),Z2437,Z3503⟩,⟨(R Z612 u80 80),(R Z1579 u15 15),(R (R Z2699 u100 100) u124 124),Z3811⟩,⟨(R Z957 u17 17),(R u101 Z1938 101),Z2900,(R (R Z4053 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z4105 u36 36) u100 100),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z995,(R u101 Z1998 101),(R u121 Z2977 121)⟩,⟨(R (R Z272 u5 5) u14 14),Z1194,(R u101 Z2316 101),Z3322⟩,⟨Z501,Z1421,(R (R (R Z2565 u49 49) u58 58) u178 178),Z3608⟩,⟨(R u79 Z763 79),(R (R Z1734 u33 33) u36 36),Z2797,Z3907⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4129,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1039,Z2051,(R u121 Z3144 121)⟩,⟨Z336,Z1217,Z2382,Z3388⟩,⟨Z541,(R u21 Z1449 21),(R (R (R Z2618 u49 49) u59 59) u179 179),Z3661⟩,⟨Z899,Z1808,(R Z2830 u53 53),Z3932⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4164,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u21 Z1083 21),Z2135,Z3231⟩,⟨(R Z401 u80 80),(R u121 Z1268 121),Z2416,Z3469⟩,⟨Z566,Z1554,(R u60 Z2656 60),Z3706⟩,⟨(R Z930 u81 81),(R u37 Z1906 37),Z2862,Z4034⟩⟩,⟨⟨Z155,(R u21 Z1143 21),(R Z2218 u105 105),Z3298⟩,⟨Z475,(R Z1339 u94 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3519⟩,⟨(R Z617 u80 80),Z1614,Z2766,Z3817⟩,⟨Z967,(R u37 Z1959 37),Z2907,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4112 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1013 u28 28) u148 148),Z2011,(R u121 Z2981 121)⟩,⟨(R u78 Z288 78),Z1199,Z2330,Z3327⟩,⟨Z505,Z1426,Z2586,Z3612⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),Z1757,(R Z2803 u117 117),Z3911⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4134,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1046 21),(R Z2058 u100 100),Z3178⟩,⟨(R Z349 u69 69),Z1221,Z2388,Z3415⟩,⟨(R u79 Z545 79),(R (R Z1496 u94 94) u95 95),Z2641,Z3668⟩,⟨(R Z906 u17 17),(R (R Z1812 u97 97) u100 100),Z2839,Z3939⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1108 85),(R (R Z2166 u105 105) u110 110),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z406,(R u121 Z1280 121),(R u79 Z2421 79),Z3488⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1562,(R u60 Z2665 60),Z3747⟩,⟨Z941,(R u37 Z1911 37),(R (R Z2880 u64 64) u184 184),Z4040⟩⟩,⟨⟨Z172,(R u85 Z1159 85),Z2250,Z3305⟩,⟨(R Z484 u14 14),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),Z2467,Z3525⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2771,Z3823⟩,⟨Z971,(R u37 Z1970 37),Z2911,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4116,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1020,Z2026,(R u121 Z3038 121)⟩,⟨(R Z296 u69 69),Z1203,Z2341,Z3357⟩,⟨Z520,Z1434,Z2591,Z3635⟩,⟨Z796,(R (R Z1762 u97 97) u100 100),Z2812,Z3922⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4141,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1062 85),(R u57 (R u41 Z2074 41) 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z373,Z1225,(R Z2404 u15 15),Z3424⟩,⟨(R u79 Z550 79),Z1511,Z2645,Z3691⟩,⟨Z922,(R u37 Z1875 37),Z2849,(R (R Z4022 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z129 65),Z1129,(R u41 Z2181 41),(R Z3259 u95 95)⟩,⟨(R u65 Z434 65),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R u79 Z2427 79),Z3496⟩,⟨Z600,Z1575,Z2686,Z3755⟩,⟨Z946,(R u101 Z1932 101),(R (R Z2885 u64 64) u184 184),Z4046⟩⟩,⟨⟨Z179,(R Z1180 u95 95),(R (R Z2270 u100 100) u124 124),(R Z3312 u124 124)⟩,⟨(R u78 Z491 78),Z1375,(R Z2486 u80 80),Z3548⟩,⟨(R u79 Z656 79),(R (R (R Z1655 u80 80) u94 94) u95 95),(R Z2778 u53 53),Z3866⟩,⟨Z981,(R Z1983 u167 167),(R u121 Z2934 121),Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4078,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z990,(R u101 Z1995 101),(R u121 Z2941 121)⟩,⟨(R Z193 u100 100),Z1191,(R u41 (R u37 Z2281 37) 41),Z3318⟩,⟨(R u78 Z498 78),Z1391,Z2560,Z3602⟩,⟨(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110),Z1729,Z2794,Z3902⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4124,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1036,Z2045,(R u121 Z3137 121)⟩,⟨Z333,Z1214,(R Z2353 u14 14),Z3378⟩,⟨(R Z534 u15 15),(R Z1445 u124 124),Z2613,Z3645⟩,⟨Z896,(R (R Z1787 u33 33) u36 36),Z2824,Z3929⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4152,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1078 21),(R u41 Z2122 41),(R (R Z3209 u94 94) u110 110)⟩,⟨Z391,Z1233,Z2413,Z3445⟩,⟨(R u79 Z557 79),(R Z1524 u14 14),Z2651,Z3701⟩,⟨Z927,(R u101 Z1895 101),(R Z2856 u117 117),Z4027⟩⟩,⟨⟨Z147,(R u21 Z1140 21),Z2206,Z3292⟩,⟨Z469,(R Z1336 u94 94),Z2439,Z3505⟩,⟨(R Z613 u80 80),Z1606,Z2753,Z3813⟩,⟨(R Z958 u17 17),(R u101 Z1941 101),Z2902,Z4054⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4106 u36 36) u100 100),Z35,Z35⟩,Z1001,(R u101 Z1999 101),(R u121 Z2978 121)⟩,⟨(R u78 Z284 78),Z1195,(R u101 Z2317 101),Z3323⟩,⟨(R u78 Z502 78),Z1422,(R (R Z2567 u58 58) u178 178),Z3609⟩,⟨(R u79 Z765 79),(R (R Z1735 u33 33) u36 36),Z2798,Z3908⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4131,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1040,Z2052,(R u121 Z3150 121)⟩,⟨(R u79 Z343 79),Z1218,Z2383,Z3390⟩,⟨Z542,(R (R (R Z1470 u25 25) u61 61) u157 157),(R (R Z2619 u59 59) u179 179),Z3663⟩,⟨Z901,Z1809,(R Z2832 u53 53),Z3933⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4167,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1085 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R Z403 u80 80),(R u121 Z1271 121),(R u79 Z2417 79),Z3471⟩,⟨Z567,Z1557,(R u60 Z2658 60),Z3742⟩,⟨(R Z932 u81 81),(R u37 Z1907 37),Z2863,Z4035⟩⟩,⟨⟨Z158,(R u21 Z1144 21),(R Z2219 u105 105),Z3299⟩,⟨Z479,(R Z1340 u94 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3521⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1620,Z2767,Z3818⟩,⟨Z968,(R u37 Z1960 37),Z2908,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4113 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1014 u28 28) u148 148),Z2019,(R u121 Z2982 121)⟩,⟨(R u78 Z290 78),Z1200,Z2332,Z3328⟩,⟨Z512,Z1428,Z2588,Z3613⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),Z1758,(R Z2804 u117 117),Z3914⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4137,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1050 21),(R Z2060 u100 100),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z353,Z1222,Z2390,Z3417⟩,⟨Z546,Z1501,Z2642,Z3670⟩,⟨(R Z908 u17 17),(R (R Z1813 u97 97) u100 100),Z2840,Z4017⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1109 85),(R Z2167 u105 105),Z3239⟩,⟨(R u1 Z408 1),Z1288,(R u79 Z2424 79),Z3489⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1566,Z2674,Z3749⟩,⟨Z943,(R u37 Z1913 37),(R (R Z2881 u64 64) u184 184),Z4041⟩⟩,⟨⟨Z173,(R u85 Z1167 85),Z2253,Z3306⟩,⟨(R u78 Z486 78),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),(R (R Z2483 u80 80) u110 110),Z3545⟩,⟨(R u78 Z650 78),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2775 u53 53),Z3824⟩,⟨Z972,(R u37 Z1972 37),(R u121 Z2930 121),(R (R Z4067 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4117,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1021,Z2031,(R u121 Z3039 121)⟩,⟨(R (R Z324 u5 5) u15 15),Z1204,Z2343,Z3359⟩,⟨Z521,Z1437,Z2592,Z3637⟩,⟨Z797,Z1765,Z2813,Z3923⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4144,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1066 85),(R u57 (R u41 Z2076 41) 57),(R Z3205 u110 110)⟩,⟨(R Z374 u136 136),Z1226,(R Z2408 u15 15),Z3425⟩,⟨(R u79 Z551 79),Z1513,Z2646,Z3692⟩,⟨Z923,(R u37 Z1879 37),Z2850,Z4023⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1130 21),(R u41 Z2183 41),(R Z3260 u95 95)⟩,⟨(R Z455 u105 105),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R u79 Z2428 79),Z3498⟩,⟨Z601,(R Z1576 u15 15),(R (R Z2694 u100 100) u124 124),Z3756⟩,⟨Z953,(R u101 Z1934 101),Z2887,Z4048⟩⟩,⟨⟨Z181,Z1182,(R (R Z2273 u100 100) u124 124),(R Z3313 u124 124)⟩,⟨(R u78 Z492 78),Z1381,(R (R Z2487 u80 80) u110 110),Z3550⟩,⟨(R u78 Z702 78),(R (R (R Z1656 u80 80) u94 94) u95 95),Z2790,Z3868⟩,⟨Z982,(R u101 Z1985 101),(R u121 Z2935 121),Z4071⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
