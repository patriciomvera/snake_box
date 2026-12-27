import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2675784 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15033983072) (lf 155653) (lf 155653)) (lf 12819226791) (lf 119311441748119) (lf 141304157634800)) (node (lf 927837190414786694) (lf 8254890043) (lf 6376054863) (lf 3391803)) (node (lf 51131384602653) (lf 5167947781) (lf 136904835899561) (lf 3211631)) (node (lf 10846928735012479320070) (lf 5302181903) (lf 811059) (lf 12215148598))) (node (node (node (lf 9463472261) (lf 14227955796) (lf 9463472261) (lf 9463472261)) (lf 62125695639569) (lf 15101272277) (lf 3514795)) (node (lf 14161240211) (lf 4094074925) (lf 1585320401323032608) (lf 3424585)) (node (lf 6509830173) (lf 47834057990151) (lf 68727060930605) (lf 3219847)) (node (lf 1333091880732508168) (lf 7583965263) (lf 16712130743) (lf 1925283))) (node (node (node (lf 10134560903) (lf 16644833376) (lf 10134560903) (lf 10134560903)) (lf 3691405331) (lf 51133398294557) (lf 3178789)) (node (lf 47832446984199) (lf 1564735) (lf 1876195) (lf 3539285)) (node (lf 417827) (lf 12175328519692063703106) (lf 9298240007368015970476) (lf 92368640737296)) (node (lf 1925293) (lf 1080987069898670284) (lf 16980599003) (lf 15771959336))) (node (node (lf 11342520455) (lf 1499191) (lf 139103053766813) (lf 3309867)) (node (lf 14429905047) (lf 175926021685280) (lf 15235342503) (lf 3514795)) (node (lf 99517413531813) (lf 7315628109) (lf 13577312605488510795824) (lf 100066027552796)) (node (lf 12684992677) (lf 1531274456545771588) (lf 1153060609606910140) (lf 12214362166)))) (node (node (node (node (lf 1204357) (lf 1925187) (lf 1204357) (lf 1204357)) (lf 16040452239) (lf 9076798002144061571270) (lf 3162371)) (node (lf 6493974569610265067656) (lf 16845873339) (lf 15101321431) (lf 3375425)) (node (lf 121508719730829) (lf 55531042086981) (lf 909419) (lf 3408241)) (node (lf 12282306727) (lf 14027448519) (lf 2023651) (lf 1597603))) (node (node (node (lf 11074117765) (lf 138552693194836) (lf 11074117765) (lf 11074117765)) (lf 132503030849681) (lf 6376104027) (lf 3326217)) (node (lf 12147990675) (lf 8389107757) (lf 141302345490641) (lf 3162443)) (node (lf 10805813393) (lf 13893165191) (lf 110016824881924623630434348) (lf 3441021)) (node (lf 1044931881915957412) (lf 62128917192781) (lf 141303956185305) (lf 2031779))) (node (node (node (lf 13355835527) (lf 131956697071716) (lf 13355835527) (lf 13355835527)) (lf 12282388627) (lf 53332555767837) (lf 3227943)) (node (lf 12282159251) (lf 516151) (lf 59930162274341) (lf 3473751)) (node (lf 1466531) (lf 1925325) (lf 7449731119) (lf 116557896908816)) (node (lf 1532067) (lf 6107603027) (lf 2072701) (lf 100067638165556))) (node (node (lf 86321394720901) (lf 1396149973036711958) (lf 123709890863261) (lf 3375413)) (node (lf 1777825) (lf 1597507) (lf 1071984269831225510) (lf 3309923)) (node (lf 125905424130181) (lf 15906513101) (lf 132507192107217) (lf 117658213859356)) (node (lf 1433647) (lf 1531274456545771588) (lf 8255299647) (lf 123157516910646)))) (node (node (node (node (lf 1335431) (lf 16107724912) (lf 1335431) (lf 1335431)) (lf 62125695688745) (lf 9076798002144061472918) (lf 3252619)) (node (lf 7674638256168252850312) (lf 12550824091) (lf 1008928926708973774) (lf 3506497)) (node (lf 855771900466610318) (lf 125908377182341) (lf 1958123) (lf 3506545)) (node (lf 12282290311) (lf 14966972615) (lf 2056403) (lf 14362632278))) (node (node (node (lf 13221798021) (lf 15772336214) (lf 13221798021) (lf 13221798021)) (lf 132503030800529) (lf 14967070875) (lf 3293463)) (node (lf 1745053) (lf 103916399665309) (lf 9445746397716005191888) (lf 3293515)) (node (lf 15100813457) (lf 4765294601) (lf 132507057823917) (lf 3359103)) (node (lf 385069) (lf 62128917192721) (lf 136905708339416) (lf 100066832859176))) (node (node (node (lf 7305658333200028598407) (lf 16108052592) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 33538661834789) (lf 68725718556749) (lf 3408169)) (node (lf 1761431) (lf 12819325111) (lf 1603340847750348836) (lf 3178845)) (node (lf 55528357437477) (lf 1794243) (lf 132507191861423) (lf 15771762704)) (node (lf 7315267629) (lf 14430150867) (lf 14020088513050138345532) (lf 117659824472116))) (node (node (lf 1171471) (lf 105015642841255) (lf 139103053652125) (lf 3506485)) (node (lf 50029725442067) (lf 811075) (lf 16175145189) (lf 3424613)) (node (lf 6641602578041397330052) (lf 14832738445) (lf 8892402629997261095088) (lf 131951865233436)) (node (lf 7449468967) (lf 14564368581) (lf 210014909087806) (lf 131953610063926)))) (node (node (node (node (lf 873787397950718084) (lf 16913031292) (lf 873787397950718084) (lf 873787397950718084)) (lf 62125695672361) (lf 136904298930391) (lf 3350935)) (node (lf 1237139) (lf 4094124085) (lf 1585320401457348688) (lf 3227975)) (node (lf 999903581619536014) (lf 1026937276495052932) (lf 68727060930661) (lf 3506547)) (node (lf 22542605918217) (lf 16040714383) (lf 1728691) (lf 15302156388))) (node (node (node (lf 4764803079) (lf 125359358771296) (lf 4764803079) (lf 4764803079)) (lf 3691421747) (lf 53332555817045) (lf 3211553)) (node (lf 12147990661) (lf 139100905971885) (lf 9445746397715736690848) (lf 3391829)) (node (lf 15100813457) (lf 1477224662940811272) (lf 139104127590573) (lf 3473791)) (node (lf 10994736881380318609442) (lf 132506252353741) (lf 8389615707) (lf 117659019165736))) (node (node (node (lf 2751602697) (lf 16913358972) (lf 2751602697) (lf 2751602697)) (lf 1387141674136125476) (lf 105181121531399715726917660) (lf 3522857)) (node (lf 14429642899) (lf 4228358177) (lf 1044961022799544484) (lf 3408225)) (node (lf 55528894341157) (lf 6241787981) (lf 62129856946257) (lf 10469269532)) (node (lf 11879686309) (lf 14430134419) (lf 139105067049149) (lf 15772057652))) (node (node (lf 13892722831) (lf 1107986125593821334) (lf 53332690001999) (lf 3424567)) (node (lf 14698127515) (lf 1859779) (lf 16175145129) (lf 3178861)) (node (lf 30239724216359) (lf 6376005711) (lf 1007715) (lf 11275624488)) (node (lf 11879702695) (lf 1540282755446358086) (lf 141304224751857) (lf 14228676692))))) (node (node (node (node (node (lf 548871) (lf 15301640259) (lf 548871) (lf 548871)) (lf 11745419407) (lf 122610110881991) (lf 141304157634784)) (node (lf 18143082831881) (lf 94905178124558541550665754) (lf 123710025195735) (lf 3522875)) (node (lf 51131384569869) (lf 6778691653) (lf 136905372803241) (lf 3285391)) (node (lf 100617059377319) (lf 7449862223) (lf 679987) (lf 548899))) (node (node (node (lf 1122437) (lf 15772319828) (lf 1122437) (lf 1122437)) (lf 7583703057) (lf 16711885013) (lf 3522821)) (node (lf 1286291) (lf 4094074909) (lf 141302345490653) (lf 3457353)) (node (lf 6509830161) (lf 12027664488512300269574) (lf 68726792429645) (lf 3375485)) (node (lf 1333091880732491784) (lf 62128917192783) (lf 2023639) (lf 16107044899))) (node (node (node (lf 11208302727) (lf 138553498501216) (lf 11208302727) (lf 11208302727)) (lf 12282405043) (lf 68725718605853) (lf 3309861)) (node (lf 1252030384766599174) (lf 4228341815) (lf 1876069) (lf 3359063)) (node (lf 811043) (lf 1695949) (lf 1957999) (lf 98965710602256)) (node (lf 1433763) (lf 1080978823360118928) (lf 16980598971) (lf 131952670539816))) (node (node (lf 9731907717) (lf 34638307680279) (lf 123709890928845) (lf 3326251)) (node (lf 118209782145159) (lf 1441185969645944864) (lf 16040648871) (lf 3539297)) (node (lf 125905692598437) (lf 7315496973) (lf 1657386792661942320) (lf 10469531676)) (node (lf 11611185293) (lf 1531274456545771588) (lf 1153060609606779068) (lf 13087719478)))) (node (node (node (node (lf 1335429) (lf 1597547) (lf 1335429) (lf 1335429)) (lf 8781505959783715618958) (lf 8191327264458147414166) (lf 3187075)) (node (lf 7674566190327676371080) (lf 12819325107) (lf 15101321423) (lf 3408193)) (node (lf 8117414157133615939724) (lf 55531042021381) (lf 876643) (lf 3441009)) (node (lf 11342766215) (lf 14966989007) (lf 2023635) (lf 14227767331))) (node (node (node (lf 13221601413) (lf 123159664394326) (lf 13221601413) (lf 13221601413)) (lf 97318390276241) (lf 6376087635) (lf 3244303)) (node (lf 14295670931) (lf 8389107741) (lf 141302345490593) (lf 3195211)) (node (lf 15100813469) (lf 14430036103) (lf 110016824868412175078228012) (lf 3473789)) (node (lf 1044928033423917192) (lf 7584096337) (lf 1153058410315186392) (lf 16912449571))) (node (node (node (lf 11208417415) (lf 16644866148) (lf 11208417415) (lf 11208417415)) (lf 12550824083) (lf 68725987057741) (lf 3309863)) (node (lf 14429642899) (lf 516143) (lf 1603340847750594628) (lf 3490135)) (node (lf 1859747) (lf 1695939) (lf 13503521126143666798638) (lf 117657408552976)) (node (lf 1053944579064430754) (lf 5704933395) (lf 1711436586065690716) (lf 12080144436))) (node (node (lf 95118293082253) (lf 1396146124410372118) (lf 139103322218653) (lf 3391797)) (node (lf 1777801) (lf 565315) (lf 1108013066850189478) (lf 3342691)) (node (lf 125906229502117) (lf 14832738501) (lf 141303419363505) (lf 123155772080156)) (node (lf 3288719399) (lf 186923151433796) (lf 8255168575) (lf 125356540198966)))) (node (node (node (node (lf 1597575) (lf 2031683) (lf 1597575) (lf 1597575)) (lf 3288719377) (lf 9076798001593970114710) (lf 3293443)) (node (lf 7674638256168252833928) (lf 16845856923) (lf 1843297) (lf 3522881)) (node (lf 999887088542466190) (lf 1026937276964839618) (lf 1925347) (lf 3539313)) (node (lf 6715398561535624495238) (lf 16040714439) (lf 2056371) (lf 15033172003))) (node (node (node (lf 1105927) (lf 131955757547606) (lf 1105927) (lf 1105927)) (lf 797232803100295312) (lf 14698569883) (lf 3326231)) (node (lf 1482885) (lf 139100906021045) (lf 8302034753247350751392) (lf 3342667)) (node (lf 10805813393) (lf 5436399625) (lf 139104396091597) (lf 3383707)) (node (lf 368675) (lf 132506252353743) (lf 140754200363224) (lf 11274838056))) (node (node (node (lf 1122313) (lf 2031723) (lf 1122313) (lf 1122313)) (lf 1387141674136125476) (lf 51132995575837) (lf 3424553)) (node (lf 12282159239) (lf 12819292335) (lf 130307766132933) (lf 3277149)) (node (lf 29139809902597) (lf 1925339) (lf 16040714415) (lf 131951059927056)) (node (lf 4094009381) (lf 14698586323) (lf 1711436585126035516) (lf 123157382692916))) (node (node (lf 1216014781417381894) (lf 855784546461073558) (lf 1826911) (lf 3522869)) (node (lf 1270064574820999186) (lf 1614019) (lf 16712016101) (lf 3457381)) (node (lf 8412490009117514285188) (lf 15906480269) (lf 9445818464107209818288) (lf 16644276252)) (node (lf 7449600047) (lf 990910679573217476) (lf 210014908956734) (lf 16644489270)))) (node (node (node (node (lf 1089541) (lf 117661971955796) (lf 1089541) (lf 1089541)) (lf 7583703085) (lf 15101272279) (lf 3416479)) (node (lf 1269907) (lf 4094124061) (lf 1585320401457348640) (lf 3293511)) (node (lf 999903581216882830) (lf 1630279) (lf 62129722662989) (lf 3252619)) (node (lf 10920688686960707141640) (lf 8781650092566125265038) (lf 1126035161941164210) (lf 876579))) (node (node (node (lf 2617434119) (lf 15033262176) (lf 2617434119) (lf 2617434119)) (lf 3959857203) (lf 68725987057755) (lf 3244321)) (node (lf 954862087519223940) (lf 139100905906333) (lf 9445746396616225063072) (lf 3424597)) (node (lf 1335331) (lf 180324605132808) (lf 130307497500845) (lf 3506559)) (node (lf 1433773) (lf 123709085556881) (lf 8389615675) (lf 123156577386536))) (node (node (node (lf 9740061023700435124228) (lf 16644964464) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 169328817643556) (lf 123709890978005) (lf 3162411)) (node (lf 118209782145171) (lf 4094042145) (lf 1062975421309026468) (lf 3440993)) (node (lf 55528357404677) (lf 7315529805) (lf 62129856946225) (lf 10940022812)) (node (lf 12685025453) (lf 14698569875) (lf 141304224653501) (lf 131953475846196))) (node (node (lf 11745222791) (lf 1107989974220062870) (lf 6510338135) (lf 3473719)) (node (lf 120407060603027) (lf 1613893) (lf 16712016041) (lf 3195245)) (node (lf 30239321546759) (lf 7449747535) (lf 1007699) (lf 12080021539)) (node (lf 12819243183) (lf 1540282755446358038) (lf 141304224751841) (lf 14362001475))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15302418532) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452263) (lf 119311441649815) (lf 141304157569248)) (node (lf 82209907429036952849072140) (lf 12819341499) (lf 15101321435) (lf 3309885)) (node (lf 12684861595) (lf 5704818693) (lf 1117024664621449384) (lf 3342703)) (node (lf 11745435815) (lf 7449731087) (lf 1666398938913718322) (lf 1597475))) (node (node (node (lf 11074084997) (lf 131955623329876) (lf 11074084997) (lf 11074084997)) (lf 97318524493969) (lf 16711950553) (lf 3547567)) (node (lf 1482899) (lf 8389107765) (lf 123710025179345) (lf 3490121)) (node (lf 1297089471455658000) (lf 14430101703) (lf 68726792429613) (lf 3391869)) (node (lf 97318121824421) (lf 6510223437) (lf 2023607) (lf 16107462768))) (node (node (node (lf 13355786375) (lf 15301697636) (lf 13355786375) (lf 13355786375)) (lf 12550840499) (lf 53332555767885) (lf 3326245)) (node (lf 1252047976952643590) (lf 516155) (lf 59930162520101) (lf 3408215)) (node (lf 1351843) (lf 1679555) (lf 7584211023) (lf 100065222246416)) (node (lf 1532079) (lf 1728595) (lf 16846119099) (lf 16644374568))) (node (node (lf 11342520453) (lf 30239992635415) (lf 139103322218709) (lf 3359023)) (node (lf 1777815) (lf 175926021586976) (lf 1108016365787955398) (lf 3195235)) (node (lf 99517145063557) (lf 14027432133) (lf 1657386792527724592) (lf 13087506460)) (node (lf 15906218149) (lf 186923151433810) (lf 1139548160517701820) (lf 116560447045686)))) (node (node (node (node (lf 1597573) (lf 1925315) (lf 1597573) (lf 1597573)) (lf 1450033) (lf 9076798002144061571222) (lf 3195139)) (node (lf 7674638247921714299016) (lf 12819325083) (lf 14967070935) (lf 3440961)) (node (lf 14966841505) (lf 125908377247941) (lf 1007723) (lf 3457393)) (node (lf 12282355879) (lf 16040730831) (lf 2023603) (lf 14228414548))) (node (node (node (lf 1351813) (lf 125358687682646) (lf 1351813) (lf 1351813)) (lf 132503030833321) (lf 104576584825608357357961242) (lf 3522833)) (node (lf 1286277) (lf 68723570810909) (lf 141302345474265) (lf 3244363)) (node (lf 1319057) (lf 963883583311200390) (lf 139104396091621) (lf 3506557)) (node (lf 1044931881915957384) (lf 6510223377) (lf 140754200477928) (lf 16912769148))) (node (node (node (lf 13355901063) (lf 138553766936676) (lf 13355901063) (lf 13355901063)) (lf 6863008549520194945170) (lf 53332555702301) (lf 3326247)) (node (lf 1237127) (lf 4228341815) (lf 1603340847750594596) (lf 3539287)) (node (lf 1351717) (lf 1794255) (lf 16175194319) (lf 123154966773776)) (node (lf 1417261) (lf 6107619411) (lf 1711436586065690684) (lf 13087703092))) (node (node (lf 112710479126669) (lf 1396149973036613654) (lf 139103053717709) (lf 3424565)) (node (lf 118757994446984) (lf 581699) (lf 1108016365787725990) (lf 3375461)) (node (lf 125905692565637) (lf 15906480325) (lf 132507057856721) (lf 125354795368476)) (node (lf 4228259887) (lf 14295916741) (lf 7449862207) (lf 12214689846)))) (node (node (node (node (lf 1335443) (lf 2031811) (lf 1335443) (lf 1335443)) (lf 7583703087) (lf 136903762043093) (lf 3318163)) (node (lf 1204243) (lf 9224227824150620029082) (lf 53332690051105) (lf 3547567)) (node (lf 999903581619568790) (lf 954875284410613892) (lf 2056427) (lf 3359091)) (node (lf 1384489) (lf 13893165199) (lf 1859795) (lf 15033720928))) (node (node (node (lf 1543577607) (lf 16644751446) (lf 1543577607) (lf 1543577607)) (lf 1080961229026328744) (lf 9224371956933029675162) (lf 3326235)) (node (lf 1745029) (lf 139100906021021) (lf 9445746397716005191840) (lf 3359055)) (node (lf 15100813469) (lf 5436383241) (lf 139104396091565) (lf 3408255)) (node (lf 483373) (lf 123709085573265) (lf 2056315) (lf 13087604776))) (node (node (node (lf 2751537159) (lf 2031851) (lf 2751537159) (lf 2751537159)) (lf 169328817643570) (lf 68725718556701) (lf 3457321)) (node (lf 14429642887) (lf 105015844192430) (lf 1062977070778040516) (lf 3318163)) (node (lf 55528894308389) (lf 1053962173398220994) (lf 1080995317913600174) (lf 16644177936)) (node (lf 7315234853) (lf 14295916691) (lf 141304224768237) (lf 125356405981236))) (node (node (lf 9731956871) (lf 1107989974220161190) (lf 53332690034775) (lf 3359031)) (node (lf 10537361555) (lf 1630403) (lf 15638241449) (lf 3506533)) (node (lf 8412526040113556504708) (lf 8707854109071898083468) (lf 9445818464106941382832) (lf 138548935098396)) (node (lf 7449468943) (lf 1761367) (lf 210014103650366) (lf 138550679928886)))) (node (node (node (node (lf 2483101701) (lf 123159530176596) (lf 2483101701) (lf 2483101701)) (lf 3288670225) (lf 16711885015) (lf 3449251)) (node (lf 1728659) (lf 8389107771) (lf 12986944728738600452128) (lf 3375433)) (node (lf 1318945) (lf 5839118407) (lf 62129722662957) (lf 3449251)) (node (lf 1333091880732508196) (lf 1712209) (lf 2040055) (lf 1925155))) (node (node (node (lf 4764917767) (lf 15772418144) (lf 4764917767) (lf 4764917767)) (lf 3557187603) (lf 53332555816989) (lf 3293473)) (node (lf 1237015) (lf 851282596235411612) (lf 1859683) (lf 3473749)) (node (lf 303139) (lf 180325276237832) (lf 139104127393965) (lf 3539327)) (node (lf 1417379) (lf 132505178579089) (lf 1007707) (lf 125355600674856))) (node (node (node (lf 9731907719) (lf 138554572243056) (lf 9731907719) (lf 9731907719)) (lf 12685058213) (lf 139103322218715) (lf 3195179)) (node (lf 12282159239) (lf 1441185969645944864) (lf 1062977070777794724) (lf 3473761)) (node (lf 55528894275589) (lf 6241755205) (lf 1657386792662171728) (lf 92369446043676)) (node (lf 11879686285) (lf 8043744303020015894674) (lf 141304224522429) (lf 16644472884))) (node (node (lf 13892706439) (lf 9076653868811560468630) (lf 6510338127) (lf 3506487)) (node (lf 981886983818403986) (lf 5704884293) (lf 136905372803301) (lf 3309933)) (node (lf 30239724199943) (lf 6375989319) (lf 1007667) (lf 12080930868)) (node (lf 11879702671) (lf 1540278906820018198) (lf 141304224686305) (lf 14362894422))))) (node (node (node (node (node (lf 1106053) (lf 876611) (lf 1106053) (lf 1106053)) (lf 16040583343) (lf 122609976533143) (lf 141303889133792)) (node (lf 114908697043081) (lf 12685107355) (lf 123710025162959) (lf 3350935)) (node (lf 14832345229) (lf 6778560517) (lf 893035) (lf 3375473)) (node (lf 100616656707719) (lf 100949364644900102929432590) (lf 2056439) (lf 1335363))) (node (node (node (lf 1155205) (lf 16644735060) (lf 1155205) (lf 1155205)) (lf 132503030849705) (lf 1117015867454570708) (lf 3383707)) (node (lf 1745043) (lf 4094009373) (lf 141302345490649) (lf 3539273)) (node (lf 1319069) (lf 118211393151111) (lf 110016382146554406048989228) (lf 3416479)) (node (lf 792726454291169416) (lf 7583965261) (lf 16577650871) (lf 2031651))) (node (node (node (lf 11208351879) (lf 15772450916) (lf 11208351879) (lf 11208351879)) (lf 12550856883) (lf 68725987057749) (lf 3211559)) (node (lf 1237139) (lf 4228309039) (lf 55531981545509) (lf 3424599)) (node (lf 1368227) (lf 1794253) (lf 7584210991) (lf 9664225296)) (node (lf 1925295) (lf 5839167571) (lf 1135045110511911098) (lf 138549740404776))) (node (node (lf 11342585993) (lf 1396149973036711974) (lf 139103322218701) (lf 3457327)) (node (lf 14563942551) (lf 175925887369248) (lf 1108016365787955366) (lf 3228003)) (node (lf 125906229469349) (lf 14832771277) (lf 141303419363565) (lf 116558702215196)) (node (lf 15906349229) (lf 186922681647172) (lf 1153060608667254972) (lf 117659958689846)))) (node (node (node (node (lf 1204359) (lf 16107044931) (lf 1204359) (lf 1204359)) (lf 3288719401) (lf 9076770979996205891734) (lf 3227907)) (node (lf 7674638256168252850316) (lf 16845889723) (lf 14967038159) (lf 3473729)) (node (lf 12819062927) (lf 125907840311429) (lf 1941739) (lf 3482023)) (node (lf 11745419399) (lf 14027448463) (lf 2056419) (lf 14362001443))) (node (node (node (lf 1613957) (lf 14362173526) (lf 1613957) (lf 1613957)) (lf 132503030833297) (lf 14832853147) (lf 3227927)) (node (lf 1482909) (lf 95509714816837451367415836) (lf 141302345474257) (lf 3260747)) (node (lf 1843361) (lf 5436399685) (lf 132507057823949) (lf 3539325)) (node (lf 1044931881915941000) (lf 7583965201) (lf 140754200477912) (lf 98967321215016))) (node (node (node (lf 13356032135) (lf 16107044971) (lf 13356032135) (lf 13356032135)) (lf 1482805) (lf 68725987057693) (lf 3375401)) (node (lf 1499287) (lf 4228309039) (lf 1603336999258325028) (lf 3359067)) (node (lf 29140078370853) (lf 1925327) (lf 16175194287) (lf 125353990062096)) (node (lf 4094042157) (lf 5839151123) (lf 1711436586065559612) (lf 116560312827956))) (node (node (lf 918828892453707908) (lf 11437260579116744491030) (lf 139103053717661) (lf 3473717)) (node (lf 1269787) (lf 680003) (lf 1108016365385072806) (lf 3391845)) (node (lf 125906229436549) (lf 13758931085) (lf 9445818464107210014928) (lf 15771861020)) (node (lf 7449485359) (lf 121510599237829) (lf 210014909087838) (lf 15772074038)))) (node (node (node (node (lf 1597587) (lf 16912449603) (lf 1597587) (lf 1597587)) (lf 3288703017) (lf 14564384981) (lf 3326211)) (node (lf 1812127763) (lf 1548349) (lf 53332689952801) (lf 3211591)) (node (lf 999903581619568782) (lf 1026932878448541828) (lf 1941613) (lf 3391859)) (node (lf 26940786663461) (lf 16040845519) (lf 1859763) (lf 15301640227))) (node (node (node (lf 2617319431) (lf 138552827412566) (lf 2617319431) (lf 2617319431)) (lf 1466419) (lf 1810525) (lf 3178785)) (node (lf 1745077) (lf 103915996946589) (lf 9445746397716005126304) (lf 3375445)) (node (lf 123705863938193) (lf 180325276237892) (lf 139104127590605) (lf 3441023)) (node (lf 483363) (lf 132505178595473) (lf 1024123) (lf 116559507521576))) (node (node (node (lf 2751537157) (lf 16912449643) (lf 2751537157) (lf 2751537157)) (lf 169328347856932) (lf 68725718491165) (lf 3506473)) (node (lf 14429905047) (lf 4228358193) (lf 1062977070778040484) (lf 3375457)) (node (lf 55528088969221) (lf 1679437) (lf 1974385) (lf 138548129792016)) (node (lf 7315365933) (lf 14698602707) (lf 141304224768189) (lf 12080472116))) (node (node (lf 11745239183) (lf 1107989974220161174) (lf 6510338139) (lf 3408183)) (node (lf 12550643867) (lf 1728707) (lf 16712081641) (lf 3539301)) (node (lf 1368103) (lf 1695823) (lf 9445818463007429755056) (lf 11274616867)) (node (lf 91277957943850287122137102) (lf 52232641372183) (lf 1720442135247568958) (lf 14227767363)))) (node (node (node (node (lf 9592613182895642705925) (lf 125358553464916) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 7583703081) (lf 136904298930389) (lf 3482023)) (node (lf 12013756563) (lf 68723570860085) (lf 1585320401457250336) (lf 3408201)) (node (lf 2214830097) (lf 5839052807) (lf 68727060930637) (lf 3187075)) (node (lf 1333088032240467976) (lf 6510223439) (lf 16712130775) (lf 1335403))) (node (node (node (lf 4765048839) (lf 131956428636256) (lf 4765048839) (lf 4765048839)) (lf 3959873587) (lf 68725718605909) (lf 3326241)) (node (lf 47832446984211) (lf 1135011022429847708) (lf 13060772240729089523746) (lf 3490133)) (node (lf 319523) (lf 180325276221448) (lf 8855504637150434525356) (lf 85771570872336)) (node (lf 1532077) (lf 132506252353681) (lf 1007675) (lf 11275165736))) (node (node (node (lf 92918464454791) (lf 16913465468) (lf 92918464454791) (lf 92918464454791)) (lf 103366241173668) (lf 139103053766869) (lf 3244331)) (node (lf 14429642887) (lf 175926021685296) (lf 15637995687) (lf 3490145)) (node (lf 88255274378863047984037892) (lf 7315497029) (lf 1657386792662171696) (lf 98966515908636)) (node (lf 15906250925) (lf 1744981) (lf 1153060609606910172) (lf 138550545711156))) (node (node (lf 13892968591) (lf 4228358203) (lf 6376087639) (lf 3522871)) (node (lf 1286173) (lf 6778626117) (lf 132506789388457) (lf 3342701)) (node (lf 10846892702916925472774) (lf 7449731143) (lf 811091) (lf 12214255651)) (node (lf 16040468655) (lf 1540282755446259734) (lf 141303956250849) (lf 15033172035))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9ce139858d04f5 0x9da13dc71d0db5 0x16dc2f948618486 0x21961e383fa90c7) (w 0x219e2e5857b07c1 0x187430f87290d7a 0xc0c26886f10de6 0x15ec2f9461f8a32)) (q (w 0x464026839a90d3 0x21ae0fd81ff0916 0x1b0a436c7270ddd 0x21c634e886f8e66) (w 0x1c92439c7330ce9 0x21de36c88758e4e 0x5e413348798b96 0x197c0af81b9059e))) (q (q (w 0x183c30586110c82 0x202320c0050c12 0x165c273487b8412 0xbc18b487d8b1a) (w 0x17042ef83f30a5a 0x15f4134487f87a6 0x1cdc33e88818be6 0x1b1c365861d0c42)) (q (w 0x1d5410e87c49107 0xd52442c05d00c2 0xfea443c48b090a 0xf1c1f248898b06) (w 0x29405980189117 0x223e3998730911b 0x33400c48918e46 0x22560348893818e)))) (q (q (q (w 0x102e205858b0821 0x172c208c8750e11 0x91c07e48978aba 0x14b43ea48998492) (w 0x177a44dc7db0fbe 0x4bc076489d8b0e 0x1b0c39986b6913f 0xf1c1fc83e31143)) (q (w 0x228e393868a87c7 0x1b5a452c7210d55 0x22a639888a78e66 0x22841f348ab893e) (w 0x189c38a8584915b 0x22be38e866c8e2b 0x1ae2458c57f099d 0x22d636c88b38e4e))) (q (q (w 0x1b7a453c8a70d85 0x22e634888b78dc2 0x22f617188bb893e 0x95a45fc8a30cd5) (w 0x1aea460c61b0cd6 0x122420648c38e3a 0x231e2bd85ee918b 0xb242f948c987f2)) (q (w 0x233639986889197 0x442467c8730d11 0x22bc12d48d1824e 0x1d9a16ec2dd0d1a) (w 0x44a469c75f016e 0x145c2f248d5824e 0x1ccc38348d7886e 0x1f2405b87e491b3))))) (q (q (q (q (w 0x1f7405b882691b7 0x237e29685e691bb 0x1f7a30ac6150c61 0x2092318c829016e) (w 0x1ac2470c7db016e 0x6e41a086610daa 0x23962cf85ae91c7 0x2322473c5a10b5d)) (q (w 0x198a1c0c381070a 0xfe21c2c1b90c32 0x61c139466390d2 0x23a62c084ce9193) (w 0xb92475c5c30395 0x1c6c31748ed8582 0x23be05887ce8c5f 0x234e46988f1815e))) (q (q (w 0x127c479c8b905c9 0x18ce30c863291eb 0x19aa47bc1d90395 0x205400c48f98e4e) (w 0x14cc2f348158f52 0x1afc370867091f7 0x23fe1f3825711fb 0x1c3c35e49018472)) (q (w 0x133c1f389038de6 0x241e45a84a0920b 0xb9a466c8cd0e61 0x160c1f44909917e) (w 0x241c1f5490b84b2 0x243637086be920f 0x243e0a281470355 0x102a488c5170bcd)))) (q (q (q (w 0x16f42f949138912 0x162c2cc8278922b 0x246623384b0922f 0xf9a48dc23704f1) (w 0x19840dc491d8b06 0x236646c87308cc3 0x24862fa891f8ac6 0x6b2491c8d90be1)) (q (w 0x3ec21a49258316 0x8b42bb40fb87b6 0x21a41fd45778a6a 0x1e443fe8892924f) (w 0x1e34449492981a2 0x169c13c48938ff2 0x51c0a487811257 0x34c0648018925b))) (q (q (w 0x233e46782e0925f 0x1ca2498c8af0e51 0x24c42e749338e3a 0x96a49ac25b1263) (w 0x24260aa821f1212 0x6249bc44f0b9d 0x173a49cc0b5014e 0x21cc391493b8b6e)) (q (w 0x16dc16485cf04ce 0x24fe23988ca927b 0xb824a0c2c904cd 0x28c00c49438d12) (w 0x233c1334945815a 0x228c39248cf8592 0x19424a4c2e1128f 0x1a324a5c66b0e4e)))))) (q (q (q (q (q (w 0x12424a6c6530e3a 0x4441c8894f8862 0x24c412949518232 0x9524a9c2ad089e) (w 0x229438049558b06 0xb2c452c54b0682 0x1cdc365866292af 0x19e433e861d0c42)) (q (w 0x198e164847b04ce 0x1cdc4acc71d0d8d 0x160c46583f912b7 0x198e23d86630afa) (w 0x1b6c4aec71d0d41 0x258624f833d12bf 0x19e639b871d0cf1 0x183a4b1c5f304ce))) (q (q (w 0x1432f89658e36 0x13640f2854092cf 0x7940d7496989aa 0x166a4b5c54103be) (w 0xae40e5496d8b8e 0xfe42c1825692df 0x189c30d86c30cd6 0x5540ce864f0ca2)) (q (w 0x25ce38e865292e3 0x5342b2819d0e16 0x25d626a84d90a2e 0x25424b7c2b312dd) (w 0x25943564977823a 0x12624b2c341000a 0x112e225887990f2 0x25e630d87250b9d)))) (q (q (q (w 0x94a4bdc8770b9d 0x15e4266497d8472 0x260623d83f892ff 0x260e35c87270d3d) (w 0x261607c84610869 0x99a4c3c53709ad 0xaec0e549898472 0x55426742b5856a)) (q (w 0x263645485f29317 0x464089828d05a9 0x185e30c8616931f 0xf8430cc57f0995) (w 0x1bbe30d86b90dde 0x13524c8c2470b35 0x1b2a4c9c3e105f6 0x265633e86cb8dc2))) (q (q (w 0x265e31386c307f1 0x72a4ccc1550339 0xb64431499b848e 0x1c8c39b849b0b9e) (w 0x1b1c313861d0dae 0x16dc1e383f90d86 0xb244c44627888e 0x267e1648962933b)) (q (w 0x12824d0c44907c9 0x1c8c2e7487790ee 0x26961e383f89347 0xb824a4c9490b9d) (w 0x26a612a89a7917e 0x126a4d5c3ab0941 0x10542d549ad92f6 0x26c61c8832c935f))))) (q (q (q (q (w 0xa9417389470b99 0x195c10f81a09367 0xeac19e86a50c42 0x25de05e8976936b) (w 0x1fc2135c99504d5 0x14842e649958cc6 0x1a924dcc2a5136f 0x195e32b86a58dc2)) (q (w 0x10324ddc55b0b99 0xec424f49bd891a 0x270618183ea937f 0x1ca24e1c30307c1) (w 0x15ec1f249c59186 0x188439486bf0b9e 0x188633686710c3a 0x183e308860f0009))) (q (q (w 0x160c30e86bb07c9 0x18842e782550e52 0xf9445089808c23 0xa942e7466d878e) (w 0x271e07b81148d77 0x1f52313c47b0c4d 0xe1438249c98606 0xe7428b85709397)) (q (w 0x1b5c39184a10b96 0xc0c3f549cd888e 0x27461af85ca939f 0x1a244e6820d05c9) (w 0x6344cd8276939b 0x1a8419b49d3828e 0x275625086db0c3a 0x194a4ebc24304bd)))) (q (q (q (w 0xa3c2cd427b84f6 0x72c4e982470ca7 0x19624ecc18d028e 0x189433f46598c4a) (w 0x276e0c281ca8cff 0x19ca4eec3ab0679 0x259c0dc46738c4a 0x277e4af84a092cf)) (q (w 0x15f44f0c62104a9 0x27961d5833693c7 0xf9232fc65f0371 0x15e426549e7938a) (w 0x1ab6356834093d3 0xac615b82b10395 0x1c941f0857b0b9d 0x1c3215bc61b0d72))) (q (q (w 0x1c9636e870d8e1e 0x27524f5c4a10aca 0xcda4eac3ab0606 0x112448349ed8606) (w 0x27c6436869e93df 0x95a4f9c21f1331 0x186c33586b9123a 0x27d643686508cd7)) (q (w 0x1a4c2b286250e25 0x27de38786a28c4b 0xf9a04fc09f0499 0x1ae41f549f99306) (w 0xa524fdc2fb0c36 0x14e426b49fd81ee 0x136417d83e693ff 0x280e2be85f29403))))))) (q (q (q (q (q (q (w 0x182630586090009 0x182e30d86b907c9 0x195230dc68b05cd 0x136442646558e1e) (w 0x126a502c14d02aa 0x9ac1fe4a078892 0x282e05e83fe9413 0x27324d5c6d91355)) (q (w 0x1814164894110e6 0x3e41aa49cd8926 0x283e3318760941b 0x1ae2508c3c71301) (w 0xbd419646b99146 0x152c16289ca9147 0x272e2f785f303e6 0x284e0e585d51321))) (q (q (w 0x232a50ac3ab1065 0x1876363861d0e6e 0x2522363c31109b1 0x173250bc5b70592) (w 0x11cc2064a19854a 0x287602788a29437 0x95450fc57d0b9d 0x28561928a149443)) (q (w 0x23a511c8a7093d 0x6fc2e3408f845e 0x27662c8851513b2 0x166a512c47b0f71) (w 0x9521eac3d50492 0x19c45104a278afa 0x108c2d84a218e5a 0x137c515c59d1453)))) (q (q (q (w 0x24403683c0945b 0x1282517c1330112 0xbec4ba4a319172 0x27b410f87d5066e) (w 0x1ccc0c4869d0f5e 0xeac33186c30f92 0x17e41e387db1302 0x5dc3e787df0fa2)) (q (w 0x107451684e10636 0x28ce26f859d0b62 0x28ca51ac12d0121 0x13c17a8147111a) (w 0x28ce26f859d0b5a 0x288a51bc0a107b9 0x1f943f88a110756 0x11243364a2388f6))) (q (q (w 0x28e634e89ec8cdb 0x1bd637086f509a1 0x167451dc41d0b61 0x284251fc4df147b) (w 0xcdc351870f0d92 0x5c2520c3030d47 0x135426c8531005a 0x213435182fb12d2)) (q (w 0x138418d81471482 0x20dc26f8a33049e 0x28140cf46a38312 0x22a502c2fb066a) (w 0x28141f34a4380c6 0x1b0c399864f0d6e 0x1f1c1e386a31422 0xbd41968343106e))))) (q (q (q (q (w 0x137c2708a3f009e 0x28cc0bb831b0312 0x27fc1ee8a128d47 0xc54018800909ae) (w 0xf742cd43138626 0x5c412380090d87 0x13642ea85390396 0x19b43b645d589aa)) (q (w 0xeac5204a05905a 0x26d2509c66d0ee2 0x2906419874b00b2 0x167426f80e90b61) (w 0x290652087b8948b 0x13c17a81471289 0x28165098a04928b 0x9c5218a41128a))) (q (q (w 0x17e41ca8389148a 0x1a8c1a183130baa 0xcb41a681770636 0x6240c68a3f009e) (w 0x137c2708a33049e 0x25160a3859d05ea 0x195e4f6865713e5 0x1ee44198a15105a)) (q (w 0x3d446a4a138636 0x24bc00c8a13140a 0x17e418985d5128a 0x63412781470d46) (w 0xe541c8834d0686 0x28fc02782f5065a 0xc6c519818909c2 0x1a8e26f859d02ee)))) (q (q (q (w 0x87c23d8971103d 0x17e418988250baa 0x1a8c414881b0f6e 0x28fc1968343069a) (w 0xbd418d814702ee 0x6240c6824f009e 0x167426f84e11466 0xc4e26f859d0b5a)) (q (w 0xcb22eac1270ee9 0x28a4189834f1476 0x137c02782f50b3a 0x1a8e11c899e8627) (w 0x193a32bc3ab0cad 0x1ee2497c6750e66 0x20ca4a2c7b10cc6 0x22540454971932a))) (q (q (w 0x1d1444ac98f00ce 0x4740908123141e 0x51c0bb86631446 0x1d2a4cac2f50636) (w 0x4840918769112a 0x267e0338090912b 0xb9410682230e96 0x4cc3a54895912a)) (q (w 0xb9415182230ed2 0x1a2444a811d119e 0xb244ce86750e66 0x51c4ca87e70472) (w 0xcb41ca83890722 0xc6c4b8804f05ea 0x16b42fc8a2902ee 0x28cc26f859d030a)))))) (q (q (q (q (q (w 0x1d1233aca3f0626 0x26d40298059146a 0xac18a48958cc6 0x1d2c416808d12ea) (w 0x206c02980590cae 0x225450a89b51452 0xc6c2ce8971043e 0xe541c4834305ea)) (q (w 0x195c2fc85748caf 0x19d40c9894503f2 0x137c18d814702ee 0xc4c51984e309c2) (w 0xbd451f832d0712 0x28ec41b4657809e 0x1fd418d81770cc6 0x195c189859d09be))) (q (q (w 0x195e15689e08627 0x962331c9a704a5 0x14642e546758c42 0x3d413886c2912b) (w 0xbd409388d512a2 0x1da415686108d87 0xd341ca89d90d86 0x16742d8841d065a)) (q (w 0x138426f804f05ea 0x111c1ef85c90926 0x28dc2cd49458626 0x44c146809f0b8e) (w 0x27324b8c2f512a2 0xd341ca8971023a 0x1f9c418832d0472 0xbd40a38177083a)))) (q (q (q (w 0x93c2e48493009e 0x11ec4a285b107be 0x138426f859d08e6 0x25c618985b709c6) (w 0x5dc51d86a30fcd 0x107419649758b6e 0x25d44a285b10722 0xc6c2ce89710c4e)) (q (w 0x16dc26f804f05ea 0x4844d649458626 0x1b0c3b3844f055a 0xd341c8839513b2) (w 0x28a42d8841d065a 0x137c02782f50b3a 0xc4c2e4849309c2 0x24e435187e48d87))) (q (q (w 0x13c17a814702ee 0x251418985b70d86 0x108c1e8840c8d47 0x206a361c8231062) (w 0x1a8c23d8a2d1476 0x1a8e26f859d128a 0x166a49cc24d12d9 0x194a4a2c2930522)) (q (w 0x24e44a281170516 0xe5406780c707ba 0x1074073832d069a 0x16740a38a2d0b62) (w 0x138426f804f05ea 0x1a8c12783130b92 0xbd420389b081cf 0x344196428b809e))))) (q (q (q (q (w 0x1a8c14580e7069e 0x202073c04f05ea 0x1a4417340818406 0xa2e25086df0dc2) (w 0x28d2196c21d05cd 0xc6c313440780a6 0x137c51487cf0626 0x39c51f87d10b3a)) (q (w 0xc4e118899e81cf 0xbd40a3888d01cd 0x16742d640e7809e 0x39e07384df09c3) (w 0x8442f788d90abd 0x33c13b46538a8e 0x1b7e2db88ca8d47 0x108c2d546e188f6))) (q (q (w 0x24e62ce85aa911b 0x46408a83951419 0x135a4b6c2f5110e 0x25d626c897186da) (w 0x16744cac4250b61 0x269e4e283e0933f 0x1bb232bc4550cad 0x160426649b18e66)) (q (w 0x173a4ecc257139b 0xab422a888b138a 0x248e491855e93c3 0xcf2472c41911c9) (w 0x26c43984a05875e 0x247e48f85ee8e63 0x16b24d8c41f0b5d 0x28362ce84f70bfe)))) (q (q (q (w 0x167427984c109d5 0x260e4c1833e941f 0x275a499c9330de1 0x36c40a4a13805a) (w 0x219445083e4942b 0x28b64f385ce9447 0x5cc12f4a3388aa 0x9e251ac1bf048a)) (q (w 0x155251bc04d009e 0x13042734a3f8726 0x290e38e870a9483 0x3b2522c7070ac5) (w 0x11544854a478086 0x1c74378490b855a 0x1c7648184ca8de3 0xfe2481c5b7123d))) (q (q (w 0x1f64443491f8d92 0x97426d48878f9a 0xf1c4e483e684bb 0x292e24484b89493) (w 0x1732496c0d71259 0xc6c2774a4d8a32 0x5dc528c543149f 0x146437a86be94a7)) (q (w 0x134449985d08d7f 0x1af4337890a8ba3 0x103c26f82788deb 0x1bca499c0d71217) (w 0x8c07646f38e1e 0x295e27985b094ab 0x13dc2d94a598b3a 0x1a8252ec5ff14b7)))))))) (q (q (q (q (q (q (q (w 0xebc19f85651486 0x1dc10546a180b2 0x290e0c682748417 0x23da52fc52d0bc1) (w 0x11427548f783f6 0x172c208856494c3 0xf844e285ca94c7 0x299e2cb825e94cb)) (q (w 0x12ea534c3af067d 0x185c0024a6b86d2 0x29b602c833e8c2f 0x462537c19104f1) (w 0x80413c4a7180ee 0x17d2539c24310c2 0x29cc0e54a75919a 0x218253bc5870b86))) (q (q (w 0x27e419d4a798b4a 0x29f6160827294f7 0x29fe10f821d0ea5 0x462349c6950d25) (w 0x2a0616982730406 0x1592541c1f904e5 0xefc0494a85875e 0x1afe35f83e6950f)) (q (w 0x288a544c4c109c9 0x150c2774a23878e 0x2a362db85f09517 0x21ea547c3031099) (w 0x11c040487b8732 0x9360a4824c8103 0xf722e3c5150b8d 0xbcc18a43dd85ee)))) (q (q (q (w 0xc5e1798316862b 0x64a18cc2f30631 0x14442aa4193828e 0x14fe287853e8aab) (w 0x5ca2a0c50f0a81 0x5140b84173828a 0x5d60a2817482e3 0x26ba548c5a110c1)) (q (w 0xa4404f49af8b3e 0x2a4e2d085ac813f 0x28fa47bc14511ed 0x141c2954a3f8a22) (w 0x14a628385288a57 0x602293c5070a4d 0x4fc0bf4181827e 0xc8e176832282ff))) (q (q (w 0x12fa2a5c5090a95 0x4f40af44bf8a16 0x1a8e2d086a282bf 0x25aa4e9c5a513a5) (w 0x4ac4b6496b8a1e 0x28d60e48a3492db 0xe0243fc35110fd 0x168c49943818902)) (q (w 0x1a8611086a09267 0x19020fec1fd10d5 0x184c0024641827a 0x1630680048c27) (w 0x6e200fc623003d 0x19740dc460d8cb6 0x188e33281f68373 0xa0a0fbc66703ed))))) (q (q (q (q (w 0x1a0c141465b8d02 0x197635483408507 0xd02332c6ab0681 0x1ac41a046678d5e) (w 0xd0635983408d03 0x10b21c3c6b5070d 0x1b9c25f442d8d9e 0x1aa637584be8d07)) (q (w 0x12fa355c6e5097d 0x1c5c2c244bf8dd2 0x161638c85848d5f 0xe1a311c7330c45) (w 0x1ccc21643878e66 0x196e393865a885b 0x7da357c7270d5d 0x1a5431641f78e1e))) (q (q (w 0x7e34a801e8c5b 0x1832141c6950505 0x1c7c32e460d8e3e 0x1a5639086fa8cbb) (w 0x6e2002c7210009 0x1c8433241b98e42 0x1aae39086aa8ccb 0x1a62324c71b0c91)) (q (w 0x1c6c34146998e36 0x199e38186668d07 0x1a6a31ec6d50c79 0x1b54309469b8daa) (w 0x1a0636a86808c27 0x18d2322c6870c89 0x1a1c32646358d0e 0x18a634386288c9b)))) (q (q (q (w 0x6231fc6870c7d 0xd2c00c4687901a 0xbde17b80188697 0x62179c2f30031) (w 0x202c00c46b18f0a 0xba617480188d67 0x6217ac2f50031 0xd1400c42f985f2)) (q (w 0xd461a88018868b 0x6235ac7b50031 0x1fe400c46cf900a 0x1b9640c80188dab) (w 0x62373c8110031 0x1f8c00c46e98ffa 0x1bee40080188dd7 0x62381c7cd0031))) (q (q (w 0x5c1aa40198eca 0x1c3e3c48354802f 0xd52006c00d06a9 0x1e8438740138026) (w 0x1a1e3d0868686ab 0x1ac204fc149013d 0x1e7c35946b18276 0xba63c382e88d67)) (q (w 0x1aa217cc14b05f1 0x50c25f46a98286 0x1aae0a186aa897f 0x1ad2341c1430d05) (w 0x1e6436746b58ef2 0x1b563c686d48d9f 0x1b9a372c7ad0dc9 0x1e4437446e78f4a)))))) (q (q (q (q (q (w 0x1bae3c086ea8dd3 0x1c0a37dc7950df5 0x1d6c00c47038efa 0x1c3e4e982728033) (w 0x276238bc34710fd 0x23a4129471982aa 0xa943ba471b82aa 0x8ec4b3471f8546)) (q (w 0x9540a98721847a 0x21b438d472784b6 0x5c40a471b91f2 0x1cce42a800d0026) (w 0x1d9606980c91029 0x19cc37889cd04a5 0x14642e6872f0e52 0x1694275478182aa))) (q (q (w 0x9a23c4c1890f0b 0x1e8639e879f8cfe 0x14fe29f81e70bc5 0x1ed605380b50d69) (w 0x1f3611185191509 0x1f8e15282ab0ebd 0x12c229fc53f0bbd 0x220c43244b18766)) (q (w 0x34c06487028ff3 0x19bc37984cc8ffb 0x5543c082530af2 0x1e063c0857d0a32) (w 0x16d427785430be1 0x16fc46548018b1e 0x202e016825e900b 0x2592406ca35048a)))) (q (q (q (w 0xcfa408c3cb0792 0x277c19f48198756 0x21fe32c81a290d7 0x23e4459891d04a9) (w 0x178c0ef88ea91d3 0x278c30848eb8bce 0x167c20a85ae8c23 0xb40f28172923b)) (q (w 0x179c2f1859304be 0x259e0bb819c92cb 0x24524e6c0530125 0xea41a0491588ee) (w 0x25c07943a38746 0x128446b8564812f 0x158c2f6849e81e7 0x274e10f82e691af))) (q (q (w 0x276628385090abd 0x277e09f813d0339 0x170424683d71309 0x1b8c38988d6930b) (w 0x1a0437e852a91af 0x2454454849a93c7 0x9a2454c43908ee 0x11dc24d4a358482)) (q (w 0x223c43483e4952b 0x126c36c86d71166 0x2a5621e8a94952f 0x2a66247848d0e65) (w 0x2a6e0d184c90ac9 0x238a54ec57d04cd 0x12642a285bf088a 0x2a7e48a85f50be6))))) (q (q (q (q (w 0x222550c5170ab9 0x1282551c07500d6 0x13343cb4aa58752 0x2202553c13d0286) (w 0x1b8c36b867f111e 0x205c28c84ca9103 0x2aa617582f11006 0x141c28685cd10ad)) (q (w 0x2ab62db8a4c9557 0x173a557c48f0815 0x38c50a4ab18b76 0x7b40f785f0942b) (w 0xbbc17583e09567 0x7ac54e8ab2956b 0xb4c10541ed83da 0x2a7628584cc8417))) (q (q (w 0x2ac20e7c1cf0ba5 0xe7c3564ab1853a 0x143428485ee956f 0xb142df85f29573) (w 0x127c1bd85ee9577 0x141c54e437b88fa 0x2af64f485cc953b 0x1b3a55fc03105e5)) (q (w 0x2b0600680170026 0x17ca0e7c1d1039d 0x51455f4ac38582 0xc6c239840a957f) (w 0x141c28584ca958b 0x2b262df85f0958f 0x2b2e34086fd0a4d 0x1982566c7050a95)))) (q (q (q (w 0x139a567c20f042e 0x1ba2568c54f031a 0x20c400b800d0026 0x127c4af833e95a7) (w 0x1a2444785f292bf 0x25364a681a095ab 0x28562d38a150819 0x238a56bc0df0815)) (q (w 0x29d41724abb9576 0x2b662e185e494eb 0x17ba56dc5c10e65 0x15343994add8a86) (w 0xa26144880c95bf 0x1742406c5c30bc1 0x17460a882a90a4a 0x26b2570c8b107c1))) (q (q (w 0x113c4d64ae38b6e 0x113c155894895cb 0x11f423b86809293 0x11f423b86ac95cf) (w 0x2bae45983e695d3 0x126a576c8b90935 0x14643774aef888e 0x21b42654af1888e)) (q (w 0x1a24439826895e7 0x1394102819295eb 0x22d41f54af789d6 0x2bee45a83e495f3) (w 0xf6417b4afd8936 0x2c062db85ee95ff 0x16ba521c2d31485 0x111c30f4b038c0a))))))) (q (q (q (q (q (q (w 0xcdc1be849e960b 0x148c2654b07873e 0x2ad43fb4b0985fe 0x197c324817e9617) (w 0xbb41758336961b 0x2c461918336961f 0x16ba589c3650e65 0x127a58ac59f083a)) (q (w 0x4845034b17875a 0x2c663578734940f 0x293258dc5fb0b5d 0x1ba58ec73510ea) (w 0x7740138371020e 0x248a1b8c08b0122 0x2c6a491c5190b6e 0x177a58fc4250b42))) (q (q (w 0x16945374b218a5a 0x2c9648683e89647 0x231620d80d11189 0x1372530c04314c1) (w 0x2a2c2fa44dd8a5e 0x126c45383fa964f 0x13c08682729653 0x2cae1e8840f081a)) (q (w 0x25e62db89790e69 0x16c2596c449152d 0x17e42d74b2f89ee 0x35c48b840e9663) (w 0x4b406680ec9667 0x1c942504b3580ba 0x21dc2e94b378ac6 0x2ce629c85e490ef)))) (q (q (q (w 0xdfc2a385bf11c5 0x223c1fc85f50be6 0x5ac26b4b3b90de 0x13dc2d64b3d8a62) (w 0x139a5a0c59d167f 0x1a8a5a1c4e501ce 0x130426b4b4585a6 0x2d2627e85ac968f)) (q (w 0x2d2e27984c109a9 0xf442074b4d8a2e 0x2d460c88a0e969f 0x126a5a4c5f91691) (w 0x13045a1498d931a 0x16b25a9c59d09e6 0x2d5e2ce8b5589e6 0xe1a5acc5450bdd))) (q (q (w 0x21bc2a2831d0702 0x22745a44381911e 0x11c08c43878a5a 0x1c741f3489d84e6) (w 0x2d3e0718b4e96b7 0xb9a30cc61907cd 0xf920e7c2a9039e 0x99a215c4290856)) (q (w 0x166a5aec13f0282 0x8e412a4b5f8982 0x1e06152878096c3 0x10c421980d10819) (w 0xf825b1c41d0b3e 0x111c55a4b659166 0x2da604d82e896cf 0x2dae23d82c91105))))) (q (q (q (q (w 0xeac5b6c4f7101d 0x27dc17582ed066e 0x2dc6437898096df 0x12d25b9c0b516d1) (w 0x26ec2f84b75825e 0x1a2c39a872305be 0x8e415286af0e2a 0xb242db82f105de)) (q (w 0x2dde2a18b529377 0x1cec4f685f51006 0x269c49d4b7993ee 0x1d8c4d3c4550556) (w 0x2dee17582ef01f2 0x2df62fd842516e9 0xbb45088b7f8ffe 0x281e23d8a069703))) (q (q (w 0x2e0443786d716fe 0x10bc21880f90ec6 0x1fda217cb7b102e 0x2ad2217c42f16e6) (w 0x10bc3fd4ab588aa 0x23f412a442f96c6 0x2dee05982e896c7 0x2dfe17582ed13c9)) (q (w 0x12da5c0c1310965 0x250a5c1c5fd077e 0x4742db82c90e2a 0x8e417882ef0966) (w 0x10bc4094943854a 0xa9438a89a2885f 0x268e17882ef0472 0x2e1617782ed07f9)))) (q (q (q (w 0x2e1e25b839d066d 0x2e2600b800d05d1 0x6ec0374b8b8766 0x12e41c78118971b) (w 0x2e3e2d1840e871f 0x2e4617882eb1315 0x2e2a5c9c1e502e1 0x26c5bd4b8b8772)) (q (w 0x2e563cf86cc96f7 0xba25cbc67304a9 0x1ae41704b99816a 0xbac17782a307d2) (w 0x1ae440587ca8d73 0x48414382c90d73 0x2e6e3b180fd0892 0x1fec35b886f1421))) (q (q (w 0xbbc176841d07c2 0x2b45cd4b9d85d6 0x10bc5cc87f705d2 0xda40064b9b8fc2) (w 0x10945be84bb0916 0x41407e4b7d8bf6 0x4ac5be4105850e 0x17ec404846b0bce)) (q (w 0x47c35c412b820a 0xb2425c83b50e8e 0x4bc21b84250916 0xa4c2f18467001a) (w 0x414095876301fa 0x1fdc5cd87ff0bf6 0x10bc3f088091732 0x3f2082c2e91026)))))) (q (q (q (q (q (w 0x41404f82910172 0x95204fc2e9085e 0x200a082c7150cd2 0x26c04f412b9386) (w 0x19bc37984ce8137 0xa5c4058b68813f 0x8dc11c85cf0f96 0x1adc48687150e5a)) (q (w 0x111c17882ef16ce 0x1fdc3ff87e10b6e 0xa1e04d881716e6 0x203a148c9f716fd) (w 0x87417242939552 0x2da64048b8a8d73 0x268c40784371286 0xcea4a1c5b71376))) (q (q (w 0x2dec3e549a393ee 0x205c14384251286 0x1f8421788130136 0x250e52c8aa8885f) (w 0x21b44098287084a 0x10bc23988cb0e6a 0x1f8404d88170b6e 0x26c52e880e8137)) (q (w 0x26e4098287084a 0x24e2143c2c90be1 0x10dc259442f89e6 0x15942e5811d073a) (w 0x1a4c384872b05ca 0x2aa437b886d0de6 0x24e640b88030a32 0x103a4ddc67304ad)))) (q (q (q (w 0x10541e880d50656 0xf9a5b9c09b0b3e 0x12243ff8b6f0d7a 0x2dcc3fb82eb05de) (w 0x107404d832b15ae 0x37c193840a8137 0x26e04d8a3c95af 0x261c5b9c31509b1)) (q (w 0x2df62ce85b096f7 0xbbc1768b6f123d 0x11ec5b7cb7d123f 0x223c49f89389717) (w 0x250c3d986ed043e 0xb242d88a5909f6 0x17fc40b880f0b6e 0x16745c587ff0bf6))) (q (q (w 0x2e662ce85ae9717 0x26c3fd87e11716 0x2e6e21287fe9717 0x167423d891f0b59) (w 0xb24134491f8ff6 0x247e48f8b9a973f 0x262a5d0c239173d 0x1ecc4018b7f13e2)) (q (w 0x13dc27d84f3101e 0x203a5d1c2f105d6 0x1b7c40b49e593ca 0x27dc39d89e50bf2) (w 0x11ec4c086c90d96 0x1fec17582ef05da 0x2e2c3f0809b123e 0x16ca04dcb8b1736))))) (q (q (q (q (w 0x18444f491f89fa 0xbbc176898093cb 0x26044ad86e09717 0xbbc17685f9102e) (w 0xcdc5b8869c9737 0xbac17782ed0756 0x7f60fe809096e3 0x1aba535ca6b0bcd)) (q (w 0x26c4094ba58472 0x3545c287fa8137 0x4c5b44b85817a 0x2e9e09784ba96d3) (w 0x20325c4c0131711 0x20245b4480d8a5a 0x20245c44b698766 0x2ea626084d89713))) (q (q (w 0x2e225b1cb6307cd 0x2e225d5c483090e 0x2ebe2458bad890a 0xda41f985910bbd) (w 0x4bc2594bb186ca 0x1ca43788aa89767 0x203c1558a591276 0x12e25dac8170bfe)) (q (w 0x2ecc21b8bb5025e 0x2ecc23384690ec6 0xfe44508ab4976b 0x205c3b188e50ff6) (w 0x119c23484a30fee 0x11cc17782ed08c6 0x21b44a148a1976a 0x205c36f873511cb)))) (q (q (q (w 0x2e9c2ff880f08e6 0x2e9c2fd8bb51142 0x87c58648a19142 0xc40387830436) (w 0x201e15489b68007 0x228640988a10fc1 0x250e11183af0ac5 0x204a4dbc1390e8e)) (q (w 0x87c49c4ab59732 0x265427984fb0f66 0x16dc1648baf0b3a 0x17ec2ff8817101e) (w 0x204c3f088a1156a 0xf0c27b84ea9143 0x44c02380750092 0x26c437812f170a))) (q (q (w 0x1a745874b0d9026 0xd34450839d161a 0x2d405382e8961b 0x12be25785ae970b) (w 0x2e143fb89f9161d 0xe7417582ef161a 0x5dc2774b0d9142 0xce435386590342)) (q (w 0x203c3a3822100b2 0x2da41da838d0712 0xbac1768b0d1712 0x2aa2586c8a1073a) (w 0x21b40d08177141e 0xce4353869f0cb2 0x203c3a3822100b2 0x2e245b483b50712))))))))) (q (q (q (q (q (q (q (q (w 0x17241ce82eb05da 0x165425784349733 0x2e6404d8b0d0b1e 0x204a04dc8131142) (w 0x4aa04dc09b0b3a 0x22cc0d08177141e 0xce4353869f0cb2 0x203c3a3822100b2)) (q (w 0x2e245b483b50712 0x10dc232845d0fee 0xe7417582ef05da 0x13bc2c7853e8257) (w 0x19640d08177141e 0x88402c83390d4e 0xe341c4880f0e8e 0xbb45c48b69076a))) (q (q (w 0xce62fd839d05d6 0x177c2b681390785 0x12d419c834d0b82 0x17ec45085ab0256) (w 0x1674409809b102e 0xe2c5d6409b9026 0x203a04dc8a10136 0x13ec2d8412b8a06)) (q (w 0x167404d87b31026 0x2d2c49c409b9026 0x205c16485b70446 0x1d1c55a85fb0952) (w 0xee41b483bb101e 0x1f84450809b06ca 0x26e40984251026 0x158219cc21f0ac5)))) (q (q (q (w 0xeac5bc44a98e1a 0xfe43fb86c90d96 0x11ec17782ed0846 0x11ec1648b6f095f) (w 0x15863f0809b0ffe 0x1b222b6c2a504a5 0x23e412942918522 0xc4a048a1829a)) (q (w 0x2b242b1857d042a 0xe3f082c90be2 0xbc4175855b0995 0x2ad627d8a3a9273) (w 0x15843fd8b0d8b3e 0x2da605787628ac3 0x262c17287cb0242 0xbc417585610f66))) (q (q (w 0x200c49c86930592 0x1c44001854316a6 0x19fc34e888f0d4a 0x2c3c34f886d0d4e) (w 0x1f8404d87ff0756 0x158645585f48007 0x16c2455c00316d9 0x2db645589398b3e)) (q (w 0x1f845b68b9b0ff5 0xc407809b0ffe 0x16b2455c8ab0b66 0x203c20e87fb1736) (w 0x22ac04d87ff0006 0xc40784f70fc2 0x1b404940038b3a 0x484170409b877a))))) (q (q (q (q (w 0x22ae0c581aa8fc3 0x204a5b6c1211351 0xf5c4de40038006 0x2dbe0bb81a0937b) (w 0x13525bcc3d70819 0x16c25c4c4d91726 0x2cac0764b938b42 0x34c2d08b4f008a)) (q (w 0x2d3e52c88129657 0x12ba5ccc0cf0005 0x159c387880f0582 0x1fec2d68b4303ca) (w 0x13cc5a584d90ffe 0x2d3c4048425083a 0x130400185a51732 0x1fec1488980895f))) (q (q (w 0xbb421084170ffe 0x12bc409429185de 0x2d3e3138816895f 0x2d3a5ccc4230b5d) (w 0x28a43fb82ed1662 0x2d3e00185a109ee 0x2e725cdc5f90b59 0x2d3c5cd8817088e)) (q (w 0x168427b8a290fee 0xc5b8880f1026 0x179415a8762969f 0x10dc22488170a2e) (w 0x21b45858b670996 0xbac40487871166 0x103a3c3c7f705e2 0x9dc2cc85b109be)))) (q (q (q (w 0x35c2d382731013 0x1a7a585c41d0006 0x203c2c88b7f0f0e 0x8042d884f71266) (w 0x107400185a704e2 0x12bc40188131616 0x1f2a3c3cb4f0ff6 0x9e412185b11746)) (q (w 0xc06b85a70f0e 0x2d3c3fd8813083a 0xc5958b848f0f 0x2d3c3fd8813083a) (w 0x2da43e547878f0e 0x1cac52682a50556 0x203c2db8aa90de6 0x12bc40185af0bfe))) (q (q (w 0x2c7c40b84250b42 0x12be00187870ffe 0x2e44554812b0f65 0x11941f9412b9006) (w 0x12be25788128f0f 0x2cca499c18904f1 0x2c2e2d38043008a 0xcec34f88e51025)) (q (w 0x239617582ed00a6 0x21bc4c0812f0ffd 0x1ffa595c2ef05da 0x2c3c2278559136e) (w 0x1a74383893b0b9a 0x23940768b2b0e46 0x2b922acc5b70b92 0x2eac07687ff023a)))))) (q (q (q (q (q (w 0x169c2068b0b08e6 0x1f8c3b185590ff6 0x2e1405b80b107da 0x16dc257830d0006) (w 0x168451442918522 0xc0c88b8487db 0x239620687fa8ab3 0x9e411b85b70e29)) (q (w 0x168455486ed0ab2 0xc17882ef1026 0x96a148c2910b92 0x28a409586f70ce6) (w 0xc0aa88130b42 0x28a2095c4c30b92 0x1ecc40985a10a06 0xa4440780030256))) (q (q (w 0x4ac05b87ca8257 0x26de15588d28257 0x4ae09583df054a 0x2aa62d084fd1451) (w 0x204a572c23704a9 0x203c09588031552 0xba2095c0030522 0x12bc01782490322)) (q (w 0x11ec47242918006 0x88c1d888bd08e6 0x9cc1608b350e8e 0x1d8c15181210522) (w 0x92405887cb05d2 0x12bc01785990486 0x2cc44078b1f0ffe 0x205c00185a10846)))) (q (q (q (w 0x16842ac82790256 0x2e12095c0031026 0x4ae001812b01a6 0xa460178a590631) (w 0xa4a2acc12b095e 0x1562149ca5914ba 0x15665c587ff084a 0xc58f84250525)) (q (w 0x203c27b8b9a8527 0x1ffc5b38b7f102e 0x168409587f70526 0x1b1443688b30006) (w 0xa4e2ac86c913ee 0xa4c3fd841d0521 0x3b2095c12b095e 0x4ac4094291823a))) (q (q (w 0x3400b86d48257 0x1b52149c8230026 0x2bfa257c0a50166 0x168c205840d0656) (w 0x28c05686d48ab3 0x169c27e8a3a8e8f 0x24f424a89628ec7 0x200e16485b7119e)) (q (w 0x97a407c1ff0aa9 0x6b245ec167048a 0x9d2467c185044e 0x16944c848e58b4a) (w 0xb3416788e292c7 0x28ee01881709323 0x1e22554c4d503c2 0xad456c4aff8982))))) (q (q (q (q (w 0xa3407e4b0f8396 0x164412e85e4851b 0xa140e5425d8b2a 0x79e2f185df03ce) (w 0x860148021034d 0x8e0168023034d 0x44a014c72104a9 0xab449b4285851a)) (q (w 0x106c205428d8b6e 0x13d457f472181ae 0x2bfe18184ce926f 0x15b609e81410ad9) (w 0x111c38a86d70931 0x1e2c1d583c708f6 0x50420e84230f1e 0xb7a595c5b70286))) (q (q (w 0x250416488730d12 0x277a599c141027e 0x2d9e32c8b4f843e 0x2da622782ab1359) (w 0x284c04c80dd0d61 0x4ec3ce82d312de 0x284c05286b096e3 0x4ec3ce82d312de)) (q (w 0x16845b882790322 0x33c548413b8486 0x76c0d3413b8276 0x1e7616086a28d63) (w 0x14644ef89f5154d 0x13cc3bb8797043e 0x17fc4fac7a309f6 0x168421289950b5e)))) (q (q (q (w 0x1e2a509c13b0f56 0x21b42678303016e 0x222a5b8c143027a 0x111c1e387150d6e) (w 0x28a420e878b0f1e 0x16840a181410b62 0x1e4c09d87ab0b6e 0x2cac5814b7f9426)) (q (w 0x1e4c5bf84f70f46 0x168409d87ab1426 0x284e06b840e8277 0x2c0e0a1813d15fd) (w 0x1e5a595c0e104f1 0x16945214b039606 0x29060c68a409487 0x2dfe1df81390121))) (q (q (w 0xfea09dc13b0f4d 0x17ec58a48c7918e 0x1e9c2ce8b1a970b 0x2e2c21287a69717) (w 0x2e4627d84e09717 0x1e8a5cec16b13fd 0x277c10f8ba389ee 0x2e443bb867b0caa)) (q (w 0x4fc4a044e189c2 0x1dfc2708bab8282 0x2c543c744e18276 0x138627087a6975b) (w 0x2d725a7cb4f0f45 0x1dda5d7c2c90cf6 0xeac2b1821f156a 0x1cf42fa847b0f1e))))))) (q (q (q (q (q (q (w 0x2ebc38689410cfe 0x2e2c3c98141027e 0xb242fc87a30b3a 0x2ad609d877f09c2) (w 0x4843408685055d 0x1a2439e82e5122a 0x250459988730cfe 0x6dc0d98141027e)) (q (w 0x1724127879b0f06 0x1dfc1648b8b0f26 0x2a9c2ad851b0276 0x13842fc87a30a8a) (w 0x2ad42a18b530f2e 0x2d720d9cb8b0f26 0xb240d986f70cfe 0x6ce3d3813b0efe))) (q (q (w 0x158a0dbc4f713e9 0xdb418a42af8756 0x13f45b8879689c3 0x167c2d785b10c0a) (w 0x19dc20e84930366 0x50409d877f1282 0x6dc2d84685827e 0x1eac34287930832)) (q (w 0x267a342c59f0366 0x6de0d987ab036e 0x50c0a083c70d5d 0x13345b386f68f07) (w 0x1eac0a1813d0a32 0x13cc3cb8ba30366 0x1e6c27d87768f37 0x16dc23d85ee8f37)))) (q (q (q (w 0x2ad639a88ca93eb 0x1dfc2db847b0f06 0x1e4c342878f0276 0x4ee0d987ab036e) (w 0x4ec0d9ca2b0f15 0x111c445413b8f36 0x4ee09d87a6836f 0x228a342c3ad0941)) (q (w 0x1e6e27387838726 0x4ec3bd88f90ad9 0x1ddc4f987968adb 0x167451484f309f6) (w 0x194409d877b027e 0x28ae3c587a70ada 0x2cce2ce84f71451 0x1e2c3d38a2b0f46))) (q (q (w 0x2eac2b686769457 0x4f40a086748adb 0x16ca33ac13b0ef6 0x16845aa4b5d884a) (w 0x2d563d3856d0efe 0x1e5c5828b3f0f45 0x16bc212879316aa 0x1e9c2d08a2b027a)) (q (w 0x29322d7c56d0efe 0x1e8c2db87150e46 0x2c160a181410bfe 0x19d63c984470ce9) (w 0x1dec15283c7160a 0x16bc51587a70276 0xa9421286748b5f 0x1e9c515813b0ef6))))) (q (q (q (q (w 0x16842d7879714ae 0x15b62b6877f0f4e 0x24422d7c67304a5 0x24dc3cb4675852e) (w 0x28ae2228aa49223 0x1c5437684f31605 0x2a960a181410b6a 0x270c3cb8a5f169d)) (q (w 0x94c14b85e3086e 0x19ec47c88b30caa 0x4f40a08bab0cee 0x26723cbc13b0ef6) (w 0x4fc2da86af0cee 0x4ec3bd81430282 0x15b43d583c70f2e 0x50c5c887768287))) (q (q (w 0x13ec2d641438f4e 0x2a4c3bf47978b42 0x2a9a582c7a70286 0xa5c2f0851709e6) (w 0x194447c886d04a6 0x1e8c10f8aa513be 0x1e5c3bb8b0509ee 0x4f40a081430efe)) (q (w 0x1e9c09d877b078e 0x95a0a1c56d0f56 0x4ec3bd813d0282 0x19bc32a89de8f2f) (w 0x2a963d1821f0f2e 0x1dfc18d83031221 0x24344ce8a1107ce 0x19a4338887310de)))) (q (q (q (w 0x1dec1e3813f0f2e 0x1e4c55287770276 0x1e9c0a185fb0bf2 0x19da0a1c56d0f56) (w 0x50409f89411182 0x50c0d9413f827a 0x230432841b389f6 0x6cc3bb821f13be)) (q (w 0x5042118b310f46 0x1e2c09d877b027a 0x16842b687ab0286 0x50c09f877e8287) (w 0x12ea09fc13b0ef6 0x16f435741438716 0x4fe09f87a68367 0x15922b6c5a51481))) (q (q (w 0x27f23bfc36106b2 0x23f41f248c1848e 0x290609f8bac9223 0x111c2db872f0b9d) (w 0x1eac3c98673054a 0x29042fc85ff0f2e 0x1d62520c13b0ef6 0x1e4c2db89530162)) (q (w 0x5042fc85ff0f56 0x1dec520878b027a 0x13dc4d747938276 0x1e3c520878b0f26) (w 0x235c1724793827e 0x19543c98b4e8f57 0x19bc12948d78cde 0xa8c4ef89538caa)))))) (q (q (q (q (q (w 0x1d6427d8777043e 0x1dec09e81410162 0x28a43c987a30276 0x4ee09f878f0b3e) (w 0x4f609f89390f1d 0x4ec3c585011605 0x1e3c20e813c8277 0x235c3bb813b027e)) (q (w 0x4ee3cb866f0de6 0x29aa09ec0310629 0x4ec3d3413f88ce 0x50617884be8277) (w 0x1aa225fc2f10d05 0xbc4355468385e2 0x12be05b84ae85e3 0x2ec2354c59d1685))) (q (q (w 0x16745af46ab86ce 0xe1e2fc83868eb3 0x1c5a3bbc4f9119d 0x141c4f1471788be) (w 0x1e2e09089488ef7 0x242a3c7c5871001 0x12041c047938b4a 0x13a42c484ec8703)) (q (w 0xe061d0838089d3 0x42e1b5836f0215 0x13b621c84450681 0x1c523cbc2391375) (w 0x2fc13186170d06 0xfe41fd8863063e 0x984001886f111e 0x1adc1f247a38276)))) (q (q (q (w 0xf1c18183050f46 0x1a0c28c854a8f47 0x75c2c283850e0a 0xc74131827f059e) (w 0x17bc55c85cb0b9e 0x1cb41fc83fb10c6 0x1adc486886f111e 0x4ec1e387a307c2)) (q (w 0x16160ae825684c7 0xc0c3d1c98307c1 0x131c53247a7878e 0x96a263c5790afe) (w 0xa5c1f2880191fa 0x233e2ef85e1086e 0x179a46bc5031735 0xdac09e490b86da))) (q (q (w 0xe1c26a84d71293 0x140c54949838a5a 0x27e04f8256935f 0x21de1d5851910ed) (w 0x6aa4efc8471581 0x2ea4f1c061030e 0x3f2520c00f000e 0x46e08c811b024e)) (q (w 0x22cc22889d107c1 0x75429449d190ea 0x7562bf84cf0996 0x200e11c82a51005) (w 0x17920a1c1430969 0x7c42b14a6588d6 0x15ec5ac4a6b83d6 0x158c0e8877a954b))))) (q (q (q (q (w 0x2bd416f4aa78aba 0x2e62560c2c90472 0xec0624af58c0a 0x102a581c26904ce) (w 0x1562582c041008a 0x14744714b3f81b2 0x4ec26784cd06be 0x16f423f85ee9687)) (q (w 0x11fc24088e2969f 0x1a4c16f4b558276 0xd6424d4b598e5e 0x17e42d54359893e) (w 0x4ec4e54b5f8b3e 0x2a7e09d8a9e9397 0x1822393c13b0e4d 0x4ec00246098276))) (q (q (w 0x204609d8810800b 0x183a30bc13b0c2d 0x4ec309460f8276 0x198609d86608c27) (w 0x197a1c2c13b0709 0x4ec306465f8276 0x6e609d81b88c1b 0x238a55dc13b1575)) (q (w 0x4ec56748e38276 0x2cee09d8b3a959f 0xa24c8c13b1321 0x14045c940298276) (w 0x2d9e2cf8b308277 0x2dc621184171069 0x6b25c5c0a31029 0x132a5cdc061030e)))) (q (q (q (w 0x206a5d1c8e305fe 0x17e44124bab883a 0x108c4124bad9052 0x26be2fc89ae975f) (w 0x2ec605180ad1029 0x192e309864b02fd 0x9e25d5cb711755 0x13d42734bb590fa)) (q (w 0x1d5a5dbc4c10312 0x12042fa4bb9875a 0x2ef61d589209777 0x2efe23a843915f9) (w 0x3b25e0c47b0be9 0x2b43b2881500c2 0x3400986fa9787 0xd025e2c83d002e))) (q (q (w 0xb0c5674bc78c2e 0xcda5e4c2e105ce 0x242a5e5c39f063a 0x55412b490b86d6) (w 0x6b401281a8979b 0x6a62c985de804b 0x195e4f0857d0cad 0x13a44edc14713b5)) (q (w 0x9dc0c1899a979f 0x9520c1c5a104e6 0xbf45e3499b8546 0x24ce2d2893297a3) (w 0x293a5e9c5a11661 0x14542f04a4f82ee 0x16945db4bd58a1e 0x2f6602288a297af)))))))) (q (q (q (q (q (q (q (w 0x13925edc1550345 0x144c28884e7009e 0x16dc23d826297bb 0x2f8604c80ec97bf) (w 0x68a5f1c52111c5 0x254e0aa823912a6 0x282e13e831b1415 0x113c41180b10edd)) (q (w 0x14642db8879088e 0xd3c1a4835313be 0x21e602c8bda86a7 0x28ee26b8a3b09a9) (w 0x1a1a5f2c0bf07f5 0x46a5f3c0a50166 0x46e007804d0092 0x15ba523c04b148d))) (q (q (w 0x1aa441e85ff077e 0x2fa6289850f0a22 0x21525f5c0d701d9 0x70411a823317d2) (w 0x13dc42a4233838e 0x71c0e082350466 0x8ce27d88548383 0x144411986a910a9)) (q (w 0x8ce41e81c10a26 0x97a5f4c31b13d9 0x10644514bed846e 0x13ec5ee84e50b62) (w 0xd3c28888550b3a 0x70611981c10a26 0x9ca119c9170819 0x75c2664bdd819e)))) (q (q (q (w 0xa841c241d783a6 0x22fc16f4bef8532 0x1a2c47c8b6097e3 0x9e25f9c2c905be) (w 0x2bc15f4bf5819e 0x169c46242bf84be 0x28c34348c587a2 0x16362c6825e8d0f)) (q (w 0xb925f6c14d17d9 0x10745c94bf78592 0x264e459899297f3 0x2fee28985110d51) (w 0x1cf433982a516c1 0x2fec4cf883c97fb 0xeac23d8498933f 0x132c4f8833697f7))) (q (q (w 0x267c27d87c093e3 0x214427b899e8f83 0x2bb657682e690a3 0x195432c868f0f55) (w 0x5dc4f987d88f57 0x1fbc06782731522 0x21443e082c10592 0x1b0c5f4840a8fdf)) (q (w 0x20c44ae841d01a2 0xb94239847b0d1a 0x211c2ce87ef11ea 0x1f0410f83ab0f56) (w 0x1b0e4cf84f310a2 0x14743d5c51b11c5 0x1a1e52a86868fdf 0x228c2778193019e))))) (q (q (q (q (w 0xd3c0e38511166a 0x27343d341c78a26 0x177c41184370212 0x71c2d4842317aa) (w 0x70428785151062 0xf043e08195133e 0xd3c24985570692 0x1d4408e88510756)) (q (w 0x1b0c090876f0246 0x2cd434341c18b3a 0x1d4408e841d01a2 0x1b0c090876f0246) (w 0xd4c0e08858838f 0x11ec42883ab108e 0x267c27981c71062 0x220c44487a08383))) (q (q (w 0x131c26541c78dbe 0x270a1a4c61f0de2 0xd4e2e5834f938a 0x1a843a88b3517cd) (w 0x146405b88230606 0x1e043ec884710b2 0x211c2128b1b10b2 0x1f0442881c1107a)) (q (w 0x131e52a85588383 0x1592287c12f01a2 0x16740e04511874e 0x94a0e0c99f09e6) (w 0x2d64526451382aa 0x187e18183e68a2b 0x94a343c14d09b5 0x1a6419146c38476)))) (q (q (q (w 0x1dbe30686f88ea3 0x1e860a882170345 0x1f060ab830b099d 0x1f6632f817b0c1d) (w 0xb7a411c21f0ac9 0xe8c24f4831843e 0x211e22284a0907b 0x5fc428c1b90c8d)) (q (w 0xb2c162866090b3 0x22261e389d09107 0x12820e0c1c110a9 0x30430748558242) (w 0xb7c0cb898891eb 0x267e21380ec832f 0x22c64e183031161 0x19824e6c1230d71))) (q (q (w 0x2f563408a9182a2 0x2f9e1c183790ac5 0x2a605c80a90d9d 0x12041fc837f1601) (w 0x199c36984588173 0x1b4e1e3861e8ccf 0x187a5f4c5250b99 0x7ac0c04bff9166)) (q (w 0x67a600c19f0346 0x16d42f7403f807e 0x16ec2e64c038bca 0x301e2ae884e980b) (w 0x30261a0831f0c2d 0x302e283850d1431 0x30360aa82a304b5 0x303e150815904b5)))))) (q (q (q (q (q (w 0x1bea5f4c2a917d1 0x304e0c88c11814a 0x2f1a60ac23f0cc1 0x1c5260bc305063a) (w 0x70453b42818502 0x30660c884ea94ef 0x161c2da8ac304ed 0x53c150825a9587)) (q (w 0x307619881a09837 0xdfc60fc5bd0681 0x1902610c5f50be6 0x53e0aa8239029e) (w 0x17ca611c07500a1 0x1972612c5bf04fe 0xd7422c86d1063a 0x11661b0852a86bb))) (q (q (w 0x1b46228843f0d59 0x305a14fc29f0d85 0xfa361c2fd063e 0xd40cf403f8072) (w 0xfe01f83fd0076 0x199a60bc35f0ac9 0x1dfe5f384290efe 0x2f9e1d18c170681)) (q (w 0x1bea128c2510e29 0x163c26a4c1781a6 0x30a627884d4984f 0x5c251ac0bf1469) (w 0xde419b4c2b8a72 0x30a62608c2886f3 0x1c3a0e5c1c10395 0x70415a470f8382)))) (q (q (q (w 0xac60e082b0856b 0x25b24b4c1c112d1 0x70447b496d8382 0x25be0e0896e91ef) (w 0x23aa006c1c10019 0x70400948eb8382 0x5e0e080168027 0x2c3a0f3c1c103cd)) (q (w 0x7040c14b0f8382 0x2f3e0e08bce8307 0x1c520e0c1c113b5 0x8fc1404715847e) (w 0x276e0648c168503 0x1b0a2ddc5bb0e29 0x3438147158256 0x30b625f86d0982f))) (q (q (w 0x82a617c2c70cc1 0x30c60c682290a9e 0x2a42619c0170dc9 0xdf41bc4a918c26) (w 0x5c0098c1686f3 0x1f4142811886fb 0x14742b24285819a 0x13d45d44c178436)) (q (w 0x340098c329753 0xa6415086609867 0xf8426189c8986b 0x30418f83fc986f) (w 0x49c097876a9873 0x49c096873e9877 0x30fe15a85e6987b 0x1342620c1270eb9))))) (q (q (q (q (w 0x59c5d44c438a32 0x232606988c8988b 0x311e113822d0395 0x312616982d10395) (w 0x1eba4cfc061133d 0x26fa625c75d015e 0x56412949bf8246 0x150c4a141598542)) (q (w 0x313e4a18124989b 0x1e22628c30b178d 0x5fa629c9330b2e 0x16945394c5583e2) (w 0x2f461828bd098af 0x2f42326c64d02fd 0x151c2f84c5985d6 0x31766248bdc98b7))) (q (q (w 0x23244eb81611891 0x13d40d54c5f92de 0x4462f4c618316 0x6ce34181b298bf) (w 0x169449b8a3f176d 0x318e2bc85f2976f 0x31962fe83b3096d 0x271e62489c70395)) (q (w 0x157a559cab305bd 0x5244994c678a8e 0x314e27c8c5298d3 0x2c8427f852d184d) (w 0x2e6c16888f6984f 0x57a635c8c913c6 0x57e12b825503a6 0x74e4c48c550be9)))) (q (q (q (w 0xc0c5e886170365 0x12045e841b3860a 0x262462a85f698db 0x30de4618c3698ab) (w 0x13ec3cdc79b09d5 0x31c651f84e698df 0x1b92392c7250ac5 0x32606980c9163e)) (q (w 0x31ce1398207147d 0x27164e189c51129 0x2bee503844915f5 0x1ac42c64c75878e) (w 0x61c13c8c4902c2 0x29440a80611192 0x1ea412180cf0166 0x16dc1558a328b1b))) (q (q (w 0x2f1458f8c328d63 0xd141a58c750d62 0x2cc052801906a2 0x9e40a38187078e) (w 0x16342d08243019e 0x2f640d6458d815e 0xe4c0e5822d1467 0x21f43c48207147e)) (q (w 0x91c2cb827309f6 0xfd45e2c5a104f2 0x33c2c687dd0efa 0x22cc4d5458d8312) (w 0x31de5bb85ee9357 0x115463cc34f1275 0x33440a4c7b8556 0x1dca63fc0c718fb))))))) (q (q (q (q (q (q (w 0xf1c0578c8198f6 0xed41dd87329907 0x1a160918684990b 0x23ea643c3bf0975) (w 0x121403b873312de 0x17f41df83130916 0x1ba189c7a91706 0x24404480210776)) (q (w 0xae403b8225030a 0x5840e0402192de 0x164c2e1878f04be 0x17c42a3817e82c3) (w 0x132c2c0857904de 0x840b085e50a2e 0xc6c35682c90c92 0x30e41fe886506f2))) (q (q (w 0x21bc44789f70de6 0x1b0435b86bd0cfe 0x6541e3830307ce 0x216c0e0c8410f52) (w 0x47c3aa80670626 0x2bc3b984530882 0x10dc420885f023a 0x1e3e24587328627)) (q (w 0x205247dc3090ccd 0x1ddc0328061014a 0x31923bbc7a912de 0x14cc3998b838916) (w 0x1ddc2f185e70b82 0x1a2a632c12f0bfa 0xb8c1e38c8995d6 0x7d44a14c8b8592)))) (q (q (q (w 0xe04386808511c6 0x1b0435b86bd0c5a 0xa9c14d810307ce 0xf1c1d782231916) (w 0x702042c44108a6 0xc0c042875500ce 0x216c3b9844108a6 0x210421b812f18ca)) (q (w 0x40e42f8313015e 0x89447584a7131d 0xeec5c6898e8383 0x7040488089094a) (w 0x2cc40a80750042 0x1ea4033889f014a 0x217a010c12f015e 0x14cc39941c18eee))) (q (q (w 0x7042f185e70b82 0x4bc42f85fd1706 0x704042885a8383 0xc0c0108755023e) (w 0x40c05e80af0ee6 0x217c3f98003086e 0x69412f40859082 0x15d42748777048a)) (q (w 0x13e42a68577179e 0x1adc43783fd0636 0x119c39983b31386 0xf1c2fe8c6508ba) (w 0x840598c7e8207 0x11fc2a387aa834b 0x250c2b282a70536 0xe0438682e310ca))))) (q (q (q (q (w 0x1adc35e869310de 0xf1c4e183af0d82 0x7d61648223023e 0x2bc0d287730eaa) (w 0x40c42d87f30006 0xed403c8370834b 0x1ccc0fa875500ce 0x11ac22e84670ee6)) (q (w 0xc081885b034a 0x2052081c12f0fe6 0x69605280b3050a 0x117423387330916) (w 0x4bc05781c103eb 0x5842f241c190be 0xcdc14b85170636 0x88c1d782e30aca))) (q (q (w 0x843aa82c9023e 0x216c05787730fe6 0x2f405781c103ea 0x223c4fb870d0206) (w 0x1b0435b86bd0d26 0xf1c09783031386 0x86042884110be 0x1dca042c9ab1385)) (q (w 0x2192081c0af18ea 0x820b0c47b16d6 0x193427640218206 0x280c2a2854704de) (w 0x320c01041c18bea 0x18463040218b1a 0x1ac2112c81503eb 0x1ac43b9426f878e)))) (q (q (q (w 0xdc602f8aa28627 0x892252c5fd1641 0x212c05281670166 0x14b427f84d6844b) (w 0x15d629c81ca894f 0x72a316c1fb0231 0xdac18a464d93fe 0x86010822486d7)) (q (w 0x25bc45e8a670c99 0x8960d581af03f2 0x1d821a7c34f0b9d 0x1fd41e380af18f6) (w 0x184066889e8c9b 0x29405980190eef 0x1eae21283c718f6 0x16ca45ec5030b61))) (q (q (w 0x1b924d5c5030bfe 0x1eac05280b30eee 0x1dde0108425015e 0x19323d5c9e91129) (w 0x111c5ef464d8b1a 0x27a463d876a93d3 0x1cb43d54a67878e 0x146435e890d0de6)) (q (w 0x2bc53347ab9386 0x1b92326c64d0eee 0x212533c06500c2 0x1b6450340858242) (w 0x2a8e22489c31166 0x193442180af0eea 0x1b3a326c3c70eee 0xdb42a04777818e)))))) (q (q (q (q (q (w 0x1baa5c6c4d909ae 0x59c05280b303ea 0x1ac43b641f58fd6 0x138426b4bcf878e) (w 0x26542c484d917bf 0x31961ef8bcf0a02 0xf1c4f486b10ed5 0x2bc0fa80b318ca)) (q (w 0x7d62c680210c9a 0x2bc0fa8167179d 0x318437241f58c9a 0x59c0528a670166) (w 0x7d632681f5109a 0x212326c4251635 0x1fa43f880858892 0x265c3764a678ec2))) (q (q (w 0x177c1b48ba6932f 0x1674326453f8a7e 0xbe440784e49637 0x6ac0c582f50696) (w 0x16c4075890f035e 0x2cc05288d709f6 0x1a4c3894ba78b3a 0x109427d85b2979f)) (q (w 0x2bc5334c618bf6 0x299e46b864d078e 0x31962f8854309cd 0x1dc2641c8b51385) (w 0x305a551c3c71546 0x1bb44368b3b0e12 0x305e45a8bfa8ddb 0x62c6324c8b9386)))) (q (q (q (w 0x2b72632c6fb0592 0x13ec63286a908f6 0x15e425e86b7111e 0xf1c181890507ce) (w 0x2942ce8b1b14ce 0x7d45d38165029a 0x26020b2c58d0042 0x229e4248bfb114e)) (q (w 0x2fc4598bd107d5 0x48459486d91152 0xc7c23d8bfb0592 0xf1c22488a7063a) (w 0x1db2453c8d71092 0x20e445388a9815e 0x5943f5859d0c9a 0x7d4010858d0006))) (q (q (w 0x59c487822482cb 0x229e4c38314844b 0x19403082f916f5 0x14040b380a5044a) (w 0x7d401083df02ca 0x1b042c0879e8043 0x7d633b826882cb 0x13823cfc4fb16f9)) (q (w 0x138626c84d7005e 0x2c64564490f8b12 0x218a4c3c5bf047e 0x5340d54a678596) (w 0xdc611583709593 0x1c0a56ec51f17c5 0x1844554b19818e 0x28c35f8703029a))))) (q (q (q (q (w 0x13ec63d875f015a 0x1f4c21289ab0fb6 0x27243ea87dd078e 0x842c687c913d2) (w 0x296235fc0210fbe 0x27a43e948ab884a 0x1f7c2c687c91156 0x1afe01087dd0d7e)) (q (w 0xb9238ec71d07c1 0x318435f4b29979e 0x7025bdc0210fba 0xeac16489ed063e) (w 0x270c2ce88d70fb6 0x19fc45989f70e76 0x1b3436286c90d96 0xc0ca83c710ca))) (q (q (w 0x1f7435f858d0f92 0x2dec3e9847b0faa 0x15e45a141c18042 0x232c0da81b102b6) (w 0x292435b888f1676 0x30405f84ed0c2e 0xeac21c86ed0382 0x1f4c22282c908f6)) (q (w 0x843ea87c916f6 0x56e1e3858d0006 0x6d61c0869d1795 0x1f6c0da815b1915) (w 0x1afc1e3859d11ae 0x1f545bd87d30fba 0xdaa0adc0211392 0x162425384d502d2)))) (q (q (q (w 0x1f6c44d83871692 0x70628084c30b92 0x10e45a98543154d 0x1c3436b8bfb088a) (w 0x130c3ee86c910de 0x1d0a0dac1b50756 0x263c5de812d0446 0x15541cb83990592)) (q (w 0x283c5a981850a86 0x2844432831b017a 0x1f740e085570f92 0x2a820c2c47b07be) (w 0xdae5a98b4b0a86 0x1b240da870d05f6 0xeac2e48003030a 0x56c1ef87dd0382))) (q (q (w 0x2dec3e986bf0b1a 0xc0c3d540218042 0xf840b284ce82b7 0x61618a896882cb) (w 0x270a0dac4251355 0xc0c38e41c1921a 0x1174233837c894f 0x2e6c01288148b1b)) (q (w 0x3174499822d0492 0x1afe0c487a9019e 0xb241348aeb0ced 0x1afc3f986ed8472) (w 0x311c519471d878e 0x314c123887d0726 0x24023d5c1891266 0x226e368860f02ba)))))))))) (q (q (q (q (w 0xc7436f895b1349 0x30444d88d78902 0x1eac3f9889b817e 0xc0c1a7871d017a) (w 0x1ea440983c707ea 0x8415285b709f2 0xf1c376471d9096 0xc0c1e3889a8ddb)) (q (w 0x226e1658ab28f57 0x96c607815d0052 0x1a2c39a86c10ce6 0xf9a4adc3e711d2) (w 0x29344d5c7291186 0x2d6a519c3c70606 0xc0c5198aa18af2 0xa94519c519078e))) (q (q (w 0x2d6a559c021154f 0x2acc42d4b7b8606 0x1c7642f884b0e3a 0xfe2559c21518cd) (w 0xa45aa88e30642 0xc8612a823b1566 0x2f125bec4250f3d 0x94435b4b9b8312)) (q (w 0x1c72128c3e7120a 0x156c50c471d96fa 0x278c0b18c48974f 0x28c05688151192) (w 0x16dc4f087730f52 0x1c74010860109fe 0x12fc3564bc590be 0xbf4240847f0d5e)))) (q (q (q (w 0x9a437687f90cee 0xb242db8239078e 0x1b7c63683e68d5b 0x19a4338888f121a) (w 0x2fc3088255087e 0x1bb61e386ad0182 0x130c11c82a51026 0xa943764bcf8042)) (q (w 0x22bc38546ed8472 0x2f145e787f2915f 0x31ba5e2c71d10be 0x16842608bcf8312) (w 0x314e2128b9297c7 0x2f120c1cc490305 0x180c38ec71d1156 0x19dc45081ae8c07))) (q (q (w 0x1945608269041a 0x1fa437d82390592 0x27a463c87ea835f 0x228622382a5078e) (w 0x33c06680c7035e 0x2f401082a50a06 0x31e301871d0c0a 0x6be1fa87951735)) (q (w 0xa941e389e71275 0x840d789e7888e 0x94c26285cc9583 0x131647c88750d5e) (w 0x9a4357c7ab069d 0x16dc16484c50cee 0xf1c3f488390472 0x3d5c12b054a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,15975186632399147565061),(16,761166616981053492),(17,96768366002309),(18,1044931881915957381),(20,6247244621162532862840330510188548),(31,103374078441400680801665031),(64,113260906021007),(66,4169419077552741957661),(71,72845455256526777146785932),(75,1270064574820999191),(77,72845344589573134576918664),(79,3726683693039764258852),(84,1026920231379976292),(92,14094852772111974023247),(99,5213203258833286528256039849746517),(100,9187491959238963527804),(115,136902553690209),(121,61151627840759840220177419432091844640),(125,9224371956933029240979),(129,1116992219900469333),(130,4501446951832616607794),(133,7564052382712339865754),(141,8191336262859966857351),(149,67),(157,1121522215793647785),(158,116561924366501),(159,77380587521266241387331744),(160,27112800355),(161,9445746396616225054880),(167,421967748591690496340153399992239440052228),(172,1387164214124494893),(173,4612194980716792684626),(175,93098061459254595981475844),(176,436896998315450390),(178,59152694563605385090681321257835986966),(184,810742502202318980),(185,1026915284316102788),(186,1026919682631049348),(191,1324083581899038726),(192,1324087980348203014),(193,9187302802008508219542),(194,623994323909329235074583462020),(201,819750800968704134),(203,792375319181330021054232731685),(210,74961592152374266240958620),(212,1153060608667254963),(215,75263897236607338613047383),(217,69288159426181319487995488216899796998),(218,136905372737705),(219,1531292599292977237),(220,1769972931565568044),(224,1932099771653857362),(227,4612109404625277739030),(229,102266259734690),(231,14020966716625668907040),(233,7748648080278811046532806208716806),(234,901327947572999531092253442116),(235,1603336999258267693),(243,77380587633858430155210914),(246,1720545485649223727),(250,1873531533537984534),(251,128452426897000134244352014),(254,4564057206446336809721012212007047),(261,8781474434586324025489),(274,9335097462316812542088),(281,74357129233564150579642518),(294,837769598330101906),(296,302087898578522745961986891829),(302,76473265985273361317003445),(305,37783433291900095187034167),(309,1544764912113598486),(311,68725315903517),(313,104465886920854),(317,2892073),(320,15237452002731642806327),(321,130870721258093759498174490),(322,67103426701361150826791047),(323,210014909087799),(324,1130528863346401448),(325,3579082725449863135264),(326,1711436584387518493),(328,118757323243553),(329,981901280825409620),(335,1387177408666705956),(343,1657386792662081584),(344,851279847053607069),(346,1139514621251829917),(347,15385147558010427047996),(351,9297996782198054027428),(366,2287666510257906286624),(372,80273342496835),(376,26374602851),(377,887298196832829572),(378,896305396087570564),(379,950348591616016516),(380,124804368744580),(393,1116978477884153938),(394,116561924366468),(395,125358017388676),(396,125358554259588),(400,2256089379072458247671270724044489900942815227891948027908),(401,1468220762757849094),(406,1441184868859117585),(412,1657386792661942313),(416,15053020595190753755202),(418,923326993851793540),(420,1042383296179603753576398757956),(421,932334193106534532),(423,37783433323425292444385340),(424,986377388634980484),(425,37783433354955438108090450),(426,119860593524899),(428,1585320401457225760),(430,20605184107796781495978786224519790620),(437,111230362914526665821134928),(440,6383334645811997974663),(444,180326282944580),(445,14094897806459651350560),(446,981897982156111924),(448,227056735150159),(450,1842030525603495980),(451,1139547611097506012),(455,633893310382795283698187239574),(465,123314603042287727034376258),(490,9224480046622218576019),(494,981902380739747986),(497,3468402264857574424644),(502,136904768659639),(515,936845489248256009),(517,999917878962077846),(520,3121521),(533,186923352809557),(534,124826092304153396034289690),(535,140754200338648),(549,37783433354953239219011661),(556,13429788191944442880044),(594,9335178533710396661980),(595,3984951637365872042066),(596,15680241429891399680048),(599,12147802196),(600,77380144799411771899838671),(607,26643038307),(610,1032479776197330569059077890098),(611,8191327264454925877398),(622,8892375604549394137252),(624,1044961022799675556),(628,130857454583974),(630,123314344747336099095494722),(647,1013431976446320802),(648,1657386792527700016),(649,11363649245956354228265),(650,37783433377473434231472176),(659,13429734148748914294828),(660,13429788193594314162220),(661,13429788191944442740780),(671,633901773896658352168423358680),(672,1135039063399170220),(677,1648379043718479918),(682,131957436039342),(684,8191327264454925795460),(688,4058720597062372016160),(694,1071984270032429231),(698,9335119980315284979874),(699,77380587593332631719485609),(706,1387164214124494853),(710,9335065932723052249140),(727,1950091627557437476),(733,15237573608719084118071),(739,138555311210682),(744,37783433323425291303231529),(746,138549270642716),(769,77682782186238697523568725),(772,1751936540138848260),(773,229254349103186),(774,1751958533056086060),(775,1787965337157812228),(776,563000536660934709),(777,1823994134176776196),(778,3318039),(779,1842008532686258180),(780,13135613063734913310788),(781,228702445502496),(782,188574432215095),(783,186923755413586),(784,1391681010508931132),(785,124825649438156246720233486),(786,1445717610041311280),(787,563003285574426694),(788,3350793),(790,8191151602079091572878),(791,3252503),(792,138546787287092),(793,3350807),(794,3350811),(798,3318049),(799,3350817),(800,3456759802112509794809503356636015011421011972),(802,3350821),(804,3252519),(805,19948973304261589440970756),(806,139104933036257),(809,4501514520122959978537),(810,3481897),(811,562997787881807901),(812,3547433),(813,126035017979635242799349786),(814,14352044320389790793794),(815,1783483730447679532),(816,1819512527466643500),(817,2287666510258040504352),(818,14499618272979467206722),(819,2515281263158786803703400460992540),(821,1878047778421514276),(822,436896998315573277),(825,3547445),(826,1153060607592603709),(828,3137847),(831,3547447),(832,14942340130748496445506),(833,27381235811),(834,193520556802065),(835,1062975421309026341),(841,3547457),(842,3219821),(844,3252551),(845,3318087),(848,508966136084504593),(849,136901949841586),(850,3514697),(852,1121527164670066785),(853,9445872495206566863053),(854,2535563673971142910288495756353558),(855,1393962650317541047263516188423488873328713751),(856,68725181661213),(857,80273342496875),(858,756685010740740136),(860,1441185968370745361),(861,1711436586065559605),(863,1117025214309785769),(865,262470492369558261266127536146),(867,8560320698775009263749),(869,3514711),(871,1026900988382969956),(872,119688268305299409180672066),(873,186923755429973),(874,954843394345042004),(879,210015110283319),(880,1720443783642538039),(882,1134987379439861884),(883,1080944183911415920),(884,963850593599782998),(885,819735405523927094),(886,309517050045305531041076142133),(887,15385071001765033975876),(888,3449189),(889,3481957),(890,128150748948012475185659933),(893,1008886589873487968),(897,810728206269186100),(902,3481969),(903,104465886970006),(906,32039855025580842439712786),(907,9445872508950864920789),(908,13135468948546837192745),(909,15385039458423552778281),(910,77682782082655906094047317),(911,138548934582325),(912,1013431976379072695),(914,1589832798251384880),(915,6247244621162532862840330510475270),(920,3137893),(921,136354073264332),(931,116558769733716),(936,1787976336301154310),(940,1126036811409932466),(945,1121528813736091831),(946,136351724003460),(951,1643872141999194156),(955,1026903737162039396),(957,307042076661112988414421516332),(959,61147003104703471915626179280941482012),(960,563012082606710825),(961,131406002446470),(962,1044959371652948134),(963,9335065929974743187652),(964,1044959371652948137),(965,563017030140674077),(967,1117016417613070540),(969,70427898954381372840886422),(971,238047958835236),(973,9076843043637825945734),(974,136901480038463),(975,16711876777),(976,1333121018059104264),(977,3394583760616229994504),(979,3726656681889508229128),(981,4624944041780917662941525836472373),(986,117109263745064),(992,13134536697925339521029),(998,1657393389933207569),(1004,17613609726801645310645872814238875652),(1008,1441205211233746973),(1009,98966516506685),(1015,2292182188181463838263381710028846),(1020,3468379745758382317590),(1022,824257697989820468),(1024,187470759501860),(1025,563003283426680870),(1026,210013029621815),(1027,1711436586065731629),(1028,616568496471987494822306177174),(1029,103366241173637),(1030,9445872508951535780027),(1031,131957436039345),(1032,262468981064678267941168398340),(1034,136349240836228),(1036,1477242806694608904),(1041,1657386792527724585),(1048,1441214007326769193),(1054,8276094662233603991441755060322336),(1059,12986944723789992796192),(1064,1328620168083259436),(1066,1585320401323032605),(1068,32038674249289998237229062),(1072,1107989974220185750),(1073,210015110283326),(1074,1540282755446382614),(1075,114860497212369227316109380),(1076,210013029818430),(1077,3579082725450399875080),(1078,3416421),(1079,3383639),(1080,2810185),(1081,3383607),(1082,3416445),(1083,37783101282034714921107488),(1084,10920927384338698674193),(1085,131401304367238),(1086,130857454428326),(1087,1950085029682249736),(1088,1589822349669490710),(1089,222108462866476),(1090,136348636864561),(1091,1013432525396541492),(1092,15385147574503235821645),(1093,186923151450197),(1094,1153058410315186389),(1095,3383679),(1096,3137917),(1097,116558367064148),(1098,14020088513050473963612),(1099,37783433377478385121067088),(1100,981885336094474395),(1101,1720550987703746607),(1102,8191210153272293900423),(1103,123709554868360),(1104,68915486895879978809466933),(1105,117661570228358),(1106,277332120402534598015944507438),(1107,626467786025566783427304521860),(1108,125356473090076),(1109,16711983329),(1110,188571949088836),(1111,3023157),(1112,13135613059886018633764),(1113,3416405),(1114,2892117),(1115,3514721),(1116,2892097),(1117,1445708813008764960),(1118,1121531563320475817),(1119,2629941),(1120,9224227824150620070045),(1121,3449173),(1122,123709488275639),(1123,14094852763866106617878),(1124,104465886945415),(1125,210014908956727),(1126,3137857),(1127,633901773896640259145234554916),(1128,855770251199168654),(1129,5637570588),(1130,999885439275024526),(1131,562997787882020919),(1132,3137905),(1133,100061195714612),(1134,16643686452),(1135,9445872508951536042172),(1136,131948912214068),(1137,262470492037476332793191841836),(1138,104465887019174),(1139,140754200232119),(1140,1878047778421571637),(1141,77380587498732848208527522),(1142,175934678630432),(1143,98966583279668),(1144,10536779828),(1145,194067963445280),(1146,119989097627488584571437060),(1147,105015844151461),(1148,3416373),(1149,168797668312490710580357389383408701423644),(1150,2793781),(1151,3136315825087020679204),(1152,3136315825087154921508),(1153,4612194985664729186352),(1154,3726683702387559399460),(1155,3579082728199984545824),(1156,4169419057209629024288),(1157,1153060606586691772),(1158,3514709),(1159,1112516666679001252),(1160,169880721203282),(1161,1013428677844189334),(1162,210013231210558),(1163,116010759012502),(1164,77380587521269540660576461),(1165,1107986124788383795),(1166,140754200223957),(1167,1153058409979617496),(1168,4169459608299785142320),(1169,4612194985665198800944),(1170,1044931881915711623),(1171,14094852755069543628822),(1172,10134519894),(1173,968374537145335958),(1174,118209782243382),(1175,2548009),(1176,1391681012522254396),(1177,100617260703894),(1178,4612235508163488948260),(1179,125907370434729),(1180,136904768684247),(1181,208915598639164),(1182,4612100382582146220070),(1183,210021687181367),(1184,170427993702438),(1185,202317723713553),(1186,1108009767241474203),(1187,3121473),(1188,121510263562405),(1189,2531625),(1190,1445681871416770568),(1191,1008928926440472731),(1192,67707742001203571661652110),(1193,30527590802285351592599560),(1194,169330361204789),(1195,277332120402534598015944507455),(1196,3449175),(1197,20272877121227534773733931628435513350),(1198,3449161),(1199,3579091732649654616072),(1200,3579091732649788833800),(1201,1126024165750956215),(1202,77380587534779238151790760),(1203,1333157302144147492),(1204,76171182117838041390874820),(1205,76171182140357687318487176),(1206,8301953676907440742550),(1207,1139514621721690274),(1208,8560320698774472663204),(1209,3449129),(1210,1044961022799618212),(1211,67707742001203570452733975),(1212,210564866080828),(1213,1589839396126556220),(1214,1387141674270367780),(1215,1603349094557589540),(1216,1540284404713799750),(1217,76473745654669071571763412),(1218,139102919516317),(1219,4058725094063721635895),(1220,1396149973036736550),(1221,13134536697924198768681),(1222,4501442454832206561312),(1223,8191174119527472611470),(1224,262470492037476332793527459884),(1225,1032513327947685111154065711186),(1226,136905708339425),(1227,1607836749856915526),(1228,10920927384338698674214),(1229,169328347856925),(1230,170427993727014),(1231,614085967227608355171910992007),(1232,1531277205324840989),(1233,233650919079944),(1234,1540282755446382662),(1235,562996688168976413),(1236,279256165802983456),(1237,209462670016580),(1238,37783433305411993916112928),(1239,1139547611097129129),(1240,1153058410315129045),(1241,4612235516959112167456),(1242,4169401048307872350216),(1243,68725114380340),(1244,14020088513050473570349),(1245,238047824592932),(1246,1108005919353659542),(1247,1585329197751713809),(1248,186923755470933),(1249,1531279404817883218),(1250,37783433377473436244942930),(1251,549700692219197857197966205078),(1252,1026919676791791668),(1253,115456917283212510005674028),(1254,1441205211233591313),(1255,1026920776303419446),(1256,15385147574503101579341),(1257,1441214007192395808),(1258,34155881083315910609518624),(1259,103366375415972),(1260,202317723689008),(1261,1008906931979452512),(1262,1477242806694625288),(1263,1026940575633997924),(1264,4612235505416387600413),(1265,1044935730206638215),(1266,1013428674756788359),(1267,563003285574426677),(1268,563003285574426679),(1269,34156139337732942207516704),(1270,1477236208819634246),(1271,3579051200253008281629),(1272,3984951637365066612804),(1273,10920981453922841731110),(1274,1720443784515035223),(1275,3481929),(1276,180875367694404),(1277,229261395591253),(1278,9224227824150620029085),(1279,9335097462319832473764),(1280,102767254987942251570307154),(1281,210013029646387),(1282,1477242804882251784),(1283,1585320400987529245),(1284,26297162157928486757777430),(1285,6937193211099269804917620864696407),(1286,16712081633),(1287,136904567210150),(1288,1540284404713824326),(1289,9076770979996205891767),(1290,74961592143371466979074180),(1291,563000534983172128),(1292,1711436586065690677),(1293,9076770979996205498463),(1294,117661570228391),(1295,1711436584052031539),(1296,1927609366165815349),(1297,423388948346871830),(1298,963862685744357416),(1299,169333045559349),(1300,136905708339413),(1301,12987016787981436035104),(1302,4612235508165166907452),(1303,594278926303732229409510375560),(1304,1445708812874547232),(1305,4612194980716457140284),(1306,1396163717401862163),(1307,1107994922022486151),(1308,1855538577518755910),(1309,71335183677961894102401192),(1310,16712007895),(1311,131957435981998),(1312,116560313417863),(1313,12282380463),(1314,1855545176266244144),(1315,118758464290951),(1316,12544812889799421239348),(1317,9445746394417134698656),(1318,14020088513050473963580),(1319,1108016365384032295),(1320,1108009764288061511),(1321,1108009760596746279),(1322,118757994446981),(1323,136905708314840),(1324,16711983320),(1325,140754200436952),(1326,136905372737752),(1327,9445872513900143747260),(1328,1108013066849689735),(1329,37783433377477284535599152),(1330,9335178530961348853917),(1331,210015110283311),(1332,1477242804748034056),(1333,1657386790648406055),(1334,1477224662806372369),(1335,1107986125593690247),(1336,8191210148874247389329),(1337,1107986125795221654),(1338,495447640218402848),(1339,76473819180408546650243222),(1340,104465887043734),(1341,382851053001408520),(1342,100616455241791),(1343,131951059410985),(1344,999899734335553686),(1345,855784546394038422),(1346,1657386792527462417),(1347,72846082459336082153635976),(1348,1108016365787979974),(1349,1108009766435995759),(1350,210015110414398),(1351,1135032458745126981),(1352,17614319630945720442027993338986151940),(1353,140754200363191),(1354,1585320401255530525),(1355,3579091739247865479200),(1356,136354408882380),(1357,7464659628802952667877398832029704),(1358,195720251220004),(1359,4259921469269469317458582917785848017274126380),(1360,4538385486423347839044),(1361,72541305065487437975445589),(1362,1720437186371412047),(1363,4612194980716457140277),(1364,584377824689863841435209760933),(1365,208924121587772),(1366,1711436585461653564),(1367,972895730905170070),(1368,208915598639163),(1369,202317723697199),(1370,228706606628919),(1371,119687567288490562035482690),(1372,25636462686),(1373,7748142940296344128765738736795692),(1374,114861087508179586625601596),(1375,108312969494662),(1376,5050874643761457708400889645686869),(1377,14094442976437827977310),(1378,972895727079120967),(1379,195720251220036),(1380,1044928033423687717),(1381,2271899778577775274351287710793772),(1382,1837530228068040750),(1383,1819512527466668073),(1384,9076883579333812609199),(1385,981902380337037398),(1386,176479804309566),(1387,999917878962151559),(1388,1139540462862303419),(1389,1139548711078707404),(1390,2535581007852476998544656895000622),(1391,1117025214779834572),(1392,107606942186586264648056868),(1393,4612122919274463854624),(1394,169336803655733),(1395,14942340134597927993410),(1396,14610298741271156064322),(1397,229253879316548),(1398,3579091739246187642912),(1399,12987070831177568526368),(1400,126035128889805808591347780),(1401,1878060425020194884),(1402,9298280544712867446997),(1403,74357498213472275128451206),(1404,194069977014340),(1405,436896998315671581),(1406,3579091739247865643040),(1407,1603336999258464292),(1408,210015110414430),(1409,93702007797182400056147986),(1410,999917878961578119),(1411,12987985061900917964832),(1412,1603350193599430733),(1413,972895729294057607),(1414,16711868585),(1415,76473265944715673285705885),(1416,99143944872889204607582214),(1417,1117012568382750917),(1418,17181909207),(1419,1585320401456857105),(1420,810730955048255540),(1421,16980582625),(1422,14130768977492731273276),(1423,139104932864183),(1424,9445872513900143747292),(1425,100617260548231),(1426,1932094823381745732),(1427,115461492589203729861558334),(1428,202864056467488),(1429,1108003718115508390),(1430,3579091735398031032349),(1431,136905708413144),(1432,1139547611433148632),(1433,16712081621),(1434,14496702599),(1435,34156213124709237045723168),(1436,9335178527112722612397),(1437,562165247648998981496703378317034425663532),(1438,8892375604550803300525),(1439,8191327264454925770884),(1440,17181909233),(1441,484580867991042345405566264820243863289892),(1442,136901480038575),(1443,129757943210148),(1444,1139547611433148645),(1445,136905037226180),(1446,136904567193709),(1447,210014103625815),(1448,1121522214585688199),(1449,136905171443809),(1450,262472003526792244406432153644),(1451,17181909221),(1452,209461126332464),(1453,3984951637365402255428),(1454,140754200363233),(1455,9335174030110970544343),(1456,169328817659957),(1457,3136315825087490465842),(1458,1878051627853299780),(1459,1139547611097399511),(1460,4612235510914549547037),(1461,1544788004340949014),(1462,3578947606465455996957),(1463,1333157302144147464),(1464,14564368470),(1465,70126147164364328817426564),(1466,1153045214564942040),(1467,136904566497377),(1468,9076798003793396162710),(1469,486444291670581330),(1470,16711950505),(1471,8892344050210917433480),(1472,8302034753247350751377),(1473,9335137992517053178016),(1474,139104932864215),(1475,812166045325699549844598210628),(1476,70126147164355531113824388),(1477,136349979033732),(1478,76171182117838041390612644),(1479,972895731106496662),(1480,17181909161),(1481,136904768684215),(1482,1544768760739938326),(1483,238048294379570),(1484,140754200477909),(1485,9187442419644270657686),(1486,9335097462319832539309),(1487,170427993702422),(1488,170427993726998),(1489,484580037223544979833145699940831188074540),(1490,15385134050509878386741),(1491,114852565098909483380678705),(1492,125907236102308),(1493,136903760986196),(1494,9482747966750479745108),(1495,1121528263174127700),(1496,16644284550),(1497,1013431976714764496),(1498,9076870068532044677270),(1499,1080989816932647081),(1500,1134986279256858705),(1501,1720435536634175550),(1502,4169459609949992108080),(1503,3579078225700204462112),(1504,1720435537305329726),(1505,74961370633798502638133394),(1507,262470492037476332790507159556),(1508,122113314174699270299787296),(1509,1477234009930588228),(1510,1387164214124494889),(1511,75264709087026107037065350),(1512,262470492295739758674184388614),(1513,1139547611097399479),(1514,17614319690372888063741565640026431525),(1515,130857253134505),(1516,117661570228361),(1517,10920927384338698674184),(1518,12752183462),(1519,70126147164364328347664516),(1520,118757994422408),(1521,9187509990682051027078),(1522,12617996332616565317651),(1523,67798091991571342324599619614803509296),(1524,1711436586065633325),(1525,972895729294246024),(1526,103366240133157),(1527,1842030525804879918),(1528,169878707732528),(1529,32989040255024),(1530,135252212596902),(1531,175925551824928),(1532,136904768676023),(1533,1585329197751697495),(1534,210564865777717),(1535,229254953082962),(1536,89471357580214822426968070),(1537,115461750888668854173417566),(1538,1711436585125773371),(1539,13577884562641187070032),(1540,2150158273491163044394182490865668),(1541,208915598762037),(1542,1387164214124421149),(1543,169331569106989),(1544,1008905831326974048),(1545,8264965603270698500192),(1546,14905446623357811671084),(1547,1535789601850622039),(1548,9076843043636752343175),(1549,169328347815977),(1550,10920792285145970581542),(1551,15053097165180512075842),(1552,1010274528383776625181474701374),(1553,7305658333200229924999),(1554,210013029638203),(1555,77380587593330983257538729),(1556,132506990715076),(1557,76473302878739515617616004),(1558,309517050045359578635926356034),(1559,14905446627756328017964),(1560,132503433502865),(1561,1135026966690889852),(1562,1819512527668027438),(1563,127246083797220401680629812),(1564,1540278906819895303),(1565,10805313564),(1566,10804756496),(1567,77380587570808034231074973),(1568,92369781587996),(1569,13134644792563807584292),(1570,125907236200617),(1571,1085469776657326242),(1572,105015642783906),(1573,92362466721820),(1574,202326179454993),(1575,111231801238099578249814044),(1576,17614319690375003757757909580850020358),(1577,136904768757943),(1578,63476925073652483754557197881218236422),(1579,100617462079638),(1580,32039855016569794759639046),(1581,1720442135448633391),(1582,100616858026146),(1583,9334876759546322559111),(1585,210013365452862),(1588,100616656674966),(1589,127555631128711),(1590,2150170653798582344832527269773318),(1591,75264709087026106097516678),(1592,74357793388414446549188774),(1593,8855513625105215570070),(1594,53332153114653),(1595,14094433994523582144606),(1598,136349576478852),(1599,16644235396),(1600,9150287690828062826578),(1601,1589826199973699666),(1602,1117016417277452433),(1603,77380144799410672119316625),(1604,176477321183300),(1605,34155881083315910743859282)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2675784,get4 s2675784 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2675784 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b043d588a10041 0x31c301871d0042 0x1eae51b82f4818f 0x1eb41fa80cf1735) (w 0x2b0630180c71143 0x21bc30b8c211421 0x243435b815d0e76 0xf1c22283e71202)) (q (w 0x2fc164847b102e 0xc0c01081610182 0x7c41d28aba978b 0x17d448a8bcb0932) (w 0x27dc36c894102b2 0x22cc33f8673111e 0x270c36086b70d7a 0x205c1e38303178a))) (q (q (w 0xb2423d80210472 0x1fd4426871d1086 0x266a063c0c71582 0x23f611c89a111fa) (w 0x180c0d7c0cf035d 0x1944b54ac18e3a 0x279c560496b86da 0x130c3764ac18042)) (q (w 0x31c38e87e90042 0x1cf2560cac10006 0xa943084b97972e 0x82630c447178b) (w 0x22844f3cac113ce 0x2f40b048a18c06 0x1cd417d8aea9583 0xb242b385f51696)))) (q (q (q (w 0x150c1e3885d08f6 0x2d9439a4c6596a6 0x155c6324b6585f6 0x1fd430180c70c0a) (w 0x279c38e88431142 0x114421f88e2818f 0x1c763b785268c07 0x6b23b7c2fb1699)) (q (w 0x61c1688c4709f2 0x1ea405188151192 0x1845c548a1815a 0x228605688a113cf) (w 0x205446482d3176d 0x2a9c42580ad0146 0x27843b988a110b6 0x2286010885f0b6e))) (q (q (w 0x1ab413484c50ced 0x8e42db82a5078e 0x1abc37644c58592 0x13142db82a5078e) (w 0x217c40988a10fe6 0xb4c13e44c58042 0xf9445a84988d5b 0x3742d08bce8d5f)) (q (w 0x228621288e68ddb 0x2e4245ac44702b5 0x31ba063c4c5018e 0x3ac0d344c58b3a) (w 0x29945e181df03ca 0x76c2f241e58576 0x295401184ad03be 0x164c12481e50176))))) (q (q (q (q (w 0x33c0978c5d1266 0x13ba0edc1890f52 0xf7c0ed41df8b2e 0x31c4208021049e) (w 0x124c27c860683b7 0x1afc30341e583b6 0x76e0ed81e50926 0x151c31b8c4f05c9)) (q (w 0x30e43258609042a 0x21bc386899d146a 0x1af415186930cfe 0x2d8c0ae86c10d6e) (w 0xc0c1e3890107ce 0x216c0f2c2c90472 0x840ca88410bfa 0x2062256c813018e))) (q (q (w 0x279c076460993f2 0x1dcc09380ad18fe 0x12b4249842711fa 0xfd41ef81db0fe6) (w 0x9ca0edc021078e 0x6245eb8bb7040e 0x12b427f86be895b 0xcea35fc0cf0c6f)) (q (w 0x19fc4fb8641003a 0x1b0435e82a10532 0x8e448083e716c6 0x19a44398a349193) (w 0x240412b803317a2 0x1384051814d102a 0x204c1e383df015a 0x30e430b48fd8472)))) (q (q (q (w 0x21cc4378341146a 0x2d8c334830505fa 0x23f43b982a31336 0x204c1e3848108fe) (w 0x74a47ec2c90472 0x21cc4f0c88f0c8e 0x95c1828669000a 0x279e16482391202)) (q (w 0x279c553c14d09c1 0x23f43fc80c1017e 0xf1c1ef84c109ea 0xb244258813032a) (w 0x212c35f87f30042 0x31ac40a41db83b6 0xb9235fc0ad0146 0xb7a47ec1230446))) (q (q (w 0xbf433346258c4a 0x22cc333c3e707ca 0x120406385c9078e 0x2f444644b4d88fe) (w 0x9a451a8c3907ee 0x11fc5a686770d8a 0x8411c83c70902 0x1c3453548c98592)) (q (w 0x26740e9864b0e72 0x74e00286470592 0x9a412a82d9093d 0x21bc33f86730dae) (w 0x2d3611c88650d9a 0x266c1f388fb07c9 0x314247dc8f91166 0xd741fe4b8b8612)))))) (q (q (q (q (q (w 0x1b2c4cd83e707ca 0x19dc33e88f91166 0xd7611c83c704d2 0x23f25cacb9510c9) (w 0x2f0e1d881231176 0x57433f800513c1 0xf9c48086c10d6e 0x2fc06082c9078e)) (q (w 0x2efc41e49e182c2 0xf1c15082d9070a 0x15f4128895a907b 0x94611e8b8b0b02) (w 0xd0432f851b1565 0x19cc2c286170c1e 0x2d8c36082a10532 0x24da4adcb8b07ce))) (q (q (w 0x1b125c5c3fd0636 0x2f3e1e3886517fe 0x94447d870912b5 0x8ac43d811292b7) (w 0x8c2778a411132 0xc6c235845d0176 0x165c12483fd03ce 0x21bc62e8bdd0b26)) (q (w 0x1adc2d281891266 0x33c1818a8107ce 0x1ea412783c707be 0x8406381db08e6) (w 0x160412c4023825e 0x8c42041e7920a 0xb2447d81f48047 0x8e41e3848108fe)))) (q (q (q (w 0x172401080230fe6 0x1cca011c813018e 0x31720fac45d08ce 0xb8c08f87550456) (w 0x79c0a681a7041a 0x12dc23587730546 0x9cc1ce80530582 0x27dc0c483370676)) (q (w 0x1b0435e86930ce6 0x1ea41e3830307ce 0x21041fb80bd08e6 0x1dcc2358b86834f) (w 0x2d8c35e82a313ee 0xc0c0f3c84107ce 0x4bc0d387f30472 0xf1c420802307ee))) (q (q (w 0x11cc0ed80c70042 0x228c277402388f6 0x8ae0118bce834f 0x16944998597164d) (w 0x62418d82730582 0x1adc437888f07f2 0x2f41e3830307ce 0x2d6c2bc8c5485c7)) (q (w 0x142f386470a2e 0x57414b867f111e 0x24045b186c10d6e 0xc0c164823907ce) (w 0x21ee420881308d6 0x223c30b8c211349 0x19a4184830b10de 0x1dcc151899b16c6))))) (q (q (q (q (w 0xb2406080bf10f6 0xf1c17187f30472 0x204c0638021032a 0x8e115802303b6) (w 0x2b4051899f1029 0x1dcc24983f507be 0x19e40e942e398ea 0x13b41d185451776)) (q (w 0xb2401081950872 0x49c17143098c2e 0xb8e05e8c750ee6 0x8aa161c2c3185d) (w 0x1fca011c02305c6 0xb241ae422b819e 0x172411582e388fe 0x309c5db430b9026))) (q (q (w 0xf9c1f282fb086e 0x2e2c36288b31502 0x4bc3f98473078e 0x31c011884b03b6) (w 0x1724010830b05c6 0xc2e42080c71026 0x2e0c25283b915b5 0xd7642584b7176e)) (q (w 0x15bc62483990231 0x13fc29683b30aee 0x11742338733176e 0x212c3d48a8106ba) (w 0x2f43f9812f08e6 0x24342158c6c86bb 0x184c321815f0ce2 0x2fc09781e7060a)))) (q (q (q (w 0xfdc1ae82390182 0x6541e384730616 0x8c0ed88130042 0x12b20f3c841018e) (w 0xf9c21b82fb184e 0x219436288b31446 0x8ae11587f3078e 0x1fcc11580bd0c6d)) (q (w 0x8e41648b948457 0x130427a8aa68617 0x6541e383df13ce 0xd76010884b1026) (w 0x8ac18580bf0182 0x84011884b03ce 0x266a0edc0c703b6 0x10dc23587731222))) (q (q (w 0x8ae23d81da83cf 0x33c35f84ff0959 0x212c63a87730fe6 0xd72215c1db0046) (w 0x2fc060822b0046 0x8e21581db02c2 0x8c06385fb035d 0x256c07f88c8835f)) (q (w 0x2fc2fc883f0182 0x1fa423f848105c6 0x8c2fd87ff035e 0xf1c01080c70b92) (w 0xa8c5e88b6283b7 0x30405f81db0ed6 0x12043ff83c705c6 0x1fa4010823908fe))))))) (q (q (q (q (q (q (w 0x31c2fd85c9035e 0x130445341db8046 0x13ec0a688391752 0xf7c05689e703ca) (w 0x20fc3ff8195078e 0x1fe405f80c10bf2 0x2f42115c5fb0592 0x2694465831d0b7a)) (q (w 0x2d8c334886f111e 0x8ac3b582a31336 0xb243fc80c1017e 0x76c0d787e90472) (w 0x17ec01083c70ffe 0x11ec0d7c0c70046 0x1b9c0b189e283b7 0x39405680a30306))) (q (q (w 0xc0c42485011726 0x17e43d287f10ee2 0x288c22480c70046 0x1b1445983e7035e) (w 0x60e1e381db10ca 0x33c115cc691735 0xeac1b542e387ea 0x8c0c182e3139e)) (q (w 0xbec364870d035e 0x219436288b307ce 0x8aa0c1c3c703b6 0x26fa171c02307ea) (w 0xd761d882230e4a 0x2d4c5078329101d 0x6b40d581d902ea 0x28c07586eb0316)))) (q (q (q (w 0x1d84056879f09f6 0x841278c7505c6 0x6bc06380230bf2 0xc2a0c1c183017a) (w 0xb8e010818303b6 0x6544f3818b1591 0x1b9c03080ed0b52 0x1dc409380ad0146)) (q (w 0x76c06385f9078e 0x2fc06080bd0256 0x6bc63a818305c6 0x1902063c0230042) (w 0xa8414c801d0cfe 0x27845b186090d82 0x6bc4f3823907ce 0x3040ed80bf018e))) (q (q (w 0x84095818305c6 0x19da1b5c3c7032a 0xc140e983090c16 0x6541e383ab06d6) (w 0x30409581db035e 0x840c182e3017e 0x13b424c40c7818e 0x27dc36c86171796)) (q (w 0x182435e88b3003a 0x3041e383e71202 0x761d58b4d017e 0x60e18183c71159) (w 0x31e0638b910045 0xc0c0d7c6170d05 0x74e5b18105060a 0x28020edc5010b55))))) (q (q (q (q (w 0x54c0a742e3829a 0x9ae13583fa829f 0x23fa184cb1b0f75 0x20e21b5c1550606) (w 0x1b0c4c0442b96ae 0x74c33485bd10de 0x12961e3825516c6 0x1adc33f8281029d)) (q (w 0x95c0a981af0d82 0x8e4360867304aa 0x6be13d81a2829f 0x9ee0bd831f1411) (w 0x263a140c0491145 0x12b62a983970732 0x81c1048951141d 0x12622bbc555040a))) (q (q (w 0x16453445a99906 0x18de1d68a6c8b57 0x19061e38c1707c9 0x322a341c05913b9) (w 0x12b42bb46bf878e 0x1b0e3c18af68aef 0x14e44ff8abf09a9 0xe5c46a89c701ea)) (q (w 0x130427985530732 0x8145074553819e 0x154e2a985551146 0x154c0c88c7316a1) (w 0x16044824553819e 0x283a3c1c36b0d93 0xfe40cf831b02ee 0x19a4337886f0caa)))) (q (q (q (w 0x554181878290f7 0x96c33a87188f07 0x1c665bd88448ceb 0x21c619d88711349) (w 0x9ae060817b04d5 0x1dca453c1911029 0x151c47148ad8892 0x135461584d89193)) (q (w 0x12e02584ea91f7 0x2262480c6d90931 0x226608c8111090a 0x72a1c7c48b071d) (w 0x16945da45358a6a 0x256e50182569223 0x280a460c8c10395 0x76426b499f919a))) (q (q (w 0xf1c3c141d99476 0x58405f84a493bb 0xf1c23d823904d6 0x27862fc8b40894b) (w 0x135426b890b0279 0x14b42fc8a5f0b1e 0x312408c49e389fa 0x300c575873493cf)) (q (w 0xd9423885710a86 0xaec17d8031062a 0x28ec26a84d703b2 0xf1c1ef84f10982) (w 0x31d43b9847b0a5a 0x1f144ee884b1082 0x135a500c9e10fba 0x19cc12d814d09e2)))))) (q (q (q (q (q (w 0x1dcc15183e50d82 0x237c2c7843708d6 0x212c29683c714be 0x28ea46fc5fd13ba) (w 0xaec590858f09e2 0x2774425852d08d6 0x1f1450088df0bfa 0x2d1a504c9e10fba)) (q (w 0x233c0a68a4189e2 0x212c29683c70bb2 0x176646f85fd13ba 0x170c15e81e11481) (w 0x212c29685d91642 0x1f7446f85fd13ba 0x27843e28a011412 0x233e624870e8bb3))) (q (q (w 0x1cc655c87311539 0x262246fc0cf01d9 0xb1c0bc89f3125e 0x280634582de925f) (w 0x23022bac5c30ae9 0x23062f285391892 0x12a2393c2cb0e4d 0x1be41d186dd08b2)) (q (w 0xe1441e8bbf15fa 0xf1c16582d90c1a 0xa84095847b0b92 0x15dc5a943a38532) (w 0x15142768afc88b3 0xa841d182d9070a 0xb14095847b078e 0xd6c3bd42d98596)))) (q (q (q (w 0x12a619c855f0747 0x66c039808305c9 0x21cc32a81f70d12 0x151c0bc899d0cf6) (w 0x184c3078c350c56 0x1b0a039c2c9043e 0x22cc3694083800e 0x1094217419b8db2)) (q (w 0x178c2ba85e683ef 0x19cc5724575856a 0xb0438987eb0d46 0xa5c3128823094a) (w 0xeac2ef85e30a2e 0x87c422812b086e 0x18361e387830c82 0x179c38685171045))) (q (q (w 0x290c56182b50e72 0x2f42315c593019e 0x9ac49080bf0a8a 0x8e41648161003a) (w 0x10e4306862b0fd6 0x19041d5821f086e 0x1e0c42287991092 0x1db4095847b078e)) (q (w 0x31d41e3878316ae 0xe0460d88e2803b 0x1c1c162860d8ce6 0xa5c41186250e26) (w 0x87c2ef85e30a2e 0x1c3460d84a88c57 0x87c36086bd0ce6 0x1e0c00e842a8953))))) (q (q (q (q (w 0x14f42f3401d878e 0x1ab2215c2b50396 0xc5447d453d831a 0x4fc14b81d28d5b) (w 0x1fe413589df017e 0x8e416485b50b82 0x50c3f5853f08e6 0x4d4095842f096a)) (q (w 0x1e0c2358425163e 0x266a0e9c01d078e 0x1fac11c82c917e2 0x2124151821f163e) (w 0x1e0c0e981f70eda 0x199a00ec01d078e 0x74e240847f0952 0x12a434985ed05bd))) (q (q (w 0x136a29fc21f0d82 0x8e44cd41e183c2 0xe841c08a38907b 0x16d42ef4a09863a) (w 0x19cc2c2805a9473 0xd4360862904a2 0xf9c4df84ed10ca 0x66c50481830c12)) (q (w 0x10e423d83c70606 0x2d5c3de405b8c82 0x1ecc3df87bb00b6 0x7943de41838f86) (w 0x109458f842f0f62 0x1f0c3d981830926 0x49c2a9401d803a 0x116456087f08307)))) (q (q (q (w 0x1e941fa81270306 0x31d43b8883f16a6 0x20fc1e387831092 0x18320cdc01d0bf6) (w 0x1c4c38382c50596 0x11ec10f82af1242 0x220c31241e58756 0x33c46781cd0ef6)) (q (w 0x1a0461a84a50fd6 0x1e640f285470a8a 0xeac10f85c9108a 0x4ac32084450872) (w 0x2ae2128c3c70f06 0xabc0f28707111e 0x9420f2c47b043e 0x10e40f2854316a6))) (q (q (w 0x7960958641088a 0x223c1c08b4f0ccd 0xf1c38487071166 0x14c43f86c084a3) (w 0xbec0a6809307ce 0x28ec0ec813300d6 0x145c3a68b4b09ae 0xce42af8943073a)) (q (w 0x17241e380ff04a2 0x13cc41d87ff043e 0x2d3c47145858982 0x223c1c08c1b05fa) (w 0xb14165867311d2 0x248438987090e0e 0x96a306c21f0ac6 0xcd426c814d10f6)))))))) (q (q (q (q (q (q (q (w 0x189626084f305f6 0x23a42548735169d 0x18341d0862507ce 0x18961e387830b92) (w 0x5342af88af04b5 0xbec5a584d90a2e 0x120423f84a907ce 0x16143b582a30c4a)) (q (w 0x20ec3ff821f0b92 0x79441c84c109e6 0x672254c3c70f06 0x1b1432c88b305c6) (w 0x5b44ff419d8d9a 0x8041a5898f138e 0x30ec46a895101ea 0xe44027879501fe))) (q (q (w 0x1dec19042e3872a 0x1c3422983051836 0x1a3c44583e711f2 0xa8c16f853f0d16) (w 0x17b405e82e30ed6 0x6741fc83fd08fe 0xc6c02788a302ee 0x150c2a284e509ce)) (q (w 0x167427984c10952 0x1ffc10f85c907ea 0x17ec0f288391076 0x1a8a0cec3c70f06) (w 0x79662481cb048e 0xe841c085451489 0xccc5b78a0e85c7 0x1c341fc83390636)))) (q (q (q (w 0x1cdc39c865912b2 0xc8610f8b4f0e7a 0x66a1c0c3a7066d 0x11620cdc01d033a) (w 0x31040c187b11582 0x2d4c3ae877907ea 0x85461a41838f76 0x16c0c187bc833b)) (q (w 0x1eec63a87b30f7e 0x66c3e1801d0bf6 0x16e2618a48803b 0x2a7a0c1c1f70fa9) (w 0x208c2a3851d1106 0x223c38686d9055e 0x1adc35e88b30d02 0x1afc02d84450872))) (q (q (w 0x87c17187cb0fae 0x1d7a0cdc3ab08f6 0x22dc3e48a070aa6 0x1d0c38882c9025a) (w 0x150c1ae82af177a 0xfd40cd87d516a6 0x1f6c23d821f0efa 0x12e41da858c8337)) (q (w 0xa5c09f8887096a 0x4e43e482c905be 0x16ac3a18425163e 0x1b0435e869313ee) (w 0x17ec10f830300b6 0x1f4c2fd87db0306 0x176400e87af0336 0x16e45d82e6803b))))) (q (q (q (q (w 0x26a209fcbf104b5 0xf1c0e94183933e 0x23245de419b8b92 0x190416c84450872) (w 0xa6415082e308f6 0x150c128855e83a7 0xb4c0c6896d09de 0x299446085170a6e)) (q (w 0x1694260846b0b92 0x9462d2853c83ef 0x164c2d28a6f1761 0xa5c3d480cf03ee) (w 0x216c10f81d31082 0x1dcc42988130bb2 0x1f143c1884b0546 0xb6600e83c70fba))) (q (q (w 0x286050843307b9 0xe9c1728a6d0249 0x1a4c4fb863d05fa 0x1b0435e8c3516aa) (w 0x66c33385470bda 0xa8c17185c908fe 0x1e0c0e982990542 0x2ad20cdc21f078e)) (q (w 0xf9c33381b30b7a 0x9ac3fc80bf029e 0xb643f982390592 0x74c15182e30b92) (w 0x66c10f83c70f06 0x1f743e285d910b6 0x66e00e88531026 0x18ac067859304a1)))) (q (q (q (w 0x10e43f985750a8e 0x18343b98437088a 0xeac32084a50c0e 0x214c249847b18ea) (w 0x1e0c42587a91026 0x2d3a0e9c85b078e 0xfe4333831b1516 0x19c4437888f121a)) (q (w 0x94411b82550cd2 0x33c0fb82b5031a 0x130417185c9078e 0x280c12a41f78b4a) (w 0x1a24345888f11f2 0x6445d842d985be 0x33c0fb859304fa 0x204c42982d90582))) (q (q (w 0x212c42d821f0f52 0x1dcc2d283c70f06 0x1f140cd81d31082 0x7de00e85d90fba) (w 0x7dc23f853f0ccd 0x1e0c40988530b92 0x216c10f82e3078e 0x1f743e2819b03a6)) (q (w 0x4520fbc5d9003a 0x1ccc2cd848b0142 0x79c22e8467046e 0x79e1e383f507be) (w 0x91c4b180a10529 0xfe41978822852b 0x19a4337886f0e1a 0x94411b899b16c6)))))) (q (q (q (q (q (w 0x145c29c82950396 0xf1c1fa83df0bca 0x2741ee42958982 0x166c0508115090a) (w 0x33c2d284c107be 0x14e40f0435d825e 0x91c5b182bd05f6 0x79c14a835d046e)) (q (w 0x212c26087a907ea 0x3fc2d283c70f06 0xb6409780cf0582 0x210442d821f03ee) (w 0x1f743e2819b03a6 0x6820f0c01d0bb2 0x1b04061865900aa 0x1a02061c88b1446))) (q (q (w 0x8f4061844108a6 0x197c30a84bf020a 0x72c0bb81cd1106 0x16d42e1825104fa) (w 0xb2c06781e10b26 0x214c16c82c1058a 0xf1c3c187a91026 0x7dc2d2826105c6)) (q (w 0x176442d819b043e 0x30e00e87dd0f8a 0x312409f85390d0d 0x17ac50041e18582) (w 0x79e4cd810511f2 0x2d5432785470c45 0x1540e681a11106 0x9f45e881cb02ee)))) (q (q (q (w 0x8dc11e823b04a2 0x1c405081e7128a 0x5040f08119022a 0xf9c17d82fd0d02) (w 0x11fc29f80cf025e 0x16940fb80c308e6 0x214c2e483f507be 0x87c17187a91026)) (q (w 0x1e0c42584c110b6 0x66c0e98841078e 0x742ec87dd0f8a 0x1f740cd8bf30fe6) (w 0x7442d87c5043e 0x17440a40718bb2 0x506060827a8187 0x1fc03d8209034d))) (q (q (w 0x66e058874680ff 0x20420d3c5a515a1 0x169c11941d385de 0x79e244850e83c3) (w 0x2b720fbc00f0509 0x141c3f742098a0e 0x8f627e89828467 0x98a03fc20300fd)) (q (w 0x164c56142038b6e 0x9ee166898684c7 0x692142c2ed1841 0x2ae44e541a5869a) (w 0xaf61758be6852b 0x2d0a176c9d90efd 0xbac0d9435d953a 0x134c05a83168367))))) (q (q (q (q (w 0x162c1f9836d0b66 0x161c23285df083e 0xdc2175c5fb1362 0x106c0f343178252) (w 0x7de1a681f683cf 0x692142cab90509 0x276415e41a5815e 0x2d242c4823c857b)) (q (w 0x4842248afc847b 0x20fa1c8c76106e3 0x2cc60943a19546 0xff612180cf04f2) (w 0x145c131896f0bc9 0x10dc41180bd168a 0x1afc1d583fb0eb6 0x90c1e3847b010a))) (q (q (w 0x1c341d083fd015e 0x1adc35e886f111e 0x2bc2d083c70c3e 0x1a4c47686a28867) (w 0x87c0908a070dc6 0x10cc41c88490eda 0x1dc2219c243015e 0x11661e3883f15f6)) (q (w 0x2ef416080e504ed 0x168423d8b530a86 0x87c1fe8a590486 0x10cc2d080af08b2) (w 0x2bc1c843fd93c2 0xf1c1fe87e908f6 0x15c30b43919636 0x1afc30483fd89da)))) (q (q (q (w 0xe8442444338606 0x10ce1e384328743 0x1db409088f3140d 0x30405f85090866) (w 0xb2423d8161177a 0x2dea219c21f05c6 0x151c2bc85bd0466 0x1adc44785f50be6)) (q (w 0x15c5e3446b8c3e 0x29ec254c3a7094b 0x1af44fb830313da 0x2fb413444b98c3e) (w 0x11fc25c83f702ca 0xa5c14d810108d6 0xb7c1728a351872 0x1a4c33f886f0de6))) (q (q (w 0x187c36086b70d7a 0x20ec41c876b0606 0xe8410f82e30866 0xb2409583c7015e) (w 0x2ef20b2c39113c2 0x259a1d0c47b16ee 0x150c39e84e70cb2 0x16f4190814d1196)) (q (w 0xf1c17d8c5909b2 0xb8c26084f30b3a 0x1fe405f80c1043e 0x4041f543218592) (w 0x1cd434988b305be 0x10ce2fa8a750e7a 0x21c422984410949 0x150c272831b07c6))))))) (q (q (q (q (q (q (w 0x30405f83210866 0x13cc2ce82c90ff2 0xc8610f82e30982 0x21bc51a803f18b1) (w 0x1c4c383867f0cb2 0x30e462c403f878e 0x193c439886f146a 0xfc41183350346)) (q (w 0x135426c8517029a 0xfe10f83c705f6 0x1c342af83a30ac5 0xa9c08083eb0d7a) (w 0xcd664482df05ca 0x19fc172897704d9 0x101c3a643a38d26 0xe8c35385ab0676))) (q (q (w 0xe241ca81f90402 0x5dc02788a30326 0x150c27284e70636 0xc8423f803f066a) (w 0xb8c1d0883b0ed6 0x13040578459043e 0x16740b284c309e6 0x4ac1e383f50b92)) (q (w 0xe444f082c904c2 0x24140bc8a90807f 0x15e42df89410f82 0x6644a041658afa) (w 0xd6c5bd84d10b02 0xcdc02b86170682 0x1b0433f830314f6 0x187c35e86f313ee)))) (q (q (q (w 0xfe58d803e8333 0x1eec23d83711895 0x124c1844321878e 0x7401f824f0642) (w 0xfe3eb8020803b 0x178c2f385c30a69 0x142c38c4321856a 0x31a19ac0c70a0e)) (q (w 0x187c35e86f3158e 0x2f8a1adc3c70606 0x31a1b8cb9b01a6 0x140419a4391908a) (w 0x441b84335878e 0x1fb45bd884517c6 0xfd406385070a16 0x1cd455c4371878e))) (q (q (w 0x1f5c41d8ba508f6 0xf1c063850d0a16 0x2d721b8c01d06e2 0x7419a83710bf6) (w 0x243c07585b086e3 0xe421d1c22502ce 0xcd41ef83a306b6 0x139a00ec01d06e2)) (q (w 0x267405e81770aee 0xcd6260859d1742 0x1c21adc4850f1d 0x1c600e88530046) (w 0x74420801d0206 0x7442980228207 0x202c05288a686e3 0x315c2d2896f04f2))))) (q (q (q (q (w 0x90c3d483fb017a 0x25940d281f48723 0x33c0978a8112de 0x21bc1b8839108e6) (w 0xf1c261861f0d6e 0x17f43f980710f52 0x29da1b8c01d0206 0x90c52f825f02d6)) (q (w 0x15cc47b8a828747 0x1ccc26d83b30aa2 0x2c84233845d062a 0xae45398a770b12) (w 0x1d941d1896f0566 0xdc4425852d0166 0x1c43d483df0bfa 0xae6081801d0fe6))) (q (q (w 0xdc66248a71138d 0x166c052819105ed 0x13043b2826304f2 0x169430f884b0166) (w 0x1b1436588b30e76 0x90c3d483c70722 0x98e00e80710fe6 0x130c28281911221)) (q (w 0x5ac624889c8723 0x155462f83911096 0x202c05281a5102a 0x4bc540896f04be) (w 0xae41318473019e 0x1ea43f982430206 0x25ba131c01d00e2 0xee4485856f0a9e)))) (q (q (q (w 0x290426a816f062a 0x14b42fe84f10982 0xefc53687548573 0x6943994391873a) (w 0x23ac1ab845d06b6 0x1bf40f4852912de 0x184c307865f0ae6 0x2dec3e081510a2e)) (q (w 0x17242c0823f099e 0x17f43d4881310a6 0x1af44fb83910de6 0x4bc42d83030c3e) (w 0x13441b18528834b 0x15c0ab801f0f42 0x7e32c8695000a 0x152c0f881a504cd))) (q (q (w 0x26942fb831d0a86 0x594447810300e2 0x30e400f870110a6 0x19fc51a86b710de) (w 0x1af437982630592 0xc0c1e3861f0d82 0x7e2e4801d1026 0x119c22e8adf0349)) (q (w 0x4bc1fb84b704d2 0x11cc240847f0332 0x1c44098853003e 0x1b0433f8a350bfa) (w 0x1adc4378c390592 0x1af44fb839104c6 0x216c18183c70c3e 0x1f1200fc01d0206)))))) (q (q (q (q (q (w 0x214c00f80238046 0xae4425401f803a 0x1c43d483df003e 0x7e00e885b0206) (w 0x25641328c1d1349 0x1cd439b86590366 0x31642de88cb0e7a 0x1fe406080bf078e)) (q (w 0x15c3d141658592 0x6961d3860f0333 0x4041538b3b0cbe 0x16f42a380af0ee6) (w 0xb7c46585f5184a 0x1adc349888f05ca 0x3040b283e70d82 0x214c1e387f9017e))) (q (q (w 0x87c17182c91026 0x740388263003e 0x27dc1c0834082cb 0xf9c02b86bd0c2e) (w 0x3041fb8c5914f6 0xb7a0d9c3c7017e 0xf9433382e50202 0x19dc43988b30d12)) (q (w 0x6661d3819883e3 0xa9c32f81a516a9 0xb7c05787730202 0xf9c360869305ca) (w 0x8fc0bd817918b2 0x7c451a826904da 0x17240b2847f0366 0xb244098853078e)))) (q (q (q (w 0x1c413181030926 0x7400f821f05c6 0xcdc254833a803f 0x214c00f802280e3) (w 0x23e44ad401d803a 0x554328864f111e 0x8e0c182e0803f 0x23f2080c71b0ca1)) (q (w 0x40e09183b11462 0x21b44478c63099d 0x263a0b2c6510c9e 0x8cc26541838c5a) (w 0x6ce386867a834b 0xe120f8c5f914b5 0xc52131c21b042a 0x2aa4520426586ca))) (q (q (w 0xb042fa42678982 0x13a42cb854304fa 0xfec18d80bd09d6 0x1694437888f1302) (w 0x163c2f142b988f6 0xd8e0668b188677 0x255a1c0c1551375 0x2ae443485ef06f6)) (q (w 0x15ec371873d06b2 0x30c419042ef85de 0x21b433a437b88de 0xa21c8c15511f2) (w 0xa6607825b02ba 0x127a01bc0370301 0x17041ea41818e4a 0x5240a382788747))))) (q (q (q (q (w 0xb840ce82e4874f 0xb2c62d419d9106 0x16941d388ce8763 0x95c0bb891a874f) (w 0x19cc32c815513e6 0x122c03c81188767 0x4641c5809087ab 0xc3426d43e380f2)) (q (w 0x11b439944078a6e 0x86c441443388be 0x13a443e8a0a8883 0x21a42f782c10a86) (w 0x169423d82b90af6 0x8a15cc88f10de 0xa9c330402388f6 0x110417344538536))) (q (q (w 0x6c461a444185c2 0x23920cec19d0882 0x150c16084ef0b2e 0xffc46388690636) (w 0x1694437888f07f6 0x11661d588228883 0x117e150821b17e5 0xbca233c59904f9)) (q (w 0xc341aa8013002e 0x634190430d8622 0xbfc6044311828e 0x249a235c33f067a) (w 0xb245d08b6b0cf2 0xf341fd44a588f6 0xf3c5f243cd88fe 0x127c54a8ab687f7)))) (q (q (q (w 0xec4da435986b2 0xffe18f805507fe 0x12a616781791311 0x16e1d5821f00b5) (w 0x12de60d872705b1 0x24ca25cc0751131 0x4744d444cf819e 0x18411b82c101da)) (q (w 0x1d9440a893304e6 0x2cd43aa44d18312 0x29c40a8421023e 0x2cd41e144d3816a) (w 0x11cc09781f70966 0x205421084650162 0xfe2280c0b5014e 0x140425b450594a2))) (q (q (w 0x130412d814d080e 0x2424345884b11f2 0xcc10f84d305ce 0x4ac42988150f8a) (w 0x2d421082a309a2 0x2c43b9885b014e 0xec62be83b0880f 0x1d02203c4071081)) (q (w 0x17d225bc21f0446 0x1f72268c8690a0a 0x1d40454407880e 0x1f1410f8bf289a7) (w 0x20543b982a313ca 0x2d4058885b0fe6 0x1f742038421014e 0x29c05a8c7c880f))))))))) (q (q (q (q (q (q (q (q (w 0x30ea203c841080e 0xbcc3c345018546 0x3400b835505ee 0x50c38b83b90026) (w 0x17f421084650976 0x101c282c12f06ab 0x142e1c28acc880f 0x1daa203c4071081)) (q (w 0x96a287c2a30162 0x3b402981a31296 0x55428780cf0a53 0x13cc1848839043e) (w 0x7c441f83ed09f6 0x13cc19a43098846 0x21cc47c85131072 0xb2416f86890d16))) (q (q (w 0x143c18487e90472 0x1e7c3dd821f07ea 0xc2621181f1107e 0x30ec19ac2a31211) (w 0x1eec1f684f31072 0x108c0f8883f0f3e 0x139a287c309023a 0x20e426084f3189a)) (q (w 0x4b4151874d0a26 0x1c344ce8c3b02ee 0x1a2c347887311f2 0x8e416482e50d12) (w 0xc2408e850f0fd2 0x20fc3cf87bb043e 0x16740f882eb0fa6 0x492184c4070846)))) (q (q (q (w 0xc2441344078c7e 0x2fc4289450f803a 0x207458d850e8a6b 0x144a287c01d0612) (w 0x29c373453d8472 0x14b427882668a7f 0x4444a7811884cf 0x2f321f1c07707c6)) (q (w 0xfbc26a45518cd2 0xc342e08b208aa7 0x2d4c5a5854d07de 0x239a1f7c1f10a5a) (w 0x8c40d6455f8846 0x23ec1a183148ac7 0x114e2298bc88adf 0x11361d2844d0941))) (q (q (w 0xb1c2b9c20f05c9 0xb2c2b942c788a6 0x15ce11481ca88a7 0x20622bbc51708b1) (w 0x127a2c2c057060e 0x85c1734587873e 0x7cc2a54589854e 0x130426d41f38bde)) (q (w 0x68c17d8517029a 0x88402c8a6d0aca 0x14fe05a853e8443 0x162e2de8c0f0529) (w 0x301a2c6c0bf11e9 0x13522c7c5070a12 0xf042e0c36906ca 0xa41d882548b87))))) (q (q (q (q (w 0x37413e43b18546 0x139450e84e68bb3 0x1d7401983b08bbf 0x1efc3de87c30f6a) (w 0x77a1d8c0b10256 0x6442ec41df8aaa 0xa8c09086628bb3 0x1ce02b80728bc7)) (q (w 0x2c43b945e58346 0x1bcc4bf88ca8bd7 0x17be334866f111e 0x127a2fbc2c511c5) (w 0x17aa0d7c059035e 0x11bc51c46098546 0x223c28b87731196 0x198c33485ef0242))) (q (q (w 0x8e4164860904a6 0x1b622f7c47b1096 0x40460046098722 0xc7e0aa831f065e) (w 0xbba1c8c3910d89 0xc7a177c5830b5e 0xe4417789810666 0x2a5424f83590c92)) (q (w 0xa8c23d81550c12 0xbfc2c58aba863f 0x1b5c339871b111e 0x83c10b86e30db2) (w 0x10cc576849b06ee 0x204c151831f086e 0x82a17fc47b10a6 0x127c1d687550452)))) (q (q (q (w 0xc44190854f0c12 0x1ea417f877308de 0x17bc3f9847b0aae 0x82e42587dd02aa) (w 0x48c3b9837b0ea9 0x17bc3f9820b0242 0x212c3ee81550f52 0x10b2105c0b70f8a)) (q (w 0x8cc1e780f1087a 0x1614411860f0bd2 0x1c3432f82e507fe 0xa6c349886f12ba) (w 0x1b6c36e8547054e 0x60402d86e30dae 0x11ec1d58121093e 0x17ac078c21f05c6))) (q (q (w 0x216c42588531026 0x181c3e288410416 0x8741d681ae8303 0xa8442841af8246) (w 0x266417382c5006e 0x19640aa82e50346 0x2f3201bc69308a6 0x19cc23d82d71406)) (q (w 0x96c36b888f0dc6 0xdc371867302aa 0x4842f5420b8dc6 0x11ec105849e8453) (w 0xa542de8aba8417 0xdc4478453042e 0xa6e37186d70d26 0x2b3c441823b0cc5)))))) (q (q (q (q (q (w 0xcbc4c042a7842e 0xdc34586cd0e36 0xbbc34082a705ce 0x2c43b982a3152a) (w 0x82c1cf83a50536 0x214c40982610452 0x212c23d81550aae 0x8e42f185ea806f)) (q (w 0x55401b87f30592 0x1f7201bc7c51096 0x21040c08037016e 0x17e427b888c806f) (w 0x20620c0c0370b3a 0x19541d5821f1536 0x144a105c70d13ee 0x48415182e7117e))) (q (q (w 0x30405f85e48453 0x129411c8535003e 0x4ac3b082e30592 0x11ec0aa8731043e) (w 0xa6e078875e803f 0x1db409082a300b5 0xb5e05b8308854f 0xaba177c2c90f61)) (q (w 0x1c244cc833714a6 0xbfe1d586510d3e 0x62184c71b0c35 0x2cd446f8063014e) (w 0x3c439f801f187a 0x108c0aa8731035e 0x11ec153847b0256 0x3c659a853e803f)))) (q (q (q (w 0x5540d782a78ea6 0x11ec211801f1092 0x1f5c14d87da803f 0x4ac058801f0faa) (w 0x19cc44783b0803f 0x48424f86e30dae 0x1f0c1d583f5144a 0xc46058875c8537)) (q (w 0x2dc00f87af0536 0x7e01b818105ae 0x124c16b403785d6 0xa64129401f803e) (w 0x192c323815d0372 0x9a4060815902fe 0x19fc3398989146a 0xc0c57841598472))) (q (q (w 0x213c1d5858e82bb 0x27c2c1890482ff 0x208204fc1550606 0x100448b41818606) (w 0xb5e43a8c0a8537 0x78416084730be9 0x137c205431f84e6 0xc8628485f508e6)) (q (w 0xcbe2cc80e7081d 0xc7c19082c104ee 0x2e4c0bf8707111e 0x142458f8b671076) (w 0xc8620e80d70b4e 0x107406b85a71011 0xf440c08ac68667 0x21b452c8793108a))))) (q (q (q (q (w 0x16c428485f50e6a 0xb0420e80d70b4e 0x2e4a0c0c33304e2 0x604239840b09be) (w 0x1cd20c0c41d01ae 0x90c3eb831f05ae 0xc8442b818104f2 0x35c2d38509083a)) (q (w 0x2a220c0c7ed10a6 0x25541f242718a9a 0xc7e2fc83ee85af 0x26b20c0c181105d) (w 0x1f62190c44f055a 0x17fc42e433382f2 0x2e9c2f843599086 0x19a4339888f0e5e))) (q (q (w 0x16dc11c825517e6 0x121422d84b286f7 0xec610f82288723 0x20a21afc35f0a4d) (w 0x21da1e7c81d051a 0x13c0c943ef889e 0x23fa027c4e709ca 0x2dd20a9c153060a)) (q (w 0x81c16a419388ba 0x5240a5859a85ab 0x1f3c00e87d0860b 0x10062d38a1287ff) (w 0xa4e569801d0525 0x64a216c59509dd 0x15142fa41938906 0xa745aa443388fa)))) (q (q (q (w 0x181c2f3443d8552 0xbd417b840888bb 0xb242db85148813 0x1f9c00e87e488df) (w 0x8861d782208a2b 0x14ae1c286ff0a55 0x162e21285ff11cd 0x33c13c8191095d)) (q (w 0x8a2c7c5a10486 0x2eac40e82a30242 0xb042c787cf084a 0xf3a011c5a104ee) (w 0x27cc4128bd314ba 0x19bc33986550e5e 0x5dc2c787cf181a 0x24cc3db85a104f2))) (q (q (w 0x1d9c0118a59103e 0x168413c81910336 0x47419a88248047 0x295440f87b709ee) (w 0x1f3c52c879f1726 0x2f343e743358b1e 0x1b8c33987b70b1e 0xeac23d8121093e)) (q (w 0x165627984d8879f 0xf3c5d645af8b2e 0xa3444889f48bcb 0x16b435485430bca) (w 0x8dc2c787cf0b42 0xf3c412428d8b2e 0x16bc40f828d09ee 0x10945d5822b103a))))))) (q (q (q (q (q (q (w 0xbc0168335083a 0x8dc2c780ff0176 0x1cf2016c0230492 0x1edc11b80bb8702) (w 0xd7418d8996851b 0x151c2bc85bf09de 0x17cc48a88690a86 0x11ec14684331782)) (q (w 0x5542cb87f71756 0x13dc41284fb0f6e 0x3cc0298290851b 0x1b8c38982970416) (w 0x2f341d9813f0cde 0x8dc2d0828d043e 0x9cc16080230b26 0xb43b3819b0322))) (q (q (w 0x1f3c27d87b702aa 0x2c7c40e83ab0b1e 0x1a0a079c4f7104a 0x1e04414413f92ba) (w 0x13ec41287b701e6 0x3ce2c787cf09ee 0x207415c85510f6d 0x10742128bab0456)) (q (w 0x1f3c2d080f30b62 0x64401182370b1e 0x3ce01687670336 0x207415c866904ad) (w 0x13842128bab029a 0x3cc40f84f314b2 0xb43b3819b0322 0x165c11b858f0f9e)))) (q (q (q (w 0x16b2011c0cf0046 0x2442016c5a10c0a 0x6ec0c6870f040e 0x66e15282de81e7) (w 0x96012822d1891 0x82e04f857f0c3d 0xa360a3814b09d5 0xafa148c4fd1711)) (q (w 0x7240a28149037a 0x1e642798b8c8393 0x5140de85c90f02 0x1baa0dec7a50296) (w 0x440058015125a 0x13ec0de86b48573 0x44005801509ee 0xafc0e4877c857f))) (q (q (w 0x97215fc5c9147a 0x12843cc86d913f6 0x4841d583c5010a 0x1e543d283050892) (w 0x176c2ee84af0032 0x2bc5c28b310bae 0x52400a8b1504be 0x167c0a280110016)) (q (w 0x23e45e64149883a 0x2c43c6830305fe 0x1ad410f82290eb6 0x1e9452c86cf09f6) (w 0x2e1459885b10f2a 0x8e420e859f0296 0x2c00881490e06 0xafc3d682b9002a))))) (q (q (q (q (w 0x72400e84ae8293 0x7260a487910022 0x13ac273854d1145 0x52c0a3859d09ee) (w 0x8a600887a90292 0x52c0a380110989 0x13cc6388a0e84bb 0x7436a803704bf)) (q (w 0x97435a81bd0f5a 0x72438182290b3a 0x51c3d481490f22 0x2c00a81c30296) (w 0x14b452040378022 0x51c008879a8293 0x1540e940118296 0x70e29b84da837b))) (q (q (w 0x44a0e4c3cb1605 0x5144ba40fd81fa 0x2ca4157414b8296 0x111c0ae89008453) (w 0x2be424c425d8756 0xbf428f88668573 0x97e2ce825e857f 0x12d2182c3670969)) (q (w 0x3841b8433588b6 0x106c068891286cf 0x103c20e88148703 0xece01b82f705ea) (w 0x24a41d9859f1029 0x94415a43b387ea 0x173a0d4c1a90bce 0x114415f4251887e)))) (q (q (q (w 0x13941028554857f 0x2dc36a420589d6 0x2b4c12786b30042 0xd441a2834b0766) (w 0x2d2c4ef43cf806e 0xa22257c5170a32 0x166c10285c709e6 0xbe42ab85a10486)) (q (w 0xa4c1e782f705ea 0xd141a883b3016e 0x9a2144c0370696 0x1144368858d1322) (w 0xde44d244c5887e 0x5442c084c5063a 0x1bcc62184cb02ae 0x1af433f886f13ee))) (q (q (w 0xde618186c10d6e 0xba4359835307ce 0x1b3c18186eb078e 0xbe42ce8af709e6) (w 0xf3c35a828905ea 0xbcc14986e5095e 0xecc56980b70daa 0xdc1a883450696)) (q (w 0x13cc36783031542 0xbe42ce84af15ee 0xf1c1e782f505e6 0xecc14986e515a6) (w 0xdc1a5834506a2 0xa2614480b70daa 0x1acc3c080c70d69 0xecc569801d0dca)))))) (q (q (q (q (q (w 0xdc1a883450696 0x25a2149c2890e06 0x155c14989df09e6 0x2b4c00e82f305f2) (w 0xd441a2834b0766 0x13ec5144293806e 0xa4c36a82e98b3a 0x7c3c086e4879f)) (q (w 0x167410284f30d9e 0x1c0c17a82f90aae 0x1ad414986d50512 0xd2c1d98ad3079e) (w 0x205401b8351068a 0x122c09781f68527 0x15ec2bc84a683ef 0x2b3c16182e485f3))) (q (q (w 0xbe617c85ca8587 0xf3e05280b30dd1 0x129e03080650dd1 0x12be2e9894713a5) (w 0x9642be85831459 0x287c28942598c42 0xcb2262c8f910ea 0x21b4570432d8246)) (q (w 0x17c49244db9166 0x147e2b38b4a89fb 0x9c22a8c613058d 0x14bc26a458f864a) (w 0x16b610f82288b27 0x12620cdc21f0335 0x2bda2d7c337158a 0x13043c2404b8096)))) (q (q (q (w 0xaac08f82e68baf 0x17762ff891e8bb7 0x16522f2c48316f1 0x7e461145958982) (w 0xf8e03a895107c6 0x179e16482391351 0x97c42645e98556 0x1f1c53f853505a6)) (q (w 0x17411b85970582 0x3b413c827300c2 0x1c7c2ff85a1148e 0x32405883df0c62) (w 0x29c372842511ce 0x32609782eb016a 0xb740aa8a591099 0xb2438f821d023e))) (q (q (w 0x2cd43ab425f8eea 0x21745f9822305bb 0x29c3728425036a 0xf7c318871f016a) (w 0xb72111c2eb0162 0x1b9411187c704be 0x29c05a86310162 0x88e1ef82eb084a)) (q (w 0xbac11180c90fe9 0x88e38f82d88193 0x103a12fc7e3095d 0x11ec57142dd8196) (w 0x12be22788d285d7 0x17be3f189790dbd 0xf1c27989c50fa9 0x1f6c00e87df0b6e))))) (q (q (q (q (w 0x1f4421285b3141a 0x16745cc45b3962a 0xffa2d9c5b30f9e 0x18263ef8b150192) (w 0x18360dc86390249 0x2bda307ca0d0fb5 0x17ec30446159146 0x15fc1a946098fbe)) (q (w 0x225439486f10996 0x1f5428c89c90b6e 0x1f3c22a88ab0c37 0x2b43af8609016a) (w 0x30dc39446218c1e 0x16dc27b87db112a 0x1f3c1ff83c70fbe 0x10dc2d9462387ea))) (q (q (w 0x1f42251c4a30b67 0x314c3e446258912 0x1c343e687428c53 0x29c3958703166a) (w 0x17fc3f187db1276 0x1f4431486231732 0x10943e485a10912 0x17bc45587d50c42)) (q (w 0x1e9c3e745ef88e6 0x120c05880590fa2 0xee41df837d0e86 0x1ebc25d8143073a) (w 0x1f5421281b50bfe 0x6d609a84a31156 0x2254391888f127d 0x16dc2f781b50fb6)))) (q (q (q (w 0x1f421bec8ab0faa 0x234c3818b0b1116 0x1f243fe80ed0146 0x225439488c306fa) (w 0x3fc09a81b50fb6 0x1f5431084250bde 0x1eba0dac5b71156 0x1843a189c90d42)) (q (w 0x28c469870300ba 0x109407f813501da 0x18843e487fd1156 0x291c53e886286fb) (w 0x29c3918703111e 0x2e6425587e3149a 0xdf43af84550f9e 0x10943e485a10ffa))) (q (q (w 0x6d42db84730c42 0x120e45587d50a32 0x16dc36f87e31639 0x120c23988ab0faa) (w 0xaa430144a38162 0x248c2378545053a 0x87c32982c90957 0xb2410f84aa8bdf)) (q (w 0x14642db85ee8957 0x6d424184a30f9e 0x1f5c45587d508e6 0x8431241b58f96) (w 0x1f3c0da87af0fae 0x6d6304860f0946 0x10940da85b316e9 0x35406587028907)))))))) (q (q (q (q (q (q (w 0xd8a251c77d0ab2 0x1c3454243638c42 0x174395821f0e86 0x1e7c3818a4d0f5e) (w 0x1f3c46980a70556 0x16dc28c8621084a 0x22ac3ea85fb0fbe 0x16ce24185ff0fb6)) (q (w 0x11541bc837d0ebd 0x292401083530f5e 0x1f2c44f85b3078e 0x1f442db85190fae) (w 0x1f6c2fd87df0946 0x18840da84830bfe 0xd8c21288ab0faa 0x1c242bc8af28043))) (q (q (w 0x6d628c855d112e 0xffa1b1c5831385 0xde63ef83f505d2 0xdf62ce84f31451) (w 0xfd41ff8379003e 0x17e458a43798fbe 0x3cc51f891087ff 0x28ac5744483880a)) (q (w 0x36420444a3893e 0x1f4206cc55901be 0x1f42204c379161a 0x1c0a2d9c37901a2) (w 0x103c05a80a70656 0x167c20e83d10b66 0x20622d9c3790fa2 0x161428d81bd837a)))) (q (q (q (w 0x2d4c3ea89c9010a 0x1b6c2a1854512ba 0x87c2508b3713d6 0x11240f887db0756) (w 0x107409085b30f9e 0x1f443ef87d70ebe 0x16ce20487af06f2 0x1f5c4e481bd1385)) (q (w 0x1bbc28d87d50b0a 0xeac2d786d91166 0x286a0dec9c90faa 0x1b744e18499078a) (w 0x6f434f89f71166 0x150c2a28b530faa 0x1ebc1bc87d10b3e 0x3620dec3ab0812))) (q (q (w 0x22dc24c8473015a 0x1f3c0de83390e22 0x1df420e80b101a2 0x16cc1bc87d10b3e) (w 0x10243d787db0756 0x17d424a82e4837b 0x10745c987c90592 0x2c1c3a8458589e6)) (q (w 0x1f22251c3ab0946 0x12545de88df0592 0x14c02a81330946 0x27b42d588190e86) (w 0x16143e787d51392 0x257445b841d0162 0x1c2c3888693111e 0x1f2c19c87130e0e))))) (q (q (q (q (w 0x16cc1bc87d10fae 0x10243d7821f0756 0x206402a83228673 0x187a251c3ab13da) (w 0x208c28e888310d2 0x1a94459888f0e22 0x1a5c251869f0d3a 0x11144e486810cca)) (q (w 0x125405887cf0872 0x16cc1bc87d70f96 0x1f541d584090f5e 0x127c2f682e48b0b) (w 0x1a9c4fb86930dba 0x199434b84a28b5f 0x1f2c21c84451392 0x16bc47787d50fae))) (q (q (w 0x150c2a28b530b0a 0x16cc1bc81bd0672 0x1ebc3ed821f0756 0xde43e883ff0812) (w 0x75430f41bd8fbe 0x1f4a0eac8b310da 0x6f60de83398042 0x5a426b896b09b1)) (q (w 0x1b5c4478c7682d3 0x111c12e84990faa 0xde61d581bd0b6e 0x111c1ffc97b0931) (w 0x28605089448813 0x1f3a251c23f0665 0x8642b2437986f2 0x16162d1858e8433)))) (q (q (q (w 0x14be186852f1851 0x1f722c7c0d116f1 0x10742c745af8042 0x1b843e4458f8b3e) (w 0x16122d9c1bd0b42 0x7cc2f9458589e2 0x134e02e84d283e7 0xcdc19f80390645)) (q (w 0xc8e09483668073 0xcde23e839f0931 0x9e21b3c32b171d 0x12662d3824901b6) (w 0x842e486051239 0x1f7459987dd037a 0x17be06f83668bdb 0xc822fdc2c91399))) (q (q (w 0x25544d043218b6e 0x1b6445986e30ce6 0x244099806e8c13 0x81c2aa460f811a) (w 0xac1b783148c43 0xc0c28c86188057 0x44230cc86d1166 0x91c07b827d0102)) (q (w 0x18960908b688c47 0x95a2b1c0670ac5 0x9f2314c2390cde 0x16940c6856d040e) (w 0xa3c04c8a788adb 0x13042d2809d0b36 0x2ac270409d8486 0x13040c681cb02d6)))))) (q (w 0x9e200ac09d002a 0x169400a82430132 0xbd40b784e0802b 0x13940a381910133) (w 0x5426085a509ce 0x13b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,1769950938648330244),(6,119860593524869),(8,135255501226147),(9,119860593524871),(10,1044961019913740435),(11,119860593524883),(12,702641815212294172),(14,16979255381),(15,1139536064345866327),(16,136904298627124),(17,136903426236500),(18,596757223680571428802242297989),(20,762603104460553610464632094726),(21,14228693133),(22,9298280541413795692727),(27,163),(28,12102532333116357984324),(31,810740847498403892),(37,74357498213472275128451223),(39,74357719601438150570131624),(45,4169401061503286976544),(56,446469242895869996771437017549746372493318),(57,1260136396401866434387356802673916730325147654),(63,1108009767509811343),(64,113260906021007),(65,609138741206436250720534855813),(66,4169419077552741957661),(71,72845455256526777146785932),(75,1270064574820999191),(76,4706086072897311366551309839908998),(77,72845344589573134576918664),(78,8781695140107606483125),(79,454917444138868777),(80,9076816015442857910427),(84,1026920231379976292),(92,14094852772111974023247),(93,1724934186177282089),(97,1116972981668618372),(99,92915846799445),(100,136904298897532),(108,9076798002144061177988),(115,136902553690209),(120,1080982672120094832),(121,127555631177878),(125,9224371956933029240979),(126,549711270762787296477539614862),(128,10957820880733260390441),(129,508960090381336593),(130,4501446951832616607794),(133,7564052382712339865754),(141,8191336262859966857351),(149,67),(157,1121522215793647785),(158,116561924366501),(159,15532667470152347230225),(160,3210102794234831904775),(161,9445746396616225054880),(164,139104396026020),(165,127558718431395),(167,56660493503362819431185814079968264198),(169,3136315816840482070533),(172,71946615457366743205456400407167615016),(173,4612194980716792684626),(174,15385147569556373119061),(175,93098061459254595981475844),(176,436896998315450390),(178,10957820895027448496164),(180,76171182117838041390588037),(184,810742502202318980),(185,1026915284316102788),(186,1026919682631049348),(191,202326246514785),(192,7181353014),(193,8191174121176740053134),(194,623994323909329235074583462020),(201,9445872500154771898583),(203,792375319181330021054232731685),(204,279802257308662908634049880069),(205,11806479219254102499369),(206,14906410425567597207584),(210,59152937974807478921969945592753242158),(211,1085495068713214127),(212,633901773380059421368768503958),(215,436900843653201937),(217,3023159),(218,37783101322569310590861380),(219,1531292599292977237),(220,1769972931565568044),(222,136901278269492),(224,1932099771653857362),(225,9335083949870273822884),(227,4612109404625277739030),(228,767606847874621819445362221106),(229,102266259734690),(231,14020966716625668907040),(233,32039670540121858879045636),(234,1032552009588889069490044239940),(235,1603336999258267693),(236,71335183677961894102442152),(237,9445854497301805596841),(239,74357793271305461732589734),(240,8191327264456335212694),(242,1121496924207546530),(243,15101255842),(246,1720545485649223727),(248,139104932995288),(249,14094960856855441293390),(250,1139547060267884750),(251,123708950937735),(254,4564057206446336809721012212007047),(257,4612109407375734775863),(258,9076879075734185427142),(260,309519165997544756919495245870),(261,1531279404347858985),(268,13577312604387119833129),(272,111233277801849628905512977),(273,9297861626372691501104),(274,9335097462316812542088),(276,4169459609947844509728),(277,1121513967241732246),(281,279807395833728110513388732462),(286,1139547611097506004),(294,837769598330101906),(296,14020088513048997437500),(300,4612100396326377136164),(302,4612194980717128302677),(303,445705566861896854066581282848),(305,1842034377115516977),(306,116562259910788),(307,9335137994713995837608),(309,28412966863738020437499911),(311,68725315903517),(312,9076883579334014132422),(313,104465886920854),(317,495449840583925815),(320,117661570228367),(321,130870721258093759498174490),(322,15054263590886797008958),(323,210014909087799),(324,9187293780513253261425),(325,3579082725449863135264),(326,135255501095075),(328,616566985794377865346520776836),(329,80273342496881),(330,14093861973047596662828),(333,977399330800853158),(335,1387177408666705956),(339,1080982672119824400),(343,1657386792662081584),(344,851279847053607069),(346,1139514621251829917),(347,15385147558010427047996),(348,3579091739247865626692),(350,1010270297401675909507230244912),(351,14021056788619625930829),(353,1000352269719127415096804188192),(355,122113314174696520581120029),(362,131404458836150),(363,12545173129390964834357),(364,423372453860253744),(366,9076770979996205891731),(369,62128246087728),(372,16711852201),(373,4612122918174616682528),(374,7464233777429254097189286195888156),(375,100066832932904),(376,26374602851),(377,887298196832829572),(378,896305396087570564),(379,950348591616016516),(380,14020088505353087189077),(383,69124845813161177339997445127120748585),(386,77379554490087315038904480),(388,30527885972708529082277920),(389,3468379745757912539158),(390,1031444175731146949),(392,117109262975004),(393,1116978477884153938),(394,116561924366468),(395,779215654804922503),(396,125358554259588),(399,9335174030110769193057),(400,4612122919271846379549),(401,67103315912816914985099409),(406,1441205211099373585),(407,616568496471987488773918343265),(409,2150098843603716459575852614696964),(410,77379554490088964776173728),(411,193520556802127),(412,136901278040116),(413,1153060608063275196),(416,15053020595190753755202),(418,923326993851793540),(420,1042383296179603753576398757956),(421,932334193106534532),(423,37783433323425292444385340),(424,986377388634980484),(425,37783433354955438108090450),(426,1139543211977121952),(428,9482761497890326970464),(429,136354543165644),(430,59152937974807478921969944492704645156),(431,13429734148748914237484),(433,1531279404817883187),(435,972895731106103431),(437,3726625153941189836841),(440,549700692145365843807141281937),(444,75263454501207980819333172),(445,4612194959274168213557),(446,16711983317),(448,15101255878),(450,1842030525603495980),(451,1139547611097506012),(455,77379554463060768196919446),(456,8302021240249244057760),(464,75264081388756515145891888),(465,76473634906643487004221587),(467,12282331286),(472,34155881083294467783729181),(473,118207298977924),(486,188022595969046),(487,117659891974230),(490,8301967182756507205777),(494,981902380739747986),(497,4543789646985221830500938738106503),(502,136904768659639),(503,37783101282034712773394461),(509,1540282755446136851),(510,17614238568164229386743444048581828614),(511,37783433305411993916276796),(512,972895731106496695),(515,1842025026367488016),(516,37783433305411993446514748),(517,999917878962077846),(520,3121521),(533,633901772789696058665725083805),(534,1108016364378439846),(535,140754200338648),(537,1720437186572705854),(542,309517049860838085356178350126),(544,15237834854881672486934),(549,37783433354953239219011661),(550,1585320400316006429),(553,175925014896672),(556,1657386792527863849),(558,76473708756679523212951740),(559,62126098391085),(563,9076748448252361490582),(565,446468079719961639672241948649216935002116),(567,4612194980714644955184),(577,72544109443527281709867174),(588,118209782268051),(593,2150098842696874520912291057254404),(594,436896996302168086),(595,963863238788849750),(596,1396146124611772457),(597,20771479608898340289803018987429543977),(598,1076474122610147478),(599,563003285977071668),(600,77380144799411771899838671),(603,92368641335345),(604,4564012633351515192301978322608263),(607,26643038307),(610,126035128835757662777286697),(611,8191327264454925877398),(615,12282380457),(616,945889562248423569864027463742),(617,936836693155217543),(621,15385039471619370156068),(622,8892375604549394137252),(624,1044961022799675556),(628,130857454583974),(630,123314344747336099095494722),(638,1044931881915785351),(640,88517128986677),(642,139104395993301),(645,33854018603818425759678508),(647,139100301295703),(648,1657386792527700016),(649,11363649245956354228265),(650,1139528367697477686),(655,9482747982701116825796),(659,13429734148748914294828),(660,534838459538362331154197323812),(661,307042076882518952194490089516),(663,8892362087703735025869),(666,30527664611779644701933609),(670,11363649245956488470569),(671,131955690618992),(672,1135039063399170220),(677,1648379043718479918),(680,53171269930239331421684263434072408068),(681,71335183677961896854233301),(682,131957436039342),(684,8191327264454925795460),(687,140754200207543),(688,4058720597062372016160),(689,1085495064887869585),(694,8560320675133160546454),(695,5132024103121443089841977275252868),(697,8892168410377017901201),(698,77380587539282836839481501),(699,1657454962584330281),(706,132506520838351),(707,1585320401457242144),(708,1441176622521909277),(709,136905372737719),(710,14647106643980540108804),(711,136904097620183),(713,8892375604550803497156),(714,136904567193764),(724,30528956037008634526974032),(725,1477242804748230673),(726,4169459609947844452384),(727,15100969012),(729,115461603364233864058429492),(733,15237573608719084118071),(736,1044961022799651021),(737,72544109497576526230200526),(739,138555311210682),(744,37783433323425291303231529),(746,138549270642716),(747,1044961020920389798),(748,1107989974220161159),(749,1441220603456757777),(750,1121528813736173784),(751,9076870068534930751694),(753,3578947602616963858461),(754,9076811514592278274198),(755,32989040255008),(756,562980193548107805),(757,16644743196),(758,118211795648564),(759,118761685926023),(763,262470492037476332793527386156),(765,1441205210763829265),(769,2535563671855448907461402672087084),(772,13023838211936069525533),(773,229254349103186),(774,262472304688200871703444946960),(775,515044718053547153251739172996),(776,563000536660934709),(777,1823994134176776196),(778,609136625364836948641389543558),(779,1842008532686258180),(780,1878069771674361941),(781,68915413108912480399826996),(782,188574432215095),(783,186923755413586),(784,131957436039359),(785,4989982851225372839189438702731408),(786,563017030140936221),(787,563003285574426694),(788,233100156510244),(791,3252503),(793,3350807),(794,3350811),(795,1477234008655208465),(802,3350821),(806,139104933036257),(810,3481897),(811,562997787881807901),(812,3547433),(813,126035017979635242799349786),(814,14352044320389790793794),(818,14499618272979467206722),(819,56494705102122083274512523221138948124),(821,1878047778421514276),(822,436896998315573277),(825,3547445),(831,3547447),(832,14942340130748496445506),(834,193520556802065),(841,3547457),(844,3252551),(845,3318087),(848,508966136084504593),(849,136901949841586),(850,3514697),(852,1121527164670066785),(853,9445872495206566863053),(854,5132024103121443089840328007811204),(855,3579091739247865643088),(856,68725181661213),(858,756685010740740136),(860,1441185968370745361),(861,1711436586065559605),(865,609138741206436250720534855814),(867,8560320698775009263749),(868,3726625153942196477988),(869,3514711),(871,1026900988382969956),(872,119688268305299409180672066),(873,186923755429973),(874,954843394345042004),(879,210015110283319),(880,1720443783642538039),(882,1134987379439861884),(883,1080944183911415920),(884,963850593599782998),(885,819735405523927094),(886,9187496479883168915607),(888,3449189),(889,3481957),(890,128150748948012475185659933),(893,1008886589873487968),(902,3481969),(906,32039855025580842439712786),(910,277331515939669825596911108140),(911,138548934582325),(912,1013431976379072695),(921,136354073264332),(940,1126036811409932466),(945,1121528813736091831),(946,136351724003460),(951,136904566480965),(955,1026903737162039396),(957,307042076661112988414421516332),(960,563012082606710825),(962,1044959371652948134),(964,1044959371652948137),(965,563017030140674077),(969,70427898954381372840886422),(971,238047958835236),(974,136901480038463),(975,16711876777),(976,1333121018059104264),(977,3394583760616229994504),(979,3726656681889508229128),(981,74356280534697629862477956),(986,117109263745064),(992,13134536697925339521029),(1008,1441205211233746973),(1020,3468379745758382317590),(1024,187470759501860),(1025,563003283426680870),(1026,210013029621815),(1027,1711436586065731629),(1029,103366241173637),(1030,9445872508951535780027),(1031,131957436039345),(1034,136349240836228),(1036,1477242806694608904),(1041,1657386792527724585),(1048,1441214007326769193),(1054,169328482099229),(1059,12986944723789992796192),(1066,1585320401323032605),(1068,32038674249289998237229062),(1072,1107989974220185750),(1073,210015110283326),(1074,1540282755446382614),(1076,210013029818430),(1077,3579082725450399875080),(1078,3416421),(1079,3383639),(1081,3383607),(1082,3416445),(1084,10920927384338698674193),(1088,1589822349669490710),(1090,136348636864561),(1092,15385147574503235821645),(1093,186923151450197),(1094,1153058410315186389),(1095,3383679),(1097,116558367064148),(1098,14020088513050473963612),(1101,1720550987703746607),(1103,123709554868360),(1104,140754200305847),(1105,117661570228358),(1106,277332120402534598015944507438),(1108,125356473090076),(1110,1116978476005171285),(1112,13135613059886018633764),(1113,3416405),(1114,4612194980717128228946),(1115,3514721),(1116,2892097),(1118,1121531563320475817),(1121,3449173),(1122,123709488275639),(1125,210014908956727),(1126,3137857),(1128,855770251199168654),(1129,5637570588),(1131,562997787882020919),(1132,3137905),(1133,100061195714612),(1134,16643686452),(1135,118759538032776),(1136,131948912214068),(1137,262470492037476332793191841836),(1140,1878047778421571637),(1144,10536779828),(1147,105015844151461),(1148,3416373),(1150,1441214009675595793),(1151,3136315825087020679204),(1153,4612194985664729186352),(1155,3579082728199984545824),(1158,3514709),(1160,1071984266945282198),(1162,210013231210558),(1163,116010759012502),(1164,77380587521269540660576461),(1169,4612194985665198800944),(1172,10134519894),(1173,968374537145335958),(1175,4169419054460850004009),(1176,1391681012522254396),(1178,4612235508163488948260),(1179,125907370434729),(1180,136904768684247),(1181,208915598639164),(1182,4612100382582146220070),(1184,170427993702438),(1187,3121473),(1188,121510263562405),(1190,1445681871416770568),(1192,67707742001203571661652110),(1193,30527590802285351592599560),(1198,3449161),(1199,3579091732649654616072),(1200,3579091732649788833800),(1204,76171182117838041390874820),(1207,1139514621721690274),(1208,8560320698774472663204),(1209,3449129),(1214,1387141674270367780),(1216,1540284404713799750),(1218,139102919516317),(1220,1396149973036736550),(1221,13134536697924198768681),(1222,4501442454832206561312),(1223,8191174119527472611470),(1224,262470492037476332793527459884),(1225,1032513327947685111154065711186),(1226,136905708339425),(1229,169328347856925),(1230,170427993727014),(1233,233650919079944),(1234,1540282755446382662),(1235,562996688168976413),(1236,279256165802983456),(1237,209462670016580),(1239,1139547611097129129),(1241,4612235516959112167456),(1243,68725114380340),(1244,14020088513050473570349),(1246,1108005919353659542),(1247,1585329197751713809),(1248,186923755470933),(1249,1531279404817883218),(1252,1026919676791791668),(1255,1026920776303419446),(1256,15385147574503101579341),(1257,1441214007192395808),(1258,34155881083315910609518624),(1259,103366375415972),(1261,1008906931979452512),(1262,454911396824916009),(1263,1026940575633997924),(1264,16980582641),(1265,9335174030110769184956),(1267,67102135271651103980306574),(1268,563003285574426679),(1270,1477236208819634246),(1271,3579051200253008281629),(1272,3984951637365066612804),(1273,10920981453922841731110),(1274,1720443784515035223),(1275,3481929),(1276,180875367694404),(1278,9224227824150620029085),(1279,9335097462319832473764),(1282,1477242804882251784),(1283,1585320400987529245),(1286,16712081633),(1287,136904567210150),(1288,1540284404713824326),(1290,74961592143371466979074180),(1291,563000534983172128),(1292,1711436586065690677),(1296,1927609366165815349),(1298,963862685744357416),(1299,169333045559349),(1300,136905708339413),(1303,594278926303732229409510375560),(1305,4612194980716457140284),(1306,1396163717401862163),(1307,1107994922022486151),(1309,71335183677961894102401192),(1310,16712007895),(1311,131957435981998),(1312,132506990715044),(1315,118758464290951),(1317,9445746394417134698656),(1319,1108016365384032295),(1322,118757994446981),(1323,136905708314840),(1324,16711983320),(1326,136905372737752),(1328,1108013066849689735),(1329,37783433377477284535599152),(1331,210015110283311),(1333,1657386790648406055),(1337,1107986125795221654),(1338,495447640218402848),(1343,131951059410985),(1347,72846082459336082153635976),(1350,210015110414398),(1351,1135032458745126981),(1353,140754200363191),(1354,1585320401255530525),(1355,3579091739247865479200),(1356,136354408882380),(1358,195720251220004),(1359,4259921469269469317458582917785848017274126380),(1362,1720437186371412047),(1365,208924121587772),(1366,1711436585461653564),(1367,972895730905170070),(1368,208915598639163),(1369,202317723697199),(1374,114861087508179586625601596),(1375,108312969494662),(1381,2271899778577775274351287710793772),(1386,176479804309566),(1387,999917878962151559),(1388,1139540462862303419),(1395,14942340134597927993410),(1396,14610298741271156064322),(1399,12987070831177568526368),(1402,9298280544712867446997),(1403,74357498213472275128451206),(1407,1603336999258464292),(1408,210015110414430),(1409,93702007797182400056147986),(1410,999917878961578119),(1412,1603350193599430733),(1413,972895729294057607),(1414,16711868585),(1415,76473265944715673285705885),(1416,99143944872889204607582214),(1417,1117012568382750917),(1418,17181909207),(1419,1585320401456857105),(1421,16980582625),(1423,139104932864183),(1425,100617260548231),(1426,1932094823381745732),(1429,1108003718115508390),(1430,3579091735398031032349),(1431,136905708413144),(1433,16712081621),(1434,14496702599),(1435,34156213124709237045723168),(1436,9335178527112722612397),(1438,8892375604550803300525),(1439,8191327264454925770884),(1440,17181909233),(1445,136905037226180),(1448,1121522214585688199),(1449,136905171443809),(1451,17181909221),(1452,209461126332464),(1455,9335174030110970544343),(1456,169328817659957),(1458,1724986965352947794),(1462,3578947606465455996957),(1464,14564368470),(1465,70126147164364328817426564),(1470,16711950505),(1471,8892344050210917433480),(1472,8302034753247350751377),(1480,17181909161),(1481,136904768684215),(1483,210560503685170),(1485,9187442419644270657686),(1486,9335097462319832539309),(1487,170427993702422),(1488,170427993726998),(1489,484580037223544979833145699940831188074540),(1493,136903760986196),(1495,1121528263174127700),(1496,16644284550),(1497,1013431976714764496),(1500,1134986279256858705),(1502,4169459609949992108080),(1504,1720435537305329726),(1505,508960090515554321),(1506,68725651447861),(1509,1477234009930588228),(1510,1387164214124494889),(1514,17614319690372888063741565640026431525),(1516,117661570228361),(1517,10920927384338698674184),(1519,70126147164364328347664516),(1520,118757994422408),(1524,1711436586065633325),(1525,972895729294246024),(1527,1842030525804879918),(1529,32989040255024),(1530,135252212596902),(1531,175925551824928),(1532,136904768676023),(1533,1585329197751697495),(1534,210564865777717),(1538,1711436585125773371),(1544,1008905831326974048),(1546,14905446623357811671084),(1548,9076843043636752343175),(1549,169328347815977),(1551,15053097165180512075842),(1553,7305658333200229924999),(1554,210013029638203),(1556,132506990715076),(1558,309517050045359578635926356034),(1561,1135026966690889852),(1562,1819512527668027438),(1566,10804756496),(1567,77380587570808034231074973),(1570,125907236200617),(1572,105015642783906),(1580,32039855016569794759639046),(1581,1720442135448633391),(1584,68725986992181),(1594,53332153114653),(1600,9150287690828062826578),(1602,1117016417277452433),(1603,77380144799410672119316625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2675784 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16940c88a370f09 0x2052055c2430982 0x13540a3c5671526 0xbd41a582f3040a) (w 0x5426085a50156 0x27601b80b3013a 0xf4c18685930025 0x13413e828f0b36)) (q (w 0x72c12184e31146 0x4426081a7167a 0x2ae2a685a5013a 0x63626c86c705e5) (w 0x6440c6816f028d 0x130400a80ab09d6 0x13542d2809d0022 0x13ac0c8818d157e))) (q (q (w 0x4400a84c10156 0x632055c5a5013a 0x13940c882f502de 0x4400a84c109ce) (w 0x1b9a0a3c5a5013a 0x6340b7827d8526 0x1342b68a3e831b 0x13040c681910f0a)) (q (w 0x27400880150486 0x51c05581470b4a 0x16941958c188023 0xbe01782f2813b) (w 0xbc26c816f0765 0x27400a85a5051a 0x262017c4c10022 0x130404e80b7002a)))) (q (q (q (w 0x2dca008c011005e 0x4400581450296 0x70a005c4c1016e 0x460b7800d061e) (w 0x1f1c3ae84550b95 0xbe2d285d8802b 0x90c04cc0d31645 0x2ac059827c8157)) (q (w 0x2e052800b09e2 0x51e3db801d0f71 0x20d20a5c30d09a9 0x2d2a0c6c827003a) (w 0x26920e1c37306de 0x91c47b428d8c3a 0xf4e10e85da86e7 0x138e1a183470921))) (q (q (w 0x14b461489490291 0x13040b384e08adb 0xc941c0459389f2 0xb7c0e885cc8b37) (w 0x109446f41d18552 0x20041f345cb825e 0x116c23187328bb3 0xb7c4a3893a88b7)) (q (w 0x45a231c2c90556 0x12342c745db81ee 0xf5609883d48b1f 0xb72138c4f104e1) (w 0x140c2b142dd87b2 0x10ae238842a8ac7 0x362295c5070a55 0x142428540d98b46))))) (q (q (q (q (w 0xdc609483708a17 0x12e226dc30309b5 0x7e402744b981ba 0x9f22b8c57109ce) (w 0x59c5ef461d801a 0x7ca315c4c1188a 0x307c382834108fe 0xbdc20086ea8c5b)) (q (w 0x7440f42f585ea 0x17fc64342f7905a 0x18c61d288468803 0x1bea31ec5b71129) (w 0x15c2065c0cb01aa 0x168c0b7816704ca 0x13c46148a410982 0x15c608f86b884cb))) (q (q (w 0xc1624483051495 0x142a255c4ab0c79 0x121419a427f84fe 0x4d438f89a8866b) (w 0x31a31ec239023a 0x31c414463f90ae 0x20dc3e388570192 0x190420c879e8c83)) (q (w 0x297442e44198f8e 0x1744fb87570b56 0x2941f386e50d7a 0x1fe405e889f14aa) (w 0x10640de8a59151e 0x4bc21282c908e6 0x254c42645ab878e 0x30d40bb831b141e)))) (q (q (q (w 0x21bc254899d07f2 0x87402c885710e6 0xd6418d8a048c83 0x10bc26085dd040a) (w 0x1a745ed884d09e6 0x16410e86410c9e 0x109423984190926 0x16742d583c70916)) (q (w 0x674200885c8c83 0x266c3ba812508d2 0x124c42b86890cd2 0xa141fc419d8eae) (w 0x19040ce886f111e 0xd5c09784250592 0x184c242848b1866 0x11cc13580bf0c2e))) (q (q (w 0x54c40b858d0c76 0x10641e385ab0472 0x54e23985ab0616 0x54c0cec0c91051) (w 0x30940ab833282a7 0x28d40d181a105da 0x223c38882df0ae2 0x1474349867f0cb2)) (q (w 0x1a84353869d0d4a 0x213454787a7067e 0x205c42b83af14b2 0x9ae10e80590592) (w 0x124c1358a0d10b9 0x32441484250832 0x9ae05286e48193 0x3243ab80b3166a)))))) (q (q (q (q (q (w 0x120433340c9884a 0x205c42b886508fe 0xda45d942ed878e 0xbec21b8b4b12d2) (w 0x177427983e71116 0x215c05f814f0982 0x1f7c11c8141102e 0x5064268419078e)) (q (w 0x22cc365899b05d9 0x2e8433b867d11f2 0x8e40a984930282 0x8e41b580c90fbe) (w 0x10641e380c90fbe 0x150c14340c9833a 0x21b457f414189ce 0x32621280c8829f))) (q (q (w 0xc1452583891865 0x4bc21283810b1e 0x32445087f482a7 0x2c920a9c153106e) (w 0x32441b42ed8afe 0x34406787f5060b 0xd5e2e387588617 0x103423980a30445)) (q (w 0x106410f86e507b2 0x124c0a983590592 0x88e212859f0616 0x18f4185842501d9) (w 0x2954111436b8592 0x10941b58381008a 0xc14164863d0616 0x295452386e48447)))) (q (q (q (w 0x9dc1398249025e 0x55447f43058582 0xf1c5a8884d151e 0x2c2c13c8837046e) (w 0x3b42d08043008a 0x5dc4a682de86d7 0x92405182790e3e 0x2954029836b0dca)) (q (w 0x4bc2d0821f01da 0x88c3fa85a1060a 0x124c0a98359084a 0x227a0a9c30b0832) (w 0x29405986e50086 0x10942d0824304f2 0x88e0a981bd0616 0x1140648381106d))) (q (q (w 0x3b452a80a50dca 0x6f411187f5025e 0x674212830b02a6 0x11fc2408c588193) (w 0x67636488fe82a7 0x65e33f8693032d 0x9aa111c0c910bd 0x3dc085426b8166)) (q (w 0x281c61e87750562 0x1a4c45b83150bf6 0x290439e873b0062 0x159c2fa81cb1696) (w 0x2d042a1854f167a 0xf7c3d68b530982 0x88c42182c908f6 0x1344a8410b90be))))) (q (q (q (q (w 0xe4c03f82071146 0x1c0c2404d947e 0x13041028af70686 0x13433685d480ff) (w 0x2d4c260807f0636 0x9841ef83f509e6 0x88c421885f0b3a 0xf1c54788fe80ff)) (q (w 0x155c03f884d02aa 0x1fe3ef82390f8e 0xdb418a80070c29 0x21bc23d83fa8563) (w 0x88c42182570cd2 0x11ec42143058472 0x1c544d2430b8446 0x21bc48683e50872))) (q (q (w 0x23fc12b86690ce2 0x88c42183c710ae 0x1f7c182830b0472 0x16542a682b084af) (w 0x21345a984c11482 0x13dc12b814d02aa 0x1f7c03f885d0b3a 0x88c42183df07ea)) (q (w 0x1fe13087c710be 0x16fc33f83331281 0x284414686cd0afa 0xa1212bc161017e) (w 0x16a435b83a5111e 0x95c18e84ed1386 0xf1c0ab81510c2e 0x58405f80c10592)))) (q (q (q (w 0x1cd41d2862c82af 0xf1c27684db0b52 0x12f42a1827a84af 0x5e427584e9070a) (w 0x15c0cf87a102ee 0xc6c18e82570c2e 0x58405f80c1078e 0x15e40a7419f82ae)) (q (w 0x67c508828d0d8a 0x2134547815702ca 0x205c42b810b0592 0x1fc3e382231086) (w 0x217c27b85570b3a 0xff40d1407f8616 0x2a3c0ab85a902ca 0xeac1d082e3109a))) (q (q (w 0x58416480c1017e 0x205c42b821f08f6 0x1f1c1118843078e 0x1fe03f885d10be) (w 0x2bc085cc750ee9 0x217a0a7c2231086 0x53c0de415789ee 0x298455f414f90be)) (q (w 0x76426b80a30126 0xac18a836d06ca 0x2b42d084c10522 0x2a3c0aa819c8057) (w 0x1d5c0158165909a 0x47409081230eea 0x88c42183c707be 0x93c03f87f510be))))))) (q (q (q (q (q (q (w 0x16520cfc7c7029e 0x6bc4af814d05f6 0x210c3ab8bb900b2 0x7663e3885f0446) (w 0x93c1ef81330055 0x1fd40a7816503b2 0xf1c42f87c700fe 0x88c421847b033e)) (q (w 0x55c11188430216 0xbfc25e8afe8057 0x55435e88b30de6 0x2774426410b8606) (w 0x217c0a784f30f8e 0x1fd4016885e829f 0x53c015822300fe 0x2943d5402d8c7e))) (q (q (w 0x181203fc2430166 0x32451e8b150a06 0x20a4016883710be 0xf2c62c414f816e) (w 0x55e1f583e50792 0x2bfa0b2c2431255 0x2964547415182a2 0x112423982b9033f)) (q (w 0x1743ba8b051772 0x210c07680af04d6 0x20dc42f841d0192 0x34405b8829005a) (w 0x2dc414802d106e 0x1640cf886a83b3 0x112409687571772 0x53c3e380af0eea)))) (q (q (q (w 0x210c20e81d9023a 0x20a401688370192 0x1a4c2a8414f816e 0x128443586e300aa) (w 0x53e0a7885e833f 0x15fc58487c103a5 0xb145ac8c0483a7 0x6f43ee41d9853a)) (q (w 0x1f7419c84af0447 0x1d7c090825e84af 0x95c2d787d311e2 0xce212bc2230a32) (w 0x14642b2870902ba 0xeac19c415d8446 0x1f7412b821f02ba 0x148c228835282bb))) (q (q (w 0x95e11785728447 0x76a12fc45508c5 0x17242ab861b0c0a 0x843e981bd088e) (w 0x76c45e87da83b7 0x76e2f687cf0b3e 0x1b64135c8b31381 0x1cf434985fa84f7)) (q (w 0x57427987d4850b 0x13dc3ed81db0f5e 0x76e1b7808a82bb 0x1f420aec15d1271) (w 0x237a01fc15d007e 0x1ebc02c8743025a 0x27a402987c9007e 0x1f4401087d3037a))))) (q (q (q (q (w 0x1894469403f82ba 0x6f4146c5b708f6 0x843e9815d0fa2 0x484469403f807e) (w 0x48415583ee8523 0xaac227828a8563 0x298457b428b8242 0xa1437042b997b2)) (q (w 0x16745998af4850b 0x206427b87da85ff 0x223c4fb85b30b62 0x27244e186b70d7a) (w 0x6f44698447078e 0x1f4c0ae87d1007e 0xfe52c87d50042 0x4840ae82eb0fa1))) (q (q (w 0x6f401f844f0556 0x222a01fc0210fa6 0x73414a87351166 0x1f2418e80cf074e) (w 0x11ec4f4862706f2 0x1f4c0de84470b6e 0x1f4421187cf0042 0x23a010c03f083a)) (q (w 0x121c390403f80d6 0x48c58b408f864a 0x6f62c181c882bb 0x1f720e4c5210431) (w 0x1c3422c40218042 0x245210cc1550c52 0xabc2a282330176 0xb2411c85350532)))) (q (q (q (w 0x18a4386821f125e 0x2ee10c81550ff6 0x8210cc0af0ed1 0x13c459e42eb815e) (w 0xb3432d43058982 0x2462166c5bf047e 0x48c170430b8bfa 0xcce0668776863b)) (q (w 0x3d40e583e30d9d 0x4a43cc88d101ee 0x1faa19cc06b0666 0xd663cc8c490dc2) (w 0xdae242848b13bd 0xdb6247848d13bd 0xe6a1b7c3330225 0xed40fe4087810e))) (q (q (w 0x21e022808683fb 0xce407a805d0d9d 0xdb41b581290222 0xce6034833300da) (w 0x1a403a80a30d9d 0xd64305873486f3 0x111c03583790672 0x20e41e3801d109a)) (q (w 0x20b4058881f06d6 0x27f219cc06d06da 0x171407d824b0212 0x1d44ef81cb0d9e) (w 0x1ac3cc807900ee 0x3ee19c806900da 0x20b40fe81611071 0x37406f80410fd6)))))) (q (q (q (q (q (w 0x72c05e89df0d9e 0x176c08c80f901ea 0x4a43cc80fb022e 0x207c034806d00d6) (w 0x142020c3390162 0x21c04883890666 0x72c16a820103f6 0x263a043c7991892)) (q (w 0x312404381c50666 0x3e41b740878f32 0x1b4094808713be 0x1ac020833900d2) (w 0x1b3c07a836e810f 0xce40348129010e 0xa3c0838434810f 0x277c0e586cf07b6))) (q (q (w 0x1e403b8075021e 0x1a419c8041010e 0x1063cc806b00da 0xe0c4718c5b1595) (w 0x2b2a034c8630be2 0xb7c50c83830ab6 0x1a2c39788630be2 0x19a447c8673111e)) (q (w 0x19cc0cb897c80ef 0xeac1528408810f 0x134a06ec5b708e6 0x4a406e88390776) (w 0x37605186cf0082 0xdac269838b0781 0x104094855701ba 0x44207ac0a30d9e)))) (q (q (q (w 0xdb407b882d06b2 0x2241de8257045e 0x1e64199805d09a6 0x1b3c03a80410252) (w 0xefc26940898146 0x2124044883901ef 0x1b3c020812901ea 0x4a407b40898146)) (q (w 0x3d605186cf0082 0x3d441c84470d75 0x111c5fd40f58b6e 0xdac1b68839105a) (w 0x22dc07a884901ba 0x22439a873b10ea 0x181c0fc8c3e8113 0x2cd4201841d00a2))) (q (q (w 0x1d43cc805d145e 0x155c23880df091e 0xdb41b4848906da 0x224426801d105a) (w 0x10426980a30d9e 0x37605186cf0252 0x21241de853306e9 0xdb4238831901ba)) (q (w 0x224426801d105a 0x9f2044c3df0082 0x90425140dd86ce 0x3d6052827c81bf) (w 0x3de41b802d1051 0x24c207cc01d1049 0x9f207dc2ad08aa 0x138206dc0e301b6))))) (q (q (q (q (w 0x130427d859507e2 0x10943f4410794b2 0x1f9412c84470213 0xa94211802114b2) (w 0x840a68a590fea 0x1452083c10702ce 0x2964083810f8846 0x159c35487e8820f)) (q (w 0x45e27984c10bfe 0x29641be841d0a29 0x4260848a5882c3 0xc5426b816f1475) (w 0x228c1a189690a82 0x139c27281bb031e 0x41a027c4c1009e 0x13cc3154107961a))) (q (q (w 0x7e620e8a58832f 0x13520fdc41d0fcd 0x150c08b89f516ca 0x13cc26081090d52) (w 0x2d5c1e381610fea 0x145c4c98708822f 0x87c1d58a63055e 0x1aa42a181170fe2)) (q (w 0x1ec427984c10212 0xf1c0b087f5020e 0x108c0fc87e70fca 0x5843fa85b714b2) (w 0x111c21187e4820f 0x5843fa8a59020e 0xc7c11e41078212 0xfb420e80f68213)))) (q (q (q (w 0x58627981179726 0x18420fec4230045 0xa940fe8201888e 0x2e4c005802102c2) (w 0x13cc5c9416189e6 0x2d5a11ec42303fb 0x1bb411542418c0a 0x92e20e81fc8457)) (q (w 0x8aa12bc38d0781 0x62409d89370906 0x15ba09dc4f30982 0x3cc4ff855502da) (w 0x2c09d80cf074e 0x58427984c10d52 0x41c27983ed020e 0x3ce08381610212))) (q (q (w 0x2c4d7826713c5 0x4ee187800c8213 0x210a0b0c24b020d 0x1094120416d8192) (w 0x20aa120c10703fa 0x10941f68023003a 0x13cc0b081fd0482 0x4220b0c10701e6)) (q (w 0x14b40f883870aa6 0x792084c4f30982 0x2d2c2ca8531028a 0x51626084f3034e) (w 0xbec40e83c71355 0x7960a2823d141a 0x145c26b814d0bb1 0x20ac1e381e51432)))))))) (q (q (q (q (q (q (q (w 0x20742db82a509e6 0xbec11e8a0d0982 0x84084816d028a 0x41c0b087630016) (w 0x101411540f381e6 0x9d413985970f12 0x13ec5c981890b3a 0x1e242cb84ce820f)) (q (w 0x41c27d8207147e 0x42406789108213 0x1f9a084c4fb0312 0x28a420e87e5018e) (w 0x13ec2ce81458fda 0x82084c79f0212 0xf1c45a41618f02 0x7645f4860283cb))) (q (q (w 0x87c55980b90e5a 0x1b143848735121a 0x186436985b702b6 0x14641e387ed0006) (w 0x3cc3f5801d005a 0x56e3f881090f62 0x1f9c0fec03703cd 0xb2c119420782b6)) (q (w 0x223c4348aa5058a 0xc6c4f689f10d3a 0x344206840f08e6 0xeac001857f0792) (w 0x35405683b2847b 0xc6c16e840f0483 0x1d844fc83ab13da 0x3b211ec23d010a)))) (q (q (q (w 0x14c3a281330482 0x1d844fc88190c6e 0x8f41e283d9010a 0x10744e782070fd2) (w 0x1ec42ce815b0fce 0x3cc3f587f10212 0x2d405382f482b7 0x3441e8842306ce)) (q (w 0x56c3f28207806e 0x1fd43c088da847b 0x1fac11e87e7003e 0x1fc408487b101e6) (w 0xa20adc15b0fca 0x1c3455987b50066 0x2ab4397872b0ce6 0x843c082a50f7e))) (q (q (w 0x14640958109016e 0x1bcc3968abc8053 0xc0c36986bd121a 0x146408481fd0f72) (w 0xa401182a50f02 0x264149402982b6 0x8412180b3014a 0xa4a014c15b0052)) (q (w 0x4d45918a550146 0x18446168104847b 0xb8c067823d046e 0xf1c15288450b6e) (w 0x79c41686570eda 0x77a11ec037043e 0x644591804503ee 0x6ec52a80a70d9e))))) (q (q (q (q (w 0x16742e583a7025e 0x56c06780f302b6 0x1e7416f40458162 0xaac49d872f0d26) (w 0x90c057876d08aa 0x114011823d0042 0x3cc01487bd043e 0x1094095810902b6)) (q (w 0x1d9c00e87688053 0xa458f80c8808b 0xf1c0ce402982b6 0x55418181fd1066) (w 0x20943e188490042 0x55447c825a8257 0x1dc41e982a68377 0x1a2c3e1841f0162))) (q (q (w 0x4ac15287c30376 0x21240108b1f0192 0x2ac05980f48193 0x3cc01480c90157) (w 0x2092014c15b0212 0x1cd2064c01d003e 0x20944318447098a 0x1a8c17f82c108f6)) (q (w 0x212442e82a5107e 0xa405580210f86 0x3cc08480c902b6 0x1d4c21180f081eb) (w 0x94c47c868b065a 0x55442e87c3054a 0x3243e1884901e3 0x704338412b846e)))) (q (q (q (w 0xf1c22382a50a26 0x3d411b812b104a 0x20fc42480c910ba 0xa405580210f86) (w 0x3d6079810902b6 0x19bc37984471161 0x372095c671121a 0xf140ce40dd81b6)) (q (w 0x35c1818155081e 0x1d4c09987708383 0xb0452a81af0bc6 0x9cc13e823708e6) (w 0xcac13c849903c2 0x35c5fc81c109be 0x6be0aa859d083a 0x21240d782071049))) (q (q (w 0x2ac01087c3107e 0x3cc084815b0052 0x1e4a07ac0f51066 0x36e06d80dd0492) (w 0x1674351832f04e5 0x12620d7c0d7083a 0x7062ce82dd01ce 0x3741498191122d)) (q (w 0x784073840a81bb 0x6ba073c0d7083a 0x37452a80e7021a 0x3d420e80d70382) (w 0xf6406d40e782b6 0x49c3b440db81ba 0x37608e89d30546 0x8ec14c82c50a69)))))) (q (q (q (q (q (w 0x1d2c4b98878835f 0x14a406e812d0d1a 0x37610f8155019e 0x37415180b10ed1) (w 0xbfc011801f1756 0x3cc084802901ce 0x3760ad802301ea 0x20b42af801f0c09)) (q (w 0xa4073802301ba 0x376079810902b6 0x20b400e8c611099 0x87c085820a8383) (w 0x39c2ce80dd0382 0x67206ec0f301ea 0x51a04fc09f0afe 0xc42085c7b9003e))) (q (q (w 0x39c08587c70562 0x3cc06e87bd01ea 0x7943db419d8212 0x1ee408587c7033a) (w 0x42407980dd0f7a 0x8206ec0e701ea 0xeac14540e78156 0x56c06e80e68217)) (q (w 0x7400f881c81bb 0x20e4055816081cf 0x140418441618f76 0x36c10f8a55023a) (w 0xc0c20e80d717f2 0x584421801d1056 0x2ac01087bb1072 0x7c3c0816c81b7)))) (q (q (q (w 0x843dd82071056 0x36c40e88390156 0x3cc084815b01ea 0x2fe2014c0dd0052) (w 0xfb440e40ab89ee 0xa405587e881b7 0xc0c15285d881bb 0x55400e802b078e)) (q (w 0x37441580db032a 0x20e43f4802909ee 0x944ed402b81e6 0x13dc5868b9b020e) (w 0xac3dd81890f2a 0x1fa2012c0290fd2 0x9401080b313b6 0x2c8c0598c108057))) (q (q (w 0x94010802b0486 0xbb44c540258fd2 0x1bd412d86f30ce2 0xae22a8155055a) (w 0x960128a0d0051 0x36e39486f11315 0x3761e3847b0b51 0x1544fb86991621)) (q (w 0x1e8c35e847d15d2 0xc0c11183e10b52 0x3d622380dd0b6e 0x1bcc19f805503a5) (w 0x1f9a02ac30313ee 0x4261e38107947a 0x223c083847b0529 0xf8407a86b7073e))))) (q (q (q (q (w 0x155c2db85d10212 0x1fb4001802909ee 0x1f941818025088e 0xa207ac0f30fd6) (w 0x3d607a81079666 0x13dc2ce81450b61 0x3d607a87b10052 0xa40f883f5021d)) (q (w 0x7c40fd80f50fea 0x3d601480f50fea 0x1ee441683630a25 0x19cc44788c313ea) (w 0x24ec39787230e52 0x27a084c2a5088e 0xa204fc30302aa 0x36c2e7410f9682))) (q (q (w 0x153419284e881b7 0x299c13f85ce828b 0x223c396886313ea 0x270c29286b7121a) (w 0x3741e3839f06a6 0x37622385b708f6 0x2ae07a80ab0051 0x8ac01085430211)) (q (w 0x3cc2cb82430d52 0x9407a802909ee 0x4241e7802082b7 0x62401280f30a86) (w 0x36a084c0f50156 0x12f41e78021054a 0x111c27b81090d52 0xc0c04c80250052)))) (q (q (q (w 0x2ac07a81890f72 0x3d42db859d17ea 0x2ac41680ab02b6 0x2ccc01140db81e6) (w 0x36e07a802901b6 0x43c2fc80ab106d 0x45a055c0db0052 0x43c2fc80f509ee)) (q (w 0x80401140db8052 0xa9401280f5020e 0x2a43b6410781b6 0x26401180dd0c4a) (w 0x11ec2ab80f31666 0x36c2db80250156 0x41c01080f50486 0x1a0416140238052))) (q (q (w 0x9840018631039e 0x6dc01640259562 0x15c0cf4029803a 0x1124042886b0796) (w 0xeac13080030242 0x8411c83b0810b 0xf4420a83f28133 0x2ae05b80208153)) (q (w 0x13ec2608169032d 0x376514882481b7 0x3ce21d85b907fd 0x3d616f81eb02b1) (w 0x1c8c0bb888f0281 0x41e2db893b127a 0x8c164837b01b9 0x42627d859d054a))))))) (q (q (q (q (q (q (w 0x16745148b0d1035 0xc743a4410f89f6 0x5dc39e85630d26 0x17fc40e88030dc2) (w 0x43c08482c9054a 0x13ec2ce8a290046 0xa345d541099722 0x4244ca881d0f3e)) (q (w 0x167451484fb0b3a 0xc1c235410989f6 0x8cc4c084cb0662 0xfec48a880510d2) (w 0x223c4ae881f097a 0x2d4c354886d10de 0x151436c86d70db6 0x158424f85430a8e))) (q (q (w 0xeac41082610006 0x43e23d80230592 0xca44078b5302e9 0x308c27e83170356) (w 0x2b436a81178316 0x28c01084a5017a 0x1143a480af00ce 0x2eac08781210246)) (q (w 0x1e7c58680dd103a 0xba441489e10c9a 0x13ec011859d0212 0x20ac41d80c681bb) (w 0x8a063c0dd16fa 0x42606380dd13d2 0x43e2238bc50041 0x36c41682b10431)))) (q (q (q (w 0x36e2e483df1066 0x5062b1818b079d 0x1d2c09183ad120d 0x164c41683030282) (w 0x111c084810f01b6 0x36e06380dd07be 0x42611280a5094d 0x1124087c0af0089)) (q (w 0x484483414187be 0xc0c0a080af008a 0xeac1ef8109105a 0x2db2084c01d1066) (w 0xcc37441418546 0x1b8c19b80ad02ae 0x6ac0a687970d82 0xce00e8067105e))) (q (q (w 0xcc0c580ad0dd1 0x20cc081874b0146 0x8411c8141008a 0x8c16484fb0212) (w 0x3dc063801d13c2 0xce06e83df01b6 0x2b407281170dd1 0x278427d80a300ce)) (q (w 0x45e30f815e81cb 0x18bc58181bd0002 0x21cc47c88b30c86 0x1a243458ae715d2) (w 0x3943a588fd1786 0x114419882f032a 0x42401082390282 0x98400184fb0f3e))))) (q (q (q (q (w 0x744f080230592 0x11141ef80db01ee 0x2c3406380dd0066 0x31e06a827c8067) (w 0x21d415b876f0ba5 0x22940d88aca81b7 0x2e414385cd087e 0x223c43a80db1112)) (q (w 0xc344868b10de 0xf1c01184c304c2 0x151c25540b98b6e 0x98400182c91246) (w 0x49417240dd843e 0x9a406f826c81cb 0x692084c2610006 0x15e42de85470a8a))) (q (q (w 0xc46585f5100a 0x21b4344888f04c2 0xb2401141418d16 0x56e073882a82b3) (w 0x840afc0af0ed5 0x5a615282ab02c3 0x10742f88543009d 0x13cc217888f111a)) (q (w 0x11bc41888390d12 0x155c10f860502d2 0x1eec0ac82610b3a 0x16dc2e480230066) (w 0x10fc03b8254809f 0xc11c810708a2 0x17c203bc5b704c2 0x8fc39a84810a16)))) (q (q (q (w 0x115408380db0406 0x83c03b802102be 0x130405c82df042e 0x20ec0ac859d1072) (w 0x13dc2db80330f76 0x20ac011804f107e 0x1de211881d083a 0xd3c4ee845502c1)) (q (w 0x20ac40e83c700ee 0xcc3dd841d0846 0x14d429340778b6e 0x229437e81b1041e) (w 0x10a41b083830d02 0x2e62e686df0be2 0x13dc2ce80770b61 0x13e0b4804f107e))) (q (q (w 0x167400e8a291039 0x36e51e882a80ef 0x8e45e6410780ee 0x1742b8874c82bf) (w 0x295405782890ed6 0x87c172811d01da 0x58405980ca82c3 0x10740af8021014a)) (q (w 0x13cc41c815b02c3 0x1cf43498673020e 0x7a083c7bb0046 0x7440e807709e6) (w 0x144206dc0db02b7 0x15140eb88e30466 0x17d42bc85bd0a8e 0x98400188050be6)))))) (q (q (q (q (q (w 0x5d620e84c682d3 0x20e40b4847301a2 0xb9408e80db09e6 0x21cc436870d0d12) (w 0x8c41d86770cf6 0x87c0ad882b020e 0x36e3dd89e1107e 0x9a401082371015)) (q (w 0x65e05e80cb1742 0x23e40af880b0041 0x4742cc82e50d16 0x16740ba8559081a) (w 0x107414b821f0046 0x2e8a0afc4f31072 0x19cc0b0417583ae 0x8cc0ba86f70d26))) (q (q (w 0x15e42de85470a8a 0x11cc40285f30bea 0xc279883902be 0xa5c0cb883b04c2) (w 0x20ac06d8a3d0046 0x278441f810702b6 0x13cc03b40db8f76 0x1dc0fc882a80ef)) (q (w 0x41e059855880ef 0x6c2c0815101bd 0x2f4065826d04d2 0x41c41d82610006) (w 0x2074181814108e6 0x39c415841d016e 0x1dc41c853d0042 0x1a2c43988f910da)))) (q (q (q (w 0x8c06d82df0d12 0x1eec4f0883f043e 0xdc019804f02da 0x2aac05c401b82b2) (w 0x21c397873d1276 0x8e413080030b6e 0x5b4011804f854a 0x1de0ac801b1636)) (q (w 0x109403b8a5d0f85 0x156203bc0330036 0x1ac43b84087818e 0x79c41983c7015e) (w 0x8452e80b7104a 0x2c6c0b6842500ee 0x39203bc0370036 0x1cbc5318693075e))) (q (q (w 0x6e406e86030c72 0xaa428485470a8a 0x1464237892303b2 0x97c2db82610006) (w 0x87c12f88a9043e 0x207c4db846e8173 0x2e6127821f0172 0x5422a83490e51)) (q (w 0x146418180af0eba 0x2dc05c87bd0f6e 0x5b42db80770046 0x296401981591636) (w 0xdea00ac01b084a 0x5401080b9854a 0x2c6c0b6802300ee 0xbca00ac1590036))))) (q (q (q (q (w 0x2a405a80a70bde 0x2b4043401b87a2 0x21e59f808680ef 0x2aba054c0430859) (w 0x2a41b340c781a2 0x294076827d0656 0x1caa054c3f51252 0x6d417c838300aa)) (q (w 0x1464181825d116a 0x55a02ac3ab088e 0x4b426940cb82f6 0x3763618b5281b7) (w 0x8c130859d0982 0x37e27b80150066 0x37c072c9e9103d 0x37e06d80150046))) (q (q (w 0x36c05680a304f9 0x39c085876c81cf 0x39e3de8849043e 0x167426084f301b9) (w 0x54019802304c2 0xcc06f80e701bb 0x1db206fc0db002a 0xeac14580e78162)) (q (w 0x13a083c849043e 0x2cbc083410b8592 0x54019859d0f7a 0x36c06f80dd0846) (w 0x8d42b58b5681bb 0x1d404881ff03ba 0x13cc5a986c314c2 0x8c130859d0982)))) (q (q (q (w 0x37e09680150066 0x484155844f142d 0x37406f80410eda 0x181206ec0150046) (w 0x135c18a888d0ace 0x1304249859d0b2a 0x37e00a8b5309e6 0x28a418a851f0309)) (q (w 0x13042e4859d16ae 0x41e00a8b5309e6 0x1d6414780e90229 0x153c0e582450142) (w 0x28a41ee860509c6 0x16740b885b116ae 0x130401b84930066 0xd1c00a8b5309e6))) (q (q (w 0x52c1ee83568143 0x6fc29d816b049a 0x130401182610142 0xd0c066800f09e6) (w 0x25c42ca4115868e 0x16743618107022a 0x1724019802304c2 0x545a984f30982)) (q (w 0x13cc5a98083020f 0x8c130859d0982 0x1d3a041c0150066 0x37404187bd050a) (w 0x20e00a80330046 0x1284371869317ed 0x1db4058881f088e 0x54145821f073a))))))))) (q (q (q (q (q (q (q (q (w 0x1ef410f8023073a 0x48407340dd8066 0x8c072801501ba 0x207a06ec083002a) (w 0xb244f4804f0156 0xcc01187bd01ba 0x41a06ec5c9002a 0x15a45a584d70062)) (q (w 0x545a984f30982 0x13cc5a9838d0b86 0x124c04180dd0982 0x28418a4083802a) (w 0xc142b38b4b09ae 0x1c0078a2916ae 0x545a980330d86 0x8c13084c109e6))) (q (q (w 0x1c49486050b3a 0x9842ce8b570d86 0x8c01985c90926 0x20b45a984f30982) (w 0x76a007c0150106 0x1d42ca80df0b86 0x4743a5814d095a 0x19cc4e9832d12fa)) (q (w 0x298406687130d26 0x167436182af000e 0x8c2e4849304c2 0x2d4c2a184f30982) (w 0x841528015105a 0x1ee4419821f001e 0x42a050c0330106 0x2842e480230aae)))) (q (q (q (w 0x20c3dc800f0042 0x1724027400f8066 0x8c2ab80330f72 0x16dc3c582188107) (w 0x540ac80830042 0x15405b881a8107 0x20c41987810042 0x5401987b9105e)) (q (w 0x4ac29e4055801e 0x1b82041c2a502aa 0x11d401240a1911e 0x1eda012c44715de) (w 0x3360f282b10622 0x1e040f282b111a5 0x48401240cd819a 0x1b6439687711796))) (q (q (w 0x2434057869313ee 0x8436086bd1166 0x213c04180290606 0x209411c80f0804b) (w 0x3343e1802511c2 0x172400a80330046 0x962ab8055001e 0x18944c6844711a5)) (q (w 0x5412785b708f6 0x1a22014c15900aa 0x8415282e10142 0x15400a81590052) (w 0x1a4c07a40298046 0x200c027873d0f7e 0x172413080030dc2 0x540198023054a))))) (q (q (q (q (w 0x5640128055001e 0x3c4f488d2801f 0xa409080550046 0x181458a400f802a) (w 0x3c2e480150926 0xa62e4810a804b 0x9427b8a3d001d 0x7400f881e801f)) (q (w 0x12b2027c82d004b 0x17c42be8269017a 0x1c1c08e867f111e 0x98415785ad0e26) (w 0x8c00a821f0592 0x107406340558a86 0x12dc53a8a250107 0xb24256811d025a))) (q (q (w 0x13040258543002a 0xe4c2ce802304c2 0x15401987bd09e6 0x183c0f189fe80ab) (w 0x2361068a7f011a 0x29d423d80831065 0x1c04684ad023a 0x283c0258af70086)) (q (w 0x1f0c42484c109e6 0xe4c1c6805510ba 0x16742a1854d0732 0xb24007803304c2) (w 0x12e1a180150046 0x15620e842305ed 0x20b4041c325018d 0x2d4c4268055004a)))) (q (q (q (w 0x5400780330096 0x1db400480768097 0x12842398449010e 0xb9434888b7093e) (w 0x87c1d582c9006e 0x1ef402a81f11092 0x9441680150046 0x26019800f109a)) (q (w 0x2b4010808901b1 0x48c3b6874f015e 0x20b401b80090242 0x213402a8033004a) (w 0x6a004c015001e 0x20b4004881f08da 0x21344ef8055004a 0x12c00780370066))) (q (q (w 0x1d2200dc1f90013 0xd9434980db0bf6 0x14dc5e08b4b0e7a 0x3c07b881b028e) (w 0x545a985430592 0xcc26084f30c2a 0x167401182610096 0x18540098a290386)) (q (w 0x8c130859d0036 0x13cc260804b0066 0x71408d401b8012 0x27842aa8621040a) (w 0x1674248861501ee 0x3c019849304c2 0x13cc260804b0046 0xf7c00a800916a6)))))) (q (q (q (q (q (w 0x2600481f90036 0xcc426804f0b1e 0x167452b801b801e 0x20cc09f874a804b) (w 0x29d4172847b0d1a 0x12c08e804c8097 0xc6c024860f011a 0x14b4102880f04ae)) (q (w 0xc543568b4b173a 0x9421180f7028e 0x167430a82b9000e 0x3c019849304c2) (w 0xd1c1a680230592 0x150c27984c10012 0x7e400a801b16a6 0x27c41440078036))) (q (q (w 0x5642f187750162 0x5540118239002a 0x1f1c003814f0042 0x1eda004c00f0066) (w 0x2454471401b8606 0x146c16484330952 0x223c3898a9d1046 0xa8414c886d10e6)) (q (w 0x254c328864f0cb2 0xc10f815517b6 0x541d5802304c2 0x27c3b34025800e) (w 0x14fa024c2390762 0x2cb2025c3d10bde 0x1dc416484730242 0x8405980af010e)))) (q (q (q (w 0x1f0c0258825013e 0x8c0198037002a 0x12e00481f1000e 0x159426683a917a9) (w 0x232c40282330af2 0x223c436870d122a 0x1a3c28485470a8a 0xb9453a86890d16)) (q (w 0xb2410f82610006 0x8405980a8809b 0x1d9c5de8543013e 0x1674026811d0242) (w 0x240f88007002a 0x8c164804b043e 0x2cc0248020809f 0xdc0278473010e))) (q (q (w 0x7c400380150046 0xd72024c04b0012 0x245421988cb0af2 0x19a4337888f0de6) (w 0x6bc4978bcd08e6 0x84043823902aa 0xb2402480af015a 0x8c01b82610006)) (q (w 0x240f88007002a 0x27ba024c04b043e 0x29ac54f404f8242 0x223c38686d9133a) (w 0x1adc35e88b30cfe 0xd9c1e283e70d82 0x1ad422f847301aa 0x28c0568021010e))))) (q (q (q (q (w 0xbbc027875d015e 0x1efc3db801b0756 0x8c13080030092 0x7c400380370066) (w 0x6e00a804b0012 0x2d405385ef04f9 0x240f8801b07a2 0x20cc04c87688037)) (q (w 0x7c05880b70f72 0xc0c04240498986 0x13423d882f1036 0x6c0a380230242) (w 0x5400480070066 0x13e04f881a8097 0x11cc164816917e5 0x308c1948a2f0306))) (q (q (w 0x164093874900ea 0x14c027801d1126 0x27cc0d18a9d02ee 0x223c32a86f30e1a) (w 0x5545e686690cde 0x2b4010827d0472 0x12c02280af0146 0x51c2498261043e)) (q (w 0x6c01180150092 0x240f880070066 0x11407c8832808b 0x5401980230092) (w 0x6c00481f1000e 0x21408780208013 0xc0c0a3882f0176 0x6c4f088328037)))) (q (q (q (w 0x108c07b80071756 0xcc0078009083a 0x2eba00dc0150046 0x108c07b801d13c2) (w 0x92022c00f083a 0x14d402282e300e6 0x2fc41082610006 0x129411c82c90182)) (q (w 0x51c0aa8023002a 0x3dc00e80070066 0x96007841d0846 0x51c012821f0089) (w 0x3c20e842301ee 0xa4402640258066 0x11ec01289e10192 0x8c00a801b003a))) (q (q (w 0x3dc0a380070986 0x3c004841d0846 0x77403740078066 0x1872004c0910116) (w 0x1582007c0170026 0x16dc3c540138a8a 0x5e2a28208802b 0x6e2308471001d)) (q (w 0x2672011c2991351 0xaac5b0402590b2 0x1162db89b28067 0x2622024c3c50d5d) (w 0xe5c310404b8cfe 0x13e1dc830a809b 0xd02029c4790b0d 0x21840104055880e))))))) (q (q (q (q (q (q (w 0x1ce052802080df 0x8203bc0b30041 0xacc01040858486 0x22e0b380208113) (w 0x5c2046c16f0041 0x275c0104099849e 0x2964b780208143 0x143a054ca730041)) (q (w 0x4401040af849e 0x2e00580208023 0x82059c2650041 0x53c01040b782ca) (w 0x1fe03f80208177 0x209a010c3050041 0x293c19e40c7800e 0x7401640c98342))) (q (q (w 0x23e445982d6803b 0x2b40518344805b 0x3760038834819b 0x17da015c3030055) (w 0x4843f084530b12 0x3963bd856481bf 0x1772073c0070f89 0x35461140f1884a)) (q (w 0x3d632b801c81ab 0x3e6167817d1311 0x72083c41d16bd 0x3ec4cd410b93d2) (w 0x24341f485830af6 0x1c39940fb9442 0x4561aa818c821f 0xa0a00fc067003d)))) (q (q (q (w 0x16e4128411b8476 0x217c22380c68257 0x22b4063413f800e 0x4ec26e4141800e) (w 0x7441af400d801a 0x1be430f83e71432 0x1974486868b0e5e 0x114433888f90ce6)) (q (w 0x2f145b0837b087e 0xf1c15285b711ae 0x22e04580e68277 0x1cca054c0d70151) (w 0x1840734147876e 0x52e0d580e680c3 0xb9c16282170709 0x53e2298bef05c2))) (q (q (w 0x6637d81210031 0x16843b9811f0ea9 0x21402e804304f2 0x9bc42f4043819e) (w 0x1dcc46e818d106a 0x79c02185cb0156 0x162c3994043806e 0xd1413e834b06a2)) (q (w 0x10c01b807700e6 0x2c8c00c404385d6 0x10c04282eb00e6 0x43a00cc077019e) (w 0xdc1a283510696 0x2161a1852e8087 0x1c72043c037010d 0x4c425c41518a0e))))) (q (q (q (q (w 0x55646b801c8263 0x188a00bc547002d 0x16dc44d415785a2 0x3ee15680fa82b3) (w 0x39a0adc50301cd 0x13fc073415f845a 0x59627a80e682c3 0x39a0b3c4f901cd)) (q (w 0x89c07341698462 0x19e03380e682d7 0x39a032c06501cd 0x62c073405f80be) (w 0x5be0c480e682db 0x39a0b1c16301cd 0x6b40734171830e 0x5ce0ca817281cf))) (q (q (w 0x1a204cc1950131 0x22c26c40698a0e 0x4dc543416182c2 0x19424c8042826f) (w 0x5ee2d38b2a82eb 0x128424f847d09d9 0x57c0b581ca82fb 0x2dc404f882682bf)) (q (w 0x216c2bb845c82d7 0x34c02141839082 0x1342069cbe101da 0x9cc13c82c10b2e) (w 0x16940b78441017a 0x6820c2c88f10de 0x28c021405780ae 0x5c40718272830f)))) (q (q (q (w 0x3b458581868313 0x57a0c3ca5501ae 0x57e0bd80e7048e 0x5d20bdc0b501a5) (w 0xdcc073417582de 0x720c5c27304f2 0x656164813b8276 0x39a0cbc0071081)) (q (w 0x1832073c16f02ce 0x52a0cec2ab053a 0x121c258418b8316 0x14b400580b2833f) (w 0x14e40b184d68343 0x18403280428347 0x2da0d2c24900c3 0xd02071c17101c6))) (q (q (w 0x2b406941ab84c6 0x1e408740d380ce 0x35c0ba818a835b 0x594260809d02de) (w 0x59404584e082eb 0x17c06a408b8982 0xb9202fc32b02da 0x1ba06ac19b0032)) (q (w 0x11440a8406f81ae 0x21a0cdc5cf0b9a 0x2d40214087882e 0x35c0b78272835f) (w 0x4ce099809a8363 0xc9c0b8829b0825 0x126403041b58b4e 0x57e0b3816f02be)))))) (q (q (q (q (q (w 0x4a409981ad0121 0x6b603381690267 0x143428482870301 0x4cc1db810e8303) (w 0x10a04dc1690136 0x62413b8249015a 0x5a407340ad8b4e 0x4ce0d18b0e81cf)) (q (w 0x2614007848f0645 0x3e01b85370a72 0x6262c882bb0bc1 0x279a0d1c0370351) (w 0xedc03c803f091e 0xfe01b812901c2 0x11f424a814f09d9 0x125c0a783408253))) (q (q (w 0x3320d4c477074a 0x27406641b781b6 0x27601b84c109e2 0x14b404e813d1851) (w 0x6dc087409d8292 0x27401f89850082 0x844157403f806e 0x8ec01140418a8e)) (q (w 0x4e23e80128047 0x23a412d84c90a55 0xb6c10d82150aba 0x1ce45de86730e1a) (w 0x10cc2a2873d0e6a 0x151c5f740cd8756 0x13b40d58bbd05b2 0x12542228439019a)))) (q (q (q (w 0x2ec40da8ad6827b 0xb442158a990e66 0x181c4c280ad05a6 0xdc24980e1000e) (w 0x386003885a815b 0x6ac47185470451 0x5fc46c81808357 0x8c22f81aa82ff)) (q (w 0xeac22284390026 0x201414c8b968303 0x60424a8239027a 0x60600387f2827b) (w 0x60209ec003027a 0xfd40bf813d0592 0x2b607080ad0b92 0x12a083c15b020d))) (q (q (w 0x17d453a873d03d6 0x12e164847d0a92 0x258433f80350049 0x5f41bf86e31102) (w 0x238c573839f0ac2 0xb240118bef186a 0x45a011c5e70542 0xb9434588f91166)) (q (w 0x18404d87550426 0x31404a80010796 0x4ca000c239024e 0xdc0b3852d0982) (w 0xf44d1867a804b 0x201ac0f9006a 0xb241fa8035130a 0x75433b40018606))))) (q (q (q (q (w 0x1724181800104d2 0x616482390aae 0x1bf400080251095 0x13b434086450c66) (w 0x214c01181e90096 0x111405681071026 0x26a000c4370872 0x48c3aa8067130a)) (q (w 0x41c0008023823a 0x2b408387f3015a 0x9601b815e8003 0x1d52000c0ad0002) (w 0xd61ce83ad035a 0x209a01ec1ef0a15 0x1c000804b8162 0x2561fa8b708003))) (q (q (w 0x1fcc0d8810d17d5 0x179c3f9409b8bce 0x29c030809b142a 0x2d41e881210546) (w 0x2564138773012a 0xf4405385ef0085 0x1dcc22480948137 0x17aa000c0070002)) (q (w 0x217c2238827089e 0x12c3b940018002 0x600380008097 0x111c22780070095) (w 0x2dc405a809a8097 0x60a04ac3f5104e 0x127c14b86dd0e1a 0x216c1d5849300b6)))) (q (q (q (w 0x1c3460d80e48137 0x87c345868f11f2 0x204c429812908fa 0x2b642d84450872) (w 0x308c0c786070ae9 0x1d545d8832b00ba 0x344056809b0246 0x10dc1d5809f1096)) (q (w 0x12c42f80010926 0x216c04a84490ee6 0xfc3f9409b806e 0x5742da87551196) (w 0x170415d8b390252 0x26434586d90e6a 0xbec018866b062a 0x13c42968c29029a))) (q (q (w 0x27c42584c10292 0x204c4298001086e 0x1dcc1ef804b10be 0x1c04d80950892) (w 0xc606b81868003 0x400381fd1081 0x64c0cf810e8003 0x106c24485fd009e)) (q (w 0x19544fb80c8807f 0x13e01b81ca8097 0x29204dc0370569 0xdc2ac40a5806e) (w 0x31601b8c48815b 0x362064c03706e1 0xdc03f40d9806e 0x12a40d98040806f)))))))) (q (q (q (q (q (q (w 0x1fe05380608083 0x179a072c6090941 0x1dcc07cc2a30242 0x2d441341079082) (w 0xc6c19589d50086 0x104c02684ee821b 0x9e448b8597021a 0x5bc425849904e6)) (q (w 0x41c3f980d702ea 0x1dcc090885b0002 0x21a026c5a31082 0x22dc24e8473016a) (w 0xb9c0728691104e 0x41d5804d043e 0x1dcc151812110b6 0x6a2026c1fd1082))) (q (q (w 0x39424d83370d16 0x4841518609005a 0x41c01287f2810f 0x21c04a40e5809a) (w 0x1dcc42988130002 0xfa043c0e51082 0x5dc42f814503ea 0x21cc39789411276)) (q (w 0x8e441e86690ce6 0x401281670fe6 0x21c3b982a3009a 0x3964628086812b) (w 0x13401f859b03e9 0x13c426e403f810e 0x24d442582fb029a 0x209c399802b01f6)))) (q (q (q (w 0x35c072808f0bca 0x401485b70fe6 0x1dcc151804d0aae 0x168c04a80870836) (w 0x182014c03f10be 0x217a015c0ed0146 0x2c4014403f978a 0x155419d84ee809b)) (q (w 0x1f403d801b0136 0x2ec4195816d00a2 0xa430385a301d6 0x144630885e80a3) (w 0x1464208417104e 0xb24081805f0ea9 0x49c01887f31762 0x216c014800100a2))) (q (q (w 0x2162018c0d11082 0x2e844a081ed0076 0x1a4c33f888f05ca 0xd425086e30dae) (w 0x261401ac2a10532 0x318442f80230bce 0xa442980010592 0x209c01287f30472)) (q (w 0xee0188841082e 0x26f401180350bcd 0x1344138c6110be 0xa442980010592) (w 0x943f982390b46 0x34401888410076 0x22cc06589888047 0x128437186d90cfe))))) (q (q (q (q (w 0x332009c3ab0026 0xf2417e88e315ce 0xf941f58299186a 0x22cc47c8c1b005a) (w 0x245415e8038804b 0x1c2439a869b066e 0x30d45f7869f0db2 0x1040098bf3004a)) (q (w 0x214c40980010592 0x216c10f88410756 0xfd42e48417104e 0x104c0c480c88027) (w 0x68c00d8325091e 0x12a007c5a3001e 0x1a1459b86dd0a86 0x87c1d580590246))) (q (q (w 0x1fcc303800e8037 0x6c3aa80290026 0xfd40b5884b0982 0x42d1884110b6) (w 0x105c413803f01a2 0x1241b3400f8002 0x29540568bb108e6 0x49c06880b1104e)) (q (w 0x216c1d580290002 0x3e011800f1082 0x1e5c17d86c107d5 0x14b43f9814d1852) (w 0x4425809d0292 0xa40588827001e 0x3c04f8022801f 0x3e01480b1104e)))) (q (q (q (w 0x2c441380011789 0x7f4007885f0052 0xd6c5c04001800e 0x25441ca8280801f) (w 0x26e420881c88027 0x8e05884268037 0x9642f80b10319 0xa600080f90ee6)) (q (w 0x20d40148bfd0dc1 0x16c0c240298002 0x484151849f0dae 0x34a016c3ab08f6) (w 0x26fc3aa8c3d0046 0x124c23d81850dae 0x352011c773106a 0xc62db821f15aa))) (q (q (w 0xb1447180170895 0x240c07985470062 0xeac15285b70036 0x87c1718025043e) (w 0x216c01687730046 0x1fcc23d88531026 0x5e00088350052 0x5bc13c81a50315)) (q (w 0x6ba00dc5a502ce 0x9603a8023814e 0x57403280e70ea9 0x61400d86d70eca) (w 0x20d401487f308f6 0x22016c0170002 0x4442718431028e 0x2d440a80750232)))))) (q (w 0xd02004c12d014e 0x53c2268a9500a6 0xd609086890dae 0xe60ae88b90659) (w 0x1a2c0f988f9144d 0x14c33280df0e02 0x48423d844d152a 0xd601a888f0546)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761333),(1,1491011),(2,1769950938648330244),(3,249),(4,41210956484708695102958681073348911240),(5,15369429044),(6,72846340952475784269037701),(7,74961702841850857367634065),(8,76473007717344430653481012),(9,8265105224756295368854),(10,68725986803741),(11,136355548766261),(12,12281348129),(13,132503433297960),(14,8322211925),(15,9335079439119793856599),(16,132506520494132),(17,1745030),(18,14295376015),(20,136345951854645),(21,972865490979569704),(22,136345951838248),(23,104465887019143),(24,6752071343059832913961),(25,1387177408398270493),(26,7139685511094301194398437661286429),(27,135253286379572),(28,436900844928311313),(30,4132570614954423885868),(33,9798992004),(34,563009330606374944),(39,12483674284),(42,2150173129678328833665702167805968),(43,1333091880732508165),(51,9731907624),(52,519972228317351984283084773371408185507884),(55,1108003718585311284),(56,446469242895869996771437017549746372493318),(57,1204276),(59,1089588),(63,14295310376),(64,113260906021007),(65,14497276111),(66,1085493418909147341),(68,139100906020916),(69,125908308885544),(70,125905155432500),(75,1270064574820999191),(76,774709854475821097),(80,103366375276596),(82,139100905914420),(84,1108003718115483700),(85,1744948),(87,139094664077365),(89,596759038729715008254577655860),(91,968374536339898420),(92,563012079989481525),(93,16912449588),(97,1116972981668618372),(98,12819292332),(99,1736788),(100,8191178622027387027601),(106,96720817640513391661809705),(108,122060287959172),(109,114358941220999),(110,1753174),(112,1966192),(113,968374534258720808),(120,136905372770529),(122,47834460495901),(123,138552828133500),(126,549711270762787296477539614862),(128,10957820880733260390441),(130,4501446951832616607794),(132,767554863178799545422083964932),(133,53332153114679),(138,9335169526510873395360),(141,130870721258093759498199066),(149,1711436583985127484),(152,68009087940328049276493959),(155,72846082459334432886194312),(157,32039744336098754963103797),(159,138552692973661),(160,116558702321757),(161,9445746396616225054880),(165,1044926384022028328),(168,33853944789819433645621292),(169,32040039493021579400593414),(170,47834460708919),(171,609128765908023778923515134096),(172,1720550987905073199),(176,8892362092100639424552),(177,125905692565544),(178,15638241320),(180,132503030603816),(184,100616522227752),(185,1026915284114505769),(189,972894629782618248),(198,139104865665236),(202,3911101603527679991861),(203,1835104),(204,279802257308662908634049880069),(205,63140865403075183620047479161483542572),(206,309517049897614463419134779408),(208,76473450493251443129745460),(211,1085495068713214127),(221,1878056573977665577),(227,4612109404625277739030),(254,1843415),(272,111233277801849628905512977),(303,562996686356873245),(309,229254953140309),(312,1108018014853914822),(313,104465886920854),(317,194070581051477),(320,117661570228367),(335,1387177408666705956),(351,14021056788619625930829),(355,122113314174696520581120029),(358,1878034033922203674),(369,62128246087728),(373,1286196),(376,26374602851),(390,1031444175731146949),(393,1116978477884153938),(400,4612122919271846379549),(410,9445746396066469290144),(416,15053020595190753755202),(426,1139543211977121952),(429,136354543165644),(455,77379554463060768196919446),(456,8302021240249244057760),(465,76473634906643487004221587),(486,188022595969046),(489,1441220602986995729),(490,1013423728363749521),(517,999917878962077846),(542,309517049860838085356178350126),(550,1585320400316006429),(557,1117016417478811854),(563,9076748448252361490582),(607,26643038307),(642,139104395993301),(645,4132570614954423861292),(677,1648379043718479918),(694,1139543212245622996),(706,132506520838351),(707,1585320401457242144),(733,15237573608719084118071),(747,1044961020920389798),(751,9076870068534930751694),(756,562980193548107805),(757,16644743196),(769,2535563671855448907461402672087084),(794,3350811),(832,14942340130748496445506),(834,193520556802065),(841,3547457),(853,9445872495206566863053),(872,119688268305299409180672066),(960,563012082606710825),(965,563017030140674077),(1008,1441205211233746973),(1027,1711436586065731629),(1030,9445872508951535780027),(1048,1441214007326769193),(1066,1585320401323032605),(1073,210015110283326),(1079,3383639),(1081,3383607),(1082,3416445),(1090,136348636864561),(1095,3383679),(1115,3514721),(1125,210014908956727),(1126,3137857),(1134,16643686452),(1137,262470492037476332793191841836),(1148,3416373),(1181,208915598639164),(1184,170427993702438),(1224,262470492037476332793527459884),(1235,562996688168976413),(1246,1108005919353659542),(1256,15385147574503101579341),(1275,3481929),(1305,4612194980716457140284),(1312,132506990715044),(1350,210015110414398),(1354,1585320401255530525),(1355,3579091739247865479200),(1388,1139540462862303419),(1395,14942340134597927993410),(1408,210015110414430),(1417,1117012568382750917),(1425,100617260548231),(1471,8892344050210917433480),(1487,170427993702422),(1496,16644284550),(1506,68725651447861),(1517,10920927384338698674184),(1529,32989040255024),(1546,14905446623357811671084),(1556,132506990715076),(1581,1720442135448633391),(1594,53332153114653),(1600,9150287690828062826578),(1602,1117016417277452433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2675784 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x31d441380ff0011 0x1b8c34987e10582 0x214c00b8557006a 0xa43f980cf1026) (w 0xb415180390eaa 0x4249883508f6 0xc341d180428013 0x14b461484c104e2)) (q (w 0x2400f806300ba 0x1a4c3f082c10026 0x1d5409680350dc6 0x217c06785a50072) (w 0xa8c63a8321104e 0x11ec42988130242 0x441a80290fe6 0xb400b85570926))) (q (q (w 0x4e03180c28013 0x63400e813f1789 0x2c40008835104e 0xf0a004c0090ee6) (w 0x12ec0a186ab190a 0x2e442f401788ca 0x4bc42d8335002e 0x2442084210592)) (q (w 0x5c0578600802f 0x214c409813b104e 0xb240048001106a 0x50c58940178fe6) (w 0x209a00fc3350976 0x945bf4029832a 0x47c3aa816900ce 0x1fcc282885f0bd2)))) (q (q (q (w 0x17ac0048841002e 0x20d442988130052 0x5ea012c7f30002 0x209c210812f00fe) (w 0xa60048841004a 0xb6000883501ea 0xd60b181650295 0x31401a8a331095)) (q (w 0xa945d8817104e6 0x33c0008835003a 0x33c01580eb004a 0x244208135004a) (w 0x216c014802d0ee6 0x9406780250036 0x2409788408037 0x8c4428bf2804b))) (q (q (w 0x1dcc151802501da 0x2442084210fe6 0x23e401940298162 0x2e7c1aa867710be) (w 0x244208773004a 0xa405e80b10472 0x65200bc0170fe6 0x209c3f988531026)) (q (w 0x5e0008835002e 0x400480af1069 0x64416084668053 0xc401183f30b4a) (w 0x180425a801f08e6 0x5c00d802910be 0x9400488410842 0x35200fc85b104e))))) (q (q (q (q (w 0xe3c39782c10d26 0x119442f86011276 0x5c00f843708b6 0x87c00488410842) (w 0x209c15180250036 0x17ac00b80cf10b6 0x12fc082401f904e 0x2f1459186d1046e)) (q (w 0xf1c42988131762 0x441a801d054a 0x87c3c082e3004b 0x1dcc2db8017019e) (w 0x6c42d801d01ea 0x7e0008835003e 0x20d421080f5104d 0xa600488410002))) (q (q (w 0x7340a882cb00d1 0x29040a68099053e 0x212c2218457016a 0x23e443a81bb1276) (w 0x1a2c28b8827111e 0xf4c02280f50d12 0x204c3aa821d023e 0xab400f85570036)) (q (w 0x24057885f0b6e 0xba015c001106a 0x17cc16080230262 0x11cc42581bb0e6a) (w 0x16dc00784b3010a 0x209c1df82ad0722 0x217c00b801f01ea 0x441a801b015e)))) (q (q (q (w 0x1dcc01581390052 0x142a007c0091082 0x73407781590236 0x44c349888f151a) (w 0x1cbc39182c1018a 0xddc24583d500f2 0x3c21b845b1276 0x4e407a8827019e)) (q (w 0x217c15685b70056 0x21040008835015e 0x7c2ab80170012 0x8e058800f8ee6) (w 0x4c035822f026d 0x4e06780a30192 0x217c2db84c30049 0x33c0078135022a))) (q (q (w 0x21041bb8001002e 0x402012c01f0012 0x209a014cbdb0606 0x2a32012c023004a) (w 0x175a015c2df119a 0xb0408c82810102 0x942ef85430056 0xa442584f10982)) (q (w 0x16941528023104e 0x1d54067821d00b2 0x409a811510be 0x210400d801f001e) (w 0x66a012c0170012 0xb2c162873510ea 0x150c0e6802b1602 0x13040d385df009e)))))) (q (q (q (q (q (w 0x209c014884b09e2 0x11cc24581570046 0x16942db82a50aae 0x1d54067821d00b2) (w 0x409a811510be 0x210400d801f001e 0x601280170012 0xd6c03680db1761)) (q (w 0xefc00780170026 0x7c00488410002 0x161c3404001800e 0x4842268a9515ce) (w 0x3e00080aa8013 0x4e00080891019 0x9b413481791829 0x98400186811322))) (q (q (w 0x5e1e681090602 0x6e000800f0115 0x260908009058d 0x13a00fc00105d5) (w 0x8e2a780a515b2 0x1e2c012c2eb0ee5 0x2ec00082c90b6e 0x8a014c0010fe6)) (q (w 0x14b42b681a10042 0x20d4000800f0052 0xb9409080248047 0x1fcc164885b043e) (w 0x50442a40258002 0x1a4445b801f0ee6 0x216c1d5800f004a 0x1fca011c01b0046)))) (q (q (q (w 0x8c00788270216 0x3c44134023800e 0x8c0078825103a 0xa60008072804b) (w 0x232016c00100ed 0x446e402f8002 0xce00080a08063 0x4201ac0010149)) (q (w 0x400540118002 0xe600080b28017 0x2ea01dc001016d 0x401b403f8002) (w 0x860008020806f 0x2a200cc0010031 0x40b040418002 0x12600080e2808b))) (q (q (w 0x65a000c00100dd 0x153c027404b8046 0x4c00780210072 0x7429685fd01ba) (w 0xbc0064013807e 0x34424489bd01b2 0x168c2c284f10836 0x1dcc17d89a6801b)) (q (w 0x13041e3801f008a 0xbc42dd402181e2 0x12042a5803d0e02 0x1c8c4478863151a) (w 0x97c49d820f042e 0x7c3b984550556 0xf1c26182c90042 0x94009800d01ba))))) (q (q (q (q (w 0x36070804b01e2 0x1fa43f880f10fe5 0x1dca006c023001a 0x25c5cf4013803e) (w 0x8fc14e82cd0c6a 0x42010c8e30682 0x122404180d9137a 0x106c2d184c101a2)) (q (w 0x2502008c03f0096 0xb240bc8c5b0afa 0x4a012c88f10e6 0x87c063825f000e) (w 0x34008801b001e 0xf82017c8350023 0x94465860302a6 0x5542db83c7111e))) (q (q (w 0xaa414e80bf0182 0x5e402b80048073 0x884092819d0c72 0x193c34e870705ca) (w 0x87c01180030d12 0x1c2002c2a9001a 0x11fc1fb815313ee 0x223c01c88cb0d7a)) (q (w 0x16dc4298003000a 0x87c12f81550592 0x63407b801b001a 0x30400788270022) (w 0x82002c02f017e 0x21d44e888070256 0x1a24345854710e6 0xb242db88310056)))) (q (q (q (w 0x152010c21f04be 0x1c1c17282bf0442 0x1c8c327869d0d6e 0x87c01180030d12) (w 0x66421e4023801a 0x9408480170c06 0x11fc011887310de 0xa741548005038e)) (q (w 0x87c0aa825f0042 0x214c07b83c70592 0x3c017818d104e 0x3400d80110006) (w 0xa40214005800e 0x1c00287f2801b 0x46016800c800b 0xc4a002c00b0009))) (q (q (w 0x9c006400b803e 0x19c048809300ea 0xe743aa8169025a 0x112413d84a10d0a) (w 0x14425801f0ee6 0x340908012801b 0x4e224826a801b 0x4c34586d90011)) (q (w 0x214c001801f0ee6 0x216c006884b0fe6 0x9ec2504003800a 0x7c3b984490242) (w 0x212c01880030756 0x3f2001c0051082 0x11c0df80e907ae 0x10c0b9840b0826))))))) (q (q (q (w 0xd401680370066 0x169c020803b0052 0x1240084009800a 0x242398a96801b) (w 0x416080d7007e 0x1dcc22480150b4e 0x4160800d003e 0xc42080190b4e)) (q (w 0x600388350062 0xe000801d0061 0x2a004c3df0061 0x240008827078e) (w 0x212a000c0070006 0x2001c005000e 0x3202000c0dd03fa 0x209c1e3801d003e))) (w 0x1c0018001001e 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  intro h12 h28 h32 h36 h44 h52 h58 h59 h63 h64 h74 h76 h79 h92 h100 h115 h122 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2675784 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4086,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1166 85),Z2200,(R (R Z3312 u96 96) u127 127)⟩,⟨(R Z349 u69 69),(R u21 Z1456 21),(R u63 Z2399 63),Z3591⟩,⟨Z687,(R u36 Z1725 36),Z2688,Z3820⟩,⟨(R Z962 u51 51),(R u37 Z1971 37),(R u57 Z2927 57),Z3986⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4118,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1201,(R u76 Z2262 76),Z3337⟩,⟨(R u65 Z450 65),(R u32 Z1511 32),(R (R Z2461 u44 44) u64 64),Z3654⟩,⟨(R u32 Z793 32),Z1783,Z2768,Z3868⟩,⟨(R (R Z1014 u28 28) u52 52),(R u36 Z2017 36),(R u121 Z3029 121),Z4008⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4138 u60 60),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 Z1251 57),Z2336,Z3488⟩,⟨Z532,Z1553,(R u121 (R u115 Z2516 115) 121),Z3715⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R Z1888 u5 5) 37),Z2803,Z3900⟩,⟨(R u85 Z1064 85),(R Z2058 u100 100),(R u121 Z3137 121),Z4029⟩⟩,⟨⟨(R u76 Z175 76),Z1341,Z2365,Z3524⟩,⟨(R u79 Z557 79),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u115 Z2636 115),Z3763⟩,⟨Z920,(R u37 Z1913 37),(R Z2883 u64 64),Z3945⟩,⟨(R u85 Z1107 85),(R (R Z2138 u44 44) u58 58),(R Z3206 u122 122),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4092,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1171 85),Z2217,Z3317⟩,⟨Z400,(R u85 Z1482 85),(R u79 Z2415 79),Z3614⟩,⟨Z717,Z1729,(R u37 (R u21 Z2716 21) 37),Z3827⟩,⟨(R u115 Z971 115),(R u101 Z1985 101),(R u121 Z2936 121),Z3992⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4122,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1218,(R u37 Z2278 37),Z3359⟩,⟨(R u74 Z491 74),(R u32 Z1515 32),Z2469,Z3661⟩,⟨(R u79 Z805 79),(R u115 Z1810 115),Z2777,Z3876⟩,⟨(R Z1037 u92 92),Z2025,Z3095,(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4144,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1277 121),Z2342,Z3501⟩,⟨(R u76 Z541 76),(R u63 (R u32 Z1560 32) 63),Z2560,Z3721⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1892 101),(R u63 Z2826 63),Z3907⟩,⟨(R u85 Z1069 85),(R u57 Z2070 57),Z3158,Z4034⟩⟩,⟨⟨Z284,(R (R Z1364 u28 28) u59 59),Z2370,Z3563⟩,⟨(R u76 (R u74 Z604 74) 76),Z1659,(R u115 Z2643 115),Z3773⟩,⟨Z925,(R u101 Z1934 101),Z2888,Z3951⟩,⟨Z1129,(R (R Z2142 u10 10) u58 58),(R u63 Z3226 63),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4096,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1189,Z2221,Z3322⟩,⟨Z404,(R u85 Z1490 85),(R Z2429 u127 127),Z3618⟩,⟨(R u79 Z771 79),Z1758,(R u101 (R u85 Z2742 85) 101),Z3831⟩,⟨(R u115 Z982 115),(R u101 Z1995 101),(R u121 Z2940 121),Z3998⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4128,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1227,(R u101 Z2317 101),Z3428⟩,⟨(R u76 (R u74 Z498 74) 76),Z1532,Z2482,Z3668⟩,⟨(R u79 Z812 79),(R u36 Z1822 36),Z2792,Z3880⟩,⟨(R u21 Z1044 21),Z2031,(R (R Z3102 u92 92) u122 122),Z4018⟩⟩,⟨⟨⟨Z139,Z4155,Z139,Z139⟩,Z1293,Z2346,Z3509⟩,⟨(R u79 (R u76 Z545 76) 79),(R u79 Z1591 79),(R (R Z2567 u52 52) u58 58),Z3742⟩,⟨Z896,(R u101 Z1898 101),Z2842,Z3913⟩,⟨(R u21 Z1080 21),(R u121 Z2093 121),(R Z3183 u58 58),Z4040⟩⟩,⟨⟨Z300,Z1378,Z2375,Z3569⟩,⟨Z625,(R u37 (R u1 Z1678 1) 37),(R u115 Z2674 115),Z3778⟩,⟨Z930,(R u101 Z1940 101),Z2908,Z3957⟩,⟨(R u21 Z1142 21),(R u74 Z2158 74),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4061⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4100,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1195,Z2255,Z3328⟩,⟨(R u74 (R u65 Z434 65) 74),(R u32 Z1501 32),(R (R Z2456 u44 44) u64 64),Z3645⟩,⟨(R u79 Z775 79),(R Z1762 u100 100),Z2764,Z3840⟩,⟨Z992,(R u101 Z2000 101),(R u121 Z2944 121),Z4002⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4133,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u57 Z1239 57),Z2330,Z3470⟩,⟨(R u74 Z502 74),Z1544,Z2486,Z3708⟩,⟨(R u76 Z821 76),(R (R u36 Z1841 36) u52 52),Z2797,Z3884⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2051,(R u57 Z3111 57),Z4024⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4159,(R u36 Z160 36),(R u36 Z160 36)⟩,(R (R Z1313 u10 10) u58 58),Z2353,Z3515⟩,⟨(R u79 Z551 79),(R u32 Z1609 32),(R Z2591 u122 122),Z3759⟩,⟨Z901,(R u37 Z1907 37),Z2862,Z3941⟩,⟨(R u85 Z1103 85),(R u121 Z2106 121),Z3194,Z4045⟩⟩,⟨⟨(R u79 Z335 79),(R Z1391 u92 92),Z2387,Z3575⟩,⟨(R u79 Z648 79),(R u101 (R u65 Z1704 65) 101),(R u115 Z2680 115),Z3810⟩,⟨Z941,(R u37 Z1960 37),(R u57 Z2923 57),Z3982⟩,⟨(R u85 Z1156 85),(R (R Z2191 u44 44) u59 59),Z3301,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4087,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1167 85),Z2201,(R (R Z3313 u96 96) u127 127)⟩,⟨Z358,Z1470,Z2409,Z3596⟩,⟨Z691,(R u36 Z1726 36),Z2691,Z3823⟩,⟨Z967,(R u37 Z1972 37),(R u57 Z2928 57),Z3989⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4119,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u32 Z1202 32),(R u76 Z2265 76),Z3338⟩,⟨(R u76 (R u74 Z486 74) 76),(R u32 Z1512 32),Z2464,Z3656⟩,⟨(R u32 Z797 32),(R Z1791 u51 51),Z2770,Z3873⟩,⟨(R (R Z1015 u28 28) u52 52),Z2019,(R u121 (R u115 Z3039 115) 121),Z4009⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4139,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1265 121),Z2339,Z3495⟩,⟨(R (R Z533 u12 12) u15 15),(R u32 Z1554 32),Z2541,Z3716⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1889 101),Z2806,Z3901⟩,⟨(R u85 Z1065 85),(R Z2060 u100 100),(R u121 Z3138 121),Z4030⟩⟩,⟨⟨(R u76 Z178 76),Z1353,Z2366,Z3525⟩,⟨Z558,(R (R u32 Z1630 32) u64 64),(R u115 Z2639 115),Z3764⟩,⟨Z922,(R u37 Z1915 37),(R (R Z2884 u52 52) u64 64),Z3947⟩,⟨(R u85 Z1108 85),(R (R Z2139 u10 10) u44 44),(R Z3207 u122 122),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4093,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1180,Z2218,Z3318⟩,⟨Z401,(R u85 Z1484 85),(R u79 Z2417 79),Z3615⟩,⟨Z721,Z1732,(R u37 (R u21 Z2719 21) 37),Z3828⟩,⟨(R u115 Z972 115),(R u101 Z1986 101),(R u121 Z2937 121),Z3995⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4124,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1220,(R u37 Z2287 37),Z3385⟩,⟨(R u74 Z495 74),(R u32 Z1516 32),Z2471,Z3663⟩,⟨(R u79 Z807 79),(R u115 Z1811 115),Z2778,Z3877⟩,⟨(R Z1039 u92 92),(R u36 Z2028 36),(R Z3099 u122 122),Z4013⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4145 u60 60),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 Z1280 121),Z2343,Z3505⟩,⟨(R u76 Z542 76),(R u63 (R u32 Z1562 32) 63),(R (R Z2562 u52 52) u58 58),Z3722⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1894 101),(R Z2829 u51 51),Z3908⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2074 57),(R (R Z3179 u58 58) u64 64),Z4036⟩⟩,⟨⟨Z287,(R (R Z1365 u28 28) u59 59),Z2371,Z3564⟩,⟨(R u76 (R u74 Z606 74) 76),(R u37 (R u1 Z1666 1) 37),(R u115 Z2644 115),Z3774⟩,⟨Z927,(R u101 Z1936 101),Z2894,Z3952⟩,⟨(R u21 Z1130 21),(R (R (R Z2143 u10 10) u44 44) u58 58),(R u63 Z3227 63),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4097 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u32 Z1190 32),Z2222,Z3325⟩,⟨Z405,(R u85 Z1493 85),Z2435,Z3619⟩,⟨(R u79 Z772 79),(R Z1759 u100 100),(R u101 (R u85 Z2745 85) 101),Z3832⟩,⟨Z983,(R u101 Z1996 101),(R u121 Z2941 121),Z3999⟩⟩,⟨⟨⟨Z88,Z4129,Z88,Z88⟩,(R Z1229 u96 96),(R u101 Z2320 101),Z3430⟩,⟨(R u76 (R u74 Z499 74) 76),Z1533,Z2483,Z3670⟩,⟨(R u76 Z814 76),(R u36 Z1825 36),Z2793,Z3881⟩,⟨(R u21 Z1045 21),Z2045,(R (R Z3104 u92 92) u122 122),Z4020⟩⟩,⟨⟨⟨Z141,(R Z4156 u60 60),Z141,Z141⟩,(R (R Z1310 u28 28) u58 58),Z2347,Z3510⟩,⟨(R u76 Z546 76),(R u79 Z1596 79),Z2579,Z3746⟩,⟨Z897,(R u101 Z1901 101),(R u115 Z2851 115),Z3914⟩,⟨(R u21 Z1081 21),(R u121 Z2096 121),(R (R Z3184 u58 58) u64 64),Z4041⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R Z1388 u92 92),Z2382,Z3570⟩,⟨(R (R Z640 u5 5) u15 15),(R u101 (R u65 Z1692 65) 101),(R u115 Z2675 115),Z3780⟩,⟨Z932,(R u101 Z1941 101),Z2909,(R Z3958 u60 60)⟩,⟨(R u21 Z1144 21),(R Z2164 u122 122),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R Z4062 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4114,Z35,Z35⟩,(R u32 Z1197 32),(R u76 Z2256 76),Z3331⟩,⟨(R u74 (R u65 Z437 65) 74),(R u32 Z1503 32),(R (R Z2458 u44 44) u64 64),Z3649⟩,⟨(R u79 Z776 79),Z1765,Z2765,Z3854⟩,⟨(R Z1010 u28 28),Z2009,(R (R u121 Z2945 121) u122 122),Z4005⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4135,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1242 57),Z2332,Z3471⟩,⟨(R u74 Z510 74),Z1546,Z2487,Z3710⟩,⟨Z830,(R (R (R u36 Z1842 36) u44 44) u52 52),Z2798,Z3885⟩,⟨(R u85 Z1060 85),Z2052,(R u57 Z3112 57),Z4025⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4162 u60 60),(R Z162 u12 12),(R Z162 u12 12)⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2356,Z3517⟩,⟨Z554,(R u32 Z1620 32),(R Z2592 u122 122),Z3760⟩,⟨Z902,(R u37 Z1908 37),Z2863,Z3942⟩,⟨(R u85 Z1104 85),(R u121 Z2109 121),Z3199,Z4046⟩⟩,⟨⟨(R u79 Z343 79),(R Z1392 u92 92),(R u63 Z2388 63),Z3577⟩,⟨Z651,Z1712,(R u115 Z2682 115),Z3811⟩,⟨Z944,(R u37 Z1961 37),(R u57 Z2924 57),Z3983⟩,⟨(R u85 Z1157 85),(R (R Z2193 u44 44) u59 59),Z3302,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4088,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1168 85),Z2205,(R (R Z3314 u96 96) u127 127)⟩,⟨Z377,(R u85 Z1475 85),(R u79 Z2412 79),Z3603⟩,⟨(R u74 Z703 74),(R u36 Z1727 36),(R Z2699 u100 100),Z3825⟩,⟨(R u115 Z969 115),(R u37 Z1974 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3990⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4120,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1214,(R u76 Z2268 76),Z3339⟩,⟨(R u76 (R u74 Z488 74) 76),(R u32 Z1513 32),Z2466,Z3658⟩,⟨(R (R Z799 u12 12) u15 15),(R u115 Z1808 115),Z2771,Z3874⟩,⟨Z1016,(R u36 Z2022 36),(R u121 (R u115 Z3040 115) 121),Z4010⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4142,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1268 121),Z2340,Z3496⟩,⟨(R (R Z534 u12 12) u15 15),(R u63 (R u32 Z1557 32) 63),Z2548,Z3718⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1890 101),(R u63 Z2814 63),Z3902⟩,⟨(R u85 Z1066 85),Z2064,(R u121 Z3150 121),(R Z4031 u60 60)⟩⟩,⟨⟨(R u76 Z181 76),Z1355,Z2367,Z3536⟩,⟨(R u76 (R u74 Z595 74) 76),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u115 Z2641 115),Z3767⟩,⟨Z923,(R u101 Z1932 101),(R (R Z2885 u52 52) u64 64),Z3948⟩,⟨(R u85 Z1109 85),(R (R (R Z2140 u10 10) u44 44) u58 58),(R Z3209 u122 122),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4094,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1182,Z2219,Z3319⟩,⟨Z402,(R u85 Z1487 85),(R u79 Z2421 79),Z3616⟩,⟨(R u79 Z760 79),Z1755,(R u37 (R u21 Z2720 21) 37),Z3829⟩,⟨(R u115 Z980 115),(R u101 Z1987 101),(R u121 Z2938 121),Z3996⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4125,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1221,Z2299,Z3399⟩,⟨(R u76 (R u74 Z496 74) 76),Z1519,Z2473,Z3665⟩,⟨(R u79 (R u76 Z808 76) 79),(R Z1813 u100 100),Z2790,Z3878⟩,⟨(R Z1040 u92 92),(R u36 Z2029 36),(R (R Z3100 u92 92) u122 122),Z4014⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4146,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1282,Z2344,Z3506⟩,⟨(R u79 (R u76 Z543 76) 79),(R u63 Z1566 63),(R (R Z2563 u52 52) u58 58),Z3724⟩,⟨Z883,(R u101 Z1895 101),(R u115 Z2838 115),Z3909⟩,⟨Z1076,(R u57 Z2076 57),(R (R Z3180 u58 58) u64 64),Z4037⟩⟩,⟨⟨Z288,(R (R Z1366 u28 28) u59 59),Z2372,Z3566⟩,⟨(R (R u76 Z616 76) u92 92),(R u37 (R u1 Z1672 1) 37),(R u115 Z2645 115),Z3775⟩,⟨Z928,(R u101 Z1937 101),Z2897,Z3953⟩,⟨(R u21 Z1131 21),(R u74 Z2152 74),(R u63 Z3231 63),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4098 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1191 32),Z2252,Z3326⟩,⟨Z406,Z1496,Z2439,Z3620⟩,⟨(R u79 Z773 79),(R Z1760 u100 100),(R u101 (R u85 Z2746 85) 101),Z3833⟩,⟨Z989,(R u101 Z1997 101),(R u121 Z2942 121),Z4000⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4130 u60 60),(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1230 u96 96),Z2325,Z3449⟩,⟨(R u76 (R u74 Z500 74) 76),Z1536,Z2484,Z3680⟩,⟨(R u76 Z816 76),(R u36 Z1831 36),Z2794,Z3882⟩,⟨(R u21 Z1046 21),Z2046,Z3105,Z4021⟩⟩,⟨⟨⟨(R u36 Z151 36),(R Z4157 u60 60),(R u36 Z151 36),(R u36 Z151 36)⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),Z2348,Z3512⟩,⟨(R u76 Z547 76),(R (R Z1601 u96 96) u127 127),(R Z2588 u122 122),Z3756⟩,⟨Z898,(R u101 (R Z1904 u69 69) 101),(R Z2856 u127 127),(R Z3915 u60 60)⟩,⟨(R u21 Z1083 21),(R u121 Z2100 121),Z3186,Z4042⟩⟩,⟨⟨(R u79 Z331 79),(R Z1389 u92 92),Z2383,Z3572⟩,⟨(R u79 Z645 79),(R u101 (R u65 Z1698 65) 101),(R u115 Z2677 115),Z3782⟩,⟨Z934,Z1957,Z2910,Z3959⟩,⟨(R u21 Z1145 21),Z2170,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4115,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z1199 32),(R u76 Z2259 76),Z3333⟩,⟨(R u74 (R u65 Z441 65) 74),(R u32 Z1504 32),(R Z2459 u64 64),Z3652⟩,⟨Z777,(R u36 Z1770 36),Z2766,Z3861⟩,⟨(R (R Z1011 u28 28) u52 52),Z2011,(R u121 (R u115 Z3027 115) 121),Z4006⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4136,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1245 57),Z2333,Z3473⟩,⟨Z512,(R Z1547 u96 96),Z2488,Z3712⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2799,Z3886⟩,⟨(R u85 Z1061 85),Z2053,(R u63 (R u57 Z3117 57) 63),Z4026⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4163,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u74 Z1331 74),Z2358,Z3519⟩,⟨(R u79 Z555 79),(R u32 (R Z1627 u28 28) 32),(R Z2593 u122 122),Z3761⟩,⟨Z903,(R u37 Z1910 37),(R (R Z2880 u52 52) u64 64),Z3943⟩,⟨(R u85 Z1105 85),Z2112,Z3200,(R Z4047 u60 60)⟩⟩,⟨⟨(R u79 Z344 79),Z1393,(R u63 Z2390 63),Z3578⟩,⟨(R Z669 u69 69),(R u36 Z1723 36),Z2684,Z3816⟩,⟨Z953,(R u37 Z1969 37),(R u57 Z2925 57),Z3984⟩,⟨(R u85 Z1158 85),(R (R Z2194 u44 44) u59 59),Z3304,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4091,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1170 85),Z2214,(R (R Z3315 u96 96) u127 127)⟩,⟨Z392,(R u85 Z1481 85),Z2413,Z3613⟩,⟨(R u74 Z715 74),(R u36 Z1728 36),(R u37 (R u21 Z2710 21) 37),Z3826⟩,⟨Z970,Z1983,(R u121 Z2935 121),Z3991⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4121 u60 60),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1215,(R Z2270 u100 100),Z3341⟩,⟨(R u76 (R u74 Z489 74) 76),(R u32 Z1514 32),Z2467,Z3660⟩,⟨(R u79 (R u76 Z804 76) 79),Z1809,Z2776,Z3875⟩,⟨(R Z1036 u92 92),(R u36 Z2023 36),(R u121 Z3041 121),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4143,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1274 121),Z2341,Z3500⟩,⟨(R u79 (R u76 Z539 76) 79),(R u32 Z1558 32),Z2551,Z3719⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1891 101),(R u63 Z2815 63),Z3904⟩,⟨(R u85 Z1068 85),(R u57 Z2067 57),(R Z3155 u127 127),Z4032⟩⟩,⟨⟨(R u76 Z184 76),(R (R Z1363 u28 28) u59 59),Z2369,Z3540⟩,⟨(R u76 Z598 76),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u115 Z2642 115),Z3769⟩,⟨Z924,(R u101 Z1933 101),Z2887,Z3950⟩,⟨(R u85 Z1111 85),(R (R (R Z2141 u10 10) u44 44) u58 58),(R Z3210 u122 122),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4095,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1187 32),Z2220,Z3321⟩,⟨Z403,(R u85 Z1488 85),(R u79 Z2426 79),Z3617⟩,⟨(R u79 Z764 79),Z1757,(R u101 (R u85 Z2736 85) 101),Z3830⟩,⟨(R u115 Z981 115),(R u101 Z1988 101),(R u121 Z2939 121),Z3997⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4127,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1224,(R u101 Z2311 101),Z3425⟩,⟨(R u76 (R u74 Z497 74) 76),Z1525,Z2475,Z3666⟩,⟨(R u79 (R u76 Z810 76) 79),(R u36 Z1819 36),Z2791,Z3879⟩,⟨(R Z1041 u92 92),(R u36 Z2030 36),(R (R Z3101 u92 92) u122 122),Z4017⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4154,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1288,Z2345,Z3508⟩,⟨(R u79 (R u76 Z544 76) 79),(R u63 Z1571 63),(R (R Z2565 u52 52) u58 58),Z3733⟩,⟨Z894,(R u101 Z1896 101),(R u115 Z2839 115),Z3910⟩,⟨(R u21 Z1078 21),(R u57 Z2080 57),(R (R Z3181 u58 58) u64 64),Z4039⟩⟩,⟨⟨(R Z298 u69 69),(R Z1367 u59 59),Z2374,Z3568⟩,⟨Z618,(R u37 (R u1 Z1677 1) 37),(R u115 Z2646 115),Z3776⟩,⟨Z929,(R u101 Z1938 101),Z2906,Z3956⟩,⟨(R u21 Z1133 21),Z2154,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4099,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1193 32),(R u76 Z2253 76),Z3327⟩,⟨(R u1 Z417 1),Z1500,Z2444,Z3644⟩,⟨(R u79 Z774 79),(R Z1761 u100 100),Z2753,Z3835⟩,⟨Z990,(R u101 Z1998 101),(R u121 Z2943 121),Z4001⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4131,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1235,Z2329,Z3469⟩,⟨(R u76 (R u74 Z501 74) 76),Z1543,Z2485,Z3707⟩,⟨Z818,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2796,Z3883⟩,⟨(R u21 Z1053 21),Z2047,(R u63 (R u57 Z3106 57) 63),Z4023⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4158,(R u36 Z157 36),(R u36 Z157 36)⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2349,Z3514⟩,⟨(R u76 Z548 76),(R u32 Z1608 32),(R Z2589 u122 122),Z3758⟩,⟨Z899,Z1905,Z2859,Z3916⟩,⟨(R u21 Z1085 21),(R u121 Z2102 121),Z3188,Z4044⟩⟩,⟨⟨(R u79 Z334 79),(R Z1390 u92 92),(R u63 Z2385 63),Z3574⟩,⟨(R u79 Z647 79),(R u101 (R u65 Z1703 65) 101),(R u115 Z2678 115),Z3783⟩,⟨Z936,Z1958,Z2911,Z3981⟩,⟨Z1154,Z2188,(R u63 (R Z3237 u59 59) 63),Z4081⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z4116,(R Z61 u10 10),(R Z61 u10 10)⟩,(R u32 Z1200 32),Z2261,Z3335⟩,⟨(R u65 Z449 65),Z1507,(R (R Z2460 u44 44) u64 64),Z3653⟩,⟨(R u32 Z791 32),(R u36 Z1774 36),Z2767,Z3866⟩,⟨(R (R Z1013 u28 28) u52 52),(R u36 Z2016 36),(R u121 Z3028 121),Z4007⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4137,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1248 57),Z2335,Z3475⟩,⟨Z528,(R Z1550 u96 96),(R Z2511 u51 51),Z3713⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2802,Z3896⟩,⟨(R u85 Z1062 85),Z2057,(R u63 (R u57 Z3118 57) 63),Z4028⟩⟩,⟨⟨⟨Z173,(R Z4165 u60 60),Z173,Z173⟩,(R (R Z1336 u92 92) u122 122),Z2361,Z3521⟩,⟨(R u79 Z556 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u115 Z2630 115),Z3762⟩,⟨Z906,(R u37 Z1911 37),(R (R Z2881 u52 52) u64 64),Z3944⟩,⟨(R u85 Z1106 85),Z2117,(R Z3205 u122 122),Z4048⟩⟩,⟨⟨(R u79 Z346 79),(R u21 Z1449 21),(R u63 Z2394 63),Z3579⟩,⟨Z671,(R u36 Z1724 36),Z2686,Z3817⟩,⟨(R Z959 u51 51),(R u37 Z1970 37),(R u57 Z2926 57),Z3985⟩,⟨(R u85 Z1159 85),(R (R Z2195 u44 44) u59 59),Z3307,Z4085⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
