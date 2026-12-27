import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2749243 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117657408552976) (lf 57349) (lf 57349)) (lf 162730942447624) (lf 1080987069898670224) (lf 1666398938913718322)) (node (node (lf 112709673787525) (lf 14362894422) (lf 112709673787525) (lf 112709673787525)) (lf 1466419) (lf 68725987057749) (lf 9445881521099734106302)) (node (node (lf 99516339626117) (lf 17046683755) (lf 99516339626117) (lf 99516339626117)) (lf 17114325179) (lf 59930162520101) (lf 3457325)) (node (lf 12819030159) (lf 1695949) (lf 139104396091565) (lf 3490145))) (node (node (node (lf 872488965) (lf 125354795368476) (lf 872488965) (lf 872488965)) (lf 7315267629) (lf 51132995624981) (lf 17114783959)) (node (node (lf 927837190414786694) (lf 17046683715) (lf 927837190414786694) (lf 927837190414786694)) (lf 1387137825643986964) (lf 123709890928845) (lf 1157564759124410592)) (node (lf 1237141) (lf 1728707) (lf 1892455) (lf 3350935)) (node (lf 1843361) (lf 14832771277) (lf 110620845065368920025317422) (lf 3457383))) (node (node (node (lf 13221666949) (lf 15033172003) (lf 13221666949) (lf 13221666949)) (lf 4228259887) (lf 52232641372183) (lf 17114816699)) (node (node (lf 1812127763) (lf 15772336214) (lf 1812127763) (lf 1812127763)) (lf 2039989) (lf 53332690034775) (lf 3514795)) (node (lf 14698373275) (lf 954875284410613892) (lf 9076870067985174806694) (lf 3457353)) (node (lf 6778363941) (lf 7449862223) (lf 62129856946225) (lf 3457393))) (node (node (node (lf 13355901063) (lf 12080144436) (lf 13355901063) (lf 13355901063)) (lf 401455) (lf 8255168603) (lf 1139548160517701820)) (node (node (lf 46732801122309) (lf 131956697071716) (lf 46732801122309) (lf 46732801122309)) (lf 139100906021021) (lf 12986944728738600452128) (lf 3490077)) (node (lf 121506572230797) (lf 963883583311200390) (lf 2056427) (lf 3539285)) (node (lf 6912598055) (lf 5436448785) (lf 132507057856721) (lf 3473789)))) (node (node (node (node (lf 9518817198302440767492) (lf 131951059927056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994736881380318609442) (lf 6107603027) (lf 2023603)) (node (node (lf 95118293049477) (lf 15302418532) (lf 95118293049477) (lf 95118293049477)) (lf 483379) (lf 68725987057693) (lf 1148555360443678910)) (node (node (lf 7822230220957683957892) (lf 139654083887216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 21475344432) (lf 1603336999258325028) (lf 3473717)) (node (lf 104464343318670) (lf 1794255) (lf 130307497500845) (lf 3228003))) (node (node (node (lf 2483200005) (lf 16644276252) (lf 2483200005) (lf 2483200005)) (lf 12685025453) (lf 1531270608053633044) (lf 17249018089)) (node (node (lf 79724190736521) (lf 125358553464916) (lf 79724190736521) (lf 79724190736521)) (lf 12685058213) (lf 123709890863261) (lf 3162371)) (node (lf 1220745) (lf 6778626117) (lf 1612349146650951718) (lf 3473729)) (node (lf 123705863938193) (lf 15906480325) (lf 132507192058063) (lf 3195245))) (node (node (node (lf 1543577607) (lf 15435874339) (lf 1543577607) (lf 1543577607)) (lf 11879702695) (lf 1540282755446259734) (lf 1711436586065690716)) (node (node (lf 10403111059) (lf 139652339056726) (lf 10403111059) (lf 10403111059)) (lf 11585104751532957909018) (lf 69825498701903) (lf 3293453)) (node (lf 51129505521691) (lf 6912860231) (lf 136905372803301) (lf 3195211)) (node (lf 55528894341157) (lf 16040730831) (lf 1657386792662171696) (lf 3359091))) (node (node (node (lf 73735) (lf 123157382692916) (lf 73735) (lf 73735)) (lf 7583703085) (lf 14832853147) (lf 69826438225983)) (node (node (lf 10537312403) (lf 15435915366) (lf 10537312403) (lf 10537312403)) (lf 139100905906333) (lf 140752589652176) (lf 3227941)) (node (lf 121506572181645) (lf 4765294601) (lf 62129722662957) (lf 3473751)) (node (lf 6912598055) (lf 7583965201) (lf 9445818464107210014928) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 10469269532) (lf 1597573) (lf 1597573)) (lf 1925293) (lf 14430150867) (lf 1859795)) (node (node (lf 918828892453707908) (lf 1925187) (lf 918828892453707908) (lf 918828892453707908)) (lf 12550824083) (lf 68725718491165) (lf 141304358969585)) (node (lf 1252047976952643590) (lf 21475229728) (lf 130307766132933) (lf 3408183)) (node (lf 2214830097) (lf 1679437) (lf 1957999) (lf 3391845))) (node (node (node (lf 9463472261) (lf 12080930868) (lf 9463472261) (lf 9463472261)) (lf 11611185293) (lf 117112149942421) (lf 8389615707)) (node (node (lf 6493974569610265067656) (lf 131955623329876) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228276247) (lf 139103053717661) (lf 3252619)) (node (lf 1270064574820999186) (lf 55531042086981) (lf 128108608413863) (lf 3227973)) (node (lf 417827) (lf 15906480269) (lf 140203773452495) (lf 3211631))) (node (node (node (lf 4765048839) (lf 16107044899) (lf 4765048839) (lf 4765048839)) (lf 12819226791) (lf 118211594469526) (lf 208915598770268)) (node (node (lf 7748434236364146507923) (lf 15772418144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819325107) (lf 12913288357932669026382) (lf 3178773)) (node (lf 10478164982626875818004) (lf 56630687948871) (lf 136355549880548) (lf 3342667)) (node (lf 125905692565637) (lf 16040714383) (lf 1657386792527724592) (lf 3252619))) (node (node (node (lf 9731907717) (lf 15772057652) (lf 9731907717) (lf 9731907717)) (lf 7583703057) (lf 1810525) (lf 1720444884026638398)) (node (node (lf 117108525670547) (lf 138553901154406) (lf 117108525670547) (lf 117108525670547)) (lf 1564735) (lf 140752589553824) (lf 3424553)) (node (lf 8117414157133615939732) (lf 1477224662940811272) (lf 68726792429613) (lf 3342685)) (node (lf 126455515504802) (lf 123709085573265) (lf 9445818464106941382832) (lf 3506559)))) (node (node (node (node (lf 1335443) (lf 13087506460) (lf 1335443) (lf 1335443)) (lf 1925307) (lf 14430134419) (lf 17114800375)) (node (node (lf 13892722831) (lf 2031683) (lf 13892722831) (lf 13892722831)) (lf 1387137825643986964) (lf 123709890977949) (lf 141304224751841)) (node (lf 1761431) (lf 680003) (lf 1062977070778040484) (lf 3522871)) (node (lf 1319069) (lf 7315497029) (lf 69826572574799) (lf 3539301))) (node (node (node (lf 10000375941) (lf 14227767331) (lf 10000375941) (lf 10000375941)) (lf 15906218125) (lf 117112082825364) (lf 17114833147)) (node (node (lf 7674638256168252850312) (lf 123159664394326) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 170428463464470) (lf 9298167940976811344028) (lf 3350935)) (node (lf 14698127515) (lf 117111747289221) (lf 9076870068535266394278) (lf 3342663)) (node (lf 1466531) (lf 7449747535) (lf 8855513644349823500462) (lf 3342703))) (node (node (node (lf 13355786375) (lf 16912449571) (lf 13355786375) (lf 13355786375)) (lf 16040583343) (lf 1108003719927611542) (lf 139104127525053)) (node (node (lf 46732801122323) (lf 139653010145376) (lf 46732801122323) (lf 46732801122323)) (lf 16845856923) (lf 53332689952801) (lf 3293467)) (node (lf 103914654638235) (lf 127008023109831) (lf 1007723) (lf 3391829)) (node (lf 1026915284114751620) (lf 7583965263) (lf 132507192107185) (lf 3375485))) (node (node (node (lf 9887797121270329483268) (lf 139650057355316) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318457409680) (lf 68725718605909) (lf 141304358953199)) (node (node (lf 14295474325) (lf 2031723) (lf 14295474325) (lf 14295474325)) (lf 1040447) (lf 106993846205060452603936802) (lf 3162411)) (node (lf 12819112087) (lf 180325276221448) (lf 139104396091621) (lf 3375457)) (node (lf 3288637449) (lf 132505178579089) (lf 1007667) (lf 98965710602256))))) (node (node (node (node (node (lf 155653) (lf 123154966773776) (lf 155653) (lf 155653)) (lf 162730942431240) (lf 1080987069898653840) (lf 2056439)) (node (node (lf 95118293082253) (lf 15033172035) (lf 95118293082253) (lf 95118293082253)) (lf 434227) (lf 53332555767837) (lf 1153061709118619838)) (node (node (lf 117108525670533) (lf 17047576702) (lf 117108525670533) (lf 117108525670533)) (lf 17114325167) (lf 59930162274341) (lf 3375413)) (node (lf 855771900466610318) (lf 1679555) (lf 132507057627309) (lf 3514795))) (node (node (node (lf 1409359877) (lf 126454307012636) (lf 1409359877) (lf 1409359877)) (lf 7315234853) (lf 51132995510293) (lf 16577781975)) (node (node (lf 1187857) (lf 17047249022) (lf 1187857) (lf 1187857)) (lf 169328347742228) (lf 139103322218709) (lf 1157564759124345056)) (node (lf 1319063) (lf 1859779) (lf 1612349146651181126) (lf 3375425)) (node (lf 15100813457) (lf 15906513101) (lf 110621361578709332567638062) (lf 3506535))) (node (node (node (lf 13221798021) (lf 15033720928) (lf 13221798021) (lf 13221798021)) (lf 7449485359) (lf 1540282755446358086) (lf 16846119099)) (node (node (lf 82814444134824463330082835) (lf 131955757547606) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 2031796) (lf 69825498701915) (lf 3522821)) (node (lf 981886983818403986) (lf 1026932878448541828) (lf 132506789404901) (lf 3490121)) (node (lf 3557072901) (lf 7449731087) (lf 62129856716849) (lf 3482023))) (node (node (node (lf 13356032135) (lf 13087703092) (lf 13356032135) (lf 13356032135)) (lf 7583703087) (lf 8255135771) (lf 1153060608667254972)) (node (node (lf 10182836931262867980292) (lf 16644866148) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 103915996946589) (lf 1585320401457250336) (lf 3244321)) (node (lf 121508719730843) (lf 1035941177349128326) (lf 1941613) (lf 3359063)) (node (lf 319495) (lf 62128917192781) (lf 141303419347121) (lf 3506557)))) (node (node (node (node (lf 1106053) (lf 16644177936) (lf 1106053) (lf 1106053)) (lf 1433773) (lf 5704933395) (lf 2056419)) (node (node (lf 112710479093893) (lf 15435874371) (lf 112710479093893) (lf 112710479093893)) (lf 417811) (lf 68725718556749) (lf 141304359002361)) (node (node (lf 1237015) (lf 16913465468) (lf 1237015) (lf 1237015)) (lf 21475344416) (lf 1603340847750348836) (lf 3506485)) (node (lf 104464343285902) (lf 1925327) (lf 8855504637150434525356) (lf 3309923))) (node (node (node (lf 4630683653) (lf 138548935098396) (lf 4630683653) (lf 4630683653)) (lf 11879686285) (lf 12544200348022960848916) (lf 140754200477928)) (node (node (lf 114908697059465) (lf 126458065109076) (lf 114908697059465) (lf 114908697059465)) (lf 12685058197) (lf 139103322218653) (lf 3187075)) (node (lf 1319049) (lf 6778691653) (lf 131407277777123) (lf 3506497)) (node (lf 15100813457) (lf 13758931085) (lf 132507192058031) (lf 3244397))) (node (node (node (lf 4764803079) (lf 15436374118) (lf 4764803079) (lf 4764803079)) (lf 12819243183) (lf 12617996332616565440534) (lf 208915598884972)) (node (node (lf 12013723795) (lf 125359358771296) (lf 12013723795) (lf 12013723795)) (lf 12819341499) (lf 69825364451415) (lf 3293455)) (node (lf 51129237069845) (lf 6912925767) (lf 131957033582820) (lf 3244363)) (node (lf 88255274414894044026257412) (lf 14027448463) (lf 13577312605488510795824) (lf 3391859))) (node (node (node (lf 73733) (lf 125356405981236) (lf 73733) (lf 73733)) (lf 7583703085) (lf 14698569883) (lf 1720444884832075870)) (node (node (lf 12147925139) (lf 15772467302) (lf 12147925139) (lf 12147925139)) (lf 851282596235411612) (lf 123709823778976) (lf 3309861)) (node (lf 121508719730829) (lf 5436399625) (lf 68727060930637) (lf 3490135)) (node (lf 6912532487) (lf 62128917192721) (lf 9445818464107210014896) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 10940022812) (lf 1204359) (lf 1204359)) (lf 1433763) (lf 14698586323) (lf 1859763)) (node (node (lf 1216014783430647814) (lf 1597547) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 837768498751226002) (lf 105181121531399715726917660) (lf 141304358969569)) (node (lf 1237139) (lf 1597507) (lf 128108474179749) (lf 3424567)) (node (lf 6509830173) (lf 5436448837) (lf 69826572574823) (lf 3424613))) (node (node (node (lf 10000343173) (lf 548899) (lf 10000343173) (lf 10000343173)) (lf 15906218149) (lf 121510330671253) (lf 8389615675)) (node (node (lf 7674566190327676371080) (lf 16644735060) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3422871575) (lf 139103053652125) (lf 3260675)) (node (lf 1270064576834265106) (lf 55531042021381) (lf 127008828350631) (lf 3293509)) (node (lf 811043) (lf 1695823) (lf 140203773452463) (lf 3244399))) (node (node (node (lf 9597689991) (lf 16107462768) (lf 9597689991) (lf 9597689991)) (lf 11745419407) (lf 135254360342678) (lf 141304224768221)) (node (node (lf 1220629) (lf 131956428636256) (lf 1220629) (lf 1220629)) (lf 12819325083) (lf 1843297) (lf 3227925)) (node (lf 10478164982626875817996) (lf 47834057990151) (lf 893035) (lf 3359055)) (node (lf 125906229436549) (lf 1071971074416623758) (lf 132507192107241) (lf 3449251))) (node (node (node (lf 79174032212100) (lf 131953475846196) (lf 79174032212100) (lf 79174032212100)) (lf 7583703057) (lf 53332555817045) (lf 14093884496544365527102)) (node (node (lf 117110136283283) (lf 139653412798566) (lf 117110136283283) (lf 117110136283283)) (lf 516155) (lf 1153045214430625952) (lf 3457321)) (node (lf 8117414157133615939724) (lf 1477224662940811272) (lf 110016382146554406048989228) (lf 3211615)) (node (lf 3288653861) (lf 132505178595473) (lf 9445818463007429755056) (lf 3539327)))) (node (node (node (node (lf 1597587) (lf 116558702215196) (lf 1597587) (lf 1597587)) (lf 1053944579064430754) (lf 14698569875) (lf 16712130791)) (node (node (lf 11745222791) (lf 2031811) (lf 11745222791) (lf 11745222791)) (lf 169328347856932) (lf 139103053766869) (lf 141304224686305)) (node (lf 14429642887) (lf 811075) (lf 1044961022799544484) (lf 3359035)) (node (lf 10805813393) (lf 7315628109) (lf 69826572574767) (lf 3359079))) (node (node (node (lf 11074117765) (lf 14228414548) (lf 11074117765) (lf 11074117765)) (lf 8707709976289488437388) (lf 990909030104334484) (lf 16980599003)) (node (node (lf 7674638256168252833928) (lf 125358687682646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 170427658059798) (lf 9298167940976811278492) (lf 3416479)) (node (lf 120407060603027) (lf 125907840311429) (lf 8781695141208057757862) (lf 3375433)) (node (lf 1859747) (lf 6375989319) (lf 9372026984762365821102) (lf 3375473))) (node (node (node (lf 11208351879) (lf 16912769148) (lf 11208351879) (lf 11208351879)) (lf 16040452239) (lf 1794139) (lf 1153060609606910172)) (node (node (lf 29139004465157) (lf 126459138850916) (lf 29139004465157) (lf 29139004465157)) (lf 9224227824150620029082) (lf 53332555735073) (lf 3326235)) (node (lf 103914386186389) (lf 118211393151111) (lf 1941739) (lf 3424597)) (node (lf 1026919682161262724) (lf 62128917192783) (lf 132507192074417) (lf 3391869))) (node (node (node (lf 9887797121271134814221) (lf 14227767363) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 131953275027628) (lf 51133398294557) (lf 141304358887615)) (node (node (lf 12147925125) (lf 2031851) (lf 12147925125) (lf 12147925125)) (lf 8523341871) (lf 15504023779) (lf 3244331)) (node (lf 10403111055) (lf 647245) (lf 132507057823949) (lf 3408225)) (node (lf 1333091880531165192) (lf 132506252353681) (lf 811091) (lf 9664225296))))) (node (node (node (node (node (lf 548869) (lf 125353990062096) (lf 548869) (lf 548869)) (lf 385069) (lf 1728595) (lf 2023651)) (node (node (lf 112710479126669) (lf 15033983072) (lf 112710479126669) (lf 112710479126669)) (lf 3959857203) (lf 68725987057741) (lf 1153061709118554302)) (node (node (lf 117110136348821) (lf 16644964464) (lf 117110136348821) (lf 117110136348821)) (lf 139650796044462) (lf 1603340847750594628) (lf 3391797)) (node (lf 87971266216078) (lf 1794253) (lf 139104127590605) (lf 3539297))) (node (node (node (lf 2483101701) (lf 10469859356) (lf 2483101701) (lf 2483101701)) (lf 11068532859376786243596) (lf 1531274456545771588) (lf 17249018103)) (node (node (lf 26940249612297) (lf 117661971955796) (lf 26940249612297) (lf 26940249612297)) (lf 12685058227) (lf 123709890928797) (lf 1157564758855909600)) (node (lf 1237129) (lf 1613893) (lf 1612349146651181094) (lf 3408193)) (node (lf 10805813393) (lf 14027432077) (lf 110621361574202983892762670) (lf 3539303))) (node (node (node (lf 7231862348606289805445) (lf 15301640227) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449468967) (lf 1540282755446358038) (lf 9372081034554964132026)) (node (node (lf 10134659219) (lf 16644751446) (lf 10134659219) (lf 10134659219)) (lf 8254906427) (lf 53332690001999) (lf 3547567)) (node (lf 1286173) (lf 1630279) (lf 136904835916005) (lf 3539273)) (node (lf 6778429477) (lf 100949364644900102929432590) (lf 62129722499121) (lf 3506545))) (node (node (node (lf 7305658333200028598407) (lf 116560312827956) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7583703087) (lf 14832853203) (lf 2089087)) (node (node (lf 10182981046450943836164) (lf 138553766936676) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 139100905971885) (lf 1585320401323032608) (lf 3326241)) (node (lf 103914654638229) (lf 1035945575395639430) (lf 68727060930661) (lf 3408215)) (node (lf 843815) (lf 7584096337) (lf 141303419314385) (lf 3539325)))) (node (node (node (node (lf 1204357) (lf 138548129792016) (lf 1204357) (lf 1204357)) (lf 1417379) (lf 6107619411) (lf 2056403)) (node (node (lf 112711552966797) (lf 15436636262) (lf 112711552966797) (lf 112711552966797)) (lf 12550840499) (lf 51132995575837) (lf 141304359002353)) (node (node (lf 5838659603) (lf 17047683198) (lf 5838659603) (lf 5838659603)) (lf 175926021586976) (lf 130307766132963) (lf 3522869)) (node (lf 104463940632718) (lf 1794243) (lf 9298240007368015970476) (lf 3342691))) (node (node (node (lf 4630814725) (lf 139648446742556) (lf 4630814725) (lf 4630814725)) (lf 15906250925) (lf 1531274456545656852) (lf 2056315)) (node (node (lf 114908697043081) (lf 14227955796) (lf 114908697043081) (lf 114908697043081)) (lf 12148056213) (lf 139103053717709) (lf 3195139)) (node (lf 87970997764232) (lf 5704818693) (lf 131407277777095) (lf 3522881)) (node (lf 303139) (lf 15906611405) (lf 140203907735759) (lf 3309933))) (node (node (node (lf 2617434119) (lf 1335403) (lf 2617434119) (lf 2617434119)) (lf 11879702671) (lf 118211661586583) (lf 208915598884956)) (node (node (lf 12013756563) (lf 126458870415456) (lf 12013756563) (lf 12013756563)) (lf 12685107355) (lf 69825364418639) (lf 3457297)) (node (lf 51129505521685) (lf 5839052807) (lf 136355080093924) (lf 3260747)) (node (lf 99517413499013) (lf 16040714439) (lf 13577312605488510795824) (lf 3473779))) (node (node (node (lf 139273) (lf 126455917625396) (lf 139273) (lf 139273)) (lf 401425) (lf 16846119067) (lf 1720444884832075838)) (node (node (lf 14295408787) (lf 131956831289446) (lf 14295408787) (lf 14295408787)) (lf 1135011022429913260) (lf 140752589652128) (lf 3375401)) (node (lf 6936696433977169445004) (lf 5436383241) (lf 68727060930605) (lf 3539287)) (node (lf 127005338427527) (lf 101553901350691461298487312) (lf 8892402629997261095088) (lf 3441023)))) (node (node (node (node (lf 1335431) (lf 98966515908636) (lf 1335431) (lf 1335431)) (lf 1532079) (lf 14295916691) (lf 1728691)) (node (node (lf 9731956871) (lf 16107044931) (lf 9731956871) (lf 9731956871)) (lf 1482805) (lf 123709890978005) (lf 141304358904033)) (node (lf 14429642899) (lf 565315) (lf 130307497435301) (lf 3473719)) (node (lf 6509830161) (lf 6241787981) (lf 62129856897103) (lf 3457381))) (node (node (node (lf 11074084997) (lf 1335363) (lf 11074084997) (lf 11074084997)) (lf 12684992653) (lf 120960574963908) (lf 8523833435)) (node (node (lf 7674638247921714299016) (lf 138552693194836) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228177943) (lf 9298167940976811344076) (lf 3293443)) (node (lf 10537361555) (lf 97926681115943859833552900) (lf 131407143297191) (lf 3342661)) (node (lf 1351843) (lf 5436465223) (lf 131407143362735) (lf 3285391))) (node (node (node (lf 10134560903) (lf 2031651) (lf 10134560903) (lf 10134560903)) (lf 16040452263) (lf 1108003719927611542) (lf 141304224653533)) (node (node (lf 29139004465171) (lf 16644833376) (lf 29139004465171) (lf 29139004465171)) (lf 16845889723) (lf 53332690051153) (lf 3277079)) (node (lf 10478164980977407000588) (lf 56630687883271) (lf 909419) (lf 3342673)) (node (lf 810742502000967812) (lf 1712209) (lf 141303419363565) (lf 3187075))) (node (node (node (lf 1155085) (lf 16644472884) (lf 1155085) (lf 1155085)) (lf 132503030849681) (lf 68725987057755) (lf 141304358985967)) (node (node (lf 10537312389) (lf 16107044971) (lf 10537312389) (lf 10537312389)) (lf 8523341883) (lf 1859683) (lf 3506473)) (node (lf 8117414157133615890572) (lf 180324605132808) (lf 110016824881924623630434348) (lf 3244383)) (node (lf 2617548809) (lf 132506252353741) (lf 1007715) (lf 85771570872336)))) (node (node (node (node (lf 873787397950718084) (lf 117658213859356) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417261) (lf 8043744303020015894674) (lf 16712130775)) (node (node (lf 13892706439) (lf 16912449603) (lf 13892706439) (lf 13892706439)) (lf 169328347856916) (lf 121510733455517) (lf 141303956250849)) (node (lf 14429642899) (lf 1614019) (lf 1062975421309026468) (lf 3391803)) (node (lf 15100813469) (lf 7315496973) (lf 69826438291535) (lf 3408231))) (node (node (node (lf 13221601413) (lf 14362001443) (lf 13221601413) (lf 13221601413)) (lf 1433647) (lf 120960574849172) (lf 16980598971)) (node (node (lf 1204243) (lf 126458199326806) (lf 1204243) (lf 1204243)) (lf 170428463366166) (lf 9298154428528259072156) (lf 3449251)) (node (lf 12550627475) (lf 125908377182341) (lf 9076843046387410583718) (lf 3408201)) (node (lf 1351717) (lf 7449731143) (lf 9372022478413690945710) (lf 3408241))) (node (node (node (lf 13355835527) (lf 17046683683) (lf 13355835527) (lf 13355835527)) (lf 8781505959783715618958) (lf 6376104027) (lf 1153060609606910140)) (node (node (lf 46731190509573) (lf 15301697636) (lf 46731190509573) (lf 46731190509573)) (lf 103916399665309) (lf 1585320401457348688) (lf 3391773)) (node (lf 121506572230805) (lf 127007486173319) (lf 1958123) (lf 3473749)) (node (lf 1368103) (lf 6510223437) (lf 141303419363537) (lf 3416479))) (node (node (node (lf 86321394720901) (lf 14228676692) (lf 86321394720901) (lf 86321394720901)) (lf 131953275027600) (lf 68725718605853) (lf 140204578824383)) (node (node (lf 14295408773) (lf 16912449643) (lf 14295408773) (lf 14295408773)) (lf 8523341883) (lf 8634112179769926238370) (lf 3309867)) (node (lf 12819062935) (lf 745551) (lf 132507057823917) (lf 3440993)) (node (lf 162730942447652) (lf 1080987069898670284) (lf 811059) (lf 13087408144))))) (node (node (node (node (node (lf 548883) (lf 126453501706256) (lf 548883) (lf 548883)) (lf 483373) (lf 5839167571) (lf 2023635)) (node (node (lf 112711552868493) (lf 15301640259) (lf 112711552868493) (lf 112711552868493)) (lf 3557187603) (lf 53332555702301) (lf 1153061708850118846)) (node (node (lf 117110136283269) (lf 138554572243056) (lf 117110136283269) (lf 117110136283269)) (lf 175926021586976) (lf 1603340847750594596) (lf 3424565)) (node (lf 104464343318678) (lf 1695939) (lf 139104127590573) (lf 3195235))) (node (node (node (lf 4630585349) (lf 131951865233436) (lf 4630585349) (lf 4630585349)) (lf 11879686309) (lf 1531274456545771540) (lf 16712130793)) (node (node (lf 82209907429036952849072136) (lf 123159530176596) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12148170917) (lf 139103322218701) (lf 1157563659344281824)) (node (lf 1319061) (lf 5704884293) (lf 1612345298024710182) (lf 3440961)) (node (lf 15100813469) (lf 14832738501) (lf 140203907735783) (lf 3178861))) (node (node (node (lf 1105927) (lf 15302156388) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 1540278906820018198) (lf 2072701)) (node (node (lf 10403094675) (lf 138552827412566) (lf 10403094675) (lf 10403094675)) (lf 8254873627) (lf 69825498701911) (lf 3383707)) (node (lf 18143888236565) (lf 5839118407) (lf 136905372803303) (lf 3162443)) (node (lf 6778298373) (lf 14027448519) (lf 1657386792662171728) (lf 3539313))) (node (node (node (lf 1122313) (lf 117659824472116) (lf 1122313) (lf 1122313)) (lf 401453) (lf 16846135515) (lf 69827243663455)) (node (node (lf 10182981059645553156114) (lf 139653278580836) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 139100905971869) (lf 141302345375905) (lf 3178789)) (node (lf 121508719763613) (lf 5436399685) (lf 62129722662989) (lf 3424599)) (node (lf 6912532487) (lf 6510223377) (lf 141303419314353) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 139647641436176) (lf 1335429) (lf 1335429)) (lf 1532077) (lf 5839151123) (lf 2056371)) (node (node (lf 918828891648401540) (lf 876611) (lf 918828891648401540) (lf 918828891648401540)) (lf 12148170899) (lf 68725718556701) (lf 141304359002337)) (node (node (lf 5838659591) (lf 139654889193596) (lf 5838659591) (lf 5838659591)) (lf 175926021586976) (lf 128108474425541) (lf 3359031)) (node (lf 1318945) (lf 1053962173398220994) (lf 9298226494919463764140) (lf 3375461))) (node (node (node (lf 78582687194285503361908741) (lf 12080021539) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12684992677) (lf 121510330785989) (lf 8523849851)) (node (node (lf 114910844559501) (lf 15772319828) (lf 114910844559501) (lf 114910844559501)) (lf 846776247694688404) (lf 121510330736797) (lf 3227907)) (node (lf 1269787) (lf 6778560517) (lf 131407277777063) (lf 3547567)) (node (lf 319523) (lf 14832738445) (lf 140203907735727) (lf 3342701))) (node (node (node (lf 4764917767) (lf 1925283) (lf 4764917767) (lf 4764917767)) (lf 16040468655) (lf 135254360342726) (lf 1711436586065690716)) (node (node (lf 14161240211) (lf 15033262176) (lf 14161240211) (lf 14161240211)) (lf 16845873339) (lf 12913153249393756520526) (lf 3490067)) (node (lf 51129505521677) (lf 6912794631) (lf 136355549880550) (lf 3293515)) (node (lf 125906229502117) (lf 13893165199) (lf 1657386792661942320) (lf 3539315))) (node (node (node (lf 9731907719) (lf 12080472116) (lf 9731907719) (lf 9731907719)) (lf 925745) (lf 1126020867820241050) (lf 1720444884831944766)) (node (node (lf 99516339626131) (lf 16644882534) (lf 99516339626131) (lf 99516339626131)) (lf 1135011022429847708) (lf 1153045214430625952) (lf 3408169)) (node (lf 8117288054694580748428) (lf 180325276237892) (lf 68726792429645) (lf 3277149)) (node (lf 95668720124038) (lf 132506252353743) (lf 9445818464107209818288) (lf 3473791)))) (node (node (node (node (lf 1597575) (lf 10469531676) (lf 1597575) (lf 1597575)) (lf 1925295) (lf 14698602707) (lf 1126035161941164210)) (node (node (lf 11745239183) (lf 16107724912) (lf 11745239183) (lf 11745239183)) (lf 29140480991253) (lf 139103322218715) (lf 141304224751857)) (node (lf 1237127) (lf 581699) (lf 1062977070778040516) (lf 3506487)) (node (lf 1297089471455658000) (lf 7315529805) (lf 62129856897071) (lf 3506533))) (node (node (node (lf 13221568645) (lf 1597603) (lf 13221568645) (lf 13221568645)) (lf 15906349229) (lf 120960574963860) (lf 8523833403)) (node (node (lf 7674638256168252850316) (lf 139652204838996) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 170428463464486) (lf 8265136760400524181660) (lf 3326211)) (node (lf 12550643867) (lf 125908377247941) (lf 9076870068535266394310) (lf 3211591)) (node (lf 1368227) (lf 6376005711) (lf 140203773255855) (lf 3309935))) (node (node (node (lf 11208302727) (lf 2031779) (lf 11208302727) (lf 11208302727)) (lf 12819226767) (lf 135254360244374) (lf 141304224653501)) (node (node (lf 46731190509587) (lf 138553498501216) (lf 46731190509587) (lf 46731190509587)) (lf 12550824091) (lf 53332690051105) (lf 3326231)) (node (lf 10478164982626875768844) (lf 98531217821735768159698950) (lf 876643) (lf 3375445)) (node (lf 1026919682631049378) (lf 6510223439) (lf 132507192107217) (lf 3219847))) (node (node (node (lf 24740957888517) (lf 138550545711156) (lf 24740957888517) (lf 24740957888517)) (lf 132503030833297) (lf 53332555816989) (lf 141304358985919)) (node (node (lf 12147990677) (lf 16108052592) (lf 12147990677) (lf 12147990677)) (lf 516143) (lf 6913040483) (lf 3522857)) (node (lf 12819112091) (lf 180325276237832) (lf 110016824868412175078228012) (lf 3318163)) (node (lf 3288653833) (lf 123709085556881) (lf 1007699) (lf 10939924496)))) (node (node (node (node (lf 1089541) (lf 123155772080156) (lf 1089541) (lf 1089541)) (lf 3288703013) (lf 1744981) (lf 17114783975)) (node (node (lf 13892968591) (lf 16913031292) (lf 13892968591) (lf 13892968591)) (lf 1387137825643986964) (lf 139103053766813) (lf 1157564759124410608)) (node (lf 14429642887) (lf 1630403) (lf 1062977070777794724) (lf 3522875)) (node (lf 1319057) (lf 14027432133) (lf 69826438291503) (lf 3424615))) (node (node (node (lf 11074183301) (lf 14362632278) (lf 11074183301) (lf 11074183301)) (lf 3288719399) (lf 1761367) (lf 17114816731)) (node (node (lf 1543675923) (lf 14362173526) (lf 1543675923) (lf 1543675923)) (lf 1396149972701069334) (lf 9298167940976408625308) (lf 3482023)) (node (lf 14698111123) (lf 1026937276964839618) (lf 9076870068535266164902) (lf 3424585)) (node (lf 3557138469) (lf 5302181903) (lf 1974385) (lf 3441009))) (node (node (node (lf 11208417415) (lf 17046986878) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 6241869851) (lf 1153060609606779068)) (node (node (lf 46732801187861) (lf 15772450916) (lf 46732801187861) (lf 46732801187861)) (lf 139100906021045) (lf 1585320401457348640) (lf 3440925)) (node (lf 103914386186381) (lf 127008023044231) (lf 1925347) (lf 3490133)) (node (lf 385063) (lf 7583965261) (lf 141303419347177) (lf 3441021))) (node (node (node (lf 95117487743109) (lf 14362001475) (lf 95117487743109) (lf 95117487743109)) (lf 131953275011216) (lf 53332555767885) (lf 1153061709118619886)) (node (node (lf 14295670933) (lf 16913358972) (lf 14295670933) (lf 14295670933)) (lf 8523341871) (lf 1876069) (lf 3326251)) (node (lf 12819062927) (lf 12175328519692063703106) (lf 139104396091597) (lf 3473761)) (node (lf 162730271342600) (lf 1080978823360118928) (lf 679987) (lf 116557896908816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x110a488c34b0885 0x72489c351098a 0x1df248ac06f00e2 0x18bc33749178fa6) (w 0x246e20384449233 0x2476117823102d9 0x247e32485f70849 0xf4a490c5f70cdd)) (q (w 0x92c127818b00c2 0x24963ee87909247 0xeac04749278f7a 0x24ae310844e9253) (w 0x1cec496c7e90ec5 0x149c2fe82ba925f 0x1afc36087a10e2e 0x79422487690ed6))) (q (q (w 0x1fa438746bf8696 0x24ce3ee87da9263 0x24de32489358ef6 0xbfc49cc1df056d) (w 0x1abc35886fb0412 0x96c050493b8012 0x24fe2c9866c927b 0x2506303860d0cfd)) (q (w 0x10dc2bc80410685 0x104c31d865b086a 0x19bc2fc82b89287 0x1b043f68717128b) (w 0x251e3b3876b0d7a 0x724a4c5ff0889 0x10d421b804101e2 0x253630684369297)))) (q (q (q (w 0x18e432d494f8cb6 0x254e148830492a3 0x114a4aac407084d 0x256608c89578c42) (w 0x1144229862306c5 0x25763f487e692b7 0x257e09a80ef02d9 0x258608981170039)) (q (w 0x1146228860708ad 0x192422bc9330f79 0x1a2c4a849638b8e 0x21d443b887912cb) (w 0x22d42bc88a892cf 0x1f7436e49699162 0x25ae07f84368dbb 0x25b63b187e90ead))) (q (q (w 0x1b7e38387d30dbd 0x1c920abc29902ae 0x1f5c3a442998fba 0x25c631c865e92df) (w 0x1f9c4b9c7e90ef1 0x10a24bbc4e312eb 0x1f24300497992da 0x68409647c98d8e)) (q (w 0x25f6181821a92f7 0x1c1a4bfc68b0c55 0x1f0c3b449818fa6 0x24c438149838f42) (w 0x261e2fd8508930b 0x1dec4c4c7dd0eb1 0x25ce4b987629317 0x1e0c3c0498d8886))))) (q (q (q (q (w 0x138c4c8c72b131f 0x1c124cac30d1327 0x266618389978532 0x4ce23182c70265) (w 0x19aa163c7d30eb5 0x266e22184638bee 0x19ba4cec6390cb9 0x1fa4391499f85f2)) (q (w 0x268e34789709343 0xadc4d2c9310e45 0x6640c149a7861e 0x205407f881a9353) (w 0x26b60cc81849357 0x19824d7c70f056d 0x23224d8c4710ac6 0x1eea4d9c6190c3a))) (q (q (w 0x26de3cd89b58fd2 0x26e643a80ff1165 0x19724ddc5790cc5 0x1b0437049bd8c1e) (w 0x26fe07f88b68dc3 0xdfc37e87770e9d 0xf0c4cd49c18412 0x1ae437f43bf877e)) (q (w 0x104421b43c38412 0x266e49084428dff 0x197a4e1c5fd0a11 0x18f410d49c585ce) (w 0x2726178830e938f 0x21924e5c1990259 0x26ae4d580f701f2 0xe3a4e6c4b1086d)))) (q (q (q (w 0x1b5a4e7c49d095e 0x1f7438246d78d72 0x215c44d801c93a3 0x274e2bf86629137) (w 0x1e0c38549d58966 0x276614f89d78ebe 0x277614189db8852 0x1e544efc7c30eb9)) (q (w 0x278e284842913c3 0x1f9a4f2c98b09c9 0x265c18849e79342 0xa842ff842a93d3) (w 0x27ae4f2842c8543 0x1e6a4f6c7830ebd 0x18d433749ef8fd2 0x27ce31d846e93e3))) (q (q (w 0x197a4fac4a709d1 0x17fc21449f788e2 0x1bf637e820893f3 0x13c24fdc47109e5) (w 0x26d43f349fd8342 0x26d633885cf0fcf 0x27124ffc46909d9 0x4ec2374a018956)) (q (w 0x2484222413b8836 0x46c08a801c9407 0x20fc4408960940b 0x20ec4b04a078232) (w 0x26941854a0990fa 0x28364c087de9417 0x19324a5c9cf1295 0x27a415149cf941a)))))) (q (q (q (q (q (w 0x1942506c1c504de 0x231c46184890aca 0xbe4464868b0d22 0x1af439287df0616) (w 0xa7438287070d76 0x207445d81930506 0x10401f80f50a36 0x283e06982c110ce)) (q (w 0x60a508c9970539 0x49c507801d018e 0x7bc12882530242 0x1a444644a0f836e) (w 0x9bc4d34a139186 0x1a5c46488c305f2 0x159450949a78d16 0x284e32686510c5e))) (q (q (w 0x159450ac7bd0ba1 0x2e4092818a942f 0x28660c781951002 0x252c19c84670975) (w 0xa4c30b8439086e 0x252e0908115140a 0x2452502c5191151 0x24c43ec4915826a)) (q (w 0x287620884529437 0x256450fc60d0d11 0x193450d82b69443 0x2192511c62f05f2) (w 0x194c30b4a258582 0x48408a84370526 0xada329c411143a 0x1c8c1854a2785f2)))) (q (q (q (w 0x3d4074801c9453 0xbe450582b69457 0x28be14c87da945b 0x1f743774a318616) (w 0xa6c0fe8a338e0a 0x1c9a51ac1c504de 0x1be251bc6f10fa6 0x39410486d10faa)) (q (w 0x12244e7829a9473 0x28ee0c98a2c939f 0x1ec251ec5ff0539 0x168451fc37f12de) (w 0x266a521c2fb1483 0x1af436087ed0ed6 0x131c15b87130e2e 0x1f4c3b3499b85f2))) (q (q (w 0x110c522c7ed0ecf 0x17e42ff899f148f 0x1cfa4cdc4c71336 0x292e3be8a498fa6) (w 0x293e2718a4d86ee 0x1c4a528c6390cfd 0xadc389c7ed0fa6 0x1f443574a538cde)) (q (w 0x295e00486fb14ab 0x145c28d82330b19 0x296e322861694b3 0x1bc252ec2e50435) (w 0xb7c52e4a5f8fa6 0x2452a874a94bb 0x24dc26e4a5586fe 0x29863ed864c926f))))) (q (q (q (q (w 0x1394531c9350c99 0x299e19e8a5894cb 0x141a534c2830535 0x131c2214a6b8bea) (w 0x1d643ee873c94db 0x26ba538c36f14df 0x127c23746c78d8e 0x161428c49af8272)) (q (w 0x29d62fe82b694e7 0x86a53bc283056d 0x5d453cc2e105d2 0x29f60e2850894f7) (w 0xc1253fc9750cdd 0x2a060c5818505a6 0x34235bc6b90d6d 0x17ec28246b9851e))) (q (q (w 0x1aec3ac8791084a 0x18bc2408a608f23 0x2a0e4c784dc94c3 0x2a1621283250a2d) (w 0x1c5c543c7830ed5 0x2a2e0e281fc9513 0x1932546c46b0c2d 0xbe453b4a8f8fb2)) (q (w 0x2a4e31d86169523 0x2a5624180df084d 0x137c54bc9910615 0x26364c684de9533) (w 0x110a54dc5ff0849 0x28c43264a9d880e 0x2a7e4cb830a9463 0xf942724aa1853a)))) (q (q (q (w 0x2a9653184de9547 0x2a9e2f8822d0bd1 0x7ba554c97309bd 0x190410d4aab8492) (w 0x2abe517864a955b 0x9bc1004ab18622 0x1d0c36086f51567 0xaea55ac3e506ee)) (q (w 0x15b43254ab79512 0x2aee3c187429573 0x8041bb8abd8dea 0x17062e0864a957f) (w 0xa6c0de81c51409 0x158c39286bb0e0a 0x28b2502cab10622 0xcac2124ab18506))) (q (q (w 0x2b0e16387de9583 0x2b1632685f7084d 0x1af436087df0ebe 0x22360c7070e16) (w 0x109a357c6b10d5e 0x1f7c2ff86bd0eb6 0x1ac6360864d053a 0x101c213896d14d9)) (q (w 0x1d6e1d685168e0f 0x752563c3d50bd1 0xcac4354ac98086 0x2b361e187b89597) (w 0xdba567c3990c91 0x13943be86bd0e7e 0x2b46069842c8d7b 0x1bda378c9170de1))))))) (q (q (q (q (q (q (w 0x1b1438c46f78d8a 0x139452583708e33 0x2b4e1f28376922f 0x822386c6c50e19) (w 0x292c2724a5794ae 0x245e1f3891695ab 0x2b5e0de83250a35 0x17e4360c6c10539)) (q (w 0x2b6e1f2836e95b3 0x1a2237dc6fb0411 0x17d42824add85e2 0x1d2e3a5837e95bf) (w 0x2b8617182dd0435 0x1932571ca2f0ca1 0x1f6c572c4250bee 0x1f02573c6bb0eb2))) (q (q (w 0x2ba63bf87c18f86 0x1af2575c4e50ba2 0xdba576c3e50656 0x1a2c4734aef8656) (w 0x1a444834af191ca 0x1a5c4844af38d16 0xaba57acaf3121e 0x4e42374af78c1e)) (q (w 0x27aa57dc63f15f3 0x249439e4afd87ca 0xaa411781d695ff 0x2c061378a8a83af) (w 0x1f1a581c9250ddd 0x1b1639685d10d8a 0xa4a582c7c30e81 0x29bc2144b07819a)))) (q (q (q (w 0x2c2e03e81749613 0x1462586c13705b5 0xc942144b0f8b0e 0x19ba589c51b1623) (w 0x11fc2124b158bf2 0x1aac3548008962f 0x1aae3e186f28d53 0x111a58cc48309bd)) (q (w 0x2c761418b1b956e 0x2ab258fc77b1545 0x18b43444aad8ac2 0x1c9435d87db0c9a) (w 0x18fc3444b218622 0x158c2fb8a849647 0x284c328864d1176 0x29b2509c7db0eb2))) (q (q (w 0x1a02542c4c71552 0x6dc5554aa98c72 0x2c962038a6c9557 0xd8214cc2990eb1) (w 0xbd45664b27863e 0x19ac33782470b42 0x26864d08762959b 0x10da594c2830575)) (q (w 0xaea595c0d308e2 0x146a596c4470bfe 0x1d8c5964b2f867a 0xbe45184b2d8e1e) (w 0x7140ff4b318c5e 0x282e5058a769667 0x2c9a59ac13502e1 0x17e43264b3780c6))))) (q (q (q (q (w 0x1f6c59dc29d1673 0x138a35dc6bb0e0a 0x10f23edc44912e6 0x4d40684b3d867a) (w 0x2d061808688967f 0xa725a1caad0436 0x1c2c59d4b458bf2 0x194c4334b478fc6)) (q (w 0x1a2c10a88791336 0x18ac160887703de 0xd1430d81b703ba 0x2d26299853100c6) (w 0x2c405c808507f9 0x26442724b4b834a 0x120c5a7c30f169b 0x1fe45a588150326))) (q (q (w 0xf9455a806700da 0x266c17c886706b2 0x94c439887904de 0x21dc0f786970d16) (w 0x7741608a251556 0x134c0318345036e 0x67c05c4b499692 0x19c036880f16a3)) (q (w 0x2d243154b53956a 0x1c1a5a4c5310c36 0x2bba5aac0df0906 0x1e5c2854b578e76) (w 0x1c40594b598f06 0x185a5aec03d16b7 0x1b455a4b5f883a 0x2bbc55e8b0096c3)))) (q (q (q (w 0x2d960cc882a96c7 0x145a5b1c3e516c5 0x29ce2c28a731592 0x340ea83410a35) (w 0xe3c31d86170526 0xe941fe4b6794e6 0xe3a5b4c0b90162 0x29ce5398b67082e)) (q (w 0x62a4adc11912b5 0xc7c128895b089a 0x18c0db81ef04a6 0x2bd45b18af0889b) (w 0x256c0c78ab092b7 0x29cc1a281dd089a 0x85410b862b0ca6 0xa5403181ef0416))) (q (q (w 0x1bb2226c1b7063e 0x2c04387895b8fd2 0x22c445b8a9116c7 0x1a5c0ee844d1152) (w 0x18ac3298a730d16 0x7bc1058215042e 0x6dc18f829500c6 0x14cc298861b06b2)) (q (w 0x28644d3444d9692 0x186c4cd82830c56 0x194e1e783c7068a 0x194a4d3c6970be1) (w 0x7740f7824904a2 0xd845a48531036e 0x194e031831f089a 0x2bd40f7824916a5)))))) (q (q (q (q (q (w 0xd140db81dd0d16 0xc7c1b083cf078e 0x1134329862b00c6 0x5c2226c5310c36) (w 0x245409646538272 0x245640681190306 0x9b448a4a73832a 0x6dc5158a73061e)) (q (w 0x231c17c8063063e 0x1fa439183451336 0x24560ee8a910e1e 0x2032515c2831475) (w 0x63c0d2830f04da 0x944515882b122a 0x1fa439181ef04a6 0x77417c8a910e1e))) (q (q (w 0x203248ac063036e 0x2ad4033806d1696 0xd6455581ef04a6 0x18c1a281b703ba) (w 0x243c3488af509a6 0x28ae5a4844d122a 0xf1c03380b91019 0x94c1b08ab516c2)) (q (w 0x6dc0ee8aab03de 0x2bd4031831f068a 0x11345158b49122a 0x279454a4a2b8332) (w 0x287a4f2c4070906 0x49c0f7843704a2 0xe2425d89e5116a 0x6dc1b083e50702)))) (q (q (q (w 0x20ac2698063063e 0x243c57a8535118e 0x2454515882b0326 0x287e30d8b49089a) (w 0x22d418880df1421 0x287c0918a1d04de 0x20ac0c98af50506 0x2d2422689151456)) (q (w 0x2da44064a118c36 0x94c55a8b6100ce 0x7741ac8aab03de 0x134c0318345036e) (w 0x2454487869115ea 0x287e5088b49089a 0x29ce0a180cf0c2d 0x1fa4596810b0315))) (q (q (w 0x94413783110e46 0x6dc0ee81ef04a6 0x287c4638063068a 0x28ac41581931422) (w 0x11345a4891515ea 0x94c128818a889b 0x186c226862a922b 0x37c360444d8a62)) (q (w 0x284606984268d83 0x192250fca9f0535 0x19145394a2b8aca 0x29cc2368a8c94e7) (w 0x2c1c546c19914e7 0x94c128818d0316 0x6dc0f78215042e 0x14cc30d829500c6))))) (q (q (q (q (w 0x296a54fc44d0c8e 0x11c43244a5b8526 0x1fa419e87d9087a 0x131c224876312c2) (w 0x18bc18f8345036e 0x28645584b498216 0x17b42b1858f1692 0x7741b08381078e)) (q (w 0x18c5558647063e 0x10444a5458f8242 0x94c128858f06b2 0x7bc351820b042a) (w 0x18c18f861b036e 0x134c29a85330a62 0x2a7c14a844d0c8e 0x4e43228b5e8b1f))) (q (q (w 0x44c0c4829314e6 0x85412982510232 0x191c0db812303de 0xb5c30b494b852a) (w 0x163c4a54a7385b2 0x14cc031831f0c36 0xd822c7ca9f089a 0x2a7c2c7838b0232)) (q (w 0x13922c7c063063e 0x1cac3c183e70f02 0x12244a5c26d0622 0x6640cf882d101e) (w 0x62c0858b1a953f 0x62a558c3451192 0xe241b04b498232 0x2ac4089840514b6)))) (q (q (q (w 0x6dc0ee8b490316 0xa542998063063e 0x94c10a82831206 0x63c54f4a5b84a2) (w 0x186c0db81ef14b6 0x163c226864700c6 0x296e4b984dc8b1f 0x37c3af8783168d)) (q (w 0x25bc3b94a9f952a 0x1204551496f86fe 0x2d4e03e8b5a9563 0xf3c45d8a590682) (w 0xd845778381078e 0x65440e880107ca 0x1dec558818f0326 0x230c50987dd0e7a))) (q (q (w 0x18c18f83451182 0x284e240841f0c8e 0x2ad2176c2cd05d9 0x8ac5a14ab180ce) (w 0x2ac405c80b30492 0x2d063208b409563 0x6dc031825103dd 0x2c760858b1c9687)) (q (w 0xd841e78b430316 0x18c18f834503ba 0x63c3488a13080e 0x258409a81849687) (w 0xf1c1e78b53003a 0x14cc5a1858e92c3 0x25825a1c44d0a62 0x120454f4961863e)))))))) (q (q (q (q (q (q (q (w 0x25844134a9f880e 0xf3c0cf8a9f1562 0x7741b0838b078e 0x18c18f8345036e) (w 0x163c3488a130a6a 0x113430d85310a66 0x2a7e139830c8717 0x1a2428b82f1100a)) (q (w 0x10942b1862d064a 0x1f8c3ac86510c9a 0x1dec3c187dd0e56 0xf9457684e50f02) (w 0x1cac1884ab18902 0x13945afc7810f06 0xd1430d8ab096cf 0x113429a85330a62))) (q (q (w 0xcac28b88e09563 0x19442128563064a 0x1e0c3ee87e30eb2 0xf9c27287810ef6) (w 0x14cc2988ab11012 0xc423c0c44d0902 0xe2c3c04ab184da 0x1a4450984071686)) (q (w 0x14c4299844d0b1e 0xafc54484468717 0x1e0625d8436857f 0x284e18f83cf06c1) (w 0x65440d89610ffd 0x28141b0818f0326 0xa0c18f88b104de 0x1e024b0c063036e)))) (q (q (q (w 0x2a3a3c0c199024e 0x2cb421b87e908e2 0x62a502c10b0242 0x28141b083810f02) (w 0x1834316863f12c2 0x7bc12982510d12 0xd1430d81b703ba 0x14cc2988063063e)) (q (w 0x1a4432384d30a6a 0x1e06226838b0b1e 0xf1c2388a191641 0x1a243068361086e) (w 0x7bc137825304a2 0x22944618aab141e 0xc7c30d81b70f02 0x14d4299853100c6))) (q (q (w 0x11341c5858f0d22 0x192c3e187e08717 0x28d458085f90de6 0x94451046f38aca) (w 0x18c3c0c1b703de 0x14d430d858f0716 0x6345468b488717 0x289c15e82810216)) (q (w 0x94453087dd0e22 0xbe40f7821504a6 0x21c403181b703ba 0x1e04160864710f2) (w 0x46450e458f80c6 0xb042c788650f03 0x113429a85330c36 0x19c5a8444d8716))))) (q (q (q (q (w 0xf1c5b08ab50ff2 0x21cc18f834506c2 0x94c4cd88790d22 0xb04555886703de) (w 0x18c1a281b703ba 0x267a1c5c44d0716 0x163e263844d8c5e 0x186c298838b0c55)) (q (w 0x258630d862a8717 0x63c5a44a058a62 0xea428c4a0f8622 0xa6c0de851b1433) (w 0x283c39287dd0e0a 0xa0c18f838106c2 0x1c1634e890904de 0x163452c8ac90a31))) (q (q (w 0x1bcc4738705141f 0x7bc105825304a2 0x240c03181b703ba 0x1a744848699121e) (w 0x23642998531052a 0xdd2382ca050716 0xc9421e4a61957a 0x2a361e384ea9513)) (q (w 0xb0443c4ac9894a 0x1092382c7051643 0x2cb619586511586 0x283c1c08a2106c1) (w 0x77443486f31196 0x2344031831f036e 0x7f21b0c8d311ae 0xb041b046f38dee)))) (q (q (q (w 0x6dc0f7820b04a2 0x14cc29880630c36 0xe2c348868b0a6a 0xd8650287050d26) (w 0x1b02298c4110871 0x1fa43c74533891e 0x141a360c70f0a6b 0x2b0c32647058bfa)) (q (w 0x37c24789550e1f 0x148c2fa8672940b 0x111c2fd8522941f 0x2d0e04b80b89443) (w 0x109a5a4c5930cd5 0x1f4c3f64b51891e 0x151427d853c96c3 0x20c0ba4b6b8c36))) (q (q (w 0x2dbe2d9821a96db 0x113a5b8ca6f06f1 0x1e0c3d14b73882e 0x2dde4c1844696eb) (w 0xdd42938b750e85 0x2dd63ee879c8e87 0x16ea5bcc4bd09d1 0x8c40ba4b7b879a)) (q (w 0x16742cf89c096fb 0x2e062fd852696ff 0x1efa5c1c92f06e9 0x1e7c2e48b858fa6) (w 0xbfc26589c0970f 0xedc1cb856d05fa 0x173c2e4866d0cd6 0x1fa43e987bb0fda)))))) (q (q (q (q (q (w 0x794294879b0f3e 0x173a17fc5930c5e 0x2e1c2924b898f76 0x25544b68446970f) (w 0x17225c5c4070696 0x1e8c2934b8d924e 0x1dae3b585fd0f06 0xa8606f848f0541)) (q (w 0xafa5c7c5f50a45 0x1e4a15fc4470ed6 0xdac2e7476b8fa6 0x27864f085048f27) (w 0x1e825b0cb610f3d 0x2dd43ac47a18f86 0x101c56584288eb3 0x2e461f784f096eb))) (q (q (w 0x13b25c9c4a909e5 0x256c3cd4b958932 0x256e2b2864a8f37 0x16445cbc3450a81) (w 0x1d7a5cdc1dd1733 0x1c24150475f96b2 0x275c21542a18eba 0x1e563e1879496b3)) (q (w 0x1cfa5cec0fd086d 0xde42e8873f970a 0x111a5c2c06d07d2 0x17c0f74b9f9702) (w 0x15e432e4ba184a2 0x22c42c988aa9747 0x22ac20388bc974b 0x2ea61a588c2974f)))) (q (q (q (w 0x111c28485350ec5 0x14d627b834b0656 0x10e23b1c0590a79 0x115c2e84bab81fe) (w 0x182c3404bad8c92 0x2ec62088baa975f 0x2eb235bc6b70011 0x277c2124bb38c5e)) (q (w 0x1b41bc47418e82 0x2424138880e93bf 0x2ede1a582be976b 0x19c25dcc48f0c99) (w 0x13dc2924bbb93ce 0x2efe5848374977b 0x202239fc73f0b9d 0x1cb25e0c26f04da))) (q (q (w 0xc36186872d8e5e 0x5d25e1c3e90ba1 0x13dc2934bc58076 0x89c13d4bc78696) (w 0x2f2e317864c9793 0x2f3647082711009 0x1e7a5e7cb610ce1 0x128c21b479f8fa6)) (q (w 0x2d4606f8b508fa7 0x15025e8c4fb0a6d 0xdc21c4bd38b22 0x1d7e3af842497ab) (w 0x19b25ebc47109d9 0x16bc5564bd98c5e 0x1a0a5edc6870d06 0x25f45ed4bdd85e2))))) (q (q (q (q (w 0x2f7e305851c92fb 0x2ab410d83010d05 0x1a14301868697c3 0x1a1e19588e48d0b) (w 0x2f8e01d823103b1 0x24a249ec3d11279 0x6dc5d04929807a 0x2f8e0da8be29743)) (q (w 0xa4a0f8c1b703e1 0x158432242938372 0x16f62ae85bc8c8b 0xd8a2dcc55d0b71) (w 0xc8c27e4363863e 0xcfe18e833e89fb 0xd0220ec3210839 0xc741a14341863a))) (q (q (w 0x7be0db81ee8687 0x16ea1b2c31f06c9 0x156c2c545bb8aba 0x16362ad858c8b17) (w 0x7520ecc1b503b1 0x6d40ed41d5836a 0x75e0da81d683b7 0x2c1a5f2c61d0c55)) (q (w 0x15745bd42d785ae 0x15de2a98576960f 0x15ca2bac5530ae9 0xc5419a45738aa6) (w 0xd5e18b8356866b 0x16922d1c5550b45 0x15542d045a58aaa 0x13e62ab84f88b43)))) (q (q (q (w 0x2d4a0e5c1ad0395 0xe344a14b53834a 0xefe26683be9287 0x2dfa5bdc2711709) (w 0x9344914b7f8aaa 0x248e0d6893a849b 0x2235ac6b50011 0x1acc00446ad8d5a)) (q (w 0xbe361802e8013 0x822061c6cf0185 0x1c0411242098df2 0x1ace38d82c8844b) (w 0xb22361c71d0591 0x1d1c1bf42c98e3e 0x1be63a4837e8d9f 0xdfa380c74d06fd))) (q (q (w 0x1d441bf471b8e9e 0xf163a983c486ff 0x13e238ec78909f1 0x1e1c27c471f8f1a) (w 0x13e63c584f88e8f 0x18023a4c7cb0c01 0x1f34300474d8f9e 0x1ace3f486b28c03)) (q (w 0x1b0a1e2c7e90789 0x1f743a446c38fba 0x1b363e186cc8e93 0x30a112c7c30449) (w 0x1cbc01740c38f06 0xb2639782c8805f 0x1b3a104c7d50411 0x1f5c3d446cf8faa))))))) (q (q (q (q (q (q (w 0x1ab63eb86ac8e5f 0x1d1a37cc7d70df1 0x1f4436947478fae 0x1ba63e886e88da7) (w 0x1c72398c7d10e61 0x1ed4004471d8fa2 0x1c063da87008013 0x1b2a364c7770d91)) (q (w 0x1ddc36c46cb8eee 0x1cce3bb87328db3 0x1c6a35ac7770d69 0x1c8436d471b8eee) (w 0x1b9639086e48db7 0x721c3c3870039 0xc7400e43218642 0x1c86449801c863b))) (q (q (w 0x72189c3130039 0xc8c00e431f863e 0xe0e1c1801c8647 0x721c6c38d0039) (w 0x21f400e474f9112 0x1d4e44f801c8ea3 0x723bbc8a30039 0x220400e4783912e)) (q (w 0x1e26446801c8f0f 0x723c5c8850039 0x1ff400e478d90c6 0x7640c801c8f53) (w 0xe3a00dc01b071d 0x441c747b5906e 0x5e00b838e8023 0x13f21c7c84f0f69)))) (q (q (q (w 0x6e416b44fd8376 0x1c86426872085af 0xc8a189c8350625 0x6cc38f43238376) (w 0x13e60d984f88e3f 0x1c723a3c1b30e8d 0x211c3a7471d8366 0x1d4641d87508e9f)) (q (w 0x1dda3a9c85b0ea5 0x214c3c1477790be 0x1e1e41f87868f07 0x1e2a3c4c84b0f11) (w 0x20c43c6478b9086 0x1ea63fb87a88f1b 0x250a00ec8130039 0x158c28e47b5870a))) (q (q (w 0x11c430887c38ca2 0xa6a3e5c43d0872 0x1f3e0e287cd9386 0x1f46143828514ad) (w 0x1f56151829d0386 0x1f3e4e889250f9d 0x4400b801b1135 0x1aec39247d791f6)) (q (w 0x1aee06f848f0622 0x1c343b587050535 0x159432587e50fbe 0x1c6415c4705838a) (w 0x17a23f4c7f30fbb 0x197a3fbc57b07ea 0x20662c587fd846e 0x10f441bc3a90c1a))))) (q (q (q (q (w 0x213e251894f086e 0x218e13985651785 0x154c11083991381 0x21b243ec5070a12) (w 0xd3435748818696 0x22162228449081e 0x2226439859310d9 0x196a446c32b11cd)) (q (w 0xfbc27448199032 0x25ac20a831c9127 0xea440c4897887a 0x128c4a88639086a) (w 0x228e4a3891a913f 0x17d438487950a0d 0x15940e287050536 0x250e25886629277))) (q (q (w 0x1c1638285f91275 0x2c24e1c637133d 0x29525c2c24b04ae 0xde252ac40b0812) (w 0x2b541bc4bc387ca 0x2f9e119858a95ab 0x27444c489f90539 0x197c11689c693f3)) (q (w 0x2b64358422d8cc6 0x7840f38a568d63 0x2b6631c8682938f 0x13dc2c981e50a49) (w 0x27c626189f097d3 0x2fae1ed83e306fd 0x1982060c0c10261 0xabc2c581318c1e)))) (q (q (q (w 0x5d45f18083010a 0x2fbe0f28bbc97db 0x26c627289b10ba1 0xc425f8c28d1619) (w 0x15542e44bf384de 0x6b40fe4bf58aa6 0x105c4d74bf7835e 0x47406849af8c76)) (q (w 0x4d41478bf98832 0x11cc1bf4bfb81de 0x1c6c3d6857697fb 0x27c44ba84de97ff) (w 0xae2600c4730986 0x11cc2124c038516 0x301e26184de980b 0x197a604c62115b1))) (q (q (w 0x2540c54c0b8c7a 0x301e23b8c06981b 0xd0a607c3ab0121 0x149a608c3a90086) (w 0x305627b8c1383ca 0x305e2588105086d 0x148a60cc3ad0cbd 0x307627b8c1b8b26)) (q (w 0x307e10185030ba1 0xada610c72d0621 0x11fc4e04c238bf2 0x19bc26e85990c6e) (w 0xaea612c9f10ce2 0x5c3bb4c2783c6 0x1392614c9030022 0x20405d4c2b87c6)))))) (q (q (q (q (q (w 0x25164ae8944985b 0x30be3c287790e32 0x221c44e85650a09 0x23f2618c3150636) (w 0x30ce2a985590c96 0x10ec1d5803d0685 0x192261ac10502ea 0x18cc3264c378ab2)) (q (w 0x30ee31086889873 0x30f608e811f1135 0x30fe18c83150849 0x1b3c620c7a70ae9) (w 0x154c11083971887 0x310e2a98c42988b 0x149a623c68d14a1 0x90415b4c498bfa))) (q (q (w 0x30de2a98c369897 0x31362b783310f21 0x2ef2627c04f0a4d 0x148a628c243047e) (w 0x313a629c3bb0782 0xbc415b4c4f809a 0x315e2d385f098ab 0x1d2a62cc4f70a09)) (q (w 0x183c32f4c5b87ae 0x15543354c5d855e 0xe6c2824c5f8ab2 0x318e2b1865a98c3) (w 0x132427183b90cd5 0x319e56f864a98cb 0xc72634c3d706ed 0xa40ff4c6b8086)))) (q (q (q (w 0x6c00b874e98db 0x8843284c6f8022 0x1a242d386a698e3 0x6d46354c738d06) (w 0xe4c1cb879098d7 0x31de1a2845098eb 0x19b263cc7b30b41 0xe9c25d4c7b8c6e)) (q (w 0x16b45284c7d8872 0xb942c0899c98ff 0x2641f980b69903 0x321634689709907) (w 0x1bf2643c7b90b41 0x3202644c26104ce 0x5c3c34c8b8d1a 0x2306460801b0022))) (q (q (w 0x32362718a4b06f1 0x323e391895d0cdd 0xc3c648ca370401 0x1a2264ac2f71927) (w 0x47c2284c978c16 0x326e396830a9933 0xc2a526ca4d09c9 0x270c4e04c8f991e)) (q (w 0x327e2048424993b 0x1f5a5ddcbbb061d 0x1982650c4b3093e 0x30f42284ca38c7a) (w 0x25164988944994b 0x802653c98f09c9 0x2c0c0ff4ca98f36 0x13dc0f285091607))))) (q (q (q (q (w 0x32b62d487d69957 0x10dc21c83a70685 0x32c600680f3195f 0xfcc25d819b0165) (w 0x1972659c3890132 0x9645f04cb58c7a 0x32066408c0914a2 0x86c52e85810cb9)) (q (w 0x32e64c38424996f 0xd0a65dc62f1549 0x10e41d38cbd8022 0x182c29c4cbf886e) (w 0x151c34885a70cfe 0x19fc30585369983 0x151c66085a70716 0x1c643d24cc18d22))) (q (q (w 0x28c62448a309987 0x331626484c30e35 0x331e31b828914a5 0x1bb2602c4091809) (w 0x28dc1834cc98d8e 0x240c00d8c28946f 0x332e3e487569853 0x149a666c99109bd)) (q (w 0x333e27b81e51952 0x1e42668c68b1339 0x334432f856308e2 0x15942e84cd38c72) (w 0x335e1e6868899ab 0x2ca66cc3c707f9 0x137a0bcc18102f2 0x122426f4cdb8902)))) (q (q (q (w 0x1164308853c99bb 0x3386316868099bf 0x338e24085650f21 0x1e0a672c9250a09) (w 0x339e47b801b002e 0x33a639189310571 0x33ae2b68ae30621 0x14f429b825503dd)) (q (w 0x33be2af84fc99db 0x324a678c6f10401 0x262c2134cf383ca 0x16e267bc4df19eb) (w 0x30245288cf984b2 0x33f660c8cd099f7 0xc8267fc4670c89 0xc043404d018832))) (q (q (w 0x9dc13a8aad0436 0x341604281749a07 0x341e2bf84ad12a1 0x34262d783030d01) (w 0xaba2f8cd030be1 0x18aa681cbe30c2a 0x138a685c6190d22 0x34361eb836f0776)) (q (w 0x343e194856f0a09 0xd0a688cc3f10f5 0xc541b74d138752 0x314c2714d15862e) (w 0x1cce39987ac98a7 0x345e3cb89ed0849 0x7a617b81e9056d 0x148a68cc1eb0575))))))))) (q (q (q (q (q (q (q (q (w 0x314e62983b9076a 0x346e05c8031016d 0x14dc1b0c3610a71 0xd8a68ec6190cca) (w 0x34862968d1f879a 0x12e625f83850971 0x2dc05c80310121 0x12fe0c98b18816f)) (q (w 0x61c0c282570141 0x348e34d865a9633 0x196a692c4a30879 0x144440c4d278af2) (w 0x34ae3e085ce9a53 0x19fa696c9ed0855 0x4642294d2f9a42 0x1d8e02b87629a63))) (q (q (w 0x1112699c57b0a3d 0x1d2a69ac4df12e6 0xfac5754d37868e 0x10642294d3984e6) (w 0x19c269ec61d1a77 0x2ba42724d3f8b26 0x2ea6a1c5cf1a83 0x161c3304d458106)) (q (w 0x3526209843a9a8f 0x14a26a5c9b70a51 0x2e044884d4d93de 0x15f40e785189703) (w 0x1d7e195875e9a9f 0x14e24f2c19313c9 0x14621c5c5370716 0x17d42934d5189f6)))) (q (q (q (w 0x24cc3d08d538c9a 0x101c48887650ed2 0x145a6aac34b0902 0x2c26abc54509f6) (w 0x35660f780970492 0xe2a53fca7f09bd 0x356e30d854509f6 0x16641a383bf0789)) (q (w 0x148a1dfc95d125a 0x186456c43c59306 0x13dc19589e29abb 0x24b44f78a209abf) (w 0x358625186629443 0x10a26b1cb610cd9 0x24b42234d6593c2 0x35a611480b09acf))) (q (q (w 0x34d26b5c4f70a0d 0x11d42608d6d881a 0x2a8c49a86509adf 0xc4249ac4850ad6) (w 0x13ec30b4c7198e2 0x35ce141829c9ae3 0x34c26bac2f91141 0x205a6bbc61d08d6)) (q (w 0x26242124d798272 0x35f62408c3e9af7 0x35d627686931ae9 0xc4a225c9470895) (w 0xbe44a34d7f818e 0x304c4454d81898e 0xdbc1f288950a8e 0x2c1418d8315062e))))) (q (q (q (q (w 0x4e41754d838f42 0x196c11b82cd0582 0x361623684690cbe 0xc4c2998b9d10f5) (w 0xa0c09c813f102e 0x11a423582c110c2 0x2a8a09fcd85113a 0x4e444a88170326)) (q (w 0x1dec53688a10d22 0x12043ab8989125a 0x2a8e18c83171afa 0x11ac21b8b9d1afd) (w 0x6842764d8588d2 0x17062e0866c9b0f 0x1c943f587d90612 0xc6414187490f92))) (q (q (w 0x362617c862f0636 0x36246c5c2c110c1 0x22846c6c895113a 0x363e349869d0d32) (w 0x262421284831af1 0x1a2c4508a6d0eca 0x363c4418aa3113a 0xc5418c8317027e)) (q (w 0x35dc6c2887b10fe 0x2a8e6c784ec827f 0x137a6bbc6991b0d 0x131c25f4d798326) (w 0x30fe2478c3e897f 0x1a126c2c9d70539 0x96c0c54d918b5e 0x35fa6cac6851b27)))) (q (q (q (w 0x24b45364d7f81fa 0xc5418b8ada9b2f 0x34526cccabb15b7 0x1f245144d9b87aa) (w 0x1a54450862f05f2 0xc6427584e9031e 0x22626cec2830636 0x25c53d413f827e)) (q (w 0x29ee448883500fa 0x367e30f85a70cfd 0x2ec04c83f90021 0x1fec038807d0162) (w 0x2244137826d112a 0x25626d0c19904be 0x9d40584da38822 0x369e56d88949b4b))) (q (q (w 0xc6414187c9151d 0xc5c2234da98636 0x16b43424dab8632 0x6c00883129b5b) (w 0xe846d8c3ef1b5f 0x1a544fe4db39122 0x2d665ac829c9b6b 0x36de27883cb0315)) (q (w 0x11526dcc0df0539 0xc5453e4dbb8c46 0x8cc0ea4dbd8636 0x37062d885409b7f) (w 0x304a6e1c135102d 0x36c26e2c31b062e 0x145421d4db187ea 0x372625886609b8f)))))) (q (q (q (q (q (w 0x372e06381030625 0xa723eec7dd0ed9 0x8545f04dcd8e1a 0x224441a8143041e) (w 0x13b26e7c68b0c32 0xb340a18dd1833a 0x128c5ce860d0cbe 0x1d926e9c3130d32)) (q (w 0x42c43084470f9e 0xc6418b812d0582 0x221c0cc8dd5862a 0x10f443f833d006e) (w 0x375e07e84b10dfe 0xc2c392892514f9 0x31ac44382af10c2 0x3f418d8315067a))) (q (q (w 0x42c2254dd98626 0x21fa225c319062e 0x10f42088471150a 0x228417c8dd90872) (w 0x50c6e78193059a 0x220c07e8dd7102e 0xc4c18c83171ba6 0xa6614c830a9ba7)) (q (w 0xc5418c80df0856 0x64c45082f91b16 0x373e40b8dcf0906 0xc5418c82990849) (w 0x131c225429985f2 0x1c4096811910fe 0x63c0ca87fb01ea 0xa666e782f90532)))) (q (q (q (w 0x369a225cd830eb9 0x1e546de88870a92 0xc64212875d160a 0x1bcc3cc4da7862a) (w 0x18646d3862a8de7 0xa644508d8b0d16 0xc6431687c88533 0xc40964da78636)) (q (w 0x6646ebc0f502ea 0x170c3384dd98626 0x1de43f8830f09c6 0x1db44968a870e5a) (w 0x37622e1cb25098e 0xc5c2e1887f0232 0x228417c8697112a 0x1fea6ecc8990d16))) (q (q (w 0x63c0ca817500fa 0xbe46d0830e9bb7 0x18e46d388a10e46 0x4fc6ed8dd90cbe) (w 0x369e18980f50506 0xdd4610cc210e89 0x46409680671b42 0x368607a8315062e)) (q (w 0xc2a6ecc6391a11 0x268617c8b251342 0x16dc27e85850021 0x196c30b8aa90b66) (w 0x228430c86390606 0x368443f841d1342 0x13f643d8891062e 0x2924096806715a5))))) (q (q (q (q (w 0xc2c43f87270232 0x225445082f91342 0xc5c27e86970d16 0x13f643d847101ea) (w 0x25144d0c10b0259 0x251617c83090e46 0x228430c868b1551 0x2c412f824f128a)) (q (w 0x1fec0388a7b170a 0x56427e819509ae 0x3d46d38a7902be 0xa6423882c110c2) (w 0xc4c44888351b9e 0x4fc44c8dd310f6 0xa662558d7682b3 0x1fea27ec2cd0286))) (q (q (w 0x36cc1f8889516f6 0x440d0831509e2 0x197c32e84a70ac6 0x13f414c814305b2) (w 0x22440ac88830d32 0x5661898899027e 0x22640ac82c105ad 0x13f61f884f082b3)) (q (w 0x114a4a2c70d0f31 0x33c2294a7b8c3a 0x22826d0c61d0192 0x205c6688193150a) (w 0x129c25983ad1106 0x369e18c831708e2 0x221c5368ce50ec9 0x158c2c288831142)))) (q (q (q (w 0x197c33086990d16 0xc6c18a8319062e 0x1a2c3414da79b4e 0xbe445086191b67) (w 0x16c46774dcf85e2 0x185c315867f0a1a 0x228430c868b19a2 0x143618c8317150a)) (q (w 0x1434677c1931b85 0x143623880cd019e 0x63c0c884fd0ff5 0xa7436f81509ba7) (w 0xb04430828301be 0x128c40b887b1ba6 0x143444186990956 0x170a0a8c12f08e2))) (q (q (w 0x220c44a88a119de 0x1a6434b868b10f6 0xc5c0a8865f086e 0x6c6e780c7019e) (w 0x22446d0887f1b4e 0x1f24381829c82a3 0xc6414180df0a1b 0x1b7e6c585c38636)) (q (w 0x370c36f87d310f5 0x21fa36fc0c7019e 0x291c3374da188a6 0x1b7c4418da1098e) (w 0x33c18c831705f2 0x1bfa36fc8a10192 0x18e436f4da1895a 0x5460a886030c5a))))))) (q (q (q (q (q (q (w 0x1b7e0368c2106e1 0x369e18c83171509 0x35726e1cac1110d 0x33bc6d34d5d8d16) (w 0x1f4c21b888308e2 0x10aa677c0cf018e 0x1c2c32d89ed08e2 0x220c14e862d0d32)) (q (w 0x21ec5aa80df0b86 0xc5418c831719de 0x170e16088610506 0xc5418c80df16b1) (w 0x10e4287834296b3 0x2d6443d862b095a 0x18e430b865b08e2 0x170c45086190d16))) (q (q (w 0x21841758283046e 0x3409a88170582 0xb3406680cf018e 0x31c53d887e818f) (w 0x5640a880c9019e 0x10e2063c899027e 0x10da066c437074e 0x245c3fd415198fa)) (q (w 0xc5418b806700e2 0xcf43ad843c82b3 0x225449d888714ce 0x227444886290d22) (w 0x18bc45086830b87 0xb0443082831b52 0x33c190814305a6 0x544303860d0c22)))) (q (q (q (w 0x20d440b84891afe 0x1fea3adc883113a 0x5660388159032a 0x22842e1817d0d05) (w 0x21841418da90c5e 0x5640cc812d0582 0xc4c6e580c7113a 0x184430686071132)) (q (w 0xdc6ea888682b3 0x564238843d067a 0x372c208887f0332 0xa6a0acc8990626) (w 0x170e0e28a7d128a 0x221c16088610506 0xc540ac8439067a 0xc4c6e588990636))) (q (q (w 0x1c243ca850882b3 0x1d6c0ac8882922f 0x4d409f8899018e 0x31c44c813f0eb6) (w 0x1d6e6e2888a82b3 0x345249dcce90615 0x35f41f2875d160a 0x1f241418d8a98fb)) (q (w 0x227418d83190c5e 0x31f444e4cef8eae 0x224441a897c98fb 0x2254660875a92fb) (w 0x1d5c4f7861d18fa 0x21ec44e88831afa 0x35fe2c8852298fb 0x31f44504da79116))))) (q (q (q (q (w 0x220c6be887f19de 0x218263ec87b113a 0x664160881701be 0xc3a677c0d3025a) (w 0x31f444c4dcb84da 0x17c263ec0c702b2 0x1fec3488cc11b4e 0xf541f283e7112a)) (q (w 0x228430c8d831a2a 0x24b44f78b05164a 0x31f46be87570eba 0xc5c441815910f6) (w 0x226418d8891106a 0x36c20acc0c7113a 0x31f64fe8b259122 0xb6616c82d30d05))) (q (q (w 0x22542388b251b39 0xb044308d891b52 0x18b45ee4d838c5e 0x1e7439687490612) (w 0x15144458dc50f4a 0x9bc38288870c56 0x18643498c7d112a 0x21841418d831142)) (q (w 0x31f618d83190582 0x148a6c1c4711b0d 0xc5c2c9893f16c2 0x4fc63e4b618636) (w 0x22640ac80c7113a 0x186c2a3862a818f 0x56617c866c827f 0x13aa63ec54512c1)))) (q (q (q (w 0x19240c783d508e2 0x1ef43f0830f0ba2 0x1e6449287950e5a 0x227444385651862) (w 0x3676250843c9b13 0x369e34986190c55 0x36c6227806108a5 0x13b2225c44b1af9)) (q (w 0xb0431481090952 0x112c44181a1025a 0x105c02c835b002e 0x4c4488db108a2) (w 0x21ec08d861d0016 0x10446d84109913a 0x187406381090897 0x31c1af8c988213))) (q (q (w 0xb34314865c9933 0xabc0ae86609b9f 0x105c6e7814305ce 0x6f42b1860d0c2a) (w 0x14242828db110c2 0xc6c18a88871b7a 0x11420aec61d0026 0x5c6e7c11f06b6)) (q (w 0x366c2744dd3894e 0x36c420b88911ba6 0x225456d88830d32 0x2aec30e815d0a92) (w 0x37143ce87a3124a 0x31c0848c991116 0x57630e844a8213 0x1e943868cef0539)))))) (q (q (q (q (q (w 0x218402c82831b8a 0x21ec08d82c108a2 0xbe45b0444b82ba 0x112e22580c695b7) (w 0x2d8630e869d0c55 0x3266308861d1b61 0x33be29e805f08a1 0x14626cdc61d06be)) (q (w 0x32646774dd38af2 0x424225888b06be 0x3622084c61d018e 0xbc4139862b0a8a) (w 0x19fc34287fb0c5a 0xfbc2d883f1112a 0x13c425584a9002e 0x22440a1819d09da))) (q (q (w 0x186c34982d90026 0x1a0c0bb84ec8897 0x186c225846d08d2 0x171a0bbc0c70d26) (w 0x15941f28505124e 0x16443158545110e 0xc546ae8685113a 0x186c66088950636)) (q (w 0x9bc1f28a148897 0xc6c18a8505124a 0x1cfc1ba446d8aca 0x194033826f07ca) (w 0x18ac2c8852f0a5a 0x225418a831714a2 0x18aa297c61b1982 0x227423688870a8a)))) (q (q (q (w 0x45c225817f0a5e 0x112e30d8cc1112a 0x221c160870510c1 0x16240ea452f913a) (w 0x145c493c51b0e7f 0x11ac20e8017066e 0x19d416082d70c2e 0x14bc27d8d5b0b62)) (q (w 0x31c00580131122 0x5dc441861b0212 0x11b4443452f8d16 0x1a2c44e852f0a8a) (w 0x225422581771106 0x220c30d80c71982 0x36f4430417782ee 0x16446ad82c1110e))) (q (q (w 0x1fc417c86710897 0x131c3b28a87124a 0x11b618c831714da 0x220c34c869d1b19) (w 0xa6a236c8a108da 0x170c443452f8e1a 0xc6c18a862b0a8a 0xb0443082830c36)) (q (w 0x42443f817708da 0x11b617c82b882ef 0x18bc56d45c38506 0x1a74450889d112a) (w 0x146250ac6930d32 0x128c6bb4adb8552 0x181c288862a9933 0xd0a677c94f1a4a))))) (q (q (q (q (w 0x37126bbc5790afe 0x107c688875713de 0x68408b818a9a23 0x5c0a1809d05a6) (w 0x344443d84a1094a 0x4c448847108d2 0x220c50a8d871106 0x33e43414d119116)) (q (w 0x363630c8cf98cfe 0x1e946dec719144d 0x31a6edc5f91bab 0x266a688c1771a22) (w 0x8ac4be499b83ca 0x67c05980b905b2 0x1fec44a8619012a 0xf9c1f280671142))) (q (q (w 0xdbc1ba8a6d07aa 0x37143d18abb150e 0x31c18a8319062e 0x5dc445810910fe) (w 0x163c45040c79a22 0x22745368a450d22 0xc5c34886971142 0x36643d142d98632)) (q (w 0xb6444a897d9b8a 0x5dc4458d11018e 0x1162063c10910fe 0x3e44e6410986b6) (w 0x2e2688c41102ef 0x18346d8424d849a 0xa0c3a44d998c06 0x377e1fa84ea9bbb)))) (q (q (q (w 0x21fa063c0c71131 0x36ae085811b1b56 0x2c926f0c7030535 0x6842794b25802e) (w 0x379620a84369bc7 0x32d26d7c0171b5d 0x22445924cb58af2 0x22446d74b2587de)) (q (w 0x36be12585ee9123 0x16326f3c0d30259 0x36142144de98472 0x37b61e486849bd7) (w 0x14c1e580ab1631 0x36a26f7c185025a 0x183432d4da98c5e 0xe7c1d184351be3))) (q (q (w 0x37d60d084ea9be7 0xb04430828316b1 0x6742754b59902e 0x151c3ad4df78952) (w 0x228460d888a8eb7 0x173a60dc6190c36 0x362a6fcc27307d2 0x36a44504d8b94fa)) (q (w 0x37ee11b858c9b53 0x363e44c8d8f13f9 0x14f26d8c4171b61 0x25402e83ff0eb6) (w 0x3714445818500b6 0x24b44f781a11b56 0x34526d5c899018e 0x363c1ea8dab0e76)))))))) (q (q (q (q (q (q (q (w 0x3b41894dab8712 0x12542098b9d086e 0x11c424c8b589bfb 0x2d640d08aa296b3) (w 0x22646d58dfd10f6 0x7742a0888a9547 0x1bdc4f782011b8a 0x1b41b987450e76)) (q (w 0xf1c44a87fb04e2 0x224459283f10792 0xf5418a83171546 0x2dac6184aa39b1e) (w 0x8046e281dd1116 0x1cec37b892513de 0x1b41b987450e7a 0xf1c44a87fb04e2))) (q (q (w 0xc5c4488b2507e2 0x30c632383d5062a 0x11bc24a8b5910f5 0x31c551860b0c22) (w 0x2a8e44c8d8f1862 0x37143ce8989187d 0x125424c887b102e 0x181c30d846f1116)) (q (w 0x2a8c44c80c70c06 0x2a8e6c788991862 0x7744458b6b1b85 0x26244f782011b8a) (w 0x1d1439e873b0dee 0x1fec138806d06e6 0x2c941f883c7112a 0x128c24b887b1122)))) (q (q (q (w 0xc5418c831708e2 0x182c40c4b5987aa 0x7744458b6b0a82 0x1bdc4f782011b8a) (w 0x1b41b987450e76 0xf1c44a87fb04e2 0x224459283f10792 0x1a641ea8315062e)) (q (w 0x17840d583fe9863 0x30c41c4863b0cb6 0x363c3158b5909da 0x2264551889d0d32) (w 0x37144db85ca96b3 0x22543fd82710b26 0x158c4488b2507e2 0xf54063865b08de))) (q (q (w 0x32a2063c8990d32 0x1fec1388dc500da 0x224459283f1112a 0x222c0f280c7092e) (w 0x181c30c861b1142 0x2a8c44e8b590c06 0x3452063cd8f1132 0x148c3d188919576)) (q (w 0x2a8e2c9831b062e 0x1b7a592ca490e4d 0x63c18a831704de 0x22541d083d509da) (w 0x31c1fb87fb07ea 0x355c6c446df9b1e 0x18bc1398a151116 0x139c450889d1aea))))) (q (q (q (q (w 0x1fec36f86930d32 0xfd41d183f7112a 0x363c06383a1073e 0xc5c60d40c79132) (w 0x25f444146df8636 0x22443cb47fb818e 0x222c2a2888714fa 0xc5416088610ff6)) (q (w 0x31c44183e50636 0x27bc36f862a8ff7 0x220c1f28d150e76 0x173a36fc7fb018e) (w 0x2f9443f47fb84de 0x25f617881869123 0x28563b48b0506dd 0xbcc17b81bf1471))) (q (q (w 0xa6c14e8d7d0326 0x1c344c483110612 0x34543a2873d0e5a 0xb04430828304de) (w 0x1c002888f1066 0x220c1f280c71106 0x112c3fd4005818e 0x1cf44928abb0f8a)) (q (w 0xf94551888b1a2a 0x1a2c45080c71106 0x1636f8005113a 0x36a2003c9770ce1) (w 0x24946c5444b8d22 0x221c18d875b0f3a 0xc5400288950a92 0x1d6e07c86fe8dbf)))) (q (q (q (w 0x1204244887b102e 0xb04430844b08e2 0x1a5c44e80c71106 0x21fa225c005112a) (w 0x31c441844b05b2 0x18ac002c005112a 0x266c44542d98dbe 0xb6430c861b1142)) (q (w 0x22440638883062e 0x2ea002c6df000a 0x26ea063c3f9010a 0x1a346ec42d985ce) (w 0x1b7e3468c808897 0x4b2419c1930615 0xd8c227488f8232 0x25de08582ba9123))) (q (q (w 0x1bfa514c1931451 0x1444c4a3981fe 0x2a8e20b8452800b 0x145a5acc1dd0401) (w 0x184460dc51b1b7e 0x30fe17883089863 0x196a640c3d509dd 0x32a631c85790d1a)) (q (w 0x318e282847118c5 0xc3268ac4a30869 0x97c1844d7585e2 0x8c40ea4d7d85e2) (w 0x4400d87509b13 0x2fc2457c8af002e 0x2ab45708bf18602 0x362e13b82750436)))))) (q (q (q (q (q (w 0x1144229835f1a01 0x2fc52b4d018c46 0xadc0f482bb05e6 0x288c26b8a5294af) (w 0x363e17c862f145a 0xdd26d4c61f0a6d 0x36ae5e3834b03ea 0x36fe1cd845d06fd)) (q (w 0x370e2d3861f0a7d 0x8bc6e2c04303a9 0x182c6ecc5190a2e 0x1a5c2bc89bb0cb6) (w 0x86c53c8ca29bfb 0x36407086b69bff 0x18e41818db29c03 0x380e2408ae69b67))) (q (q (w 0x3ce20a80f30d71 0x86a169c2d30285 0x196c11b86b98596 0x446734e058cbe) (w 0x1adc6df4ce791ee 0x193414e864b0052 0x12746734e078536 0x1f4414e4e09895e)) (q (w 0x2dce3108b728fa3 0x612705c1171395 0x162428e4e0d85a6 0x309e0878c269c1f) (w 0x1942708c6fd0d6a 0xf442dc4e138446 0x384c14d4e1584b6 0x1422709c93313a2)))) (q (q (q (w 0x6c414d4e178656 0x10143a44e19835a 0x131c41e861d08a6 0x289c17c871114a6) (w 0x18bc0d981b1035e 0x19c0c7812c9c37 0x1aac39181fb061e 0x289c17c87151262)) (q (w 0x6b40d881af04de 0x1a5c42880d31c3b 0x386270dce1b10b2 0x38624f4c82f13d2) (w 0xb0441781fb1466 0x19c13781ad035e 0x386c42e869110a2 0x63c16089e883f7))) (q (q (w 0x21440fd826f025a 0x34c70d885d0d22 0x214470e885c83f7 0x7ec420869d0d26) (w 0x1c8c18441fb81a6 0x3864160882e93d3 0x6bc15d871113a2 0x7ee0fd810b0362)) (q (w 0x2fda29ac4070a69 0x12245524a3384de 0x2dde5bb852697ef 0x6cc0d7834b0a4d) (w 0x6cc0d68e169c37 0x386c4244e1d908a 0x118e23184449c37 0x1db270fc4a31471))))) (q (q (q (q (w 0x151c70d4e219b7a 0x388e1788c089c37 0x38962d3861f1551 0x2142713c2c110a9) (w 0x2f3c2924e299466 0x38ae1f285ce979f 0x1162716c3a90681 0x1492717c6890c1a)) (q (w 0xf9c2724e3193de 0x28fe51f85a29c67 0x386271ac3cd164d 0x38de713882f13a2) (w 0x21547148e1b1a15 0x389c4178a9110ba 0x38dc388879d0dde 0x1aac5194e1b835e))) (q (q (w 0x389c4178e190e12 0x38a62d38d1c9467 0x38de1d882390b15 0x30aa71cc06703fd) (w 0x274414d4c2b88fe 0x1bba71ec7111c77 0x7ec14f4e3b9c76 0x389c41781ad0362)) (q (w 0x38fe38c8a9083f7 0x12ac32f4e418f4a 0x3916306843a9c87 0x1d22723c0d31511) (w 0x17dc5364e498c6a 0x355a725cc65076a 0x151c7144e4d864a 0x18ac2a48e1c9c53)))) (q (q (q (w 0x20f430e87090f2a 0x6b40d8829b1c36 0x193270ece27105e 0x1204727c62f0fca) (w 0x2164420885d0e1a 0x1a5c34e869103f6 0x11c43ad41fb9c3a 0x273c3f288111796)) (q (w 0x217470c862f0e1a 0x1a7434888591082 0x20e40d681b10d2e 0x20bc70d883d03f6) (w 0xda429341fb9c4e 0x1aac3ca81ff0a12 0x6bc381870913de 0x212414d81b3035a))) (q (q (w 0x2f942a48547108a 0x20bc0d681b103f6 0x6b670d883d1c4e 0x6b60d68a3310a1) (w 0x17ac2f983c90b79 0x6c60218340835f 0x6ce0d583fb09e1 0x185a0fdc4110fa5)) (q (w 0x29cc16b81390c8a 0x6b60d688548be7 0x1c7227cc31b09f1 0xc6c38f471d8636) (w 0xc6e18d87468e3f 0x29ea3a3c3b11bd1 0x1a3471248118822 0x20e630f8cc0905f))))))) (q (q (q (q (q (q (w 0x37ca1c5c61b0715 0x186c6b8483d8742 0x21163108db29083 0x1ed2424c5531b7d) (w 0x171462247b58936 0x21462458c4c8b8b 0x227a42ac63919f9 0x3fc44b48598d1e)) (q (w 0x225e2a98bfe90bb 0x33ea44fc1931461 0xe046594a318c42 0x2f961358cea9467) (w 0x31ca1dfc4cd077d 0x1a2c6694bff8c3e 0x9f4105827e988b 0x100c1c0840084fb))) (q (q (w 0x14ec302853e84ff 0x100e20a8cb08803 0x31d229dc68b10a9 0x15246fe453f872a) (w 0xefe1ec83be90ab 0x109236fc6210dbd 0x1a452a8e0117fa 0xdbc1ba83dd07ae)) (q (w 0xdfa5fec1ad01c2 0x29f2626c47308fe 0x12ac16c4c7389ee 0x31743068dc685b3) (w 0xb9c258865f0cc6 0x304421d4c75820a 0x271462e86630c1a 0x3046258810505ce)))) (q (q (q (w 0x198c658ce3702e9 0x3306141852e9967 0x31441238cc903f9 0x1ad2628cbef03ca) (w 0xaec0158c4f017e 0x2494498829f0a12 0xa0c37786ed13a2 0x7940e284f7000a)) (q (w 0xda42844cc9835a 0x334e0ff8cc10f32 0x79429386fd1992 0x7141418c5109ee) (w 0x31460d68bef0aaa 0x13dc0f28cd30a4d 0x1adc38f87c89993 0xd341a5810d0562))) (q (q (w 0x257422184451232 0x2a3c0d68005125a 0xac6203832b065a 0x101c158870f0849) (w 0x1c3e5b884248563 0xa8a547c68f14a1 0x196c238842713ae 0x2f8c0ce817496e3)) (q (w 0x18ec24f89c499a7 0x1d663ac8bc6938b 0x1e54675cdab0a11 0x1d5c3ae89ef160a) (w 0x33ee27b84071582 0x6c267ec3a90cc5 0x380462641b1874e 0x36ae0d68ac10852))))) (q (q (q (q (w 0x149248bc917053d 0x144c1a14a7594ea 0xd2c29145138086 0x31ba6d9c4f70a47) (w 0xb943314c6f91be 0x129c6374dbf8b02 0x38145ed4dc7892e 0x196c52885af046e)) (q (w 0x237c63f8dc71346 0x1dda5edc639108e 0x13426f4c11b022a 0x111a3b9c6f90ee6) (w 0x330c15d4df38696 0x6640a14dfd978e 0xaea0c6c18b031a 0x109270cc10d0516))) (q (q (w 0x24cc4c4848b159e 0x386e12285a4959f 0x6b435486d101c5 0x1b9e37381ca81c7) (w 0x19e633c86750c2d 0x38761f283e71011 0x256a712c5b30d11 0x15745b74e2794d6)) (q (w 0x363a5b7c61f0a82 0x1a2c5284d8f8506 0x43408780e29c6f 0x394e25586609ca3) (w 0x8fe11f82450b9d 0xa0c674cce90611 0x1ae272bc2f91cab 0x5bc0b88257046a)))) (q (q (q (w 0x44211ac187135a 0x44615c82b7009a 0x95e02a805908a1 0x3435cc11d1a01) (w 0x132c3354e598032 0x13344e04e5b8c6a 0xc2272ec1ad0996 0x39863f28e5f8e5a)) (q (w 0x398e1fb83f10021 0x399640c85870cb5 0x137a733c6110875 0x18aa734c4e3072a) (w 0x2b32735c61d0d2e 0x6b417f4acd835a 0x2dfe0d68b7e85ff 0x1f52612c1ad1849))) (q (q (w 0x6b44e347d5835a 0x21f60d6887c938f 0x22354c1ad0d51 0x6b43564009835a) (w 0x29560d68a548d5b 0x1aba35bc1ad0d6d 0x6b435a46af835a 0x1bf60d686fc8d6b)) (q (w 0x1bea1e1c1ad0785 0x6b410446fb835a 0x22160d688848413 0x270264ec1ad1939) (w 0x6b464449c1835a 0x295e0d68a569913 0x381a3e8c1ad0fa1 0x6b47004e07835a)))))) (q (q (q (q (q (w 0x6b60d68e109c03 0x384645a86971161 0x149a736c6b50df9 0x71450f4e6f869e) (w 0x39ce0e288ba9ce3 0x38da73ace0106fd 0xf944da4e778c32 0x39ee26386709cf3)) (q (w 0x39f630c861b11e5 0x6c00880170f15 0x1adc1bf4e7f91a2 0x2fc02783b51d03) (w 0x246c26e802b0662 0x263c21384250886 0x1fb43f889890ece 0x13e26384070fd6))) (q (q (w 0xc441dac2f31911 0xd1c1b74e838616 0x64c66e4e8587ae 0x3a1e2fe852499bb) (w 0xa7a67ec3a719f9 0x17e42994e89838a 0x8dc0ba4533940a 0x11ac0a14e8b8472)) (q (w 0x95c0964e8d819e 0xd8c2284e8f8236 0x380438f4e919a02 0xbaa749c34b069a) (w 0x38a74ac20b042a 0x13043a54e97817e 0x37c59d4e99898a 0x2cee49989d1091e)))) (q (q (q (w 0x3a6e1d683a309d5 0x2e5a74ec3271d01 0x158432e4e9f83ba 0x131c48c4ea18ab6) (w 0x3a9602c8b269d47 0x80a753c5430a71 0x18c29b4ea9838a 0x131c1584eab8a72)) (q (w 0x79453b42b18c5e 0x4340878e809d5b 0x3ac6317893e9d5f 0x148a759c56d1381) (w 0x2a0c3e24eb58bfa 0x3ae64e88a689d6f 0x141a75dc1c50dde 0xcac67d46f38de6))) (q (q (w 0x3afe75d81fc9d7b 0x80a760c34b06dd 0x7141418ec39c76 0x3b1e30f86809d8b) (w 0x145a764c5650b91 0x8446e2c5191b8a 0x1112765c55f0ab6 0x1740c64ecd821a)) (q (w 0x632767c01300c2 0x636009805f00b6 0x17a2768c05f03dd 0xe2c468869d07f6) (w 0x3b4e2af855b0aba 0x4b407a80e9063d 0x3b4c47d4ed5834a 0x85c108827b04f2))))) (q (q (q (q (w 0x11ec246874a9da7 0x23ea76bc6af01c6 0x84413d8ed30a8e 0x104468a4ed3842e) (w 0x128c2088b9c9db3 0x3b7622082bc9db7 0xc2276fc5931c55 0x38044244ee1932e)) (q (w 0x192c5e581eb0b3a 0x29dc336899f053a 0x24c44ae89d11266 0xa0c18487230e4a) (w 0x3afa424c62f05f2 0x21c275fc1e5038a 0x237c75f8ee38582 0x3b4e76988eb04be))) (q (q (w 0x3b9676982c11d95 0x3b9e1428287138d 0x237a774c32b18e5 0x23ea775c29b038a) (w 0xd2c5c04ee59dca 0xd540878b9e9703 0x18c423c8648973f 0x5e60bc86889ddb)) (q (w 0x27bc624cc49056d 0x13ca778c7191ddf 0x15247694ef38946 0x3b9410b821104f6) (w 0x3b4e08c8450842f 0x37ca10bc21711f5 0x1c6476e4ee5925a 0x24b44f78b809dbb)))) (q (q (q (w 0x3bd61e187b89703 0x270277bc3410a39 0x1e6c5de4ef98b2e 0x157473b4bbd9516) (w 0x23ac1c588d09df7 0x21c41758ead0956 0x8642ae82110582 0x9bc4f442118abe)) (q (w 0x84477ec9310433 0x196c77d890305f2 0x23dc2b088ff1d42 0x156c2ae82170bd6) (w 0x3b2c38288de8423 0x8441608ea190e2 0x157410b85eb11ee 0x3afc46f42118ab6))) (q (q (w 0xb04765887104de 0xe2c475869711ee 0x1574108869911a2 0x27bc29142178abe) (w 0x363c34889028ab7 0x21c475081e511ee 0x15741c588eb0582 0x85c47f82110abe)) (q (w 0x3afe38c8eac9d43 0x3bee17c8eb10fe6 0x240c30d88eb1dc6 0x234434e88f70d26) (w 0x84410b88ff1d42 0x14e40ee8a909dc7 0x3ac22afc55f0aba 0x1c642af88eb05f2)))))))))) (q (q (q (q (q (w 0x256c3ec895d0fca 0x21c434989030c5e 0x1a7447b8ee30582 0x85c47f8ea111a2) (w 0x3b2c46f42118422 0x287a108c2c10422 0x131c26e42178506 0x101c212455f87ca)) (q (w 0x23fe4db852291a3 0x2bfe2828aff06dd 0x10d421c80f90975 0x333666683109d43) (w 0x2702765c281056d 0x1fa2771c5690ace 0x1fa622689471292 0x19244a3cac31581))) (q (q (w 0x2b0e5238b489293 0x1fb42fd879f0a45 0xd2c2c98b491586 0xa0c71e8eac9587) (w 0xb044388eff838a 0x151c2a488eb11be 0x240c34082f111ee 0x158410886290c4e)) (q (w 0x71414d4f018aba 0x23ac2a28eea9e07 0x1c9449889d11d5a 0xa0c775c3090e46) (w 0x3c04160887104de 0x1584481868105e2 0x84431386290aba 0x158617c8cf28abb)))) (q (q (q (w 0xc22481ce6112b5 0x39867588cf393ce 0x38f2780c05d06c5 0x23ac46f8ead038a) (w 0x157417c85470a92 0xb0443882830422 0x23dc1378eea91bf 0x21c417c828311be)) (q (w 0x846108855d0582 0x14722aec32b0851 0xa1414d4871837a 0x23ae14482b691bf) (w 0x23de264859d0cd5 0x327e1958479193d 0xd2c20684cb0885 0x3c164e385269dd7))) (q (q (w 0x3c1e0e082670405 0x1422784c2f10615 0x1392785c1c70666 0x3c361ee832918c2) (w 0x1aba63dc2f518f5 0x1742787c6fb03c6 0x9bc1844f1184de 0x3c56319864a9e27)) (q (w 0xc2278bc3970aed 0x11fc2724f1984d6 0x3c7602586ae9e37 0x3c7e17d82f50df9) (w 0x2b3a790cb8f127d 0x56c7294f23880e 0xa8c0df87d482b7 0x3c9e01b843c9e4b))))) (w 0x2cf2108c21111f5 0x1bc70548fb8206 0x1e53 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,38387453493361538668937248),(4,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(23,130868728892618215167950853),(39,63639366426696328461942222926344003650),(91,515044718053547161499015979150),(96,1270064574820999191),(97,129660319644891343849947155),(99,72845344589573134576918664),(102,117112082899092),(113,19949194611137382822494212),(121,959366236768223379),(132,9076766473647597731975),(136,11438233373679492153362),(152,1139540462862303411),(153,155039394127890),(157,1126020867819806867),(159,140754200436967),(168,76170591758968490734878868),(171,227796987340456418969676578828),(172,210015244730478),(173,76473782525635367730897045),(174,136903627808903),(187,139102516822173),(188,5172633493308538141554523983937672),(198,981889184855023751),(214,51509734987504993403814789031726825476),(215,633902075796053850299794063534),(216,121510263562405),(217,140753663434897),(229,10773348927599370608644),(234,98967590576260),(235,15302369445),(236,125355869642884),(237,125356406513796),(244,170431214927919),(247,11678310534),(248,15436464295),(253,1139534415213011092),(260,1751958533056086060),(264,235),(267,34088417525792),(268,27649777726),(274,15680218877804174147596),(278,633901773306272447823716139170),(282,579422435283102515401671753876),(287,1657386790648406055),(294,515045624710964332880672653447),(299,14429528199),(318,16107577488),(319,131956429430928),(329,102266662445202),(332,139104932864157),(336,128150748948012475185659933),(344,4686035998008136097877),(351,31133049957879183223078934),(355,3449173),(356,15975429841075831193626),(361,981889732597473426),(363,12081062043),(364,77380587593330983592960157),(374,1135011022027194523),(383,2576175538829649066685521377902640),(390,238048428556320),(393,80273342496835),(397,216060880781411),(398,887298196832829572),(399,896305396087570564),(400,950348591616016516),(401,124804368744580),(410,11953940565911115702276),(415,125358554316997),(416,116561924366468),(417,125358017388676),(427,12027736550504854511622),(432,616568497283720817802066059390),(433,126457663250566),(434,126458200121478),(447,15053020595190753755202),(449,923326993851793540),(451,932334193106534532),(453,9187550532977523703905),(454,986377388634980484),(455,119860593524899),(474,222108462866481),(479,1860056472676393039),(481,1842030525603495980),(482,1544795152240623686),(512,1071984270166769830),(513,125358621237395),(526,981902380739747986),(549,1148557009711145135),(550,210015244755038),(552,14430027926),(555,3121521),(561,115465033918161135642271766),(566,170432825540630),(604,1135030266232471708),(607,12987079838376353505309),(636,222108194734179),(638,1153045213557817489),(646,4501446951832146821140),(649,128106796458149),(657,1612349146651181143),(663,238047824592932),(664,118211795779732),(665,562997787881807901),(666,3800484190580992409622),(669,1148557009912176828),(671,1878056575655616589),(685,1860047126156558423),(686,1531279404348096532),(687,12987079847173117673559),(688,572013780746371080),(697,13429734148748914294828),(698,13429788193594314162220),(699,13429788191944442740780),(709,1080994217999302828),(710,1135039063399170220),(711,1720444885033295959),(720,13503521126143398363182),(721,13503584177088541343790),(722,13503584176538181550126),(732,1080995317645164718),(733,1144046262788145326),(734,1144045712428351662),(736,945901042652929931547968520241),(737,170432825565206),(738,37480722203630075017445425),(760,42540468488705584999622958092054184081),(761,628949711360424914528448520347),(768,1909593318791725106),(802,1144052860663316666),(809,8117553784115428565140),(828,9482775003198496850098),(834,140754603065534),(835,1135032458745126981),(852,1751936540138848260),(853,3481897),(854,1769950938648330244),(855,1787965337157812228),(856,563000536660877332),(857,15237560078127449128986),(858,1823994134176776196),(859,1842008532686258180),(860,1040449722295410820),(861,4612068853535994019869),(862,3579082725450534387744),(863,56631157776406),(864,2924855),(865,15385134030717125541914),(866,1445717610041311280),(867,227053312294950),(868,3318029),(869,3318031),(870,3481873),(871,14352044320389790793794),(873,3252501),(875,3350807),(876,3318043),(877,3350811),(878,3416349),(879,77078356138430074407264418),(880,3514653),(882,3350817),(883,14315123789751604518916),(884,3252517),(888,2892073),(889,3984951637362918866980),(891,3547433),(892,14499618272979467206722),(893,1783483730447679532),(894,1819512527466643500),(895,120960709206164),(896,14794766178158820032578),(898,68727060865077),(899,38386973855493776128655380),(902,3547445),(903,3394583760616229994504),(905,3137847),(908,3547447),(909,14942340130748496445506),(910,218259904036963),(911,224307217989731),(912,80273342496875),(918,3547457),(919,3219821),(920,3252549),(921,2990405),(927,8744788127965018103940),(928,1481734860644696132),(929,3800470670435120627720),(931,138554573168781),(932,1878068121400131634),(933,14610298737421724516418),(934,1945622115810689074),(935,1026900988382969956),(936,954843394345042004),(937,1134987379439861884),(940,1535784104560877606),(941,120960709206173),(943,3984951634066867372068),(945,9076843046387410083975),(947,3449175),(949,3449189),(953,311992929976338370547801489474),(955,1143994578694602878),(960,16510542037),(961,1080944183911415920),(963,963850593599782998),(964,1035908187637710950),(965,1008886589873487968),(966,810728206269186100),(968,15385071001765033975876),(969,13577312605486027505673),(970,3481957),(973,2941225),(975,3449191),(976,3481959),(980,657604719426961424),(986,1153060609002791125),(992,3481969),(993,114856402490096809503858780),(996,1860053722890649650),(997,114856402431550014348230781),(998,13135468944696331903012),(999,229254952943669),(1000,6247244621162274576897000062631940),(1001,1139534415078768788),(1002,762603103169222970812622077958),(1003,136354073264332),(1005,29319919505397767626555414),(1006,188570405322774),(1011,3137905),(1012,4686035996358532907030),(1019,77380144857964065217847501),(1021,202317723713616),(1022,9445872513899875238061),(1032,136903627808918),(1036,77380587633869427754893516),(1047,1148557009375518910),(1049,175928370511901),(1051,633901773527709959895014596805),(1052,1148554810352263265),(1054,1153060607123661005),(1056,9224493560170953719986),(1058,1148557009912258735),(1060,38388006922700398977785904),(1063,77380587588826834210037908),(1064,1878069770868924493),(1066,9335174030110769250484),(1068,77078356133923176916361426),(1070,8117526758669507674244),(1073,1657393389933207569),(1080,1062975421309026341),(1086,59152694578462176571797440854736879652),(1088,1035926876180766772),(1090,119998505593084561080893444),(1092,8855473082259450224692),(1094,1144039658134085701),(1095,118208238616712),(1096,9076834030390989144198),(1097,1153054010859290831),(1099,307042076661112988414421516332),(1101,136349240836228),(1103,563017030140674077),(1105,4685896380921659506710),(1111,981901280825409620),(1120,981902380337037398),(1128,1531274456680013892),(1135,169328750534692),(1141,170428463538214),(1147,14093884496543895789647),(1149,1031445275242373253),(1151,1661888742552256599),(1153,4612235519711112577072),(1160,1540287703718486098),(1161,12618036870511105556559),(1162,96218475921558),(1163,30528992813381748808515604),(1164,1720444885033271358),(1165,1540282755446382614),(1166,6383316631413488566420),(1167,114860497212369227316109380),(1168,1720444882952806462),(1169,421971238626495623837598853285389619216388),(1170,3416421),(1171,586853704768434610782174871684),(1172,108313439240333),(1173,140202162667718),(1174,3383639),(1175,2810185),(1176,3383607),(1177,3416445),(1178,563012082338471968),(1179,37783433354953239219109968),(1180,170428463464495),(1181,34088216166422),(1182,131401304367238),(1183,14093884496544566927422),(1184,140754603065555),(1185,9445872506201682968733),(1186,2924853),(1187,1715926989540073554),(1188,37783433354955438108090450),(1189,53332488224785),(1190,138003474981012),(1191,9445872506202152935572),(1192,1153061709319864540),(1193,1144019320726470803),(1194,1531274456680013844),(1195,140202162667670),(1196,17114521810),(1197,1711436586065731685),(1198,3383679),(1199,6936791011218812985484),(1200,140754200363239),(1201,37783433377478385121067088),(1202,1148557009912430812),(1203,8707854093673433104436),(1204,8744711522236567945300),(1205,120960574963893),(1206,2810197),(1207,12950091770787864870978),(1208,1153061709319733436),(1209,2892119),(1210,3137889),(1211,170434436153382),(1212,1544781406935744532),(1213,123705125666952),(1214,87971266215999),(1215,1148557009912512744),(1216,3449141),(1217,2941271),(1218,2548021),(1219,1603336998251692068),(1220,3416405),(1221,2892117),(1222,29319919527919614859722784),(1223,3514721),(1224,2892097),(1225,1445708813008764960),(1226,3579091732649252093984),(1227,2629941),(1228,169878707634208),(1229,572013784035156038),(1230,1153061709319864508),(1231,210015244730462),(1232,87970863448087),(1233,1148557008301686972),(1234,2629943),(1235,76473745654672370307825840),(1236,855770251199168654),(1237,81919253839900),(1238,86321998774414),(1239,139102919516317),(1240,61151627840759840220177419432091844640),(1241,136905774579798),(1242,38387564232372776082063408),(1243,3023207),(1244,136349441753140),(1245,9445872508951536042172),(1246,1153060608666992819),(1247,1144013821154672724),(1248,262470492037476332793191841836),(1249,210015244501051),(1250,1153060607526084765),(1251,262474420603587145679784525828),(1252,175934678630432),(1253,86321730322568),(1254,1139527817807241364),(1255,37783433305389451108974621),(1256,3416373),(1257,9445872508950931939516),(1258,9445872508949925167261),(1259,2793781),(1260,1535756613347213332),(1261,25692699239112873404039188),(1262,3136315825087020564500),(1263,180325276221457),(1264,1535786853340037188),(1265,30528992889958886600376340),(1266,3579060210201847570461),(1267,3137857),(1268,27649359920),(1269,29319845709414273399390228),(1270,3514709),(1271,3383655),(1272,1720444883154198590),(1273,1139531666702352538),(1274,1153060607928959181),(1275,1153060609606516829),(1276,1878047778421514260),(1277,1153045213624926301),(1278,17181712592),(1279,1153045214363123867),(1280,9445872513899069612189),(1281,115465033918152339079282710),(1282,4612235505416387600413),(1283,10134519894),(1284,116558367064148),(1285,34088417542176),(1286,508962286787100692),(1287,945894393560854486646461612094),(1288,1531305793096949842),(1289,117661100007558),(1290,188571613446212),(1291,15348254081408953876528),(1292,8560320698774472663204),(1293,3121463),(1294,135254360367254),(1295,279252317310844960),(1296,15237506057473788264470),(1297,572025878327214118),(1298,136903425425460),(1299,170432825540646),(1300,226505905389597),(1301,14020088513050473963612),(1302,69822344118304),(1303,3121473),(1304,77380661434356521609388238),(1305,623994625845600194305648066696),(1306,508962286787248166),(1307,163281637867552),(1308,120960709206197),(1309,572010482345754653),(1310,169330361147412),(1311,2555860942180513008015369606545454),(1312,2271904730338006202848682145497134),(1313,21103766337815877488550785764095967295),(1314,3137879),(1315,1724930340168548422),(1316,3449161),(1317,2892105),(1318,3579082725450534092808),(1319,3579091732649788833800),(1320,1153061709319946478),(1321,4686022485557972975654),(1322,262468981064678267941168398340),(1323,51509735027119074365772026651791638532),(1324,623994323983129723818510745796),(1325,1544788004811014224),(1326,9335106447525834768546),(1327,3449129),(1328,163282174902280),(1329,194072191909980),(1330,4612235510914415722528),(1331,5111761502069798697521240633606277),(1332,20669964324),(1333,1603349094557589540),(1334,12618144956902162448454),(1335,2793801),(1336,187472101818436),(1337,1108009767241474203),(1338,13209264933140576059430),(1339,170428463489062),(1340,9335106447525364908189),(1341,136903627784342),(1342,1603336999258325045),(1343,38387896215219308503482400),(1344,1144009973602369678),(1345,1932097572764876880),(1346,38386973855493775927328800),(1347,3514711),(1348,120960574455877),(1349,1333121018596032550),(1350,1013430876330582176),(1351,1148557009711120609),(1352,170432825565222),(1353,9335160511064878760114),(1354,12544222866021097578525),(1355,23689936928),(1356,436900847075967008),(1357,1531274456545656883),(1358,1540282755446382662),(1359,1441214007326539793),(1360,279252317310812180),(1361,135254628819094),(1362,4612235510914550038560),(1363,9445818464106941382829),(1364,9445881522749001547966),(1365,11879637126),(1366,1148555905367113890),(1367,176480005865580),(1368,21475098641),(1369,162735304523784),(1370,508960088904744968),(1371,188569599918102),(1372,1711436586065731629),(1373,3514697),(1374,2695465),(1375,360326456318148616),(1376,1531279404817883218),(1377,4686022496006085263447),(1378,14021056788618216644628),(1379,9445818464107210014801),(1380,8301994213702737592477),(1381,1026919676791791668),(1382,7748194942241286634894017040072748),(1383,15385147574503101579341),(1384,1531305793096949828),(1385,1477242806694625288),(1386,3579082725450399875080),(1387,1044961022798503973),(1388,1153061709319946430),(1389,8707908163813707849909),(1390,1148555360443678783),(1391,1603349094557589572),(1392,8633927506343123763357),(1393,176480005750876),(1394,14021056788618216644676),(1395,1878069770264944708),(1396,3023201),(1397,34156139337732942207516704),(1398,34155881083315910609518624),(1399,1477236208819634246),(1400,9482747975546707083364),(1401,1157565308677881968),(1402,1157562001888608368),(1403,1130506872711053460),(1404,1126020867820241053),(1405,1148538865957093533),(1406,34155733486841473364394004),(1407,3984951637365066612804),(1408,1333127618887065638),(1409,196265375989768),(1410,3481929),(1411,1144046262788087982),(1412,1481731012152557588),(1413,66497856775238581375606917),(1414,9224227824150620029085),(1415,9335097462319832473764),(1416,1531332180906229780),(1417,841869352861222924863956205588),(1418,1720444882952634419),(1419,12544222866021097775172),(1420,7600779218981177393286),(1421,3210102802481169088534),(1422,5571308568512540614694),(1423,1873559573903409184),(1424,139654687866932),(1425,1148553160883396798),(1426,2695489),(1427,117661570228358),(1428,170427859386390),(1429,117112081981461),(1430,4612172462718655832146),(1431,8560320698775009263749),(1432,69827377725472),(1433,1333121018595950600),(1434,8117414157133615890579),(1435,117661570228391),(1436,208915598639155),(1437,1878069769794920477),(1438,1031445275242299525),(1439,7748434238013413949587),(1440,140204243271867),(1441,7674638264415596716168),(1442,169333045501972),(1443,1927609366165757972),(1444,14093884496544566927454),(1445,594278926303732229409510375560),(1446,1445708812874547232),(1447,3579082725449997352992),(1448,12544348966810663952413),(1449,936835043887792261),(1450,38386973832974677473402909),(1451,1855538577518755910),(1452,162738928484360),(1453,7674566190327676371077),(1454,7674732831760427630725),(1455,23689822240),(1456,1121528813937500375),(1457,1400681613297623078),(1458,138549270642716),(1459,436899746758918176),(1460,594278926303732231058777817224),(1461,1121523316177813670),(1462,66497856833787026402869393),(1463,631419243840446821342454792354),(1464,5192923331761277002917761473871892),(1465,140202431144134),(1466,102767107193236858792738836),(1467,31133455808773400576704534),(1468,633901470742767156836615946396),(1469,62129655283729),(1470,66497856833789775383339156),(1471,314470321470415540720478142508),(1472,1860043277261791270),(1473,188570942341128),(1474,7047444454062500708488),(1475,34156213174254881468710950),(1476,1855545176266244144),(1477,3800443658184345960468),(1478,1607847196761096240),(1479,1612356293946564678),(1480,1153054010859184288),(1481,9445746390018416705693),(1482,1153045214363123869),(1483,9076870067985174544455),(1484,9076838540034976899143),(1485,9076838540031285583911),(1486,120960574963845),(1487,13209409044479287279623),(1488,12819161239),(1489,9445872513900143747260),(1490,8855473099851636269140),(1491,1035945576267300947),(1492,1080981565830127687),(1493,117112082825397),(1494,37783433377477284535599152),(1495,9445881518900173889726),(1496,118211795779765),(1497,38388006967749041380261936),(1498,1144046256412147761),(1499,3800421137435886665750),(1500,1711436586065502237),(1501,4685968442362444513312),(1502,4058747622506614882342),(1503,3136315826187538694152),(1504,16107307057),(1505,1477242806694608904),(1506,66497856797758229383905413),(1507,1612345298226176038),(1508,131953275027621),(1509,208915733127260),(1510,1080989264558981169),(1511,38387453520385336395939878),(1512,9076870068535266418886),(1513,9076838540037124833391),(1514,959382179284066437),(1515,140752589160541),(1516,1720444885033402430),(1517,633902378470275652670059192420),(1518,1153061709118619711),(1519,1130533264211607716),(1520,77380661402828021924462754),(1521,15302172813),(1522,563012082002665504),(1523,1080994217999302821),(1524,1612358493171146853),(1525,123314603042287727034376258),(1526,42041703709569996652487866799097020561),(1527,196819964190821),(1528,9408965480865357799581),(1529,21475762208),(1530,202317723689008),(1531,4612235510914549547037),(1532,968371786755506323),(1533,118209647976595),(1534,56498842713681530262198909688802091029),(1535,77078319285482021289984190),(1536,4685909893919564873760),(1537,170428463235091),(1538,1531277205727518788),(1539,12987079838376621506589),(1540,1153061709319692478),(1541,1153060607593251003),(1542,855771900198133895),(1543,887303695062114436),(1544,9445872501803636400285),(1545,196819494387782),(1546,196819494412358),(1547,1139527817807437981),(1548,9445872513899875115196),(1549,8560320698773868544132),(1550,13208440776058035019846),(1551,911213333594110433090502787080),(1552,22079209504),(1553,170432557203494),(1554,34897276695312468453238693811207806528288683573292),(1555,170430141186055),(1556,1144034165945630846),(1557,12987016787981436035104),(1558,62871706577752443080212613),(1559,1589840493758890006),(1560,8560320690527531335812),(1561,25503432811),(1562,564567156693471044646867304605),(1563,208915598762076),(1564,208915598639163),(1565,1148555359906619582),(1566,136353871487108),(1567,21476401200),(1568,14315231909132372639788),(1569,307042983687519092713074475052),(1570,1032519071120181582840877195332),(1571,1148557009711145198),(1572,13209264929290070769702),(1573,1396143375564267558),(1574,123314344747336099095494722),(1575,1612345298024325127),(1576,13208332683066888069164),(1577,108211847827261846859669536),(1578,170437120507942),(1579,77380661380308928101482672),(1580,1603340847884836932),(1581,119687567288490562035482690),(1582,77380587498732848476881044),(1583,210015244607582),(1584,13134536697925876686916),(1585,881490688558824548731148017732),(1586,115465402853049207104331808),(1587,14021128846213328445508),(1588,1477234009393643528),(1589,108312969494662),(1590,1333086381831946245),(1591,1026940575633997924),(1592,14020966716625668907040),(1593,1603338098971279413),(1594,9445872502353392214173),(1595,14429634631),(1596,14610325770565971460142),(1597,210015244632123),(1598,140754200355045),(1599,9445881522749001572559),(1600,1153045214430232657),(1601,8892262985418631422092),(1602,1148557009375428796),(1603,15053047628335000698926),(1604,222108462825521),(1605,1148557009375109293),(1606,3579091732649654616072),(1607,572024229194088480),(1608,176474837794824),(1609,279249567726436360),(1610,216198623187435528),(1611,1148553160883462334),(1612,139104932864213),(1613,29058646048),(1614,63473212927221098099327446318045315116),(1615,1531292599561445461),(1616,1139547059999326365),(1617,1139540462862303419),(1618,136353871872132),(1619,1932097572630560800),(1620,1148557009375502556),(1621,463926291520061448),(1622,9150670559477277343948),(1623,1026937827122905220),(1624,594282856124500891624589729940),(1625,5192923328738667914020240177209492),(1626,9445872508951535780027),(1627,5192923331761462141452026243301538),(1628,107606942186586264648056868),(1629,4686035998008270356512),(1630,8634103167071704154309),(1631,70730573144655249125523604),(1632,29058572324),(1633,2941239),(1634,122408425186410819356295234),(1635,572008833883791398),(1636,13209201878897367883812),(1637,1535794549719973938),(1638,436900847075852320),(1639,463926291654377480),(1640,1148557009912430780),(1641,68917073743762315445248148),(1642,13577366650332836921392),(1643,9408965512752537329854),(1644,1080987069898653895),(1645,12987070831177568526368),(1646,1585335794821480477),(1647,74357498235999620187865238),(1648,9445881518900173586555),(1649,126035128889805808591347780),(1650,1878060425020194884),(1651,1080983771162443888),(1652,34088216297494),(1653,886472674627806017471321399364),(1654,9076843046387410583686),(1655,5192923331458787924176897119510676),(1656,194067023839240),(1657,25703202864),(1658,1589821251701587988),(1659,29319919527918515347783700),(1660,77380661420849021933371598),(1661,3800484193329906098244),(1662,1153060606586691772),(1663,1144052860663341242),(1664,1040449722295435396),(1665,8412665660499171639437),(1666,66498484090639526938181777),(1667,9445881522748665798861),(1668,9445881521099734130863),(1669,140204444623080),(1670,12987985061900917964832),(1671,1603350193599430733),(1672,139102651064477),(1673,130307430326404),(1674,1139534415078768836),(1675,1607835650211070020),(1676,1396172512689307655),(1677,7674638256168252850309),(1678,9408961004756541432034),(1679,131407076188294),(1680,131407277514886),(1681,9335178533710866424028),(1682,1139534415078654100),(1683,9445872513900143747292),(1684,5192923331761425261500518847054021),(1685,1914091971422060592),(1686,15827720793143261036564),(1687,77380661420849021463355526),(1688,16510542034),(1689,8892375604549394137252),(1690,29319919527919614859411478),(1691,119687567256963715040862274),(1692,4169450602750602903569),(1693,135254359851155),(1694,136903627292819),(1695,14093884491596093440062),(1696,1661881594988331040),(1697,34156213124709237045723168),(1698,62870636653085369849487496),(1699,9335178527112722612397),(1700,990912328840544404),(1701,1661888742552027174),(1702,1860047126156328998),(1703,8892375604550803300525),(1704,1062977070912282788),(1705,114861161295153132080775206),(1706,37782732329137192617812006),(1707,1121526065091354820),(1708,6161933176283358888070),(1709,1121527164602982497),(1710,140204713124030),(1711,3800484189481279455252),(1712,9445872506202488479932),(1713,1616862093402554430),(1714,32644723813297375276466196),(1715,1860034480363323414),(1716,57128128270896396512624776),(1717,1603340847884836900),(1718,29319919527921814218211350),(1719,4612122917624860639254),(1720,9224480049372071608498),(1721,20669964308),(1722,238057085599776),(1723,1139543212782297220),(1724,1585320401457348637),(1725,1878051627853299780),(1726,21476401329),(1727,1612420065151172678),(1728,1544804497686716438),(1729,17181712477),(1730,187470289715220),(1731,17181712604),(1732,98967120617604),(1733,631422266450067196952605597841),(1734,77380661420850671200813262),(1735,572025878662783014),(1736,1153061708514181295),(1737,1076464776291549334),(1738,9445881488109619904662),(1739,15237582615368918777926),(1740,16846086279),(1741,9187523510829668032647),(1742,1013427027905642644),(1743,1153061709118578919),(1744,1139528917520588948),(1745,17114521813),(1746,72844237712862870622011528),(1747,140204444549345),(1748,9408911461862038323398),(1749,462801633332184016474644802299873380966406),(1750,1153061708514320574),(1751,77380144857966262831538351),(1752,135254628819079),(1753,1612349146651205719),(1754,140203907621072),(1755,9445746389467654258838),(1756,1387155418031472669),(1757,1040449725517054102),(1758,238052790648870),(1759,9445872508950931742893),(1760,77078097838972647616594086),(1761,9408924972660920205478),(1762,8707908163813707776172),(1763,9335079445721964462180),(1764,9335178530960543547549),(1765,175926021455889),(1766,238047824592916),(1767,14430101639),(1768,140752589652125),(1769,9335137996365948010660),(1770,197370860421158),(1771,8117414157133615906949),(1772,8707908163813707849908),(1773,197370861019174),(1774,1878068121400131637),(1775,1085491220020043936),(1776,226502952501284),(1777,140752589652176),(1778,120960574455955),(1779,87970997665813),(1780,1144032512986611838),(1781,3136315825087020679188),(1782,1153061706366836926),(1783,941340293386649748),(1784,1153060608667254995),(1785,1540287703248683030),(1786,15101296848),(1787,123709018448029),(1788,202317723713553),(1789,1135039063399170237),(1790,3800484190578643615766),(1791,626468995135826796303411855517),(1792,15089819494550180372486),(1793,1878069770600489028),(1794,633901773896631326170330546338),(1795,4237560836368527143661732561939059442133909510),(1796,8855432568010047725680),(1797,86321596006535),(1798,65893504545895159423975566),(1799,8449626711987856973988),(1800,9482747966750479745108),(1801,15385147558008279416877),(1802,131957436235919),(1803,1603336999258464292),(1804,170430141087763),(1805,13503584176538181550119),(1806,131951059804241),(1807,1139534415213011125),(1808,188574767398950),(1809,1153061709319692351),(1810,9408965512754147868847),(1811,114861087508182335874703396),(1812,1148554810352263394),(1813,1657386792662081584),(1814,130306356584580),(1815,77078097870491797090189462),(1816,1860047126156558374),(1817,1585320401322639377),(1818,131406002446470),(1819,1148557009912512750),(1820,162736915136548),(1821,163281033904164),(1822,170977615298596),(1823,238052790673446),(1824,197370860445734),(1825,9445872513899069669533),(1826,1130524467044843668),(1827,120960573808661),(1828,15385156568508619440178),(1829,7748752081750438496603893685411872),(1830,1121526065091354693),(1831,237503035449436),(1832,26296571781038489540403204),(1833,9335178530961348853917),(1834,34088417624086),(1835,69822545526806),(1836,15503909011),(1837,1720444884026613847),(1838,2576128491667288936085707345477676),(1839,29058646064),(1840,4686036006804967112752),(1841,8634089656273022886021),(1842,77380587633869427217891501),(1843,1022438075987951764),(1844,1585320401457225760),(1845,1139547611097530583),(1846,262463237744553761983627837444),(1847,1612345298024448007),(1848,454897650782060576),(1849,1026938368556441637),(1850,2150158272886700134584118252052486),(1851,140204713124078),(1852,38387564232374426289029168),(1853,14093884489946423287870),(1854,136905774579814),(1855,1008926177124515936),(1856,262470492037476332790507159556),(1857,222122824515616),(1858,1477234009930588228),(1859,1612349146650796070),(1860,1387164214124494868),(1861,8744747577974843482260),(1862,116010960257179),(1863,118208238616711),(1864,7933027782288854794372),(1865,247617931981227830882779701269),(1866,103915929854108),(1867,19949194611138482535448580),(1868,119687567288493311217205314),(1869,130307229065376),(1870,2150158272886700103058918511525892),(1871,9076870067985173766183),(1872,76170591758968490735272132),(1873,14093884498192760496190),(1874,117661570228361),(1875,74357830308926942525276326),(1876,1333121018596032520),(1877,9076870068535266394247),(1878,170431215026229),(1879,262470492369526738817313333252),(1880,14093884498193834369086),(1881,20771479616327491572077834781940203566),(1882,1612349146651090995),(1883,1661881595122647120),(1884,27984830500),(1885,19932160053),(1886,463926293131092053),(1887,238051180134453),(1888,1477237308465479748),(1889,238718271262851080),(1890,55528894365704),(1891,9445881521099197178046),(1892,13577366650333441073200),(1893,170436315299878),(1894,1540282755446358035),(1895,981894132925939847),(1896,11678310551),(1897,1761478),(1898,60150036978055297937506438),(1899,17614157418716658088526419101206233092),(1900,1139534415213011140),(1901,1139534415213011077),(1902,15975308257630592942118),(1903,13577375657532226019376),(1904,20737146928),(1905,2292182188181463838263381710028846),(1906,1860043276791988246),(1907,262474420603564631530274086916),(1908,1603338098971418677),(1909,1540300898462031959),(1910,1711436585126027349),(1911,15238406777398121447462),(1912,15976740411108122673190),(1913,9445872500154369179808),(1914,1652879341253935148),(1915,71335072983978957992132740),(1916,18777597050402363529304283675741339692),(1917,572025879736934453),(1918,20871782462),(1919,56631627333685),(1920,126457663250575),(1921,169331569106994),(1922,59485103001838241747720639183715450884),(1923,162734499274760),(1924,21476401184),(1925,1603336999258464261),(1926,107607384908447333017559072),(1927,262463237744553761985037221892),(1928,202317723697232),(1929,21475762238),(1930,208915598770235),(1931,13429788191944442781740),(1932,175929444253741),(1933,12986944723789992796192),(1934,14647034586384019038212),(1935,1819524075560099884),(1936,945894393560868001294238400574),(1937,15385147574503235821645),(1938,93091199117336788429078534),(1939,990909025943101573),(1940,86321596080263)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749243,get4 s2749243 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749243 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1492795c1dd0579 0x64c2724f2d8bea 0x3cc60f28b809e5f 0x3cce24283dd09c9) (w 0x29da79ac10f0d5d 0x2e7a79bc30903e6 0x2436a4b9f83d6 0x71466040098222)) (q (w 0x2b0419589868dab 0x372e0ca8dca930f 0x26246dc85ff1529 0x3843574f398e1a) (w 0x3cf60e086fc9e77 0xedc2e74f3f8e36 0x43c35b4f418782 0x3d163478ad89e87))) (q (q (w 0x31861988c610849 0x1c06380876f0925 0x15721bec37d0925 0x1440ff4493880e) (w 0xb6634d82d880a3 0xdfa3b7c5c711e9 0x15643254f47864e 0x7141514f498aa6)) (q (w 0x3d361988b169e97 0x187c2d983031551 0xcb41a38e809e9f 0x11ec2468e809ea3) (w 0x8c6364f5381ba 0x8c014820298db 0x3d5e0df82a29eab 0xdfa7acc3690401)))) (q (q (q (w 0x19c433783bd0c6a 0x3a4c31a87c89eb7 0x101c19583271ea2 0x166c3384f5d81b2) (w 0xa0c0df89229ebf 0x3d8604a80649247 0x150c2d384fb1b51 0x122c23c874a9b53)) (q (w 0x232c25588209ec7 0xdee1bd837c9ecb 0x19421becf470849 0xb143e44f478732) (w 0xad418442c5856e 0x21dc65488729ecf 0x3d427b4c87910d6 0x1427a8c327069a))) (q (q (w 0x1240ff40518096 0x1460288447009a 0xc24185826d032d 0x36227b5c1bf1e3e) (w 0x3dac0284d898076 0xdfc38d86e51c02 0x30e08680c28dcb 0x79475686690a51)) (q (w 0x13ec2d38ea69ed7 0x1a41ba4ea78c3e 0x7942944f6d869a 0x3d4e06b8f529edf) (w 0x300a7b8c5430a2d 0x161c0ea4c03821a 0xede1db836e9ee7 0x3dc27bac14d0615))))) (q (q (q (q (w 0x84410d4f7189f6 0x299e1088a668437 0x2b8253cc21114f1 0x84452c4ae18422) (w 0x29761088a5c94b3 0x425f0c21117c1 0x84411640118422 0x5e1088016845b)) (q (w 0x1b7a00dc2110035 0x84465b46df8422 0x32fe1088cbe996f 0x17c265ec2111979) (w 0x84470245f18422 0x362e1088d8a9c0b 0x398a6ffc2111bfd 0x84411a4e638422))) (q (q (w 0x8d614487c88423 0x72a162c2890589 0x3dde0fe81cb8446 0x8d27bcc1130ea5) (w 0x147a842358c66 0x3df6008878c9ef7 0x2b027bfc2f70df9 0x3a2c2c54f819312)) (q (w 0x5d464286610762 0x1d4a7c1c63905ce 0x1ad479e4f858036 0x6c00b87889e7b) (w 0x6647c14f878022 0x182c33f4f8981ee 0xede1dd83b69f17 0x3df24b6c96d1be5)))) (q (q (q (w 0x2f827bec01b002e 0xc0c6c84f8d9a12 0x86a7c7ca5d1b23 0x38340c54f918606) (w 0x1127c9c117013a 0x17e414d4f9580fa 0x4400b8f849f2f 0x3e5e7cb864c9f0b)) (q (w 0x3e66087834d088d 0xc043428e150315 0x3e6e5f0821b0c3e 0x19726cac3031b29) (w 0x365452e8f9b0b0e 0x3e7634786390342 0x2e8a7cfc3030d09 0xc0c7124fa19f1e))) (q (q (w 0xc0c53c4e258c3e 0x3e962c886849f47 0x207a7cdcd951f35 0x1fd27d3c1990342) (w 0x25c27d4c199033e 0x3e3c6424fab94f2 0x15942854f8f8d1a 0x3eae3478faa9f5b)) (q (w 0x20c7d7c1370435 0x3ec653c817502e2 0x26a2538ca710851 0x5c00e49a9812e) (w 0x8427d9c0110036 0x72414d4211826a 0x37e62c88df89f6b 0x1a3c2558d951f55)))))) (q (q (q (q (q (w 0x386c17b8a769f57 0x120c4164fb78b4a 0x3eee2cb85ce9f73 0xdf67a986b706f9) (w 0xdf2108c1130421 0x3a721bec0dd01ae 0x3ef618a8e9d865a 0x641084fbf8852)) (q (w 0x392638f8e488423 0x24944c484f718c1 0x3f0e2cd85c89f83 0x39227e2cb7f0ce1) (w 0xcb41958e9d0d6e 0x37cc4c18bc69c93 0x3f2658385389f8f 0x1124c1c9831be5))) (q (q (w 0x173a7e5c51f0e8e 0x120c67a4ae995d2 0x21f267ac407097e 0x1a64721487d8bea) (w 0x21ac3ac8b749c87 0x2c7e4c48b1e9f9b 0x3f3e08981171135 0x1f5a7e8c5ab0a71)) (q (w 0xfdc3eb4fd38932 0x2ab45f84fd587e2 0x6547194bf18436 0x196c1d184ee9c67) (w 0x3f5e31c868f1032 0x101c560830d0ec1 0xc3617c82730322 0x3ac07d8f931135)))) (q (q (q (w 0x2c7e58f8ac09fb3 0x26244928c611eb5 0x3743bd85f50d6e 0x131c0278a850cde) (w 0xbe467a84bf1802 0x13e0c98483080e 0x12fe2638d811235 0x25b6203896d1581)) (q (w 0x2e3a542c4cb06f9 0x161c10d4b8f8b26 0x3d6e125818a98c3 0x19327edc10d1d39) (w 0x2b7c5154947928e 0xac624082b095bf 0x2b7a5f8cae117e1 0x1d744f687950fc6))) (q (q (w 0x1ada7eecac10aca 0x2e7e489837f173e 0x2c7a7efc0291ca1 0x44c3a74fe18326) (w 0x14641d4858c9fc7 0x1abc74c4fe58a36 0x3f862418fe09fcf 0x206432d83a31bc5)) (q (w 0xdbc2608fda9fd3 0xd2c48889131be6 0x1f1a7f5c4071f32 0x8c76b4fed8e5a) (w 0x2a741ba8ac1076e 0x1e5c4968abb13da 0x1424086810f0f1e 0x13dc1a58d5f0a6a))))) (q (q (q (q (w 0x334229ac32b080e 0x14222c5c53b0b16 0x262c5604d179a2e 0x262e4c5855e9daf) (w 0x25cc5364fef9582 0x164456349738abe 0x2b1e1a58db306de 0x146c28c80411c59)) (q (w 0xd540f582be9c5b 0x13c0878d349fe3 0x101c24180d70326 0x27bc5cf4ff3898e) (w 0x15ac7594b9f925a 0x3fd6089878c9d67 0x3fde24c84a90035 0xc3a4f0c9e10849))) (q (q (w 0x6543fc4ff99fda 0xefc39d8e849ff7 0x318e63184249ffb 0x17227eec32b1fb9) (w 0x23ba1dcc5d10772 0x16dc3444fff8802 0x3e641a68b82a003 0x400e1a08a589707)) (q (w 0x283a802c4ab1ba1 0x1da454387a10fe2 0xd44266859d0886 0x2b1c2b189e0941f) (w 0x1d5c4f7832b09ee 0x101c560875d160a 0x401e6cf88ee958f 0x40262d8861f151d)))) (q (q (q (w 0x25b4805c7d711de 0x3f5c2388497094e 0x3f4a4b6c8e30342 0xcac4f04fd38952) (w 0x403e1288fd0a01b 0x1c643d08eb50571 0x3ad66f9876d0ed2 0x3e32808c44b14f1)) (q (w 0x129c7be4f8d9062 0xa5c2845013892e 0x262449287490852 0x11345228a9c852f) (w 0x3f0a3a4c4cd068e 0xd4c2214a4584ca 0x29143e88e5d1382 0x3de21a9c29d050a))) (q (q (w 0x16442004a45822e 0x30761a58c1c9cbb 0x3de60c58e150d11 0x1dda4c0c9810f7d) (w 0x34e27e1c1170226 0xcac6b24d39832a 0x405606f8cf49acb 0x2a544ebc9d71b71)) (q (w 0x25e448850178506 0x29c24bcc4070656 0x101c19583e50696 0x40660ee82ba94e3) (w 0x406e74e8c4d0849 0x3faa80ecdcd0ed9 0x1d5c3ae892d160a 0x122c23c89c09fd7))))))) (q (q (q (q (q (q (w 0xf9452d8910a03f 0x24442fa83c494b7 0x131c1e2cac30696 0x275c5a850218b26) (w 0x1f5a811c28313af 0xfd4279502587de 0x40a609c816ea04f 0x3632815c4811fb9)) (q (w 0xd1472e502d8792 0x2c265848bc29cbb 0x2b0a817c2831bd5 0x40bc74e84cb0c6a) (w 0x283c75a810f021a 0x3ad617c84070b26 0x27024f4c93113d1 0x395417982f71e9a))) (q (q (w 0xa0c4e889891f6a 0x2a7e0ca8a9e9cab 0x1c027a6c6c50611 0x3ed62148427064e) (w 0x4076141901d1235 0x1c443de8fb70b8d 0xcc44f0879109ee 0x31345f5837f0ace)) (q (w 0x264c54f47b98f72 0x1f5a4f0c3eb032a 0x2c6a817c497094e 0x39b20f5c1eb06aa) (w 0x1502736c2f305ee 0x38046265031964e 0x40d630f8ad8a067 0x13b27bfc2f31efd)))) (q (q (q (w 0x161c4ce50378956 0x40ee5838d5aa073 0x1adc7428c4d09b9 0x26240128b050ef6) (w 0x10a44ee8b090eba 0x4074086810f080e 0xf7c38049dd87ca 0x1cec1b78701884a)) (q (w 0x164c1e24b098eae 0xcac35b871e878b 0x14366f5850d065a 0x249414b862d18c5) (w 0x29e432f42979312 0x40f606f882ca03b 0x1e746d985911c6d 0x101c27b832b052e))) (q (q (w 0xcac14b4db38c32 0x6f4589429789ee 0x40fe00583409627 0x248a820c9ef1991) (w 0x2adc22249238386 0x7ae08781ea956f 0x24b44f78f6b0885 0xcac4ed4f6b9262)) (q (w 0x3d445365043838a 0x14343818635125a 0x1436203829d1bd6 0x36124ecc9d9084d) (w 0x1bc41014deb8506 0x78c1a68b1a8de3 0x7741a28b1aa08b 0x3ab2823c5390a6e))))) (q (q (q (q (w 0xf44540504985f2 0x9646c9504b8b6a 0x1372826c5bb1b27 0xf9c4ef4ed79dae) (w 0x101c4c58426a09f 0x151c2a488da9317 0x1e3c37b9040a0a3 0x13dc0e285070f32)) (q (w 0x414e0368ad2a083 0x3fba162c9310589 0x1e846754fef880e 0x1d943b48925160a) (w 0x21ac5658a6d09ee 0x33ae1a5840710d2 0x21b4434902110e5 0x21ac5658cfaa0ab))) (q (q (w 0x4136825904ca0af 0x38aa82cce3519d9 0x17f44f1505b8f82 0x7745b55043a086) (w 0x1aac22181ff068a 0x41763818709125a 0x417e0e2832b2085 0xc0c52e903917c1)) (q (w 0x2f8c57b503995b2 0x1954726842495ef 0x24bc54e4e4d88e2 0x26c10d506186ea) (w 0x43c0f18ab6a0c7 0x41962418828956f 0x146a833c59b1381 0x14f27b9c5171ee6)))) (q (q (q (w 0x1e84664506980be 0x41ae0e287150d56 0x16ac2d4838f0435 0x182c31d863d0716) (w 0x30a2836c57f0b02 0x86a837c5a70b52 0xc0410d50718b02 0x20bc7a7858120e7)) (q (w 0x41b432f507599a2 0x17aa83bc4710cc6 0x2d0a83cc5810452 0xd146cb4b4384ea) (w 0x4e404687d69b2f 0x3bfa83dc17102ea 0x390c411507d85f2 0x26147564e43919a))) (q (q (w 0x261614182f91b72 0x1c242b187951ad5 0x2dc60e282a316e2 0x1c2413386ab03f9) (w 0x3840f5829b14ae 0x2dc414181e520d6 0x18ac68586031202 0x7140028697080e)) (q (w 0x41fe4f38b1496e3 0x420617c8a2d0616 0x180c3028dd91745 0x420e2a486970af2) (w 0x7a470c82f30359 0x6fc0e187191d5a 0x101c21389d90ec2 0x7524ecc1e50506)))))) (q (q (q (q (q (w 0x89c28c50858016 0xa1478250879b8a 0x3c1614e85fd050e 0x1e5c39e89ed17f9) (w 0x223477482970696 0x101c47388f31202 0x3af44104297800a 0x7143af50899046)) (q (w 0x11c44ec88da8ebf 0x342453c865f20ea 0x18e430c90171042 0x417c46e884711ce) (w 0x34260028697080e 0x1a5c423907511cd 0x41b44fb875ea0eb 0xe2a4fbc6970ac6))) (q (q (w 0x182c31d89d520de 0x27dc4ce865d105a 0x37c34b840720ea 0x11c44b849d59a12) (w 0x25c6203875f052e 0x2b644fbc3011f21 0x25c442388e70c32 0x342434b85630b02)) (q (w 0x25c44ce829692e3 0x342434b89d5052f 0x142c660879892e3 0x33060e2832b13ab) (w 0x211c47390111041 0x345c2fe829a9f23 0x1adc3b08c4d0e1a 0x1cf47428f6d1b56)))) (q (q (q (w 0xcac66087cf0aa6 0x3840028407038a 0x18647c84cc181b2 0x342406f8cc111ce) (w 0x25c42a382969f23 0xa5e34b8d091f22 0x417a4b8c95d133d 0x266a660c4071982)) (q (w 0x2c145fe4d098696 0x29b43b287691312 0x38042118c4d068e 0x12fc0868d090a1a) (w 0x101c2638283156e 0x236c82889608a1b 0x1a5c14b8cc11a12 0x33442c08f8c852f))) (q (q (w 0x2ff634b86390c32 0x289c2c881dd0801 0x29b458a8671068a 0x1d5c38c892d12ba) (w 0x3e3617c84c70ec2 0x151c7c690771581 0x2ff443c8ceb10da 0x21ac2698697080e)) (q (w 0x158c1a28afe97fb 0x269c2f58dc307aa 0xb2c10d824b04a2 0x169c41784f520f2) (w 0x269e34b85471c52 0x120c7e68fdf1f8d 0x21b482b81e50a6a 0x21ac4378005080e))))) (q (q (q (q (w 0x7745818c6295ff 0xe2c200860b09ea 0x29e483085ab068a 0x394440a8023038e) (w 0x43c0868b75009e 0x21e426384bf1f1a 0x2ff457f8547134e 0x20c4437886b1596)) (q (w 0x1a5c2038005052e 0x1b41ca83ec809f 0x33ec1ba836f06f6 0x8f453c42978696) (w 0x158c238875e86f7 0xe5631c8cd10cbe 0x23641f6d0051059 0x1a5c4b0475f8d2e))) (q (q (w 0x3bfc4668aff8a8e 0x1a5c1ca875f05f2 0x1d7e203905f01be 0x197c7218471158d) (w 0x1a5c4b0862b0c06 0x2b1e203905f01be 0x2c0e23884ab2111 0x17845fecfa709e5)) (q (w 0x2b1c2a38b030cc6 0x417c06f86970ebe 0x269c466475f880e 0x1a5c42188d91b66) (w 0x2dc447949a78656 0x2b1e34b8d0b12c2 0x2dc60e28cc911e5 0x13cc554818f1e11)))) (q (q (q (w 0x186432d85e10ba6 0x151c5818b710c72 0x37c34b89a7158e 0x1f3c3ce86ef0e4a) (w 0x417c027832b0ebe 0x13d47e845d3880e 0x1e5430d854714fa 0x33240ee8709119a)) (q (w 0xa0c5488a790536 0x1c440e28843103e 0x17863e7879d0dde 0x180c32d856313a9) (w 0x7144b0862b1606 0x101c82f832b01be 0xa5c6e88822934f 0x17844d385471606))) (q (q (w 0x38043aa87710ba6 0x1d7c3e7873d1eda 0x101c82f832b01be 0x1434b85bf0c8e) (w 0x18645ed4297809e 0x3d9427645d38d2e 0xd2c7b587031b72 0x1a5c20390510bc3)) (q (w 0x232c2e988e70506 0x25842f088da8eab 0x174c47381a10eaa 0x101c14b88cb0506) (w 0x1412027c04f0d2e 0x123449286a91882 0x39443ce810f021a 0x71c7e68bc71f8e)))))))) (q (q (q (q (q (q (q (w 0x14d427b81e50382 0x2b2c09f886d20ae 0x13c437886110d6 0x1a5c2df8647080e) (w 0xa5e3868d72809f 0x152429ad0830c55 0x13c2027c697009e 0x36aa2e9c1a107aa)) (q (w 0x2aec4f68e851eda 0x1f322f0c32b080e 0x1784385832b0f2e 0x13e02782c28bc3) (w 0x3d5c23f84731939 0x23da3aac4c70e0e 0x1d563aa829d0bf2 0x29e23afc5431aa1))) (q (q (w 0x24b402847719e9e 0x13ca3cbce010dee 0x2e346b547cd833a 0x1c947b3891a934f) (w 0x28d438189d1125a 0xa0c0e2826f0536 0x39543778b0093ab 0x1ee4700810f03c6)) (q (w 0x101c4ea84c50982 0x1423dcc26f000a 0x2752028c6ef0eca 0x1c941844ac7898e) (w 0xdfc1988b038f9e 0x170a5b8c0051c02 0x2dc408781e316c6 0x31825b1c26f05f2)))) (q (q (q (w 0x12cc32d4b718c7a 0x248c14d4b8d8b0a 0x2f6e8268d5a9247 0x1fec2e48397112d) (w 0x31864d28eac9883 0x318e01b80350a35 0x2f3c3f985fd1b79 0x10a41968f04979f)) (q (w 0x26243d08f5719d7 0x1db43b287690e1a 0x31f4476834b1222 0x417c47088f5112a) (w 0xa5c3e34cfb880e 0x11c4541870a852f 0x17442b1865b1ae6 0x417c4738639052e))) (q (q (w 0x2a0e1f2826f080e 0x3dcc6a8c00b20b1 0x1ef44c48429064a 0x13ec6ad85910ff6) (w 0x10fc30d8a830a8a 0x3d5a541c3e5080e 0x11cc3b688970e1a 0x296c488859508fe)) (q (w 0x14203905f0c8e 0x33447d18aa89ad7 0x39f447988231096 0x173c2b185911ad6) (w 0x279454182970ba2 0xa5e67d83e504de 0x2a0e63e8cc111c1 0x1c6456c82f11d59))))) (q (q (q (q (w 0x2a0c47689110eda 0x2a0e20389090c32 0x1ee647389010f71 0x3a1426e8bf52065) (w 0x1cf43bd87bd1eda 0xf94002832b0f9e 0x1dc46594cc184de 0x138c26e818f08e2)) (q (w 0x30fc5544cfb908e 0x1cb43e085cf0b22 0x33ec3c2877f1b57 0x34c3dc8cc11042) (w 0x186c13783e501be 0x31342ac8ddc9983 0x3a141b78e011d26 0x263c26e84231eda))) (q (q (w 0x1ef43df87c51492 0x13fc6ad85910ff6 0xf9400284071982 0x24442118a148ab3) (w 0xf942038a5b0696 0x11c475b85d0942b 0x18e4668865f0ac6 0x29e41818d5c9983)) (q (w 0x23cc411884b1982 0xf941378559142a 0xa5e14b80df1506 0xe54668858711c1) (w 0x405c5f0882705d2 0x242430c8d5d0606 0x239a2acc40710a6 0x135c4aa4a8398fa)))) (q (q (q (w 0x1ef43968989061e 0x164417887fb0f8e 0x2a0c660ce371aba 0xf94137840720be) (w 0x1ee267dc61b0ab2 0x33ee67d855918fa 0x1f1a6d9c58717c1 0x164417887fb1cbe)) (q (w 0x33ec6dece371aba 0x156413783e50c36 0x2c6c7ed842899f7 0xa0c0f28feb03d6) (w 0x23cc721c34b080e 0x130426288a11202 0x18646604e5587ca 0x330613783e51caa))) (q (q (w 0x3fac0f58e012035 0x1406c84070506 0x131448088f31cab 0x18646de4e938982) (w 0x9bc67d8cc11d26 0xa5e14b855907ca 0x2a0a2acc3a31031 0xfb2541c40720be)) (q (w 0x236454183ed81be 0x1dc41ca4a83852e 0x330620388cb1086 0x196c40c83a30f99) (w 0x330631c8cc10956 0x232c4238dc71c09 0x125c2538fb299f7 0x330440f88131c0a)))))) (q (q (q (q (q (w 0x101c67d905f01be 0x16c42d98c7d0c72 0x186c5418e371aba 0x2dc43314813852e) (w 0x2762541ca790cbe 0x236448088a11b06 0xfb440988f3052e 0x27621f6c29711b2)) (q (w 0x357412c8e0508e2 0x233c46689d99c6e 0x186431c88831086 0x12dc7024b71a00a) (w 0x363412c83810712 0x107c4218e371aba 0x23b2660c6190c72 0x214c47a889513b2))) (q (q (w 0x25524ecc6190c72 0xbaa67dc70b13da 0x268c7328dbd8596 0x63c1834dc78c72) (w 0x25543b0872d09e2 0xe041e48dc708e2 0x38dc6ae8d8d05e2 0x2dc466089d904de)) (q (w 0x2c224ecc6190c72 0x36cc4654b719d3a 0x16dc53c839519a2 0x101c4218e371b1a) (w 0xe5680286190c72 0x33064fe902d1c6d 0x276406f8395103e 0x204c1f686390c32)))) (q (q (q (w 0x156432d4297852e 0x4342cc8e9c872b 0x12fc4ee8ab7136a 0x9bc239828305f2) (w 0x2374470898b07ca 0x14263840720be 0xf1447043ed98fa 0x8f43aa455991b6)) (q (w 0x11c438687f11506 0x2444383876d150e 0x214c47a88ed0696 0x2702383c4c7080e) (w 0x1c341df87559eae 0x4084474850c9027 0x156400287071316 0x1566203905f098e))) (q (q (w 0x156441390211045 0xfb6203901507da 0x31022accc7d1195 0x1d7438687c11eae) (w 0x24fa383c26f0ec2 0x3ad446649d999e6 0x220c467855913bb 0x417c14b83ed11a6)) (q (w 0xd047b943ed880e 0xfb2679c00b1883 0x3b846dc4db3a00a 0x2384137828305f2) (w 0x346204dc79042 0x36cc63e8dc69ccb 0x36ce203905f052e 0x1c1c39686690611))))) (q (q (q (q (w 0x23a26e3c26f0ec2 0x15542ab8bf511fe 0xa0c0f28e208aaf 0x36e247fc8ed1222) (w 0xd2c1418f6b0e06 0x388620388ed104e 0x208c749c2831b71 0x164c72d87069d6b)) (q (w 0x1c344ae83bf1d6a 0x417c32387610eae 0x255275ac005080e 0x40147108eb51b06) (w 0xfb614b83ed1b66 0x178647081c50bc1 0x1447a88d318fa 0x10941418f5c9b07))) (q (q (w 0x1dec3bc834d1312 0x14203855f12e6 0x3db44978a6c92e7 0x3ff41bf8e01069a) (w 0x25cc211847f08e6 0x101c56388dd125f 0xefc5ab4db3800a 0x232a5abc34707b2)) (q (w 0x2d8a710cdb313aa 0x2d5c7108b638996 0x360c6d988cf1196 0x360e14b83ed18fa) (w 0x101c46984c711fd 0x14203892e91ff 0x2dc2497c26f0aae 0x2dc61418f6b03d6)))) (q (q (q (w 0xd2c1e284cd0996 0x155c49788cd1b67 0x101c6c188ff04de 0x36406f82970c8e) (w 0x209a497c3ed000a 0x388606f8d83a00a 0x27565ab8b6313a9 0x388480288251042)) (q (w 0xfb406f829718fa 0x18b432d4b63925e 0x40146d988229c43 0x2d8c6c1826f0aae) (w 0x364002892f09a6 0x191c20383ed01be 0x3d45e24297852e 0x3dcc28d81990cae))) (q (q (w 0x10a472683251aae 0x16443fd87bd1312 0x101c2a284fb1ab6 0x1a6446c864715ea) (w 0x35ac2e843ed8d16 0x24443b487c11c56 0x24be1f2826f080e 0x24bc26284c11c85)) (q (w 0x417c47383ed11e6 0x20b448088a1080e 0x191c57a83e513ca 0xfb6345869911b2) (w 0x11cc7b68e851ce9 0x2b4a497c42308fe 0x130474e8f5100d2 0x24bc21284dd098a))))))) (q (q (q (q (q (q (w 0x1f144c48a49131e 0xf9420387bd0f7e 0x356c3dc49e581b2 0x16542608e548f73) (w 0x16443dc88f3142a 0xf941f689e51c56 0x2364450890104de 0x1a2c34c864715ea)) (q (w 0x2f6c08584be87db 0x23fc2f088d30332 0x22544699015104e 0xfb4345869911ea) (w 0xbec40945e1852e 0x26d43e387bb05ea 0xf94263826f1c56 0x1eec4ae8c5e8f73))) (q (q (w 0x131c1378e2b0f72 0x1ee42aa850c8f73 0x144c5847f08e6 0xc9c72d89c08a1b) (w 0x27e44ae83bf1eae 0x1eec17a82fb0e1a 0x173c4da87c70f7a 0x417415147b984de)) (q (w 0xc941b6851b037a 0x396a409c4fb0a8a 0x10a44fc87070fd6 0x191c3dc83d91026) (w 0xa8a3dcc40720be 0x158c0de85c91302 0x10a41928d570a36 0x1ee426684cb0e0e)))) (q (q (q (w 0x233c441826f0c8e 0x143446584fb0a8a 0x7f2383c40720be 0x1d9437b89891626) (w 0x94454047b98eda 0x5147d3818b1027 0x225c1a948ff879e 0x1f04246832d1eae)) (q (w 0x1ca44aa842913a2 0x207c1848dc70e4a 0x132c334810b11fe 0x7743dc8443088e) (w 0x14e41a28063164e 0x1c1c2c885990a6e 0x10fc30d854509f6 0x220c137868b0c8e))) (q (q (w 0xfb428688cb119e 0x2774203905f0d32 0x1a642868883119e 0x6fc3cb435387da) (w 0x225c1bf87450e76 0x11fc239892f0b32 0x27944b987fb0ba2 0x141378647080e)) (q (w 0x2fd2246cac707ca 0x131c2468c5f0fce 0x233c4ea448d84de 0x2e22286c699091a) (w 0x1c1e1ec83bf0b32 0x158c44b821d1b89 0x9bc3fd85c907be 0x257417c86708f2f))))) (q (q (q (q (w 0x1432387970f76 0x3a723dcc26f0e0e 0x1bdc584820100d2 0x774221876d125a) (w 0x164429b8539068a 0x37c32384070f72 0x1c1c246800501b2 0x2daa3dcc4fb04de)) (q (w 0x1fec1a2836b16b2 0x1bdc3b387c10886 0x396c3f987ed0fde 0x38fc3b647e784de) (w 0x14e41a281dd0886 0x1ee43f385910a6e 0x233430d854509f6 0x232c4678407078a))) (q (q (w 0x101c37247b9891a 0x1bdc396800501be 0x1b963dd892d0f8e 0xdba3f3c4410b85) (w 0xc9c3f3892f87be 0x1efc38c8a490dca 0x151427d87970f8e 0x232c46780050c8e)) (q (w 0x1ee4265826f0e0e 0x17841a9848d0a1a 0x1b9614b83ed0d32 0x191c203834b16e1) (w 0x233c00280d901be 0x2c9c58e88fe8f2f 0x14e41a2806303ba 0x13ec37285910a6e)))) (q (q (q (w 0x1e5c466861b0a8a 0x232c38387b90996 0x37c246881f0a1a 0xfb42f0826f06a6) (w 0x1a2c34c8407087e 0x36ac3ae4297852e 0x1864345826f0ec2 0xfb627f8b7486a7)) (q (w 0x3dba286c68b18f9 0x17863fd87bb13de 0x21b44408e370b22 0x1b961f288790c32) (w 0x27f471b83c92025 0x1e5e30c868b1fae 0x38da3dccc7d10d5 0x197c40a8a790b66))) (q (q (w 0x21ac56084710906 0x18e441883530a1a 0xf9443c86190d16 0xd4e20388730dca) (w 0x1b9627f81a10f2d 0x1b94435850d1981 0x1a2c30c835310d2 0x13c14b88790c72)) (q (w 0x15a478f8c2486a7 0x1dec7158f110b36 0x262438d895d0f82 0x11fc23987570eba) (w 0x21844378fef07da 0xf94263826f0e0e 0x164417c8e7887db 0xfb4286c86b1ab6)))))) (q (q (q (q (q (w 0x134c82a84c704de 0x2f0a1f6c40710e6 0x1e5e7aa86e5957a 0x12fc72887e78046) (w 0x21841958fef0906 0x9bc1f6850d04de 0x21cc2699055098e 0x12ac54143ed880e)) (q (w 0x68434c84f08a1b 0xc341f887f891ff 0x13b440a84712026 0x21cc0d088ff200a) (w 0x1ee41f688690d32 0xa5c1f688690d32 0x23fc1ea85e0861b 0xc34444886d1102))) (q (q (w 0x21cc1a983ed10d2 0x3be214bc04f052e 0x264c188430d8b2a 0xfb60df829a86a7) (w 0x2a822f0c0f51615 0xa5c16147b9a0fe 0x25ce2d8894091ff 0x23411880891ded)) (q (w 0x33c235841c811b 0x274458a829c819f 0xc24391872512ba 0xbe4770829c88d7) (w 0x1bc44d49818506 0x275608790449327 0x27c04d825b2061 0x277601e8c0e8137)))) (q (q (q (w 0x6ca4f2c68f18fd 0xc6452a4a158d2a 0x38e00280e294ab 0x3a5a541c62319bd) (w 0xa2c0614ac7800a 0x2c260098f928187 0x412a585c19d1f55 0x154c7594b138b62)) (q (w 0x2c762a98ee2962b 0xc325acc10f1fe1 0x94c04d430d8aaa 0x94e0e28cc88137) (w 0x2b325b1c3891fb1 0xc547244acd98be 0x2dd663a8c1096e3 0x2c22061c40f0185))) (q (q (w 0x3a41084b098712 0x2d8e07b8b628423 0x32da14bc2c1052d 0x11c475e4b898602) (w 0x101c3ac855c97b7 0x13041ee8c428eb3 0x3fac6b28223098a 0x13dc6af8a7112f2)) (q (w 0x13b24bcc4070aba 0x2f3c69f4a71831e 0x34244654bcf8b26 0xf7c0358e8097eb) (w 0x234c68488ec981f 0x278c0ef8f3c9823 0x17d431b8a271e16 0x7d45134c258bf2))))) (q (q (q (q (w 0xe5c6b2850b0bfa 0xdbc03586b706fe 0x1d8438c832b177e 0x15743ae8795160a) (w 0x31fe0f2875898eb 0x197c331863d20e1 0x413429c4cb794f2 0x170c548810b03ba)) (q (w 0x330627d861b0cca 0x33264f786ab04a5 0x25743ca8c25133d 0x2c4428b4cdf8e32) (w 0x2c4620384fb1f1a 0x1d843ab8cdf0eb9 0x2c4266fc32b0aba 0x337c47185790a86))) (q (q (w 0x23e42038d0911de 0x43c08684c71132 0xa5c46a890d097e 0x4b409a89929623) (w 0x3dc17381711bae 0x33d44c5882908e2 0x67c25f810b11fe 0x2c4448289e11016)) (q (w 0x243446a84c705f2 0x16ac52e498b852e 0xd041fa8cfd0bd2 0x13ec3af851703a6) (w 0x2c462bc869b0a86 0x337e3b08ef10ead 0xf541fd89df1015 0x125c5b187d699eb)))) (q (q (q (w 0x29741168391055e 0x17bc3d6823d0aea 0x158c35a86af0df6 0x359478581bd0382) (w 0xa042fe82890a12 0x215c44c88f90c8e 0x2c1467a87950d36 0x2414195855d0eba)) (q (w 0xe742ba422d8342 0x71c0178f070a16 0x1bdc39786ad00d6 0x91411682b6873b) (w 0x19cc1a385910b42 0x25744c588ff153a 0xe743d888f9184a 0x300c3ab892d1f32))) (q (q (w 0x1e5448682f90e32 0x101c2ae87610eba 0x191c14b88990656 0x125c656822c873b) (w 0x110427782b9094e 0x13342658c750342 0x226447c88ef073a 0x1c64601869b11fe)) (q (w 0x3e6448682f90ec2 0x2c1467a8757125a 0xcac203855d0eba 0x31fc14b898b120a) (w 0x109c23d8fbc845b 0xafc66f810d0852 0xd2c0f28b59141e 0xb64588882911de))))))))) (q (q (q (q (q (q (q (q (w 0x101c20f822d11c6 0xbe447f885711f2 0xa5c482898b121a 0xb666618526845b) (w 0x1d9c1598f591539 0x1fac3f686f716e2 0x3ef431a899f0fe6 0x228c087810d080e)) (q (w 0x397c3b042b385f2 0x101c159839d8852 0x9bc38382f911f2 0xace14b890d045a) (w 0x1adc582892f06fd 0x2efc214806b0eba 0x43408784411f7a 0x3ef41ce447b880e))) (q (q (w 0x27a460182bd03c6 0x101c15984cb08f6 0x1c1c17c889911f2 0xa5c486822d04de) (w 0x132c23d82be8567 0xacc1a583c503ca 0xbe444c88f9080e 0x2434116826f0e0e)) (q (w 0x303c1ba422d852e 0x2e2441742b386de 0xafe34686391e9e 0x7943ac8fa111c5) (w 0x18e442b8d9f11de 0x23fc11689050d1a 0x30644ce439d852e 0x13be77a85a488f7)))) (q (q (q (w 0xd4e1f2826f06a5 0x257c09a80a91359 0x4b403780711136 0x20a440582e701ee) (w 0x2a60c78193032a 0x13047de8c210565 0x2a41a98441098a 0x42c137889911f2)) (q (w 0x402a2bac10f021a 0x11c424b84a71d7a 0x3e747eb88e30ce7 0x42c2ba88d50342) (w 0x8b447f829710ae 0x3e22356c39d0b7e 0x3f8458f882908e2 0x3b94477472f89fe))) (q (q (w 0x2fc42e88e250f76 0x6643308e8b0ac6 0x18e442b82e701ee 0x101c23890650eb3) (w 0x25e4471492f87ca 0x187c15788ef03a6 0x2cc1e486890c12 0x32840b6809902fa)) (q (w 0x3dc3ac807100fa 0x20a44058fcf05ce 0x63c0c981950152 0x191c1f2892f16ce) (w 0x23fc44c88f9080e 0xe74137822d0c72 0x13b2497c2970d5a 0x74c15785190cb2))))) (q (q (q (q (w 0x187c7e7854f01f6 0x40e47ce86050c12 0x1a3c42b81a112da 0x1ab449788d50cb3) (w 0x16fc11688ff052e 0x4e40c3422d873a 0x1ab63dc830a873b 0x1e1457586f71eed)) (q (w 0x79455a46eb8dd6 0x24be1738bec8f73 0x21d4027848d1209 0x17d44b8404f845a) (w 0xcac5608d170eae 0x1d8c2ef8660891b 0x226c304860f0c26 0x2f8c09a82af18ba))) (q (q (w 0x1234238817502e2 0x66400f81c7025a 0x3fcc4148ac705ce 0x34c2038d0911de) (w 0xa5444c88f9045a 0xbe4451810f0216 0x2354486804f098e 0x1bba246c29711c6)) (q (w 0xccc7aa84711af6 0x67c4148ac7125e 0x9bc4f0880b1fe6 0x101c471848d120a) (w 0x226447c822d01a6 0xbe4451810f052a 0x2354486804f098e 0x120c54c4333852e)))) (q (q (q (w 0x5d2246c4c70326 0x145c1a084b30756 0x3424477854309f6 0xb9c069841f0af2) (w 0x2b1c00f88290332 0x8b40878295091a 0x177e26382f91146 0x177c482826f0f2d)) (q (w 0x1234563802b0046 0xbe4451810f0666 0x2434263804f052a 0x13e116829711aa) (w 0x16b42d7838f17c1 0xcce345861914a2 0x2fc2246c6e50405 0x16b42efc8571f3e))) (q (q (w 0x1a346458c851942 0x2a7a372c8ff05ce 0x1e5e0ca83eb169a 0x5b40be80a90e5d) (w 0xbc43cb880b0106 0x38942d88bf10d12 0xb9c42b86390c3e 0x2a665084710332)) (q (w 0x23ba397c3032001 0x11c4054892f9d7a 0x23fc47184071f12 0x1b94482822d01a6) (w 0x24ba054c297009e 0x20a42418857057e 0x24be2038b1e8dcb 0x64c3578e991999)))))) (q (q (q (q (q (w 0x1b94497890492bf 0x2a441481930906 0xa5c02788ff11c6 0x18e43468fa08153) (w 0x1c409646e590ae 0xd0413e817d125f 0x147411d816d0d12 0x19540e7808d0b62)) (q (w 0x1d645f88ca10966 0xf942ba90391c4a 0x18e4203841f0332 0x1b94482826f10ae) (w 0xb9c14b822d01a6 0x13ec027861f11fe 0xa2c071423b8152 0x2ad458d806900d6))) (q (q (w 0x8b4203834b0aea 0x8ec47781e5052a 0x2a43728905028a 0x8ee14b804f11fe) (w 0x16443968c3f0d11 0xf942728d430f0a 0x64c13786390c3e 0xf8c375427d8906)) (q (w 0x9bc4af86b51856 0x120c0c980d701ba 0xd542fe8b768aeb 0x7942ba810f03d6) (w 0x8ec414827d11de 0x2a427f86e5120a 0xa5414b88f91132 0x13c116840711fe)))) (q (q (q (w 0x13c16088d4809f 0x16c468e404f91fe 0x3172054c4fb0a8a 0x8ee25582e719a6) (w 0x1c9213ec0691705 0xd561848f531f02 0x2eda2bacfbd0565 0x2a1445146e583ca)) (q (w 0x21e2375c005080e 0x37c4114759a07a 0x21ac06f882092bf 0x5d457b8e5292db) (w 0x1a6c17384ab1962 0x8b4069819d0476 0x23ba11dc8ff009e 0x215c15f8f8f17b6))) (q (q (w 0xafe47f829711c6 0x13c0d086731fad 0xafe15f829711c6 0x40ba339cf5b1501) (w 0x25c60d084ed1722 0xd524bcc297009e 0xcac20382f904fa 0x238c44c88f916ae)) (q (w 0x2434116823b1052 0x241411dc29704de 0x9f614b82bf12f2 0x1a6c482868f0475) (w 0x8ee14b804f04fa 0x1da438c87a11891 0x42c32c427d8eda 0xa5c42b804f1f3a))))) (q (q (q (q (w 0xfc43eb42bf8476 0x74c2c2808f0f9a 0x82c62e866302ea 0x12ac28682e7138a) (w 0x18d41be435590ae 0x132c220857486fb 0x3e64375837d0cde 0x24b44ae89891492)) (q (w 0xc2439187250e4e 0x20a406b837d85f2 0xafc486870706aa 0x25e4482826f11fe) (w 0x8b406984070342 0xa5c44c88f9009e 0x18d438042bf8476 0x257455d866f06f2))) (q (q (w 0x1bbc37686f51312 0x394401580231eaa 0xd5638384071146 0x1c52046c5870119) (w 0xae4788850d8f82 0x147414083e90ac6 0xf472882af1016 0x34c00f81d300fa)) (q (w 0x15d60a282951132 0x3ef40118a611ea9 0x196605f8e510882 0x13ac05683a5011d) (w 0x2342ba8fcf025a 0x5d411d841f09f6 0x12ac06982e7034e 0x1a6c48288ff05f2)))) (q (q (q (w 0xafc347890d045a 0x1b92046c297009e 0x2344778b590cb2 0xbe438383550996) (w 0x8b42038647028a 0x243444c88f909a6 0x1a6c482826f0d1e 0xa5414b804f057e)) (q (w 0x3cb449f408d91fe 0x101c383837c8477 0x1a3c486889911f2 0xafc34d890504de) (w 0x23441480d7009e 0x25fa027c22d052e 0x9941e1408d8c32 0xe7c1a0422d84d6))) (q (q (w 0x2974605821a852f 0xd5608b8ff4857f 0x24843358c651485 0x1e143f98e6918be) (w 0xa8a1bec3190bee 0x2cfa1d2c1c513a2 0x1a643154575882a 0x1bae1f884ea8cb3)) (q (w 0x273237acae909c5 0x10f2380c0f1082a 0xcf45978707807e 0x18e43fe89509147) (w 0x23fe78f830a8ffb 0x24fe03e810302e9 0x4e40bd8e630165 0x25fe04c818a92f3))))))) (q (q (q (q (q (q (w 0x262e24d84ad0fad 0x267624d84ad1f65 0x206a521c26b1e3d 0x25e2530c4a30956) (w 0xc424bcc07d033a 0xd0a521c30b1486 0x3c459a4a85873e 0x2ba61f888ae953f)) (q (w 0x260257bc3e51e21 0x12c480e4b1184d6 0xffc7318342963f 0x253a59ac39f078e) (w 0x12c44e6843d106e 0x5c00d831c906f 0x273619e8337071e 0x32f400d83210875))) (q (q (w 0x2d5e1c780170022 0xc5e18b83190885 0x118c44283bd18f1 0x91c4904b638892) (w 0x91e5b18463088a 0x213a231c1bf0359 0x280a5b1c69918fa 0xbe42e18d810e26)) (q (w 0x25741234a03898e 0x2bfc5b14247925a 0x2dc620989cc96c7 0x118e002828308c5) (w 0x2dde31c8f4f163d 0x3df25c1c5b11ced 0x10ea5c4c49b095a 0x2ede1cf83a31be2)))) (q (q (q (w 0x1435486d101c9 0x103e2078ecc977f 0x316a5edc19b1f61 0x2f8e73484e3180e) (w 0x29b23f3c02b0fcd 0x248433881dd1cba 0x24c4496895d144e 0x2652490c2f9098e)) (q (w 0x2fc5df89958326 0xbe450187e7021e 0x2fb61f284c704de 0xa0c17c89211451) (w 0x302e03486b49453 0x303e07680fd0f15 0x2ca60cc06d0401 0xf2400b4c25812a))) (q (q (w 0x128c2764c2b873e 0xa8a61fc1a10d36 0x321a624c7cf1c8e 0x36c35a4c5b8786) (w 0x317e1a18d1498bb 0x13cc7f4883d0c1a 0x1a6407e81270a8a 0x186c5b186590946)) (q (w 0x15146604b6395fe 0x24c44e88f031196 0xbe418487230e4a 0x2bfc469826f0506) (w 0x15146fc853898cb 0x200c78188cb09f6 0x1f0454881dd033e 0x1c94394893113a2))))) (q (q (q (q (w 0xa0c17c830f0e46 0x234c1378c65031e 0x2bfc5b1886911b2 0x22cc632c2c30c36) (w 0x3b847814c75809e 0x22a463fc26f18f3 0x31f4458828305f2 0x229c63a869915fe)) (q (w 0x13c6328865116e 0x321e1418f0298eb 0x36b2656c0ed0f05 0x36444c5821b0602) (w 0x330642b8c8b1f1e 0xe3c666c4130c2d 0x17ba669c1b90376 0x162a67ac5810452))) (q (q (w 0xe24199458b9b7a 0x1ff46ae8e0519a6 0x18642258d070c72 0x3c0c2ad87028667) (w 0x3dca2adc59109ee 0xa042ad8c6f0a92 0xc8418e83230c2e 0x6c00880171f0e)) (q (w 0x20bc6d68aa9071e 0x126c68386190c72 0x16b473b455b8666 0xc061808292905f) (w 0xe3c19086170ab6 0x4400b83230c32 0x126c417801b0c72 0x3812199cd070666)))) (q (q (q (w 0x10d22adc6390606 0x334e32d8b9d1a26 0x2cce5e3879b1665 0x334e301860719a5) (w 0x2c6c15d85fb05b1 0x2c6e80c853c85b3 0x33f60dd8e291095 0x254440c83a90879)) (q (w 0x25141514d178c72 0x34fe0f28bc6928b 0x14260e3832f0a11 0x357e24d84ad1cfd) (w 0x1ed44a7857f16ad 0x128c5ce8c5e96af 0x128c07f8d1698bf 0x35ae2028df29acb))) (q (q (w 0x200a6bdc2f11f49 0x1bbc1018c2500da 0x4a409381c5074a 0x345c43480d3181e) (w 0x18e41ca88cb0582 0x25441d888d304de 0x18ac5c1854a92a3 0x182c56d4b838c32)) (q (w 0x15e469389bb10aa 0x183462f49bb8a92 0x317e3068d1495b7 0x41c6b0865f1a26) (w 0x224c5ab41078556 0x128c08342ab8946 0xe5441e8ada820f 0x180c32c48938946)))))) (q (q (q (q (q (w 0x128c67787d295b7 0x197c2888c5e96af 0xc82288c4a31ac2 0x144456d4c5f871e) (w 0x2b62288c4a30cbe 0x268c3fe81651b7a 0x1b543d249a38946 0xafe6df82be95b7)) (q (w 0xbc47b78cc31d59 0x36448394cef8b22 0xf7437c4d819b5a 0x82c13a80b69b07) (w 0x11dc38d8e829b57 0x138c26f8e6907ae 0x121c2724dad8326 0xc3a6dfc3dd1b67))) (q (q (w 0x37c617b8dc784c2 0x142c1bc85c50405 0x3db435a81c700d6 0x2da285c71b0652) (w 0x13dc62940b78132 0x371e17d8dc698a7 0x86a6fcc06d1499 0x8a413d427584ea)) (q (w 0x2b0c2fb83c49c6f 0xc2c1358f7e878b 0xf8c6d94ac38622 0x35ae0858d6a9b67) (w 0x38fe25881051f05 0x340e61a8d0302e9 0x2f0a721c2851e05 0x3722723c06b065e)))) (q (q (q (w 0x3d0a724c4b11962 0x138a18bc317081e 0x392e4ae892d1c96 0x2c0411f8e431639) (w 0x25c6d5423f9e22 0x390e1eb84e29b57 0x153a726c2670621 0x6f428e851f09f6)) (q (w 0x174410183250ac6 0x9c6138806d13be 0x2efa4efc0fd1959 0x1c6c5614cad8052) (w 0x39560868f349ca7 0x1dbe2a985550edd 0xddc1b780270669 0x9c3988e98804f))) (q (q (w 0x64c58f88229cbb 0x110458d4b1f9096 0x36cc7294b1b868a 0x39d604a87769b67) (w 0xff41d1839f0a2d 0x3a7673385169d2f 0x13ca759c0fd1861 0x35941ca86071346)) (q (w 0x18e434788591a2e 0x104c57d48598946 0x16b483c8dbc9347 0x288415a852895f7) (w 0x37943c54a2193de 0x2cdc29c4c0f981e 0x2f9c1574b378a6e 0x71c0174be78cc2))))) (q (q (q (q (w 0x195e32b8dd8805f 0xaba6b2c0bf177d 0xcf428e4dd98a2a 0x410443a4eb583a6) (w 0x34fa766c8e311de 0x41044734ee195b6 0x41045fa4ee391e6 0x3b960c98a1e97eb)) (q (w 0x233446d8823038a 0xa0c77182f917ea 0x21a4684887897eb 0x5dc5fa8ee390da) (w 0x3b34046862b0c0e 0x23bc770887497eb 0x34244734ecd91c6 0x39c2770cee11196))) (q (q (w 0x233446d82f9163e 0x180c1418ee11cfa 0x19740bb8e951dc6 0x23431586030c0e) (w 0x2fd65fa85631d9a 0x1a3437b8b011209 0x34fc0f2890d0f4a 0x238c47788751a12)) (q (w 0x1e6c5804e7191aa 0x7944738af51a7e 0x232c75d8b008f37 0x7943cd8d091822) (w 0x304613789808f37 0x233447988ed17da 0x1a2c34b8ee30f36 0x13c3238bf51ce2)))) (q (q (q (w 0x297c3e0823e8f37 0x1c94393872913a2 0xd4c18884c50982 0xcca11fc26f07ca) (w 0x20bc7be43338d2e 0x1ed434b8d070666 0x1e6c2a6854b0d2e 0x1e54535899e8667)) (q (w 0x1ed6381870912ba 0x71414185631e06 0x3a5458f8a9897db 0x196c32e84710962) (w 0x267c29787f2963f 0x131c5f68b1f0c5a 0x236c47981c505f2 0x34fa58fc2831dc2))) (q (q (w 0x232c46c81e51c82 0x1a5c7718b1f119a 0xccc3cd854d0a96 0x153626383c48667) (w 0x378a3cdc9511031 0x1fea40cc4a31126 0x1eec1018c7306da 0x1e744f786f7124a)) (q (w 0x164c1378c1d0f4a 0x238c4868905038a 0x30fc42c88190d32 0x30fc2a5436d8666) (w 0x216634c8cd30cb2 0xccc251836d11de 0xdb442c887486db 0x2432199c3330946)))))))) (q (q (q (q (q (q (q (w 0x2354660836d9336 0xccc16083330696 0x3a0c70c86b490b3 0x1ac034872d0e32) (w 0x79469f8ccf0f4a 0x22641a5826f0326 0x20a448288e311f2 0xcca4a8c8d516ea)) (q (w 0x21644a8899b8582 0xdb446a48598666 0x21641a586970d1a 0xdbc2818f1086db) (w 0x1bdc55d87bb03fa 0x34fc3d287a313de 0xf94137834b03ca 0xdb446a88e3120a))) (q (q (w 0x32721b6c3330582 0x266c477485987ae 0xaac427436d86da 0x41e1b68333020e) (w 0x15a438d8f1f0611 0x172472d83df07b2 0x1cb43dd87ef0ff6 0x30743d289ef0f42)) (q (w 0x2414486826f0b26 0x226447c88e311de 0x41c34c869b0d1e 0x1bc4271410786da) (w 0x18e46cf42ab80da 0x267c2588e208667 0x64c4ae85631052 0xa6c50f87030f6a)))) (q (q (q (w 0x131c471828305f2 0x7140838333121a 0x2a5a199c8e310ea 0xdac783436d85f2) (w 0x257452f8a6d193a 0x1cb41be83d7125a 0x138c73487230e4e 0x8f41b68dad180e)) (q (w 0x131c0c985bf057e 0x3a0c4f8850a857f 0x24944ae8a49021a 0x1df4617872d0dee) (w 0xecc3c2877b0ef2 0xafc238898b09be 0x23e444c864705f2 0x2dd4414819310ae))) (q (q (w 0x1484660890d098e 0xafe083833311c6 0x131c199c19306a5 0x142e141892086fb) (w 0x142c39182f90611 0xdf44148b7510ea 0x20a2285c90504de 0x1bc642b819316ee)) (q (w 0x156c18784711699 0x215c378903505e2 0x156c285890c8ab7 0x154448283e504de) (w 0xafe46a8107057e 0x36ca285c26f16bd 0x29744d887c70e5a 0x138c26284c11c4a))))) (q (q (q (q (w 0x23e444c81930a16 0x18e413783e510ae 0x66471f450b921a 0x156c28588288ab7) (w 0x1a92285c8d5121a 0x2414285855b8cca 0x1bc60c9823e8a17 0x389453c47b59132)) (q (w 0x3e431c81991c92 0x24343da882910ae 0x241428588750ab6 0xafc47188d5020e) (w 0x9b41f382aa8a17 0x18d464e42ab832a 0xa54161455b959a 0x1b45448c8c8587))) (q (q (w 0x63c0cd880b07ce 0x12c408282e71a06 0x371c2ad47b5898e 0xd1c490c72d12ba) (w 0x293c3c287790652 0x254626384e3191a 0x24863c289210ef1 0x1c8c4968317048d)) (q (w 0x1c6c1bf8f1f0616 0xf5c1ee8921180e 0x131c0e381c112a2 0x226447c88e30326) (w 0x301c13088589337 0x80c7838dbf09c6 0x1cac4ae8a5f131e 0x21660c987230e4e)))) (q (q (q (w 0x2484603871b11fd 0x131c4a883d707ba 0x266c42c8e4d0326 0x131c47188f91132) (w 0xbe448648598326 0x263c72a8be291ff 0x20cc391872b048e 0x148442c806b11fe)) (q (w 0x243426388f91132 0x41c3da88290326 0x1a341618875121a 0x235415f850b0b7e) (w 0xafe0838aff048f 0xf941378c1f1785 0x142e3e08b050d56 0xafc3cd8b831abd))) (q (q (w 0x1fd23cdc639048e 0x2b623dac193032a 0x1ff468b80f90b16 0x91c30d82c1057e) (w 0x1bc4673458b820e 0x2e0c6378f7d133a 0xb04258849b095a 0xafc3cd858b000a)) (q (w 0x265c781458b848e 0x20da378c1930622 0x1bc4416879b81f2 0x239c484828304de) (w 0xb042c588d910f2 0x31e22c5c2bf048e 0x20de17c87f58506 0xdf440a485984de)))))) (q (q (q (q (q (w 0x20824a8c8591243 0x131c4a883338666 0x64c17c821692a3 0x23844398827038a) (w 0xdb4271421792a2 0x1e6c10b436d8326 0x91c160858b057e 0xb0441b8868842f)) (q (w 0x234c137879b9196 0xafc123858b042e 0x1a2c3cd88d8842f 0x85c15f88d304de) (w 0xea45f3458b848e 0x10f430686151b92 0x12c408282e7182e 0x164417c89b48f37))) (q (q (w 0x18441f286290716 0xbe45814951898e 0x1e6c4a888e110e6 0x12c421e832502ee) (w 0x7dc1bc495181f2 0x3a142ad83dd1522 0x1f3c388873d0fd6 0x99c47a88e110e6)) (q (w 0x131c4a8826f04c2 0xc943cd80050a42 0x156e07c84b1087a 0x2a2c1b78b9b1c55) (w 0xf94377873d0f7a 0x9bc4cbc7cf12a3 0x156c57a8af110f2 0x5dc21e8611064a)))) (q (q (q (w 0x191c25880f90f36 0x21e22adc68b0c36 0x2bc44168193047e 0x2164199423f95ea) (w 0x18a45144333898e 0x21ca199c333104e 0x156c11f83331242 0x41c002868b0c8e)) (q (w 0x85c15f858b0582 0x2d8c0834217848e 0x206410b423f842e 0x85c11f8970848f) (w 0x1d8c42e4247848e 0x25ac3088607006e 0x33b459a84ea857f 0x68415f812d022e))) (q (q (w 0x349430386110826 0x128c08380ff12d6 0x91c34d855110ae 0x1a3c6328217047e) (w 0x41c10b84d3048e 0x91e1958ce2820f 0x1dba15fc4690969 0x342a199c8f507ca)) (q (w 0x17fc4f1455b8a8e 0x162e0e2832b122e 0x2f423b7c411089d 0x28f4213479b8b52) (w 0x2fac7a084e09033 0x21bc00283c3162a 0x138417b893889c3 0x194461c85f90c62))))) (q (q (q (q (w 0x24cc3e0898f0c9a 0x1c94394872b1262 0x9bc5f283110e46 0x2cc443c869110e6) (w 0x138616081930912 0xaf40f7810b1229 0x14dc29c81dd00c6 0x256c2c8886b09f6)) (q (w 0x24c44ae89330cda 0xc2443687230e4a 0x18bc17c826f1cc2 0x1a740d0887910e6) (w 0x21dc27088690d26 0xb043148625102a 0x24860ef8f0e922b 0x52c3598939856e))) (q (q (w 0x1c8c49880050c9a 0xa6c0e181bf1266 0x2744141829d01aa 0x25c613783090e4a) (w 0x25c4319892114ed 0x1c8c498800501aa 0xa6c0e181bf053a 0xc2439289d10506)) (q (w 0x158c325497184de 0x20b428c862f1337 0x2084411869309f6 0x30cc0de8971103e) (w 0xa0c63c86290536 0x3ab4392893313a2 0x9bc18487231262 0x14e46c98b06933b)))) (q (q (q (w 0x2a4408581dd16d6 0x1a4c0d0890f0b86 0x239446b88f109f6 0x16fc3148625133a) (w 0x24c4756828318f2 0x245413783090e46 0x3d8c23e8bbe933b 0x26d600286af0e96)) (q (w 0x28a640f86931059 0x28f640f869d104d 0x29b646b869d120d 0x28b435981bf1241) (w 0x3dd40a68723143e 0x36c06a82830296 0x1c3416489229513 0x1f940a381e30e32))) (q (q (w 0x2a245e58b311446 0x51e317828301aa 0xe6c0a486b31381 0x2f2c325845d0782) (w 0x25743f2844d0cda 0x1c0c386826104ce 0x51c550829d1302 0x23d448481478c5e)) (q (w 0xb2614186930d3a 0x234c348814711b1 0x28f453682c9119e 0x24541418005133a) (w 0x25743f285c0828f 0xa744c087030e1a 0xa6a164c62f0506 0xa0c38c870d08c6))))))) (q (w 0x39340a686508b83 0x27447bf87250ada 0x118c613829b0d6a 0x36c2e087e50506) (w 0x1ace17b82f301aa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(3,38387453493361538668937248),(4,767548818697306953360269688836),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(19,99143871148965503710101574),(23,130869946521842268074213381),(39,16979255381),(40,1873545279245156359),(70,140204713124072),(77,9076838540038198648975),(84,1148554809681158351),(91,515045625780947561594479673489),(96,1270064574820999191),(97,1932092070642745363),(99,72845344589573134576918664),(102,117112082899092),(103,117661972979867),(113,1918587496001439842308),(121,959366236768223379),(131,139103523479639),(132,9076766473647597731975),(136,11438233373679492153362),(152,1139540462862303411),(153,155039394127890),(157,1126020867819806867),(159,140754200436967),(163,9482761497892474323006),(168,76170591758968490734878868),(171,227796987340456418969676578828),(172,210015244730478),(173,76473782525635367730897045),(174,136903627808903),(187,139102516822173),(188,5172633493308538141554523983937672),(198,981889184855023751),(214,51509734987504993403814789031726825476),(215,633902075796053850299794063534),(216,121510263562405),(217,140753663434897),(229,10773389486384832880644),(234,98967590576260),(235,15302369445),(236,125355869642884),(237,125356406513796),(244,170431214927919),(245,463918595878305799),(247,11678310534),(248,15436464295),(253,1139534415213011092),(260,1751958533056086060),(264,120957017759891),(267,1139536065084432471),(268,27649777726),(269,102266259734690),(274,15680218877804174147596),(278,1842034377115516977),(282,1860055372158091323),(285,945894393560868001294238335014),(287,1139547610224959575),(291,15385147569556373119061),(294,515045624710964332880672653447),(297,1612451401232588853),(299,14429528199),(312,7464738912279247243005853398859793),(314,8892168410377017901201),(318,1544791301735039014),(319,131956429430928),(329,102266662445202),(331,116562259910788),(332,139104932864157),(336,128150748948012475185659933),(341,53332622475281),(344,572025878663061589),(345,54500640001937255465263307806365335558),(351,9298167940976408625307),(353,2031669),(354,1860040527677186086),(355,3449173),(356,4686036006802215575572),(361,981889732597473426),(363,12081062043),(364,3800421130838011592726),(374,1135011022027194523),(383,2576175538829649066685521377902640),(384,1148522920420991122),(390,279808000370424893023302664236),(393,80273342496835),(395,15090976935049859096580),(397,216060880781411),(398,887298196832829572),(399,896305396087570564),(400,950348591616016516),(401,124804368744580),(409,202326246514785),(410,11953940565911115702276),(415,125358554316997),(416,116561924366468),(417,125358017388676),(425,62128917299232),(426,98966181019700),(427,12027736550504854511622),(432,616568497283720817802066059390),(433,126457663250566),(434,126458200121478),(438,572010485298888733),(445,1139514620446482479),(446,572019281593294877),(447,15053020595190753755202),(449,923326993851793540),(451,932334193106534532),(453,9187550532977523703905),(454,986377388634980484),(455,119860593524899),(458,77380587633869427754893521),(462,986392782737481878),(466,229254952820756),(474,222108462866481),(475,180326282944580),(476,1657386792527716400),(479,1860056472676393039),(481,1842030525603495980),(482,572019281996005463),(502,169328347856941),(512,1071984270166769830),(513,125358621237395),(519,188022797295635),(526,981902380739747986),(549,1148557009711145135),(550,210015244755038),(552,14430027926),(555,3121521),(561,6287809446716622969688732872097796),(565,4685896367175616561172),(566,170432825540630),(573,9445881522749269713084),(582,4169401047208830468104),(585,1531279404482338836),(604,1135030266232471708),(607,572010484829167638),(624,9482747918919911505949),(631,311994441502579288907440308268),(636,222108194734179),(638,1153045213557817489),(644,195719848542213),(645,1914091970818220040),(646,3023159),(648,77380587629359780612186300),(649,128106796458149),(657,1612349146651181143),(663,238047824592932),(664,118211795779732),(665,562997787881807901),(666,77380587629366378151846068),(669,1148557009912176828),(671,1878056575655616589),(678,572019281996030039),(683,1035890043883544624),(684,9445854489055131893856),(685,140204444623079),(686,1531279404348096532),(687,12987079847173117673559),(688,572013780746371080),(697,13429734148748914294828),(698,7859114702455671259283),(699,13429788191944442740780),(709,454917444138868756),(710,1135039063399170220),(711,1720444885033295959),(720,13503521126143398363182),(721,13503584177088541343790),(722,13503584176538181550126),(732,1080995317645164718),(733,1144046262788145326),(734,1144045712428351662),(736,1072088113765353812479766052868),(737,170432825565206),(738,37480722203630075017445425),(745,17181712465),(751,77380661411837420672221341),(752,8117414157133615865989),(760,5192928282312693481398185753854097),(761,628949711360424914528448520347),(768,1909593318791725106),(802,1144052860663316666),(809,8117553784115428565140),(811,77682819007702244307476660),(812,1139547611433074913),(825,1144011622869811342),(828,9482775003198496850098),(834,140754603065534),(835,1135032458745126981),(852,1751936540138848260),(853,3481897),(854,4685896367175616430100),(855,1787965337157812228),(856,563000536660877332),(857,51510120417672435156571987831647608853),(858,1823994134176776196),(859,1842008532686258180),(860,1040449722295410820),(861,4612068853535994019869),(862,3579082725450534387744),(863,56631157776406),(864,2924855),(865,15385134030717125541914),(866,1445717610041311280),(867,227053312294950),(868,3318029),(869,3318031),(870,3481873),(871,14352044320389790793794),(873,3252501),(874,29058965557),(875,3350807),(876,3318043),(877,3350811),(878,3416349),(879,9408979020803177095330),(880,3514653),(882,463918595878404118),(883,14315123789751604518916),(884,3252517),(885,1013430876330262673),(888,3726679181193598337053),(889,3984951637362918866980),(890,34156213124710336557350944),(891,3547433),(892,14499618272979467206722),(893,1783483730447679532),(894,1819512527466643500),(895,120960709206164),(896,139102516387987),(898,68727060865077),(899,990909029164556421),(902,3547445),(903,3394583760616229994504),(905,3137847),(908,3547447),(909,14942340130748496445506),(910,218259904036963),(911,224307217989731),(912,80273342496875),(918,3547457),(919,1148555360443424943),(920,3252549),(921,2990405),(927,8744788127965018103940),(928,1481734860644696132),(929,3800470670435120627720),(931,138554573168781),(932,572025877991956559),(933,14610298737421724516418),(934,1945622115810689074),(935,1026900988382969956),(936,954843394345042004),(937,1134987379439861884),(938,51177427995990032112914813648831365140),(940,9371756723147742289941),(941,120960709206173),(943,1085497268072390820),(945,9076843046387410083975),(947,3449175),(949,3449189),(951,135254360367302),(952,77380661434351571055165597),(953,311992929976338370547801489474),(955,1143994578694602878),(960,16510542037),(961,1080944183911415920),(963,963850593599782998),(964,1035908187637710950),(965,1008886589873487968),(966,810728206269186100),(968,15385071001765033975876),(969,13577312605486027505673),(970,3481957),(971,508960090381336593),(973,74357830281905344760897734),(975,3449191),(976,3481959),(980,657604719426961424),(986,85771571437601),(988,508963389251829768),(992,3481969),(993,114856402490096809503858780),(996,1860053722890649650),(997,114856402431550014348230781),(998,1153045214430625949),(999,229254952943669),(1000,6247244621162274576897000062631940),(1001,1139534415078768788),(1002,762603103169222970812622077958),(1003,136354073264332),(1005,29319919505397767626555414),(1006,188570405322774),(1011,508960087428210693),(1012,4686035996358532907030),(1018,55529498386480),(1019,77380144857964065217847501),(1021,202317723713616),(1022,1153061709319733421),(1032,136903627808918),(1033,9371806268793239552142),(1036,12545173129390964776980),(1047,1148557009912471759),(1049,175928370511901),(1051,69825766793264),(1052,1148554810352263265),(1054,1153060607123661005),(1056,9224493560170953719986),(1058,1148557009912258735),(1060,38388006922700398977785904),(1063,77380587588826834210037908),(1064,1878069770868924493),(1066,9335174030110769250484),(1068,69826572492853),(1070,8117526758669507674244),(1073,1657393389933207569),(1080,1062975421309026341),(1086,59153140798901097144259049343659917348),(1088,1035926876180766772),(1090,119998505593084561080893444),(1092,8855473082259450224692),(1094,1144039658134085701),(1095,118208238616712),(1096,9076834030390989144198),(1097,77380587588826834210037969),(1099,307042076661112988414421516332),(1101,136349240836228),(1103,563017030140674077),(1105,8560320698775479427205),(1111,981901280825409620),(1120,981902380337037398),(1128,1531274456680013892),(1135,169328750534692),(1141,170428463538214),(1147,14093884496543895789647),(1149,1031445275242373253),(1151,17047683135),(1153,4612235519711112577072),(1160,1540287703718486098),(1161,12618036870511105556559),(1162,1157563659410702388),(1163,30528992813381748808515604),(1164,1720444885033271358),(1165,1540282755446382614),(1166,6383316631413488566420),(1167,114860497212369227316109380),(1168,32038969451238373051219972),(1170,3416421),(1171,586853704768434610782174871684),(1172,108313439240333),(1173,140202162667718),(1174,3383639),(1175,720658413684662405),(1176,3383607),(1177,3416445),(1178,563012082338471968),(1179,37783433354953239219109968),(1180,6287809440369910013184717011173380),(1181,34088216166422),(1182,131401304367238),(1183,66498779238544706290983045),(1184,140754603065555),(1185,9445872506201682968733),(1186,196266382622740),(1187,4612235513113439019090),(1188,37783433354955438108090450),(1189,53332488224785),(1190,138003474981012),(1191,9445872506202152935572),(1192,69124845825574730329995249261761437744),(1193,1144019320726470803),(1194,1531274456680013844),(1195,140202162667670),(1196,17114521810),(1197,1711436586065731685),(1198,3383679),(1199,8486204891529061244949),(1200,140754200363239),(1201,37783433377478385121067088),(1202,1148557009912430812),(1203,8707854093673433104436),(1204,8744711522236567945300),(1205,120960574963893),(1206,8412526031313100775445),(1207,12950091770787864870978),(1208,4612194983463558225949),(1209,1153061707843264719),(1210,3137889),(1211,170434436153382),(1212,68007870329103000978653317),(1213,123705125666952),(1214,87971266215999),(1215,932349587208978577),(1216,69822545526804),(1217,1616848896913981462),(1218,572013783229571101),(1219,13135613059886018633764),(1220,3416405),(1221,1139547059999383758),(1222,29319919527919614859722784),(1223,3514721),(1224,2892097),(1225,1116972981668618372),(1226,3579091732649252093981),(1227,4990044759104938997282127183519792),(1228,169878707634208),(1229,208923115102330),(1231,210015244730462),(1232,87970863448087),(1233,1148538865957118109),(1234,2629943),(1235,34156213174254881670037540),(1236,7010550964266418225297),(1237,81919253839900),(1238,86321998774414),(1239,139102919516317),(1240,61151627840759840220177419432091844640),(1241,136905774579798),(1242,2535563671855190644012429787316228),(1243,3023207),(1244,136349441753140),(1245,9445872513350387933404),(1246,1153060608666992819),(1247,1144013821154672724),(1248,262470492037476332793191841836),(1249,210015244501051),(1250,1153060607526084765),(1251,262474420603587145679784525828),(1252,175934678630432),(1253,86321730322568),(1254,1031444175731146949),(1255,37783433305389451108974621),(1256,3416373),(1257,9445872508950931939516),(1258,47834259144711),(1259,4612068869479248314397),(1260,4686022496006085001264),(1261,25692699239112873404039188),(1262,108313439338637),(1263,1080981018557595760),(1264,508960090515554321),(1265,30528992889958886600376340),(1266,9408979023553701355727),(1267,3137857),(1268,20871364656),(1269,29319845709414273399390228),(1270,3514709),(1271,3383655),(1272,1720444883154198590),(1273,1139531666702352538),(1274,1153060607928959181),(1275,140200551743650),(1276,1878047778421514260),(1277,1153045213624926301),(1278,17181712592),(1279,1153045214363123867),(1280,9445872513899069612189),(1281,572010484828905494),(1282,4612235505416387600413),(1283,10134519894),(1284,116558367064148),(1285,34088417542176),(1286,508962286787100692),(1287,4685936913318104653886),(1288,1531305793096949842),(1289,117661100007558),(1290,140203907621009),(1291,15348254081408953876528),(1292,8560320698774472663204),(1293,3121463),(1294,135254360367254),(1295,279252317310844960),(1296,15237506057473788264511),(1297,572025878327214118),(1298,136903425425460),(1299,170432825540646),(1300,9482747935964288253980),(1301,14020088513050473963612),(1302,69822344118304),(1303,3121473),(1304,77380661434356521609388238),(1305,623994625845600194305648066696),(1306,508962286787248166),(1307,163281637867552),(1308,120960709206197),(1309,572010482345754653),(1311,2555860942180513008015369606545454),(1312,2271904730338006202848682145497134),(1313,14906410433264648798240),(1314,138548599619708),(1315,1724930340168548422),(1316,3449161),(1317,2892105),(1318,3579082725450534092808),(1319,3579091732649788833800),(1320,1153061709319946478),(1321,4686022485557972975654),(1322,32039670540121858879045636),(1323,51509735027119074365772026651791638532),(1324,76171182117838041390874820),(1325,34155954870293305429254226),(1326,1139514621721690274),(1327,3449129),(1328,1139534415614607388),(1329,194072191909980),(1330,4612235510914415722528),(1331,623994323909329235074650570885),(1332,20669964324),(1333,1603349094557589540),(1334,9482761497890326970464),(1335,2793801),(1336,140752589652001),(1337,1108009767241474203),(1338,13209264933140576059430),(1339,170428463489062),(1340,1139514621251829917),(1341,136903627784342),(1342,1603336999258325045),(1343,38387896215219308503482400),(1344,1144009973602369678),(1345,8560329699925943435414),(1346,125358352932996),(1347,3514711),(1350,1013430876330582176),(1351,1148557009711120609),(1352,170432825565222),(1353,9335160511064878760114),(1354,12544222866021097578525),(1356,436900847075967008),(1357,1531274456545656883),(1358,1540282755446382662),(1359,8117526762517664342163),(1360,279252317310812180),(1361,135254628819094),(1362,4612235510914550038560),(1363,9445818464106941382829),(1364,9445881522749001547966),(1365,11879637126),(1366,1148555905367113890),(1367,176480005865580),(1368,21475098641),(1369,162735304523784),(1370,508960088904744968),(1371,423386199231971335),(1372,1711436586065731629),(1373,3514697),(1374,2695465),(1375,360326456318148616),(1376,1531279404817883218),(1377,1819630178902294560),(1378,14021056788618216644628),(1379,1918587497101152796676),(1380,8301994213702737592477),(1381,1026919676791791668),(1383,15385147574503101579341),(1384,1531305793096949828),(1385,1477242806694625288),(1386,3579082725450399875080),(1387,1044961022798503973),(1388,1153061709319946430),(1389,24092909621),(1390,1148555360443678783),(1391,940942028867029695485570678852),(1392,851279847053607069),(1393,176480005750876),(1394,14021056788618216644676),(1395,1878069770264944708),(1396,68010121088617062100770900),(1397,34156139337732942207516704),(1398,34155881083315910609518624),(1399,1477236208819634246),(1400,9482747975546707083364),(1401,1157565308677881968),(1402,1157562001888608368),(1403,202317723697249),(1404,1126020867820241053),(1405,42540468506036745328135733324925010076),(1406,34155733486841473364394004),(1407,139104932995303),(1408,1333127618887065638),(1409,454900949920948272),(1410,3481929),(1411,1144046262788087982),(1412,113810192171143),(1413,9408979012003527106710),(1414,9224227824150620029085),(1415,9335097462319832473764),(1416,572019278640160788),(1417,1076487318427402390),(1418,309519165997544756919495245870),(1419,12544222866021097775172),(1420,7600779218981177393286),(1421,6288156113757567189795192640692274),(1422,279807395833728110513388732462),(1424,139654687866932),(1425,1148553160883396798),(1426,2695489),(1427,117661570228358),(1428,170427859386390),(1429,117112081981461),(1430,4612172462718655832146),(1431,8560320698775009263749),(1432,69827377725472),(1433,3800484190578844942344),(1435,74357719601440902302318798),(1436,208915598639155),(1437,1878069769794920477),(1438,1031445275242299525),(1439,7748434238013413949587),(1440,140204243271867),(1441,8892267488468502978696),(1442,169333045501972),(1443,1927609366165757972),(1444,14093884496544566927454),(1445,594278926303732229409510375560),(1447,3579082725449997352992),(1448,12544348966810663952413),(1449,936835043887792261),(1450,38386973832974677473402909),(1451,77380587629359780612186260),(1452,463918595878404103),(1453,7674566190327676371077),(1454,7674732831760427630725),(1456,1121528813937500375),(1458,138549270642716),(1459,436899746758918176),(1460,594278926303732231058777817224),(1461,1121523316177813670),(1462,66497856833787026402869393),(1463,631419243840446821342454792354),(1464,1031441426817859781),(1465,140202431144134),(1466,1153060607123431581),(1468,633901470742767156836615946396),(1469,62129655283729),(1470,66497856833789775383339156),(1471,314470321470415540720478142508),(1472,1860043277261791270),(1474,7047444454062500708488),(1475,34156213174254881468710950),(1476,9335047913926496256052),(1477,3800443658184345960468),(1478,9445872513899338244253),(1479,13208440781556264263750),(1480,1153054010859184288),(1481,9445746390018416705693),(1482,1153045214363123869),(1483,9076870067985174544455),(1484,9076838540034976899143),(1486,120960574963845),(1487,562164084513662868524595288495664320888836),(1488,12819161239),(1489,9445872513900143747260),(1490,8855473099851636269140),(1491,1035945576267300947),(1492,1080981565830127687),(1493,117112082825397),(1494,37783433377477284535599152),(1495,9445881518900173889726),(1496,118211795779765),(1497,38388006967749041380261936),(1498,1144046256412147761),(1499,77380587498746594251612308),(1500,1711436586065502237),(1501,4685968442362444513312),(1502,4058747622506614882342),(1503,3099179116718851145732),(1504,16107307057),(1505,1477242806694608904),(1506,66497856797758229383905413),(1507,1612345298226176038),(1508,131953275027621),(1509,208915733127260),(1510,1080989264558981169),(1511,4685981958111276548134),(1513,9076838540037124833391),(1514,959382179284066437),(1515,140752589160541),(1516,1720444885033402430),(1517,76472675441733133644497041),(1518,1153061709118619711),(1519,1130533264211607716),(1520,9445881518895878471842),(1522,563012082002665504),(1524,1612358493171146853),(1525,123314603042287727034376258),(1527,196819964190821),(1528,9408654724793481052317),(1529,21475762208),(1531,4612235510914549547037),(1532,968371786755506323),(1533,118209647976595),(1534,9445746396615687274524),(1535,77078319285482021289984190),(1536,4685909893919564873760),(1537,170430141284371),(1538,1531277205727518788),(1539,12987079838376621506589),(1540,1153061709319692478),(1541,1823994134176800772),(1542,855771900198133895),(1543,8265132254046882660448),(1544,69826572099604),(1545,196819494387782),(1546,196819494412358),(1548,162730942447633),(1549,8560320698773868544132),(1552,22079209504),(1553,170432557203494),(1554,7674566190327542120583),(1555,170430141186055),(1556,1144034165945630846),(1557,1076480171736342663),(1558,62871706577752443080212613),(1560,8560320690527531335812),(1561,25503432811),(1562,564567156693471044646867304605),(1563,208915598762076),(1564,208915598639163),(1565,1148555359906619582),(1566,136353871487108),(1567,139104395993301),(1568,626467786025566783427774414980),(1569,307042983687519092713074475052),(1570,1032519071120181582840877195332),(1571,1148557009711145198),(1572,126041880880083519335211044),(1573,1396143375564267558),(1574,123314344747336099095494722),(1575,1612345298024325127),(1576,13208332683066888069164),(1577,108211847827263496127111200),(1578,170437120507942),(1579,77380661380308928101482672),(1580,1603340847884836932),(1581,277332120402588641210264829996),(1582,122406174444905658178486278),(1583,65894242622850078675615876),(1584,176478528978997),(1585,1044961022799061125),(1587,14021128846213328445508),(1588,1477234009393643528),(1589,108312969494662),(1590,162730271219717),(1591,1026940575633997924),(1592,14020966716625668907040),(1593,1603338098971279413),(1594,9372085527155850346583),(1595,14429634631),(1596,454897650782060592),(1597,210015244632123),(1598,140754200355045),(1599,508962287391252530),(1600,1153045214430232657),(1601,8892262985418631422092),(1602,1148557009375428796),(1603,20670357557),(1604,222108462825521),(1605,1148557009375109293),(1607,572024229194088480),(1608,176474837794824),(1609,279249567726436360),(1610,216198623187435528),(1611,1148553160883462334),(1612,139104932864213),(1613,29058646048),(1615,1531292599561445461),(1616,1139547059999326365),(1617,1139540462862303419),(1618,136353871872132),(1619,1932097572630560800),(1620,1148557009375502556),(1621,463926291520061448),(1622,3099219652963989602310),(1623,1026937827122905220),(1624,594282856124500891624589729940),(1625,5192923328738667914020240177209492),(1626,9445872508951535780027),(1627,77380587593326032367927453),(1628,107606942186586264648056868),(1629,4686035998008270356512),(1630,1026940575633998021),(1631,8412697199442405212308),(1633,2941239),(1634,122408425186410819356295234),(1635,572008833883791398),(1636,1914256897696636981),(1637,1535794549719973938),(1638,9224480046622621474994),(1639,463926291654377480),(1640,1148557009912430780),(1642,13577366650332836921392),(1643,9408965512752537329854),(1644,1080987069898653895),(1645,12987070831177568526368),(1646,1585335794821480477),(1647,1535784102480298022),(1648,9445881518900173586555),(1650,1878060425020194884),(1651,1080983771162443888),(1652,34088216297494),(1653,3992296225733422046823792736168137992673001492),(1654,9076843046387410583686),(1655,1076465321214787637),(1656,194067023839240),(1657,626467786025566783427774414983),(1658,77380587593335930254500013),(1659,29319919527918515347783700),(1660,77380661420849021933371598),(1661,1391662868231528468),(1662,1148554810351706214),(1663,1144052860663341242),(1664,1040449722295435396),(1666,66498484090639526938181777),(1667,9445881522748665798861),(1668,69825901371479),(1669,140204444623080),(1670,12987985061900917964832),(1671,1603350193599430733),(1672,139102651064477),(1673,130307430326404),(1674,1139534415078768836),(1676,1396172512689307655),(1677,7674638256168252850309),(1678,9408961004756541432034),(1679,131407076188294),(1680,131407277514886),(1681,9335178533710866424028),(1682,1139534415078654100),(1683,9445872513900143747292),(1684,5192923331761425261500518847054021),(1685,1914091971422060592),(1686,15827720793143261036564),(1687,77380661420849021463355526),(1688,16510542034),(1689,8892375604549394137252),(1690,29319919527919614859411478),(1691,119687567256963715040862274),(1692,508966138031079441),(1693,135254359851155),(1694,136903627292819),(1695,196819494412375),(1696,1661881594988331040),(1697,34156213124709237045723168),(1698,62870636653085369849487496),(1699,9335178527112722612397),(1700,990912328840544404),(1701,1661888742552027174),(1702,1860047126156328998),(1703,8892375604550803300525),(1704,74357756494929049721421957),(1705,114861161295153132080775206),(1706,37782732329137192617812006),(1707,1121526065091354820),(1708,6161933176283358888070),(1709,1121527164602982497),(1710,140204713124030),(1712,9445872506202488479932),(1713,1616862093402554430),(1714,3099179117818564100100),(1715,1860034480363323414),(1716,57128128270896396512624776),(1717,1540347081171722327),(1718,29319919527921814218211350),(1719,4612122917624860639254),(1720,9224480049372071608498),(1721,20669964308),(1722,238057085599776),(1723,1139543212782297220),(1724,1585320401457348637),(1725,140754602025023),(1726,21476401329),(1727,1612420065151172678),(1728,9445881516149313994914),(1729,118780872923779590154469442),(1730,187470289715220),(1731,17181712604),(1732,12080947341),(1733,77077913146324988097437841),(1734,77380661420850671200813262),(1735,572025878662783014),(1736,140754603090095),(1738,1153061704084750486),(1739,15237906891035434999890),(1740,16846086279),(1741,9187523510829668032647),(1742,1013427027905642644),(1743,1153061709118578919),(1744,1139528917520588948),(1745,17114521813),(1746,72844237712862870622011528),(1747,140204444549345),(1748,1148550411634647238),(1749,72845455396146612939227281),(1751,77380144857966262831538351),(1752,135254628819079),(1754,140203907621072),(1755,9445746389467654258838),(1756,1387155418031472669),(1757,1040449725517054102),(1758,860291444757594268),(1759,1585320400316006429),(1760,77078097838972647616594086),(1761,9408924972660920205478),(1762,8707908163813707776172),(1763,175930383654944),(1764,9335178530960543547549),(1765,175928370511889),(1766,238047824592916),(1767,14430101639),(1768,140752589652125),(1769,9335137996365948010660),(1770,197370860421158),(1771,8117414157133615906949),(1772,71637304308265030409142420),(1773,197370861019174),(1774,1878068121400131637),(1775,1085491220020043936),(1776,226502952501284),(1778,120960574455955),(1779,87970997665813),(1780,1144032512986611838),(1781,22884556820),(1782,1153061706366836926),(1783,941340293386649748),(1784,21475221536),(1785,1540287703248683030),(1786,15101296848),(1787,123709018448029),(1788,3579082725450534092817),(1789,1135039063399170237),(1790,3800484190578643615766),(1791,76473265944715673285705885),(1792,15089819494550180372486),(1793,1878069770600489028),(1794,77380587633858430155210914),(1795,4237560836368527143661732561939059442133909510),(1796,8855432568010047725680),(1797,86321596006535),(1798,65893504545895159423975566),(1799,8449626711987856973988),(1800,9482747966750479745108),(1801,15385147558008279416877),(1802,131957436235919),(1803,1603336999258464292),(1804,170430141087763),(1805,13503584176538181550119),(1806,131951059804241),(1807,1139534415213011125),(1809,1153061709319692351),(1810,140204511649967),(1811,114861087508182335874703396),(1812,1148554810352263394),(1813,1657386792662081584),(1814,8560320698774942154901),(1815,77078097870491797090189462),(1816,1860047126156558374),(1817,193520556802065),(1818,131406002446470),(1819,131954080358574),(1820,162736915136548),(1821,163281033904164),(1822,170977615298596),(1825,1585320401457242144),(1826,1130524467044843668),(1827,1477242806963281925),(1829,1022644862607760090003017424928),(1830,21475205152),(1831,237503035449436),(1832,26296571781038489540403204),(1833,792315781208162599688567537696),(1834,1787976885251268612),(1835,69822545526806),(1836,15503909011),(1838,446468079699696563647250194224706793029698),(1839,29058646064),(1840,4686036006804967112752),(1841,1013429776952729733),(1842,626467786025566783427774414995),(1843,1022438075987951764),(1845,1139547611097530583),(1846,32038969473756369778688004),(1847,1612345298024448007),(1849,1026938368556441637),(1850,9371603594714238976126),(1851,140204713124078),(1852,38387564232374426289029168),(1853,14093884489946423287870),(1854,136905774579814),(1855,1008926177124515936),(1856,262470492037476332790507159556),(1857,222122824515616),(1858,1477234009930588228),(1859,1612349146650796070),(1860,1387164214124494868),(1861,8744747577974843482260),(1862,116010960257179),(1863,118208238616711),(1864,7933027782288854794372),(1865,169330495365149),(1866,103915929854108),(1867,72544109497576526230200526),(1868,119687567288493311217205314),(1869,130307229065376),(1870,71335183677958597782306964),(1871,9076870067985173766183),(1872,76170591758968490735272132),(1873,14093884498192760496190),(1874,117661570228361),(1875,1148550411634647206),(1876,1333121018596032520),(1877,9076870068535266394247),(1878,170431215026229),(1879,262470492369526738817313333252),(1880,14093884498193834369086),(1881,70126147105816983369056405),(1882,8707894651364685815941),(1883,1661881595122647120),(1884,27984830500),(1885,19932160053),(1886,463926293131092053),(1887,238051180134453),(1888,1477237308465479748),(1889,238718271262851080),(1890,55528894365704),(1891,9445881521099197178046),(1892,13577366650333441073200),(1893,170436315299878),(1895,981894132925939847),(1896,11678310551),(1897,1761478),(1898,60150036978055297937506438),(1899,30528956037008634526974032),(1900,1139534415213011140),(1901,1139534415213011077),(1902,15975308257630592942118),(1903,13577375657532226019376),(1906,3578947602616963858461),(1907,262474420603564631530274086916),(1908,1603338098971418677),(1909,1540300898462031959),(1910,1711436585126027349),(1911,15238406777398121447462),(1913,9445872500154369179808),(1917,572025879736934453),(1918,20871782462),(1919,56631627333685),(1920,126457663250575),(1921,169331569106994),(1923,162734499274760),(1926,107607384908447333017559072),(1928,202317723697232),(1929,21475762238),(1930,208915598770235),(1931,13429788191944442781740),(1932,175929444253741),(1933,12986944723789992796192),(1934,14647034586384019038212),(1936,945894393560868001294238400574),(1937,15385147574503235821645),(1938,93091199117336788429078534),(1939,990909025943101573),(1940,86321596080263),(1941,170435509993494),(1942,1612356293946564646),(1943,1585320401323032605),(1944,227056064118871),(1945,1585335794821341216),(1947,1441322309222047781),(1948,15976758422209103831069),(1949,119989023840511190087385094),(1951,2150185509078721687468452836917285),(1952,1657386791655301168),(1954,1148557009711014078),(1955,1711436584052170821),(1956,25502392427),(1957,169331569106964),(1958,508966136889983024),(1959,1153061709319823535),(1962,162730942308357),(1963,169328347815956),(1964,1333104526995357734),(1967,14093884491595489198127),(1968,7305658333200229924999),(1969,119688268305299409180672066),(1971,175925081989143),(1972,66497561474192870334038068),(1975,196819964190790),(1976,1085497268072390852),(1980,631424986976148929154229993622),(1981,32039855025580842439712786),(1982,981897982156111924),(1983,222108462866476),(1984,1878056576125411410),(1986,1135026966690889852),(1987,1035947774888738918),(1988,9408979013656687059101),(1989,1153061708850118883),(1991,9408979020803512639650),(1994,59243416400319521383055493),(1995,14020912673430140526628),(1996,188022327492615),(1997,77380661375772338494374038),(2002,140754602672239),(2004,10804756496),(2006,13134644792563807584292),(2007,783720904035377307),(2009,981897982155915292),(2010,462804624196584106184806590227570263031828),(2011,110628150043578852197384245),(2012,9371648620262064889941),(2013,13577312601638340788271),(2014,32039855016569794759639046),(2015,6896281735733863701920082846433286),(2016,15385048483766427336781),(2017,139648111247486),(2018,63473212919793457863606151971569352748),(2020,5152341178370962201361576002699430),(2021,5111761501465224958596606862622853),(2023,16644235396),(2025,1117016417478754461),(2026,1117016417277452433),(2030,4612194980716792684626),(2032,4169419077552741957661),(2033,1026903737162039396),(2034,76171182117838041390612644),(2035,2150175607069896720337864199553028),(2036,77380587633869427754934492),(2038,3023169),(2043,1013431426018943123),(2044,202864056467488),(2045,810727104273874977),(2046,4685981954812272042052),(2047,9150657044827889516646),(2049,623994323909329235074583462020),(2051,9445881521099868348518),(2052,1148557008704381135),(2054,3984951637365872042066),(2055,74357830281905344559440047),(2057,9335065932723052249140),(2063,2535563671855448907461402672087084),(2065,562996688168853533),(2066,9150670551779823460556),(2067,9445818456959310471328),(2068,8117553768722064375948),(2069,4612194980717128228946),(2073,2150175606465360032561456377667590),(2075,1153060607928565917),(2077,628948804444721803116825395297),(2078,9371648620261259255829),(2079,116561924366471),(2080,59380540940341),(2081,30528513261094473681895444),(2083,4990062092083231716573771790172182),(2084,170432825974837),(2087,180326417072145),(2088,1121528814003601508),(2089,1477242806694625297),(2092,74357756494929049721421958),(2093,1914091971422199856),(2097,837764099563708551),(2098,1116978476005171285),(2099,21103786620225480697445307646606786604),(2100,74357498236005667501695111),(2101,170980971159605),(2103,8892407130847169839230),(2109,614084758006532751171349880980),(2110,69825901404213),(2112,69825296908320),(2113,9335174033410109513908),(2114,98967590576263),(2115,8707908163813707776177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749243 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd344e083d906e5 0x1ad4318856b00d2 0x3dfc3268651064a 0x6f40df814d0f96) (w 0x2744391829b0622 0x1f9435987111262 0x368c45c85c10e8a 0x37c06a80db114e)) (q (w 0xbdc141800501a6 0x232c13788cf05e6 0xea473f49238e0a 0x18441e785190a36) (w 0x256455184510316 0x6fc0d688b90232 0x233c1418005037a 0x1c461641ad9196))) (q (q (w 0x83c13d8e971cfe 0x25c02e83cf0f16 0x62c30884191d1a 0x25645518451030e) (w 0x19423c5cda70232 0x3dfc2b68225029e 0xbc400281ad0d6a 0x1c1446782f305ee)) (q (w 0x1f9438189310e12 0x1c94188818f0e1a 0xa0c491829d13a2 0x1dc112414f84de) (w 0x45c60640778ada 0x11c424788a7181e 0x860108202835b 0x6b4326813302aa)))) (q (q (q (w 0x70c03b8f7f0db2 0x233c178814f003e 0x1c2c37087090d56 0x200c0c7870d0fca) (w 0x274439283110322 0x9bc1418923053a 0x45c0c340779b4e 0x355c28c8c6b029f)) (q (w 0x1944466856309f6 0x3864097814903ca 0x309c03b80bd0186 0x644401878b1172) (w 0x1c943f28311031e 0x1c2c4e8870d1262 0x232c491829d0e06 0x235c469826f0e0a))) (q (q (w 0xa0c31286911b4e 0xbe451482f1122a 0x1dda03bc629028e 0x4bc45b833d029e) (w 0x1b844f681550856 0xc06a8079168e 0xe19281a1017a 0x55403c81c30041)) (q (w 0x2d1c38486e10d56 0x125421b4021853a 0x37c45b89cd0826 0xc099802101a6) (w 0x38c438140038bee 0x23cc14d81e5061a 0xa0c28f8d57037a 0xffc24a84ea8043))))) (q (q (q (q (w 0x1aec45b8337139a 0x8400180a30322 0x17d43188b150766 0x68414180050c9a) (w 0x158c38288e704de 0xe484856b0ada 0x4840768e750315 0x104c275843707fe)) (q (w 0x68419b833d139a 0x145c30884348043 0x2c5445b83b30042 0x14238847d091e) (w 0x34c203cc5631212 0x1acc28c88c90c22 0x1c3414d829d037a 0x1e400187e50e32))) (q (q (w 0x15b47bf86c90db2 0xbc414180050ac6 0x239c48082f305ee 0xe17c89090e0a) (w 0x232403cc1191021 0xa7445b86b30187 0x1438c870d1b72 0x4ce17c89010506)) (q (w 0x27043e583b30041 0xa740de81bf01a6 0x52648080050536 0x53e21e8eb30869) (w 0x203c0a786eb0041 0x274439283110322 0x11f424788b70292 0x1f9432884710922)))) (q (q (q (w 0x1c1447380030266 0x1a740d0890904de 0x28a403b88d9121e 0xbc417c82f705e6) (w 0x18a43128283028e 0x1bc2001c9150582 0x24cc328402184de 0x6f427a851880ef)) (q (w 0x1aac3d081fd0a4a 0x51e1cc85728267 0x5260fe8ee70535 0x14e429b806303dd) (w 0x70c19689da829f 0x6b63478a3082ab 0x361a112cfed0b99 0x96418246b3892e))) (q (q (w 0x6e40dd86168d77 0x219402788668373 0x1b861958c588db3 0x5cc0b88039011d) (w 0x230402788ae8073 0x5ce3088540811f 0x2a3a375c623089e 0x5c1b1478b8c42)) (q (w 0xc7476c4923878e 0x22bc00b801b071e 0x19c24cec3f71cc6 0x268a514c4c90b32) (w 0x3dfc67449a3893a 0x28f63108f449463 0x198c33086390d49 0x13ec2a285368cc7)))))) (q (q (q (q (q (w 0x18c7534a898c36 0x12941694a8b9b52 0xbba169c4ed13fe 0x1bfa177c163059a) (w 0xc842274a8f820a 0x19b43bb4a97863e 0x4fa566c5910b4e 0x28f43bb4b1f8d3a)) (q (w 0x2c0a51ec2f105f2 0x1d4c51e826f0656 0x26747794a3d8e0a 0x6ac27e8a3d0ea2) (w 0x1acc762806d0f52 0x1c1413787530d32 0x240a27ec74f0f06 0x29a23d4c2f90c5e))) (q (q (w 0x18b4325856310e2 0x9c61f4827090e3 0x15de1e187af0aed 0x1d2a3d7c5450a35) (w 0xefc2228885081a 0x24dc3bc856b125a 0xefe1f2862f0abe 0x9b40368a370405)) (q (w 0x18cc3188b14910b 0x26766a58e2a9207 0x157251bc839121d 0x306a51ec58b0bf6) (w 0x12641c74b038a92 0x211c2a28fe4871f 0x6d410686470e0a 0x265a106c8530376)))) (q (q (q (w 0x13f441d88430656 0x6e42a284110e9e 0x83442d8639011a 0x212c67e885304de) (w 0xb043c6861d0376 0x6e600c800f002a 0x39dc27ecd2108a1 0x20ee00a808d0232)) (q (w 0x256430684fd0cfd 0x187421f8629140e 0x211a27ec015001e 0xe0438283410a36) (w 0x1144685836310a6 0x540078da30232 0x216c27e81bb036a 0x1e340dc85211076))) (q (q (w 0x5400780190582 0x3bec5b087828373 0x3c00a82c10f1a 0x7cc53444fd8032) (w 0x1fcc396870d0612 0x6417c8d8f159a 0x212c3178015001e 0x14e45838b1f1086)) (q (w 0x6ec0db884b0a7a 0x7ce42f861d0426 0x210c41dc1e51b1d 0xb043c681f309fa) (w 0x217c00a800f0032 0x41f43a741f38372 0x6477d87830a92 0x83227ec015001e))))) (q (q (q (q (w 0x13f627e884b0a8e 0x7cc27e82c11061 0x1e320f9c1b910be 0x214c13782c1106e) (w 0x13f600c8015001e 0x84c0db903b16d5 0x3ab428687fa932f 0xf944cb87890b26)) (q (w 0xbe400a800f0032 0x14a2286c85310be 0x1e843e082010f26 0x79475687150d56) (w 0x1a6463e87890b26 0x13f4423850d1086 0x217c17c885304de 0x5400782c10f1a))) (q (q (w 0x3bfc3a744fd8032 0x39ac57f85490f12 0x216c160878d09fa 0x6e442f82f903e6) (w 0x6e600a800f0032 0x7ce7568cc31a7d 0x1e94086806b0b81 0x37f459982f705e6)) (q (w 0xa0c0f281f31a7e 0x1e340dc883f109a 0x6400780150582 0x14e42d48b2689fb) (w 0x186c2a3853d0a1b 0x6ec0db84fd1096 0x13f600a88570372 0x5430d850d16d5)))) (q (q (q (w 0x14360dd8549036e 0x1a7442f8d091085 0x1e4e2a4862b1a16 0x18bc3258ebf0fc9) (w 0x1e4c30c885f05f2 0x15e442d850d0f12 0x211c2a485190ac6 0x20fc0dd81b509fa)) (q (w 0x215c160878d0372 0x6d600c800f002a 0x1c643d087f30475 0xbe40f28ead0e2a) (w 0xb043c684fd8b26 0x214c00c800f002a 0x3ab2286c857036a 0x215c160878d13d2))) (q (q (w 0x54007801904de 0xb623c9c1b510a6 0xfb40e186fb1caa 0x20d4376870303fa) (w 0xbdc0f28283109a 0x14a24cbc34b05e6 0x27a61a589ef1f4a 0x2c545cf84851759)) (q (w 0x244455a84c100d6 0x17d42fd884307ca 0x14a429386930b2a 0x24b44f789e91c32) (w 0x216c1a589971262 0xbc417b82f31aba 0x20d40f2826f0f26 0x20fc0da8853109a))))))) (q (q (q (q (q (q (w 0x1e3428687770372 0x3c00c88570582 0x2347e4450d802a 0x1d4411f854516d6) (w 0x186c106885b009e 0x1e340da850d1096 0x215c0dc883f0582 0x6410981bb036e)) (q (w 0x1d7a00ac015001e 0xfdc6fb41b58af2 0x6e6254838e836f 0x29520ddc96f099d) (w 0x11c4328420d80d2 0x84e1928503087a 0x2e8a1c7c5850a39 0x32c2267c6390d1a))) (q (q (w 0x12cc64286610b0a 0x36407080088a1b 0xf4471740098506 0x1e4e0c58621079e) (w 0x3cea088c40b0221 0xf3c0c2483581b2 0xd8a421c4511632 0x3fe4715484b878e)) (q (w 0xc9c2b5891e909b 0x1c0c664870890a7 0x265e252843c92df 0x2dac29c8da7160d) (w 0x13b24f4c61b0a8a 0x18fc6c64acd8742 0x2cd624a84ec9667 0x1152547c4a5151d)))) (q (q (q (w 0x2d1e00a8321063e 0x281c5a3861d1135 0x11e43264b47887e 0x2d7e2c88e76969b) (w 0x214a5b1c2831275 0x9542dd48538916 0x137212ac53d0a6e 0x20c0b64b778902)) (q (w 0x2e6e25284349707 0x2a725cfc6931ba1 0xaca1dbc347076e 0x43c0868fbd0e82) (w 0x286c52b42b3880e 0x874358864d01c2 0x18c43bb86931f36 0xc4c39085bf0996))) (q (q (w 0x1e340f281a10506 0x230402787530582 0xe0c1c3838d168e 0x21c46c64741802a) (w 0x21c6349870d1266 0x3dbc3bb87a50f3a 0xc8c2df8595099a 0x31bc1a58521063a)) (q (w 0x1d4c160878d0e0a 0xe345a388c1009e 0x286e00a8383070e 0xc4c39087410565) (w 0x286c087834b0216 0xe1c1c18b471182 0x1dca3a0c015071a 0x1d0424584791df6))))) (q (q (q (q (w 0x1e3418987211436 0x39fc02787530582 0xe1c1c18b471182 0x1d923a0c015071a) (w 0x110c3bb876d10e2 0x1c146378741078a 0x101c18e83230b7e 0x13c3a982c10f1a)) (q (w 0x230473f834b0a42 0xe341c18387168e 0x163428e43c5802a 0x8bc5be474183aa) (w 0x286e745851d10e3 0xd2c18987210565 0x120452d84c1098a 0x2304203804f0ea6))) (q (q (w 0xe341c18387168e 0x1d4a1e2c3c5002a 0x23040278b7d8e0a 0xe341c18387168e) (w 0xb043c68bd1802a 0x31bc2a28a5897c7 0x16fc1e2878917c6 0x2304027831d0646)) (q (w 0xe341c18387168e 0x6f43e143c5802a 0x38450d814908e2 0xc440c78ceb01a6) (w 0x1e845a88fb304de 0x1bdc38689891266 0x1db43b287690e5a 0x1d041a58df3043a)))) (q (q (q (w 0x16fc52c85450f12 0xc7418987210646 0x1d4c160878d080e 0xe1c5a388c1009e) (w 0xf1400a838d0706 0x5245e8874e8293 0x25c20a4c2c10f1a 0x1c84090812712fa)) (q (w 0x1d0410781430872 0x1d4c00e870518de 0xb0468a83870f1a 0xe342df83230706) (w 0xc840a487511736 0x2df200ec015063a 0x9542a2874f020e 0x1ddc2a687890c36))) (q (q (w 0x1e3418f83230b7e 0x23040a487510582 0xe1c00e8e7f168e 0xc4e00a838d0706) (w 0xc8418e86471d41 0xe0c0a48751003a 0x357200ec015071a 0x1d4c31c86170602)) (q (w 0xb041898619003a 0x226c00a83210646 0x5260d08b08803b 0x3b02180c63f1999) (w 0xc4e203842514de 0x40321e2c68f0d65 0x1c8632485f70bea 0x1d0607580fb0f0d)))))) (q (q (q (q (q (w 0x1d46038806f0f0d 0x1f0e3288a2f17e5 0x144e06685130871 0x3c0a4b8c9331f2d) (w 0x25f64e889331672 0x25c2537c1951561 0x17d4326497193a2 0x24cc4f78d529563)) (q (w 0x79410086ef0dda 0x239c63e88f30696 0x11c4251890f1d8a 0x203c5da806d09da) (w 0xfc41fb8c289673 0x21e459c80c296a3 0x243a061cb510582 0x213a59cc04f0902))) (q (q (w 0x34a4315484f96ae 0x253c303860d0752 0x32e25bec437087a 0x1e6a5cdc989124a) (w 0x8cc0d74bd186b2 0x38aa0d7c20b044e 0x13dc3794be384de 0x2c8448646f383ca)) (q (w 0x24241378ec29643 0x2fcc57a4be78d3a 0x2ca60f28b2897db 0x6ba383c0430e0d) (w 0xfcc05941af8a92 0x28cc0084bf58132 0x2ec1e580b0981f 0x306e0de8a68982f)))) (q (q (q (w 0x242460ec26f03f9 0x306c38486ab035e 0x6f463e88f303ca 0x6be14a81d503b6) (w 0x4b405880ed1ce9 0x203c71c8c1f833e 0x1c9415d8a6f0216 0x1c244e889310d56)) (q (w 0xa0c0f28a690e06 0x27345518ea4985b 0x4ac3b18b1319da 0x3ae43924c2f89f6) (w 0x30bc60f880f14de 0x18966ad86290c4a 0x1892426c26f1099 0x30b44798d571f86))) (q (q (w 0x89c1198231035e 0xa540de81db03aa 0x67c4a5880e83b7 0x2c6c4794625831e) (w 0x24c449684471be6 0x30b43818a68985b 0x1a8a616c2831a6a 0x203c25884af181e)) (q (w 0x134c0c98195105a 0x30b431289a0981f 0x181c2388629181e 0x23242098611080a) (w 0x268607e84390822 0x303e0f2834b05b1 0x85c616c705121d 0x4fc2a2890911ce))))) (q (q (q (q (w 0x4b40858c0f11e6 0x134c4d0862b0c4a 0x232430384710506 0x1c1c07e84390822) (w 0x76c01a80430076 0x1c1c0d741db837a 0x76c46c86990946 0x1b460f880e842f)) (q (w 0x89c1188be700ce 0x1c1c0ea81af1f86 0x76c46c8295037a 0xfbc06141af8506) (w 0x1294614800309e2 0x6840d784a1092a 0x24340ed88d9042e 0x13141eb87da8187))) (q (q (w 0x76e3f28650835f 0x30e45b80c31641 0x248a10bc20b0b75 0x13b427884950942) (w 0x18961e68450844f 0x33b2383cc7706dd 0x127400847dba0d2 0xd6422749a1895e)) (q (w 0x13dc48b4b218c46 0x307e250902697cf 0x319606280c902d9 0x1942642c3c10b45) (w 0x6641084c8d8ada 0x5bc17681748423 0x7d44bb812c85db 0xe4c19a4c9d80ce)))) (q (q (q (w 0x32c60c883108727 0x13a25f3c1c517cd 0x1eba65cc3ef0d3a 0x3e441647af89f6) (w 0x332624e84369983 0x3336141896f1e05 0x14d62a486970a69 0x265a669c33d1f29)) (q (w 0x3ce43bd499781f2 0xd845444ce38f0a 0x19b21b0c4fb1cfa 0x25744da844d0782) (w 0x1c8c01480d5009a 0x287c550893b0922 0xa0c5168b310616 0x752544c2f90c5e))) (q (q (w 0x1a5462b491d923a 0x371c66286fc98af 0x33ae08a845499d3 0x12ee1c083890975) (w 0x10da65dc4c71975 0x107c23884891356 0x340e19b8d9c99fb 0x324a68ac2f91cc1)) (q (w 0x1fe468bc06d0322 0x3df46f683f105e2 0x27f427684a1092a 0x6841378d1510f2) (w 0x348663e886d03ca 0x13b41f784951ef9 0x34844398c1f09e2 0x20540d08647122a)))))))) (q (q (q (q (q (q (q (w 0x7946a687229a43 0x21b418385910696 0x367c5ee867f10ce 0x2cc443c861912b2) (w 0x126440a819104da 0x1fe443b846708ca 0xfbc1fd90131efa 0x684276847107ea)) (q (w 0x13b21fdc1a109e2 0x6846908bdd894a 0x1ef2690cc9910ee 0xf54788807780ee) (w 0x34a6435856513fa 0x21cc64c88771a42 0x34a44394d4b87f6 0xfc47be4d2987f6))) (q (q (w 0x35ec3fd4d4d87ee 0x1bdc39487c70612 0x9bc03682010d56 0x1fe45ca8d4c9aa7) (w 0xf5468a88791aa6 0x31f443681e504de 0x2cca6a6c1a709e2 0x353425e8b338712)) (q (w 0x34844fe84ed0742 0x15244398c7d0342 0x345443c4d218c8e 0x31f4436826f1a42) (w 0x1b6268ac54910e6 0x345464cc8771932 0x13c442584509a43 0xbe44ec4d4d9b9e)))) (q (q (q (w 0x161432d89670c5a 0x276643b90131efa 0x48c6a9c3c708a1 0x15826afc4ed09d2) (w 0x6ac43c87f900da 0x18946a6878b031e 0x464439826f10da 0x9bc69086b313b2)) (q (w 0x15244398d1510ee 0x1fca2b0cc7d10da 0x3ac45e782ff1dba 0x21841fd887304de) (w 0x31f443681e510de 0xbe4315861d10ce 0x32642b08da710f2 0xbfe2b0862b0c3a))) (q (q (w 0x164c0f28e87144d 0x1fcc38c87ed0f3e 0x21dc2b0c2f91d62 0x21cc34988790d32) (w 0xbb24ecc2ff0d3a 0x22e045833b1436 0x3df42548d0101ea 0x69c27d88311546)) (q (w 0x366c67683590232 0x24542a284fb0c36 0xbfc34c89d910da 0x1634105814e9437) (w 0x31ac5938519079a 0x13ec3ed806114b2 0x12a40454c99801a 0x3192045c4fb1932))))) (q (q (q (q (w 0x14641d487471bf6 0x1e34064891d0f5e 0x1f6c09080610116 0x151427d861b0d3a) (w 0x27644368915034e 0x22e50d82ff0d32 0x33b45938ac90681 0x3e41a040c98ec6)) (q (w 0x1a7452c80c9025a 0x69c2a284fb0c36 0x1a644ec886d122a 0x3260458a1b05fe) (w 0x3714031820b13d1 0x13ec2a283a9164e 0x249c6ab491d8702 0x3241c08255123a))) (q (q (w 0x186c17f86930d3a 0x276443684fb0a8a 0x318c09640c99436 0x69c04580c901ea) (w 0x21b42a284fb122a 0x22e17f869913b2 0x9bc064c7a910ed 0x258443c88730d32)) (q (w 0x22c4358da7163e 0x2476524837285ff 0x21cc493c69d07f5 0x27a65938cec93b3) (w 0x11250dcd6317dd 0x249c4444ac9824e 0x22c43582f91436 0x21e431782ff10da)))) (q (q (q (w 0x128c5ce42ff9b4e 0x18ac303861d0db2 0xbfe17f88770d32 0x249e43381070db1) (w 0xe8c279812b1591 0x196c0eb83a90762 0x183469841d78cbe 0x75c17f86270cbf)) (q (w 0x249c6af86b31efa 0x75e43b808b0d32 0xd141ac8ccf10d9 0x1fe4228826d00da) (w 0x3b4a313c1ab0246 0x189c2788ac9878e 0x75c25190130db2 0x22c43588770d32))) (q (q (w 0xbfc3148d2883af 0x189e238808b03ae 0x1f0a571cae31961 0x69c40a848f031e) (w 0x319613787a898c7 0x32660eb808b10d6 0x21e24b9c69312e5 0xce47be89730f52)) (q (w 0x3f421e826f0826 0x189c0eb886b173a 0x16fc17f808b0a96 0x14142fd894885ff) (w 0x18bc51587df0ed6 0x25ce34984ec8ed7 0x21946318c9910f2 0x21ac2b2862705fe)))))) (q (q (q (q (q (w 0x75e4ec81d70116 0x1874306812308a5 0x13b404586d9072a 0x123c57142ff89d2) (w 0x9cc17f88770aca 0x6ac0d387f9102a 0x21cc045886b09da 0x34a443b42ff90ca)) (q (w 0xe5617f84710116 0x152c3c684191641 0x1b6430e8dcf0c56 0x22c17f83952026) (w 0x11c46a541d783ae 0x75e1fd81d71b0e 0x22c43586990191 0x21cc349887904de))) (q (q (w 0x2452064c1d70d3a 0x37e20ebc49b093a 0x2d6c3fc819507ce 0xbfe1a283cf078e) (w 0xe560ca806d15a9 0x356435185b10801 0xf9c1ca43fb9466 0x8fc1fd87f9072b)) (q (w 0x464238886910ce 0xcf401e8f7d05fe 0x33423881d7064a 0x3244348b9d0872) (w 0x49431583550016 0xe2a0ebc61b0246 0x184420887db1c6a 0x186c064886903ae)))) (q (q (q (w 0x1fe20ebc3550016 0xf1c25d8b531a72 0x11c40058b27079e 0x21dc2b280c910d2) (w 0x151c439854510d6 0xefe26383be85ff 0x186c2a08ba10d11 0x164403b85c687f7)) (q (w 0xbfc1df887907f6 0x184411f88770aca 0x14c421c88670c1a 0x7c085886f10c2) (w 0xf942a2886b06aa 0x21a40eb854710e6 0x339203bc4710192 0x171c4b187bd0bea))) (q (q (w 0x119c0bc42ff8aca 0xce430d8cbf07fa 0x21e4217803d006e 0x42c1aa801f077e) (w 0x2dec3fc886110de 0x21dc17f85910aca 0x11c403b8325047e 0x21cc064886907ca)) (q (w 0x75c2a2886b0a8e 0xfee7c5854082f3 0x12ec0d286291ab2 0xdc005861b02f2) (w 0x7c1df8879007a 0x2184437810b06aa 0x16442b28b7b0ff2 0x219c11f887705fe))))) (q (q (q (q (w 0xf942388077064a 0x151c43980c910d2 0x5e60eb854510d6 0x33641e78b530975) (w 0x2dec3fc8179164e 0x219c11f88770aca 0x1514435800b0192 0xc940eb854710e6)) (q (w 0x4641aa80770672 0x24944998c6680ef 0x131c222876502f3 0x359c39d423f8aca) (w 0x2e842a0834506de 0x8fc43c85b10d12 0xc9419c88771efa 0x1014308841310ce))) (q (q (w 0x1bfc21e89270c1a 0x21cc1f28077086e 0x75c2a2854710d6 0x324434861b06aa) (w 0x376c50d40778216 0x7942c98be905f2 0x2fbc72f87a483af 0x388c43c8b5f04de)) (q (w 0x41a11fc8790d16 0x267217fc87709fe 0xd560f2826f16be 0x21b406488691102) (w 0x1a2c17f886b18fa 0x41c43342ff90ee 0x3da21dfc8771b46 0xefc27f866505fe)))) (q (q (q (w 0x2e8a25dcda310ce 0xbfc439854915f6 0x12ec2588b8915b2 0x21dc34586390c32) (w 0xbfe1df8da310ce 0x355c28f85491b19 0x350a1dfc381074e 0x15142dc44bb84de)) (q (w 0x12dc1c4862b0a92 0x18e42698619077e 0x51474a8e770d16 0xbfc668866512ce) (w 0x16dc73b43bf90ee 0x2e3453c849f1efa 0x259c66883bf102a 0x1a2c31c86651062))) (q (q (w 0x9645f043bf90ee 0x20c42c38d5d1cee 0x12de43b868b0c32 0x39dc16582590435) (w 0x33441df822f1aba 0xefe25b88771062 0x22e1df808b10d1 0x8fc436852d1da5)) (q (w 0x186434586d90c56 0x199417f808b10d6 0x8fe43988771cee 0x262415b85ff1581) (w 0x2fbc3d2879d0e32 0x39dc436859103ca 0x219430c862b0a8e 0x11c4178808b10d6))))))) (q (q (q (q (q (q (w 0x1a2c41886391c0a 0x211417f8877047e 0x302443b82ff0db2 0x21dc34582ff0db2) (w 0x7946118a1a8117 0x8fe5f787a50e32 0xbfe17c81e5179d 0x21e42a6853510e5)) (q (w 0x10fc36c81070116 0x9bc73c43bf90ee 0x164434b82f910e6 0xefc4368d5b18fa) (w 0x22c43c84c7020e 0xefe43b843f0db2 0x340408f811d152d 0xefc08c8866823b))) (q (q (w 0x219c30e841108a6 0x22245f144b7877e 0x337c560452d90e6 0x14d443582f903ca) (w 0x12dc432848310ee 0x114c202886d102a 0x46422883450c3a 0xefc433808b10f2)) (q (w 0x22241f284ba8b73 0x22c43c85b910e6 0x12dc43284830326 0x8345e144bb902a) (w 0x3f847238567041b 0x29246ad886b1596 0x2bac3be85910b32 0xf9413784e51a86)))) (q (q (q (w 0x120c25d8aff10e6 0x20540c984b710ca 0x22c43c887710de 0x2b2c1068ac0896f) (w 0x8364358e4710de 0x83425dcd1110c9 0x29246ad886b0ace 0x1df42c885991312)) (q (w 0x13946a18aeb0ef6 0x219c045887910ee 0x21cc1f284b7077e 0x2b2c1f28706841b) (w 0x2b0420284528b73 0x21ac2dc873d1312 0x219c30e85911ab6 0x19546eb45b9877e))) (q (q (w 0x13ec2a2811d0cae 0xc945658c7d1aae 0x1fec3df8a490e0e 0x344408c88650b72) (w 0x21dc418820d031e 0x12dc1df88670c3a 0x836439826f07ca 0xbe433884d7061d)) (q (w 0x1f1c3dd872d12ba 0xf9404588790ff6 0x1a41ab45b984de 0xf945778bc306af) (w 0x3c444e18b1c8c4f 0x1cec55d895d0f8a 0x2b2c37c87370c4e 0x3444432847308fe))))) (q (q (q (q (w 0x21dc437886109ae 0x21e425b83bf10ce 0x195e43583e50116 0x1dfc2718669061d) (w 0x19a63a28b050e5a 0x2b2c37c87370c4d 0x21bc430847308fe 0x195c33484bb10d6)) (q (w 0x16442cd85991ab6 0x21e443b820d0b72 0x12dc1df88670116 0x21cc13783e50a42) (w 0x29d2106c87715fe 0x3dba25dc7190f3e 0x219c08c8451068a 0x27bc106886d077e))) (q (q (w 0x14d4444852d0f76 0x22c43c820d10ee 0x21b40eb88788a5b 0x834045887310d6) (w 0x3c3462141d78a5a 0x3c1c60286e118a6 0x262449289ef0efe 0x1cf439d8b050dee)) (q (w 0x1e3a29ac4f70e8a 0x29544e08505058a 0x71c1ee85c5069e 0x32ac10f837906ea) (w 0x79427b8c930a6a 0xb161458a2c843f 0x1adc0718c4d13d5 0x21bc430836b058a)))) (q (q (q (w 0x149c64d87a4858b 0x87c0358069058a 0x13dc43788611802 0x8fc2ce859f03ca) (w 0x11fc52a421f85f2 0x1c1a162c55d085a 0x1d7466f8b0506d6 0x1a409680d3058a)) (q (w 0x16740f2806700d6 0x8fe0c782f9047e 0x8fc22883450e85 0x2194565821f0232) (w 0x5144378d1103ca 0x13dc0458879096e 0x834436852d10d6 0xefc43381d70b7e))) (q (q (w 0x324434408b90ee 0x369a045c08b03af 0x11c4640420d8a92 0x8fe72a8e98843f) (w 0xe2a162ca6309b9 0x29ca1dfc619175e 0x12ec3f644b7819e 0x174225dc66d0fe6)) (q (w 0x18c555426984d2 0x17ca031c5370a72 0x314229452d819e 0x340406586168a6b) (w 0x104429a843708ce 0x2f42065c4fb0c46 0x15ec7b844678c46 0x32a2dcc9cd0b3f)))))) (q (q (q (q (q (w 0x36c41b145c5801a 0x2a2c59345f396e6 0x46455146279b52 0x19a64a0892a8caf) (w 0x19a236cc0c910e9 0x195a370c3c9078e 0x18743b746578c3a 0x18642c788788e0f)) (q (w 0x2b7415c47378116 0x27bc4ae8f208e87 0x313c68c476f8b26 0x16b43108c468f3f) (w 0x249e1938b16908b 0x3092233c54308cd 0xd5c1bc496380de 0xf5c26e435786de))) (q (q (w 0x179405d49678992 0x27667de84248bcb 0x2f524f5c35f1b75 0x3f47934a1b81fa) (w 0x20544d589ca9457 0x298e31184529467 0x29ce08c881110e9 0x57440880c5063d)) (q (w 0x47c4f540c58e0e 0x204624e8af882bb 0x33e253ac49d2051 0x1a346834a978c7e) (w 0x381412c8a509577 0x1bfa528c6390d06 0x3162088b9d018a 0x42256ac1a909d5)))) (q (q (q (w 0xbe46e54109823e 0x12ec2fa8b8695bb 0x242577c2f90b26 0x2be605a80b9034a) (w 0x2bee01e83ab0681 0xe4a58bc4c71c95 0x88c28181470e66 0x64c5fb4223805a)) (q (w 0x2d7e66b8b268e67 0x73c28c8237055d 0x7600e8782846f 0xe3a3c1c4171525) (w 0xe3e0e980110676 0x2a4e0e9833b0a39 0x230a5c4c4ad0cc1 0x73c7074ab39566))) (q (q (w 0x16c41808016971b 0x2e864e685168603 0x209c461840713ad 0x23124ebc8b1120e) (w 0x1eba5d1c8b3009e 0x13ec4e68ba10e7e 0xeac6ab473f8a8a 0x3f41c343b18762)) (q (w 0x9b46584baf81da 0x9041cb89c0979f 0x30e4188830b0ca2 0x6c40da424198e2) (w 0x31f20d8c5791ee2 0x15141b04bd18d3a 0x2f562ff8f9886c3 0x1a2250ec6211439))))) (q (q (q (q (w 0x2f8e31685f51afe 0x192a5f4c3591da5 0xdba110c3090442 0x12843eb4bf7865e) (w 0x28bc5e54c05892a 0x308e17c8309145f 0xd82623c1370311 0x6942f043618a42)) (q (w 0x2ede1d08bb68bc3 0x2d5a0d1c1a312fd 0x1a642884b578d32 0x1e6e2a1879a8a23) (w 0x33aa427c699109d 0x104c4084c538832 0x15de2a985769023 0x472081c10319a5))) (q (q (w 0x155462d411d8c46 0x318e00a8f9a98b7 0x6ba286c6390a19 0xcac5cd41af868e) (w 0x55607081549737 0x224a5c1951295 0x30dc1204009800a 0xbb411781748483)) (q (w 0x3a2c1764c379b12 0x18c2f64c678e8e 0x1a5431f8d9e98e3 0x2ab412485389903) (w 0xf4a64cc61f0c16 0x4400e4c9b87de 0x334e09c81351957 0x335e318845d0c99)))) (q (q (q (w 0x33961fa83ef18dd 0x33ae45d804f1151 0x2a62683c3dd1e35 0x1ad41418e131efe) (w 0x2624212802b1ca2 0x34d43bd810f021a 0x12042038cdb19ee 0x12ac17381748057)) (q (w 0x312e62581fc99b7 0x374267bc4a5173d 0xbe425d4d158932 0x348634784ec9a33) (w 0x3792694c69b1ac1 0xa5c63840f181e2 0x1d7c27d862303a6 0x2d8214bc5431ee2))) (q (q (w 0x2b342784b618a92 0x239c42488e4959b 0x40da5e6ceff179a 0x1442638c8ef0d32) (w 0xfbc449884f02ca 0x20f463886b31f0e 0x13c45588ef0d32 0x12ac34c87cd117a)) (q (w 0x3664448451191de 0x20f630686030702 0x26bc2758ac91f0d 0x224628884ab033a) (w 0x26b47478d9902b5 0x3b4c08c884b00ba 0x6742888df71d36 0xe4c1ba415b9122))))))))) (q (q (q (q (q (q (q (q (w 0x42c594439386ee 0x22460cc839c8a23 0x13b431f83a11f09 0x243c30c89fd0d06) (w 0x68417882f91b6e 0x3ab42a088f09653 0x18fc7c283c9078e 0xa72638c6190c16)) (q (w 0x37bc45a80d319f6 0xf247c289ff092a 0x11c41d08c710cfe 0xa0c30c89fd09da) (w 0x2ca453b81dd0342 0x2ca6160808a93ff 0x4b4169800d00e5 0x36dc0a48baf030a))) (q (q (w 0xe847c283cb07e2 0x216c0d08b3509da 0xf2e32b8f8485a7 0x13b427883a10dc2) (w 0x13c242dc1a10d26 0x37c5504c718dc2 0xa0c0c781a71056 0x34e676288e499f7)) (q (w 0x7941a5827d1221 0x31fc4834d4b880e 0xbe40f988f1163e 0xfbc4834c7f8506) (w 0x14a425085931f0a 0x1e8459a84f109da 0xd2c75687150342 0x239463e88f103ca)))) (q (q (q (w 0xbe4269800318fe 0x23c26a6c2c110ee 0x146429b88e503e6 0x3e1463383c70792) (w 0x1844209869d0c52 0x13ac276839f0c0e 0x12944cb8437186e 0x21dc6a681a701f2)) (q (w 0x7ce45a82f90582 0x33b406987631c15 0x186c27d85451f6a 0x23c426584cd068a) (w 0x23f4372891b088e 0x14de4158407113a 0x1d8c4d68a1319d9 0x186c27d85450a5a))) (q (q (w 0x2c147de83748a5b 0x352c50787150996 0x14b4478834b1d5a 0x37c096882b00ce) (w 0x199421f88fd01a6 0x21dc14189d5083e 0x14b6086810b080e 0x283c66f84cb1f7d)) (q (w 0x101c0f2834b1a96 0x29641d18df48dcb 0x255419284711aae 0x13ec5e885450852) (w 0x14b437288f11bd6 0xa0c4ea88fd021a 0x23940d0840710ee 0x2a1c6dc85368a5b))))) (q (q (q (q (w 0x1c4438b89d11312 0x134c472852d0b86 0xb0443b828305f2 0x7cc160887718fe) (w 0x1c443e78b2883e7 0xbc46f6452d8656 0x12a415c8f850a6f 0x20ac276810b1a2a)) (q (w 0x37c4fe81a113fe 0x2ca414181c513b6 0x101c0f9890f0d26 0x27fa296c52d0656) (w 0x14463498b290a22 0x11c40338de7084d 0x262435584ed0402 0x9bc38887150342))) (q (q (w 0x303c48385110216 0xa0c478854903ca 0x23945948c7d1b4e 0x243c34984070a5a) (w 0x33dc169452d83e6 0x14b445a42d393fa 0x16444a042d385a6 0x22d4294833d0872)) (q (w 0x2394090852d0696 0x45c089875304a6 0x1aac0f28b2905a6 0x144628887150f42) (w 0x14b642d852d118d 0x31f4136806d1a71 0x144473188f1101a 0x45c0898b350ea6)))) (q (q (q (w 0x14b445a812313fa 0xb4c42d88c71652 0x3e12169c85b118e 0x195c56684f1078e) (w 0x231a288c1a11da6 0xb4c487852d83e6 0x17ec69642d38a22 0x3aa455e83728a23)) (q (w 0x145c03688e50d0e 0xfdc1cf8629101a 0xd147c286111d36 0x464769865714f6) (w 0xf542698a6d04de 0xdce56482d309ce 0xb4c34981f3121d 0x2ca41b981f3918e))) (q (q (w 0x7ce08c81f286e7 0x18740f98d3b0ea5 0x1b961ac88f089cf 0x1c5e6cd861113d5) (w 0x9bc57785630265 0x2394099c59303ca 0x23c4756907d0e2a 0x3a407a87530e2e)) (q (w 0x7cc09680030c52 0x1a4c48782f919f6 0x1c5e26982d314da 0x37dc6698bcd0dc9) (w 0xc31488430a36 0x139c0388037006a 0x3b4c53d80590c22 0xdcc34e889d0e2e)))))) (q (q (q (q (q (w 0x243c17c8cfb03e6 0x14b426982d30d26 0x2ca41698693121e 0x129437f852c83e7) (w 0x7cc45a800301f2 0x134c1698693121e 0x132c2668fbc83e7 0xdce593825485a7)) (q (w 0x139e09c849908dd 0x14b638c872d1e6d 0x62a372c1f31215 0x964593871780c2) (w 0x216e58383cd0136 0x33b41c0800b2005 0x2d9212ac4fb04aa 0x9541a2885b16aa))) (q (q (w 0x10fc2a28d5b09f6 0x1994485861b083e 0x313242dc6e511ae 0x276c7008ed71ffa) (w 0x227447e868707ca 0x1b9446b84c7080e 0x216c47281c511ca 0x131c55b88f10b7e)) (q (w 0xa0c20386e511ae 0x40fc676485b90ee 0x186c20f8a9d068a 0x27fe27d890b0a8a) (w 0x10a47008beb0b8d 0x1d943b489890f82 0xea47c2845b13fe 0x14642c883250ac6)))) (q (q (q (w 0x15146ad84fb0f5e 0x6f40e288e50152 0x2adc485889d11fa 0x1b9446b8283080e) (w 0x14be297876c88b7 0x23c4487845b0506 0x9bc7b38b0093ff 0x38ec53489d10e4a)) (q (w 0x3adc3fd4a0f8506 0xf941a38317189a 0x23946ad859102aa 0x27fc54e891b141e) (w 0x101c44e88fd08b6 0x23c414186e511ae 0x111a18bc90f1216 0x27b458d8927047e))) (q (q (w 0x1c0c3858931125a 0x2c4f4423f880e 0x146422dc3a90682 0x8fc14d81bd0f5e) (w 0x2a42a284fb02aa 0x107c21f889d11fa 0x242c30d8283080e 0x239211fc6e511ae)) (q (w 0x243c18b823f190e 0x40cc51e49ff91e2 0x27444f680511582 0x23940e289ff0e16) (w 0x243c18b84c5047e 0x227447e88f110b6 0x21dc37288d7080e 0x8fe4938e9880a3))))) (q (q (q (q (w 0x1bbc37689891702 0x4343578c1d080e 0x227447e8c0f02aa 0xa0c02881eb03ca) (w 0x101c37288d710ee 0x337c11f8d4a862f 0x43472a86b51efe 0x227447e8c0f0696)) (q (w 0x235c14181eb03ca 0x70c0df84070dca 0x21dc0288317047f 0x8fe11f887680a3) (w 0x8fc43b82831c79 0x1aac1da81fc862f 0x38435a8a690e12 0x2e021dac89d11fa))) (q (q (w 0x1c0c19683271fce 0x3ab41da89db053e 0x79444e88fd062e 0x235c43b828303d6) (w 0x8fe11f84070dca 0xa0c11f810d181d 0x370c487423f90ee 0x111c0ee84c7068a)) (q (w 0x24c44968e19081e 0x43406c829f0e06 0xa0c37288d7080e 0x28da18bc90b0a8e) (w 0x242c37288d7098e 0x11cc7bd8a9c90b7 0x1c2c49689ed084e 0x23f44ed829f0e06)))) (q (q (q (w 0xa0c37288d7080e 0x276e478831710b6 0x100448785911cf5 0x257454e83451b86) (w 0x151c37288d7125a 0xad46f0885b1216 0x246a4ffc1dd0506 0x216c14189ff0a5e)) (q (w 0xada297c87711e2 0x276c14183b51c7a 0x101c55b83170a5e 0x8fc478885b0506) (w 0xc5e43b8051120e 0x1d7c3d785a908b5 0x7144728d5b09f6 0x186c2a38317037a))) (q (q (w 0x144483823f11e2 0x235c20f843f10ee 0x242c160890b0dca 0x8fe2d385f080a3) (w 0x242a18bc26d1925 0x169c1df43b58582 0x18fc34143bf8d22 0x14be0e186b688b7)) (q (w 0x17c6038806f0ea5 0x216e08d81150ea5 0x21de209849512d5 0x3702372c6e511ad) (w 0x104c2238f85068a 0x276e30f84050c22 0x109c204840b1f79 0x10644ab440b885a))))))) (q (q (q (q (q (q (w 0x1ec0174957822a 0x122c2fd8ac0805f 0xc34291407b9a1e 0x9ce1398cb08a47) (w 0x21d24ffca7310c9 0x19c5e14a0f8116 0x1dc21e83251466 0x17443df8a491356)) (q (w 0x283c2b2848907ca 0x75c432847104de 0x2eca509c87510da 0x28de434887907ca) (w 0x1f0e40a81930f85 0x16c433f86290715 0x12bc24e86111efa 0xc944d5843d0872))) (q (q (w 0x18b42fa89250a0a 0xf942e88bad0f7a 0x21a451b87c3028a 0x15944328a130db2) (w 0x21d430d826f141e 0x91c0eb450590da 0x283c2b285d10f7a 0x1b641f281d68db3)) (q (w 0x75e43a850504de 0x21d40648af710d1 0x304a282ca0f0aca 0x27bc62c81e51eb2) (w 0x1ef43dd86f7124a 0x159413785050f8e 0x75e0eb84f7141e 0x14162cb81e10a49)))) (q (q (q (w 0x2522292c48113fd 0x31a236cc56f0916 0xce421e47c3868e 0x9d613b82749293) (w 0x308a4ffc19d1725 0x18a46974a0f891e 0x21a4292808a9427 0x1cb456e45258192)) (q (w 0x3fec5264a378fe6 0x34f4190834500e2 0x1874418845308a2 0x19c06488690a4a) (w 0x21a41f2811904ae 0x18a44a04a3d8192 0x350c2c8888910f2 0x32443483e50a4a))) (q (q (w 0x151408c861d08a6 0x21cc13781d710d6 0x29b63398b4a9113 0x3b541ad805d1b1a) (w 0x64c3fc88150c52 0x1834444818f032a 0x20c408c845308a2 0x28f430e80c910d2)) (q (w 0x21cc0eb886b0a8a 0x28f64f78c129113 0x10141a28ac10eae 0x219408c845308a2) (w 0x21ac43684f714e6 0x187444485490a8e 0x136467448898a4a 0x1c8422683dd0ae2))))) (q (q (q (q (w 0x1f8c43c836f1872 0x342c396895d160a 0x1d843ab875d13da 0x2b2c0eb8ac110e6) (w 0x1494430886f10d6 0x222404580c910d2 0x29ee1d580b28e43 0xd6c02e80171862)) (q (w 0x1fe476a81a50016 0xdbc827806707aa 0x2c141a2883106ea 0x21a429284250eba) (w 0x18ac48a8aa30192 0x1c84444808b0c8e 0x114c2028451068a 0x17653988650c3a))) (q (q (w 0x30c401a803f1395 0x1c8402e83250a36 0x18441a2862b122a 0x191c2298451080a) (w 0x2194444861d0116 0xeb425a405d94e6 0x105c28d8517186e 0x46402e435b8c22)) (q (w 0x1cac4c78b1680bb 0xa2c60745258e46 0x13142608fbd0566 0x21b44408a5b0626) (w 0x22c240886110de 0x32443483e5080e 0xda456384468567 0x2624496842512aa)))) (q (q (q (w 0x164471587bd0f76 0xacc63e8d5b09c2 0x1a40eb826f10d6 0x219c240840700d6) (w 0x22c064886900ba 0xda62a48d0a8567 0x156c4368ebd10d6 0xac443c82b310e6)) (q (w 0x324434808b0902 0x28ca159c05d10ce 0x1fcc085872d1066 0x131c17c858f0fd2) (w 0x19c0458d0b10f2 0x324434805d10ce 0x42c51947218566 0x1abc74c86bf19ba))) (q (q (w 0x24944c78e191a1e 0x1e943ce87a30e32 0x218443781e51a7e 0x17443380670116) (w 0x1ac15980c910d2 0x21ac43684f700d2 0x1afe39085490a8e 0x1c860c9848916cd)) (q (w 0x17f42ff89831825 0x21b44408861981e 0x694096810b00ee 0x1fe439088151356) (w 0x21cc1f2806d04de 0x19c15988650d7e 0x219c06488690116 0x22043dc42b380ba)))))) (q (q (q (q (q (w 0x219c064886910da 0x33b235fc2b300ba 0x2f0a3dccea50ec6 0x1bdc524820315ae) (w 0x164471587c70f7e 0x1afc2a284fb1ab6 0x9bc15980c910d2 0x23420ebc1d710d6)) (q (w 0x28dc2c746bf8902 0x15242be85ea90df 0x21ac2c88d9117c2 0x8045e38f6f04be) (w 0x1d1439d86f713de 0x1a4430c82b31062 0x79402e88671102 0x35aa2bec55b10da))) (q (q (w 0x1e8c21c812d150e 0x2b2c69f88651356 0x342c0d2854910d6 0xdd41f383250ff2) (w 0x21b4440857d06ee 0x219c06488690ab6 0x75c43982b300ba 0x1dc09645eb902a)) (q (w 0x21944d5886d1f52 0x21e41588d0910de 0x22c06488690bd6 0x356a03bc05d10ce) (w 0x10546578439185e 0x151c038806f0f1a 0x219443687f90c36 0x21a41588d0910de)))) (q (q (q (w 0x174433808b0192 0x10e22f5c129024a 0x1e345658865082a 0x342c038806f0a92) (w 0xdd41f383250ff2 0x156c2be888106ee 0x1dc09485eb10f2 0x32443481d710e6)) (q (w 0x1de159805d10ce 0x21e44c784c719b9 0x22c39b86190fe2 0x17443380c910d2) (w 0xbe441945eb80ee 0x7fc11186508e6f 0x1e943ce86f71266 0x15244358acb1a7e))) (q (q (w 0x7941bb83750c56 0x15f42ad886d1102 0x75c4398cbb10f2 0x64c24484e10bd6) (w 0x17443382b300ee 0x17604580c910d2 0x185a03bc98913b1 0x341a045c0cf05ae)) (q (w 0xd1c52740c98ef6 0x214406441d787ae 0xf5c1a486bc8193 0x1304206898c8447) (w 0xb5e31c86a68567 0x1392206c0f5125d 0x1922120c4890482 0xe5e24284dd072e))))) (q (q (q (q (w 0x442104c2f70411 0x15b413441118bfe 0x3374260824089c3 0x64c120457d8326) (w 0x17ae17b8b148483 0x2a5a324c4a515a9 0x17443a46bd8712 0x1e361e78f0080bb)) (q (w 0x77c38c86f71895 0xa0c4cc829c8ff3 0x150c6a7481581be 0x187c22d483189f6) (w 0xa2417e86c288b7 0x2f5461342fd8c6e 0x214624188b48c6f 0x238a432c69b13e9))) (q (q (w 0x8a408382ed0582 0x24fc0b7817b0162 0x4647f188bb00fa 0x66407c812d1c16) (w 0x219e08b8fe28453 0x31bc40882cf0435 0x20c4238099012e 0x57c0cd8189010a)) (q (w 0x20464338184859f 0x27dc1658305012e 0x66c423815f059e 0xf4a0afc07d0106) (w 0x58440840ad815a 0x9361f8824c82c3 0x16dc12e80af07a5 0x1f443340af91ce)))) (q (q (q (w 0xb2e037822884bb 0x2e2056c0590159 0x92c0568065078e 0x9740c5825104b2) (w 0x5c43a78139002e 0x2140cd8161153e 0x58604b815f00fa 0x204212cc49d0ca5)) (q (w 0x211c0b0821b026e 0x31bc04c807d0106 0x2140cd815f04b2 0x5ac586415f81f2) (w 0x1d3c321813b0522 0x25c04a8c6f0436 0x21404188470132 0x12fc057413b80fa))) (q (q (w 0x17c45d824d1196 0x1d3c08f805500c2 0x4d410d810b18de 0x624623818b0272) (w 0x20c0cd88470276 0x57c454807d010a 0xf1c433806480ab 0x94412580ad0172)) (q (w 0x211c4fb821b0d76 0x8544338a8080bf 0x17e42389f700be 0x17c63781391021) (w 0x15403e80850336 0x4d4408405f8106 0x1f40cd805f0e9e 0x3440b4846e80bf)))))))) (q (q (q (q (q (q (w 0x1d3c20d82d505a2 0x2540bf8c6f0436 0x17c0c08099012e 0x20c042807d00aa) (w 0x3a8c45d4055908e 0x254c3ec8bf912ba 0x17e17886651796 0xf94184899109b9)) (q (w 0x236c41c88e104de 0x27543578e991a96 0xa0c44388dd080e 0x18474888ba80c3) (w 0x22a435880e111c6 0x4c4238391095e 0x3fdc4658471017a 0x2b632b88e280cb))) (q (q (w 0x2be386852d14d1 0x101c03089270ec2 0x22ec47186b101c2 0x31bc4d188a9015a) (w 0x232c02f88e700ca 0x11c47fb805d11ca 0x5b40b78ae114f2 0x211c04c809701d2)) (q (w 0x4d405e80550336 0x4d40cd818505e2 0x4d40c3405f90ce 0x17e02f88670336) (w 0x1961b78b990b9d 0x72056cb8f1691 0x10443e98edb01da 0x47e2508948817b)))) (q (q (q (w 0x4ee46380511169 0x57e141896f1d11 0x421a0b0c481084d 0x169c1b041698bb2) (w 0x34d42fb8a7e82d7 0x13c458416f898e 0x6063108aa282ff 0x92e24084891035)) (q (w 0x1ebc28c83370b19 0x9360ea854509f6 0x3e46338c370a31 0x95212ec1a7094a) (w 0x13ec30d814f160e 0x31f4349869d0a8a 0xd7c3ed89ea829f 0xb3e55783088523))) (q (q (w 0x3712168c2930f05 0x26ea16ac5bb0416 0x89418843058362 0x106e1f2826f044b) (w 0x299c19e83ad1aad 0x109e2a284fb1146 0xdca237c58d1b89 0x8cc0ea83810016)) (q (w 0x186c6ab87af14b2 0x1aca1b9c54509f6 0xcec00844a18d32 0x14b61058b06897f) (w 0xdca2ecc1f311ad 0x82c6e2846f0752 0x194e6628a428c87 0x19a235dc61b1a61))))) (q (q (q (q (w 0x413a334c5b106b2 0x1f6a408c1951842 0xd6459084510c22 0x21a6203902a908f) (w 0x2072435c7051041 0x3122436c81b009e 0x25f2439c1c513a2 0x261a43ac87308e2)) (q (w 0x27b438487950902 0xd6422c48798e16 0xa1417a8c789103 0x162c2fd9042910f) (w 0x22261f287208b17 0x159449289331c4d 0x13c08388a691a3 0x12a424c8010922b))) (q (q (w 0x1c2c2888a7c92a7 0x37c15082a30f2a 0x27fa150c48f038a 0xb0402e451187ea) (w 0xcac0e2858a92ab 0x127c25988ae8b17 0x260e4d08b9c92fb 0x3b224c3c7630eed)) (q (w 0x41bc1b0499184de 0x2666192888d0b3e 0x13ec0a78bd10c85 0xafc0b6414f8a8a) (w 0x23646c281608c87 0x107c2c588e7029e 0x23240278051080e 0x26ae160805d0506)))) (q (q (q (w 0x26ee1a08b032005 0x1d841f687f90df5 0x714560887911be 0x18c469b47f98506) (w 0x1449687c9153a 0x1f260278051080e 0x1094192899906e5 0xe1474c87c90eae)) (q (w 0x3804290871f0722 0x275441a87f911ce 0x2ce400289ab0506 0x14420382c100ba) (w 0xdce48088c9009e 0x151482c800b1375 0x239c27d836106e6 0x186c4ea88350ff2))) (q (q (w 0x14420f8901000a 0x1741418407009e 0x232459c89ab0582 0x327c1db874a86e7) (w 0x2c143ca89ed00f6 0x1c0c384870b125a 0x239c4468835190e 0xdcc46c814f13aa)) (q (w 0xb0402e82831356 0x23240278051080e 0x1ee20f8901000a 0x211c5ca85111851) (w 0x69c48485470d3a 0x21e43ca88d91f5a 0x1ec195861b0e12 0x714150882d1e06)))))) (q (q (w 0x16320a7c2830656 0xea42ea82550a5a 0xa6c0de87af0a32 0xa0c20f861b18fa) (w 0xd842a284fb0c8e 0x2b921b9c14f11ce 0x31f42ea8d57064a 0x2d8446c848106c2)) (w 0x27b40a788e700f6 0xdcc38687e50e16 0x76f 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1157563659410702432),(2,67),(3,38387453493361538668937248),(4,93694924242954495826501638),(8,119860593524869),(10,163),(11,119860593524871),(13,119860593524883),(14,131951194325124),(16,4169419077550594211869),(19,99143871148965503710101574),(21,2535563673064706809012201162276892),(23,589413590693635770808459561267767147560965),(28,544755279439118145865691381904),(39,16979255381),(40,138546787311701),(42,1026907036435193956),(46,1474612),(47,8412422443576889213028),(48,23295459098092618270917077164063051424640117391364),(49,9076870068535266394289),(50,61151141045592451034640000539163131952),(59,8458027275819689715325074676006918),(60,16711868629),(61,9372067512759622811733),(69,75566940541929766276989083),(70,140204713124072),(71,9335034403677772824780),(77,9076838540038198648975),(84,1148554809681158351),(86,115465624213973144219402310),(87,29058646069),(91,515045625780947561594479673489),(94,9335133488917090312326),(96,1270064574820999191),(97,139649050722388),(98,1121517267924459682),(99,72845344589573134576918664),(100,4612140935321771155488),(101,571997517233660919837176782980),(102,117112082899092),(103,117661972979867),(113,1918587496001439842308),(120,120960574529683),(121,959366236768223379),(129,69218862224589580804358277),(131,139103523479639),(132,1108003719927685255),(136,11438233373681035927614),(142,127008022741124),(143,1013427027905249413),(152,1139540462862303411),(153,15680777423669273960551),(157,138552828133500),(159,140754200436967),(163,13429734148748914237484),(164,123708950937735),(167,628948804112207474647997521973),(168,76170591758968490734878868),(170,382851051860410373),(171,227796987340456418969676578828),(172,210015244730478),(173,1139537164662710374),(174,127008023134343),(175,56631627259924),(176,12544348973407935283220),(180,72846599220409663741132977),(181,9408961006405741748350),(183,38386973855493774584840214),(185,9076870067984168173734),(187,139102516822173),(188,1878069771338817604),(191,1139542661348065367),(192,140202431144086),(198,981889184855023751),(209,1013423728363749521),(214,77078356133924276428005582),(215,436896997912608790),(216,9335137995816192155860),(217,140753663434897),(218,1139543212379906212),(219,123708816728209),(220,1013431426018992285),(221,262472306053458114634320543810),(229,10773389486384832880644),(234,98967590576260),(235,3579091736498683510792),(236,125355869642884),(237,237502901092444),(244,170431214927919),(245,463918595878305799),(247,11678310534),(248,15436464295),(249,138555177050236),(253,1139534415213011092),(260,1751958533391728684),(262,1148554810352247009),(264,14765236371),(265,114855811842966642972205093),(267,1144046262788145325),(268,27649777726),(269,102266259734690),(271,1153045210403151953),(272,14020966716627682312237),(273,3800466178930859606048),(274,4169459615996366422048),(275,9445768917362939584672),(276,68916889244779337185558628),(278,1842034377115516977),(282,1860055372158091323),(283,70126147164347284642439316),(285,945894393560868001294238335014),(287,5192928282312693454376038233817233),(288,7708187255893969360900892949757981),(291,15385147569556373119061),(293,954848891298914397),(294,5111783786803857670292836120363140),(297,1612451401232588853),(298,5152356035465117507758348327092422),(299,14429528199),(300,8080633274370245238932),(302,5111761501465225093738135150821533),(308,1657386792527724589),(312,911223011752837798218487963665),(313,175929443983377),(314,1085469776657268881),(318,1544791301735039014),(319,131956429430928),(328,74357498236005668643029127),(329,102266662445202),(331,596759038729724023150615363765),(332,139104932864157),(336,4612140928723560341533),(341,53332622475281),(344,572025878663061589),(345,3579082731498989207584),(351,9298167940976408625307),(353,2031669),(354,4612235510914550038608),(355,3449173),(356,4686036006802215575572),(357,68916889244779337185550436),(359,563017030878871600),(360,626472017155223446638296465554),(361,314468810017979611403778146310),(362,5152326322788406900352460302958772),(363,9482775009797043257568),(364,3800421130838011592726),(374,623988277361513036796581281932),(375,1135028614817218715),(382,229256697700378),(383,69826572509278),(384,5172623587672345500868573914349703),(386,77380587629366378084737236),(390,279808000370424893023302664236),(393,3800443658184346435652),(395,279244069765521416),(397,216060880781411),(398,887298196832829572),(399,896305396087570564),(400,950348591616016516),(401,124804368744580),(409,202326246514785),(410,11953940565911115702276),(415,125358554316997),(416,116561924366468),(417,125358017388676),(425,62128917299232),(426,77078356174392343455866950),(427,99143944944950097314693188),(429,2810209715105056318200327096597728667530141844),(432,1121527164602982526),(433,126457663250566),(434,126458200121478),(436,140204444623077),(438,572010485298888733),(441,762647840176858727789355507765),(445,1139514620446482479),(446,572019281593294877),(447,15053020595190753755202),(449,923326993851793540),(451,932334193106534532),(453,9187550532977523703905),(454,986377388634980484),(455,76473007717344430653874309),(457,99143871148965503038455812),(458,53332488519697),(459,114860939934234693262360653),(462,986392782737481878),(466,229254952820756),(472,1121523316177870989),(474,16912916604),(475,628948804481615234634428882997),(476,1657386792527716400),(479,77078208564476386293039201),(481,1842030525603495980),(482,140204712927451),(485,9298280527668155351164),(502,169328347856941),(509,77380661402830224773136550),(512,1071984270166769830),(513,125358621237395),(517,102762605791365006471888902),(518,720662262109577349),(519,188022797295635),(525,508967238280945696),(526,981902380739747986),(531,76171514195261264894795909),(549,1148557009711145135),(550,210015244755038),(552,14430027926),(555,3121521),(557,1153061707843330238),(561,6287809446716622969688732872097796),(563,1085494519158989007),(565,4685896367175616561172),(566,170432825540630),(567,623994323909329235074046394540),(573,9445881522749269713084),(582,4169401047208830468104),(585,1531279404482338836),(592,139104932864219),(603,9076816015442857910427),(604,1135030266232471708),(605,4686022494356817559590),(607,1031444175261311109),(615,1148557009375502524),(624,1657393389933035565),(627,1126023616599310493),(631,311994441502579288907440308268),(636,222108194734179),(638,69826572509237),(642,1612350795918622767),(644,195719848542213),(645,1914091970818220040),(646,77078355976275195363303572),(648,1153054010859167901),(649,1049455825259896980),(657,59485244978705468047377955252112670764),(658,11843381705806361255968),(663,15089733919009360986118),(664,118211795779732),(665,562997787881807901),(666,1108003719927210131),(667,1153061706366836799),(669,1148557009912176828),(671,1878056575655616589),(678,572019281996030039),(683,1035890043883544624),(684,9445854489055131893856),(685,140204444623079),(686,1531279404348096532),(687,12987079847173117673559),(688,69827377897575),(697,13429734148748914294828),(698,7859114702455671259283),(699,37480722248663321169739820),(702,7708187255893969360899243682316317),(709,55531041890324),(710,1135039063399170220),(711,1720444885033295959),(719,1085494519158907076),(720,13503521126143398363182),(721,13503584177088541343790),(722,13503584176538181550126),(732,72846304058987637320040653),(733,1144046262788145326),(734,1144045712428351662),(736,1072088113765353812479766052868),(737,170432825565206),(738,69823915677937124003561619),(745,17181712465),(748,138555176222816),(751,77380661411837420672221341),(752,990895282651799685),(754,636374026570292702559656312968),(757,309519165997544756919495286842),(760,1134987380178100348),(761,9408947489558740263118),(768,1909593318791725106),(786,131406069620886),(787,9408924972111030304974),(795,188037292810247),(801,41875225674209645930340890209701494924),(802,1144052860663316666),(804,1013427028106649745),(809,6490685544094578573011241157541920),(811,16711901399),(812,1139547611433074913),(815,16846340311),(817,76473708756679523212951740),(820,1153061707843297487),(825,1144011622869811342),(828,9482775003198496850098),(834,140754603065534),(835,1135032458745126981),(852,1751936540138848260),(853,3481897),(854,4685896367175616430100),(855,1787965337157812228),(856,563000536660877332),(857,140754468741339),(858,1823994134176776196),(859,1842008532686258180),(860,1040449722295410820),(861,136904701567186),(862,9445881518900308132059),(863,12544348973408069525572),(864,2924855),(865,15385134030717125541914),(866,1445717610041311280),(867,227053312294950),(868,3318029),(869,3318031),(870,3481873),(871,14352044320389790793794),(873,3252501),(874,29058965557),(875,3350807),(876,4612235513112969232461),(877,3350811),(878,3416349),(879,9408979020803177095330),(880,1153061706769506511),(882,16912449632),(883,14315123789751604518916),(884,3252517),(885,1071983719337214118),(888,3726679181193598337053),(889,486445391383232548),(890,34156213124710336557350944),(891,3547433),(892,14499618272979467206722),(893,1783483730447679532),(894,1819512527466643500),(895,120960709206164),(896,139102516387987),(898,68727060865077),(899,136903627808966),(902,3547445),(903,3394583760616229994504),(905,3137847),(907,896320790189949063),(908,3547447),(909,14942340130748496445506),(910,218259904036963),(911,224307217989731),(912,563003285104361501),(918,3547457),(919,1148555360443424943),(920,3252549),(921,563017030140936221),(923,175930384064541),(927,5050891988826462693983510668411012),(928,963869836059918422),(929,93701159985646515656212502),(931,138554573168781),(932,572025877991956559),(933,14610298737421724516418),(934,1945622115810689074),(935,1026900988382969956),(936,963850594338021462),(937,1134987379439861884),(938,51177427995990032112914813648831365140),(940,9371756723147742289941),(941,120960709206173),(943,1085497268072390820),(945,9076843046387410083975),(947,3449175),(949,314474553079800151935713714244),(951,15237582624166085443646),(952,77380661434351571055165597),(953,311992929976338370547801489474),(955,1143994578694602878),(960,16510542037),(961,9335160511064878801074),(963,963850593599782998),(964,1035908187637710950),(965,1148557009174143191),(966,15436669071),(968,15385071001765033975876),(969,9408807865323961450646),(970,3481957),(971,508960090381336593),(973,9076883578784258318534),(975,13209264929291949719559),(976,3481959),(980,572025879736918064),(983,1121523316177797284),(986,85771571437601),(988,74357498236005668575887497),(992,3481969),(993,1477234009930588168),(997,114856402431550014348230781),(998,1153045214430625949),(999,229254952943669),(1000,6247244621162274576897000062631940),(1001,1139534415078768788),(1002,762603103169222970812622077958),(1003,136354073264332),(1005,9076843046387410583703),(1006,188570405322774),(1011,508960087428210693),(1012,4686035996358532907030),(1018,55529498386480),(1019,77380144857964065217847501),(1021,202317723713616),(1022,1153061709319733421),(1032,53330877743121),(1033,9371806268793239552142),(1034,3136225744847800369181),(1036,12545173129390964776980),(1047,1148557009912471759),(1048,1085494519158710445),(1049,175928370511901),(1050,14647097636781151133702),(1051,69825766793264),(1052,1148554810352263265),(1053,572025879065796661),(1054,138004146086093),(1056,9224493560170953719986),(1057,7932820612307949322374),(1058,1148557009375387855),(1060,38388006922700398977785904),(1061,126457864577158),(1062,508967237542461472),(1063,9335174029560744943764),(1064,9298113844446847803421),(1065,14021056788619625930829),(1066,9335174030110769250484),(1068,69826572492853),(1069,1135025313731870844),(1070,8117526758669507674244),(1072,56630687875094),(1073,1657393389933207569),(1074,1139543211977081037),(1075,125354460086372),(1076,4612194980717128245333),(1077,8412417927880485806108),(1078,1139528367697264668),(1079,572025878663061521),(1080,8117346605888185802900),(1081,1878122005187567669),(1082,1878118150991290421),(1083,123709756711093),(1084,11400650843037771669540),(1086,59153140798901097144259049343659917348),(1088,9076838533990616522902),(1090,34087276642321),(1091,572012681973112880),(1092,563012082338234397),(1094,1144039658134085701),(1095,118208238616712),(1096,120409275211926),(1097,77380587588826834210037969),(1099,307042076661112988414421516332),(1101,136349240836228),(1103,563017030140674077),(1105,8560320698775479427205),(1111,981901280825409620),(1120,981902380337037398),(1128,1878069771674361892),(1135,169328750534692),(1141,170428463538214),(1147,14093884496543895789647),(1149,1031445275242373253),(1151,17047683135),(1153,37783470270965980770877486),(1160,1540287703718486098),(1161,12618036870511105556559),(1162,1139536065083474007),(1163,30528992813381748808515604),(1164,1720444885033271358),(1165,1540282755446382614),(1166,1896059428286267400),(1167,114860497212369227316109380),(1168,32038969451238373051219972),(1169,1035947775090065607),(1170,3416421),(1171,1531277205324841037),(1172,108313439240333),(1173,140202162667718),(1174,3383639),(1175,720658413684662405),(1176,3383607),(1177,3416445),(1178,563012082338471968),(1179,37783433354953239219109968),(1180,6287809440369910013184717011173380),(1181,34088216166422),(1182,131401304367238),(1183,66498779238544706290983045),(1184,140754603065555),(1185,9445872506201682968733),(1186,196266382622740),(1187,4612235513113439019090),(1188,990909029768396933),(1189,6510313489),(1190,138003474981012),(1191,9445872506202152935572),(1192,69124845825574730329995249261761437744),(1193,1013431426018943109),(1194,2039860),(1195,17114521747),(1196,17114521810),(1197,1711436586065731685),(1198,3383679),(1199,8486204891529061244949),(1200,140754200363239),(1201,936836693155217543),(1202,1148557009912430812),(1203,1585336894333091919),(1204,8744711522236567945300),(1205,120960574963893),(1206,8412526031313100775445),(1207,169881459531829),(1208,1878069770264682532),(1209,1148554809278431392),(1210,3137889),(1211,170434436153382),(1212,68007870329103000978653317),(1213,123705125666952),(1214,9335047913376740253780),(1215,932349587208978577),(1216,69822545526804),(1217,959382183176544389),(1218,572013783229571101),(1219,5152341175953073646082187471126654),(1220,3416405),(1221,1139547059999383758),(1222,29319919527919614859722784),(1223,3514721),(1224,1657393389933281381),(1225,1116972981668618372),(1226,3579091732649252093981),(1227,123709353918621),(1229,208923115102330),(1230,34156213151733582917926950),(1231,210015244730462),(1232,995412629462950021),(1233,140202431127709),(1234,2629943),(1235,34156213174254881670037540),(1236,7010550964266418225297),(1238,86321998774414),(1239,139102919516317),(1240,61151627840759840220177419432091844640),(1241,136905774579798),(1242,2535563671855190644012429787316228),(1243,3023207),(1244,136349441753140),(1245,5111783784385932230575935905497220),(1246,1153060608666992819),(1247,1144013821154672724),(1248,262470492037476332793191841836),(1249,210015244501051),(1250,1153060607526084765),(1251,262474420603587145679784525828),(1252,175934678630432),(1254,1031444175731146949),(1255,37783433305389451108974621),(1256,3416373),(1257,9445872508950931939516),(1258,47834259144711),(1259,623994323245169848737755209778),(1260,6896281736338511092681136326983686),(1261,465548652201948675012801403642116823506966),(1262,108313439338637),(1263,1080981018557595760),(1264,508960090515554321),(1265,30528992889958886600376340),(1266,9408979023553701355727),(1267,3137857),(1268,74357498236005668575887494),(1269,1040449725516660871),(1270,3514709),(1271,3383655),(1272,1720444883154198590),(1273,1139531666702352538),(1275,140200551743650),(1276,1878047778421514260),(1277,1153045213624926301),(1278,17181712592),(1280,9445872513899069612189),(1281,572010484828905494),(1282,4612235505416387600413),(1283,10134519894),(1284,116558367064148),(1285,34088417542176),(1286,508962286787100692),(1287,572025877857435677),(1288,1531305793096949842),(1289,77078245494001027446792326),(1290,140203907621009),(1291,15348254081408953876528),(1292,8560320698774472663204),(1293,117112082342021),(1294,140202162692246),(1295,279252317310844960),(1296,15237506057473788264511),(1297,572025878327214118),(1298,136903425425460),(1299,170432825540646),(1300,14093884491595690663998),(1301,120960574365829),(1302,69822344118304),(1303,176480140107868),(1304,14905446620608831258646),(1306,508962286787248166),(1308,120960709206197),(1309,572010482345754653),(1310,227056064151622),(1311,2555860942180513008015369606545454),(1312,2271904730338006202848682145497134),(1314,138548599619708),(1315,1724930340168548422),(1316,3449161),(1317,2892105),(1318,3579082725450534092808),(1320,9445881522749001400482),(1321,4686022485557972975654),(1322,32039670540121858879045636),(1323,51509735027119074365772026651791638532),(1324,76171182117838041390874820),(1325,34155954870293305429254226),(1326,1139514621721690274),(1327,3449129),(1328,1139534415614607388),(1329,127008023134358),(1330,4612235510914415722528),(1332,20669964324),(1333,1603349094557589540),(1334,42207857199135358548823389263172321416),(1335,21475631121),(1336,140752589652001),(1338,8080633258976881049740),(1339,170428463489062),(1340,1139514621251829917),(1341,62871706672328035255042184),(1342,1603336999258325045),(1343,38387896215219308503482400),(1344,1144009973602369678),(1345,8560329699925943435414),(1346,125358352932996),(1348,4686036002953320726557),(1349,1148550411634647175),(1350,1013430876330582176),(1351,1013428127954018461),(1352,170432825565222),(1353,8707894651364148945029),(1354,12544222866021097578525),(1356,436900847075967008),(1357,1531274456545656883),(1358,1540282755446382662),(1360,279252317310812180),(1361,135254628819094),(1362,4612235510914550038560),(1363,9445818464106941382829),(1364,9445881522749001547966),(1365,11879637126),(1366,1148555905367113890),(1368,208915598696540),(1369,10921553473200139321352),(1370,508960088904744968),(1372,1711436586065731629),(1373,1148557009375371469),(1375,360326456318148616),(1376,1531279404817883218),(1377,1819630178902294560),(1378,14021056788618216644628),(1382,140752589529248),(1383,15385147574503101579341),(1384,1531305793096949828),(1385,1477242806694625288),(1388,1153061709319946430),(1389,24092909621),(1390,175930384064529),(1391,940942028867029695485570678852),(1392,851279847053607069),(1393,4612172457767900258321),(1395,1878069770264944708),(1396,68010121088617062100770900),(1397,34156139337732942207516704),(1398,34155881083315910609518624),(1400,9482747975546707083364),(1401,1157565308677881968),(1402,1157562001888608368),(1404,515044718053547153251739172996),(1405,14228693133),(1406,34155733486841473364394004),(1407,139104932995303),(1408,1333127618887065638),(1409,75264524633102766765932676),(1410,3481929),(1411,1144046262788087982),(1412,113810192171143),(1413,9408979012003527106710),(1415,9335097462319832473764),(1416,572019278640160788),(1417,1076487318427402390),(1418,309519165997544756919495245870),(1420,7600779218981177393286),(1422,279807395833728110513388732462),(1423,136905372786913),(1424,127008023134415),(1425,1148553160883396798),(1426,2695489),(1427,117661570228358),(1428,16711122996),(1429,117112081981461),(1430,4612172462718655832146),(1431,8560320698775009263749),(1432,69827377725472),(1433,9445881520549575573723),(1434,1153045214363558048),(1435,74357719601440902302318798),(1437,1878069769794920477),(1438,1031445275242299525),(1439,7748434238013413949587),(1440,140204243271867),(1441,8892267488468502978696),(1442,169333045501972),(1443,118207298977924),(1446,1711436586065551445),(1447,3579082725449997352992),(1448,9371959419221404950654),(1449,936835043887792261),(1451,9335174023513430990996),(1452,463918595878404103),(1453,7674566190327676371077),(1454,7674732831760427630725),(1455,77078245480472634096861318),(1456,1121528813736173783),(1457,34088417493014),(1460,594278926303732231058777817224),(1461,1121523316177813670),(1462,66497856833787026402869393),(1463,631419243840446821342454792354),(1464,1031441426817859781),(1465,140202431144134),(1466,1153060607123431581),(1467,12987070831177568526416),(1468,633901470742767156836615946396),(1469,62129655283729),(1470,77380587629365827590594708),(1471,314470321470415540720478142508),(1473,56825896815999337094086801),(1474,7047444454062500708488),(1475,34156213174254881468710950),(1476,9335178530960543686844),(1477,3800443658184345960468),(1478,8449626711987857039533),(1480,1153054010859184288),(1483,9076870067985174544455),(1485,1878056576125411364),(1486,120960574963845),(1487,1148554809278431389),(1488,71335183677961896652873934),(1489,139104865665236),(1490,8855473099851636269140),(1491,1035945576267300947),(1492,1080981565830127687),(1493,117112082825397),(1494,37783433377477284535599152),(1495,959380530956247174),(1496,118211795779765),(1498,1144046256412147761),(1499,9445872493557030953108),(1500,1711436586065502237),(1501,4685968442362444513312),(1502,4058747622506614882342),(1503,3099179116718851145732),(1504,16107307057),(1506,66497856797758229383905413),(1508,131953275027621),(1509,208915733127260),(1511,21475074065),(1513,9076838540037124833391),(1515,140752589160541),(1516,1720444885033402430),(1517,76472675441733133644497041),(1518,1153045213960470685),(1519,1130533264211607716),(1520,9445881518895878471842),(1521,108208269802976873200541766),(1522,563012082002665504),(1523,3800484180133484576788),(1524,15503909071),(1525,123314603042287727034376258),(1526,11807073769176001642528),(1527,196819964190821),(1528,9408654724793481052317),(1529,21475762208),(1530,8892262976621531725960),(1531,1477236208484007941),(1533,118209647976595),(1534,9445746396615687274524),(1535,77078319285482021289984190),(1536,4685909893919564873760),(1537,170430141284371),(1538,1117016417478811854),(1539,12987079838376621506589),(1540,1153061709319692478),(1541,1823994134176800772),(1542,855771900198133895),(1543,56630687711254),(1544,69826572099604),(1545,196819494387782),(1546,196819494412358),(1547,7637744768020833730696),(1548,162730942447633),(1549,20670881845),(1550,162735304523812),(1551,9445818456958840709280),(1553,69827377725488),(1554,7674566190327542120583),(1555,170430141186055),(1556,1144034165945630846),(1557,1076480171736342663),(1558,9372080965827366264885),(1561,25503432811),(1562,564567156693471044646867304605),(1564,208915598639163),(1565,1148555359906619582),(1566,136353871487108),(1567,139104395993301),(1568,626467786025566783427774414980),(1569,307042983687519092713074475052),(1570,1032519071120181582840877195332),(1574,123314344747336099095494722),(1575,1612345298024325127),(1576,13208332683066888069164),(1577,135254360244371),(1578,170437120507942),(1579,77077913376038260135559344),(1581,33854018585804027250196524),(1582,122406174444905658178486278),(1583,65894242622850078675615876),(1584,176478528978997),(1585,9445881515597209272470),(1586,69827377897573),(1587,623994324093756118122775158932),(1589,108312969494662),(1590,162730271219717),(1591,1026940575633997924),(1592,9445881507353758130336),(1593,1603338098971279413),(1594,9372085527155850346583),(1595,14429634631),(1596,454897650782060592),(1597,210015244632123),(1598,140754200355045),(1600,1148550411634614491),(1601,8892262985418631422092),(1602,13503584177088541483054),(1603,20670357557),(1604,222108462825521),(1605,1148557009375109293),(1606,1711436585461579821),(1607,572024229194088480),(1608,176474837794824),(1610,216198623187435528),(1611,1148553160883462334),(1612,631425288912419899384035377314),(1613,8892402623948269338766),(1614,11437701983007517483017),(1615,1531292599561445461),(1616,1139547059999326365),(1617,1139540462862303419),(1618,136353871872132),(1619,1932097572630560800),(1620,1148557009375502556),(1621,8855419053362740609158),(1622,3099219652963989602310),(1623,1026937827122905220),(1625,5192923328738667914020240177209492),(1626,9445872508951535780027),(1627,77380587593326032367927453),(1628,1121528813467697359),(1630,1026940575633998021),(1631,8412697199442405212308),(1632,1144031413340717084),(1633,2941239),(1634,122408425186410819356295234),(1635,572008833883791398),(1636,986405430476644500),(1637,1535794549719973938),(1638,6913040437),(1639,463926291654377480),(1640,1148557009912430780),(1642,13577366650332836921392),(1643,208915598663771),(1644,1080987069898653895),(1645,76472859940697968619978892),(1646,1585335794821480477),(1647,1535784102480298022),(1648,9445881518900173586555),(1649,1589824000480419869),(1650,8892357587952733921380),(1651,1080983771162443888),(1653,1139536064413335652),(1654,9076843046387410583686),(1655,1076465321214787637),(1656,194067023839240),(1657,626467786025566783427774414983),(1658,77380587593335930254500013),(1659,1148554809278374045),(1660,77380661420849021933371598),(1662,7859258800048003850292),(1663,1144052860663341242),(1664,1040449722295435396),(1665,1031448024021835924),(1666,66498484090639526938181777),(1668,69825901371479),(1669,140204444623080),(1670,12987985061900917964832),(1672,139102651064477),(1673,130307430326404),(1674,140752589643933),(1675,279249567726411793),(1676,572024230268166182),(1677,7674638256168252850309),(1678,9408961004756541432034),(1679,131407076188294),(1680,1148557008301686944),(1681,9335178533710866424028),(1682,1139534415078654100),(1683,9445872513900143747292),(1684,9335137998564702724284),(1685,1914091971422060592),(1688,16510542034),(1689,8892375604549394137252),(1694,136903627292819),(1695,196819494412375),(1696,1661881594988331040),(1697,34156213124709237045723168),(1698,62870636653085369849487496),(1699,9335178527112722612397),(1700,990912328840544404),(1704,74357756494929049721421957),(1705,118211527434390),(1706,37782732329137192617812006),(1707,1121526065091354820),(1708,6161933176283358888070),(1709,1121527164602982497),(1710,140204713124030),(1711,1153045214430683343),(1714,3099179117818564100100),(1716,57128128270896396512624776),(1718,29319919527921814218211350),(1719,4612122917624860639254),(1720,9224480049372071608498),(1721,20669964308),(1722,238057085599776),(1723,1139543212782297220),(1724,1585320401457348637),(1726,21476401329),(1728,9445881516149313994914),(1729,118780872923779590154469442),(1732,12080947341),(1733,77077913146324988097437841),(1734,77380661420850671200813262),(1736,140754603090095),(1738,1153061704084750486),(1739,15237906891035434999890),(1740,16846086279),(1743,1153061709118578919),(1744,1139528917520588948),(1745,17114521813),(1746,72844237712862870622011528),(1748,1148550411634647238),(1749,72845455396146612939227281),(1751,77380144857966262831538351),(1752,135254628819079),(1754,140203907621072),(1755,9445746389467654258838),(1756,1387155418031472669),(1758,860291444757594268),(1759,1585320400316006429),(1762,8707908163813707776172),(1763,175930383654944),(1764,9335178530960543547549),(1765,175928370511889),(1766,238047824592916),(1767,14430101639),(1768,140752589652125),(1769,9335137996365948010660),(1770,197370860421158),(1772,71637304308265030409142420),(1774,1878068121400131637),(1775,1085491220020043936),(1779,87970997665813),(1780,1144032512986611838),(1782,1153061706366836926),(1784,21475221536),(1785,1540287703248683030),(1787,123709018448029),(1789,1135039063399170237),(1791,76473265944715673285705885),(1792,15089819494550180372486),(1793,1878069770600489028),(1795,4237560836368527143661732561939059442133909510),(1796,8855432568010047725680),(1797,86321596006535),(1798,65893504545895159423975566),(1800,9482747966750479745108),(1801,15385147558008279416877),(1802,131957436235919),(1803,1603336999258464292),(1804,170430141087763),(1805,13503584176538181550119),(1806,131951059804241),(1807,1139534415213011125),(1809,1153061709319692351),(1810,140204511649967),(1812,1148554810352263394),(1813,1657386792662081584),(1814,8560320698774942154901),(1817,193520556802065),(1819,131954080358574),(1825,1585320401457242144),(1826,1130524467044843668),(1830,21475205152),(1831,237503035449436),(1833,792315781208162599688567537696),(1834,1787976885251268612),(1835,69822545526806),(1836,15503909011),(1838,446468079699696563647250194224706793029698),(1842,626467786025566783427774414995),(1843,1022438075987951764),(1845,1139547611097530583),(1846,32038969473756369778688004),(1847,1612345298024448007),(1849,1026938368556441637),(1851,140204713124078),(1852,38387564232374426289029168),(1853,14093884489946423287870),(1854,136905774579814),(1855,1008926177124515936),(1856,262470492037476332790507159556),(1857,222122824515616),(1858,1477234009930588228),(1860,1387164214124494868),(1862,116010960257179),(1863,118208238616711),(1865,169330495365149),(1866,103915929854108),(1867,72544109497576526230200526),(1868,119687567288493311217205314),(1870,71335183677958597782306964),(1871,9076870067985173766183),(1872,76170591758968490735272132),(1875,1148550411634647206),(1877,9076870068535266394247),(1878,170431215026229),(1879,262470492369526738817313333252),(1882,8707894651364685815941),(1885,19932160053),(1886,463926293131092053),(1890,55528894365704),(1891,9445881521099197178046),(1893,170436315299878),(1895,981894132925939847),(1896,11678310551),(1897,1761478),(1898,60150036978055297937506438),(1900,1139534415213011140),(1901,1139534415213011077),(1903,13577375657532226019376),(1906,3578947602616963858461),(1908,1603338098971418677),(1909,1540300898462031959),(1910,1711436585126027349),(1911,15238406777398121447462),(1917,572025879736934453),(1918,20871782462),(1921,169331569106994),(1928,202317723697232),(1929,21475762238),(1930,208915598770235),(1931,13429788191944442781740),(1932,175929444253741),(1934,14647034586384019038212),(1937,15385147574503235821645),(1938,93091199117336788429078534),(1940,86321596080263),(1941,170435509993494),(1942,1612356293946564646),(1943,1585320401323032605),(1944,227056064118871),(1945,1585335794821341216),(1951,2150185509078721687468452836917285),(1952,1657386791655301168),(1955,1711436584052170821),(1956,25502392427),(1957,169331569106964),(1958,508966136889983024),(1959,1153061709319823535),(1962,162730942308357),(1963,169328347815956),(1967,14093884491595489198127),(1968,7305658333200229924999),(1969,119688268305299409180672066),(1975,196819964190790),(1976,1085497268072390852),(1980,631424986976148929154229993622),(1981,32039855025580842439712786),(1983,222108462866476),(1984,1878056576125411410),(1986,1135026966690889852),(1987,1035947774888738918),(1988,9408979013656687059101),(1991,9408979020803512639650),(1994,59243416400319521383055493),(1995,14020912673430140526628),(1996,188022327492615),(2004,10804756496),(2007,783720904035377307),(2011,110628150043578852197384245),(2012,9371648620262064889941),(2013,13577312601638340788271),(2014,32039855016569794759639046),(2016,15385048483766427336781),(2017,139648111247486),(2018,63473212919793457863606151971569352748),(2021,5111761501465224958596606862622853),(2023,16644235396),(2025,1117016417478754461),(2026,1117016417277452433),(2030,4612194980716792684626),(2032,4169419077552741957661),(2036,77380587633869427754934492),(2038,3023169),(2043,1013431426018943123),(2047,9150657044827889516646),(2051,9445881521099868348518),(2052,1148557008704381135),(2055,74357830281905344559440047),(2063,2535563671855448907461402672087084),(2065,562996688168853533),(2066,9150670551779823460556),(2078,9371648620261259255829),(2080,59380540940341),(2081,30528513261094473681895444),(2083,4990062092083231716573771790172182),(2084,170432825974837),(2087,180326417072145),(2088,1121528814003601508),(2089,1477242806694625297),(2092,74357756494929049721421958),(2093,1914091971422199856),(2097,837764099563708551),(2098,1116978476005171285),(2099,21103786620225480697445307646606786604),(2101,170980971159605),(2103,8892407130847169839230),(2109,614084758006532751171349880980),(2110,69825901404213),(2112,69825296908320),(2113,9335174033410109513908),(2114,98967590576263)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749243 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ed440783e90b95 0x1ebc0ea8035016a 0xec42b183a90746 0x93c12d846f1b8a) (w 0x242412a8b070416 0xdcc38487c1076e 0x13ec2a283610b22 0x186c323814f11ce)) (q (w 0xb420a7c295083e 0x16146208c29001a 0x82c10a85b51b8a 0xe04679425589f6) (w 0x13ec58385bb19da 0x96c34b830484b7 0x186c2a2836104aa 0x223a12ac07b083e))) (q (q (w 0x1d64407825b834a 0x162c033806d01a6 0x9bc0e28295091a 0x203c0368ec485a3) (w 0x128425587cd16a2 0x2d444fd43058d32 0x27b4407842b0356 0x3b1438585fb00da)) (q (w 0x20b43ac8db9122e 0x23642508699060a 0x2bfc484826f05a2 0x954473888d038a) (w 0xa5403d814f121e 0x90203dc9550506 0x71448b414f898a 0xa0c01042558506)))) (q (q (q (w 0x26fa182c05d05a3 0x273c5f6437380f6 0x242439285f5027e 0x714010887304aa) (w 0x64c141807b116e 0x175420d890884ab 0x31f428c85910ac6 0x239c27d854506c2)) (q (w 0x3e4416819304aa 0x22dc061837300ba 0xc9406988d900f6 0xdce01b898684ab) (w 0x151c1c8906f208d 0x9bc13389091382 0xea648080050c36 0x7741a28b6b11cd))) (q (q (w 0x274415d84471e06 0x1c8c3928931125a 0xbdc17983a90622 0xa0c0d7893b1ade) (w 0x36fc74c8cdc8753 0xa6c0148bbf0d5e 0x1cac4e8898f1ae6 0x1ec48080050e4a)) (q (w 0xdcc09643b78506 0x203c484819f0a8e 0x4341db8a6f17e6 0x275430d83a90216) (w 0x1bc19043a98506 0x35a21dbc12d081a 0xf461482ed0132 0x3f0c092893f0672))))) (q (q (q (q (w 0x654416880f076e 0x243c1d4818f0326 0x1844202805d10be 0x232421b8413082a) (w 0x22dc12a88d90dfe 0x2be440742ed80f6 0x16d41e88b7b04f6 0xdcc82c8c2b0ac6)) (q (w 0x146419b8b0f139a 0x2bd42a28361165e 0x191c57f810716fa 0x184420a841305da) (w 0xc94061861b086e 0x22dc12a86ff1192 0x31212ac2c100f6 0xbb603d88b710be))) (q (q (w 0xdce47381071859 0x31f432c825d0005 0x23241b984fb0a8a 0x2424269861b05da) (w 0x1ec45b8255163e 0x1aea12ac2c100ba 0x1ec45b8255085e 0x24944998ade84bb)) (q (w 0xb0414942ed8aca 0x210430d8ced0026 0x82c1078b0719fe 0xd8428c86550b1a) (w 0x25521d4c4fb0a8a 0x10ae484841b8e0a 0x20b4237c2d11651 0x243c42784b111b2)))) (q (q (q (w 0x175428c452d8856 0x1ec06184fb06c2 0x2ac453e45b58a8e 0x1c2438687950fca) (w 0x239c4aa82831e06 0x1aee7bf893a8b97 0x4fc57a85b50b95 0x95423883250b7e)) (q (w 0x2324083890e8b6b 0x1ec45b825d0856 0x30c1d485b511ce 0xe9c03d88b7085e) (w 0x14b212ec5b504aa 0x239c2da89090866 0x22dc12a825d18fa 0x104421a425580f6))) (q (q (w 0x22dc1b9895484bb 0x30c12a87af1212 0x1dda09fc13f00f6 0x3b407e8de913d6) (w 0x23241b9c4110a62 0x1ec12a88b7027e 0x22dc12a8372827f 0x265c001437380f6)) (q (w 0x4fc34c84d304aa 0x30921d4c07b116e 0x177482c87b9075e 0x104c1c585a920de) (w 0x186c21c843d0c22 0x203c0cf86a30a8e 0x17443a872514de 0x2324083890f0582)))))) (q (q (q (q (q (w 0xdcc1d488d9116e 0x30c3d788e7027e 0x21f209fc07b04aa 0x30e426284c104c2) (w 0x122466e86f1139e 0x1f9409f80f9105a 0x1c24386877b0f2a 0xa0c0e2829b10ea)) (q (w 0x41c48782c100ba 0x22dc00283a911b2 0x30c12a87af11ce 0x1ee1b988c900f6) (w 0x252209fc983195d 0x112212ac0111342 0xb121a6c10f069a 0xb22162c4750c62))) (q (q (w 0x134004437385f2 0x170c548829f0013 0xa0c17c87190e1a 0xada1d4c7f3053f) (w 0x2614182b90012 0x2a0a215cce309c9 0x170c548810b03ba 0x10ce08d801c885f)) (q (w 0x10d617c82f709dd 0x1a12224c2f900f5 0x3fb4431452d8b62 0x1c1463745b584e6) (w 0x17640d08acd19ce 0x14b4160805d1aba 0x1a4c22d855b18fa 0x245445c445b85e2)))) (q (q (q (w 0x17438285d91812 0x31f416088d31196 0x112422d82f10ab6 0x3b3c0c68b6a8a5b) (w 0x3e40458186831b 0x1ee44f48e0b022e 0x2c206893c8117 0x22c08c811d0316)) (q (w 0xd8400186750332 0x232c27d85450152 0x199430d82950e0a 0x1a44469868b0bb2) (w 0x116c29689550117 0x112600a82f10892 0x234c1378c791195 0xb0402e82830ab6))) (q (q (w 0xd8433d808a88b7 0xb0402e845b18fa 0x22e22480150cca 0x9bc35187a90ab1) (w 0x22c03d86470b7e 0x98463c857286c3 0x1c6c52087ad040a 0x19b422e839b0782)) (q (w 0x2f2c1cdc64b089a 0xa0c05787e50fe6 0x1429082c100ba 0x1ec31788cf0892) (w 0x379a1b0c3610116 0x170c4aa445b80ce 0x16146ab445d8216 0x2a8c68084bf1cfe))))) (q (q (q (q (w 0x174217845d06b2 0x10be2a2861b0582 0x22e222ec2c118e9 0x24c403d845d085e) (w 0x234c13783090e46 0x321c4aa442f95fe 0x1c944e8842f1196 0x2bfc469826f0612)) (q (w 0x5404583610bb2 0x129c7f4408b8892 0x114c1ac860d0022 0x209a1b0cd0108a2) (w 0x22c425589d11b72 0x170c05e84ed0e22 0xd84085811b0246 0x2f0418340bd8506))) (q (q (w 0x230a183c18f0356 0x128c458804f017a 0x287a05ec4ed092e 0x23840e280bd031e) (w 0x36e441040bd8506 0x27443fa83619152 0x9bc427830f0e4a 0xa0c0c781a7024e)) (q (w 0x128c44984f2885f 0x31e44b6898088bb 0x9bc14184ed0956 0x13cc63c88a889e7) (w 0x2f4217845d04de 0x31f457f82c100f6 0x186c34c8b290506 0x2d1c04740bd8c8e)))) (q (q (q (w 0x128c00880170036 0x186c34c8a51094e 0x2f605e83c52012 0x2744392830709d9) (w 0x1a4c2ad88e1190e 0x2f2c619839a878b 0x18bc05787e50fe6 0xfea1cdc283000a)) (q (w 0x275a1fdc5b1078e 0x339c68a84951546 0x42c2788acd07f6 0xc1c53b82b903ba) (w 0x1c0c4e889310e4a 0x186c1e288e1190e 0x1ec2ad86930506 0x5405e85d90736))) (q (q (w 0x31f404585210892 0x14841cd807b0d26 0x112404580bd0bb2 0x10cc6804307802a) (w 0xc1e1838954878b 0x2a442cc81e31c0d 0x24c44e8844d02b2 0x1f943f980bf0aa6)) (q (w 0x395c16787230e4a 0x141378f13015e 0xb3e16482830c5e 0x176418382c100ba) (w 0x54224808b017a 0xae405f8920885f 0xa0c002863314ee 0x52c21080e48867))))))) (q (q (q (q (q (q (w 0x1c7c36186d1046a 0x2fc35b89210d52 0x1453b82b903c6 0xa7414d81c30866) (w 0x24c414189d107da 0xa740e184330c9a 0x274449983ed0536 0x1c8c39288dd1262)) (q (w 0x1741418f130e0a 0x1ec3498c7d0582 0x2f42ec8307085e 0x22c22480150a42) (w 0x3b40ae831c8117 0x104437f825d173a 0x2fe1078292817b 0x27a416085892109))) (q (q (w 0x2a46ab87af14b2 0x2a630d84fb0a8a 0x1cf2072c6b90789 0x382a0a5d04f1736) (w 0xe2c2d490590f72 0xc1e2a3808b0c36 0x162a0b9c05702e5 0x4462043c581be)) (q (w 0xa4429a831c8843 0x104412e86ff1146 0x10be2a284fb0c36 0x2342219c4131991) (w 0x24cc2b281790426 0x1ec348823e8427 0x11260cf8962847f 0x13ec22ed0591ab5)))) (q (q (q (w 0x12562a3808b0c36 0x125445482b1047d 0x54045861b0a8e 0x17c00e423f8892) (w 0x1141d382be80bf 0x38dc5e4817502da 0x1c45a980bb012e 0x11240cf805f01ea)) (q (w 0xafc4448820857f 0x191c26988e104de 0x13ec2a2845c857f 0xafc22ec08b0c36) (w 0x8fe224808b047e 0x10cc5a9809904a9 0x1c8441080f900be 0xafe470826f07ca))) (q (q (w 0x17424ac2f90735 0x156c279c2c100f6 0x22c29082bf0b7e 0x8fc22e82bf8c8e) (w 0xb040b4423f8892 0x2e4127822b04f6 0x356c82c8763012a 0x22c30d84fb0a8a)) (q (w 0x4bc0a94169833e 0x27dc39281830dba 0x2e412f822b0622 0x67c08b809500de) (w 0x408c4aa412f80ea 0x4bc15f88a9080e 0x64c2448b3100f6 0x8fc0b480551042))))) (q (q (q (q (w 0xc02097c08b002a 0x1a8c12680bf817e 0xd04160862b0baa 0x134c30d87af0a32) (w 0x22c6ad854509f6 0x25742c741538026 0xa0c14d807b0e06 0xa4c02e89bb0602)) (q (w 0x191c30d820f039e 0x22c6ad854509f6 0x7520b4c1bd0026 0x54c0b481838582) (w 0x19f40c641698c8e 0x2e8420e88410c8a 0x83c2c481cf0526 0x356c2a284fb0306))) (q (q (w 0xe141c080130116 0x60c50c87ae8307 0x191c30d905902d2 0x22c6ad854509f6) (w 0x15146ad8d5102d3 0x60e045861b09f6 0x63630d90591a39 0x1214262872d1ca5)) (q (w 0x350c37a87c708ea 0x19fa11fc0051c56 0x22a45ce860d0c52 0x16444a584710902) (w 0x23841f5818d047e 0x9b446e861b1c52 0x2014437807b032a 0x2c045812f0306)))) (q (q (q (w 0x12045ce88a8849f 0x93c308894b08e2 0x22c0978183100a 0x15c5e9823e849f) (w 0x184400e88e100b2 0x10dc078855b025a 0x11c424088a901f2 0x1c8441088dd0c36)) (q (w 0x20840cc894b0116 0x93c43383e70e42 0x21bc136819500f6 0x22c0978183100a) (w 0x60e41c807a825f 0x28c13f808b10de 0x17a051c08b09a6 0x17e165822900e2))) (q (q (w 0x24cc1878c390869 0x13943c2877b0e5a 0x2f9463783b3047e 0x29d402f8471095e) (w 0x67c46e83d501f2 0x8a602a826f0b7e 0xbdc21a8b150b99 0x24cc3e0830f1872)) (q (w 0x1e143bd877f0e5a 0x2f9427284c50982 0x8a445484810056 0x23741ea80051042) (w 0x22c290872104de 0x9bc051880507aa 0x1ba403581ca8057 0x3a6453b820103fa)))))) (q (q (q (q (q (w 0x13bc21a856b03be 0x1f0461c8e2b1e22 0x1ca4498893314be 0x1439187250e4e) (w 0x72e26e855f04de 0x1a2458a862d1759 0x3c4c17882f705e6 0x137403d84c10396)) (q (w 0x1430d85210abe 0x72e045826f11ba 0x1f0417984351c55 0x72c3c2877f015e) (w 0x9bc46e808b0a42 0x384c3de82688397 0x17414181cb0ada 0x31bc1d983c90582))) (q (q (w 0x17c53a8471095e 0x16fc0cf83d501f2 0xac0c9882100aa 0xae05188050116) (w 0x8142b685c103b5 0x309c7364055840e 0xa0c0028719015e 0x2c5417b806080bf)) (q (w 0x194426284c10ad6 0x1e143f284dd1872 0x364070805500be 0x120446e80050d62) (w 0x22a4158807b12aa 0x4bc1ea808b0056 0x238441c84f28057 0x191c04585210056)))) (q (q (q (w 0x146402181688057 0x151427d85d71aae 0xf2474b808b1ab6 0xac27d85451ab6) (w 0xae04584d3025e 0x1c9428c89d11835 0xf942e683110ac6 0x3a5c53d405584de)) (q (w 0x2c4c04a87af02a6 0x29a40c78801037a 0x1cb43868bf314de 0x2c3b181170f8e) (w 0x134c30d90591c56 0x16442a284fb0c8e 0x17404588bb1ab6 0xac461826f0582))) (q (q (w 0x38a424a807a80c3 0x18432385210b7e 0x22ec27d82c100ba 0xe6c0c1402b8056) (w 0x18604586470a42 0xefc03d40a38b7e 0x151c04582f105f2 0x4bc0518954825f)) (q (w 0x28c20d88c28147 0x21e464341698056 0x1c140154183838a 0x192a0e5c2c100ba) (w 0x16c43a141db94d6 0x67c1db8e090216 0x53c66e4207882a 0x10e421e8207104e))))) (q (q (q (q (w 0x17d43188a7d064a 0x24c414180050c5a 0x263c38487950e06 0x202438687e50e16) (w 0x321c4e8872514de 0x81e7bf82b8829f 0xedc742810b0e36 0x10dc21e80f1064a)) (q (w 0x1934413847108ea 0x15bc2b8814f139e 0x23d4141800503b6 0x2c143818931038a) (w 0x1c343f287090f2a 0x1c945378809033e 0x3c64588c8713a2 0x55c12f80750161))) (q (q (w 0x2540c984890de2 0x4a407c89df104e 0x186c45880f101a6 0x1ec0e28283002a) (w 0x5a4381895d0b1e 0x1c945378809033e 0x22c0158c8713a2 0x60c0e582c100ba)) (q (w 0xac04582c100ba 0x4bc0e580608057 0x392015c02b12aa 0x1d60158061802a) (w 0x10401f87af10d5 0x63c038840d025a 0x1eba01fc08b0326 0x20140968037006a)))) (q (q (q (w 0xfc3da870501ea 0x63c015811900ea 0xb0402e808b032a 0x106206811c807f) (w 0xfc41388090232 0x22c0c78193032a 0x125201fc02b002a 0x15141ad40f18c8e)) (q (w 0x209c25f80d31f52 0xd64358894b11c2 0x114424081832046 0x256408e88b1080a) (w 0x174078807b1b46 0x191c00a84d30a42 0xac08c86570116 0x15944e883608253))) (q (q (w 0xf9418882250e4a 0x2fca0a7c19904de 0x34c14e89d10e4a 0x62c49e8071025a) (w 0x34742c8867b029e 0xa0c08c808b0c52 0x25643088da30016 0x284c4b0414f8056)) (q (w 0x2c02e861b029e 0x46422889590c1a 0x1f0402a414f8056 0x1ebc0de829b0e12) (w 0x15146ad84bf0b22 0x18442288359029e 0x46432b808b12b2 0xae02e82830056)))))))) (q (q (q (q (q (q (q (w 0xac03d82f9059d 0xb0402e812900ea 0x42c795402b807e 0xaa01fc4550802) (w 0x12b41b0402b8146 0x158c4e8865b0966 0x18e47898f4d0e4a 0x36c4509405584de)) (q (w 0x388c02a407596e6 0xf9403a866918de 0x23431c8b290506 0x186c47288e115e2) (w 0x156c332802b0116 0x20ac08c8ed480ab 0x414c6dc8067101a 0xd143868a4915a6))) (q (q (w 0x33b445a87c70f7e 0xa0c00584270b9e 0x17407283e504de 0xb04046859115e6) (w 0x13ec2a28d5b18fa 0x22c30d855b00aa 0x2fa02ac02b002a 0x63412683370026)) (q (w 0x23409d84270152 0x13ec015861b0582 0x5ac0458d5b0a8a 0x41c45440758cca) (w 0x2a645d80a3809e 0xac02a807511ca 0xae40858b1280ab 0x1c644ae866d0bf2)))) (q (q (q (w 0x21343e387bb031e 0x22c13782f91c56 0x1d62c8805500f6 0x2d457c8231161d) (w 0x230a05ac25f1782 0x63c5dd84c71da6 0x15c00580b51626 0x15145b587db19da)) (q (w 0x1d448388e109f6 0x16a41e883cd0792 0xbe4015861b0b22 0xe04045805500f6) (w 0x28c5f488ba80af 0xac02b8d5b11ca 0x377459440578116 0x13e427181110cce))) (q (q (w 0x1c6c498898f0dae 0x1c8c392872b06fe 0x21341878c010b32 0x237417c80050a42) (w 0xf9402b8c6f0722 0x1ec57f88e104de 0x2394051808b00aa 0x10440240758056)) (q (w 0x63c0c981951042 0x22ec00a811900ea 0x22c01588e50146 0x22a425680bc8083) (w 0x31bc05188bb0082 0x15c015801511ca 0x19541d68ea08083 0x10bc4e68ba10822))))) (q (q (q (q (w 0x13ec00a808b09a6 0xb5203acc7d0a8a 0x22d42c280b595fe 0xac1608075115e) (w 0x151427d805700aa 0x1d604580411ab6 0x1cb42248add0ffd 0x39ec6ab87f3073e)) (q (w 0xac09d88a50b0a 0x164402a807b05f2 0x15144f4808b1ab6 0xec430d805709f6) (w 0x2fc160873e817f 0x1d44f4800b002e 0x151427d80570c36 0xb0405a40758082))) (q (q (w 0x85a05ac54509f6 0xe9c1608dc510aa 0x4ec04785851aae 0x13ec02b80550056) (w 0x22c0208d5b0a8a 0x2d205fc075083e 0x216c68040e58b0a 0x394351859f0676)) (q (w 0x154015801509a6 0x39663e808b1ab6 0xb0407284211f09 0x151403a841f017e) (w 0xac02b804109f6 0x239405486570083 0xa4c42040578056 0x31042dd8413042a)))) (q (q (q (w 0xe141c48aff0c76 0x203203ac54509f6 0x1fcc3968add0892 0x54c73d85dd1b12) (w 0xb0403a88c70d46 0xbe401584d318fa 0x16441c2805500f6 0x2c009808b1ab6)) (q (w 0x15c27d854513d2 0x4e30d80410712 0x85405e8e650525 0x2d43c185bb0caa) (w 0x15400a861b15fe 0x13ec02083850712 0x1514160808b1ab6 0x1d602b801318fa))) (q (q (w 0x10c63580cb0681 0x1a8c2ea85191aae 0x105c63e829100ea 0x13ec2a28d5b0026) (w 0x154020838500ae 0x5404584d30c36 0xac2d483ca8027 0x15642d84528083)) (q (w 0x22d470b829f0f31 0x1b0401f4057838a 0x4fc192835914fa 0x15407a80570a62) (w 0x1041c5861109ea 0x20ac2a384ff0c36 0x4bc2ad807b1dca 0xed402e81c50506)))))) (q (q (q (q (q (w 0x10fc015808b0026 0x13d465f8056807f 0x19b2020c4ff0c22 0x22d402b85f50752) (w 0x104409f4055838a 0x1041c5859100aa 0x3b94415854709fe 0xa0c097855b00f6)) (q (w 0xac0458013038a 0x162c45a4041887e 0x10202ac0d301f2 0x15401f8381070a) (w 0xa0c0978ee51056 0x4c1da805d038a 0x32ba01fc08b0056 0x42c183840d0c22))) (q (q (w 0xaac501880d1f52 0xfc09d88c7098e 0x1ec772882b00aa 0x13fc045812f0ab6) (w 0xed402e81c50506 0x17c201fc02b0026 0x10340968caf082a 0x280c155810b101a)) (q (w 0x13047294041898e 0xaac3948329098a 0x2034285848d032a 0x1409683b700ce) (w 0x66413781c511fa 0x15e14180211056 0x3b4417887dd13b5 0xe042d8872f0d12)))) (q (q (q (w 0x15c0858a4504aa 0x84415860d082a 0x18a420040578506 0x2d746ac83c707f6) (w 0x1234036880d0132 0x2c50d8325007a 0x4fc65784390b62 0x664020807b00ae)) (q (w 0x186c09d88c70866 0x9bc0e284ff002a 0x241c010882b00aa 0xed402e8283007e) (w 0x106045802b0026 0x15e020861b0f01 0x2044033825b1019 0x15c45a832b091a))) (q (q (w 0x8441580550082 0x71401f890704de 0x22c1da805d0506 0x2dba01fc0130056) (w 0x29e417482e103da 0x27ac00b86110a76 0x2942020c18106be 0x204440440558d16)) (q (w 0x1c408e40579782 0x22c458832b00ae 0xfc57f8013002a 0x4c1378ec480af) (w 0x174033805700eb 0x4640cc82c1025a 0x209c1e28b2880af 0x2bfc009802b1162))))) (q (q (q (q (w 0xac59440a9807e 0xbc42958aa8816b 0x1a2c3e78c7912a2 0xcac41b807b011a) (w 0x2d414180211036 0x22c01f861b04de 0x15e00980570152 0x368424d8be91979)) (q (w 0x5402b8531017a 0x15e01f801309fe 0x2a6208815d13bd 0x2a4458858b1651) (w 0xfc57f80130056 0x3cfa054c05701a6 0x17d42e8850707c6 0x27c44cf89c3163a))) (q (q (w 0x16644ae89250f82 0x1c9439485550b36 0x141878bbb0e46 0x255205ec2f904de) (w 0x2a41378013106e 0x3d40208b46817f 0x19a4090801501d2 0x162c40d40418d16)) (q (w 0x2ca414186f10082 0xac13780bf00f6 0x15c069803f0026 0x72020c08b0152) (w 0x104407e80ed02ba 0xfc57f80570082 0x230c182881c8083 0x13fc08380f901fe)))) (q (q (q (w 0x4c015846e80af 0x162c45240a98116 0x25944c0807a817f 0x158c7b0835d12fa) (w 0xf9403685d10ffe 0x19c05f804f1412 0x1f04580820303ba 0x71474487090d56)) (q (w 0x3d402e801d0506 0x2a443680f701d2 0x22c02b80d304de 0xfc57f80130082) (w 0x2fc0bf88c2817f 0x2bfc009808b00ae 0x2b6202bc041007e 0x3d3c53c816d02fa))) (q (q (w 0x1f4501807b0d16 0x4b43ff810b1412 0x186c03a806700da 0x2bfc02788b1002a) (w 0x21b451281990116 0x2bfc02788b10152 0x1d601f804100ae 0x31142b187bd1e21)) (q (w 0x1ec345877119a2 0xcac43680b5106e 0x22941f2826f0152 0x5404580751186) (w 0x10401f8aff0026 0xb44258881c80eb 0xac0458b2916fa 0xae57f88c30026))))))) (q (q (q (q (q (q (w 0x1a2c03d885912a9 0x1d408388c30056 0xfc57f804100ae 0x1e62009c01309fe) (w 0xc0c0c4402b8daa 0x2b845c1403f812e 0x3bc09a803f17e2 0x5b40418bf08083)) (q (w 0x3fdc18f4057807e 0x4462f407592a6 0x22e17c816e80f7 0x2a630a84311bb1) (w 0x2e4059822b0121 0x2d600b8caa8123 0x2fe2548ff70932 0x1daa05ac01b0169))) (q (q (w 0xf040dd40cb8aca 0x120419580ca81cb 0x11d431889368197 0x17fc51340ed8982) (w 0x1ee00b807a8223 0x4a626084771ad9 0x2942097c62f113d 0x2d209fc699107e)) (q (w 0x76a05ac49f0966 0x1c2438687950fca 0xf245bc414f8536 0x1af467c867f0702) (w 0x13c40d384bc82a7 0x55e1c4838109d2 0x5a614182f91541 0x9ac2b481c9134d)))) (q (q (q (w 0x5b60f28c1c82d7 0x173a0b7c2f30411 0x18b42c8864d043e 0x186434986830d0a) (w 0x5fe13a8d1a82fb 0x1c1a0c0c6df00b9 0x2cca0c1c013044e 0x131426e418d8026)) (q (w 0x335c26841bb87b6 0x72e547805c8393 0x2192082c10500b9 0x36bc34041db87ea) (w 0x33d46de41ed8b5e 0xaca104c6390d02 0x1314721421788ea 0x8960f58834843f))) (q (q (w 0x114a07bc0f700b9 0x67c4974227876e 0x8ae1c485f28453 0x2a9211fc28f00b9) (w 0x47a126c63108ea 0xfdc574411f81fa 0x24a411c8660849f 0x265c0ba860d076e)) (q (w 0x68407c821102ee 0x1f9456242558946 0xb8c02e425b8ec2 0x7360e6805c84d3) (w 0x17207fc0ff00b9 0x40402e427b855e 0x3be077805c8203 0x172075c0eb00b9))))) (q (q (q (q (w 0xab402e40fb81f6 0xa3e14a82ea84ff 0x172148c2a500b9 0xa3402e4293854e) (w 0xa6e16e805c851b 0x17214fc2df00b9 0x74c02e41cf839e 0x75614a81d483a7)) (q (w 0x172152c2a900b9 0xb9402e42a785ce 0xaae570805c8553 0x172156cbb100b9) (w 0x2fec02e42af94ba 0xafe42e805c8567 0x172160cc8b00b9 0x100c02e42cb986a))) (q (q (w 0xb46500805c859f 0x17216ac96b00b9 0x3cc02e42dd9c3e 0xb7e51c805c81e7) (w 0x172170cd8b00b9 0x2dd402e42e3938a 0xb9e14a8e9485cb 0x172175cf8f00b9)) (q (w 0x3e2402e430197e2 0xc1e2ef805c860b 0x172194c2952105 0xa54581435b9d6a) (w 0xe6e5d5805c8717 0x1721d4ca9300b9 0xe3c02e43ad971a 0x8de11b805c871f)))) (q (q (q (w 0x1721d8c29518cd 0xa5c02e43bf90ee 0xf1666d805c852f 0x1721dac3b500b9) (w 0x20c402e43cb8e82 0x106020805c879b 0x17202bc05700b9 0xa54104405d8152)) (q (w 0x22cc00988aa8153 0x19b407289188413 0x3a7c1bb40e58c5e 0x3d47ca42958402) (w 0xf8e396865287a3 0x187c34482d70d09 0x82402788bc85af 0x1904146861687d7))) (q (q (w 0x270419882ec87f7 0x15944998eed203e 0xaac5b6830085db 0xa3414d827a8807) (w 0x15c01f82aa8537 0x106e2d882d680af 0x37cc1a585fb1825 0x20cc178841b11de)) (q (w 0x262c46a89ef125a 0x13943c2872d0ef2 0x22c486890507ca 0x22e46a84710326) (w 0x1cca20dc0fd1679 0x152432c44218bee 0x333445444278652 0x22cc4aa88b3084e)))))) (q (q (q (q (q (w 0x188431f867e885f 0x3b6c6bb8ed88863 0x13c02844399a52 0x27444c4881880a3) (w 0xe2425e84ec88bb 0x46422c446f8702 0x231c41d88b888b3 0x342c34b869d1192)) (q (w 0x12363158013117a 0x231224ac26f1dbd 0x126641d88bd0026 0x2074464810b1615) (w 0xa0c7498a910576 0x1bb44e8893112aa 0x22940f282010dde 0x4c45e883f16ae))) (q (q (w 0x3ab4178817c893f 0x24c43e3812b1186 0x1bb437b820d1266 0x212410088c90dde) (w 0x4c45e887f03ca 0x1f2c452812b80ce 0x804377893312aa 0x9b424f88c703ca)) (q (w 0x20040338013117a 0xcc01a80370ea2 0xa82006c00d1172 0x33344aa40338656) (w 0xa8600988bd02fb 0xbc446489b315b1 0x1c0c4988ead1522 0x79434c82831b72)))) (q (q (q (w 0x255424fc013117a 0x2d5c4528299103a 0x25ea254c2a11176 0x12f614182bb0216) (w 0x229419e81bd0f95 0x27444998e9314d2 0xa8445d84bd0e22 0x231c00988bd03ca)) (q (w 0x4cc46144d18952 0x18a4349869d1192 0x288a099c013117a 0x1b440044ef97ae) (w 0x27f44a983f11566 0x13bc464820d1ba2 0x207435581a70266 0xa0c25e84d10e2a))) (q (q (w 0x255400988bd03ca 0x12a446382a11176 0x63456688c08267 0x11bc51188c9041a) (w 0x127c4638003091e 0x22f409381e50506 0x229440e84d30026 0x1c243ca8ee88543)) (q (w 0x229415088bb1e96 0x34c07a80fd0796 0x2c00988bd0266 0x39cc4b78a688267) (w 0x4cc00688bb12aa 0x362698013117a 0x22ec0098ccd1179 0x23144aa8133918a))))) (q (q (q (q (w 0x17e46ea8f2c8797 0x3cb2254c2f90976 0x134638a84bb0f42 0x13be17c8a910b26) (w 0x12ac452849f1039 0x23244d9813f0946 0x79421388c309de 0x12f209fc013117a)) (q (w 0x51459d82a10e22 0x229400988bd03ca 0x36dc05f8dd08543 0x69c75682f1140e) (w 0x3646058f7e884f 0xfb45598c6d1e26 0x274435587231ae6 0x109c38887151262))) (q (q (w 0x229409582a1103a 0x794006887f117e 0x9bc1418013117a 0x231c464820d1186) (w 0x4b2095c955027e 0x5241f88baf00e6 0x6844fe8acd1182 0x6340958cf7140e)) (q (w 0x3441f88c9041a 0x28b42388a70801b 0x4fc463800d1446 0x22f40f289550506) (w 0x79468c400d8026 0x230a09fc5930257 0x1a7446388c90ac2 0x22f400686990d26)))) (q (q (q (w 0x3646283cb0026 0x29e2106c415195d 0x196c32e80b50e5e 0x297c60c42a18c72) (w 0x9b453783cb8e4e 0x231400988bd03ca 0x67c400800d1172 0x9452b829c884f)) (q (w 0x1c340fe8ab3037e 0xd3c3e387190dee 0x21fc45f899d1c56 0x22f40f2800d1172) (w 0x9bc46282830026 0x3bf475640259186 0x1644554849f85e2 0x4c45e88c3004a))) (q (q (w 0x2314464868b1366 0x12ae2a4808c804b 0x942558ccd1175 0x231400988bd1192) (w 0x1524194848c804b 0x1aac3d082531176 0x2a4427787151186 0x4c45e81e5004a)) (q (w 0xbcc6284025918a 0x1c0c49889ef14ee 0x7948208c870ae2 0x26cc2a4848c8653) (w 0x22e401288c70932 0x12364628133001a 0xc3471589b71e59 0x30e432683990c62))))))))) (q (q (q (q (q (q (q (q (w 0x24cc7018e130ca2 0x9bc00988bd10fe 0x32740b6430d8902 0xe6638886ef1566) (w 0x120435880d3061a 0x22e401288c7084e 0x4c45e81e5001a 0x12344618283118a)) (q (w 0x7942138398861b 0x230c4628013117a 0x295c1a78ab48733 0x9bc3f381e5193a) (w 0x19c503812c8933 0x126438a86ab1566 0xfb40de87cb067a 0x27444998d7314d2))) (q (q (w 0x1c8440e80f90732 0x22fc18688a507ca 0x3445c842710fe 0x7940998025118e) (w 0xa0c4628013117a 0x255424688c304de 0x13447564025918a 0x8fc2ba413383ca)) (q (w 0x147411c8044861b 0x14143e841d183a2 0xa740df81c30bfa 0x98c7dd42398546) (w 0x1054209807a84c7 0x2d0404f821a80f7 0x325a1ccc5ad07a6 0x3a9c47744278c0a)))) (q (q (q (w 0x3ffa246c1dd03ca 0x174224cc1dd03ca 0x91462d44ab912e 0x12e02586b6848b) (w 0x320a0e7c1cf04f5 0x341225ec2e100fa 0x152408344d1895e 0x152277c6970c56)) (q (w 0xbec7af40558c32 0x13ce1f28b7685f7 0xdba27cc281144d 0x1172282c32707ba) (w 0x20f4491450781be 0x142e306844f09d2 0x62a295c53300a1 0x11c205452d8f1a))) (q (q (w 0x2bec1d38642808f 0x152473543a78972 0x12e615880508817 0x2bf2299cad104f5) (w 0x274a29ac4830326 0x18b43a6453b894e 0x1f5c0098f868a8b 0x8240be8ba28a8f)) (q (w 0x3402781070146 0x28e16189b8801b 0x1a3456c417d809e 0x156661f8ba28aa7) (w 0x52412a82c3054d 0x106c4e683211f9e 0x128c21e8857001a 0x5f43e98413082a))))) (q (q (q (q (w 0x41a12ac43f1746 0x1c04794889b0836 0x104e21f8ba30962 0x156e21f81071745) (w 0x65441484131015 0x5f412a88d50326 0x183471288ee8827 0x280c21d8c0f121a)) (q (w 0x156c153833d0506 0x215c2588bdb0bc2 0x42c0be843f1746 0x156e12a88d51f9e) (w 0x27745ae8da507f9 0x50c21d8389070a 0x157e10a820b1d1a 0x2e142b0c9dd0879))) (q (q (w 0x3f3c038819f0312 0x2e8c2af80970416 0x1c421f811302fa 0x156c0cf82551f9e) (w 0xfcc6d5455f812e 0x157c4c584ad0116 0x954085843f1746 0x157e2ad8829033e)) (q (w 0x181468483991219 0x6d428e88ef06ca 0x41c107803b0af2 0xfcc0bf8b5d16b6) (w 0x215c4c5808b0132 0x95446a843f1746 0x1ec21d408b833e 0x83e03f808113ba)))) (q (q (q (w 0xcf42bc85e71d39 0x9d431e81071a4e 0x4403d89f28733 0x2ec641817b07f2) (w 0xfcc68d45738162 0xe642b9820f0132 0x3f3c03f8560841f 0x11419e81068733)) (q (w 0x2c421f8ba31792 0x2c6038819f0132 0xff45ad817b13e5 0x67c21d83390022) (w 0x1ca4135905a820f 0x2d8c2c88e531efe 0xabc117828f1682 0xe8c5db8b890d4a))) (q (q (w 0x241442b8bc90176 0x10fc5d18339008a 0x23e444c83910e36 0x23540d788290252) (w 0x41c303860d00f6 0x22c10783990162 0x9542ad88290abe 0x2e8c42b819f00e2)) (q (w 0x3f3c085841302fa 0x464462843f022e 0x27bc4ae823a8117 0x2cac32640b18b26) (w 0x4a63188b4c820f 0x39ba0bec06d062d 0xa1c0e18239138e 0xa7415185fd050a)))))) (q (q (q (q (q (w 0xdbc011804a835f 0x1204104402386f2 0x12e29080131216 0x83e12588511055) (w 0x148400990650411 0x22dc02788c8845f 0x2624499891e8473 0x4425f8d328477)) (q (w 0x26d40f5871c8497 0x2f2c094874b0a02 0x3c8c6ee8a690c96 0x101c31789d11266) (w 0x95606c80e10506 0x65c1f080a506e1 0x1104371874b1f7a 0x3e644cf8e550996))) (q (q (w 0x1fac18583090b86 0x1c94388873d0eca 0x101c07080d904aa 0x1d24158862f140a) (w 0x192c1108146814b 0x1f943d3855d0852 0x1c3436789ed0e4a 0x11e4245870b13a2)) (q (w 0x2943588d730592 0x296203862f0e92 0x1fec37a83e30f8d 0x67c4bf419784de) (w 0xa1e6618c1284ab 0x202a0a5c32b0295 0x95c096819f1296 0x3a3a147c0250236)))) (q (q (q (w 0x95c70542b18342 0x235414784831052 0x46c50e88b30562 0xfcc3eb411b804a) (w 0xa3e35f805084af 0x2d0c1708d450601 0xb260f28abe8563 0x94a0a5c1c50295)) (q (w 0x3ba475d878f13de 0x45608a8d3c862f 0x274449981071ae5 0xdc66668820820f) (w 0x232a1c8cccd0e9d 0x99c1e14399999a 0x371c185831105ea 0xf860148d6485eb))) (q (q (w 0x5c21f1c1911015 0x14ea077c13501de 0x18e423d43fd8d36 0x11ee5ef86608827) (w 0xc72280c4b112f9 0x48422a431d802a 0xc74298889b0c3a 0x48600a8321063e)) (q (w 0x7948358a910eed 0xe2c277874f0c32 0x4843c387d70a8e 0xe1c18e8323003a) (w 0x1d4c00a8383071a 0x54190831d0736 0xa0c83589768243 0xe2c22a81e50e9e))))) (q (q (q (q (w 0xc8418f831d0646 0x1f5c30e801d0a8e 0x1d4c1c68121011e 0x255400a83870706) (w 0x486349818c811f 0x16e20c6c1a50819 0x1884115431f8702 0x1d60dc80748457)) (q (w 0x36320dcc07107a1 0x3c0bf43218026 0xe0e0098bfe82ff 0x29021c3c01311fd) (w 0x13140eb438b8aaa 0xe362aa843483af 0x1021cdc74900a1 0x4c16b40198032))) (q (q (w 0xb5e6aa80508083 0x15a1dbc1a5076d 0x3c25e40578336 0xf460cd8402801f) (w 0x118a150c0150541 0x1a3405444038386 0x1036301850a8153 0x204221ac2831461)) (q (w 0x16fc138445584da 0x23e047889a84e3 0x145c28d823303a9 0x7ba231c9550467) (w 0xca43a744bd84a2 0xc7404789550466 0x226c00987890646 0x8ce4aa889a811f)))) (q (q (q (w 0x8cc00983910f11 0x226c00e808f0a92 0xc0c2d98040803b 0x18343c68458811f) (w 0x4643108f790316 0x120432842338332 0x1c343f18f96863b 0x72191c76113da)) (q (w 0x4600d80170022 0x5e08b81130039 0x4c00dc54b0c55 0x255424f82328653) (w 0x4c466836911a6 0x189433f439191aa 0x116630c81190642 0x1d2c38d8e550869))) (q (q (w 0x193432886310ad6 0x100e179840289df 0x142e25783370879 0x186404680030c55) (w 0x36c06a89b4811b 0x12440d783d903ce 0x193455c85cf0a52 0x27bc3448be30b22)) (q (w 0x1c9449989d10e46 0x6be1a587290f82 0x79e0a886290d79 0x1864009801d082a) (w 0x186400981e687b3 0x282c17881ae83cf 0x1ec584818f17e6 0x18641ec81e70c1a))))))) (q (q (q (q (q (q (w 0x6be137864703ca 0x38640f4840302d9 0x1c2449886ab056e 0x79e0f282830e06) (w 0x1f2c19b833d035d 0x3540de805f0fca 0x29a41f680d301b6 0x368c45c81e71ae6)) (q (w 0x233c441854911a6 0x4c4668283103e 0x127c6ae41af91aa 0xade00988cd11a6) (w 0x304a19bc3cb04e5 0x1c344f787e51562 0x315461d43cb8e06 0x3dbc60985910bfa))) (q (q (w 0xf660f2893113de 0x1142201c33d0a61 0xa1c75644918a5a 0x14a663b876e850f) (w 0x3ea296c33d0559 0x1c8a298c12d0586 0x29402845298a52 0x7229dc2f9014b)) (q (w 0x62c09a813720c6 0x3334466454b830e 0xf822aac9550026 0x6bc534855b828a) (w 0x235a0d7c41f1ae6 0x156c04642b7856e 0xadc6b981af14d2 0xa0c0f38c0f021e)))) (q (q (q (w 0x107c1b488d312aa 0x232c00988cd119e 0x3d8c327408d8aaa 0x3dbc28c83c10ac6) (w 0x1e842fa84f5153a 0x1c54143827d1266 0x295c7bf81bd0e22 0x7946b983ed14d2)) (q (w 0x3dba0d7c0510506 0x27bc0f48a9d190a 0x1c0c0f38931125a 0x86446942b78506) (w 0x295c7bf85491262 0xadc6b983ed035e 0x395408687b30d6a 0xa0c0aa8c0f13aa))) (q (q (w 0x7941a588cf1106 0x25542038013119a 0x232c332808d114e 0x7e41c9408d8aaa) (w 0x1adc39a830914d2 0x2c143918d7318da 0x43c08689d10d56 0x303c38887151262)) (q (w 0xbe41418a91014a 0x233c44181e5199a 0x29600988cd0696 0x25520fcc3df112d) (w 0x235404688d9014a 0x111c1dd8444811b 0x237c297837e814b 0x1a0210ccb150ad6))))) (q (q (q (q (w 0x2e5a1c9c5db0bce 0x23aa1ddc2f1084e 0xf061338c891efe 0x196c15783a103d9) (w 0x7b631c857f0826 0x421efc58b1195 0x17ba222c4a7092e 0x9e62de8cf504f2)) (q (w 0x752222c44514a1 0x15e414b40438086 0x129e283882a892f 0x1fda0abc3ef02ad) (w 0x2a9c64c44f58a86 0x42283c5a718ae 0x160c2f7452f87de 0x307c008455587ea))) (q (q (w 0x15765c880108ab7 0x156e5c88b350ab5 0xdfa2afc08d1171 0x108c011422d845a) (w 0x347c227456181b2 0x1a0c342860d1b32 0x540c0444f8c42 0x15ce06380108303)) (q (w 0xe763c9839d0021 0x1a3c0d686e113f9 0x15d60ed8010835b 0x69c2c1cacd0021) (w 0x55e34a822b02ae 0x146419286130a65 0x15ac328451f8a3e 0x14ce7b181290e96)))) (q (q (q (w 0xe32168c63905a1 0xfd4008458985e6 0x7b421880108b73 0x8ea0f6c8450d1a) (w 0x111211dc563064a 0xd141ec44318d1e 0x188422984510c1a 0x1fec78b85c887b3)) (q (w 0x3412222c5910f4e 0xbc47bc45bb834a 0x17065f98f13031e 0x86c0fe81bd0535) (w 0x30ea2e1c1dd04a2 0x3934178816f088a 0x9ea222c26f061e 0x42080c101178a))) (q (q (w 0x172e306863f1642 0xb420e7c269039d 0x46411442d18d1e 0x19fc30781ce8b9b) (w 0x175e09c80568bab 0x722edc0950039 0x3d040e445df981a 0x47aa87d48393)) (q (w 0x5be0b786e68003 0x24cc70181470ca1 0x1bc00e41478902 0x3a9c54584bc8be7) (w 0x186e14183ec8c1f 0x1a544f286b30ae9 0x4d400e46258c42 0x7b42d782ae8c77)))))) (q (q (q (q (q (w 0xe0a0f6c621099e 0xa5c2bd80110c7e 0xe0e2d384670c1e 0x3e00780710ae5) (w 0x1a5464084f50021 0x126c00844f58b4e 0x41e31681068937 0x16be3c6871706c5)) (q (w 0x332320c1a5018d 0x22da066c41101fe 0x3d43bb46439f72 0xfcc00840e981d2) (w 0x19165a2866a81eb 0x193e4798ee911cd 0x31322b0c5611ead 0x194626484d705ea))) (q (q (w 0x16745bf85611899 0xdfa2b0c47f08e6 0x130c1ee84d905ea 0x11ec1bd89c085eb) (w 0xdee00a81bd037e 0x15da142c2851541 0x171c4fc82a30a06 0x1c343e0826b04ca)) (q (w 0x1fcc3f587ef1cf2 0x9961f28a290b32 0x11cc132822d08d5 0x1ca2132c4d708fe) (w 0x1354329822d1a56 0x5402a422d8992 0x20c4fb854a84d7 0x1fca041c01500fa)))) (q (q (q (w 0xa0c13289c31b9a 0x8b4356426589ae 0x8b623f8473050a 0x1ab411684c920cd) (w 0x11fc2398b11050a 0x2694004422d85f2 0xa160b482f90616 0x13241eb859d000d)) (q (w 0x90e1218c5a800f 0x15600a8055116d 0xa8e3108c3d08a5 0xf5e414875b1165) (w 0xc7e233831f0fad 0x11ae0e2894518e5 0x31223dc0f91045 0x3c4c45844c3802a))) (q (q (w 0x22a4178872306d2 0x1e34666818b07b2 0x66408c8ed30026 0x83c104883b116e) (w 0x120424483d70986 0x225a1ebc4710c8e 0x3d5c2e887fb0b2a 0x1c9439489d10f82)) (q (w 0x64c13783e517e6 0x1f047ab84aa8a07 0x9bc392872913a2 0x8ce18182328957) (w 0x12ac3e085950ff5 0x46411344ab8e52 0x4544038227834a 0x1874069842308aa))))) (q (q (q (q (w 0x5400984831046 0x8b417c82648a97 0x8242a5826b11e6 0x23c447484710986) (w 0x4c476888b07ae 0x10c28b422d8586 0x10e693860b1ba6 0x236c82882658af2)) (q (w 0x32dc105854b0b16 0x130c10484831046 0x11c4478822d0d2e 0x54161801307ae) (w 0x22c427e8054845b 0x1bfc45a80d30dfe 0xb0c1eb847101a6 0x1d6c45a4517845a))) (q (q (w 0x1bfc1358cc08a97 0x152a2bbc14500aa 0x22c22ccc4711a22 0x152c2bb859909fa) (w 0x2834281454b88e2 0x140e24384770326 0x152c44e89071056 0x228428189088aef)) (q (w 0x11c40624503905a 0x31ec3aa4599802a 0x27441ed84d505f6 0x1c8c39284ab12ba) (w 0x11dc0c98311141a 0x2e9440d826f090e 0x1664456887b1162 0x152c2bb826b0a06)))) (q (q (q (w 0x4c1eb84710a2e 0x223a17dc22d0586 0x115440681a50be2 0x108c281c0d3022a) (w 0x152e13588e68a2f 0x45422a8227101d 0x9ac00a80d30c3a 0x89e28b842308e2)) (q (w 0x313222ac26b1211 0x292405680230692 0x1efc26b89ef12ba 0xf9424a81970f76) (w 0x1421180d908fe 0x13f411340ad8b26 0x2dfc1338308832f 0x1fcc32889c30ce2))) (q (q (w 0x2a4449887190e46 0x23d4211c1e505f2 0x11fc2398227032e 0x2b481e4197800a) (w 0x83c412882704d6 0x120c20f8471032e 0x17020cbc58b015b 0x4641ec860d0e46)) (q (w 0x4c487822792b2 0x9ac45045178c3a 0x166612481f08aef 0x1c241bd86ab02d9) (w 0x1654789829d05e6 0x16647b08345133a 0x16140428c25073e 0x373c04a801116d2)))))))) (q (q (q (q (q (q (w 0x203c0c6801d00de 0x4542558bf3032a 0x9bc00984d307ca 0x26bc0f282831202) (w 0x152c13581190332 0x2b40cb85170aee 0x216238847308fe 0x11c40428455120d)) (q (w 0x1f1c3868f4a810b 0x278a0cbcbeb0ff6 0xf0c0cb8319062a 0x221c0b58bbd03c2) (w 0x9bc2c981c509ee 0x1c344ae864482d7 0x12ac3e387bb0ca2 0x5ac2c983e5092a))) (q (q (w 0x2120b5c47308fe 0x270c7e2419789fa 0x1c8c3f98f570ca2 0x1c44498871913a2) (w 0x23d40f282f91522 0x11cc0428197112a 0x20b2042c0ad08fe 0x2094413826b02d6)) (q (w 0x2b4042820f102e 0x11c417d841f0906 0x21611682c307ae 0x1563ad80551169) (w 0x10a056c47120fa 0x2b445489690a92 0x22d47088cb70416 0x16fc23880d30dfe)))) (q (q (q (w 0x1c448244043802a 0x10c2388055074a 0xf5c161822d010a 0x15606288b48087) (w 0x1d6c45a840b1151 0xb0c1eb84710086 0x79451d4043810a 0x152441088e70506)) (q (w 0x154056c26b1cd6 0x34c2354055802a 0x5ae12e86ff064a 0x9ac0b5907d116d) (w 0x65c0b588b4832f 0xf5c238804300aa 0x10e042822d0586 0x15634b854904c9))) (q (q (w 0x7145f385ff2085 0x270c4e88560832f 0x135c38887450fe6 0x4cc54880af09b6) (w 0x23740f282f9050a 0xac32741e191ce 0x15240f0907d0057 0x11c421f826b1cd6)) (q (w 0x243a0f0c0050026 0x11fc23983690846 0x9760f088fd000a 0x23943438503032d) (w 0x2b20cbc1e104ba 0x83c135864320fa 0x214021841f032e 0x11c41eb82c3045a))))) (q (q (q (q (w 0x156c0b284388087 0x21646588a903f6 0x229c32b8cb90ae9 0x82c02a808502d6) (w 0x21600a8697196e 0x214056c15b1199 0x348445b40858026 0x22c445381a709fa)) (q (w 0x21400980ad0eb6 0x232a042c04308e2 0x420b2c8d906d2 0x1a7432b816b8a22) (w 0x130c45381979972 0x7ee32b85b883c3 0x13a4370840d0641 0x22da107c6930242))) (q (q (w 0x229c0d38efb12e6 0x7843ad82091162 0x10c23880850bb2 0x15483e88ca810b) (w 0x9ac00980ad11b2 0x5434b8cb70416 0x32e4250816a83c3 0x23620b5c69703c2)) (q (w 0x4c05684fd04d6 0x11c4021816b11a6 0x1c4c072416b8532 0x220c46782f91522) (w 0x23641c8839881cb 0x233421f81e501ca 0x176424584790026 0x216042804302d6)))) (q (q (q (w 0x3961f883f70021 0x2f040f0c0d31301 0x2a341b180e51d1e 0x4c769865709d6) (w 0x8b62388197034e 0x2c473862908c5 0xd8c4918705073e 0x13b42758611151a)) (q (w 0x34c476986571212 0x69c30e8013173e 0x1764238822d032e 0x216042804302d6) (w 0x15520b5c013041d 0x18f410d85bd04ea 0xff469182e704f2 0x32e4008857f07ea))) (q (q (w 0x128434c826b0026 0x32e40fd4197802a 0x5ae349816b09d2 0x7ee00a80c5114d) (w 0x13a2107c4fd104d 0x1a7432b801107ea 0x314458422d9972 0x8b611684fd002a)) (q (w 0x4c11680c51155 0x22da116c01503f6 0x7ec0b5822d018a 0x15241ef40c5802a) (w 0x13f446941fb9cd6 0x23642ec80df03f6 0x17641358013119a 0x7ee238881f091e)))))) (q (q (w 0x17641fa848f17f9 0x1a7432b81970022 0x65e0fd84711972 0x8b60cb8985041d) (w 0x8b4476895f1821 0x196a0cbc013032e 0x57c47385850cbe 0x1a642508d5f0022)) (q (w 0x40f4479848f0bb2 0x18740098197105a 0x31423881fb02d6 0x10e0218471010a) (w 0x105c551860309cd 0x10e02182c2810b 0x3163c6884b0165 0x57e48384811161))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6247715050466940864421068085231621),(1,1157563659410702432),(2,67),(3,4685936918815461326880),(4,11437368682001281228821),(6,139103523578070),(7,5172611201923062654972548013400116),(8,14631420108),(9,2040039),(10,163),(11,1237124),(12,9408560139853779574836),(13,9445854497302543909092),(14,9798992004),(16,4169419077550594211869),(17,123624766480033544593907730),(18,1753174),(19,99143871148965503710101574),(21,76775276074692850039300149),(23,589413590693635770808459561267767147560965),(25,563005484463202333),(28,544755279439118145865691381904),(31,1148514122985586833),(32,9408920472359827931326),(33,14429167669),(35,102763675765575525170003988),(37,1135034113918247005),(39,16979255381),(40,8322211925),(42,76473745654667421699899445),(43,77074998452662305608048692),(46,71637304380335269904613428),(47,130870131074869542179192836),(48,131956899242116),(49,9076870068535266394289),(50,61151141045592451034640000539163131952),(58,8302030241950000717958),(59,8458027275819689715325074676006918),(60,16711868629),(61,117112150016204),(65,9408560139853980901517),(66,1013430327111295126),(69,139104865149073),(70,15033172055),(71,1148549861878792367),(72,515044717463179285298995593348),(77,9076838540038198648975),(81,16644218964),(82,1540278906820091926),(84,5172640920948884669439943491420213),(86,1139537160098857056),(87,29058646069),(88,15237582624166085378086),(90,1139542661952815261),(91,515045625780947561594479673489),(94,4685981957011966509088),(95,1080987620459790493),(96,1270064574820999191),(97,139649050722388),(98,69520577152638178315796614),(99,72845344589573134576918664),(100,4612140935321771155488),(101,4686036006804833181781),(102,118211795853364),(103,117661972979867),(113,1918587496001439842308),(114,123709689569425),(116,1144000627015204990),(117,10000425012),(118,4612172460519565484112),(119,8117414157133615882292),(120,572025879669817397),(121,959351393092788276),(122,1085487370991141009),(123,10537312308),(125,10000310324),(127,14295408692),(128,66497856856305024539598900),(129,69218862224589580804358277),(130,117108525670452),(131,15385715078092318285877),(132,1108003719927685255),(136,170432825810982),(138,16711868563),(141,1148554254354538582),(142,127008022741124),(143,123709353992325),(144,1148554810285105371),(148,208915598630997),(149,69827176546407),(151,572025878662856733),(152,1139540462862303411),(153,572017632728301621),(157,138552828133500),(159,69827176570983),(163,1032552009625782557088512909356),(164,123708950937735),(165,3726679202636423929873),(167,4612172462716038299684),(168,76170591758968490734878868),(169,42540468503563585849316579985233445020),(170,382851051860410373),(171,631425591254546256988347203741),(172,210015244730478),(173,1139537164662710374),(174,127008023134343),(175,9298239993615932465245),(176,12544348973407935283220),(178,9187564039371311841376),(180,69822545395732),(182,162735305056292),(183,32040223852357781819793412),(185,74357719596926305678991495),(187,139102516822173),(188,1878069771338817604),(190,34087410860049),(191,72845455315073572302602373),(192,1148557009375387700),(193,9445854485755993956512),(198,86321730297989),(209,1013423728363749521),(214,9408979020254428274903),(215,302344866278777127333341505971051368241222286712029188),(216,9335137995816192155860),(217,140753663434897),(218,1139543212379906212),(219,123708816728209),(220,882795697455374469),(221,12987016787981905879119),(228,7708226879042207159780991109423152),(229,1013428127953821748),(230,95118829854772),(231,8449410521610939695156),(232,69219341984059481622904965),(233,125905155432500),(234,94569074032693),(235,436896997912608776),(236,125355869642884),(237,139104395993293),(240,81922139529264),(243,11400596802591424962613),(244,170431214927919),(245,463918595878305799),(246,77078356138427325628039220),(247,11678310534),(248,15436464295),(249,138555177050236),(252,2515298598248603967193475201908780),(259,14906365385719274635286),(260,14227914836),(262,1026937822962147460),(263,8855139786748355584028),(264,14765236371),(265,15385543905566645952613),(267,4612122917624860950560),(268,3434484920534732918607459075565338182163775494),(269,102266259734690),(271,1585320400987480096),(272,14020966716627682312237),(273,3800466178930859606048),(274,8052371654595078839085860039049237),(275,77078097879507243822358631),(276,82473305383045),(277,140203169374423),(279,1040448072624906333),(281,9408920467960707276957),(282,1860055372158091323),(283,70126147164345635039248436),(284,1144053407936053374),(285,15385652018895737552981),(287,12013690932),(288,7708187255893969360900892949757981),(289,33854018585804027250221100),(290,33854018585804027250180135),(291,15385147569556373119061),(293,72846340952475784269037701),(294,563003286044237856),(295,8302016734450324480084),(297,1612451401232588853),(298,113812205387921),(299,9150670547930928742545),(300,8080633274370245238932),(301,1945623764675502100),(305,1657386792192180271),(308,103915459944500),(309,140204713124060),(312,111233277801860082051194897),(313,175929443983377),(314,1085469776657268881),(317,846774597487591476),(318,1544791301735039014),(319,11074183220),(323,463924642387050549),(326,12550823988),(327,1531277205459083332),(328,12685041716),(329,12013838388),(330,6653363284858724441111982799978504),(331,596759038729724023150615363636),(332,139104932864157),(333,842263300809064500),(335,139100906020916),(336,77380661434359820815532189),(337,1148554258851446916),(338,12684927028),(339,139100905775156),(340,139100905906228),(341,851275997957562420),(342,118211795779636),(343,1139514621251829812),(344,5172611198900231597101911209214004),(345,118208037281844),(347,7424126999965864231697623137435701),(351,8117526748222268145716),(352,1148557009375043636),(353,2031669),(354,563003286044237904),(355,3449173),(356,463914746782285832),(357,564567156693471044645457993780),(359,125358620958772),(360,1148557008301170740),(361,314468810017979611403778146310),(362,120960574963764),(363,3800466180030908244006),(364,3800421130838011592726),(366,1139534415213010996),(367,120960709206068),(368,77077913128302342915104820),(369,1153060607525888052),(370,1153060607123234868),(373,9408979020803512483892),(374,567611759503734255396903468784800263159852),(375,1135028614817218715),(378,792320012448562785434255081538),(382,229256697700378),(383,69826572509278),(384,9408623198495906701364),(386,9408979013656686862388),(387,77380661411837420068118580),(390,7859020123015071555636),(393,3800443658184346435652),(395,56631627522101),(397,216060880781411),(398,1711436585126076501),(399,74962293187207959471120597),(400,9445881521099935449294),(401,1535796198584524836),(404,1153058410315251940),(409,202326246514785),(410,11953940565911115702276),(411,508933148722307089),(415,125358554316997),(416,116561924366468),(417,125358017388676),(422,188022797295623),(425,62128917299232),(426,77078356174392343455866950),(427,99143944944950097314693188),(429,8707894651364685422644),(432,93095700780472947628744754),(434,126458200121478),(436,140204444623077),(438,572010485298888733),(440,1026906483860086812),(441,572025879736524820),(446,572019281593294877),(447,15053020595190753755202),(449,5172638443557279848756034225733684),(451,17047543871),(453,277332120254960645426268094510),(454,4095636594410694066220),(455,76473007717344430653481012),(457,77078245480487479785537713),(458,53332488519697),(459,114860939934234693262360653),(461,69824827531343),(462,77076954019223093321638038),(467,623989487800145829798079627412),(468,8707894651364148551732),(470,8449626711987856973876),(472,623994324093756107127457480757),(474,16912449588),(475,63776814436899185663033489),(476,1657386792527716400),(477,77078097870500591034753087),(479,123709756710964),(480,1819624680873926694),(482,76472859846120726573711412),(485,1391681011247185990),(486,1085494519158644788),(488,631415917375819351915316256820),(492,1860126848266190951),(496,3099219652964123844614),(497,136349105791005),(501,1139537163924963430),(502,169328347856941),(509,9408947487359112798260),(512,1071984270166769830),(513,1031442526463230085),(519,188022797295635),(521,1153061709319610556),(525,125908847075461),(526,981902380739747986),(528,563003286044172317),(531,140203706310846),(533,29319845709414272392757277),(535,9335137992516515455060),(536,9408979023552627458210),(537,120410818715796),(538,14905446622258098700310),(546,61150978808604284520039102593702330400),(548,114358941220999),(549,1148557009711145135),(550,210015244755038),(551,1153061707776188606),(552,14430027926),(555,3121521),(556,9445881521099935449303),(557,87970996723721),(558,1878051627853062164),(563,1085494519158989007),(566,170432825540630),(567,77380550627775895078961308),(573,1035945022283628572),(582,1148554260596432935),(584,1035946124547195030),(585,1531279404482338836),(586,1657394489444851809),(587,626470506440724837014913581108),(588,1117023565042466855),(589,1139532216055480524),(591,105010944598069),(595,126039814556467958842564661),(596,69826371182630),(603,9076816015442857910427),(604,69825498636373),(605,4686022494356817559590),(606,12819161222),(607,1031444175261311109),(615,1148557009375502524),(616,64382863906313925882445969),(624,1657393389933035565),(627,1126023616599310493),(631,4237311747681774469810706184014048685703135236),(633,12987070839973862948949),(634,9408924972111030395086),(636,170436315832358),(638,69826572509237),(640,1139532215585316948),(642,1477234009796354118),(643,5192928283823850728894325843427490),(644,195719848542213),(645,1031441426414805140),(646,77078355976275195363303572),(648,1153054010859167901),(649,1049455825259896980),(655,6896603643066257636832965005320244),(657,59485244978705468047377955252112670764),(658,11843381705806361255968),(660,97024229799635457055449150),(661,47834460495901),(662,1031442526463107124),(663,1085491219885859020),(664,1116980678585548933),(665,980563363679079550956805406786),(666,4169401056556021424148),(667,1153061706366836799),(669,4685950424117187985461),(671,1878056575655616589),(674,1945693034310680626),(675,119860593524838),(678,572019281996030039),(681,1148557009711145150),(683,1035890043883544624),(684,1139547061341659350),(685,1153054010859233440),(686,9445818456959176245408),(687,15034138720),(697,596752992993573569665619337352),(702,7708187255893969360899243682316317),(705,1153045214296391840),(708,499955638966149164),(709,55531041890324),(710,1135039063399170220),(711,1720444885033295959),(719,1085494519158907076),(720,13503521126143398363182),(721,13503584177088541343790),(722,13503584176538181550126),(727,1035941177349095584),(730,563012082606514193),(733,8117490733720443977873),(737,6004066187765873646372532578058288),(738,69823915677937124003561619),(741,1148555909192671436),(742,118207433285765),(745,17181712465),(746,5192928282312582760368907834523700),(747,77077101404006355901227060),(748,138555176222816),(749,80274080784516),(751,7010483406423180058756),(752,990895282651799685),(754,636374026570292702559656312968),(757,309519165997544756919495286842),(761,80274080735364),(768,1909593318791725106),(775,1148550411634647231),(781,20669964333),(786,1148557009375469783),(787,9408924972111030304974),(795,188037292810247),(797,86322065752196),(800,8892253978219175354504),(804,1013427028106649745),(811,16711901399),(817,76473708756679523212951740),(825,1144011622869811342),(828,9482775003198496850098),(853,3481897),(855,1787965337157812228),(856,563000536660877332),(857,140754468741339),(858,1823994134176776196),(859,1842008532686258180),(861,14905446620608562724886),(865,15385134030717125541914),(866,1445717610041311280),(867,227053312294950),(868,3318029),(869,3318031),(870,3481873),(873,3252501),(876,4612235513112969232461),(877,3350811),(882,16912449632),(885,1071983719337214118),(889,486445391383232548),(891,3547433),(892,14499618272979467206722),(893,1783483730447679532),(894,1819512527466643500),(896,139102516387987),(898,68727060865077),(902,3547445),(903,3394583760616229994504),(908,3547447),(909,14942340130748496445506),(910,218259904036963),(911,224307217989731),(912,563003285104361501),(918,3547457),(919,1148555360443424943),(920,3252549),(921,563017030140936221),(923,175930384064541),(931,138554573168781),(933,14610298737421724516418),(943,1085497268072390820),(947,3449175),(953,311992929976338370547801489474),(965,1148557009174143191),(966,15436669071),(968,15385071001765033975876),(971,508960090381336593),(973,9076883578784258318534),(975,13209264929291949719559),(976,3481959),(992,3481969),(993,1477234009930588168),(1000,6247244621162274576897000062631940),(1001,1139534415078768788),(1003,136354073264332),(1011,508960087428210693),(1012,4686035996358532907030),(1021,202317723713616),(1022,1153061709319733421),(1033,9371806268793239552142),(1034,3136225744847800369181),(1047,1148557009912471759),(1049,175928370511901),(1050,14647097636781151133702),(1053,572025879065796661),(1057,7932820612307949322374),(1058,1148557009375387855),(1061,126457864577158),(1063,9335174029560744943764),(1065,14021056788619625930829),(1072,56630687875094),(1073,1657393389933207569),(1076,4612194980717128245333),(1077,8412417927880485806108),(1078,1139528367697264668),(1079,572025878663061521),(1080,8117346605888185802900),(1082,1878118150991290421),(1088,9076838533990616522902),(1090,34087276642321),(1096,120409275211926),(1099,307042076661112988414421516332),(1101,136349240836228),(1103,563017030140674077),(1147,14093884496543895789647),(1149,1031445275242373253),(1153,37783470270965980770877486),(1160,1540287703718486098),(1161,12618036870511105556559),(1164,1720444885033271358),(1165,1540282755446382614),(1166,1896059428286267400),(1169,1035947775090065607),(1170,3416421),(1171,1531277205324841037),(1173,140202162667718),(1174,3383639),(1176,3383607),(1177,3416445),(1178,563012082338471968),(1180,6287809440369910013184717011173380),(1181,34088216166422),(1184,140754603065555),(1185,9445872506201682968733),(1187,4612235513113439019090),(1189,6510313489),(1190,138003474981012),(1191,9445872506202152935572),(1194,2039860),(1195,17114521747),(1196,17114521810),(1197,1711436586065731685),(1198,3383679),(1199,8486204891529061244949),(1203,1585336894333091919),(1208,1878069770264682532),(1210,3137889),(1212,68007870329103000978653317),(1215,932349587208978577),(1216,69822545526804),(1220,3416405),(1222,29319919527919614859722784),(1223,3514721),(1224,1657393389933281381),(1225,1116972981668618372),(1226,3579091732649252093981),(1227,123709353918621),(1229,208923115102330),(1230,34156213151733582917926950),(1231,210015244730462),(1233,140202431127709),(1236,7010550964266418225297),(1238,86321998774414),(1239,139102919516317),(1240,61151627840759840220177419432091844640),(1242,2535563671855190644012429787316228),(1246,1153060608666992819),(1248,262470492037476332793191841836),(1252,175934678630432),(1254,1031444175731146949),(1256,3416373),(1258,47834259144711),(1259,623994323245169848737755209778),(1260,6896281736338511092681136326983686),(1264,508960090515554321),(1267,3137857),(1270,3514709),(1271,3383655),(1272,1720444883154198590),(1275,140200551743650),(1278,17181712592),(1281,572010484828905494),(1285,34088417542176),(1287,572025877857435677),(1288,1531305793096949842),(1290,140203907621009),(1291,15348254081408953876528),(1293,117112082342021),(1294,140202162692246),(1296,15237506057473788264511),(1297,572025878327214118),(1298,136903425425460),(1299,170432825540646),(1301,120960574365829),(1302,69822344118304),(1303,176480140107868),(1306,508962286787248166),(1310,227056064151622),(1311,2555860942180513008015369606545454),(1315,1724930340168548422),(1316,3449161),(1317,2892105),(1318,3579082725450534092808),(1320,9445881522749001400482),(1321,4686022485557972975654),(1322,32039670540121858879045636),(1323,51509735027119074365772026651791638532),(1325,34155954870293305429254226),(1327,3449129),(1328,1139534415614607388),(1329,127008023134358),(1330,4612235510914415722528),(1332,20669964324),(1334,42207857199135358548823389263172321416),(1335,21475631121),(1336,140752589652001),(1338,8080633258976881049740),(1343,38387896215219308503482400),(1344,1144009973602369678),(1346,125358352932996),(1348,4686036002953320726557),(1349,1148550411634647175),(1354,12544222866021097578525),(1356,436900847075967008),(1357,1531274456545656883),(1358,1540282755446382662),(1361,135254628819094),(1364,9445881522749001547966),(1365,11879637126),(1366,1148555905367113890),(1370,508960088904744968),(1372,1711436586065731629),(1373,1148557009375371469),(1376,1531279404817883218),(1377,1819630178902294560),(1382,140752589529248),(1383,15385147574503101579341),(1389,24092909621),(1390,175930384064529),(1393,4612172457767900258321),(1395,1878069770264944708),(1397,34156139337732942207516704),(1398,34155881083315910609518624),(1402,1157562001888608368),(1405,14228693133),(1410,3481929),(1418,309519165997544756919495245870),(1420,7600779218981177393286),(1425,1148553160883396798),(1426,2695489),(1427,117661570228358),(1430,4612172462718655832146),(1431,8560320698775009263749),(1432,69827377725472),(1434,1153045214363558048),(1435,74357719601440902302318798),(1439,7748434238013413949587),(1440,140204243271867),(1441,8892267488468502978696),(1447,3579082725449997352992),(1449,936835043887792261),(1452,463918595878404103),(1453,7674566190327676371077),(1455,77078245480472634096861318),(1456,1121528813736173783),(1464,1031441426817859781),(1469,62129655283729),(1470,77380587629365827590594708),(1474,7047444454062500708488),(1475,34156213174254881468710950),(1477,3800443658184345960468),(1480,1153054010859184288),(1485,1878056576125411364),(1487,1148554809278431389),(1489,139104865665236),(1491,1035945576267300947),(1492,1080981565830127687),(1500,1711436586065502237),(1503,3099179116718851145732),(1504,16107307057),(1509,208915733127260),(1511,21475074065),(1516,1720444885033402430),(1517,76472675441733133644497041),(1518,1153045213960470685),(1520,9445881518895878471842),(1522,563012082002665504),(1524,15503909071),(1527,196819964190821),(1529,21475762208),(1530,8892262976621531725960),(1531,1477236208484007941),(1536,4685909893919564873760),(1537,170430141284371),(1538,1117016417478811854),(1539,12987079838376621506589),(1543,56630687711254),(1545,196819494387782),(1546,196819494412358),(1547,7637744768020833730696),(1551,9445818456958840709280),(1553,69827377725488),(1554,7674566190327542120583),(1555,170430141186055),(1564,208915598639163),(1565,1148555359906619582),(1566,136353871487108),(1569,307042983687519092713074475052),(1575,1612345298024325127),(1577,135254360244371),(1582,122406174444905658178486278),(1584,176478528978997),(1585,9445881515597209272470),(1586,69827377897573),(1589,108312969494662),(1590,162730271219717),(1592,9445881507353758130336),(1596,454897650782060592),(1600,1148550411634614491),(1601,8892262985418631422092),(1603,20670357557),(1604,222108462825521),(1606,1711436585461579821),(1607,572024229194088480),(1608,176474837794824),(1610,216198623187435528),(1612,631425288912419899384035377314),(1613,8892402623948269338766),(1615,1531292599561445461),(1616,1139547059999326365),(1617,1139540462862303419),(1618,136353871872132),(1619,1932097572630560800),(1620,1148557009375502556),(1622,3099219652963989602310),(1623,1026937827122905220),(1625,5192923328738667914020240177209492),(1626,9445872508951535780027),(1627,77380587593326032367927453),(1634,122408425186410819356295234),(1635,572008833883791398),(1637,1535794549719973938),(1638,6913040437),(1639,463926291654377480),(1642,13577366650332836921392),(1644,1080987069898653895),(1646,1585335794821480477),(1647,1535784102480298022),(1648,9445881518900173586555),(1649,1589824000480419869),(1650,8892357587952733921380),(1653,1139536064413335652),(1655,1076465321214787637),(1656,194067023839240),(1662,7859258800048003850292),(1664,1040449722295435396),(1665,1031448024021835924),(1668,69825901371479),(1670,12987985061900917964832),(1672,139102651064477),(1673,130307430326404),(1674,140752589643933),(1675,279249567726411793),(1677,7674638256168252850309),(1682,1139534415078654100),(1688,16510542034),(1695,196819494412375),(1696,1661881594988331040),(1697,34156213124709237045723168),(1699,9335178527112722612397),(1700,990912328840544404),(1705,118211527434390),(1710,140204713124030),(1720,9224480049372071608498),(1721,20669964308),(1722,238057085599776),(1724,1585320401457348637),(1726,21476401329),(1728,9445881516149313994914),(1729,118780872923779590154469442),(1736,140754603090095),(1738,1153061704084750486),(1739,15237906891035434999890),(1743,1153061709118578919),(1745,17114521813),(1748,1148550411634647238),(1749,72845455396146612939227281),(1754,140203907621072),(1759,1585320400316006429),(1764,9335178530960543547549),(1765,175928370511889),(1767,14430101639),(1769,9335137996365948010660),(1775,1085491220020043936),(1782,1153061706366836926),(1784,21475221536),(1785,1540287703248683030),(1787,123709018448029),(1789,1135039063399170237),(1791,76473265944715673285705885),(1792,15089819494550180372486),(1793,1878069770600489028),(1798,65893504545895159423975566),(1801,15385147558008279416877),(1802,131957436235919),(1804,170430141087763),(1805,13503584176538181550119),(1806,131951059804241),(1810,140204511649967),(1813,1657386792662081584),(1814,8560320698774942154901),(1817,193520556802065),(1825,1585320401457242144),(1826,1130524467044843668),(1830,21475205152),(1831,237503035449436),(1833,792315781208162599688567537696),(1834,1787976885251268612),(1836,15503909011),(1838,446468079699696563647250194224706793029698),(1843,1022438075987951764),(1845,1139547611097530583),(1851,140204713124078),(1854,136905774579814),(1856,262470492037476332790507159556),(1857,222122824515616),(1858,1477234009930588228),(1862,116010960257179),(1863,118208238616711),(1865,169330495365149),(1868,119687567288493311217205314),(1875,1148550411634647206),(1877,9076870068535266394247),(1878,170431215026229),(1879,262470492369526738817313333252),(1886,463926293131092053),(1891,9445881521099197178046),(1893,170436315299878),(1897,1761478),(1909,1540300898462031959),(1911,15238406777398121447462),(1917,572025879736934453),(1928,202317723697232),(1929,21475762238),(1930,208915598770235),(1932,175929444253741),(1934,14647034586384019038212),(1938,93091199117336788429078534),(1940,86321596080263),(1942,1612356293946564646),(1943,1585320401323032605),(1944,227056064118871),(1945,1585335794821341216),(1952,1657386791655301168),(1955,1711436584052170821),(1956,25502392427),(1958,508966136889983024),(1963,169328347815956),(1968,7305658333200229924999),(1969,119688268305299409180672066),(1975,196819964190790),(1976,1085497268072390852),(1981,32039855025580842439712786),(1983,222108462866476),(1984,1878056576125411410),(2004,10804756496),(2007,783720904035377307),(2011,110628150043578852197384245),(2014,32039855016569794759639046),(2016,15385048483766427336781),(2021,5111761501465224958596606862622853),(2023,16644235396),(2025,1117016417478754461),(2026,1117016417277452433),(2030,4612194980716792684626),(2032,4169419077552741957661),(2051,9445881521099868348518),(2055,74357830281905344559440047),(2065,562996688168853533),(2066,9150670551779823460556),(2078,9371648620261259255829),(2087,180326417072145),(2088,1121528814003601508),(2109,614084758006532751171349880980),(2112,69825296908320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749243 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ae47884811155 0xa520cbc02d0669 0x420fdc6ab160a 0xe2116c4af093a) (w 0x86a01cc0151f5e 0x54556421b802a 0x99600a82aa84bb 0x2f8213cc015055d)) (q (w 0x546804285802a 0xaae00a82e0852b 0xbaa157c0151bfd 0x5418042e1802a) (w 0xbae00a8cb685cf 0x47217dc01517b5 0x542e2411d802a 0xc5600a89f68603))) (q (q (w 0x326218cc01514a1 0x5413a4335802a 0xd8e00a83b684eb 0x15a15fc015057d) (w 0x541e84057802a 0xac600a82b086f7 0x141a1c8c0151b01 0x542184399802a)) (q (w 0xe9600a85c2873f 0x7b21dbc0150bad 0xc0400e4015802a 0xf0e2088a6283db) (w 0x100a1e8cb230285 0xd2452a40fd81fa 0xc9c2fd879f0a4e 0x27b42168a95065a)))) (q (q (q (w 0x3a4c388879d0e16 0xf5e06f828308ba 0x57418f80fd03d9 0x1c9417a40fd8822) (w 0x117421584df12ce 0x7b606f819319c6 0x1f41e38f611135 0x19cc09a8b850172)) (q (w 0x26412a81851502 0x259a03ec1190332 0x1f5a17ac8f712ea 0x10641b1431f9122) (w 0x6fc0a343df88a6 0x1c44004414792e2 0xfc63e082708013 0x350c3bf859103f5))) (q (q (w 0xf9403681951c66 0x46418f43f784de 0x1a2425e86ea863f 0xff631185b106b2) (w 0x2aa2201c5870629 0x1e142c8872d1392 0x14ca205c4e51a86 0xd2437788351266)) (q (w 0x9bc55a8201069e 0x10361d989028693 0x201c08c81e107bd 0xbe40f687971046) (w 0x4c47488f31156 0x78613780050c3a 0x29b20f6c1930855 0x373c0378095033e))))) (q (q (q (q (w 0x7b441683df01d2 0x22dc08c894b101e 0xf9430e81e109fa 0x13f446c40e980f2) (w 0x3a600980e9119a 0x78608c81a10921 0x3b4c2788acd1245 0xbe40578e4e8847)) (q (w 0x56c4af89808857 0x1e4455842b11e2 0x56e137801311e6 0x1a64211c1a10845) (w 0x1242218c6570026 0x56c08c81a1093e 0x56e02182c30026 0x3a221cc529061d))) (q (q (w 0x3a602182c302b6 0x63406980470039 0x3444458811907be 0x2b744048737104e) (w 0x24c42ce89890e46 0x241c51381330e22 0xa0c41d81e505f2 0x4c47681150c3a)) (q (w 0x11e48488d311ea 0x10c218842b03e5 0x3a402382c31212 0x1162023c2c30086) (w 0xf7a074c6390d16 0x34c40381338232 0x7b4358894b1046 0x233447888ab07ca)))) (q (q (q (w 0x18740748da3044e 0x34c1ef415b8026 0x2874091818283db 0x69c63841238d26) (w 0x193431681530642 0x48c78987251266 0x113c17881ad03e6 0x1874009815b0d26)) (q (w 0x20240f688268247 0x1d5c4a583d702c2 0x25641ec88b1080a 0x23b40f281191b46) (w 0x234c074890711ea 0x3a6091861d0026 0x8ac07486930845 0xb0c0098043008e))) (q (q (w 0x79451a88e6808f 0x162a074c28309fa 0x22ac0e28b9b0012 0x28441b1400991b6) (w 0x2b744548361100a 0x1e84391840504a6 0x114c4e889890d56 0x3ab438887151262)) (q (w 0x10fc14182f90012 0x2608a861d0026 0x2445b802b11cd 0x1e408c80130a92) (w 0xae07888f08013 0x114c1ef84051421 0x252c4c484a7101a 0x20ec75688b50e22)))))) (q (q (q (q (q (w 0x203a078c2f90056 0x252c069903d07be 0x3c448788b70d62 0x187400980091cd6) (w 0x2603c81190b7e 0x195c009869d0845 0x152418b88ca81e3 0x45600988cd1cd6)) (q (w 0x229c08a842b0bb1 0x2407888d900f2 0x257a03ccda30013 0x162c40380d30266) (w 0x187445588db0296 0x241b480790026 0x22a41eb8820822b 0x2b6c5f7412391ba))) (q (q (w 0x104c05485910246 0x9ac00883a10966 0xda4348861d108a 0x2a60f280130456) (w 0x34c08c83df1009 0xf5c35888211296 0x79446e88a911ca 0xd1417882868247)) (q (w 0x48c27b8ed3089e 0x1a4430e80130152 0x454004836900f2 0x1764019882280f3) (w 0x22ac46d862502ae 0x4c1b48da3119a 0x162c06f881e8067 0x440b288a70966)))) (q (q (q (w 0x1994422826b0c4a 0x2a60098da30456 0x64413682f11029 0x55c402844f1042) (w 0x368c45488cb142a 0x2a400983690d22 0x2403c8033199a 0x2602182c3008e)) (q (w 0x2924101819706f1 0x173c3e387bf0dee 0x270410e82848067 0x187c26984c5011e) (w 0x11e36283108087 0xb6203cc0990121 0x26a048c28303ca 0x2a630f8e250c16))) (q (q (w 0x14ca06fcfbd0625 0x27b43bd87e30376 0x456240828f1c06 0x35ca091ca470cd5) (w 0x1bdc38681ff07c2 0xd2c0f283770e8a 0x25c439e4133821e 0x1cc472a80270386)) (q (w 0x3a02013c4411d32 0x14941ee80db0c6a 0x1cdc1b68169191e 0x43417c84c70326) (w 0x264a0a5ca03021e 0x21c05d415380e2 0x25c0a0821a810f 0x9540c581870fae))))) (q (q (q (q (w 0xfcc05b4141833e 0x6fc0b68fb6816f 0x36fc37c88970f62 0x297c3e0898f1c56) (w 0x1cac39080471262 0x9bc39187270e52 0x64c1f28bf30042 0x10844c640218506)) (q (w 0x13ba0adc1930912 0x24cc70982f70002 0x1ef437b870d015e 0x6141826f0f8e) (w 0x15ac38d80270869 0x135c0008f1109c2 0x9bc1f284c1098a 0x1f9c35a40018e0a))) (q (q (w 0x186c6b98f7f081e 0x1c34057892d184e 0x9bc3e387bb0e32 0xf8453440278506) (w 0x24c44e882b91ae6 0x1db43918725069a 0x58614180af1e26 0x35cc53483e10d75)) (q (w 0x24c44e88c270c36 0xa0c74187230e4a 0x2b040e2832282cb 0x3dfc319889e82d3) (w 0x1bea0c1c71b1382 0x39427841979caa 0x6fe206864c8377 0x36d460f8b352049)))) (q (q (q (w 0x13aa0e1c1a10d2a 0x47c01e8a75204a 0x3e44cb84a5034e 0x47e72a8f62807b) (w 0x2820f6c34b0591 0x3ef2050c0530152 0x337c13e84251dd6 0x2f62113c34b080e)) (q (w 0x20b2129c30913ce 0x95641388230a9a 0x201c407854d1005 0x52a135c8011012) (w 0x1314010428591ea 0xdf401240218982 0x9400282850012 0x1401042858012))) (q (q (w 0xa1448483531202 0x94161801304aa 0x9412a81930012 0x23416180130012) (w 0x1ff212ac009004a 0x9bc18a840b08e2 0x186447683e51aba 0xa1616180130d16)) (q (w 0x35741788c610615 0x64c1618255050a 0x208c1a58354850b 0x9412a8285104e) (w 0x157c16180130012 0x2401242858012 0xd4c2ab8020850f 0x1994161801304de))))))) (q (q (q (q (q (q (w 0xa1c00282550326 0xbcc06d81968043 0x282c6b9861b05ee 0x64c0f28c0f0796) (w 0x23d44838ba90912 0x24141802111da 0x4c1428287000a 0xbdc10c40218586)) (q (w 0x282c086810f098a 0x303c1a981e7008e 0x205c10b826f03ca 0x208c1a583e5104a) (w 0x65e141882b0026 0x7b4085845b1ae5 0x63c1378c0f03ce 0x4c4118283032e))) (q (q (w 0x207441383e5104a 0xa1416180090042 0x13b2010c0090abe 0x128c4278127824e) (w 0x2400983eb032f 0x65a10cc2c30d32 0xf2419042558d32 0x8e431c89fd1cee)) (q (w 0x1a6410c825509fa 0x2426982c30bb2 0x2b3412783fe8433 0x1a4c09089fd08de) (w 0x3bec29588b70342 0xdcc0a68a88849f 0x41c39242558856 0xf245e789410cfe)))) (q (q (q (w 0x2b340728011100e 0x23cc349812113fa 0x4c0d082551cfa 0x68459a81ba820f) (w 0x2c541798a0a84ab 0x1934325847d029a 0x3dbc2fa85950b2e 0x17c3d287e51826)) (q (w 0xfb414e80d501b6 0x35614181e503ce 0x11c47888263037d 0x2b3427683d507fe) (w 0x1a4c0d089fd04aa 0x1ca43e087251266 0x41c1a580d481b7 0x4c1378557000a))) (q (q (w 0x35412788aa81ab 0x4c10c86470a56 0x2401280210586 0x1a640cb88b081ab) (w 0xb0c26985d900a2 0x1b46488bce820f 0x79412a88091782 0x275c001801311da)) (q (w 0x191c16184d30506 0x2401280d5020e 0x1a6409340038042 0x1444368a61109e) (w 0x2440e84d30bb2 0x35600180210586 0x1a4c0d0846f0b05 0x3c4a083c82d0242))))) (q (q (q (q (w 0x36c4fe80110a6e 0x1a4c09080d31a06 0x83c0f3882d1ae6 0x4c4118009103a) (w 0x3544358825102e 0xb0c0108003104e 0x208c107810681a7 0x35406986470026)) (q (w 0xe16180210006 0xd8c13582f913c1 0x23cc2638a030216 0x5dc5be87010d16) (w 0x514161801308f6 0xc25880090abe 0x34e1a580908043 0x165c5df8f570fa1))) (q (q (w 0x4340f3899d00d6 0x9bc0f2810f03da 0x3561f2834b000a 0x842ab80db81a6) (w 0x14400181450026 0x157c13782c3004a 0x34c47840218012 0x1440a280d50026)) (q (w 0x8447e801311e2 0xb0c01280030abe 0x100c6ae40218012 0x1a2c1508c8719d6) (w 0x13f40f382390c32 0x8445a83eb115a 0x9402880030026 0x2bd2010c0090586)))) (q (q (q (w 0x12c407c8b7d1a12 0x23b446989071162 0x14400180130042 0x8600482c3004a) (w 0xb0c010829903e5 0x115c19940218006 0x1c6c0b240d39e92 0x5142608001126a)) (q (w 0xbcc2f54001800a 0xb1401381611e22 0x142c00883b30002 0x11ec46d843307ca) (w 0x1420f81450026 0x51406d40018e0a 0x94069800101ab 0x242af82c30042))) (q (q (w 0x612000c003083e 0x3ca404c818d0c76 0x19c00881331c3a 0x23840cc812d0a16) (w 0xa0c6078ccd0216 0x23b407c841f028a 0x242af80250026 0xb0c00080f90866)) (q (w 0x21c40ea40018006 0x23ec27686290a32 0x36e25284370c22 0x236c07486930651) (w 0x10dc1d8860701b6 0x129432380f9034e 0xb0c01080130e0a 0x2382074c0030002)))))) (q (q (q (q (q (w 0x69c1d880db199a 0x1294010864701f2 0x4c47680030002 0x2e2a000c0e90586) (w 0x101c1418e55044a 0x15b42fa852281b7 0x1e8418e864d1872 0xc9c3b287691266)) (q (w 0x296c26083e50626 0x17a074c481080e 0x13cc013878509c2 0x20d408a83271d32) (w 0x3641f2828313aa 0x22ac5d386b101c2 0x14000864702d6 0x4c0698009004a))) (q (q (w 0xa013c0210586 0x9c01080d301aa 0xd2206ac009004a 0x130406f8049009a) (w 0x296c4898df301b2 0x101c24080e90d62 0x9400283e501aa 0x9c01080d30012)) (q (w 0x1c42013c0090abe 0xfb452b87ab028e 0x7ac0f283cb01b6 0x1ac407084070506) (w 0x4c4768ba91d7a 0x57c47a88950586 0x234c00488c31162 0x9c00080210c8e)))) (q (q (q (w 0x23a429d88aa804f 0x1416180130002 0x8477d8009004a 0x1c7c05785448093) (w 0xf2470082f10cfe 0x11c405f86b11bda 0xa0c4ea8b9f13fa 0x2e9c4798e7d0d26)) (q (w 0xc16180131156 0x8438280270002 0x1240048025000a 0xbc405787e4809b) (w 0x2fc1d98ded09de 0x2e7c4fe802908e2 0x79c30d8d7314d2 0x9bc45688b70d26))) (q (q (w 0x7244884029800a 0x1dd43b687c70fca 0x43472a861b00be 0x155c048815503ce) (w 0xa0c203826f0696 0xa4002801309a6 0x240128049009a 0xc0108001004e)) (q (w 0x6a40dd40218586 0x23d444a853a8053 0x2446180011162 0x174c0f640018042) (w 0xa44048bc100da 0x448486930242 0x9c01088ed1186 0xb0c00980090006))))) (q (q (q (q (w 0x112c28082ea8003 0x126a001c619105e 0x186473b83190b5a 0xba402a40219576) (w 0xb0c34b84b11286 0x48a013c0010af2 0xa6266859d06a2 0x29a2024c4c10499)) (q (w 0x136141829d195a 0x253c21e8a2b1a25 0x9c2588199025a 0x52c085882308f6) (w 0x1400086971406 0x4c4748009004a 0x16fc009802b0586 0x9468482c30002))) (q (q (w 0x342445540278012 0x9416180270026 0x181431540278012 0x239c2a485790a32) (w 0x16fc57a890f199a 0x30c00988f30002 0x31747bf40558586 0xf2c17b861b1e4a)) (q (w 0x7940c984891416 0x24626a8e5c80bf 0xf2c58284851e62 0x17c02687030e12) (w 0x303c086810f015f 0x24040028283199a 0xb0c00988f30696 0x9c02a8009004a)))) (q (q (q (w 0x22ac01088f0804f 0x401386910026 0x30e464440558586 0x5947bf84d718f2) (w 0x130426282410e36 0x2401288e9000a 0xa0c0a7856f0ae2 0x21d43bd8725038a)) (q (w 0x154643870d0fca 0x4c455862b20a2 0x401386190d22 0x83400e40c38586) (w 0x1ad4085820681a7 0x3ca4069801f0452 0x103c66e882308f6 0x29bc61388070186))) (q (q (w 0x1c9438887650ef6 0x1540a788750ae2 0xda48288283038a 0x4c47488ab0c56) (w 0x1a440048025000a 0xb0c01386190002 0x86348802080ab 0x24658284850121)) (q (w 0x43c01080af11c9 0x23741418c0f021a 0x24012834b000a 0x9c161805506d2) (w 0x8602a8ccd0002 0x473b8cef0aa5 0xf2a057c2c30c32 0x17c02687090122)))))))) (q (q (q (q (q (q (q (w 0x9c00280af0276 0x43466688ad0696 0x1541418c0f021e 0x24600480250042) (w 0xc2388d791035 0x132001c6911952 0x1de4001813b00be 0x43c0488f310e06)) (q (w 0x333460788a9021a 0xd2c01088ad0506 0x4161802700aa 0xe0048025000a) (w 0xb0c009802b11e5 0x282a010c0010b7e 0xbe4511847114e2 0x156a013c1e50506))) (q (q (w 0x434e802b8342 0x24001855f0586 0x22a41b488b6809b 0x22ac34e8ccd004e) (w 0x176400082c30026 0x157c02688ab085e 0x416180130006 0x7d419140038012)) (q (w 0x3dec493870f0576 0x130474c84d90882 0x1c947418711106a 0x120435880d90d6a) (w 0xa0c4ea800502aa 0x940018051080e 0x18c4665404d8012 0xf741b3874b051e)))) (q (q (q (w 0x20d41a3804d09ba 0x1402884810d62 0xc203828313aa 0x1363bd8009004a) (w 0x13454e85051d31 0x14424086b1106a 0x101c14189d5000a 0x1cf400480250006)) (q (w 0x16fc0a3871f0eca 0x20d43d58e010002 0x1402884810d62 0xc203828313aa) (w 0x4c4748009004a 0x168c7b7404d8586 0x1e741a581e91226 0x51c02687110eca))) (q (q (w 0x20d43d587b302d2 0xa0c25c89d50d62 0x101c00280010b7e 0x2401280510902) (w 0xda446d404d8006 0x416180130042 0x240415b81ae8043 0x9c1a5854906d2)) (q (w 0x4161869d00a2 0x1ecc4ea810d0d6a 0xa0c0aa8c0f1caa 0xc026855f080e) (w 0x9e0028009004a 0xdc44fe8d1519c9 0x1a740278021004e 0x101c02890230002))))) (q (q (q (q (w 0x157c1618003004a 0x42010c009009a 0x6845c885111a2a 0x162c666895f004f) (w 0xb0c34e80130042 0xc026855f0002 0x8c39c40018012 0xfd4297400386ae)) (q (w 0x3314721871a8013 0x860c98dbf180e 0xf742428f4706dd 0x136256849a8047) (w 0x15647880ad1045 0x367a02fc1090039 0x1acc21140918732 0x13d41f78090815b))) (q (q (w 0x1a5401540918d2a 0x34945b887d28057 0x9642688010815f 0x3566d58a808187) (w 0x5741ac8c530039 0x44aa40d98c46 0x17f451e872281b7 0x32941a28a2d0e6e)) (q (w 0x243447781e50326 0x344400a80db1052 0x14b416f804d01b2 0x10e206fc0010822) (w 0x37c482826f05f2 0x235468888290326 0x243406c88ef05ba 0x14b461e84530c42)))) (q (q (q (w 0x36c20882df009a 0x37e00083b50002 0x1a342678d9104f1 0x41538dc881c3) (w 0x3a4153805c81d3 0x31aa02ec1490002 0x3bc30185ab1d56 0x12c415382af0332)) (q (w 0x2a62077c00101d2 0x365a07cc19308e2 0x16ac39184990bee 0x9e439b9081191e) (w 0x40c982f9098e 0x19843168c8e820f 0x20a40c980f9020e 0xf340da8f7101de))) (q (q (w 0x131c477854309f6 0x468482f90af2 0xe1c4ca40ef81b6 0x153417288ef1052) (w 0x2414352826f07ca 0x3bc263866509a6 0x3be00089550002 0x3bc06d80e11219)) (q (w 0x22c04140e18002 0x3fc25882a702ea 0x11a045c001033e 0xd6c7e740478326) (w 0x25c213818b01f3 0x198c1548279062a 0x41e000819f09a6 0xc3c726816f02d9)))))) (q (q (q (q (q (w 0x13943c2872d0dee 0x11c2b1810708e2 0x202c04588290326 0x2674035806d0b22) (w 0x13fc1a581e503da 0x24141f2826f11f2 0x4077890d01c2 0x161c3978038808f)) (q (w 0x664286808b0fae 0x268c07484b1054e 0xe6000863901fe 0x1041fd85b100f5) (w 0x351c2c283150436 0x134c04782790cc6 0x430f84fb0c72 0x1e146ba804080f7))) (q (q (w 0x11c402684e50b62 0xe4414819300f6 0xf9402388ef0c3e 0x134c482890d04de) (w 0x255401280e101de 0x17415f40398002 0x34943e9894d0836 0xe42af84a3015e)) (q (w 0xed406f800101fe 0x73c17340398002 0x2202020c6150e5e 0xa7c65a40478c46) (w 0x54c405405d8002 0x2cc409680d1032a 0x182413d816702c6 0x33f416f80ff08a6)))) (q (q (q (w 0x2cc203dc0010822 0x354c2f4408b8326 0x8b403d85130a2a 0x12ec2c8808b1052) (w 0x30f407e88ef03ca 0xb7c17c80ff0c5e 0x104467e852d055a 0x23ba03dc0010072)) (q (w 0x1ec482813f00c2 0x401c862f0a5a 0x199426986a1004a 0x273203dc0390c8e) (w 0x57400e830101b2 0x429682ad0822 0x64406a880a8117 0x1e344828b31031e))) (q (q (w 0x114409f88291246 0x30f447781cb077e 0x14b4238808b11aa 0x18bc33282df019a) (w 0x1ec01280010072 0x22e000830c80f7 0x4e45a1864104ad 0x67c4d68a810ce6)) (q (w 0x22c057c153012a 0x40a066c00101fe 0x332068c00103a6 0x54c068801d0cca) (w 0x33600080ff0116 0x20a40668f131209 0x42c396898f19ba 0x1fa43f987f11016))))) (q (q (q (q (w 0x131c17c858f10de 0x181c75540cd8072 0x69c25284ea81ab 0x2cc404c83e281b3) (w 0x13ac1b284711936 0x36441481a10292 0x18bc477812b0b22 0xefc00883ef087e)) (q (w 0x35415f40d98002 0x13ec25288fb05aa 0x158c3af40d58002 0x9b44428ae3037a) (w 0x178c07c40df8322 0x26405b8dab1502 0x13ac23880df1016 0x35441481a109e2))) (q (q (w 0x13ec2d483cd0a86 0xbe401c866501b2 0x340c1df801107de 0x4066808d01fe) (w 0xe40c88b3081ab 0x37e0d38bdc81b3 0x11c47ea80d91015 0x20a40d084ed09e2)) (q (w 0x191c06a869f01be 0x2341df80390cca 0x1ee03d8001019a 0x1bc158864101e9) (w 0x3c00b808b003a 0x268c0cc80ff0556 0xc0c763406f8002 0x8b41328e450b66)))) (q (q (q (w 0x44d180c3139a 0xcd44cd85ec819b 0x169c1e38b5f0c5a 0x36a4545860f0c3e) (w 0x42a183cd0c4e 0x36619e8fca81ab 0x19dc746823f1ae1 0x8a44bf8185003a)) (q (w 0x187c5a0809901fe 0xa8a06fc0010b62 0x401284110a5a 0x1b413681ec81c3) (w 0x3bba07cc3e701df 0x20cc39180fd9262 0x360c532410383ca 0x304c2d185f50f62))) (q (q (w 0x85c00289ef1442 0x8c4e041078696 0x1c8c3ec873b1c9a 0x40c17b82f3020e) (w 0x12240ad8217098a 0x202c03788290326 0x23e4002834b01f2 0x2cba011c5bf121a)) (q (w 0x542084c00103a6 0x4247e7889b0116 0x150c5af83890c1a 0x2a2c307861f0c4e) (w 0x8c47784fb1b52 0x243407f80390c8e 0x426000843f0abe 0x30942688cd91ec1))))))) (q (q (q (q (q (q (w 0x3654041826503e2 0x3f3c045801d0002 0x7b4405806701a2 0x1a9c07f852101f2) (w 0x1c8441481990c8e 0xe421f855f07ca 0x22e000890504de 0xcc70d8c950b49)) (q (w 0x1d2c38d87310f6e 0xfdc0eb848508ea 0x9bc002806d032a 0x1754183403387ca) (w 0xcc40580cd0b62 0x22c47784fb0c3e 0xf9439088290332 0x424353890504de))) (q (q (w 0x191c20f84ff0abe 0x243447c80ff0072 0x102019c001087e 0x129416a894d0c0e) (w 0xcda020c00101fe 0x74c06c408b84de 0x19ec0d18fcf024a 0x3f5404c89fd07a6)) (q (w 0x153c1b2808b1016 0xe4323852103ca 0x52441481c3120a 0x3fc68187d70082) (w 0x1eda066c001077e 0x1fec0498e1b0d96 0x77c36687c1014e 0x644045872903c6)))) (q (q (q (w 0x9bc13983e900da 0xd6c3a38b5a8117 0x2644fe80df1f9e 0x13ec045880b1faa) (w 0x20a40a480cd11de 0x1f5c48283b30082 0xefc68181c30342 0x2434070843f0066)) (q (w 0x1ec01c864701fe 0x18c455c40338002 0x304a01cc74b0df6 0x36c0194041868a) (w 0x1ee1a588608067 0x1ac0ff802d06e9 0x2f2a016c73b0dda 0x313c4ec408b8902))) (q (q (w 0x27c42fe85ff0516 0x25741638a27057a 0x1f643ef871913de 0xbd404582f90fca) (w 0xed4317848103ca 0x403c18f408b8002 0x1d7c14d857b0436 0x119c31184fb01ee)) (q (w 0x24e0008543079a 0x14f42d5805b1501 0x74c00e835f1d56 0x13ec31185430126) (w 0xacc0cc808b11de 0xbe444f88290232 0x22cc47c890d0c5e 0x22e0008033076a))))) (q (q (q (q (w 0x24e0c980211d05 0xbec2dd80f51685 0x415380f7033e 0xa94651821a814f) (w 0x125c0da83cd0b56 0x42bc80330362 0x202c0d28c16819b 0xd04582904f006e)) (q (w 0x328438a832515f6 0x374c28e85e70966 0x184c4de8131144e 0x3dc153827b0502) (w 0xde00080330af2 0x346396898f0125 0x17fc145834f00ed 0x1cdc51681030e4a))) (q (q (w 0x120c0c98c01000e 0xbe447c80371052 0x1e0f280331166 0x7201bc19502f9) (w 0x74c61e82b3015e 0x79401b880b000e 0x243417c80cd11de 0x841e040378002)) (q (w 0x24c452f898f03fa 0x1cdc39187270e56 0x1c0de80371052 0x243406688ef03ca) (w 0x1e002808b11f2 0x1b41368cf11c65 0x54c6418572806f 0x46415983b70106)))) (q (q (q (w 0x3dc14d81a504ea 0x17e436340778002 0x64c44f830b0e46 0x22c17884908117) (w 0x1dc4148119033e 0x24ac4bf85ae80ef 0x20a404582f1033e 0x46c00e841907be)) (q (w 0x1dc0e9827f187a 0x23bc0f280371016 0x22cc1da83830902 0xcc0038621002a) (w 0x1e462800109a6 0x180c30681d300bd 0x26f432e80b504f6 0x3dc15382b30cc6))) (q (q (w 0x28bc78940158002 0x1bdc1d2405f8902 0x443e3814100fa 0x158c2c385851e22) (w 0xacc00a82e302a6 0x202c0c9882901ee 0x24141378add061e 0x134c33286a505f2)) (q (w 0x3cba03bc0010232 0x158c00a8829045e 0x263c24a8f1111de 0x1dc394872b0f82) (w 0xbe4352805f076a 0xcc45984d30cca 0x56000890507ca 0x318c0e7861512b1)))))) (q (q (q (q (q (w 0x3dc46281190332 0x1a9c39088290002 0x24141f284d3076a 0x54c062405f8002) (w 0x1854405892b008e 0xc5413d8dcb0112 0x441ce81d305e2 0x66408d850d003a)) (q (w 0x3dc15389af0566 0x11e00088c50232 0x120c0c98d410889 0x23e427f80471052) (w 0xf9401988b3118a 0x20a2023c6390c8e 0x13944d88483054e 0x1942a740778002))) (q (q (w 0x147c55583250a1e 0x11c460b81d30372 0x54c041801d0022 0x46408d850d0cc6) (w 0x3dc15389af0566 0x1dc0c781931052 0x9c4788880b0ac6 0x292452f87c1131e)) (q (w 0x1c9c394872b1312 0x17c31c80470e4a 0xf9400a890d0c42 0x22cc462890504de) (w 0x42698033000e 0x10b406b8002800f 0xb9c18a89a88007 0x3f3c11f8135039e)))) (q (q (q (w 0xedc794800f003a 0x40cc80f70556 0x1dec49980d4801f 0x120407c8e3311de) (w 0x22cc25c890d00a2 0xa3a00ac43f0066 0x13147de81070eae 0x1ec16b810f021a)) (q (w 0x11e02880490902 0x7bc1248381016d 0xf3475386271516 0x11c477405f8002) (w 0x64c04582f700be 0x202c0cf800f1052 0x1442df848d002a 0x22cc47c84b9121a))) (q (q (w 0x3e003843f0066 0x2f9417b83db0305 0x560c9808b0e42 0xf6c00a81df0305) (w 0x1c845f289350092 0x3ef200ac26f0326 0x13142608069021a 0x296c0f6807b0626)) (q (w 0xf940288481080e 0x12d41d383ac808f 0xcc13282e706f6 0x202c0478001076e) (w 0x23bc27d861f07ee 0x20a407b8199008e 0x3c482826f002a 0x14424084b9121a))))) (q (q (q (q (w 0xcc45988f91746 0x1c21f84d3000a 0x66c15840078002 0x16dc61d400f8002) (w 0x26bc18a82e70022 0x146200ac0010c72 0x92023c51b0476 0xcc512404980a2)) (q (w 0x262454d405f8002 0x1a034c725145a 0x3b2a003c00112aa 0x4023827b0e22) (w 0x2c203bc0331c5a 0x22ca045c2f903ca 0x9a202fc03300be 0x40e640af8002))) (q (q (w 0x2d6000827a8163 0x3aa05bc0010209 0x407d40c58002 0x356000823e819b) (w 0xa4206bc00101cd 0x414940d98002 0x386000828c81bf 0x74a073c001053d)) (q (w 0x415240eb8002 0x40e00082a681f7 0x9e2082c00104c9 0x415941078002) (w 0x45600082c08213 0xb2a090c0010301 0x416741238002 0x3ce00080f2824b)))) (q (q (q (w 0x38a093c0010555 0x417240e38002 0x4c600082e08257 0xea2099c0010609) (w 0x41c741358002 0x50600082368273 0xa5a07fc00101fd 0x41e241478002)) (q (w 0x53600083b48297 0xb720a7c0010799 0x41df41518002 0x15e000805682ab) (w 0x6207bc00101ed 0x41bd40198002 0x57600083fa82b7 0x5ba080c0010201))) (q (q (w 0x41db415f8002 0x600082d082c3 0x148446a869b0159 0x17c028802501b6) (w 0x2412056c14d000e 0x2b446988c30862 0x17c028814d000e 0x1c06d88d4815b)) (q (w 0x4b40c685f282c7 0x104769416581ee 0x2d449884f88083 0x13ac10082ef0dda) (w 0x212c10580eb04da 0x61403380731016 0x4b40b28e8f1502 0x3b4c08c81090f1a))))))))) (q (q (q (q (q (q (q (q (w 0x3c432381a701ee 0x27bc02040738cca 0x288c5e585fd0fb2 0x14840398829091e) (w 0x345a020c0f103ca 0x202c41482f104da 0x1a5450a8157089e 0xcc0788041121a)) (q (w 0x1060f286470a42 0x26d43a286f718d9 0x19c1ba84290916 0x43409682d3044e) (w 0x337c2218b590216 0xd2c1cd807b04fa 0x101c0f280db11f2 0x1ce07b81a705f2))) (q (q (w 0x1ec5ac810d044d 0x23e4414839b091e 0x79417c80db00e6 0x202a039c025080e) (w 0x27f40d983d501de 0x3be06d890d0d2a 0x3ba07ec1e501f9 0x58c020802500e6)) (q (w 0x47a020c05f015a 0xbe407e8227005a 0x101c0f2862f0052 0x1ec086810f0696) (w 0xb606d89048053 0x4c46a40418082 0x1ce0208007119a 0x53c0a385ab0435)))) (q (q (q (w 0x1745b088ef0066 0x1442bc869b004a 0x3ac125405d829a 0x150c08c8aa3023a) (w 0x2d2056c62308ce 0x2b447740ef837a 0x3ec3af40ad96c2 0x15ec2cf83ab02ea)) (q (w 0x36c47785471fa6 0x7208fc0f7034e 0x181c07b8fcf167e 0x1b41ba41478c12) (w 0x11c40583250e7a 0x51c0758b530a36 0x13ec1a283cf06ba 0x16c04f81ee808f))) (q (q (w 0x11c4023840107a6 0x47c1f785a909d6 0x150c301860709ce 0x11e0d380db11de) (w 0x2cdc27685dd09d5 0x23bc2a184fb1fa6 0x1da02dc1a701b6 0x62400b82ef01d6)) (q (w 0x7bc23882510316 0x3aac27583cf03ba 0xfbc2d4879b0a72 0x13ec056864700b6) (w 0x36c4778543029e 0xd7464d405b834e 0x16a03bc5a9013a 0x24448682f9008e))))) (q (q (q (q (w 0x11e06d88ef0a86 0x90c3d8831b0469 0x24645ec84cd0b42 0x98413387d912ba) (w 0x20a42478a0f1796 0x101c27f82f9008e 0x17c02e80ad004a 0x23bc2a18091121a)) (q (w 0x11e03980db0082 0x241202dc5e100c1 0x10402388ed0026 0x149c1de8a3e8083) (w 0x7e2023c5f51e5a 0x172431a8f191e82 0x4fc39187bb0ff6 0xbe4045859305fe))) (q (q (w 0x304236405d84de 0xdfc14482fd0db6 0x10c4477405f9382 0x1427f805c80e7) (w 0x58c0a680730082 0x474551813880bb 0x188c27d811917d2 0x23ba02ec14d00ba)) (q (w 0x174317813f01b6 0x3a3c03a40738082 0x3dc7698be909da 0x4c34f8829033a) (w 0x4fc1048a0f00e6 0x19942df803304de 0x174317864702c6 0x1ce462805d8082)))) (q (q (q (w 0x2b3c55c812900bd 0x1c942cd89311266 0x18bc78982530e46 0xe6c1378a0f05f2) (w 0x22cc47c813b080e 0x1401980731746 0x17606d804100ba 0x4640d0878d1c19)) (q (w 0x255c1158ed303c2 0x1d606685cc80e7 0x41405a408b823a 0x3ac4ac82330c2a) (w 0x3dc0d38e8f003a 0x1484039852112ae 0x10400388d50b7e 0x16a048c05d121a))) (q (q (w 0x13ac30b83ff01b2 0xff42a380bf082e 0x18400586210b96 0xe8c6fb405b834e) (w 0x18427d805b026a 0x2d41668e8c80b7 0x6842e686151086 0x3ac02d89590232)) (q (w 0x23bc030800b019a 0x1042df890d0122 0x2314003805d11aa 0x1b41f481ec80b7) (w 0x3ac25f81b880c3 0x1124059801d0132 0x64072808302a6 0x42c030880b02c2)))))) (q (q (q (q (q (w 0x69c07b826f00f6 0x24678980408107 0x1ca45248a5f07e1 0x2c141f8409d8e4e) (w 0x274048409f8d56 0x7bc2a040918082 0x26c1e780530b62 0x187c096818b0142)) (q (w 0x1abc145860080a7 0x1dcc01c84610e3a 0x5c48d80a5003e 0xbdc17980530216) (w 0x18dc429809105e2 0x1c543f0875d0ed2 0x1427f880b013e 0x13ec0d38051080e))) (q (q (w 0x23e407b808311de 0x16c4868041087e 0x17446a80331166 0x25e400e4039800e) (w 0x15c794816502a6 0x3dc0d380390032 0x1c02e88d5121a 0xcb42fc89388073)) (q (w 0x300c5dc8c39191a 0x1c94498893315ce 0x1442478f130e46 0x4f40a0821a80a7) (w 0x8742c6405781aa 0x146c28c86fb0676 0x1400f80eb1caa 0x15a041c0410b7e)))) (q (q (q (w 0x109c041801d018a 0x62c70a8095012e 0x153c085880b030e 0x13c290807b00c2) (w 0xbc40d0890d04de 0x20a402982f305ee 0x22cc2df88f90072 0x235402d80050082)) (q (w 0x15e019800700ba 0x96a030c09d04e5 0x1ac06e82010dee 0x86c10e8f7f0d6a) (w 0x61c0c584b70136 0x42c087810d056a 0x144247843f0066 0x27f2041c4fb05e2))) (q (q (w 0x7405580d50cf2 0x2540d08229025a 0x25459381ef0a82 0x62c0d180cf0136) (w 0x202c27d82f1030e 0x15c477861f00c2 0x20a448681a100a6 0x10421f88f90072)) (q (w 0x22cc00388d500b6 0x246002803300ba 0xf5457387bd0ff5 0x2c8c05983250b22) (w 0x86c0a1807f03a2 0x25e0198189096e 0x1fec1928ae70f79 0x13ac6fd83d50a3a))))) (q (q (q (q (w 0xb6c20e8465070a 0x86c12e80e102ba 0x19204dc5bf0066 0x1ef4101844706d6) (w 0x2b9c377873d0eca 0x8740e8815f064a 0x2c9c2a085910136 0x7bc04b817b0132)) (q (w 0x144203843f09fe 0xbc4020826f009e 0x3ac00f861f09f6 0x16cc1e8803e803f) (w 0x7c01fc61f042a 0x5c08b811300e2 0x202c178848f0122 0x187c041805100c2))) (q (q (w 0x684029805711de 0x9bc01c8829121a 0x235402d804111f2 0xcc02e88b3000e) (w 0x5c2ef401f800a 0x202c00f80cd018a 0x68402982f100c2 0x16c47c80391052)) (q (w 0x104003800511aa 0x1e06d80331166 0x2b744058229195d 0x23bc1a280fd0e46) (w 0x3fc08c83c308a2 0x1c45982f90822 0x12c4091401f804a 0x2352019c0070206)))) (q (q (q (w 0x2d0c540401f803e 0x3e0201cc3f30132 0x29a020c77b0bee 0x4240a989af1942) (w 0x5342408b30809f 0x202c0a98039009e 0x46417c81e502fa 0x14e33281990212)) (q (w 0x15e56e8b25209d 0x13c0a6804b1661 0x14c0a988ef0072 0x67c08c841f0212) (w 0x238c19580571016 0x44201cc0070cca 0x1e143bd8fc10e32 0x3a0a010c021198a))) (q (q (w 0x794840802100d2 0x137a010c4830656 0xa020ca7f0082 0x310c29f8dbf1496) (w 0x26245cd87910382 0x24a001c4830656 0xa025c7250ef6 0x104264804b025e)) (q (w 0xe441484830042 0xbe447c80051802 0xe003890511c6 0x20a4084811902c9) (w 0x202c001818f0326 0x1c471832b00ae 0x25fc409807c8007 0x54c6598ca10132))))))) (q (q (q (q (q (q (w 0x202c7d481190212 0x51407b810300ae 0x8600385bf0cca 0x120c0c9826f169d) (w 0x1a940a680211052 0xc2df80cb07ca 0xbe4471801f0656 0x2314003866511aa)) (q (w 0xcc42b387908007 0xe06d8002803f 0x862c981e50951 0x76201cc00711c5) (w 0x3a405a81010b02 0x12c4019860d0c2a 0xce0cc80070206 0x24ec24385251d5d))) (q (q (w 0x18d42848a990616 0xbe426385f90bea 0x10602589250326 0x267c3f980d10fe1) (w 0x131c01988290082 0x28c48288e311f2 0x534003800300a2 0x1444594033800a)) (q (w 0xba019c0030066 0x1b2406b806b065e 0x1bec37e86d31caa 0x17a017c10d000a) (w 0xc2422f81f70f86 0x331c14486c31872 0x1c644378005005e 0x1cb411087ed1492)))) (q (q (q (w 0x11343f589330fe6 0xbe17c862f098e 0x294c0fe828101dd 0x8f413081df020a) (w 0x24cc4c78397005e 0x1fac3f887e90dee 0x23e422682f90fe6 0x1ccc414841f0146)) (q (w 0x1c31784c711c6 0xce019802f8006 0xc020c4b91165 0x2f2019c0db0066) (w 0xe409588290326 0x1a9400184c7029a 0x22cc33280330b7e 0x104017800300a2))) (q (q (w 0xa017c0db0006 0xe2001c02f011a 0x1acc2ae402f81b6 0x24140d081db0d36) (w 0xce001814d0862 0x2fa47e98ddf0021 0x202c1368ccf11de 0x424096816500ce)) (q (w 0x68407880f7010a 0x10676983450232 0x10440968a1b195d 0x12e00388b30146) (w 0x1f6407e808b11dd 0x123c1368bcb1016 0x104414804b141e 0x68408c8ed3068a))))) (q (q (q (q (w 0xbc019800301e2 0xce012802d05f2 0x251a020cc3d0529 0xa24122404b891e) (w 0x257423682bd17b2 0x762027c2f91262 0x5d408080b50462 0xa029c007016e)) (q (w 0x13aa02bc43f0ab2 0xf42528997150a 0xf600380030342 0x34c40580991a35) (w 0x308c0a4825f04da 0x242758471180a 0x3fc0aa81a1007a 0xcc02b814d0006))) (q (q (w 0x1dc00e403d800e 0x4dc10d808920f6 0x684108817102ea 0x395202dc10501ee) (w 0x1bdc027820100d6 0x11c456087610eae 0x81413081df00b6 0x132c3a5838b047a)) (q (w 0xbe4001866f02b2 0x18bc36c839b1052 0xa4477802f080e 0x53447c803d1166) (w 0xa644c803300ae 0x17c07181df18d9 0x300c2498c9f0c6e 0x262449987670442)))) (q (q (q (w 0x1fb439687190dee 0x1b6401487f30fd6 0x18bc44c88f90736 0xbe402b814d005e) (w 0xcc01e88b3080e 0xf445984070096 0x15c0a6802f0c5e 0x1c00640298066)) (q (w 0x48c30a8052801b 0x241406d8028805f 0x86010802981b6 0x52c05a80e71d19) (w 0x2c6430a8031006a 0x34c406685cd0a62 0x2fa4311811d06be 0x464769802100aa))) (q (q (w 0x3400184d30342 0x50a018c14d0006 0x185458c80b501ce 0x34c45518229006a) (w 0x39641af80cd0a62 0x23bc0208be90c46 0x68408c8ed30042 0x534001800d028a)) (q (w 0x319447140038062 0x36c00180070052 0x1dec00f8a548007 0x88c27280dd069e) (w 0x120c7f0853515da 0x4c200fc3e50656 0x1a3408a8391009a 0x1df45248e848043)))))) (q (q (q (q (q (w 0x394c35a821f065e 0x43408781931586 0x1ada014c477090e 0x138c1bf844117ee) (w 0x1cac524898f043e 0x121c23b80290e4e 0x434087819307ca 0x7940f480468053)) (q (w 0x3d2018c0030bf2 0x66c093800f018e 0xce08280c2801f 0xf600180db1219) (w 0x34c657805902e5 0xe4c0314047800e 0xeac05c8e451cce 0x187c07f8449012a))) (q (q (w 0x2ea025c3f90b4e 0x4f421d82750756 0x12c00e841501e6 0x12e1fc80ff002e) (w 0x7413a813d01e5 0x12c1d784490176 0x187c591801107f2 0x21a025c0170b4e)) (q (w 0x612026c27707f2 0x352423480f30bb6 0xc5402683430022 0x1c00b80ff0096) (w 0xe041f98078802f 0x187c07f8047002e 0x20402240178b4e 0x179420040458672)))) (q (q (q (w 0xc5413a81ef00fe 0x2c8c5a08e251b3e 0x187c59380110c7e 0x5fa008c00b0b4e) (w 0x441f980991682 0x3fc00b8071008a 0x1002022c5a70c3e 0x2ec0f7825d0726)) (q (w 0x2c9c00883f91686 0xc5400585a70c3e 0xd401d80b117ea 0xba005c045002e) (w 0x7741dd4011800e 0x1b401b8a4d169e 0x187c0ca826d07ce 0x1ca421381fa802f))) (q (q (w 0x440578a6f062a 0x187c2d3801708e2 0xf9c13680f911de 0x202c46a802500da) (w 0x1bc0cc80db1b46 0x202c0cf800a8023 0x1224011894b11de 0x368c46a8829004a)) (q (w 0xc010814d01b6 0x22ca005c03d0022 0x2e005801181b6 0x5e2d885b30065) (w 0x42005c00b0059 0x86005803d0056 0x4c30c86930035 0x844848905000e))))) (q (q (q (q (w 0x2432005c0030016 0x368c46240038006 0x1c25881328027 0x1e8c0148ca68037) (w 0x861f28d3f00f6 0x1f044c781071361 0x2fcc394872b011e 0x16fc137802111de)) (q (w 0x64c47c863907ca 0x4c01c801b1052 0x1400588d50006 0xa00dc0db029a) (w 0x3ccc02140138026 0x3382010c4e31be2 0x5c7a6895b05e2 0x187c01081951016))) (q (q (w 0x263c78a8d3f11de 0x664396893313de 0x1f1c3de87bb0f8a 0x3fc2b28cd501da) (w 0xc47c88e31052 0x1413780130e42 0x6c32385bf0d4e 0x1c00588d507ca)) (q (w 0x32002c01101b6 0x22ca006c14d02a2 0x3f5432440118026 0x265c1928b7b1016) (w 0x1a22009c1550aca 0x87430f803f04ba 0xbcc1c688ef0b22 0x34fc4c883b905e2)))) (q (q (q (w 0x1c943ce87bd0612 0x16d440582130356 0x3fc09280131052 0x4400180390aca) (w 0x14005826f001a 0x1606d80071166 0x54c007400b883e 0x202a006c0f702c2)) (q (w 0x242c240800d072a 0x238c19581210212 0x3e00380050006 0x1c6c3188409128d) (w 0x1cf43bd8e831a1a 0x242c0648ae70e4a 0x20a424181930242 0xcac44c88f9001e))) (q (q (w 0x1c002800311c6 0x5340998828801f 0x1c23884810906 0x6e44054011800a) (w 0x5417880b10f2e 0x143400e833f073a 0x4640a681030236 0x4240cc80f70022)) (q (w 0x4e0058007118a 0x141f28247142d 0xef42b48588802b 0x2bb45758d43169e) (w 0x4c4148193003e 0x9bc1f28011002a 0x238c47c800f120a 0x1c0028003118a)))))))) (q (q (q (q (w 0x64006400f91aa 0x15f4028400d833e 0x344144011800a 0x3a14827880b0022) (w 0x1cb4582877b0fc6 0x1d744c489ed120a 0x14414788690ec2 0x238c44c832b001e)) (q (w 0x1c002800311aa 0xe7c2d881ac801b 0x1884006890b0f16 0x3c7460a400f8006) (w 0x1bbc3ce8e190402 0x71c17686fb0e22 0x165c2ca86f30382 0x159427b81e5170e))) (q (q (w 0x8d43ec4011800a 0x101c27b80111e2a 0x46002856504de 0xc0068695004d) (w 0x56312890a8027 0x15bc3168031200d 0x24cc0bc81290c9a 0x1c8c392893113de)) (q (w 0x16fc471889911f2 0x202a00bc007000a 0x123c00b8bcf142a 0x238c19580131052) (w 0xc00680150d2a 0xff200ac007000a 0x40447780bf0b96 0x6f406f80fb0de6)))) (q (w 0x3a3c19f8c3d0372 0x255c07b81b702ca 0x134c00086e50aca 0x1c0d488e3120a) (w 0xb8016 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,140204712927389),(1,2081016),(2,84),(3,229),(4,132506252427473),(5,631424382291810630712165539888),(6,2031840),(7,136355549732988),(8,37783101304556012197044290),(9,16644972701),(10,16644972759),(32,136354945753220),(36,14362312789),(57,1148544363917926556),(58,14429593733),(84,1148544912935215247),(109,249),(114,123709689569425),(123,1286293),(169,136349240926345),(173,9408830365177941754001),(176,1148538312040022161),(264,14765236371),(410,77078282337941882249027756),(730,563012082606514193),(882,16912449632),(1073,1657393389933207569),(1166,1896059428286267400),(1187,4612235513113439019090),(1395,1878069770264944708),(1430,4612172462718655832146),(1469,62129655283729),(1600,1148550411634614491),(1726,21476401329),(1810,140204511649967),(1886,463926293131092053),(1897,1761478),(2030,4612194980716792684626)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2749243 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (w 0x218c1f4891d0f7d 0x3b4c405834500da 0x9bc471832b0016 0x134c00086e5120a) (w 0x540068005000e 0x5400740018006 0x1cc03a80408017 0x238c00585b51016)) (q (w 0x20a400a8905001a 0x600380030002 0x389405483350171 0x54c072820b0b66) (w 0x3dc108816102b6 0x23bc2038fdd08e2 0x6a447c88990022 0x1242b28b7b1016))) (q (q (w 0x1446288e30656 0x4c2a88905000e 0x1c0008003001a 0x17bc6be86808017) (w 0x32042d386950012 0x23bc48287250c3e 0x3f74573862d0ac6 0x123c4a38b2d1d7a)) (q (w 0x124203800b1052 0x238c1958001118a 0x1c002800d0006 0x1b6) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h27 h28 h30 h32 h36 h44 h52 h58 h59 h64 h76 h79 h92 h100 h108 h111 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2749243 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3908,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R (R u20 Z1014 20) u28 28) u52 52),(R Z2062 u100 100),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z286,Z4084,Z286,Z286⟩,Z1235,Z2341,Z3259⟩,⟨⟨Z502,Z4160,Z502,Z502⟩,(R u79 Z1595 79),Z2548,Z3531⟩,⟨(R u79 Z767 79),(R u101 Z1889 101),Z2794,Z3762⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3953,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1080 21),Z2124,(R u121 Z3037 121)⟩,⟨⟨(R Z349 u69 69),Z4101,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1313 u30 30) u58 58),Z2366,(R Z3313 u96 96)⟩,⟨(R u92 (R u76 Z594 76) 92),(R u101 (R u65 Z1703 65) 101),Z2594,Z3613⟩,⟨(R u79 (R u76 Z810 76) 79),(R u101 Z1933 101),Z2829,Z3789⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3999,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1131 21),Z2188,(R u121 Z3144 121)⟩,⟨⟨(R u1 Z417 1),Z4128,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u92 (R u76 Z1436 76) 92),Z2383,Z3337⟩,⟨(R u79 Z660 79),(R Z1760 u100 100),Z2646,Z3656⟩,⟨(R u20 Z896 20),(R u37 Z1972 37),Z2863,Z3829⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4036,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 (R u20 Z1187 20) 32),(R u37 Z2290 37),(R Z3209 u122 122)⟩,⟨⟨Z479,Z4144,Z479,Z479⟩,Z1536,(R Z2459 u64 64),Z3456⟩,⟨Z706,(R Z1813 u100 100),(R u101 (R u85 Z2746 85) 101),Z3715⟩,⟨(R u20 Z943 20),(R u36 Z2024 36),Z2897,Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3914,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R Z1059 u5 5) 21),(R u57 Z2070 57),(R u121 Z2938 121)⟩,⟨⟨Z290,Z4088,Z290,Z290⟩,(R u57 (R u27 Z1248 27) 57),Z2345,(R Z3263 u111 111)⟩,⟨⟨Z510,Z4164,Z510,Z510⟩,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R Z2565 u52 52) u58 58),Z3568⟩,⟨(R (R u79 Z774 79) u111 111),(R u101 Z1895 101),Z2798,Z3769⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3958 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1104 85),(R (R Z2141 u44 44) u58 58),(R u92 Z3096 92)⟩,⟨⟨Z380,Z4116,Z380,Z380⟩,(R u92 Z1325 92),Z2370,Z3317⟩,⟨(R u92 (R u76 Z605 76) 92),(R u36 Z1724 36),(R (R Z2619 u52 52) u59 59),Z3617⟩,⟨Z818,(R u101 Z1937 101),Z2838,Z3811⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4003,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1156 85),(R (R Z2195 u44 44) u59 59),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4132,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1470 u30 30),Z2390,Z3378⟩,⟨Z675,(R u36 Z1771 36),Z2684,Z3663⟩,⟨Z901,(R u101 Z1987 101),(R (R Z2881 u52 52) u64 64),Z3833⟩⟩,⟨⟨⟨(R u36 (R u20 Z151 20) 36),Z4041,(R u36 (R u20 Z151 20) 36),(R u36 (R u20 Z151 20) 36)⟩,(R u20 Z1195 20),(R u101 Z2311 101),Z3231⟩,⟨⟨(R u76 Z486 76),Z4148,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1546,(R (R Z2482 u108 108) u111 111),Z3491⟩,⟨Z715,(R u36 Z1822 36),Z2766,Z3721⟩,⟨(R u27 Z954 27),(R u36 Z2030 36),Z2906,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3941,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1064 85),(R u121 Z2093 121),(R u121 Z2942 121)⟩,⟨⟨(R Z298 u69 69),Z4092,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1280 121),Z2349,Z3295⟩,⟨(R (R Z534 u12 12) u15 15),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2579,Z3574⟩,⟨(R u32 Z791 32),Z1905,Z2806,Z3776⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3984,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1108 85),Z2152,(R u57 Z3111 57)⟩,⟨⟨Z400,Z4120,Z400,Z400⟩,(R u27 Z1353 27),Z2374,Z3322⟩,⟨(R (R Z640 u5 5) u15 15),Z1729,Z2630,Z3635⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1941 101),Z2849,Z3820⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4009,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1166 85),(R (R Z2218 u108 108) u111 111),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z455,Z4136,Z455,Z455⟩,(R u85 Z1484 85),(R Z2406 u15 15),Z3412⟩,⟨(R Z694 u30 30),Z1782,(R (R Z2699 u84 84) u100 100),Z3670⟩,⟨Z928,(R u101 Z2000 101),(R (R Z2885 u52 52) u64 64),Z3854⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4045,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u20 Z1201 20),Z2329,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z492,Z4152,Z492,Z492⟩,Z1553,(R (R Z2486 u108 108) u111 111),Z3510⟩,⟨Z720,(R (R u36 Z1840 36) u44 44),Z2771,Z3749⟩,⟨(R (R Z984 u84 84) u91 91),Z2046,Z2910,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3948,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1073 85),(R u121 Z2106 121),(R u121 Z3026 121)⟩,⟨⟨(R u79 Z335 79),(R Z4097 u60 60),(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1309 u28 28) u30 30),Z2359,Z3302⟩,⟨(R u79 (R u76 Z545 76) 79),(R u37 (R u1 Z1677 1) 37),(R Z2589 u122 122),Z3579⟩,⟨(R u79 (R u76 Z804 76) 79),(R u37 Z1911 37),Z2814,Z3783⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3995,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1112 85),(R (R Z2167 u108 108) u122 122),(R u121 Z3132 121)⟩,⟨⟨Z404,Z4124,Z404,Z404⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2378,Z3328⟩,⟨(R u79 Z648 79),Z1756,Z2642,Z3651⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1961 37),Z2855,Z3825⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4013,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1170 85),(R Z2222 u111 111),Z3204⟩,⟨⟨Z469,Z4140,Z469,Z469⟩,(R u85 Z1493 85),Z2444,Z3447⟩,⟨Z700,Z1808,(R u37 (R u21 Z2720 21) 37),Z3708⟩,⟨(R Z932 u84 84),(R u36 Z2017 36),Z2889,Z3873⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4049,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1229 u84 84) u96 96),Z2335,Z3242⟩,⟨⟨(R u76 Z498 76),(R Z4156 u60 60),(R u76 Z498 76),(R u76 Z498 76)⟩,(R u32 (R u27 Z1560 27) 32),Z2511,Z3517⟩,⟨(R u79 Z756 79),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2790,Z3758⟩,⟨(R u20 Z1001 20),Z2053,(R u57 Z2925 57),Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3909,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R u20 Z1015 20) u28 28) u52 52),(R Z2063 u100 100),(R u121 Z2935 121)⟩,⟨⟨Z287,Z4085,Z287,Z287⟩,(R u57 (R u27 Z1239 27) 57),Z2342,(R Z3260 u111 111)⟩,⟨⟨Z503,Z4161,Z503,Z503⟩,(R u79 Z1599 79),Z2560,Z3563⟩,⟨(R u79 Z771 79),(R u101 Z1890 101),Z2795,Z3763⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3954,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1083 21),Z2135,(R u121 Z3039 121)⟩,⟨⟨Z353,Z4102,Z353,Z353⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2367,(R Z3314 u96 96)⟩,⟨(R u92 (R u76 Z597 76) 92),(R u101 (R u65 Z1704 65) 101),(R (R Z2615 u52 52) u59 59),Z3614⟩,⟨(R u79 Z812 79),(R u101 Z1934 101),Z2830,Z3791⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4000,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1133 21),(R (R Z2191 u44 44) u59 59),(R u121 Z3150 121)⟩,⟨⟨Z429,Z4129,Z429,Z429⟩,(R (R u92 (R (R Z1442 u84 84) u91 91) 92) u96 96),Z2385,Z3338⟩,⟨(R Z669 u69 69),(R Z1761 u100 100),Z2674,Z3658⟩,⟨(R u20 Z897 20),(R u37 Z1974 37),Z2869,Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4037,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u20 Z1189 20),(R u37 Z2296 37),(R Z3210 u122 122)⟩,⟨⟨(R Z480 u12 12),(R Z4145 u60 60),(R Z480 u12 12),(R Z480 u12 12)⟩,Z1543,(R (R Z2460 u44 44) u64 64),Z3471⟩,⟨Z707,(R Z1814 u100 100),Z2753,Z3716⟩,⟨(R u27 (R u20 Z944 20) 27),Z2025,Z2900,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3915 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1060 85),(R u57 Z2074 57),(R u121 Z2939 121)⟩,⟨⟨Z291,Z4089,Z291,Z291⟩,(R u57 (R u27 Z1251 27) 57),Z2346,Z3291⟩,⟨⟨Z512,(R Z4165 u60 60),Z512,Z512⟩,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R Z2567 u52 52) u58 58),Z3569⟩,⟨(R (R u79 Z775 79) u111 111),(R u101 Z1896 101),Z2802,Z3773⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3959,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1105 85),(R Z2142 u58 58),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z386,Z4117,Z386,Z386⟩,(R u92 Z1326 92),Z2371,Z3318⟩,⟨(R u92 (R u76 Z608 76) 92),(R u36 Z1726 36),Z2621,Z3618⟩,⟨(R u76 Z821 76),(R u101 Z1938 101),Z2839,Z3813⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4004,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1157 85),(R Z2196 u59 59),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4133,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1475 85),Z2394,Z3388⟩,⟨Z678,(R u36 Z1773 36),(R (R Z2696 u84 84) u100 100),Z3665⟩,⟨Z908,(R u101 Z1988 101),(R Z2882 u52 52),Z3835⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),Z4042,(R u36 (R u20 Z157 20) 36),(R u36 (R u20 Z157 20) 36)⟩,(R u32 Z1197 32),(R u101 Z2320 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u76 Z488 76),Z4149,(R u76 Z488 76),(R u76 Z488 76)⟩,(R Z1547 u96 96),(R (R Z2483 u108 108) u111 111),Z3495⟩,⟨Z717,(R u36 Z1825 36),Z2767,Z3722⟩,⟨(R u27 Z956 27),Z2031,Z2907,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3942,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1065 85),(R u121 Z2096 121),(R u121 Z2943 121)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4093,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R Z1282 u91 91),Z2353,Z3296⟩,⟨(R u79 (R u76 Z539 76) 79),Z1659,Z2583,Z3575⟩,⟨(R u32 Z793 32),(R u37 Z1906 37),Z2811,Z3778⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3989,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1109 85),Z2161,(R u57 Z3112 57)⟩,⟨⟨Z401,(R Z4121 u60 60),Z401,Z401⟩,(R u27 Z1355 27),Z2375,Z3323⟩,⟨(R (R Z644 u5 5) u15 15),Z1732,Z2636,Z3639⟩,⟨(R u21 (R u1 Z849 1) 21),Z1958,Z2850,Z3821⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4010,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1167 85),(R (R Z2219 u108 108) u111 111),Z3187⟩,⟨⟨Z459,Z4137,Z459,Z459⟩,(R u85 Z1487 85),Z2435,Z3415⟩,⟨(R Z695 u30 30),Z1783,(R u37 (R u21 Z2710 21) 37),Z3680⟩,⟨Z929,(R Z2009 u111 111),Z2886,Z3861⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4046,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u32 Z1202 32),Z2330,(R Z3237 u59 59)⟩,⟨⟨Z495,Z4153,Z495,Z495⟩,(R u32 (R u27 Z1554 27) 32),(R Z2487 u108 108),Z3512⟩,⟨Z721,(R (R u36 Z1841 36) u52 52),Z2776,Z3752⟩,⟨(R u20 Z990 20),Z2047,Z2911,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3950,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u121 Z2109 121),(R u121 Z3027 121)⟩,⟨⟨(R u79 Z343 79),(R Z4098 u60 60),(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2361,Z3304⟩,⟨(R u76 Z547 76),(R u37 (R u1 Z1678 1) 37),(R Z2591 u122 122),Z3589⟩,⟨(R u79 Z805 79),(R u37 Z1913 37),Z2815,Z3784⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3996,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1128,(R Z2168 u122 122),(R u121 Z3137 121)⟩,⟨⟨Z405,Z4125,Z405,Z405⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2379,Z3331⟩,⟨Z651,Z1757,Z2643,Z3652⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1969 37),Z2856,Z3826⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4014,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1171 85),Z2276,(R Z3205 u122 122)⟩,⟨⟨Z476,Z4141,Z476,Z476⟩,Z1496,Z2450,Z3449⟩,⟨Z703,Z1809,(R u101 (R u85 Z2736 85) 101),Z3710⟩,⟨(R Z933 u84 84),Z2019,Z2892,Z3874⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4081,(R Z271 u5 5),(R Z271 u5 5)⟩,(R (R Z1230 u84 84) u96 96),Z2336,Z3246⟩,⟨⟨(R u76 Z499 76),(R Z4157 u60 60),(R u76 Z499 76),(R u76 Z499 76)⟩,(R u32 Z1562 32),(R u121 Z2516 121),Z3521⟩,⟨(R u79 Z761 79),(R u37 Z1873 37),Z2791,Z3759⟩,⟨(R (R u20 Z1010 20) u28 28),Z2057,(R u57 Z2926 57),Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3910,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1044 21),Z2064,(R u121 Z2936 121)⟩,⟨⟨Z288,Z4086,Z288,Z288⟩,(R u57 Z1242 57),Z2343,(R Z3261 u111 111)⟩,⟨⟨Z504,(R Z4162 u60 60),Z504,Z504⟩,(R (R Z1601 u91 91) u96 96),(R (R Z2562 u52 52) u58 58),Z3564⟩,⟨(R (R u79 Z772 79) u111 111),(R u101 Z1891 101),Z2796,Z3764⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3955,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1102 u30 30),(R (R Z2138 u44 44) u58 58),(R u92 Z3085 92)⟩,⟨⟨Z370,Z4114,Z370,Z370⟩,(R u92 Z1315 92),Z2368,(R Z3315 u96 96)⟩,⟨(R u92 (R u76 Z599 76) 92),Z1712,(R (R Z2616 u52 52) u59 59),Z3615⟩,⟨(R u76 Z814 76),(R u101 Z1935 101),Z2832,Z3792⟩⟩,⟨⟨⟨Z87,Z4001,Z87,Z87⟩,(R u21 Z1142 21),(R (R Z2193 u44 44) u59 59),Z3155⟩,⟨⟨(R u65 Z434 65),(R Z4130 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1462 21),Z2387,Z3339⟩,⟨Z671,Z1765,Z2675,Z3660⟩,⟨(R u20 Z898 20),Z1983,Z2875,Z3831⟩⟩,⟨⟨⟨Z139,Z4039,Z139,Z139⟩,(R u32 Z1191 32),(R u101 Z2307 101),Z3211⟩,⟨⟨(R Z481 u12 12),Z4146,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1544,(R (R Z2461 u44 44) u64 64),Z3475⟩,⟨Z709,(R Z1815 u100 100),Z2764,Z3718⟩,⟨(R u27 (R u20 Z945 20) 27),(R u36 Z2028 36),Z2902,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3916,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1061 85),(R u57 Z2076 57),(R u121 Z2940 121)⟩,⟨⟨Z293,Z4090,Z293,Z293⟩,(R u121 Z1268 121),Z2347,Z3292⟩,⟨⟨(R u27 Z528 27),(R Z4166 u60 60),(R u27 Z528 27),(R u27 Z528 27)⟩,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2568,Z3570⟩,⟨(R (R u79 Z776 79) u111 111),(R u101 Z1898 101),Z2803,Z3774⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3960,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1106 85),(R (R Z2143 u44 44) u58 58),Z3105⟩,⟨⟨Z392,Z4118,Z392,Z392⟩,(R u92 Z1328 92),Z2372,Z3319⟩,⟨(R (R u76 Z613 76) u108 108),(R u36 Z1727 36),Z2626,Z3619⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1939 101),Z2840,Z3816⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4007,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1158 85),Z2211,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4134,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1481 85),Z2399,Z3395⟩,⟨Z684,(R u36 Z1774 36),(R (R Z2697 u84 84) u100 100),Z3666⟩,⟨Z926,(R u101 Z1996 101),(R Z2883 u64 64),Z3839⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z4043,(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,(R u32 (R u20 Z1199 20) 32),(R u101 Z2322 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u76 Z489 76),Z4150,(R u76 Z489 76),(R u76 Z489 76)⟩,(R Z1548 u96 96),(R (R Z2484 u108 108) u111 111),Z3508⟩,⟨Z718,(R u36 Z1831 36),Z2768,Z3724⟩,⟨Z981,Z2035,Z2908,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3944,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1066 85),(R u121 Z2100 121),(R u121 Z2944 121)⟩,⟨⟨(R u79 Z331 79),Z4095,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1288,Z2356,Z3298⟩,⟨(R u76 Z542 76),(R u37 (R u1 Z1666 1) 37),Z2586,Z3577⟩,⟨(R u32 Z797 32),(R u37 Z1907 37),Z2812,Z3780⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3991,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1110 85),(R (R Z2164 u108 108) u122 122),(R u57 Z3117 57)⟩,⟨⟨Z402,Z4122,Z402,Z402⟩,(R u27 Z1358 27),Z2376,Z3325⟩,⟨(R u79 Z645 79),Z1737,Z2639,Z3641⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1959 37),Z2851,Z3823⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4011 u60 60),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1168 85),(R Z2220 u108 108),Z3198⟩,⟨⟨Z465,(R Z4138 u60 60),Z465,Z465⟩,(R u85 Z1488 85),Z2437,Z3427⟩,⟨(R Z696 u30 30),Z1785,(R u37 (R u21 Z2716 21) 37),Z3696⟩,⟨(R Z930 u84 84),Z2011,Z2887,Z3866⟩⟩,⟨⟨⟨Z247,(R Z4047 u60 60),Z247,Z247⟩,Z1218,Z2332,Z3239⟩,⟨⟨(R u76 Z496 76),Z4154,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u32 Z1557 32),Z2488,Z3514⟩,⟨Z723,(R (R (R u36 Z1842 36) u44 44) u52 52),Z2777,Z3753⟩,⟨(R u20 Z992 20),Z2051,(R u57 Z2923 57),Z3896⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3951,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1076,Z2112,(R u121 Z3028 121)⟩,⟨⟨(R u79 Z344 79),Z4099,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2362,Z3307⟩,⟨(R u79 Z551 79),(R u101 (R u65 Z1692 65) 101),(R Z2592 u122 122),Z3591⟩,⟨(R u79 Z807 79),(R u37 Z1915 37),Z2823,Z3786⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3997,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1129,(R (R Z2169 u108 108) u122 122),(R u121 Z3138 121)⟩,⟨⟨Z406,Z4126,Z406,Z406⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2380,Z3333⟩,⟨(R u79 Z656 79),Z1758,Z2644,Z3653⟩,⟨Z883,(R u37 Z1970 37),Z2858,Z3827⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4015,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1180,(R u37 Z2278 37),(R Z3206 u122 122)⟩,⟨⟨Z477,Z4142,Z477,Z477⟩,Z1532,(R (R Z2456 u44 44) u64 64),Z3452⟩,⟨Z704,Z1810,(R u101 (R u85 Z2742 85) 101),Z3712⟩,⟨Z936,(R u36 Z2022 36),Z2893,Z3875⟩⟩,⟨⟨⟨Z284,Z4082,Z284,Z284⟩,(R (R Z1233 u84 84) u96 96),Z2339,Z3252⟩,⟨⟨(R u76 Z500 76),Z4158,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u27 Z1566 27),Z2537,Z3524⟩,⟨(R u79 Z762 79),(R u37 Z1879 37),Z2792,Z3760⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R Z2058 u100 100),(R u57 Z2927 57),Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3911,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1046 21),(R u57 Z2067 57),(R u121 Z2937 121)⟩,⟨⟨Z289,Z4087,Z289,Z289⟩,(R u57 Z1245 57),Z2344,(R Z3262 u111 111)⟩,⟨⟨Z505,Z4163,Z505,Z505⟩,(R u32 (R (R Z1627 u28 28) u30 30) 32),(R (R Z2563 u52 52) u58 58),Z3566⟩,⟨(R (R u79 Z773 79) u111 111),(R u101 Z1894 101),Z2797,Z3767⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3957,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1103 85),(R (R Z2140 u44 44) u58 58),(R u92 Z3087 92)⟩,⟨⟨Z378,Z4115,Z378,Z378⟩,(R u92 Z1316 92),Z2369,(R Z3316 u96 96)⟩,⟨(R u92 (R u76 Z603 76) 92),(R u36 Z1723 36),(R (R Z2618 u52 52) u59 59),Z3616⟩,⟨(R u76 Z816 76),(R u101 Z1936 101),Z2837,Z3810⟩⟩,⟨⟨⟨Z88,Z4002,Z88,Z88⟩,(R u21 Z1144 21),(R (R Z2194 u44 44) u59 59),Z3158⟩,⟨⟨(R u65 Z437 65),Z4131,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1467 21),Z2388,Z3341⟩,⟨Z672,(R u36 Z1770 36),Z2678,Z3661⟩,⟨(R u20 Z899 20),(R u101 Z1985 101),(R (R Z2880 u52 52) u64 64),Z3832⟩⟩,⟨⟨⟨Z141,Z4040,Z141,Z141⟩,(R u32 (R u20 Z1193 20) 32),(R u101 Z2310 101),Z3225⟩,⟨⟨(R Z482 u12 12),Z4147,(R Z482 u12 12),(R Z482 u12 12)⟩,Z1545,Z2481,Z3488⟩,⟨Z713,(R u36 Z1819 36),Z2765,Z3719⟩,⟨(R u20 Z946 20),(R u36 Z2029 36),Z2903,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3917,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1062 85),(R u57 Z2080 57),(R u121 Z2941 121)⟩,⟨⟨(R Z296 u69 69),Z4091,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1271 121),Z2348,Z3293⟩,⟨⟨(R u27 Z532 27),Z4167,(R u27 Z532 27),(R u27 Z532 27)⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2570,Z3572⟩,⟨Z777,(R u101 (R Z1904 u69 69) 101),Z2804,Z3775⟩⟩,⟨⟨⟨Z61,Z3983,Z61,Z61⟩,(R u85 Z1107 85),Z2148,(R u57 Z3106 57)⟩,⟨⟨Z395,Z4119,Z395,Z395⟩,(R Z1339 u122 122),Z2373,Z3321⟩,⟨Z618,(R u36 Z1728 36),Z2627,Z3620⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1940 101),Z2841,Z3817⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4008,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1159 85),(R (R Z2217 u108 108) u111 111),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u65 Z450 65),Z4135,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1482 85),(R Z2404 u15 15),Z3408⟩,⟨Z686,(R u36 Z1775 36),(R (R Z2698 u84 84) u100 100),Z3668⟩,⟨Z927,(R u101 Z1997 101),(R (R Z2884 u52 52) u64 64),Z3841⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4044,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u32 (R u20 Z1200 20) 32),(R Z2325 u111 111),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z491,(R Z4151 u60 60),Z491,Z491⟩,(R Z1550 u96 96),(R Z2485 u111 111),Z3509⟩,⟨Z719,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2770,Z3746⟩,⟨(R (R Z983 u84 84) u91 91),Z2045,Z2909,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3947,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1068 85),(R u121 Z2102 121),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u79 Z334 79),Z4096,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1296,Z2358,Z3301⟩,⟨(R u79 (R u76 Z543 76) 79),(R u37 (R u1 Z1672 1) 37),(R Z2588 u122 122),Z3578⟩,⟨(R (R Z799 u12 12) u15 15),(R u37 Z1908 37),Z2813,Z3782⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3992,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1111 85),(R (R Z2166 u108 108) u122 122),(R u57 Z3118 57)⟩,⟨⟨Z403,Z4123,Z403,Z403⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2377,Z3327⟩,⟨(R u79 Z647 79),Z1755,Z2641,Z3644⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1960 37),Z2852,Z3824⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4012 u60 60),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1169 85),(R (R Z2221 u108 108) u111 111),Z3199⟩,⟨⟨Z466,Z4139,Z466,Z466⟩,(R u85 Z1490 85),Z2439,Z3430⟩,⟨(R Z697 u30 30),Z1791,(R u37 (R u21 Z2719 21) 37),Z3707⟩,⟨(R Z931 u84 84),(R u36 Z2016 36),Z2888,Z3868⟩⟩,⟨⟨⟨Z264,Z4048,Z264,Z264⟩,Z1224,Z2333,Z3241⟩,⟨⟨(R u76 Z497 76),Z4155,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u32 (R u27 Z1558 27) 32),(R u57 Z2490 57),Z3515⟩,⟨(R u79 Z753 79),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2778,Z3756⟩,⟨(R u20 Z995 20),Z2052,(R u57 Z2924 57),Z3899⟩⟩⟩,⟨⟨⟨⟨Z35,Z3952,Z35,Z35⟩,(R u21 Z1077 21),Z2117,(R u121 Z3036 121)⟩,⟨⟨(R u79 Z346 79),Z4100,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R Z1312 u28 28) u58 58),Z2365,(R Z3312 u96 96)⟩,⟨(R u79 Z556 79),(R u101 (R u65 Z1698 65) 101),(R Z2593 u122 122),Z3596⟩,⟨(R u79 (R u76 Z808 76) 79),(R u101 Z1932 101),Z2824,Z3787⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3998,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1130 21),Z2170,(R u121 Z3143 121)⟩,⟨⟨(R u1 Z408 1),Z4127,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R u27 Z1367 27) u59 59),Z2381,Z3335⟩,⟨(R u79 Z657 79),(R Z1759 u100 100),Z2645,Z3654⟩,⟨(R u20 Z894 20),(R u37 Z1971 37),Z2859,Z3828⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4016,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,(R u37 Z2285 37),(R Z3207 u122 122)⟩,⟨⟨Z478,Z4143,Z478,Z478⟩,Z1533,(R (R Z2458 u44 44) u64 64),Z3454⟩,⟨Z705,Z1811,(R u101 (R u85 Z2745 85) 101),Z3713⟩,⟨(R u27 (R u20 Z941 20) 27),(R u36 Z2023 36),Z2896,Z3876⟩⟩,⟨⟨⟨Z285,Z4083,Z285,Z285⟩,(R (R Z1234 u84 84) u96 96),Z2340,(R Z3258 u111 111)⟩,⟨⟨(R u76 Z501 76),Z4159,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u27 Z1571 27),Z2541,Z3525⟩,⟨(R u79 Z764 79),(R u37 (R Z1888 u5 5) 37),Z2793,Z3761⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R Z2060 u100 100),(R u57 Z2928 57),Z3907⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
