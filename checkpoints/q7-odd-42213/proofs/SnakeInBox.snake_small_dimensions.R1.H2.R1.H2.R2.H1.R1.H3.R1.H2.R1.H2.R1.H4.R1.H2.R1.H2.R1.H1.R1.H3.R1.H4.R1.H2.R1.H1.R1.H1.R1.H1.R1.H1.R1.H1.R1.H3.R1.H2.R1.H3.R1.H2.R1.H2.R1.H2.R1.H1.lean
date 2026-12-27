import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2678449 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126458870415456) (lf 57349) (lf 57349)) (lf 88859811120685952352403462) (lf 5436465223) (lf 16712114357)) (node (lf 2751602697) (lf 1062946280693858444) (lf 122610110881991) (lf 3326241)) (node (lf 12147957909) (lf 134152566751380) (lf 53332488618016) (lf 3342703)) (node (lf 14765211788) (lf 1728707) (lf 1117024664621465768) (lf 15435874339))) (node (node (node (lf 1597587) (lf 16643981419) (lf 1597587) (lf 1597587)) (lf 216195324652584968) (lf 16040845519) (lf 1153058410315186392)) (node (lf 13758734477) (lf 16040452263) (lf 136354476007576) (lf 3178801)) (node (lf 100615582834835) (lf 135801968320663) (lf 1876069) (lf 16107307024)) (node (lf 158336117121048) (lf 6912925767) (lf 1080994218402152652) (lf 11275165736))) (node (node (lf 13221601413) (lf 1044931881915957384) (lf 123709085556881) (lf 17249018081)) (node (lf 792713258540826760) (lf 11879686289) (lf 6510321755) (lf 3277119)) (node (lf 7896026205551489900690) (lf 12550824091) (lf 61029808365639) (lf 16107372568)) (node (lf 55528088969221) (lf 5369282568) (lf 141303419363505) (lf 117659958689846))) (node (node (lf 11208351879) (lf 1925295) (lf 14698569875) (lf 3211543)) (node (lf 12013756563) (lf 12148170899) (lf 123710025195735) (lf 3293535)) (node (lf 118757524684948) (lf 105015642808479) (lf 9076843046387410583718) (lf 11274616867)) (node (lf 6641602578041397330052) (lf 1053962173398220994) (lf 2056437) (lf 876611)))) (node (node (node (node (lf 286727) (lf 136354475212896) (lf 286727) (lf 286727)) (lf 127005875314855) (lf 7449731143) (lf 16712130775)) (node (lf 92919001325703) (lf 7449485359) (lf 8191327264458147414166) (lf 3309861)) (node (lf 1237015) (lf 1499191) (lf 141302345474257) (lf 83572547584016)) (node (lf 105014032031887) (lf 6778626117) (lf 876643) (lf 1925283))) (node (node (lf 2483101701) (lf 97318121824421) (lf 1712209) (lf 7315628093)) (node (lf 113810124972175) (lf 8781505959783715618958) (lf 6376087635) (lf 3326257)) (node (lf 118208171548823) (lf 1107986125593821334) (lf 59930162274341) (lf 10939990040)) (node (lf 319523) (lf 56630687883271) (lf 7449927759) (lf 100067638165556))) (node (node (lf 1105927) (lf 483373) (lf 1008921229322190992) (lf 3187075)) (node (lf 1204243) (lf 16174686377) (lf 6510321741) (lf 3260743)) (node (lf 18143619768341) (lf 4094074925) (lf 60480052543558) (lf 11275583528)) (node (lf 88255274378863047984037892) (lf 876623) (lf 141303419314353) (lf 12214689846))) (node (node (lf 13356032135) (lf 3288703013) (lf 6241689621) (lf 3326231)) (node (lf 29138736029715) (lf 6863008549520194945170) (lf 123710025097375) (lf 3228003)) (node (lf 155037179535378) (lf 17181425840) (lf 136904835916005) (lf 12214255651)) (node (lf 30239724216359) (lf 7315529805) (lf 2056439) (lf 1966147)))) (node (node (node (node (lf 1106053) (lf 16107995236) (lf 1106053) (lf 1106053)) (lf 127005875298439) (lf 4058707078566841466894) (lf 16577650871)) (node (lf 92919001391241) (lf 4228243471) (lf 9076798001593970114710) (lf 3227943)) (node (lf 47830433718279) (lf 34638307581975) (lf 1153045214564942040) (lf 98965710602256)) (node (lf 122608365592719) (lf 6778626117) (lf 2056427) (lf 98967321215016))) (node (node (lf 4630683653) (lf 97318121808009) (lf 5436448785) (lf 7248511036)) (node (lf 927837191354310790) (lf 1369121227842879504) (lf 14832853147) (lf 3195197)) (node (lf 100615985488019) (lf 4228358203) (lf 59380406452260) (lf 10201096216)) (node (lf 1368227) (lf 127007486173319) (lf 132507192058031) (lf 123157382692916))) (node (node (lf 2617434119) (lf 876603) (lf 712787) (lf 3260675)) (node (lf 1812127763) (lf 3691421747) (lf 123160135155916) (lf 3244363)) (node (lf 17593863946260) (lf 4228309039) (lf 128108608413863) (lf 14362591318)) (node (lf 125905692598437) (lf 1679555) (lf 9445818464107209818288) (lf 14362001475))) (node (node (lf 22541666164743) (lf 7315234853) (lf 6174572564) (lf 3277083)) (node (lf 1677893637) (lf 29140480991253) (lf 1843297) (lf 3195245)) (node (lf 14698143899) (lf 2097328) (lf 136904835915945) (lf 1335363)) (node (lf 56628540153895) (lf 14027432133) (lf 2056419) (lf 123159664394326)))) (node (node (node (node (lf 1204359) (lf 16108011622) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 14027448463) (lf 9445854497302812360920)) (node (lf 9731940485) (lf 12819243183) (lf 136904298930329) (lf 3195179)) (node (lf 10256632912558071889926) (lf 34088551759894) (lf 6913040483) (lf 123154966773776)) (node (lf 999903581552459918) (lf 125357547602052) (lf 13429720636300764741676) (lf 117659019165736))) (node (node (lf 11074084997) (lf 792726454291169416) (lf 132506252353743) (lf 770110)) (node (lf 97316511015053) (lf 16174686383) (lf 16846119067) (lf 3326269)) (node (lf 118208171532423) (lf 279256166205636634) (lf 9003056068993060733092) (lf 125354526933016)) (node (lf 29140078370853) (lf 4765294601) (lf 141303419363565) (lf 15772057652))) (node (node (lf 10134560903) (lf 1532077) (lf 5839151123) (lf 3350935)) (node (lf 10403094675) (lf 3691405331) (lf 6510338127) (lf 3178833)) (node (lf 119307280507017) (lf 12819292335) (lf 131407143297191) (lf 1294443)) (node (lf 99517413499013) (lf 1794255) (lf 811059) (lf 15301640259))) (node (node (lf 1677795333) (lf 15906250925) (lf 51682885648406) (lf 3211553)) (node (lf 10268876947) (lf 29140413874196) (lf 53332555735073) (lf 3211631)) (node (lf 981886983952621714) (lf 680003) (lf 136905372803241) (lf 15033172003)) (node (lf 56628003266567) (lf 13758931085) (lf 1859763) (lf 15772336214))))) (node (node (node (node (node (lf 155653) (lf 15033262176) (lf 155653) (lf 155653)) (lf 100617059377319) (lf 6376005711) (lf 16443547829)) (node (lf 2751668233) (lf 1433647) (lf 119311441649815) (lf 3178789)) (node (lf 99516071190661) (lf 1098977826827436180) (lf 141302345490649) (lf 3252619)) (node (lf 120956615032972) (lf 1859779) (lf 1925227) (lf 15436374118))) (node (node (node (lf 873787397950718084) (lf 16644923512) (lf 873787397950718084) (lf 873787397950718084)) (lf 22542538801160) (lf 14966972559) (lf 1153058410180968664)) (node (lf 918828891648401540) (lf 12819226767) (lf 1794139) (lf 3211569)) (node (lf 118207768879251) (lf 855784546461073558) (lf 59930162520133) (lf 136349106503696)) (node (lf 158336117121040) (lf 5839052807) (lf 1080994218401956012) (lf 15771959336))) (node (node (lf 11074183301) (lf 1044931881915941000) (lf 132505178579089) (lf 17248952545)) (node (lf 936845489248256140) (lf 16174686381) (lf 761947) (lf 3326271)) (node (lf 7896026202252887867526) (lf 16845856923) (lf 61029808365607) (lf 136349643374616)) (node (lf 55528894341157) (lf 5369266184) (lf 132507191877809) (lf 123157516910646))) (node (node (lf 13355835527) (lf 1532067) (lf 981902380672499858) (lf 3227927)) (node (lf 14161240211) (lf 12550856883) (lf 123710025195679) (lf 3318163)) (node (lf 118757524684936) (lf 860289795624386718) (lf 9076870068535266164902) (lf 11275624488)) (node (lf 8412490009117514285188) (lf 1679437) (lf 2007267) (lf 1925187)))) (node (node (node (node (lf 548871) (lf 126459138850916) (lf 548871) (lf 548871)) (lf 127004935774343) (lf 7449862223) (lf 16712130743)) (node (lf 84122371432581) (lf 4228243495) (lf 9076798002144061571222) (lf 3326245)) (node (lf 30238247673875) (lf 34638307680295) (lf 141302345441489) (lf 10604380176)) (node (lf 122606218076303) (lf 827461) (lf 1941739) (lf 1966115))) (node (node (lf 4630585349) (lf 97318121824393) (lf 6510223439) (lf 884828)) (node (lf 96217938911367) (lf 1450033) (lf 423388948615282714) (lf 3277107)) (node (lf 100615582834823) (lf 1107989974220062870) (lf 59380406698052) (lf 92369177608216)) (node (lf 417827) (lf 98531217821735768159698950) (lf 7449927727) (lf 12080144436))) (node (node (lf 1543577607) (lf 876589) (lf 1080987069898670224) (lf 3195139)) (node (lf 1543675923) (lf 16174686353) (lf 761933) (lf 3293511)) (node (lf 13745439023113) (lf 1423171021246464044) (lf 60480052543526) (lf 12080889908)) (node (lf 88255274414894044026257412) (lf 876635) (lf 9445818464107210014928) (lf 15772074038))) (node (node (lf 7305658333200028598407) (lf 4094042157) (lf 6174687300) (lf 3162395)) (node (lf 1677893651) (lf 1482805) (lf 122610245099679) (lf 3309923)) (node (lf 155037179789339) (lf 2097342) (lf 128108608659625) (lf 12215148598)) (node (lf 25841275035655) (lf 6241755205) (lf 2023651) (lf 1966275)))) (node (node (node (node (lf 1204357) (lf 136354743648356) (lf 1204357) (lf 1204357)) (lf 6715398561535624495238) (lf 14027448519) (lf 2039929)) (node (lf 684626317392527492) (lf 7449600047) (lf 136904298930391) (lf 3309863)) (node (lf 47832447000599) (lf 34088551858214) (lf 1153045214564942032) (lf 100065222246416)) (node (lf 855771350710796430) (lf 6778560517) (lf 1941613) (lf 100066832859176))) (node (node (lf 4630814725) (lf 128104984289445) (lf 53331750395921) (lf 7449862207)) (node (lf 1187857) (lf 11879702697) (lf 14967070931) (lf 3244349)) (node (lf 118208171532435) (lf 4094124083) (lf 9003074085041039229124) (lf 13087473688)) (node (lf 1466531) (lf 127008023044231) (lf 131407143362735) (lf 125356405981236))) (node (node (lf 4764917767) (lf 10994736881380318609442) (lf 745555) (lf 3293443)) (node (lf 3422740499) (lf 3959857203) (lf 1826911) (lf 3260747)) (node (lf 13745371906056) (lf 1432179320012849198) (lf 131407143526599) (lf 15033679968)) (node (lf 99517145063557) (lf 1794253) (lf 9445818464106941382832) (lf 14362894422))) (node (node (lf 1677795335) (lf 7315365933) (lf 1761367) (lf 3293467)) (node (lf 3556974613) (lf 33538661720085) (lf 53332690051153) (lf 3309933)) (node (lf 12550627475) (lf 1597507) (lf 136905372803301) (lf 1597603)) (node (lf 56627600613383) (lf 14832771277) (lf 2056403) (lf 125358687682646)))) (node (node (node (node (lf 1335431) (lf 136354877866086) (lf 1335431) (lf 1335431)) (lf 22542605918217) (lf 14966972615) (lf 1153058410315284712)) (node (lf 11611021453) (lf 16040468655) (lf 136354476007638) (lf 3244331)) (node (lf 10256777027746147745798) (lf 105015642841255) (lf 106993846205060452603936802) (lf 125353990062096)) (node (lf 999903581552427150) (lf 1630279) (lf 132507057823949) (lf 123156577386536))) (node (node (lf 13221568645) (lf 1044931881915957412) (lf 123709085573265) (lf 7382745150)) (node (lf 114908697059469) (lf 132503030849681) (lf 9224371956933029675162) (lf 3162431)) (node (lf 118209782210711) (lf 12819325107) (lf 9003074083391570215076) (lf 126454038577176)) (node (lf 55528357437477) (lf 5436383241) (lf 132507192107217) (lf 16107601972))) (node (node (lf 11208302727) (lf 1925293) (lf 6107586579) (lf 3178773)) (node (lf 14161191059) (lf 92484965266054652776169490) (lf 6376087639) (lf 3211601)) (node (lf 119307280490633) (lf 12819292319) (lf 9076870068535266394310) (lf 1925278)) (node (lf 125906229502117) (lf 1925327) (lf 679987) (lf 15302418532))) (node (node (lf 2751537157) (lf 11611185293) (lf 47834259308566) (lf 3244321)) (node (lf 99516071190675) (lf 32988905898004) (lf 53332622934096) (lf 3244399)) (node (lf 14832328853) (lf 811075) (lf 1117024664621465828) (lf 15033720928)) (node (lf 56628540137479) (lf 15906611405) (lf 1728691) (lf 16107880534))))) (node (node (node (node (node (lf 548869) (lf 15772418144) (lf 548869) (lf 548869)) (lf 127005338443943) (lf 7449747535) (lf 136355885383860)) (node (lf 84122371432583) (lf 3288719399) (lf 122609976533143) (lf 3227941)) (node (lf 12147925125) (lf 1098977826827436180) (lf 123709890961617) (lf 3187075)) (node (lf 14765162636) (lf 1613893) (lf 893035) (lf 1925155))) (node (node (node (lf 1089541) (lf 16644964472) (lf 1089541) (lf 1089541)) (lf 26391030841352) (lf 16040714383) (lf 16846119099)) (node (lf 87420906365063) (lf 16040583343) (lf 6376104027) (lf 3260721)) (node (lf 87421443301511) (lf 1107989974220161190) (lf 59930162520101) (lf 10604445720)) (node (lf 1335331) (lf 6912794631) (lf 1067481769849749676) (lf 16107503656))) (node (node (lf 13221666949) (lf 385069) (lf 132506252353681) (lf 141303889133792)) (node (lf 936845489248256136) (lf 132503030833297) (lf 6510321741) (lf 3350935)) (node (lf 7896026205551489900678) (lf 1126004372998078618) (lf 56631493189671) (lf 1294371)) (node (lf 55528894275589) (lf 647245) (lf 132507057856721) (lf 125356540198966))) (node (node (lf 11208417415) (lf 1925307) (lf 6241804357) (lf 3277079)) (node (lf 7748434236364146507923) (lf 12282388627) (lf 123710025162959) (lf 3342687)) (node (lf 118757524668552) (lf 17248542897) (lf 9076870067985174806694) (lf 12080021539)) (node (lf 8412526040113556504708) (lf 5436448837) (lf 2007251) (lf 1597547)))) (node (node (node (node (lf 286739) (lf 15301697636) (lf 286739) (lf 286739)) (lf 127005875364007) (lf 6375989263) (lf 16577781975)) (node (lf 92918464454789) (lf 3154436111) (lf 9076770979996205891734) (lf 3162407)) (node (lf 47830433718291) (lf 34638307680279) (lf 9445746397716005191888) (lf 10939924496)) (node (lf 122608365592731) (lf 565253) (lf 1958123) (lf 1966243))) (node (node (lf 1409392645) (lf 128104984289447) (lf 53331750412305) (lf 884796)) (node (lf 927828394321764486) (lf 26941189333009) (lf 14967087323) (lf 3309875)) (node (lf 118207768879239) (lf 9076653868811560468630) (lf 59380406698020) (lf 98966247473176)) (node (lf 811043) (lf 127008023109831) (lf 13503516619794991923246) (lf 13087703092))) (node (node (lf 2617319431) (lf 483375) (lf 1080987069898653840) (lf 3227907)) (node (lf 3422724115) (lf 8855234388183685070992) (lf 15101305051) (lf 3162443)) (node (lf 18143619768329) (lf 1564735) (lf 56631426072614) (lf 12215107638)) (node (lf 99517413531813) (lf 12175328519692063703106) (lf 9445818464107210014896) (lf 16107618358))) (node (node (lf 1122313) (lf 7315267629) (lf 6174687252) (lf 3195163)) (node (lf 3556941843) (lf 33538661834789) (lf 122609976598687) (lf 3342691)) (node (lf 10671579283) (lf 17181425840) (lf 136905372803303) (lf 548899)) (node (lf 56628003282983) (lf 7315497029) (lf 2023635) (lf 16643981379)))) (node (node (node (node (lf 1335429) (lf 15435915366) (lf 1335429) (lf 1335429)) (lf 8486285992611741450374) (lf 14966989007) (lf 141303956283609)) (node (lf 756683911430455428) (lf 4058562945784431820814) (lf 123709622509721) (lf 3326247)) (node (lf 47832446984211) (lf 34088551858198) (lf 1153045214564909264) (lf 13087408144)) (node (lf 999886538786652302) (lf 125907840311429) (lf 7315693645) (lf 11274838056))) (node (node (lf 9463472261) (lf 128104447385737) (lf 6510223377) (lf 901214)) (node (lf 44533509529617) (lf 132503030849705) (lf 14967070875) (lf 3277117)) (node (lf 118209782145171) (lf 4228341811) (lf 9003074085041039229092) (lf 117657945423896)) (node (lf 1859747) (lf 963883583311200390) (lf 1080995317913600174) (lf 126455917625396))) (node (node (lf 4765048839) (lf 1433773) (lf 679955) (lf 3318163)) (node (lf 3025491222364862709779) (lf 3557187603) (lf 6510338139) (lf 3293515)) (node (lf 17593863946248) (lf 12819325111) (lf 131407143526567) (lf 15302115428)) (node (lf 125906229469349) (lf 1925325) (lf 9445818463007429755056) (lf 15033172035))) (node (node (lf 2751537159) (lf 11879686309) (lf 52232641372183) (lf 3326235)) (node (lf 3556941829) (lf 32988906012708) (lf 53332690051105) (lf 3342701)) (node (lf 14698111123) (lf 565315) (lf 132506789388457) (lf 14362001443)) (node (lf 30239724199943) (lf 14832738501) (lf 2056371) (lf 126458199326806)))) (node (node (node (node (lf 1597575) (lf 1966187) (lf 1597575) (lf 1597575)) (lf 26940786663433) (lf 16040714439) (lf 1153058410315284696)) (node (lf 13758505101) (lf 12819226791) (lf 123159866687640) (lf 3309867)) (node (lf 10256777044238822162438) (lf 100617327796375) (lf 15504023779) (lf 9664552976)) (node (lf 53328528744465) (lf 5839118407) (lf 132507057823917) (lf 125355600674856))) (node (node (lf 10000375941) (lf 8560081976655523119240) (lf 132505178595473) (lf 141303956250849)) (node (lf 97316511015049) (lf 11879686313) (lf 1810525) (lf 3211583)) (node (lf 118209782145159) (lf 12819325083) (lf 9003074085041038983332) (lf 10201423896)) (node (lf 29139809902597) (lf 5369282628) (lf 132507192107185) (lf 136351522422836))) (node (node (lf 13355786375) (lf 1433763) (lf 14698602707) (lf 3277077)) (node (lf 10403111059) (lf 12282405043) (lf 6376054863) (lf 3211615)) (node (lf 84122707067016) (lf 12819226783) (lf 9076870068535266394278) (lf 1966238)) (node (lf 125905692565637) (lf 1794243) (lf 6577340466) (lf 15435874371))) (node (node (lf 22541666230281) (lf 15906218149) (lf 51682885550102) (lf 3277089)) (node (lf 12147925139) (lf 99517749035156) (lf 53332622934048) (lf 3285391)) (node (lf 10335977612) (lf 1614019) (lf 1080992019110461608) (lf 15301640227)) (node (lf 88858040197222780681601030) (lf 14832738445) (lf 9224480056518695862450) (lf 136353804124246))))) (node (node (node (node (node (lf 155655) (lf 16107962464) (lf 155655) (lf 155655)) (lf 100616656707719) (lf 6375989319) (lf 16712130791)) (node (lf 92918464454791) (lf 4228259887) (lf 9076798002144061571270) (lf 3260709)) (node (lf 810731505810817156) (lf 134152566636692) (lf 141302345474265) (lf 3219847)) (node (lf 87421577519247) (lf 630853) (lf 909419) (lf 1335403))) (node (node (lf 1409359877) (lf 26391030824968) (lf 8781650092566125265038) (lf 138004414546106)) (node (lf 96217938927759) (lf 16040452239) (lf 6241869907) (lf 3309873)) (node (lf 100615985504407) (lf 1107989974220161174) (lf 55531981545509) (lf 10200834072)) (node (lf 303139) (lf 56630687948871) (lf 1957999) (lf 136350717116456))) (node (node (lf 13221798021) (lf 368675) (lf 1080987069898670284) (lf 3162371)) (node (lf 936845489248239752) (lf 11879653521) (lf 794717) (lf 3227975)) (node (lf 1253401) (lf 4094124085) (lf 61029808136231) (lf 1335454)) (node (lf 88253503491431971867082756) (lf 745549) (lf 141303419347121) (lf 126456051843126))) (node (node (lf 13355901063) (lf 1053944579064430754) (lf 5570600981) (lf 3293463)) (node (lf 1220629) (lf 12550824083) (lf 123710025162911) (lf 3162467)) (node (lf 155035032051730) (lf 1556656) (lf 132506789404901) (lf 12080930868)) (node (lf 1368103) (lf 6241787981) (lf 2007219) (lf 1925315)))) (node (node (node (node (lf 9518817198302440767492) (lf 15772450916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338427527) (lf 7449731087) (lf 16577781943)) (node (lf 92919001325701) (lf 7449468967) (lf 9076798002144061472918) (lf 3211559)) (node (lf 30238247673863) (lf 30239992635415) (lf 1013431976714764496) (lf 92368640737296)) (node (lf 105014031999119) (lf 6778560517) (lf 1925347) (lf 16644333688))) (node (node (lf 2483200005) (lf 128104447402121) (lf 6510223437) (lf 753724)) (node (lf 927837190414786694) (lf 26941055115281) (lf 14832853203) (lf 3178813)) (node (lf 118209782161559) (lf 1531963) (lf 55531914428452) (lf 100065759117336)) (node (lf 1351843) (lf 118211393151111) (lf 132507192058063) (lf 117659824472116))) (node (node (lf 4764803079) (lf 876591) (lf 1728595) (lf 3252619)) (node (lf 5570207763) (lf 1466419) (lf 15101305037) (lf 3195211)) (node (lf 18143619751945) (lf 4228341815) (lf 60480052314150) (lf 1597598)) (node (lf 95119098552453) (lf 1695949) (lf 8892402629997261095088) (lf 136351656640566))) (node (node (lf 22541129293831) (lf 4094009381) (lf 5503483924) (lf 3244315)) (node (lf 29138736029701) (lf 33538661834773) (lf 1008928926708973774) (lf 3178861)) (node (lf 12550660251) (lf 17181425840) (lf 132506789404841) (lf 1597475)) (node (lf 30239321546759) (lf 7315628109) (lf 2023603) (lf 16644595832)))) (node (node (node (node (lf 1597573) (lf 15772467302) (lf 1597573) (lf 1597573)) (lf 8486322024707295297670) (lf 16040730831) (lf 141303956185305)) (node (lf 756688309476966532) (lf 11879702695) (lf 136903762043033) (lf 3162411)) (node (lf 47832446984199) (lf 30239925518358) (lf 1153045214430691536) (lf 117657408552976)) (node (lf 999903581552459926) (lf 112163408068740) (lf 7315693613) (lf 13087604776))) (node (node (lf 10000343173) (lf 128104984289417) (lf 12396644407632502292496) (lf 901182)) (node (lf 2951623176328392572936) (lf 11879702673) (lf 14698569883) (lf 3309885)) (node (lf 100615985488007) (lf 4228341787) (lf 8707908163813707907236) (lf 123155503644696)) (node (lf 1351717) (lf 1035941177349128326) (lf 1076488969238724782) (lf 12080472116))) (node (node (lf 9597689991) (lf 1417379) (lf 6107619411) (lf 3326211)) (node (lf 10134659219) (lf 3959873587) (lf 6510338135) (lf 3342667)) (node (lf 17593863929864) (lf 12819325087) (lf 127008828350631) (lf 15436333158)) (node (lf 125905424130181) (lf 1695939) (lf 811091) (lf 15033983072))) (node (node (lf 22541666164741) (lf 11879686285) (lf 51682885648454) (lf 3178785)) (node (lf 10182836929063844724740) (lf 32988906012692) (lf 53332689952801) (lf 3162479)) (node (lf 102815008776339) (lf 581699) (lf 136904835899561) (lf 14362632278)) (node (lf 56628540203047) (lf 15906480325) (lf 1859795) (lf 14362173526)))) (node (node (node (node (lf 1335443) (lf 1966315) (lf 1335443) (lf 1335443)) (lf 26391030841380) (lf 13893165199) (lf 1121531563521933528)) (node (lf 11610988677) (lf 11745419407) (lf 136354006220952) (lf 3326251)) (node (lf 87421443301523) (lf 105015642742935) (lf 8634112179769926238370) (lf 15771762704)) (node (lf 158331889188880) (lf 6912860231) (lf 132507057627309) (lf 126455112319016))) (node (node (lf 11074117765) (lf 1044928033423917192) (lf 132506252353741) (lf 17249018097)) (node (lf 114908697059465) (lf 132503030833321) (lf 6510321755) (lf 3244351)) (node (lf 7895918115861830975622) (lf 16845889723) (lf 1892455) (lf 15771828248)) (node (lf 55528894308389) (lf 4698177544) (lf 141303419363561) (lf 13087719478))) (node (node (lf 10134610055) (lf 1532079) (lf 14430134419) (lf 3326229)) (node (lf 12013723795) (lf 12550840499) (lf 12913153249393756520526) (lf 3244383)) (node (lf 972861642219094152) (lf 105015911309471) (lf 8781695141208057757862) (lf 16644292728)) (node (lf 125906229436549) (lf 1925339) (lf 2023669) (lf 15436636262))) (node (node (lf 1677860873) (lf 15906218125) (lf 119311441748167) (lf 3293473)) (node (lf 10268876933) (lf 134152566751396) (lf 53332622835744) (lf 3309935)) (node (lf 14765211796) (lf 1630403) (lf 1117020816129425576) (lf 15302156388)) (node (lf 88859811084653856798556166) (lf 1695823) (lf 16712114405) (lf 125359358771296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcaa413c3a108ed 0x542191c3230bde 0x179c183432b81e6 0x4140ec82fd85fa) (w 0x20a616e8326860f 0x414415c1d305f9 0x20be2288478905b 0xb44418c0f305ed)) (q (w 0x20d61d0847c9067 0x14de29b85e30a79 0x94c1a881e90625 0x193c341869b0392) (w 0x3c323864d0c92 0x20de11583668a7b 0x20e62f785f90ab9 0x20ee27484e307c1))) (q (q (w 0xc5241ec5db08f1 0x1144236483f85a2 0x3ec08180229083 0x5b407e817c9087) (w 0x47c0928022908b 0x12242f6848e908f 0xd5c1ae82668913 0x212628c8548891f)) (q (w 0x188e31185df0c41 0x14ba425c7070d9d 0x1844193484d8bae 0x214601382f8909f) (w 0x11ba429c4e70915 0x203c133485588a2 0x215e0d781cd03aa 0x462336c7070cd9)))) (q (q (q (w 0x17bc18048598cc2 0x2176080815c90b7 0xbe242fc2bd04cd 0xa34189486185a2) (w 0xb241b8428d8522 0x195632a86668523 0xf3434e86e30da9 0x182430e466784a6)) (q (w 0x2196103832890c7 0xc02433c60b0c39 0x103c31a486985c2 0x21ae0e682fc881f) (w 0x1a7e12986590d3d 0xc8a436c5e50919 0xc9a437c35b040e 0x1764297487185ca))) (q (q (w 0x198e381866290e7 0x99a334c6590cd1 0x1fbc011487584ea 0x183c2b147ef8f1e) (w 0x6c411f48778412 0x139c2444879835e 0x17b42fd832890f7 0x21fe273874890fb)) (q (w 0x8a440c0d90325 0x176c237488381f2 0x1a7634e8252910b 0x106c25683f507c1) (w 0x592443c5150a2e 0x1d3c01148898202 0x4b4091874f8e8e 0x211c3a8488b8252))))) (q (q (q (q (w 0x211e44587770fa6 0x1dac446c6110651 0x220a447c1b10366 0x1b40b2488381fe) (w 0xa7414b83669123 0x220e44181609127 0x168a44ac0ff02c9 0x12d4277489787ee)) (q (w 0x66c0c9841b096b 0x226e31285fc9133 0xbda44ec4d708ed 0x212c37c489f8bb6) (w 0x228e2d688a1879a 0x1932452c0810e11 0x3c34d88a78e06 0x14e413e85a29153))) (q (q (w 0x9f412148ab8a66 0x17f2456c5a304f2 0x229c36848af8c4e 0x189a453c3cd001e) (w 0xb942fe8327067e 0x22ce31f87409163 0xc0a45ac2d105e9 0xe2c23548b785ba)) (q (w 0x227245dc4c71173 0x176418948bd88a2 0x23061688312917f 0x195a461c1bf0a5d) (w 0x171c44b46578cb2 0x14d4121853904f2 0x175c29545c783aa 0xef244bc46b0cb3)))) (q (q (q (w 0xb7418048c58716 0x189417185fc918f 0x120c30f48c988ba 0xd6c39248cb8336) (w 0x233e09d8724919b 0x8c434c0fd10d1 0x4c439248d1905a 0x23560df821e91a7)) (q (w 0x186a46bc2e304cd 0x181c30d48d98c02 0xdaa46ec55111b7 0x238613388df86aa) (w 0xa5c16482c30426 0x18ac2c987410b9a 0x1544034873f0362 0x173626388b30ab2))) (q (q (w 0x172a459c45108ed 0x172c2d285d304f2 0x172e089847c8b4b 0x20c1e045d389ae) (w 0xaf4247836a91c7 0x11c2473c37111cb 0x23943a548e98716 0x18040d883710f72)) (q (w 0x23962a886070c36 0x14d4475c5930c55 0x23be47487c491db 0x23c626380f311d1) (w 0x239e3aa880f11cd 0x1936327864d001d 0x17fc0d888f111cd 0x14ca327c8e511ba)))))) (q (q (q (q (q (w 0x127431148dd8bfe 0x239e2a884f111cb 0xda614e829706d1 0x23ce17c85db08d9) (w 0x23d62e680f3098e 0x120c193835b0ea9 0x186c31185e70bfe 0x23dc1b4821291ef)) (q (w 0x181c47388f5037e 0x193c2a880690362 0x17fc30d48e78b9a 0x239c478879d11eb) (w 0x173432785510c0e 0x23de1c583be91cf 0x65a47cc2590c4d 0x20c47b48fb82de))) (q (q (w 0x18042ff87910f66 0x1544303839b0c36 0x193e47385cd0c9e 0x226a473c4f10939) (w 0x20c1df489b88ba 0x23f61c587b291ef 0x1f1247fc69f0e01 0xfb431549018716)) (q (w 0x83446b83269207 0xf5445849058362 0x11c011839707a6 0xbfa458c8dd0a6a) (w 0xcfc2fe490785ba 0x99c48282e31213 0x8a485c20d0362 0x2436180882d05c2)))) (q (q (q (w 0x11c2487c63f0f75 0x244e487891181e6 0x120c23f85ff1161 0x22c61bf85ff0c3e) (w 0x24561b3834d0c6d 0x18fc48bc38b1021 0x120c23f890a9233 0x14e430f858b04fa)) (q (w 0xe1448c85ff11ba 0x155c2a886071226 0x3cc4304919898e 0x131c47588dc9237) (w 0xe142638912923b 0x136431c4913923a 0x94c1e68351123b 0x23ca48fc6970d9a))) (q (q (w 0x247c32486830392 0x203444982130432 0xe341c583870efa 0x11c4236837508a6) (w 0xd1c1a480690362 0x247e26380f30c5e 0x23ba454c8a904a5 0x243c26380f3123e)) (q (w 0x155c2a889191226 0x241a477c64f0b9a 0x22c4109491383b6 0xf4c2fe862704be) (w 0x8c1cb845f05c2 0xdfc46e8535008e 0x22c62ff80690362 0x22c248cc4c711d5))))) (q (q (q (q (w 0x11c0ea839707aa 0x23bc48c88dd0a6a 0x155c2a8860706fe 0x1a6c12948b18bfe) (w 0x1b4636883cc8d37 0x131c48bc91708e1 0x22c6458864f0c7e 0xa7c14e88cb0eb9)) (q (w 0x234418082dd0426 0x6c41bf861f0902 0x23bc31f860100d2 0x39c32785510c0e) (w 0x10c18048b19162 0x234607982f89197 0x1c3a070c0e105d1 0x11aa387c08300fe))) (q (q (w 0x191c00748ef898a 0x20c11146478c92 0x246616583708c93 0xc0248fc35b06cd) (w 0x20c0ab492181ce 0x249615583669247 0x13c4303849d0c3d 0x44c23d49278aa2)) (q (w 0x24ae07988409253 0x1804487492d898e 0x18fc3fd490f925a 0x6ac468490f921e) (w 0x243c493492f834e 0x17362e688b10c9e 0x193e0d8890d0425 0xd4a458c10f02a9)))) (q (q (q (w 0x1b3c383890d8d7a 0x5c41f0490f879a 0x24c61bf83b4924f 0x1d22499c2d1062d) (w 0x176c18b49358336 0x55a49bc11308f6 0x6fc111493981de 0x24f61a683669277)) (q (w 0x19aa49fc09b0185 0x135c27d466b8e0a 0x250e04f81849283 0x242a4a2c4d708f9) (w 0x17ce2f9859111f2 0x1e6247cc0831275 0x5b4072490b89ae 0x251e07184629277))) (q (q (w 0x5724a4c4630bf9 0x125c30f494b8212 0x253e0b8817e929b 0x220c4a8c109062d) (w 0x1a41bf81b103ce 0x254e16886150b9a 0x220a4aac1291105 0x18fc3e649578c2a)) (q (w 0xdfc4ab495392a6 0x25143a84957824e 0x255c4418109025e 0xe6c0d8861512a6) (w 0x18562e6806906fe 0x22640b6831b1291 0x107c2f9837f032a 0x125c3a883b507b2))))))) (q (q (q (q (q (q (w 0x1a41bf86070c3e 0x173427885570aa2 0x251c2fe431b8c2a 0x65419e80e10c4e) (w 0xf6420f837f1132 0x6c424b87f9076a 0xbac278806906fe 0x106c1da40e18c3e)) (q (w 0x25343a880e10be7 0xed2070c06906fe 0xc6c30f841b092e 0xe6c30388bd01c2) (w 0x155c2a8806906fe 0x22ba070c6150b9a 0x12f431542e985d2 0xd0c1a085fc8637))) (q (q (w 0x66419d89088683 0x47c23182e90682 0x107c45e8751024e 0x187c24b83b507b2) (w 0xdfc1cd86070362 0x17342ab855100d2 0xba6070861505d6 0xcee1bf84850be5)) (q (w 0x4a41da434180d2 0xd0417483db0eb6 0x1734034837f01c2 0xba6036815c81c3) (w 0x212c36e43418212 0xa7c0574343879a 0x155e0b68194890b 0x1d2a2f9c6010c3d)))) (q (q (q (w 0x1a41bf81b112aa 0x154430384970be6 0x1eba30ac0e10b9a 0x1854070839b117a) (w 0x210c449864e81c3 0x18041bf80690362 0x18040d88843118e 0x1a41bf85cd01c2)) (q (w 0xe6c45e87fa81c3 0xf3c20985a5092e 0x17fc24b83b507b6 0xdfc303861b0c42) (w 0x17342ac855100d2 0x107c49340e181c2 0xdfc41d819b032e 0x15461fb8534876b))) (q (q (w 0x12642f945cd8a72 0x1886209850e8c2b 0x193e17c85d90a59 0x218a421c3ad0939) (w 0x18f430d484b8926 0x220e303856d10c7 0x181c2b4851d0ac1 0x212e320884a915f)) (q (w 0x139424348bd8c02 0xb7446589069213 0x117427084869197 0xe2c426846e924f) (w 0x251e1c2853a928b 0x5f40c284cd02f1 0x152a4a4c37104ee 0x78c17f494d8a32))))) (q (q (q (q (w 0xca24a9c25905be 0xbf24aac06700d2 0x10742da4957836e 0x16a42d5866692b3) (w 0x25762eb854c92b7 0x153a4afc51d0ab9 0xae4470496183e2 0x1d2a470c3710586)) (q (w 0x20ee3d687b91076 0xdac1b882c3091d 0x2596273851492c7 0x1452447c12f111d) (w 0x145a4b3c43909ca 0x25ae21f8969899e 0x25b627084cd0a21 0x6c414b812b0429))) (q (q (w 0x15924b7c325064e 0x18e24b8c5a70736 0x4241944973869a 0xdc0b0497583ce) (w 0x17fc30f497782c6 0x25ee303856912f3 0x18f44bec56d0c45 0x260608082fc92ff)) (q (w 0xdac1b882c1091d 0x261610683249307 0xd124c3c95d08f5 0xe417e498982de) (w 0x39c4ab498b806e 0x2636061809492af 0xa7418f80650425 0x26461d0847a931f)))) (q (q (q (w 0x158243ac29910e9 0xec29c499380ba 0x178c2fc82fe932b 0x178c2fc8302932f) (w 0x195e32b800e9333 0x14742b3860d0ac1 0x9e613c853a9337 0xdaa4cec0810785)) (q (w 0x123c3a6499f869a 0x268e093875a9343 0xc0a4d2c2110651 0xc924d3c60303be) (w 0xa7419449a98542 0x26124d5c2dd1052 0x183c41449858c1e 0xc8c14f819a935b))) (q (q (w 0xfc0c249af86c2 0x26ce28c854c9363 0x18406049b58742 0x640a049b780b6) (w 0x123c1b74141828a 0xdbe0328324828b 0x156a447c309111d 0xd6c19149b98a3a)) (q (w 0x26f609381609377 0x78a4dfc2c306e1 0x12124e0c03f04f6 0x6c44c7448580c2) (w 0x27060d789c0931f 0x16da313c5910c4d 0xdfc1db45b78b1a 0x147e1c1851e876f)))))) (q (q (q (q (q (w 0xe5a231c38108c5 0xdf41cc439786fa 0x84e0d882128733 0x85210bc1b1042d) (w 0x16342da42158362 0x16862c585a08b6b 0x78a2d1c58b0b45 0x6bc0f041e3835e)) (q (w 0x7960d781e483c3 0x20a24e1c601120d 0x180445b49c58c16 0x271e30588d8916f) (w 0x256243ac1af10e9 0x40418049598b1a 0x16662c285989393 0x8020fec1a903f9))) (q (q (w 0x6a40ff42018352 0xb6e0d582da83ff 0x71a1d5c3770755 0x161c2d641c7834e) (w 0x146e2c4851a8b5b 0x72a0e4c1a70391 0x4dc43741cb834e 0x221e1be888690df)) (q (w 0x22b2482c60f1209 0x98c4a948ad8b16 0x103e26e840e84c7 0x171a4a9c58712b5) (w 0x9644a445c78c02 0x256e3e589a09293 0x3a29ec1a70a79 0x192c00746538ca6)))) (q (q (q (w 0x3e328800e8c97 0x94a328c69704a5 0x1aac16d42538d32 0xb6e35682da8d2f) (w 0xf3234cc6cd0799 0x1b4c1e646ab8d9e 0x1b3636a83cc8d5b 0x146a1e6c6d70799)) (q (w 0x1bb428d46cf8dd2 0x1b56375851a8da7 0x1aea28dc6e70a35 0x1c1434646bb8e0a) (w 0x1b5e38286f68d1b 0x1a62328c7050ca1 0x1c1428d46998e0a 0x1ac638386b08a37))) (q (q (w 0x192a373c7070de1 0x1c1c129464b8e0e 0x1aae38386aa84a7 0x1a42342c7030d09) (w 0x1c0c36346918e06 0x1b3e38186ce8d8f 0x1a92343c6fd0d0d 0x1bf436446a58dfa)) (q (w 0x3e37e800e8d93 0x19ca356c6fd0d59 0x1b8c33f46738dc6 0x1b2e37186ca8cff) (w 0x194a370c6e30dc1 0x1b8c36646538dc6 0x1b0e36286c28d9b 0x19d2345c6c50d15))))) (q (q (q (q (w 0x1b1434a46758d8a 0x197e362865e8d2b 0x1a0235cc6c50d71 0x1b1435446818d8a) (w 0x1b163f380228d53 0x8a1ebc3d70045 0xdf401143818702 0x1b8e3b7802286fb)) (q (w 0x8a374c7e50045 0xdfc011437386e6 0xe0e1c1802286ff 0x8a1e8c3d10045) (w 0x1e5c01143dd87ba 0x1bb63ed80228dd7 0x8a378c7eb0045 0x1efc01146f78fa6))) (q (q (w 0x1c0e3ef80228dfb 0x8a382c7330045 0x1eb401147078fae 0x8e38a80228e67) (w 0xf82010c02107c1 0x5c1f047158ee6 0x7600e83e0802f 0x1b121f0c7890e29)) (q (w 0x6d428f46c58f12 0x1b8e0d286e28a3f 0xdca374c7870dd1 0x6d41c143738ee2) (w 0x1c5630088ca8707 0x1b52369c1ad0da5 0x6b428d46d5835a 0x1b3e0d686ce8a37)))) (q (q (q (w 0x1bb2375c7630dd5 0x1e3437846ed8efe 0x1bde3bb86f68de3 0x1c0a37ec76b0df9) (w 0x1ca438247038f06 0x1c1e3bd87068e0b 0x8a399c7670e65 0x241419140238e1a)) (q (w 0x171e2bb85c68e1b 0x193a3b7c76b12b5 0x21cc17a464f837e 0xb4c4544773837e) (w 0xbdc0de879785aa 0x843f747ad85f6 0x1efe4118017003a 0x1f4e095812106f9))) (q (q (w 0x15823ebc081044d 0x1f7e10487db8c1e 0xc0a3f2c2d105ed 0x1ed23f3c1d505c2) (w 0xe8c32647eb8742 0x232e23c847d08b2 0x241609581210e65 0x18da4adc1bf05e9)) (q (w 0x10c17f49a18b4e 0x98e13182df1397 0x273617e89c10309 0x273e22a8453114d) (w 0xbf44e8c1b70a5d 0x11c423580e70bae 0x2756269849093a7 0x22a2442c88505ed)))))))) (q (q (q (q (q (q (q (w 0xc024ebc1ed03e6 0x99a131c2df04c6 0x193215bc2c1056e 0x135431c49d98216) (w 0x346068816893b7 0x8760a9821d0631 0x26224eec1f11299 0xb5c45449df85be)) (q (w 0x194c36a85dc93c3 0x6a40d3821e93c7 0x117c09980e493cb 0x3f40b682e113cf) (w 0x208c15b872293d3 0x3c33248238f1e 0x52418a49eb823a 0x27be1f6847093db))) (q (q (w 0x3c4075810f0cad 0x5424f8c15702aa 0x195a4f9c10b01d6 0x27c44fac07700e2) (w 0x42c18a49f193e6 0x7a434f865705ae 0x8940e081bb03de 0xb6418a49f7844e)) (q (w 0x27da4fdc10b13f3 0xc9a4fac9fb13ea 0x27f609d89f786b6 0x17724ffc61105ba) (w 0x39c2374a018a46 0xd9c1ad87509407 0x281e25f846a940b 0x282625f84d509f9)))) (q (q (q (w 0xc52505c201043d 0x78a506c46d0bb6 0x7c42a64a0f84ea 0x284e04182269423) (w 0x285627684eb0f7d 0x69c18b814d0445 0xf0a50bc1a90356 0x278250cc0830716)) (q (w 0xc6418a80f103de 0x30210ec9fb043a 0x27fc3e249e18136 0x119623285dc9437) (w 0xdc24ecc10f13b1 0x131c2804a1d8556 0x28862c2862c943f 0x1944357c6af0695))) (q (q (w 0x2896263862a9447 0x288a513c0eb0c99 0x87610e862f0662 0xdb2514ca1b0ea9) (w 0xb5c2ee4a2b869a 0x4cc09c87ee945b 0xa1c1448636945f 0xde41ba846a9463)) (q (w 0x285c4ff87689467 0xa2431d4a178e8a 0xe2c44b463b850e 0x28de1cd83c0946b) (w 0x28e615886510d41 0xc4a51dc6990db1 0x23da51ec2d7069e 0x14b251fc37706ea))))) (q (q (q (q (w 0x1aa41e64a418b12 0x9ac2c285950562 0x135426c862b1462 0xa1418c4a438c5e) (w 0x177210ec21d050e 0x1f841bd8a390666 0x28c413583790eda 0x18aa3b6c62f1486)) (q (w 0x6743b647e18b0a 0x6a40d38222948b 0x140421a876c948f 0x18c613586308edb) (w 0xe4444b4a498b2e 0x29143b64a4b8b2a 0xcc450b8a388edb 0x18ee31786390c76))) (q (q (w 0x29243b684fd033a 0x14c2a6476d8fc2 0x1dc0788156948b 0x293628c852c9493) (w 0x2912527c40b0a91 0x14642954a4580a2 0x289e51386d094a3 0x291a529c5870c69)) (q (w 0xfbc2954a558106 0x12fc26283cc94af 0x42c087865714b3 0x165c2984a5b82aa) (w 0x13fc202863494bb 0x16145204a5f89b2 0x165c135862c9483 0x298e29285dc94c3)))) (q (q (q (w 0x14c2532c04706f9 0x14642ee4a678c52 0x29ae21a83c294d3 0x22c23b6c4c70ed9) (w 0xbc1114a6d80e2 0x8400e86ec94df 0x16643154a71802e 0x18c2219c2b10866)) (q (w 0x28c4219863184da 0x1a8c4f886f50a02 0x1df43ec89f30c96 0x10ce5248a2914da) (w 0x1aa40a489ef0799 0xac410e84d909aa 0xbac318862b0c76 0x1d5450d8a31033a))) (q (q (w 0x1df43ec84c70866 0x89a10ec76d101a 0x20a2219c1c100ee 0x6dc113463b8c22) (w 0x1db626986388d47 0x55c07386a305f9 0x2862351c21d0106 0x2992351c6a309f2)) (q (w 0x4ec19649ef835e 0xf941f4889693e3 0x161402889ce87cb 0x5541128a3308d6) (w 0xf0c1f2842b112e 0x89c0d3815701e2 0x1a8c10e80830716 0x16b419888fe93e7)))))) (q (q (q (q (q (w 0x10ac02a88a691ff 0xefc229845507ca 0x20c112846b1432 0x225c51985850716) (w 0x162429548978716 0x10f40614a298b0a 0xeb42134a658152 0x13b4054843d0b5e)) (q (w 0x285c219889694db 0x10ce10e86a313e6 0x1662351c3e90c55 0x9cc44bc6cd0de6) (w 0x18bc31586a313e7 0x297c50484c70a02 0x16b250bc7d9101a 0x1b1c3684a738e02))) (q (q (w 0xf0c1e083870756 0x29d627b84d909aa 0x18e427d840511fd 0x7a40f78a750c6a) (w 0x9bc041822503e2 0x20c11384c70c5e 0x286c3ec877d101a 0x8742198a170eaa)) (q (w 0x273c52d846a843b 0x10bc1df805313d6 0x292450c838b0856 0x20c0aa81570196) (w 0x16c4106855c8867 0x5c00e86f691ff 0xd2a50bc7f90042 0x10ca4fac9f5069e)))) (q (q (q (w 0x1fcc3fb87d10eea 0x1adc4fa4433843a 0x135452186cd079a 0x165c2ca862f09b2) (w 0xd4451149f58c56 0x165c4fa8639069e 0xbac263862f0c56 0x1f043fb87d10eea)) (q (w 0x67438b82cb140a 0x87421987f30ff6 0x10ce227846a843b 0x122238bc45308d5) (w 0x27724faca2f142a 0xdb2502c3190c66 0xe6c2444a1b8596 0x2136426846a9447))) (q (q (w 0x28be26c84d50d99 0x290e26c84d50da1 0xefa503c453140d 0xae41334a5b8736) (w 0x10d427f42b98586 0x6cc0d782fe94eb 0x29e61cd849094ef 0xe2c4e94a7b8212)) (q (w 0x12442fb856093a7 0x29fe26389d294fb 0x11b2540c97306cd 0x5c40be4a8381ce) (w 0x156c1508212950b 0x163c28f4a878ac2 0x272e4e583008a3f 0x612544c45f0701))))) (q (q (q (q (w 0x29c0614a8b813a 0x105c2da4a8d8576 0x29ae03f8a6a951f 0x14aa548c68b038d) (w 0xc5a549c3890b2a 0x1a6c32989d903f6 0x10042a44a958d3a 0x9c40e34a97880a)) (q (w 0xe4c0788470838f 0xcee033833a9533 0x188a54dc33f0c4d 0x67453a4a9d8c7e) (w 0x65415180ae94eb 0xd6c1b54a9f832e 0x269630789a49543 0xeda551c12f02c1))) (q (q (w 0x4a44294aa580ba 0x16c4c94853892a 0x2a9e485879a9327 0x1a415085590429) (w 0x2aae07f81849553 0x21f42464aad813e 0x134c27d487d825e 0x122c20d83b6955f)) (q (w 0x2ac6304845f091a 0xbf2559c39f0a91 0x59255ac10303be 0x85255bc16100b2) (w 0x209a55cc29f0c1e 0xc8c0f3895d92ba 0x18e441a834d0212 0x76c29a4abb8742)))) (q (q (q (w 0x15b430d4abd8b3a 0x3fc3754abf8c0e 0x3842ae4ac181f2 0x147429a40e18ab6) (w 0x2b1622888269587 0x2b1e07f808b02b9 0x2b262b4851d11b9 0x1baa4d4c2a51351)) (q (w 0x1baa565c131026e 0x8444574acd81fa 0x182c1b789c4959f 0x19410a436f85ba) (w 0x15a428e80e095a3 0x15a430d4ad38c0e 0x44432b4ad58c0e 0x1b441e688cb021a))) (q (q (w 0x103e20784109197 0x14ba208c6850da1 0x2b6628c8ad78716 0x66a56dc2b706cd) (w 0x269a56ec32300c2 0x4145664adf820a 0x1294254846c959b 0x6a40d5831295c3)) (q (w 0xde4079846e95c7 0xcf443a4ae586ea 0x17f2573c37106d6 0x1442574c5ff0a3a) (w 0x23c44a4aeb8c82 0x28ce2638a3295db 0x2bbe1ba8377077d 0xbf2578c4450a25))))))) (q (q (q (q (q (q (w 0x13943104af383aa 0x2bd603683be8c43 0x2bde1bc837708f5 0x144c57cc4290779) (w 0x8a6114855c95f7 0x2bf628a84190335 0x78257fc6030fcd 0x252c23d4b0184fa)) (q (w 0x11bc07383770fa2 0x1f52581c37906ea 0x1b458184951466 0x28ce1ba8377077e) (w 0xdd41bb8891077d 0xdd41bc8a031466 0x28ce57382fc9123 0x14ba573ca3f0f29))) (q (q (w 0x1f640db837b06ea 0x2c0c5798ae69607 0x280c448873105fa 0x1cc2501c37506f2) (w 0x1eac572c89115ca 0x10ec28a4a039406 0x122c20d848c95cf 0x2c0e24c81608837)) (q (w 0xc02582c6070c31 0x19043114b078c02 0xb442ee4b098932 0x181c2b686189617) (w 0x2c162b48b04961b 0x2c3e24380670915 0x16d2588c3af0911 0x15842ad820f0842)))) (q (q (q (w 0x2c5609c84909627 0x1824249863d0c31 0x12242f28b13162f 0x15840328493091a) (w 0x14e2589c6090766 0x2be428b4b19872e 0x2c6e044824095f3 0x2c2a58ec3af0921)) (q (w 0xd9a58fc37b06f2 0x170c1b64b21891e 0x2c460968b108b87 0x2c3a25dc4cd0975) (w 0x15c430f4b2388ba 0x198e331811a964b 0x31a593c10102c1 0x2cae2218b29813a))) (q (q (w 0x5fa596c63f11b1 0x84c2ae4b2f8202 0x2cce0f382249663 0xca259ac45d0915) (w 0x39c0ae4b3785ca 0x2cee308832c9673 0xeda54ec56d1539 0x8241944b3d80d2)) (q (w 0x16c02e887c967f 0x180c181487d8c22 0x3ec1814b4185ba 0x3925a1c60303aa) (w 0xd120bac46102ea 0x28fc398417782ee 0xb7449044619122 0x20f641e83169243))))) (q (q (q (q (w 0x122424583b31511 0xa6c2da4a3f8c1a 0x75416f82fe8537 0x217e159885e9513) (w 0x11ea5a2c60f0649 0x18344984b4788a2 0xf325a4c55d0abe 0x199a1f7c3ef094a)) (q (w 0x7825a5c34f06a2 0xa3c0fe4b4d808e 0x1f7a5a7c5490a9a 0x53427f4b518a3a) (w 0x3d432b4b538782 0x131c3174b5581da 0x74010870496af 0x2b25acc73f002e))) (q (q (w 0x1214191805f024e 0x1e5e3cb82f6815b 0x12425adc3490c5d 0x2d7605783ad0846) (w 0x2d425afc49b02c1 0x15423d4b518ad6 0x1b8a5b0c117062e 0x2d8e0b0897701f2)) (q (w 0x1dd45b2c4510bb9 0x2d9e0d681ab092e 0x1da25b4c4d7105d 0x4243a28127062e) (w 0x2d9c0d581a902c2 0x11444c84b6781ce 0x2db61b0874496d7 0x2dbe37181370e89)))) (q (q (q (w 0x27225b8c1050dc5 0x135c55d4b7385ba 0x2dd6097848c9577 0x1df25bbc60316e5) (w 0x69c5bb8b7995ae 0x15d43c54b7b835a 0x69c5bc8a550ec2 0x4f44324b79835a)) (q (w 0x2dec5bc872690cb 0x6b40d38ad696f3 0x3925bfc77d16fb 0x3f45b84b818bca) (w 0x2e0e16e8329040e 0x2dbc0e98037047d 0x35c5bc831f16df 0xc940328b70863f))) (q (q (w 0xb745c180d7063e 0x35c1908b6e863f 0xbfa190c31f16f2 0x2dbe16e831f0bbe) (w 0x2db61018b6d0645 0xd1410380d90dc5 0x99c3a2835f0646 0x2dbc02181cd16da)) (q (w 0x69418f85e90642 0x2d9206cc2dd0f0a 0x8ea18fc1ad0356 0x4d414c86e303a6) (w 0x2de410189ab064a 0xa6616e861110ca 0x219409a882b0dc5 0xc7c3ba82dd0c22)))))) (q (q (q (q (q (w 0x364415432181b2 0xcf443582668bd3 0x17a4371845f01ca 0x219414c83211052) (w 0x69418f87750c22 0x36606c82dd0f0a 0x1c9a14cc20d12bd 0x3643b08b7b14aa)) (q (w 0xc8603e815681b3 0xc5a19ec87d02c5 0x1da42f4c1ab0352 0x21961a68ae29057) (w 0x66c15384250b69 0x26ae08985e892bf 0x27925b2c3ed0779 0xe5a492c761124a))) (q (q (w 0x135c31a49e587ee 0x2dbe2cc862c96db 0x291a5b8c4c71081 0x6ac0d483170682) (w 0xd0608080d90ed2 0x14e43c5859b072d 0x14740ea8ab50a6a 0x2df43be86030ad6)) (q (w 0x99a3bec3410ec2 0x167411d82051512 0x14d43c281a50592 0x15ac28e860303aa) (w 0xec56d8092948f 0x168c45682591326 0x14d429c83f7148e 0x180c28e856b03aa)))) (q (q (q (w 0xd343068785034a 0x1da452a876115c6 0x2dfc3be872701b2 0x3644d587688efb) (w 0x291e5238b7e9357 0x1dd44d583410e4d 0x1e2c52387610efa 0x1df63018a888683)) (q (w 0x220601b88810dc5 0x1f9c4cc89950dc5 0x8ec121805b0c06 0x1df442f878b0aea) (w 0x1f9e0ea8785034a 0x1b8c06b88810e89 0xa7414f87e7006e 0x90c11d805b042e))) (q (q (w 0x1df442f878b0aea 0x3643c281a503aa 0x1da443289250682 0x24c206ccb7f01b2) (w 0x5721a0c55d083a 0x1b8a3a2c12b0112 0x574194808f05ca 0x1b8e30782090e8a)) (q (w 0x1df6164856f0481 0x1b8c03682230ec1 0x1b8e0d381a902ba 0x14da3c5c2e30649) (w 0x182c30f47e783ae 0x364497876490cb 0x237e46f885e9103 0x1d940d381ab05f1))))) (q (q (q (q (w 0x2d9c393492581b2 0x69c0d5892f05f2 0x172a06cc0d90eca 0xa622e5c4d70742) (w 0x25c431a42998c1e 0xc9408485f908fa 0x1d9626b860f0646 0x1c9a497ca1d043d)) (q (w 0x4bc41549719102 0x20ae18f87750212 0x2dfa4cac047072d 0x111428a49ab8aea) (w 0x69446f8370943b 0x267c57141a58f0a 0x24ba0d2c1a50ed2 0x1d823c2c1a70352))) (q (q (w 0x17a20d2c785034a 0xc7c00680090236 0x18cc2a583aa801b 0xf1435184fb077a) (w 0x199437386c90b32 0x6a4571800d0cc2 0x2df418f82470012 0x177423384c70c56)) (q (w 0x2649281ab035a 0x10a44d582c90b9d 0x88c1e185a70ec2 0x5743c0806d0a96) (w 0x164c00487690dc6 0x39c2ee862b08ce 0x6ac0d48645124a 0x20ac06c81ad034e)))) (q (q (q (w 0x1de426381a50e4e 0x1dd44408727092a 0x21f45b14009863e 0x1dd4097800902c6) (w 0x25c2006c971063e 0x6a418b810902c2 0x343b480090356 0x1cc2004c92501ce)) (q (w 0xdec36a400d9122 0x6961bd86ce81b3 0x146a0d3c37b0da5 0x181c07041a986f6) (w 0x6ae301891281c3 0xfba0d6c60715d1 0x132c52542478b0a 0xf1600c8ab0863f))) (q (q (w 0x112a1f7c60d16b9 0x158a225c44d079e 0x2d0a226c55f0bd6 0xf9c1f2446785c2) (w 0x146e26586a287cb 0x21822afc4d7104d 0x14644614563837e 0xd1c1a48a388bd3)) (q (w 0x20c45246c98012 0x32c52288a88d9f 0xbe417a82870662 0xb444608317043e) (w 0xbd2369c00903e2 0xb44369821f04d6 0x280c168885103e2 0x7c411189dd0b0e))))))))) (q (q (q (q (q (q (q (q (w 0xc344f146d38a32 0x18e41d183a1022a 0x24501847708f2 0x11ac228838b071a) (w 0x71417c46d588a2 0x1b9e22888b88dc7 0xc5a393c60b0c35 0x44c417473183e2)) (q (w 0x1da604181528ec3 0x43423d47758226 0x2a523bcc3a108b2 0xc5c18a81f70662) (w 0x127c28847818012 0xcc419983128f0b 0xa1c45f854a9057 0x2241c048518512))) (q (q (w 0x224608981529103 0x229a452c80f14e1 0x20bc23b810d074e 0xb6418b48a78012) (w 0x240c23548a9822a 0x196c07b48bf8996 0x72a46fc0090c8e 0x3ec0b0492584d2)) (q (w 0x44c41e492f8246 0x25c621a8720907b 0x26ae092811f0e0d 0x7400b80210045) (w 0x131c27d49dd8e3e 0x45408b88de93c7 0x133c2894a478226 0x12a427d4a4b887e)))) (q (q (q (w 0x14408d4a55894e 0x122208dc3150626 0x1222538c06500d2 0x20c2544c05900ba) (w 0xf9c27e483185a6 0x244a94ab189fe 0x1eb600487ac92a7 0x191a4ebc00913ad)) (q (w 0x2400746478012 0x192e004864a801f 0x195a4e7c009139d 0x2432646578012) (w 0x194e00486528c9b 0x1a7a34ec0090d39 0x2434d469f8012 0x194600486508d37))) (q (q (w 0x27aa129c00904a5 0x2433349eb8012 0x28e60048a388ccf 0x2762513c009144d) (w 0x2454a49d98012 0x232e00488ca952b 0x1e5a55ac0091695 0x245aa47978012)) (q (w 0x2b8e2bb88648013 0x2ba62b885771015 0x2d0e07c80ff0fdd 0x1a725a5c10908f1) (w 0x20e41944b558ca6 0x8242b5855c96bb 0x24411c4b638a3a 0x16de2db85ce96cf))))) (q (q (q (q (w 0x2de60e486530d11 0x7f634d869103f9 0x8400b801d0e0d 0x195c1e64b7b900a) (w 0x2dfe179862e96fb 0x2e0e0fb83511181 0x117c30881350915 0x2e1e0df82f8970b)) (q (w 0x2e2612080390475 0x6125c5c4950a2d 0x4bc193427f84fe 0x23025c6c5fb0bda) (w 0x199c5c7c637051e 0xd1c26584c3156a 0xbcc2984b918692 0x153a5c9c38b08de))) (q (q (w 0x6941d181f90b56 0x199c1e686d10012 0x13741ce847683f3 0xe8c00481a6972b) (w 0x192c42c4b978742 0x70e0e182f490b3 0x183410583b30ac1 0x2e6e06588de9733)) (q (w 0x235a144c2890b59 0x182c19183270406 0x2e761c38b7c91af 0xd1259fc60f167d) (w 0x207a1a2c5f10bf2 0xd9446c8b9f8ada 0x44c18a4ba18c0e 0x2e961ad875a9747)))) (q (q (q (w 0x2b244074ba78f96 0x3cc23783850716 0xf6c1ea849916b2 0x2ea6228858b07be) (w 0x163c2c68b9f01c1 0x124c5d487f89757 0x89a5d4cbab100a 0x2eb60418bab837e)) (q (w 0x2e865d08ba90f71 0xd945d08b9f0c45 0x1c7c165881e973f 0x89c5d4c0811743) (w 0x207a5d7c1bf0556 0x84c2b24bb18592 0x1634599855c9767 0x265429a4b338b1e))) (q (q (w 0x163c2c583d50a66 0x2d8e3078b62932b 0x122a5dac05d1261 0x177c5994bb78eda) (w 0x159c4ee89950102 0xf6c1ea82ab0596 0xc6c2894b3387be 0x203c599881e8637)) (q (w 0x2cce5d887a3175e 0x241c1678ba30f95 0x8cc3d14baf85fe 0xe6c0a9844d0106) (w 0x79c180892901ce 0xc5418c82cf0bb6 0x2ebe5d7858d0226 0x8cc1144bb996b2)))))) (q (q (q (q (q (w 0x156a114c58f0b1a 0x1634119c55d00d2 0x25542b24bbb8b1e 0x2ef62c7858d0422) (w 0x58c228892916b1 0xecc02e80670ff2 0xf7c1ed83d50736 0x285c43682fe977f)) (q (w 0xc6410f8113036e 0x263c3d1816316b2 0x15940f3822d00b6 0xf542c682ab177e) (w 0xd342c783df07b6 0x21b65de87cb1776 0x14a44c7c34b0c59 0x1acc452846f0376))) (q (q (w 0xbf4326860301ce 0xb640db802905fe 0x87c11285db05ae 0x79c11687a30626) (w 0xf7c1ed83d50556 0x2efe3e587b90fc6 0x174033885d093d 0x21b45df85650766)) (q (w 0x16340248bbb177a 0x21b63dc834d0b1e 0x12f42638afb1009 0x180c452838b13a6) (w 0x24c4240847f0bfa 0xf7c1ed83d50b22 0x201257dc39b0b1e 0x274c25e84c715f2)))) (q (q (q (w 0xf7c30188a50716 0x2be61cd83db07aa 0xc042fe80db0d89 0x16462c785911396) (w 0x2be42b2822d0425 0xc242c782610b1a 0x2eec57c855a9777 0x1ee41b2858f0b1a)) (q (w 0x2bec2b24af99666 0x1cfa57dc58f0b1a 0x2ec41094bbb8202 0x9841848af915f6) (w 0x1ee41b2886d0b22 0x16465d38b9f1666 0x1f2c3fc8baf1775 0x177c307860d0602))) (q (q (w 0x2ccc3dc834d0b22 0x96c11481e28b23 0xbf40808bb890db 0x1b440d2852110da) (w 0x114426d85dd117e 0x160c1ef83db07aa 0x102c008853f0fc6 0x2c52436c6390c6e)) (q (w 0x21b450b8af98766 0x98431c836309a6 0xf7c1ed83d504ca 0x17ec16787cb069a) (w 0x179c59987b905ba 0x2eca436c5910bde 0x5740b282290906 0x9842c6810305fa))))) (q (q (q (q (w 0x16b257dc98b0b1e 0x18e431b840b051e 0xc4c18a89d90df6 0xb3c29f834d0fc6) (w 0xb8443686c5004a 0xf541ed83df16b2 0x1ee42c882dd0f96 0xb742f78afb1666)) (q (w 0x1644170886d0d8a 0x159257dcb330f72 0xbf411482131262 0x1fe45d1873f0206) (w 0x1f2c43686c515f6 0x17bc16782e105ba 0x163459987b90b22 0xd342c783db04c2))) (q (q (w 0x16460f889b48453 0x285c094812f06c5 0x40c0ae810916d6 0xf5413282611316) (w 0xca21b1c3df07b6 0x1f5c4ee486d825e 0x6dc3d185810596 0x180c29d81d50a66)) (q (w 0xf5415589d3101e 0x163c2c583df07b6 0x2dec1cb8229098e 0xf6c1ea8497092a) (w 0x8a440b836307be 0x18dc2a183128b03 0xb3c228834d0bba 0x40446387cb0602)))) (q (q (q (w 0x16043fc8229102e 0x26d60f883128faf 0x252a57dc4d70da9 0xbf40f18b6b0462) (w 0x1fe43eb86030202 0x205c1b1825b0b02 0x8c40f145818452 0x96c08082fd02ca)) (q (w 0x1604114881706c6 0xc0406f86c48faf 0x180c0808ab702c2 0x205c2c083630fae) (w 0xb444da40df8452 0x16060df88a486c7 0x1f5e1a68363174d 0x252e0b180d702c9))) (q (q (w 0x26d6090812b0d89 0x1ee43d187d7102d 0x37e06f82291762 0x8943ebc07d1741) (w 0xaac1ad87cb03e2 0xf6c1ef80df16b2 0x1d6c114881707aa 0x37e40f82c90f46)) (q (w 0x1d6a114c1f10449 0xefc1d08a170276 0x14ec3e583850646 0x8940db81e703e2) (w 0xf7c1ed83d5044e 0xaac040858f0b16 0xb2c4ee87a301be 0x2c561ea83df07b6))))))) (q (q (q (q (q (q (w 0x1f2a599c0f302a5 0x2e7e0f381f1064a 0x177c2f38081044a 0xaac16589dd162a) (w 0x37c1ef83db07aa 0x2c56407881f0f46 0x252c0b1812d0d89 0x2e8606f836a9297)) (q (w 0x1d6a5d1c1f11079 0x2ea41144ba78252 0x230c3dc863b0f96 0x37c1558ba70716) (w 0x230e58a87a30a32 0x2d6410e8bad0f71 0x1e8c29082ab1186 0xf541ed83df142e))) (q (q (w 0xb745cf48c3962a 0x8a43e54b9f8c22 0x8940df87b9173e 0x20c3d14b9f844e) (w 0x1f2c2b187b89753 0x252c09780e70206 0x1cfc24a816302ca 0x2c543d1806d1752)) (q (w 0xaac4618805173e 0xf7c50b87a301be 0x158e58a83d507b6 0x2722461c3470d39) (w 0x177c4e4494b8bde 0x16443e582dd12de 0x1e8c58a853f01be 0x1f5c113496f8ac6)))) (q (q (q (w 0xbfa3ebc7a30556 0x2b441924b9f836e 0x2e7a568c2dd1052 0x2b442ef87d705ba) (w 0x2d6429f80df04c2 0xf541ed83df12de 0x2e8c0898a048faf 0x2d643eb87cb03e2)) (q (w 0xf7c1ed83d512de 0x158e58a85630f46 0xc8c5d489a30e7d 0xaac10f822703ce) (w 0x1e8c58a81bf01be 0x87a3ebc5630f72 0x6fc3eb87cb03e2 0x2c5415585630f72))) (q (q (w 0xd1c3f245638f46 0x158e5d885628faf 0x20f24b7c4930c45 0x79c30687f909ae) (w 0x163c2c6844d0ab6 0x2e842e4881e907b 0x281602283968b93 0xbfc29a85810f71)) (q (w 0x6dc2ae88390bbe 0x20c112822703ce 0x16341558bb10f46 0xf7c5ac858f0b16) (w 0x158c40b83d507b6 0x6fc3dc45818b92 0xc5c2ed89288b93 0x2e7e320836a962b))))) (q (q (q (q (w 0x159c45280811755 0x2e861ef83db07aa 0x157440785df0a69 0x89c0f381b7037e) (w 0x162c1558081044a 0xb243d182cb13ba 0xf7c2c78563102e 0x2e8e2c683d507b6)) (q (w 0x2d3629a8b4d0a65 0x17725d1cba3103d 0x2e844ee40cf819e 0xf6c1ea82ab0596) (w 0x207c2b1881707be 0x21c21efc7a31746 0xf7a438c6c5136a 0x268c41443df9762))) (q (q (w 0x158c40b80df0c1e 0x268e1ef87b90b02 0x19c4dac0630335 0x2bc05e885c93bb) (w 0x37c1ed82610336 0x24bc1bf40bd8b02 0x4a405e848112ee 0xf6c49885810f12)) (q (w 0x2f41ef87b8817b 0x27743ad40bd8eb6 0xe6c06f88b309a6 0x205c05e83b30ff2) (w 0x19410940bd8ac6 0x1e262ef894a81bf 0x1ee24a5c38b101d 0x5742c083df0202)))) (q (q (q (w 0x8b4109806500b6 0x1ee43c485650ab6 0x9842c683df1346 0x158c40b85810b1e) (w 0xecc59840bd817a 0xf7e42c847a845b 0x98440788570a69 0x9962c7858b04ca)) (q (w 0xc8a2b1c4931261 0x180c1324581824e 0x9cc2964265901e 0x4a40ae478984de) (w 0x268e09d832290af 0x23524eec5e70649 0xb544eb4b3183e2 0xe2c2f449d785a6))) (q (q (w 0xd34084832c8bd3 0x25761d0895c9743 0x261e1d48117130d 0x1a6a5d1c0f90d89) (w 0x130c3154ba98d0a 0x2ebe0978322975b 0x2ec62ef85ef05fd 0x8525d9c0ed10b1)) (q (w 0x2932115c05b0456 0x2f41b84bb9837e 0x2ef61c5846e9777 0xe2c42a4bbf81e6) (w 0x2eec31f881e90ab 0x2d3c32986929783 0x2f1626089529787 0x12725e3c4c70dcd)))))) (q (q (q (q (q (w 0xd6c4d14bc988e6 0x2f2e26986349347 0x2f360948977147d 0x27625e7c063076d) (w 0x151c52183c100f2 0x230431b8639062a 0x2f4616887e30b06 0x2a5607780e91529)) (q (w 0x9925e9c35b06d9 0x23161cd8429118a 0x162c29b81b71235 0xbdc137869a97ab) (w 0x1e40a589d910c2 0x2f5e16887e30b06 0xc5c1a8834f0782 0x2e645a481e71182))) (q (q (w 0x163446287b905a2 0xe6c214858f07b6 0x174c3fc860d045a 0x163c130883d0736) (w 0x162c2c680bd0b9e 0x130427d422d8612 0x1f8c2c18a430da2 0x54c16c80ce8983)) (q (w 0xf0c1c789d90c9a 0xee44e88242819f 0xe7c26080cf00da 0x2a4c05e87e3074a) (w 0x1b412040cf8a32 0x33c4d983c103ce 0x2f42e7842904ca 0x8b440b858b0b1a)))) (q (q (q (w 0x9960858150819f 0x2aca260c3490385 0xd3c260866712a6 0x17745498a5517a2) (w 0xb443f185830a32 0x1f5c5eb483d9706 0xd243c047d78296 0x6dc43082f501d2)) (q (w 0x1f5c18b81e7047a 0xe141e1806d00f2 0x2e0c41e880f17aa 0x160c06787b905a2) (w 0x2f42e784290fc6 0x8b440b858b0b1a 0x203c10e85c8819f 0x88c1c281b70a6e))) (q (q (w 0x7c42e580830786 0x8b440b80cf0f46 0x163405e85cf0852 0x2f41b340cf8b16) (w 0x1f2c2e4cba5045b 0x190c40280cf0b97 0xd344ed40cf903e 0x20cc1a383670cce)) (q (w 0x2a4c05e87e30b06 0x130441e842b1706 0x205c2e5851905a2 0x14bc0e3852a8983) (w 0x130453f87b8838f 0x20142b78575101e 0x42c29e44c18c86 0xc5c0dc81bd021e))))) (q (q (q (q (w 0xd8c0f8834f0446 0x14842e487cb05a2 0x1f8c2c1853f0afe 0x13043d180831782) (w 0xbd22e4c7b9103e 0x172e3648a3905a6 0x290c02986c70755 0x297c0aa838909ae)) (q (w 0x6745358a7511c6 0x28c453085cb086a 0x159c40781bf044e 0x160c3dc85c9102e) (w 0x20c32188050fc6 0x207c06784c10f46 0x2aec30887f88713 0x14fc1308ba515a2))) (q (q (w 0x172e51e8a388b93 0x9a429d838514d6 0x8a44288223036e 0x180c2e487cb03e2) (w 0x162c2c1853f0afe 0x1e8c0418bc10b1e 0xc9c2288b4a8aff 0x22822e4c2dd0c1e)) (q (w 0x175c22b85ad1526 0x44c2e98479073a 0xd3414985c90f96 0x87426b8b6d0c72) (w 0x15fc40b8567101e 0x160c26087a30712 0x190c40280cf0fc6 0x16a431a40cf903e)))) (q (q (q (w 0x33c5dd438989b2 0x130c38b40cf8e7e 0x11da260c38b08f3 0x15fe1d0845709b6) (w 0x27aa2c1c6510ddd 0x28ec21b45c985aa 0x43407581528ba7 0x7041c9852e8d93)) (q (w 0x7cc1d489b28e7f 0x1f5e26e83cc8f03 0x2a0241ec0f31109 0x1a040d148a1817a) (w 0xd1c41848c5879a 0x274616c85dc9063 0xf0a4f5c1f10c91 0x7bc3264a3b8106))) (q (q (w 0x28ac31b4a3d8d36 0x2986252862a94ab 0x29ae08681110cad 0xc52262c4c50a01) (w 0x13458a4a7593b2 0x5aa559c113009e 0x27ec16c80d5066e 0x3561e686750cae)) (q (w 0x1d6a0b5c2530d1d 0x5ac0ff433790de 0x2aee22888be82d7 0x195a568c101019d) (w 0x190c1b84b15871a 0x2e9605e881f1697 0x20125ddc60f0659 0x79c2a74805974a)))))))) (q (q (q (q (q (q (q (w 0x201426b88a0974b 0x183c56388709783 0xc8c0568061042a 0x9841ad81270336) (w 0x1932056c0cf07b6 0xa4c2a54261822e 0x3c33243db8516 0xec1cb48718236)) (q (w 0x33c1ea815d17a3 0x207c2b3880e87ab 0x15741cd83bf0716 0x7c440b860d0aca) (w 0x1fe42c7858d03ce 0x252c1e1458d9782 0x1c7c362843508ce 0x1b404780910112))) (q (q (w 0x33c42e8805019e 0x180c46387ca902f 0xe411181e30b1a 0x1e8c12d815d00da) (w 0x2b4406782fd036e 0x12aa40bc81704b7 0x3fc5d1481f88a6 0x2b43ad494b819e)) (q (w 0x3b443840ad89a6 0x163403d821b05f2 0x1f8c1a688c103de 0xb445e080cf028e) (w 0x96c3dc87a3045a 0x2b645080ad0f96 0xd34116c1e71181 0x21840db83670472)))) (q (q (q (w 0x252c04483370f96 0x2f606780bd01ce 0x177c4ca82350a75 0xe6c1c58491101e) (w 0x10d422f83c10786 0x244044871f0d8a 0xf540ae806d011e 0x162c40b87b9017a)) (q (w 0x134c5e087f90b1e 0x2b406788051142 0x33c5e087f9174e 0x2f607a864c815b) (w 0x33e038811102a5 0x2e6a12dc0550449 0x20bc23b833780a6 0x89a1eac00d08a2))) (q (q (w 0x11ea0e0c0270382 0x29ac32b83a98752 0x163625287168b17 0xe461c88a5708d5) (w 0x163e12886970bb9 0x161c520821b1299 0x229c1d38a4e8d8b 0x1c7e20486348e2f)) (q (w 0x19342c787170da1 0x1c7a38bc451001e 0x1c412d475b880e 0x96e535865708f6) (w 0x18da2c7c5890b1d 0x1e8e38082898512 0x1be42ec83910d55 0x5a431b85ad0672))))) (q (q (q (q (w 0x19d63d186750d3e 0x289a3d1c4c30c5d 0xe8c1f28a29094a 0x114450c838b1172) (w 0x1b421f2c40701e2 0x2ac427e8401097e 0x12fe22884ff08ee 0xf323dcc4db0799)) (q (w 0x18b23e5c6570982 0xcd431c47e38b2e 0xb6a3fcc5dd05b6 0xa141004805866a) (w 0x1f2a407c223044e 0x3c2c7831f0e3e 0x434088885501e2 0xbac228882f08ee))) (q (q (w 0x13d436288c4902f 0x11ec0a8807d080e 0x2b8438b810d0d92 0x1e0440b82eb08da) (w 0x114428c83910e7e 0x3ac26d87168d8b 0x1e0439f83910d8a 0x205c17584510a32)) (q (w 0x1b2620386988d8b 0x11ec3c0c0550445 0x203a038c11100e2 0x192c23d868f0296) (w 0x3c4228807107ca 0x14a431548a181d6 0xcc4531862c914f 0x1a742d68637100a)))) (q (q (q (w 0x96c37c81bb1462 0x13741e686ab0d9a 0x11442348a2909b6 0x201645080eb01e2) (w 0x114440288a708d5 0x2282402c31f1142 0x205c362885512ae 0x11bc4ab852e8d8b)) (q (w 0x215240bc37506f6 0x20bc228892907ca 0x205c36283e58226 0x130c38b46c588a2) (w 0x1144236846f0726 0x444086879505d6 0x20a4307879f0a32 0x1e4c084874906b6))) (q (q (w 0x1e7c28c83911242 0xd6c41485df0c1e 0x114441781090e92 0x2b721c8c6c50f26) (w 0x2b343a4835b1596 0x1e4c29089cd020a 0x114423684bd09a6 0x1e9238bc6c50722)) (q (w 0x27040be8a330c86 0x205e056852105fa 0xe4438b80e7154e 0x3521c8c6c508e6) (w 0x2b841f583931566 0x101c236846f1122 0x44c41784511252 0x1c5e3c487e281ab)))))) (q (q (q (q (q (w 0xc643c4c4db156a 0x1f2c5b080550bb2 0x3ac2288929080e 0x1e543d080d501e2) (w 0xe4418f8113105e 0x92416d40d58d8a 0x1a2440785dd0396 0x194c0d380830d1e)) (q (w 0x4340898a6b0c96 0xe4623b83770222 0x1b1634c86ef16dd 0xe341c847e38986) (w 0x11dc175846f0742 0x203a1c8c82f08a2 0x91410048a18742 0x203c49281cb044a))) (q (q (w 0x194c3448ac50403 0x11dc1bb864b0d1e 0x3c40a582eb08a2 0x43408980d50722) (w 0x203a122c82f0222 0x151c20483cd0d2a 0x100c1e643918b0e 0x29ac007858f11c6)) (q (w 0x11d4086811306ea 0x18dc2a185dc914f 0x199c3f183310666 0x1a0440781a3055e) (w 0x13d422883cd0d2a 0x150e1138223050a 0x150c3e4891f0eb1 0x292411382ab09ba)))) (q (q (q (w 0x44c453802b0066 0x91457080d505d6 0x11bc1f58375019e 0x1a063b4845108da) (w 0x1f5a3f1c4db114d 0x1f8c23548a7894a 0x4441758451114e 0x3c32b858f1576)) (q (w 0x3c412282eb08a2 0x1a04088811301d6 0x163e340814b15de 0x96c32b892500e1) (w 0x1a2410040718d16 0x96e32586530d1e 0xf34128824b131d 0x28ec32983e70d6e))) (q (q (w 0x11a425282470746 0x2bdc038847b080e 0x114417580f101d6 0x136c3f083cc8d6f) (w 0x1adc23583870fc7 0x2bdc038847b080e 0x114417580f101d6 0x143e28788028d6f)) (q (w 0x229e11189250449 0x914340858f0d6d 0xee40a9424581aa 0x5bc0c9458f88f6) (w 0xa5c03082670d03 0x247c19181ab159a 0x1e4c3a488c706b6 0x180c3b181090226))))) (q (q (q (q (w 0x163c23746b7815a 0x1e7435b858f88a2 0x1fe235bc24501aa 0x114423b83a1034e) (w 0x1fe63ca865305d6 0x240c1e084030f71 0xefc3ca87a108d2 0x52c53587f908ea)) (q (w 0x3543ca81130222 0x91435b80eb01e2 0xf341d186568f73 0xe8c32b87e28ff3) (w 0x3ac078879508d2 0x20bc228847b080e 0x1f8e12286b70f72 0xc140b681df0dd5))) (q (q (w 0x1245b082cf0e92 0x12940bf83cd0cae 0x1e543f1846b097a 0x101c07580f10f42) (w 0x1ee4417845108f6 0x1adc07388c70f26 0x91406a879d0c06 0x11aa122c38701ab)) (q (w 0x114406a82450996 0x91631482fa81ab 0x232a35bc71f0799 0xfac261839d14a6) (w 0x11dc1bb846d08de 0x130c35b471f88a2 0xd4a35bc7b706ee 0x18d431c83310526)))) (q (q (q (w 0xc7c35b87b98c5e 0x8042a386348fc7 0x3cc0a587e3114e 0x1a3c35e86890e3e) (w 0x44c535864b0ca6 0xddc4178111021a 0x203a38fc45108ee 0x1a543f1c6350a8e)) (q (w 0x88c22884770d6e 0x294c20486668d6f 0xd24462c3770c6a 0x1adc46882fb05a6) (w 0x88c11382850986 0x11b423783eb0066 0x44438f80f100ee 0x114441784770226))) (q (q (w 0x143c1e646b781aa 0x238c24f84290806 0x51c239847514d6 0x2b842c7837509a6) (w 0x11b423783eb097a 0x143e35b861308a2 0x1f5a16dc65305b5 0x1edc3d58a6b09b6)) (q (w 0xf342c588048e3f 0x1c7c23d840709b6 0x3ac22883e5063e 0xf9607987b70f56) (w 0x136c26e8abb0799 0x1edc1f280710b17 0x143c07980eb0f56 0x1c635b80d508a2))))))) (q (q (q (q (q (q (w 0x143db84dd0a85 0x29244488ae10002 0xe4c23683eb0d6e 0x1144078846f0066) (w 0xf96038807701aa 0x102c3478549101d 0x89c142866704a6 0x2eec40a450f8446)) (q (w 0x1f243ac854906b6 0xb4c135850f0b0e 0x234417d82cf0bb2 0x88c11381e707ca) (w 0xfac019810908ea 0x11bc570889102a6 0x4078807708da 0x114435b8071000a))) (q (q (w 0x1c6263846c800b 0x19343db8149097d 0x4340888b7101e2 0x20bc228847706ee) (w 0x29ac1ce83cc80ef 0x3cc03843e586ee 0x1426b845100ee 0x130c1f2400581aa)) (q (w 0x231203bc3eb0f42 0xf9631a86390526 0xbec16984c30692 0x11dc03b803311a2) (w 0x11b423783eb105e 0x354228879101e6 0x3cc42a4077800a 0x1bac030832c897f)))) (q (q (q (w 0x2d3c3cf816d0c1e 0xcc46882cf0bb2 0x1e5434a8a6b004a 0x44c3c981110212) (w 0x65c0cd87d70e92 0x11d43c9874906b6 0x2b842c781090226 0x1e843ca807709a6)) (q (w 0x3cc236846f07d6 0x35422880050f22 0x356149890e80ef 0x229a088c1011399) (w 0x802187c5dd061e 0x6a40d386830d2a 0x96c06985dd0a87 0x69c344830e8d6f))) (q (q (w 0xe341ce8b7c861f 0x11441c686b68e3f 0x11dc56283b900a6 0xc3a35bc82f08a2) (w 0x11441c686570ca6 0x14c08a83a10772 0x20bc22884770d6e 0x11442378077001a)) (q (w 0x7b4333430f90aa 0x8442b046b7874e 0x20164b983268faf 0xd541ac81b104cd) (w 0x224605683270652 0x89a462c02714dd 0x1772487c027005e 0x1a3c40749218b12))))) (q (q (q (q (w 0x252e30188c6924b 0x132c26183910c69 0xbc1118053001a 0xbac18783d5004e) (w 0x1dc417845108ee 0xe4418886388723 0xf54013802f0446 0xbac417830f00ee)) (q (w 0xf56156869a8723 0x11ac23b8031066d 0xcde0068451105e 0xe44175830f00ee) (w 0x253607a8bb28723 0x255e0dc826b05f5 0x21624c7c26d044d 0x114423b8053001a))) (q (q (w 0xd3c31c4995905e 0x6fc0dc853d144f 0x14c168811510c2 0x2926228882f08ee) (w 0x11441c58b970bb9 0xc41c5825a949f 0x21840de8a4894af 0x22861dc88a09493)) (q (w 0x6fc16881b90a79 0xbc3e5825a8a7b 0x1b40f382230742 0x1edc3d4815d0646) (w 0x1f2c0d3425b81ce 0x17742a088c50cae 0x102412d8311061a 0x18e431a88bf069a)))) (q (q (q (w 0xc3c39687b70196 0x4241c88077001a 0x20bc228847700a6 0x130c1a383e484b7) (w 0xfac23b82d505ee 0xc3e228846d08de 0x255c34d86910fc5 0x88c11382d3050a)) (q (w 0x14c0de802b05f2 0x1144237882f08ee 0xbe40dc830e8723 0x294c1c8899505aa) (w 0x11dc029800d129a 0x1a6a187c82f08a2 0xe4631c834906a2 0xbd21f2c0a500d5))) (q (q (w 0x1934513853d0722 0xb4408a8a4901ea 0x14c12d8a53061e 0x34228882f08ee) (w 0x1a44407425b80ee 0xc3e111869b0d6e 0x2ba1c8c3310c71 0x10e4222843f003a)) (q (w 0x1ade05685130336 0xe843e5c6cd01b1 0x1f8e2ee839d873a 0x130c368494d87d6) (w 0xabc1ea49578996 0xe841dc8a5687ab 0x3d40de8860932b 0xe1c1d1871e9493)))))) (q (q (q (q (q (w 0x1e06027878094af 0x11ec028804b0445 0xb5432b47818f02 0x193c17c8393048e) (w 0x193e0df846d08de 0xb54537c40707bd 0x11bc17c864f0726 0x193e0df800d08a2)) (q (w 0x93c2c383530c6d 0x2a9c38f83de954f 0xb54169800f0d82 0x153a1efc00d08a2) (w 0x199c0d281ed12a6 0x86c1e046c18da2 0x1b0210dc1a70a9e 0xd1c4a685dd09ba))) (q (q (w 0x248417c82f70372 0x2b8423684cb07be 0xf7e228800d08de 0xf0411282ad086d) (w 0xe8c03a86db03d6 0x13740f5c6ab0cce 0x3416982ed1442 0xf0236dc7810372)) (q (w 0x1c7e23d84030096 0xbdc1a3894d03d6 0x1e040dc86db1242 0x11b426584c707be) (w 0x1144006846f15c2 0xf7e2c3891483d7 0xa141ef830f0a1d 0x176416983490556)))) (q (q (q (w 0xbe417d8223044e 0x7ac00081bd0056 0x11b42378ae10996 0x11ea0f5c451001a) (w 0x192c34788591142 0x3d422882f10f02 0x255a142c00d01da 0x11443c0864d14de)) (q (w 0xc3e00680ed01ea 0xbbc142846b1442 0xa160f5845105e2 0x341efc0090b15) (w 0x7ac22882851242 0x143c5bf87808a1f 0x96c0f5845108d2 0x46423d450f80ee))) (q (q (w 0xf3433286db880e 0x342288009001e 0x1b12007c0ed01ea 0x12942288921001a) (w 0x6e417984dd0996 0x2484287846b061e 0x96c03b81eb050a 0xc3c45c41eb88a2)) (q (w 0x6fc52087810c9e 0x96c03b845103d6 0x102c32b821a83d7 0x11ec36081150806) (w 0x6e41a3894d0bba 0x218457082f70996 0x2484524846d08de 0xf7c22882d116c2))))) (q (q (q (w 0x248412d8077001a 0x7ac22882d116c2 0x235414388c08437 0xd24329869d03d2) (w 0x218417a80ed068e 0x24845b0821b037e 0x11440f582d11492 0x8020f5c077001a)) (q (w 0x80623d89910772 0x1c7a10dc4d704b5 0x14423d4285880e 0xe8c143c075114e) (w 0x414286cd0d12 0xf7e0308ab8861f 0x32c34486930401 0x21644ca847a8403))) (q (w 0x143e018800d08a2 0xe1c18786cd0402 0x80600684510062 0xb6c5a081b70f01) (w 0x944490880d019a 0x16dc0e7001a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,756671263690530841),(4,1842008535035191302),(6,548888),(7,17614197995917986236759108926377730054),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,657604719426961424),(56,6510231572),(59,92367097618457),(86,235),(94,14647012061239258005510),(103,391835709247488007),(104,155037179535383),(106,2251609936497372893390938420232246),(108,222108194734179),(111,819750800968704151),(112,9187550532977523703905),(136,1026941673467609241),(141,84023517582450822507331602),(160,963870386419859607),(162,9445786904820662419615),(181,262474118076930293647676858374),(186,986386184996552851),(187,9224227823600260079763),(210,218259904036963),(211,224307217989731),(212,213861857525859),(213,125906363785389),(214,9224493560170953719986),(224,454889953395122181),(225,454896551270432813),(227,88255311515560969450618884),(228,10773348923201055662084),(229,10773348927599370608644),(240,810742502202318980),(241,1026915284316102788),(242,1026919682631049348),(245,756671263690629161),(252,1182075624919913482014584689157125260693569557),(254,262460819745340580137078677510),(255,10847144907794660253702),(256,1182075624255299484122126494396758203750875157),(265,819750800968704134),(266,1035923583082487942),(267,1035927981531652230),(269,756671264361996329),(270,8412530502476195242009),(276,463901001410486280),(277,1035925232752582793),(278,91813382119477),(281,9076870068535266394247),(290,490943490231140372),(291,15053034108739421585474),(297,1769972931565568044),(301,756671264160669737),(304,119989097627488584571437060),(305,1099003665954807976),(306,247715573369307155),(316,73752924623199418436657316),(319,130306893258900),(322,427889798859579399),(323,5922711218571306997774414086463492),(324,1648373543945617457),(326,30239925592079),(328,17181843625),(332,8781695141208258961583),(333,131957436039345),(347,1053944579265675409),(348,1085496165540438178),(365,2040764567879655676908032479734757247743598596),(372,84122707066889),(382,12148048020),(387,12148121733),(391,144296340851476987808024374819925910691847),(397,1153045214564843628),(399,827469),(400,184665178586120209),(401,104465886920854),(405,29139205824534),(411,3468402264855359455253),(413,14966907031),(414,7969961814377993781383),(416,609136625549358436973200851078),(417,12950091770787864870978),(418,124807321968794),(433,463904850171043881),(436,17181302951),(439,1121500773102297223),(441,80273342496835),(446,887298196832829572),(447,896305396087570564),(448,950348591616016516),(449,124804368744580),(452,6913007695),(456,6308732987),(459,13691822212),(460,15302434948),(462,262473515126851682402793218114),(468,463918595878076423),(469,12027736550504854511622),(474,70730462401132714161070230),(475,126457663250566),(482,9187514495383337353363),(486,15053020595190753755202),(488,923326993851793540),(490,14610298719827592028177),(491,932334193106534532),(493,56631426015279),(494,986377388634980484),(495,1112489724550111375),(496,119860593524899),(498,59847953106111429574983815),(503,571993285661066193087746924678),(519,4058707082415199346758),(520,10810269458237556883522),(525,9076770979996205965462),(537,14160724036),(549,131956429430928),(550,1071984270166769830),(560,548905),(561,119861130453138),(562,53882311450674),(563,1031423831812808851),(572,745540),(578,113260906021007),(580,999917878962077846),(583,1053947327709200543),(602,1008928926440472731),(605,9224385468831423414426),(607,55531176108057),(608,827483),(610,53331683287072),(647,1764740487565533920203286864084998),(653,663629),(655,15436906723),(667,1062977070777794724),(670,17613609726801645568886776846857846788),(673,2069053397503233977329353310126084),(680,73753035317191154129739940),(683,999886538518192270),(687,56631359103058),(689,9187491977934352736390),(703,6912958551),(704,855784545655709849),(705,1643872141999194156),(709,1837526928459489346),(710,6376087620),(711,47830433710100),(712,463926292795285545),(716,1639370194458083372),(720,131957302001868),(721,131957301805228),(722,633898146676450631113330262220),(726,1648378493358686254),(730,131957436039342),(731,596758434119235748101247860910),(737,1153054011798724798),(739,636376444459064147031975338120),(740,212945636025596127444004290564),(741,32038563582337454642085904),(742,9003056068993060806820),(745,262472305868950137102397882384),(756,56631627259945),(761,1121531562716496053),(778,9187586561774139646105),(784,8302025743849005637831),(785,140754200363224),(787,16846110906),(792,6174416941),(797,968378385771700374),(803,1751936540138848260),(804,22542538801177),(805,1769950938648330244),(806,1787965337157812228),(808,1751958533056086060),(809,1823994134176776196),(810,3318039),(811,1842008532686258180),(812,59380406575172),(815,3350805),(817,14647102117289021030406),(819,262470492037476332793191841836),(820,3350807),(821,3186971),(822,3219739),(825,3318043),(826,9683585822811388609242075976279973539518869766162),(831,3318049),(832,855786744209129614),(834,3252517),(835,3285285),(837,3350821),(838,3186983),(840,3252519),(842,3350823),(843,14757656497436332810258),(844,14352044320389790793794),(845,1783483730447679532),(846,1819512527466643500),(847,1842030525603495980),(849,6174679117),(850,3285297),(852,3350833),(853,14499618272979467206722),(854,14794766178158820032578),(855,1747430194417139756),(856,3219773),(859,42540184482971909164453014456585412758),(860,3350845),(861,3187007),(865,3350847),(867,3252551),(868,117571947095157761389420610),(869,3318087),(870,14942340130748496445506),(871,83572547723273),(872,14610298737421724516418),(873,3800484172986658922532),(874,51683221233719),(875,3187055),(877,5638745104719790798569898594418694),(880,3318111),(881,454892702778163205),(883,6778749015),(884,80273342496875),(885,756685010740740136),(886,1026900988382969956),(888,131951194325124),(891,963850593599782998),(894,819735405523927094),(897,1035908187637710950),(898,684627416702812184),(899,1008886589873487968),(902,8634116662475879710870),(903,92368640614409),(906,136901480063109),(907,6778798125),(915,1153058410180968631),(920,463901001544704022),(921,810728206269186100),(927,55531914207237),(930,824251650810216583),(935,86871217586308),(941,647239),(944,51682885427225),(946,8523251546599468048471),(948,22541666271252),(950,1826878),(951,105015575674934),(953,454900949786730537),(954,391843406902665236),(956,56630687506451),(958,1085494515132055688),(960,391858250309730311),(962,77380403053828803833544856),(964,17614319710185067032923434926490509367),(965,1107989974488637606),(971,2150098844208105591415719610859524),(977,745532),(982,2150098844208105591415721020260358),(988,174828657803318),(991,1117012568181407864),(997,262474119626695511910847709250),(1001,7268841412844082880644),(1003,74357498236005667501957255),(1005,8560329705973257527462),(1007,8560329705973257527465),(1008,876636),(1009,2150183033198975185128326005538866),(1010,32989040254996),(1011,8707908163811694420101),(1013,1035926876180766772),(1015,1116972980930379896),(1020,2150158273491163044394182490865668),(1026,1107986125593690206),(1031,88859811120683203371794438),(1035,8301850077070761959464),(1039,51683221266458),(1041,1116994974048518160),(1043,56631157776466),(1044,1107989974220185750),(1045,33539064520742),(1046,12148088965),(1047,6308945942),(1048,3959857177),(1049,32989040255001),(1050,56631157776406),(1051,104464947404937),(1052,1071984270166614182),(1053,1013432525396541492),(1054,37387422310425),(1055,34088551882774),(1056,6174728212),(1057,8523404687681248616600),(1058,99516473827468),(1059,84122774044758),(1060,60480052568134),(1061,136905574064343),(1062,55531511775268),(1063,968378385771675798),(1064,463901001477644326),(1065,9076811512392851906713),(1066,6778707988),(1067,968361341327933576),(1068,19949268380100378662846468),(1069,135806062076052),(1070,99516071198856),(1071,1053944579265732770),(1072,30240126828564),(1073,9187586568372283572449),(1074,1121530463204868279),(1075,1153058410180837559),(1076,16376045715),(1077,99517413531796),(1078,9076766458802244731033),(1079,100616656642183),(1080,1744450652739608897723787269685252),(1081,55529901023268),(1082,1053947328648847525),(1083,8781695141206178586793),(1084,127554691555464),(1085,8302007728899599098006),(1086,7969961814377993674887),(1087,1013432526134640680),(1088,63777072713835864866758788),(1089,1121530463808970977),(1090,37387422310420),(1091,77379886544991440625787077),(1092,118759403757704),(1093,118207768879236),(1094,968374537145335958),(1095,118209782243481),(1096,1107986125593870486),(1097,1433767),(1098,118757524570245),(1099,269902968788186869195566759980),(1100,67707742001203571594543246),(1101,74357940935341591244529842),(1102,53332153090118),(1103,45633759518740),(1105,274854729019115366590001463342),(1106,1026940575633997924),(1107,88255274414892394825711620),(1108,47832447107091),(1109,604187283354563639420124758212),(1110,8855504636049311998088),(1111,1121523316177813670),(1112,247715573369208839),(1113,6308945990),(1114,32989040255012),(1115,1121496924677243028),(1116,6778749010),(1117,6778789970),(1118,136904298913973),(1119,671821),(1120,34088551882790),(1121,14905446626656480772140),(1122,22542538678277),(1123,134152700993684),(1124,74357940935341591244529847),(1125,2150168177918503742550628370685956),(1126,105015642619928),(1127,968374535400382488),(1128,29140413874201),(1129,824242304827154456),(1131,616564868735153834017265303702),(1132,1153058410315186357),(1133,1153058410180968679),(1134,9187541525778134745284),(1135,19949194593122984313012228),(1136,1153054011462967458),(1137,43985163067417),(1138,9445854489604888641688),(1139,119311374155873),(1140,6778748948),(1141,1941596),(1142,9003056068993060470876),(1143,53331817504836),(1144,55531847196697),(1145,50581091942420),(1146,1153058410315186405),(1147,38487470710809),(1148,454892702174330905),(1149,999903583431549078),(1150,125356405727284),(1151,74357830281905344559374511),(1152,125356539945014),(1153,6174646341),(1154,6752319063033396625460),(1155,134152700993700),(1156,74357239914028594649227462),(1157,963862685744357416),(1158,1765445692438265902),(1159,26391030702085),(1160,50582098714649),(1161,1099004215442186413),(1162,1441902),(1163,131956696907796),(1164,17181843601),(1165,30240126828569),(1166,6510207038),(1167,12282364063),(1168,7181320242),(1169,22542136057876),(1170,118478493701241618152095750),(1171,9076811514592278274246),(1172,391858252256043033),(1173,50583373783065),(1174,53332152852505),(1175,972895729159970963),(1176,117661570228358),(1177,30240126844950),(1178,8191210145025285537832),(1179,391851654179504153),(1180,238708374114467845),(1181,7748434239112925577363),(1182,1441855),(1183,936845491127328910),(1184,53332488675408),(1185,120957890101381),(1186,6778290196),(1187,9003074083391569952837),(1188,9445746370773809004690),(1189,125906363785364),(1191,120960977199252),(1192,83016819294246),(1193,33551491928950896100589612),(1194,1107994922022486151),(1195,1783483732796751938),(1196,131957435981998),(1197,454896551270432809),(1198,56631157776422),(1199,8855513637750068994198),(1200,495452588557656105),(1201,1153054011462795423),(1202,9445746394417134698655),(1203,9445818456959042117839),(1204,1153045214162190541),(1205,1153054010859258061),(1206,1153045214363582679),(1207,1153058409375604951),(1208,131951059804241),(1209,1564766),(1210,1107986125592780823),(1211,118757524684933),(1212,1121531562716602584),(1213,136904701681880),(1214,1153058409979633880),(1215,1121528813870391512),(1216,12148048025),(1217,1153050158340235409),(1218,1040435979809603759),(1219,463918594066268167),(1220,1126004372998078623),(1221,12147826821),(1222,515036255277526834930227658884),(1223,490917101146767368),(1224,56630687973398),(1225,9076843046387410083975),(1227,15235195044),(1228,124806717800596),(1229,8892371100950437871782),(1230,43985028849681),(1231,2097215),(1232,1957950),(1233,118209782268063),(1234,1040432131183132807),(1235,1031423832416747653),(1236,1108016912255041711),(1237,8264857501485405077600),(1238,1040435979809628310),(1239,999899734335545494),(1240,120957353230469),(1241,56631627399206),(1242,8191250689517163823239),(1243,792725353370058887),(1244,9076870068535266418886),(1245,100616455315606),(1246,972878135497531540),(1247,17181843629),(1248,125355601207437),(1249,136901480063140),(1250,1121500773102297238),(1251,1153058409375260853),(1252,134152566751385),(1253,134152566751365),(1254,1026941673467609236),(1255,32039596730626465721270276),(1256,53881573138451),(1257,12147531868),(1258,9076766473646993752159),(1259,2150190453584401461496005454520324),(1260,14647012062339038109700),(1261,6510305342),(1262,1108020211259728038),(1263,1126004372998103199),(1264,792728651904958600),(1265,6510329936),(1266,15906414724),(1267,7932901679850289528979),(1268,118209647992979),(1269,463901000940683289),(1270,2287643990609495269397),(1271,108312969494662),(1272,74356870862035935812698271),(1273,269902968788186869195566759997),(1274,614083549412826601206813065336),(1275,1107986125593763990),(1276,34088551628819),(1277,34088551653395),(1278,1108003718115508383),(1279,118209782390943),(1280,490947890224078898),(1281,67),(1282,13691822229),(1283,6510305348),(1284,6510305312),(1285,727939572700668332718904606726),(1286,414365254269714452),(1287,1026918033095172228),(1288,463924642386993193),(1289,26391030824985),(1290,9150589481488032718968),(1291,981902380337037398),(1292,55530706247705),(1293,140753663148177),(1294,9445818456959444779153),(1295,6510215200),(1296,876604),(1297,999917878961684551),(1298,884833),(1299,6308716599),(1300,7181475908),(1301,17181311039),(1302,53881573171255),(1303,14942340134597927993410),(1304,401455),(1305,1153050159615271060),(1306,7248584796),(1307,13355319304),(1308,3910970979345934680080),(1309,43985028849689),(1310,17613609726801645310645872814238875652),(1311,69823657410009289765077124),(1312,7181475876),(1313,14610298741271156064322),(1314,56631425687559),(1315,26296571794562482562048004),(1316,30240126869509),(1317,1153054010859307213),(1318,59380540940324),(1319,26296756325061313035649045),(1320,59380540940356),(1321,876638),(1322,17181311086),(1323,32039855025573145724076050),(1324,15053020599040051101762),(1325,13355221000),(1326,55529900974116),(1327,6510207008),(1328,7248535643),(1329,490947890223923237),(1330,8892262985418564313228),(1331,454914694219014180),(1332,56631627497522),(1333,15089828501747556081668),(1334,8892371093253319286929),(1336,999917878961823879),(1337,1837529677708247086),(1338,119988322846223092072783876),(1339,16376045731),(1340,9076798001593969721415),(1341,9076798001593969074199),(1342,609136625549340423124380074134),(1343,12147531873),(1344,1441886),(1345,9999974482),(1346,120407194763404),(1347,609136625549358428175966994566),(1348,999917878961578119),(1349,120960037585041),(1350,8892267488468435869836),(1351,131957436063918),(1352,15089670863666976956420),(1353,6778798157),(1354,144296838723706290810587421937615168020501),(1355,56631426162767),(1356,55531511422981),(1357,16846110911),(1358,136905372786904),(1359,67102983763327300746215558),(1360,17181368479),(1361,972895729294188692),(1362,126457663250569),(1364,131404995559591),(1365,120956547858565),(1366,120957890142341),(1367,122602056810576),(1368,53332622811168),(1370,262470492037476332793527459884),(1371,118757524668551),(1373,712781),(1374,73753367372096930460377261),(1375,1153058410181042407),(1376,756688860038086696),(1377,9003074085041173471396),(1379,84122707042437),(1380,1121526065091354820),(1381,6752265023136403062824),(1382,815243901531111464),(1383,9187519006128649724039),(1385,1121527164602982497),(1386,1153058410180960485),(1387,6778798116),(1388,6913040420),(1389,1053946778892910737),(1391,125906229543045),(1392,6376087572),(1393,9187577552925013500073),(1394,548917),(1395,9445746397715736682641),(1396,1121524411662123108),(1397,1121520017173348568),(1398,118758598451333),(1400,9445818456959444811921),(1401,125906229469332),(1402,9194487876),(1404,74357461301979076927676551),(1405,53332488675383),(1406,633893310382795283698187231382),(1407,1031423831812767891),(1408,1067452079008948356),(1409,1121520012542263444),(1410,9445854496202428293336),(1411,136901345820820),(1412,136904768757913),(1413,53881573138485),(1414,9445854496203099398360),(1415,9076798002144061571207),(1416,8191327264457945718919),(1417,75264192600716641195188359),(1418,1842010185175023622),(1419,9187577559523157352663),(1420,73753035317191154062360708),(1421,8560081976655523029127),(1422,74357129229057803783684231),(1423,4496744501),(1424,1053939081371992223),(1425,9076798003793396162695),(1426,9187586568371612352681),(1427,118759403757718),(1428,936861434247258248),(1429,1085480221950484616),(1430,1121531563320606901),(1431,120958427021465),(1432,3800484172986658979881),(1433,29138736037896),(1434,9076798003793396162710),(1435,1107986124788383891),(1436,84122706968597),(1437,7932955736241568268438),(1438,126457663250599),(1439,1040432131183288470),(1441,1116976830227726456),(1442,1040435979809603750),(1443,5839044630),(1444,71939646596776409689276550),(1445,16175079600),(1446,604186074354943536044875022504),(1447,88859848212345678522023942),(1448,1040457421293019305),(1449,3579091732649788776471),(1450,262463237744553761983627837444),(1451,794684),(1452,981897982155882520),(1453,6174449709),(1454,74357719601440899416244374),(1455,9150593984534481649812),(1456,391858251249369095),(1457,1071983720276615337),(1458,59928753053766),(1459,6494015113553259995281),(1460,6510272534),(1461,6912925718),(1462,7382769751),(1464,6510272532),(1465,134152700993689),(1466,74356907868128918665355417),(1467,125906363785369),(1468,247607956756593339174915981316),(1469,1008926177124515936),(1472,9039706321523815121043),(1473,56628540252207),(1474,999917878961954963),(1475,454892702778335252),(1476,1044931881915957381),(1477,9445746396616157954201),(1478,968389931113570457),(1479,34088551882799),(1480,32039965665502442019020853),(1481,486444290596642869),(1482,5839142991),(1484,8560329705974398263431),(1486,262470492037444807593115566084),(1487,16711950526),(1488,9076622340864583655447),(1490,91816603738182),(1492,1319612968828518444),(1493,454892702644117512),(1494,884827),(1495,968378385771577497),(1496,16577372324),(1498,117661570228361),(1499,9076770979996205498430),(1500,486445391383273513),(1502,6778667028),(1503,55530840563737),(1505,2089330846582459044890558647549956),(1506,274853822140296724579724247084),(1507,6778789975),(1508,123159866179671),(1509,1826926),(1510,69823657410009289765150873),(1511,126457663250575),(1512,13691822217),(1513,140749770719391)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2678449,get4 s2678449 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2678449 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27e2327c5670a65 0x274458a4665822a 0x88a344c45101b2 0x22a432b80330056) (w 0x1b040f886888d83 0x193e28e864e8d13 0x221a133c0ad04cd 0x2b424746c1815a)) (q (w 0x1b16056870c891f 0x22aa2e3c0ad0b8d 0x2b41da470d815a 0x169605685a4876b) (w 0x238238fc0ad12c5 0x2b443a4887815a 0x2286056898290eb 0x5a0a2c0ad0289))) (q (q (w 0x2b415b4017815a 0x76056801c856f 0xae2010c0ad0041 0x2b456d42b9815a) (w 0x23560568a329157 0x2c8242fc0ad10bd 0x2b446b48e1815a 0xf9e1f383bc815b)) (q (w 0x235e45488c501ed 0x86a4a6c00d11bd 0x9c40e5421b8432 0x1774199869692c7) (w 0x258c34186870352 0x1f841008a610f46 0x1c0188469000a 0x96c0f582850f02)))) (q (q (q (w 0x150a0d4c4510432 0x33423d85dd0772 0x14228850f0196 0x6a4018821903d6) (w 0x3406588588353 0x1edc16d87c8850b 0x1a1c203828685b7 0xb6c32d865d0d32)) (q (w 0x34003800101ee 0x11ec06687e2850f 0xa16006828511be 0x1a4c35586550db5) (w 0x9c017880f0d1e 0xa1c00682850006 0x20344a587c8850b 0x132c07382850f6e))) (q (q (w 0x11440d4846b094a 0x86412d800503d6 0x45c1d1847a8353 0x162a143c451050b) (w 0x9cc55a42db8cae 0x199426d862f0c56 0x11ec203828711be 0x7ac12d8451148e)) (q (w 0x6a410c8005001a 0x11a43f0803108d2 0xa244874287870e 0x27442ee88df0616) (w 0x1b340d281ef0dfe 0x132c4ab865f11ae 0x340f584510b16 0x86412d84a5000a))))) (q (q (q (q (w 0x11440d4828708d6 0x6a610c825b09ba 0xb3c143c6031391 0x1cf43db8921101a) (w 0x1422881a90513 0x1f0a0d4c21903d6 0x190c443430b918e 0x150e321871e8a1f)) (q (w 0x29dc5b9874d0f9a 0xc2e08886030616 0xc2c397894b0e71 0x1b43f583be8cbb) (w 0x1ea43a5812702ba 0x11ac25e865d0e5a 0x114426d84dd0402 0x86412d81eb000a))) (q (q (w 0x86c0d4853f01ce 0x261c46282da8403 0x96c10081f11152 0x6a410c8005001a) (w 0x7ac00284510512 0x5c39941a98432 0xc9c1ef819a8403 0xb74093835b0646)) (q (w 0x12f4080830a8437 0x79c09b83228617 0x3f40db821f0e0a 0x2b7c46389070556) (w 0xb74301835b123e 0xc2c39787390e4a 0x9dc555430b8432 0x184133873306ce)))) (q (q (q (w 0x6c414f816f02da 0xd6c19181970336 0x1cb43d4874b024e 0x1a2213bc4bd0616) (w 0x11442c586cd061e 0x136c002800d03d6 0x132c10c825b09ba 0x210423782770512)) (q (w 0x134c0f5800508a2 0x86412d84d70352 0x3dc06685dc8353 0x162c315865f0a46) (w 0x96c228846b0726 0x864002800d03d6 0x1ec213bc8410352 0x282a144c7370222))) (q (q (w 0xa2c31b430b8562 0x28c410f830f851e 0x298c40780810616 0x18da185c62d0b2e) (w 0xd2c12683310b5a 0xc2c31485310376 0x1c06685dd0a32 0x203a003c6cd0dfe)) (q (w 0x9c017873f0a32 0x1aa400380f70002 0x162c34a865f0d72 0x1294006845109ba) (w 0x7ac0d484cb04b6 0x9dc2348219000a 0x1e32886ae8003 0x6a422880011779)))))) (q (q (q (q (q (w 0xbf40db8a408003 0x33639e87b70202 0x8640f580050002 0x6ec52e40018352) (w 0x11ec203838b156a 0x3422881150cca 0x6a4000831f000a 0xc2e10c825b094a)) (q (w 0x34228878105b5 0xc2c10c800504b6 0xf7e0d4839304ee 0x1412d800d05b5) (w 0xe4c13b830b0432 0x101c3c442db8352 0x45c0f7847b0632 0x11441ef852705b6))) (q (q (w 0x418f8005001a 0xb6e10c825b0352 0x342288ab50ce9 0x418f8219000a) (w 0x68405b43df8352 0x1a7451c867f016f 0x19dc05b82b08343 0x344338866b0d4a)) (q (w 0x11ec18881a10672 0xf7c2038403081a 0xb40e088c503d2 0x176428c88df004e) (w 0x14bc3c085970c52 0x1400681eb0a62 0x86412d84a5098e 0xb6c23782770616)))) (q (q (q (w 0xb60d4800108a2 0x3dc23d86c90cb5 0x11bc016802f148e 0x9dc252830b05b6) (w 0x340f5825b08a2 0x418f8219000a 0x7ac00280cd0352 0x28a2000c1a90432)) (q (w 0x7438140058716 0x1caa016c0170042 0x2f4a03bc00100ee 0x3cc23640b78592) (w 0x3461688b60819b 0x190c16489bf0289 0x51600e820081ef 0x167429a41a18042))) (q (q (w 0x5820d4c57503a2 0x167429b41c18212 0x90a0f5c57503a2 0xd9a100c397011e) (w 0x9de247825b90be 0xb6e00b80210dd5 0xdc41b5835510bd 0xf7e2ef885a8617)) (q (w 0x1ea4206c0f30e5d 0x14be5228b4e894b 0x1772298c54503fd 0x6bc181465b859e) (w 0x3cc3dd465d8366 0x3cc39c465f8e82 0x2732338c7b30cd7 0x3fc38341ab8356))))) (q (q (q (q (w 0x44c2c7467581f2 0x1a260b782668d0f 0x241a298c5310bb9 0x224234bc60303aa) (w 0x1aa617e83df039a 0xd7e1b0835f04cd 0x262212dc16f04b5 0xd3446043618bce)) (q (w 0x1ae60b6817e8d5f 0x23c044816d0e65 0xb6a364c15d02fe 0xd5413342db803a) (w 0xcde26383368db7 0x135c24d81c1105d 0x1dc309847309e2 0x7fe14581fe8383))) (q (q (w 0x196a332c8a90cca 0x44440b8287073a 0x199452b846b097a 0x136c073847b1322) (w 0x1d2410d8793050a 0x2aec228807709a6 0x43ca858b0d2a 0x1b41c683be8cb7)) (q (w 0x11d4065815d0cae 0x1e542c5865b0212 0x86c3c9828501ce 0x403b84d30e92) (w 0x205c1ce465b88a2 0x1b5418684c30bba 0xe843cf89ad0f26 0x20bc23b834d0212)))) (q (q (q (w 0x1e6c32d8abb0c72 0x11443ca80e70382 0x264433241c18002 0x1e4c1428657022a) (w 0x1b341e6821b0d26 0x1e5426984db0e92 0xe2c5bb879c8437 0x295a186c45108de)) (q (w 0xc343c981150986 0xe3410d882f08ee 0x704237846d07d6 0x1e5403b8791172a) (w 0xf320e0c00108a2 0x28245588a6b0802 0x135c0a480f109fe 0x135c19b421b86ee))) (q (q (w 0x227426b882f0436 0x295a186cb7108a2 0x3dc3a04337822a 0x196e39b87290e4a) (w 0x1fe2332c2091689 0x2aec26e84db06ee 0x70432d80f101d6 0x29ac2c54693861a)) (q (w 0x1a4c23d8a030dab 0x704228865b01e2 0x1dbc12d4693861a 0x217c48f476f8e9a) (w 0xe2c3aa478182de 0x7343b787810f13 0x2bcc17e817f035e 0x11bc23684bd0382))))))) (q (q (q (q (q (q (w 0x3dc3e6476f88a2 0x1e063b587c30e9a 0x21bc48f82c90de1 0x4143c086970f12) (w 0x11bc3b781c101fa 0x1dbe349830d08a2 0x196a13bc16f04ed 0xc340e0876f0d0e)) (q (w 0x9dc0bf476f8d26 0x1e8e1b382bd0f13 0x65c01e80d70e65 0x1e8c15e82770302) (w 0x1ea4437835b06ce 0x1a4c2368687097a 0x1dbc3b3872d0e96 0xf626981c108a2))) (q (q (w 0xd9c1fe82c70145 0x9dc247878902fa 0xc5c1a8853084ef 0x255c3dc4531862a) (w 0x196c078864d0d7e 0x20bc02983770196 0x114423b86350812 0x32c3b0865a8197)) (q (w 0x32e0e0803d061a 0x28042ee854101b1 0x18d41c8862d066a 0x10241ba80d481b3) (w 0xcdc22884770c6a 0xdd420486cd01b2 0x130c23784770c6a 0x18e4420882f0996)))) (q (q (q (w 0xf406580d588a2 0x2d7c4d58752807b 0x47c09286f08197 0x3dc470823102ba) (w 0xc3617e81d3039a 0x1d7419ac6430521 0xbf40e980cb061a 0x32e26b861308e6)) (q (w 0x40406581af05f9 0x572065c03d0382 0x8aa186c089024a 0xd9c0ae82030412) (w 0x80e1ad81270b02 0x22e425e89430f11 0x195c16c85dd073a 0x47c23d8733004a))) (q (q (w 0x1d9c0a3800d0212 0x80c3d48285061a 0x12f4364422b88a2 0x324326838d08d6) (w 0x8ac0ae808f0e66 0x114410187a9050a 0x1b441868147001a 0x51c006858b1576)) (q (w 0x7043a584dd09b6 0x123a064c0cb007a 0x80e1b58371057a 0xb64115c7e308f5) (w 0xe341c58657022a 0x1ccc024886f0f52 0x2aec23780ff01f2 0x1d2c06480e70b16))))) (q (q (q (q (w 0x70422884db0196 0x32601e8147001a 0xd9a065c3590db5 0x4240ae82fd0462) (w 0x32431c882f069a 0xf408081c1007a 0x20dc11b844c8463 0x18d41a685a706ce)) (q (w 0x11dc1cd87eb0c72 0x1144417810902ba 0x8c40e0803d0192 0xf407380d4807b) (w 0x9c1df403d8192 0x2e72064c38d08de 0x3c432b40d5871a 0x12c1df41c181d6))) (q (q (w 0x1f8a118c3a308f6 0x8de1bb84510986 0x11bc07984cb001d 0x136c01e84510462) (w 0xf0a007c45108d6 0x23ec133423185d2 0x96c0cb428586be 0x65c0d8825a85d3)) (q (w 0x134c093835b1376 0x1d1c287875c84b7 0x7e212dc25b066f 0x21bc33a41f98a46) (w 0x49c309847316be 0x96e26b825b0ea6 0xdd452b82d5046d 0x135c3c042378716)))) (q (q (q (w 0x7e42ee425b84b6 0x18ac5ad82ef068e 0xba20fcc62f1082 0x42436a872906b6) (w 0x134c1c6823708f6 0xdd42288abb09b6 0xcdc01e800f04b6 0x163c08482e885df)) (q (w 0x1cdc3bd875306b6 0x135c269846905de 0x136c0fc800f04b6 0x2aec007837509ba) (w 0x1e12174c451007a 0x33425e87cd0c86 0x96c17487c30e5e 0xf4309845108e6))) (q (q (w 0x99a066c4d709a6 0x5bc0b686eb155a 0xc8c0cd819700c2 0x1d8c25e89af06b6) (w 0x2aec0fc8793024e 0x136c269803d08a2 0x1d24007837509ba 0x3e00080cd00ee)) (q (w 0x3b407a864d12ad 0xd4a03bc46f08d6 0x1aac36686bd01b2 0x1dc1498abb0986) (w 0x11dc02986350812 0x2d52066c45115ca 0x2d6c1c880ed01ea 0xa4c066862f08da)))))) (q (q (q (q (q (w 0x20bc23b863500a6 0xf4228863915ca 0x2cfc3c1400f801e 0x190c05b40cd8366) (w 0x2e240f2823a816f 0x1dc261823681b3 0x1de2288b951576 0x70a0fcc26f0391)) (q (w 0x91c2ee81a71726 0x1a54145834f04a6 0x14c418b83150d1e 0xb4422884750742) (w 0xf320e1c4dd1406 0x45432b80d507ce 0x40e1847b0192 0x3c501845101a2))) (q (q (w 0x32626e84db007a 0x114406880771165 0x3240078a03007a 0x136c26e80d480ef) (w 0x3b450180d108d6 0x3c228807708da 0x293c45940c9807a 0x1dc235846d0192)) (q (w 0xf4501845105a2 0x3dc40e400f801e 0x18d43ac84d71006 0x3c3d085870f0e) (w 0x152c40a40018002 0x16242c381e70412 0x1d9c45b878e801f 0xb74583403d835e)))) (q (q (q (w 0x4dc09887ee80ef 0xf7c1af88288193 0x1dc06482fd039a 0xd042b040d1905a) (w 0x25642ae40f78ae2 0x126457689048387 0x91e093874a846f 0x11da12dc2a512b1)) (q (w 0x86e228882f0436 0x1dc07380d10ebd 0x346073803d01ce 0x1ec4174c6410615) (w 0x8dc58142ef89ae 0x2cfc2af87b4846f 0x574047873305ca 0x1d1411b87b1048e))) (q (q (w 0x9cc003423788a2 0x1ec219bc293048f 0x8dc39682e90436 0x3443de80e705de) (w 0xf600080e7007a 0x1c0a064c0c90ebd 0x1bb4192820915b2 0x6dc305813706be)) (q (w 0x441680c881a3 0x86e16e86a88193 0x2ec411bc1cd0195 0x1fbc10383290646) (w 0x20b4064821b01fa 0x32616e80010f1e 0x32c1b780d1027d 0x1a5c0e682dd08e6))))) (q (q (q (q (w 0x41407e81011386 0x271411b89c281a3 0x180403b8a7701a2 0x2ed412040778192) (w 0x256420e8267057e 0x15c441c87df054a 0xca417185f90646 0x1c43d840c98c16)) (q (w 0x1ef43b3845105d2 0xf6000803d00ee 0x1c8a03bc57111b5 0x4943f740d180fe) (w 0x21ac13b421b823e 0x16c42ae4237905a 0xbbe26687be84ef 0x14542888a4b0872))) (q (q (w 0xe7607388548683 0x1d7c000878f046e 0x2e0418043a38002 0x102617080fd02da) (w 0x1d7a23ac4e90f7d 0x23c3f7447b8002 0x119c080830d02ba 0x132c261822a8a63)) (q (w 0x39c167884108a2 0x75430182fd05fe 0xe8c50180011026 0x1d7c29887428457) (w 0x1f3c11581090226 0x41d18813007a 0xe8e08f86fc8457 0x14c62bc863d0c45)))) (q (q (q (w 0x4242c0cb6b1031 0x59411a861f0c0e 0x14c4300810102c2 0x162e11589810932) (w 0x162c01e8bc70f85 0x1c1c08f84088cb7 0x74c0808753061a 0x1a1e2638afa8813)) (q (w 0x196c2c589810812 0x40457987c48813 0x1bb408f87548b17 0x2bb40808af30cb7) (w 0x40424c8b03156e 0x23c2e3861a8d1f 0x266418187070bde 0x15dc0ea8467061a))) (q (q (w 0x40430087ff0ea6 0xf42c5868f0d0e 0x1ffa204c4090456 0x240423744678d0e) (w 0xe761ce82fc8b17 0x1ce42e3c3a11251 0x11441ce87c51016 0x236a1cec409007a)) (q (w 0x1a4e2b8868f8c82 0xe761158601073a 0x200234ac57910c5 0x114434387370b8e) (w 0x187c2bc85710f9a 0x11cc1ce849d0b8f 0x10241158601007a 0x2b6439d439d9762)))))))) (q (q (q (q (q (q (q (w 0x1aa408985808d53 0x1aa60e083cc8b03 0x8ac30086930b01 0x6dc01e87cd0812) (w 0x1a3c405439d873a 0x1804228899115d2 0x16063e287390226 0x180401e8695073a)) (q (w 0xf7a1cec4090456 0xe2c228846f01ce 0x1a4e0898b6a8d1f 0xf42c0868f0739) (w 0x171a1cec4090456 0x8ac300803d0d1e 0x1024239839d093a 0x119e23387c48b03))) (q (q (w 0xe7601e839d0b02 0x2da22c0c6071649 0x1144f245c78226 0x2362347c5390a6a) (w 0x2bcc34785eb0c82 0x1a560ea85770c02 0x17ac2f7868f0605 0x187c34a849c8bd7)) (q (w 0xe742bb81d50bd6 0x1024115860108e6 0xb7c0e682668457 0x1cca1cec30105fa) (w 0x123c1b54409823e 0x79235ec2bd0d2b 0x90413a80f70022 0x1afe2f185df047e)))) (q (q (q (w 0x1b2626684cf0041 0x1eea36ac6870f61 0x1ea436a822b066a 0x1efa01ec22b007a) (w 0xe5c386422b82e2 0xe9c26e84768dab 0x1d1624c85308db7 0x1a3a177c4cf05dd)) (q (w 0x5123b7caf3132e 0x54a0a2c4cd0d92 0x82407b478180e6 0x2b61af80ac81ef) (w 0xe8a3c2c0331109 0x79c18b43a3824a 0x2b415e83668f47 0x190c41240ad86b6))) (q (q (w 0x201a3dcc0011012 0x1fae32087e38c7e 0x130c33347b98f72 0x15dc4bc47f98996) (w 0x149e293846e901f 0x205e3dc810916d1 0x11442398a8316bd 0x1ee43a184c709e2)) (q (w 0xf449688170002 0x160c2cc48178f72 0x20de093875c8b07 0x1d7431f878d0159) (w 0x205c31f8741106e 0x20dc34387cc906f 0x24b440b863f0f72 0x1e2a3dcc7b9007a))))) (q (q (q (q (w 0x1d7a3c5c85f06ca 0x1ee43c783710d7a 0x10fc28b46bd8002 0x13a43df82ef102f) (w 0xd063af834109c6 0x1c9a07bc60b01ed 0x188a41bc5770bfe 0x8bc19448558ae2)) (q (w 0x3dc4c986be90b3 0x1dc2f1860b0412 0x23d235fc8370ae2 0x1e0c174485b8aee) (w 0x179c42c48639002 0x2c2424c861d02c6 0x1ca417448598c16 0x21665b5810910b2))) (q (q (w 0x216642c877b0615 0x11cc42c86bf10c5 0x80c3ab485985d6 0x123c4c448638f06) (w 0x1c941b882bd10be 0x2c2439485e70bc2 0x1d4a435c0770ae2 0x22763bd88858406)) (q (w 0x58a431c86310d6 0x29a2435c49915ea 0x21ac39782d108a2 0x4241d0838b10b2) (w 0xf444e886316d6 0x114445d86bd0f72 0x6bc0d8823a90b3 0x21ae5c481e490c7)))) (q (q (q (w 0x216601e84bf10b1 0xba244ec7b90521 0x15dc40842e98efe 0x1d0458488069153) (w 0x1af442c889d1152 0x1f143bf830a9153 0x22dc41b87cc916f 0x216435e87b90d0e)) (q (w 0xc5244ec8a9113a 0x22a61688113133e 0xba63ff82e90f8a 0x127419a88a90f99) (w 0xba42bb88370c46 0x216435e87b908e6 0x24b401e889d028e 0x2342174c03d113a))) (q (q (w 0x7ec5aa4335836e 0x1ee65d481c88d7b 0x99a115c22b032d 0xcb42fc82e304ee) (w 0xf0242cc60f06be 0x126428a489d886a 0x14f60de853c9153 0x89a08bc1170751)) (q (w 0x10d44ce43a98556 0xc860ce8320916f 0x1dfc38d88a10ea9 0x235e07987749177) (w 0x3523b4c0f30ed1 0x262415c40d586ea 0x1942b0437586da 0x237e1718b4491b7)))))) (q (q (q (q (q (w 0x21e643c885f0481 0x23ee3c7871f0ebd 0x277a0e1c1c30ac1 0x7e4419490586ae) (w 0x13a457e490f9236 0x1dbe0ea876e9253 0x14d24a1c60f16b9 0x2b0a4b1cb4d04ea)) (q (w 0xd7c36249798ace 0x261e0dc82f49307 0x38e07184b708c5 0xe8a25bc0750449) (w 0x17fc58243a3824e 0x23fe30788fe9323 0x29f21bcc379139d 0x19741ce49958c1a))) (q (q (w 0x19762738bcc873b 0x1dba2f5c5df0bd5 0x7dc428476f8c06 0x1b4e0df86d290a3) (w 0x1ae232ec4950cb9 0x1edc01e46b981f2 0x11d627184749333 0xbe24cec171032d)) (q (w 0x22c0af41bd837a 0x11d621f847482bf 0xe5a4cfc16d02f9 0x49420449ab87e2) (w 0x26fe16a82f88813 0x270e0d981b10651 0x3124c1c60f1306 0x273e054819b082a)))) (q (q (q (w 0x82429f80cd0191 0x3dc03387de8193 0xdfc3ef40cd8ae2 0xe3c43940f78706) (w 0xcb20e2c1c50dc6 0xb4c17b438f85c6 0x15942fc8b4485a7 0x18e41cd85a7069a)) (q (w 0x21ce307847d0c6a 0x6624efc56f0f75 0x105c20a82a90d12 0x1a2603383228553) (w 0x1d32492c64b1249 0x7a446049e58226 0x109403549f986a2 0x29ca035c3b10aca))) (q (q (w 0x32c36243b18d3e 0x282e281819a9403 0x256a4a3c593128d 0xb44398495b85a2) (w 0x28ce2eb84769453 0x66a520c1131451 0x29c4e78193096a 0x273e0e682fe896b)) (q (w 0x24da523c1130e49 0x1a7249bc1f10742 0xa3c3334a4f869e 0xaee15d8266851f) (w 0x22aa52bca770ecd 0x2140ae4a5d84b2 0x18d414985ac94c7 0xd6c52e86c494d3))))) (q (q (q (q (w 0x6c45b3802294bb 0x7c00a801b035e 0x98608a826094d7 0x21e643c835511bd) (w 0x2f0a46fc3a111ed 0x13423bcc3a10ef2 0xfcc2828a6f8962 0x29ce063818502fa)) (q (w 0x1f8253ec1bf15ad 0x21f43744a83898e 0x5844bb816301f2 0x2a0c4018495025e) (w 0x2a9e20f819a90fb 0x152a43ec87d0f91 0x1d622a5c5890b0e 0x16bc4dc4aab8276))) (q (q (w 0x2ab632185129373 0x1b92558c5e5090d 0xf2426f83530d86 0x294c1e5824f04a2) (w 0x93e27885870c6e 0xd343ac813b064d 0xb7430885870c6e 0x161c2a442518fee)) (q (w 0x3c4dd43c98b12 0x248a007c7590276 0x238c27b854981e6 0x1284244458994a6) (w 0x3c3d085890736 0x294c26987590276 0x1edc401873d0c26 0x1fdc43e824f04a2)))) (q (q (q (w 0x15243d0400f8f92 0xb8c45545898f6e 0x1d6438e835b064e 0x1e1c5558589033a) (w 0x4ec05645898c22 0x20842c487590f0e 0x162644f846c815b 0x200c128800f0159)) (q (w 0x1fdc43e873d049e 0x7a451e400f8f92 0x2a5c2018a32815b 0x123427683b6849f) (w 0x255449842518916 0x158419485af0906 0x276418b45af8aba 0xb4407480ef015a))) (q (q (w 0xd862f083608d87 0x15742ad80690425 0x1b961c6846e80d3 0xf0238ecb0f076d) (w 0x172243ec15514f6 0xbdc025807905a2 0x2772025c15102ae 0x24c12045c98bbe)) (q (w 0x18445ba489f9712 0x121c2fb856493bb 0x13945734a338c1a 0x29ee1638370947b) (w 0x1eba54bc5df1561 0x213a01ec7b7007a 0xd244c3484f86b6 0x17bc2fd8486930f))))))) (q (q (q (q (q (q (w 0xdfc1c084869557 0x2ace2b485389563 0x83436282a51285 0x12644bf4ab984aa) (w 0x2b0e31f88869577 0x1afa09fc0d7027d 0x219a35fc571138e 0x124c2984ac58c7e)) (q (w 0x22b601d88ac8a63 0x2b461e783f10b6d 0x2ef256cc21d0f31 0x158253eca7d0bae) (w 0x2c3256dc1b1036a 0x2c0446e4add8c7a 0x2b9e2b985ff0a72 0x218a47ac57311e9))) (q (q (w 0x9b410f4ae98592 0xf9a0ddc1bb149a 0xd0c26f43e787d6 0x3b407a88708687) (w 0x101c333487185a2 0x2f607680bc949b 0x3b407a83a50c99 0x28bc1c38471077a)) (q (w 0x1a7434f8a5909f6 0x2bbe3c387710d36 0x8c621a82310e51 0x2bd60fd83a50a9d) (w 0x2bde23880e70461 0x3b6076845508d9 0x135457a8af701aa 0x10d43c384fb0c66)))) (q (q (q (w 0x1f9413782f88c67 0x18cc25e818501ce 0x8c051843515de 0x66c054834f06a2) (w 0x5400f825709da 0x95e1a682d10036 0x95c1f084eb1339 0xf6c3334257869a)) (q (w 0x1e1c3b885d708a6 0xbe4198826f00e2 0x8a319c2d10fca 0x12f423482311516) (w 0x39c00d8015003e 0x10d4557819a88d3 0x5400f8023015e 0xd9a12ec25d0036))) (q (q (w 0x9743788a8b8596 0x18cc1e7834d08d2 0x1ca4423825707c6 0x6c00f80150dee) (w 0x107c1db42578e8e 0x139c0cd825d8912 0x892234c01b092a 0x95c3bd46338556)) (q (w 0x1d1c29f834d08d2 0x211c00d801f0dee 0x1e3212bc729002a 0x2abe1b384698592) (w 0xedc310889d0ef5 0x2abc0c684890736 0x1b400d853f02f6 0x6520bdc72902c6))))) (q (q (q (q (w 0x6362448a9f083e 0x1dec21a8a2715dd 0x9bc0c684d309ce 0xb440bd87e505f2) (w 0x211c3a386f703ee 0x7c00d80230e52 0x11a411c417b802a 0x6c40d7817b02b6)) (q (w 0x28b4328417b8e52 0xe2c0e483790d06 0x8c4137838d070e 0xf042a287e505f2) (w 0x1254036877b086a 0x8c0bd816102ba 0x7dc0fd82d10f0e 0x1ca442386f70ec6))) (q (q (w 0x8e00f801b002a 0x8c05982c714d5 0x23043b181fb10e2 0x1ca43b8825706c6) (w 0x19344ab846c8047 0x1dc458180e70dca 0x45422881170f0e 0x8c3948b6b0212)) (q (w 0x454343877a822b 0x8c000878f0046 0x45620983b68047 0x1d3a08bc3a30e9d) (w 0x6c00a801f06b6 0x5ec08b832282f7 0x5400f80230dfa 0x8e39481b10036)))) (q (q (q (w 0x543948001108d 0x1dfc3018a56822f 0x2c9a0bdc76714fe 0x45c0bd877b092a) (w 0x1ca43b380010dee 0x8c00f801b002a 0x1e3c3008a76822f 0x8e0118767022e)) (q (w 0x211c24441178712 0x7c26984dd0dee 0x18d20bdc01b002a 0x5ec31a418d89ba) (w 0x16a40c686f7092a 0x7c08b877b076e 0x14fc394801b002a 0x1732011c02307fe))) (q (q (w 0x1d3a08bc1b5035e 0x43f7417b8276 0x6d60798a7c831b 0x1ca20fdc3f30a21) (w 0x54a118c1af1302 0xd6c1964257809a 0x1d3c1d1c6110276 0x4a443d44698dfa)) (q (w 0x17363a78545892a 0xe041bf88470921 0xa842da462188e6 0xdc23b8c5610ab6) (w 0x9e23c3c36b10ea 0x450b427584ea 0x21ee2708b0e84f3 0x2276090812b0ded)))))) (q (q (q (q (q (w 0x1de250bc0e90c95 0x13123bcc07900e6 0xeb44dc44c5885e 0x29ae31f88f49373) (w 0x13ac59a4a778c16 0x22441718266955f 0x156c21084869123 0x20c43e4aef8c1a)) (q (w 0x236e46d8a8690fb 0x242630683ad1211 0x1f6a458c0731161 0x3740be4af58a3a) (w 0x12c40bc40dd81ae 0x2bee1a380ac95ef 0x2bf61b582b90c89 0x143621c863d0a19))) (q (q (w 0x2ace2ff851d1565 0xf92580c4970be5 0x29444c84b5052e 0x9ac13482fa87cb) (w 0x10541f981a084d7 0x10fc41d4415895a 0x51225ac5110a2e 0x12d444cc43f0872)) (q (w 0x133c41d4b058932 0x126425a8b051152 0x20ee094874a896b 0x1eea582c4cf0341) (w 0x160225ac641096a 0x25644a14b0d892e 0x2ac2587c4831572 0x2ac651f81390266)))) (q (q (q (w 0x2c5621c843f0341 0x259c52581450a21 0x145c2708b149643 0x13845824b158a22) (w 0x2c164b38b21162a 0x2c1258ac5ff1095 0x2c163dd84930c82 0x1e4449b850f0f51)) (q (w 0x1eec25a872d0ece 0x2c143d787b51332 0x12d400087bc896b 0x266615e81e4896b) (w 0x22b2582c41f179d 0x75c29a853907ee 0x2c9616b80ac915b 0x2c9e1a78351000d))) (q (q (w 0x186631f85730c31 0x187a39fc73f06f1 0x187e30380e10bc6 0x3624fec60b13f9) (w 0x15e431140d984aa 0x1c7c3a54b418c7e 0x1ef431f8b458ece 0x17fc56a4b4f8f76)) (q (w 0x2d562d3863495ab 0xd563088355071d 0x26e21c7c2e701c9 0x166c32749b98c1a) (w 0x4ec308849096bb 0x1e4039864c96c3 0x2dbe00087ae96cf 0x21439984090aad))))) (q (q (q (q (w 0x1d2c20a80bf0116 0x102609d8196817f 0x111c2abc3d909a1 0x24240a2444787e6) (w 0x4ec1b480de828b 0x156c24487b30ad6 0x105c20988b91466 0x113c2fb845d0342)) (q (w 0x111c2848505028a 0xfcc20a84bd0c1a 0x226406fc74b16de 0x1e442b387e6828b) (w 0x2ac42c9838511fa 0x1d2c31583bd11c6 0x121c1cd883b0e5a 0x105e3068767166a))) (q (q (w 0x5f407c80ff07b9 0x12440ca83b30176 0x18343b3874b0252 0x12bc20b84a10962) (w 0x10a425e841501be 0x13441ec84490c26 0x1eba06fc14507e6 0x12f421480df1282)) (q (w 0x65206fc1450f62 0x51608a8067014a 0x5f459380e71419 0x18bc315809904e6) (w 0x4cc09c87a907ba 0x5142448b610212 0x68425884af0942 0x674388874b087a)))) (q (q (q (w 0x10543b387b7028e 0x1404278861307e6 0x105e25e842901be 0x1aac073838708e1) (w 0x122405d84d914e6 0x4a40a28679032a 0x1edc3d5874b033e 0x2cc06f8415097a)) (q (w 0x12c4251872d017e 0xb2c1f9843d0342 0x12f4214850109f6 0x155c22440bb882e) (w 0x2ee1f984f10176 0x142420a85051641 0x2dbc3dd80bb0f62 0x167432740bb969e))) (q (q (w 0x17ec18e8490817f 0x5161c388ee81bf 0x18e21f9c5671371 0x13c1d5441594d2) (w 0x13ea20bc3bd0786 0x18d221ec4d90856 0x18bc198862b066e 0x266411f43378c72)) (q (w 0xde423544478482 0x354235444981e2 0x2840c284bd087a 0xd3424789db13f6) (w 0xe8c08387a90336 0x122c0d085fb089e 0x12400c87b71646 0x443b38a71028e))))))))) (q (q (q (q (q (q (q (q (w 0x18e2448063075e 0x184417281350651 0x121e16580c6875f 0xa3a257c613169d) (w 0x18dc18a831905ae 0xa3e19b84d5156a 0xeda258c3db0c6d 0xd6c4378209154e)) (q (w 0xa8c05845059376 0xa8e15285b48163 0x10602083f9072d 0x58a1fcc0ef142d) (w 0x100412745098252 0x106c552848c849f 0x3bc01488608837 0xd5c34047e79272))) (q (q (w 0x12140c94357856e 0x1a063878152890b 0x17ec1cd8ba513e1 0x20ee09d848b0912) (w 0x11f423b85d70a5d 0xa64152832c88ef 0x231a196c60f041a 0x24c2297c60301b6)) (q (w 0x35c4d6486f826a 0x14bc2fe833f118e 0x180c16e851d0c1e 0x76c07e8304867f) (w 0x180c16e820d04ce 0xca2297c33f003e 0x183c29782dd01ae 0x180c0ed83049133)))) (q (q (q (w 0x99c437832c91df 0x157420e889911de 0x7c19f852f0fb6 0xb7428e860f0032) (w 0x77c34789a68033 0xdfa19fc603065b 0x6c4108832d865a 0x1474307855d0ab6)) (q (w 0x14be00c860305ba 0x183c10889550fb5 0x632437c2dd0a3a 0x1dc429985b9138e) (w 0xdfc1eb86f706fa 0x180c28e860f10de 0x147419f852f0032 0x2e845a3418d85ba))) (q (q (w 0x1ddc56d839b0c6e 0x14bc2d3818d0362 0x2af20c6c2dd0c1e 0xecc3eb433f8c06) (w 0x27bc182452f8c1e 0xc16301837d008a 0x134c31086490e09 0x6dc0ef86eb0c6a)) (q (w 0x79c2d383050a72 0x15845a8855b15b6 0x6430182dd0c1e 0xc1628e818d0a5e) (w 0x6430182dd0659 0x634182851d0a5e 0x6bc08b8b188033 0x180c28e8019002a))))) (q (q (q (q (w 0x189c1ec85b48033 0x180c48980ca831b 0x642b3878d060b 0xb743078211064a) (w 0x16e609589a4865b 0x159c3c683051359 0x272c37846218032 0x252c196862101ae)) (q (w 0x642b3860305ba 0xcb608286f08033 0xcb2310c13d1349 0x2dbc3de432d81fa) (w 0x256412f86268c93 0x114c26184aa8faf 0x21be17188748957 0x13ba123c331048d))) (q (q (w 0x298a277c3cf07a6 0x7fc18b4899824a 0x112423841ff862a 0x18ac1f48b648893) (w 0xa4c31a43e787ce 0x244e0b7819891df 0x2c0249ccae90f19 0x4bc44e49418c12)) (q (w 0x252e30589f6913b 0x21ea427c13b109d 0x17fc30c487b88ba 0x25562f082628c33) (w 0x2ac24ccc3ad15dd 0x4ac19e49a78c1a 0xcf61ad84088257 0xec2123c585048d)))) (q (q (q (w 0x49c52e43b18b0e 0xfde1fb8ad08813 0xaa2426c38b1099 0x3d437242a98832) (w 0x16be30785ae8833 0x21c2372c0830ef1 0x8040f54779801a 0x32c33241eb83a2)) (q (w 0x157414b80688403 0xb940ba42978b9e 0x19962668aac82eb 0x1f2e49087cb0bb9) (w 0xd2431682711169 0xe044ee86fc90e3 0x10e445249ad86fe 0x43c0e049b9887e))) (q (q (w 0x9924ddc15702aa 0x1e403986570382 0x10141d842659376 0x18d427d89530526) (w 0x4b438346578c72 0xcc418a49bb8246 0x40c17e43338666 0x123c04d818093bb)) (q (w 0x7544d5829693e3 0x25e428e860d03be 0x27de30185670c9e 0x25924fdc573162d) (w 0xd0a0fdc4e703f6 0x100c31a4a0d95c2 0x6a41334405880a 0x153a0d4c5f905c6)))))) (q (q (q (q (q (w 0x2a5a149c28b0526 0x21d417e454f8e3a 0x1c765cf837104c6 0x136e26d84dd01a9) (w 0x12ea50bc9310ee1 0x8242d744bb82e2 0xf3c00886d49467 0x297628e8771150e)) (q (w 0xf3c1ec84d102fd 0x298e4988a8682ff 0x22aa534c63f0e3d 0x13bc0cd48ab84c6) (w 0x12445b088da89df 0x29c622e860d09d6 0x11b4229845501a9 0x76c2474a7388e2))) (q (q (w 0xb744464a9785fa 0xdc415c87fa911b 0x1904290877704c6 0x12740da87af0c02) (w 0x98e0a3849f0432 0x2a9626184cb0ba5 0x1c7630086410e39 0x2a9e0db84bd1099)) (q (w 0x86429082fd139a 0x2ac607987af01ce 0x10a428b86430ff5 0xe2c23884bd1432) (w 0x1ebc290821d0fe2 0x1cfa131c263036a 0x98a39fc5d71526 0x19a408d42639562)))) (q (q (q (w 0x114c22a83cd156a 0x82443c4ab18bb6 0x248c27c833690f3 0xefc348803108ee) (w 0x10bc37286d11196 0x115c5a98113049e 0x135c413847d0bae 0xe8439687ab0f6e)) (q (w 0x11f60008b4e88ef 0x27ea15dc2c50575 0x17942a746918bfe 0x1b962ff8ae28a9f) (w 0x155a465c3fd02f9 0x17645084557879e 0x2eb2508c73113f7 0x1bd637a83cd0b32))) (q (q (w 0x91e31582470c5d 0x11f43d789a30e95 0x179c0d449a38412 0x21642f380be8353) (w 0xe143a5813b0746 0x2bd41cd8083077e 0x1ecc2b387910ece 0x2d340ee8978817f)) (q (w 0x179422f859b0e66 0xfcc5388b610342 0x1d2c28e85670a5e 0x2fc2ac863509a6) (w 0x257a05fc5a70f66 0xd34269874b0276 0x169c05f86370c6a 0x2fe4d1847d0f5e))))) (q (q (q (q (w 0x72c34584050de9 0xefc1348387071a 0xe6c111822511c6 0x159c2ae855b03ce) (w 0x147405f80830f76 0x183c3d587b70f66 0x10da05fc9a30f22 0x55411284f7016a)) (q (w 0x10541d5805300aa 0x1a6437f86c70db2 0x23dc20086cd0da2 0xe2c0418a190982) (w 0x14fc3d587b7063e 0x11f44d18791017e 0xb942698804817f 0x4ac4bb8733147e))) (q (q (w 0x1254097860f0ece 0x1ec405f872d02ab 0x68625787bd16de 0x22dc38884090e95) (w 0x684396876711fa 0x10241f741cb817e 0x2e34191819b0422 0x954269874b06b6)) (q (w 0x1cb43b3812f1402 0x2d542e741dd817e 0x1eec2b3859d0586 0x28040ee89e30852) (w 0x1d9c0e58649025e 0x12bc0d080bf0e5a 0x135c4b987648343 0x169c4ef89428397)))) (q (q (q (w 0x4bc191834d0c6e 0x2fc39681cb0f5e 0x6860d087910412 0x1cb40d081550f61) (w 0x2fe2578649017e 0x4620aac0ff02bd 0x209c334805108b2 0x10bc27b83cd12ba)) (q (w 0x132435184fa8233 0x2d845c684a082bf 0x2941db84890343 0x1ebc09d819b0152) (w 0x134c21a871109ae 0x2fc26384fd0a02 0x1d2c1ad84af09e2 0x18428282148397))) (q (q (w 0x2e3419189af0922 0x4ec1ad819b0c22 0x1284031825c83bb 0x12bc0cd81dd0e5a) (w 0x18441ad84f1017e 0x1edc19b40638276 0x18e3a5806309a6 0x115c08c814708ed)) (q (w 0x13ec4138835049e 0x1ed418487ab0f6e 0x18c3d781cb017e 0x131c03187af09ae) (w 0x1ebc05f84b480c7 0x46603187b10c22 0x106a0e5c2ab1425 0x58c4bb873301b6))))))) (q (q (q (q (q (q (w 0x1254097812b02c2 0x28ea05fc7b1017e 0x79c1aa41dd870e 0xdb415582b9044a) (w 0x2dc09d87910106 0x190c3b3874b06b6 0x1ebc05f872d0f62 0x1eec031811908fa)) (q (w 0x225c55888b880c7 0x1ec4a68470816f 0xf9c22a83c3009e 0x2dc0a2842f070e) (w 0x2c9c48e89db0f56 0x18bc31582730f6e 0x11cc03187a9098e 0x2764147407b8f62))) (q (q (w 0x18c3d487ab0da2 0x2a643db833709aa 0x136426a87ab112e 0x2fe26387b7066e) (w 0x176c2388b2713d9 0x1edc26288bf07da 0x9cc26380630f52 0x18ac13980bf0233)) (q (w 0x1e4403d84c70c5e 0x1ee25786490f62 0x6ea127c387116d 0xd4412341bb83e2) (w 0x97603187a9098e 0xc7c05bc0bf016d 0x1eac3db85750f66 0x9cc21e847300f6)))) (q (q (q (w 0x1ea43d8862f0c56 0x1edc05b40bf80c6 0x9cc21e84730f56 0x18c3d4862f0c56) (w 0xf8c0f5878880c7 0x1ecc238872d01ce 0x18c18f83870232 0xb2405f85cf0176)) (q (w 0x18ac2c9807b0ece 0x169c3d8874b0c5e 0x1ec44ed86370f76 0x18c12e87b080c7) (w 0x1ea031c7b1098e 0x1e0201ec063007a 0x1ee5398063821e 0xf601e86431689))) (q (q (w 0x1eea05bc37908dd 0x3ec583403d807a 0xfac48140bb85c2 0x14742b3833e817f) (w 0x7ae092865a8233 0x5b413383e50dd9 0x7ac3bf819302de 0x1dfc247425d8136)) (q (w 0x138c27488a4851f 0x13b427588a4867f 0x19415480c486ab 0xd5a032c6ed00b2) (w 0x20bc08483670172 0x26c3bf835f09a6 0x1f1404e83550fe6 0x2741aa87f30ec2))))) (q (q (q (q (w 0x21437640b989a6 0xcfc0c9825d02da 0x1ce40f5809d06aa 0xe3a062c0990172) (w 0x99c37684b301f2 0x29c052818b114a 0x27404d877f0152 0x26405c873903d6)) (q (w 0x2e424780c48173 0x229205cc09b0efe 0x5c40b682b700ca 0x2740cc89130336) (w 0x26c24780b90132 0xb9c4c440658efe 0x229413386ed0c4a 0x19405480a7014a))) (q (q (w 0x27404d877f091e 0x23ac14040658132 0xd6c3e2891b036e 0x1ce403284bd0582) (w 0x27c407e803d01f2 0x5f40b6877f051e 0x195a053c16d00ca 0x114c31783490fb2)) (q (w 0xd9c15b832f08da 0x229436483e30ffe 0xf407384d30152 0x65c0c984bd095a) (w 0x3740c0884502fa 0x1943bf816d014e 0x5bc1478192814f 0x21406082bb058a)))) (q (q (q (w 0x294032877f03d6 0x11b2054c0a70dda 0xbac26380a90ce2 0x2e616580c28153) (w 0x204405487ff088a 0x29c37680a500ca 0x204422180b88153 0x1fcc1aa80a500ca)) (q (w 0x29c37680a908a2 0x2a616c8b2480cb 0x1bc205cc11f0de1 0x1d72062c30101f6) (w 0x2da43fd40dd9296 0x42406e40fd900e 0x20ac03e8a3881bb 0x88c2c2826d13f2))) (q (q (w 0x6fc5dc8b3112b6 0x17841ba407d83e2 0x16f44b141818bce 0x85e14e821683d7) (w 0x88a12ec9530761 0x43c29e88610296 0x2304514834f0216 0x138c25d426d83e2)) (q (w 0x7dc4288294851f 0x7de1a8828d0b56 0x18ba146c7e713b1 0xa2c35e4295868e) (w 0xa2e168883f062e 0x74c5af830d0171 0x108c0c940b985fa 0x4d43784193832e)))))) (q (q (q (q (q (w 0x1fe423642a9827a 0x145425685168577 0xb6607988f2858b 0x18b2162c2c507c1) (w 0x1d6c1d842e78b26 0x2fc2298896865f 0x9cc0df846d08e2 0xcfe315862f11e6)) (q (w 0x49c4c182c306cd 0x9c417d435586b6 0x2772138c3490c5a 0x26842e841d983b2) (w 0xdd62648bc486af 0x18e4129c2531219 0xf9631f85b48757 0x220a1f5c6410f85))) (q (q (w 0x2d321f6c7c30bfe 0x168c1cb853503be 0x83c49883cf0e1a 0x1a42ae855b04aa) (w 0x19c0cd420f8a3a 0xa8c2b182a70813 0x297420e89590e9a 0xfb41078ad50a06)) (q (w 0x124c2b485ff0c0e 0x216a107c97b0f86 0x83e107860707d6 0x1f3431f860710b5) (w 0xf942ea85b487d7 0x9541cb83cf07e2 0x23744b18b4d008e 0x23b447583ed8bfe)))) (q (q (q (w 0x83c07085ff098e 0xfc61f585690a3a 0xa8c153819b0e99 0x210c240848312b2) (w 0x181c46c863f14ba 0x83c07084f10bfe 0x125c1f885690a3a 0x1f02153c3eb12f6)) (q (w 0x3842d382a716da 0x83e2b4851d041e 0x170443181a91465 0x14742b488ff106e) (w 0x8443448ace8353 0x32606680c8854f 0x3221f5c5a31699 0x8243728b51161e))) (q (q (w 0x2c3a1f8c5690a3a 0x6a437244239552 0x10de53b820e8353 0x24c222bc49710c9) (w 0x2c3c4984459854e 0x16cc15288af054e 0x1474070897b041a 0x36c0bf420d8ad2)) (q (w 0x51c473897a81b7 0x4c0bc818282ff 0x1b540208a0513fa 0x134412c817f01be) (w 0x10842b083eb0e1a 0xf944ac83cf07b2 0x642ff8607041a 0x15a428e80e109e2))))) (q (q (q (q (w 0x5fe1078ad5086e 0x17fc22b89fd0e49 0x38c06d41838ad2 0x6342fe818308c6) (w 0xf3c1ec83eb04b2 0x6430389a907ca 0x147407083f109e2 0x36e2ff856915aa)) (q (w 0x7841e78011142d 0x2b24559870d04fa 0x15a428e85ff0c0e 0x158418e815c81c7) (w 0xec1f5825512b2 0x17fc3038395008a 0x15a428e80e10032 0x2ae42da404587e2))) (q (q (w 0x11436a87d3079e 0x13c400c849d01c6 0x3841f8897b0f1a 0x36c2ff85690a3a) (w 0x1dc421080de808b 0x36c02284230ac2 0x10dc4bd83f102fe 0x15a428e860701c2)) (q (w 0x13440c24045841e 0x1041e783d9140a 0xa8c22c877081b7 0x15a428e860701b6) (w 0x37e56a864114ee 0x19d449885570309 0x37c2ae855b0422 0x1cdc24b80e30082)))) (q (q (q (w 0x642b4851d0c0e 0x2b54320897b14ee 0x51c24e897a81bf 0x38e56a864101be) (w 0x1dc20bfc38514b5 0x1474303817f01b6 0x15a43cd808314ee 0x36e56a864101be)) (q (w 0xf3c50084830ee1 0x2b24559870d04fa 0x1e344bd80e301b6 0x14742ff860714ee) (w 0x10742b140db8ad2 0x11406d820e81bf 0x2d8c0d483f0808b 0x1572022c20f008a))) (q (q (w 0x178c2e487df04b6 0x36e10485710c0e 0x17e43ef84830191 0x82430383250646) (w 0x1e2a064c57110ca 0x1c9c104878d0c0e 0x30a071c57101b6 0xe740f2417f84f6)) (q (w 0x24c07b80d702fe 0x2e2411d824100b2 0x2a3c104878d01c6 0x17e459f82a3084a) (w 0x32415289590fbe 0x1662b8804501b6 0x16406bc15910f1 0x25643ef85f9167e)))))))) (q (q (q (q (q (q (q (w 0x3242b88865054a 0x5fc100405981b6 0x35c071823b113e 0x107c20982090f1a) (w 0x36c43284831262 0x250c41c80670ae2 0x15c4104805910ee 0x12942c540598f9a)) (q (w 0x3263e289010cb2 0xb3206bc1b50e5d 0x261206dc3711292 0x187406d80cb0bce) (w 0x1e3430386411292 0x19743ae408b8116 0x22c37840db8f1a 0x2c0c55b81650242))) (q (q (w 0x114423780e7137a 0x1d0424c80db0ff6 0x204401e81b50716 0x4dc4d2408b8f4a) (w 0x1d7438a88690de2 0x114045860105ba 0x231a045c7cd00b2 0xb742dc80c50206)) (q (w 0x201a062c7410c02 0x31606287a5043a 0x11cc16e80dd01f9 0x6fc42640c5818a) (w 0x2044071c4c701bb 0x31401e87a5100e 0x11402c87cd0116 0x22e10e803c80b3)))) (q (q (q (w 0x6d43ff40c5836a 0x1dec561805881ef 0x10e42d240fd8f86 0x143a090c563079e) (w 0x4820bfc059002a 0x5a06fc63d01be 0x50a090c4cf099a 0x4c3008615162e)) (q (w 0x35c01e41838022 0x144421c812081af 0x37c06b833b1152 0x60c44185e3150e) (w 0x18f4022817f0f8a 0x4430380590ada 0x12fc3cc40d78432 0x124c35f879d0e56))) (q (q (w 0x271c01e8abb12fe 0x35c2b6863d008a 0x14c40a1412180b2 0x35c09087930e8a) (w 0x4e008801300b2 0x50206bc06701bd 0x16431e876b0e3e 0x4cc3a640df81fa)) (q (w 0x2c5c2f18b130dfa 0x1642b6801301be 0x10e445440df81fa 0xdfc0918a630676) (w 0x2b742f188db00ce 0x1dac06f87450932 0x16431e856d0c0e 0x1c1206fc0fd0026))))) (q (q (q (q (w 0x23e43a4412191a6 0x23e437641418eaa 0x4840a081311596 0x3343ed81e70422) (w 0x220c06b84930bc6 0x271c01e8abb12fe 0x18f4022801301be 0x4e07e80590ada)) (q (w 0x4c30389c30a1d 0x1d22009c0fd00b2 0x35e3aa80cd836a 0xf40da82910f25) (w 0x18f400980450f8a 0x18f446c80fd00b2 0x181c07e80590ada 0x37c584872e81bf))) (q (q (w 0x1642b680fd0026 0x37e4be80588027 0x1f0424b80c50e5d 0x1f1406f8bc70f8a) (w 0x16431f8013008a 0x116596803c8027 0x164062c63f0521 0x221a009c0130f26)) (q (w 0x4c31185af0362 0x1642f185e70ada 0x16431f8059157e 0x16632088548027) (w 0x181c06fc56d1659 0x486537817c81fb 0x5061cb8ae70da9 0x160202cc49300b1)))) (q (q (q (w 0xacc11d41438c02 0x1a1c009417f840a 0x1a1c06287fa8307 0x2c243f8418d8026) (w 0x80c39241a98e6a 0x15c449c87370c82 0x80640182e883cb 0x6a42b881e51612)) (q (w 0x1de20c6c571031a 0xb4418a831300a2 0xa6c2ac80d88353 0x3143a040d992b2) (w 0x79424b8a9c83cb 0x3643b8420d831a 0x181c30f820d01b3 0x17944cc897b1282))) (q (q (w 0x79458685e3092e 0x582106c18d0ae2 0x16433a8aed1376 0x2c342f18b99041a) (w 0x15c40c681e5092e 0x7960948752831b 0x1d4a106c12d0de1 0x1dec107c63f0e3e)) (q (w 0x96e25e82888423 0x2eaa108c211100d 0x59403683710556 0x1d043d28a7d01ce) (w 0x9ee0c6864112fe 0x9ec01e86010c39 0x9ee10886410c0e 0x1ca4320871f0e49)))))) (q (q (q (q (q (w 0x9ec24c87410932 0x255c539427b8422 0x2c2c0d381a50012 0x2aec40840099406) (w 0x190456a41a58e72 0x696108827b034a 0x280c18a80a90631 0x8361068a3e8153)) (q (w 0x9ee501834915f5 0x48c51f428985ea 0x25dc3b6820d841a 0xd343ae878d0252) (w 0x1c82152c497153a 0xf421a86011156 0x1e342638a7d09f6 0x125c094816101ce))) (q (q (w 0x25dc10684d30f4a 0x634152875d0252 0x125c54e878d12f6 0x2a744bd8811034a) (w 0x1c7c3a8420d892e 0x1fec153c63f054b 0x83610682cd8eee 0x60e10681830349)) (q (w 0x274c01e420d8e82 0x7ac2d38a5485d3 0x6342ff851d15a6 0x15b431f8607165a) (w 0x1ce20f5c1a5041a 0xf439581eb01c6 0x15b40c68607165a 0x60e0d28183041a)))) (q (q (q (w 0xf20c6c5511565 0x40401e41a5960e 0x836089875083d7 0x1e9217acad90fe1) (w 0x1fca18ec473043a 0x113c484426384c6 0x189c12f8068864b 0xb841e981ad0fae)) (q (w 0x297428e86f10daa 0x181c00983090c02 0x60c18e8806835b 0x1874320897b0286) (w 0x201a12fc6010c0e 0x190412f82f50d0e 0x4c303897b0c3a 0xf40a186010306))) (q (q (w 0x97e20583428287 0xf430380df0285 0x15a428e818c81bf 0xf407e88068287) (w 0x77c34782fc831b 0x297423f83b3035a 0x1dd4073871c835b 0x180403b81830026)) (q (w 0xf40c6864115aa 0x3f430080770f4a 0xbd601e818d0c82 0x2b5417a82630f31) (w 0x63432088bd00ee 0x63601e86010306 0xc2430381ad0939 0x18040c181470026))))) (q (q (q (q (w 0x3f40c684f101be 0x87401e85690a3a 0xf40c681830432 0xf407e87a4835b) (w 0x262442f41ad835a 0x1d7410ec48f06ce 0x2e642f885f9139e 0x1274434882d0de2)) (q (w 0x13c406f8183028e 0x15c407e878d031a 0x2f240d6803d0c02 0x13c406f8183028e) (w 0x6740ab40df831a 0x1ffc0da879a81fb 0x6b60ce88ba831b 0x98e40881b50f49))) (q (q (w 0x28f424481090d01 0xc5a17ac3ad09ca 0x362144c2d10512 0xc762f185e51332) (w 0xcee0c181b501bd 0xcec3a48a690f49 0xd4431c4395802a 0x181c227848b09a6)) (q (w 0x261c34d43eb8026 0xb445ab834707d6 0x2764236801301be 0x3cc26387690212) (w 0x941ca880d0f3a 0x60c06f80131406 0x194190871a872b 0x1dfc0848a3f0eaa)))) (q (q (q (w 0x1da406f818301e6 0xcec0c180df0f3a 0x2a743d24065872a 0xc7430f406580ca) (w 0x1942b88581153a 0x19606f82eb0c0e 0x18ac1a485850d35 0x944ec84c716ae)) (q (w 0xd3c248845f0de2 0xc5c460810906a2 0x210c210856103ce 0x51c5018b9901b2) (w 0x36627882d105d6 0x2074079825702d5 0xd441a78b570692 0x26540848315062e))) (q (q (w 0x864168853f0842 0x5fe435817e84af 0x95c1f2829b04aa 0x181c06c85530aaa) (w 0x37c17581830026 0x5fa12bc57100ca 0x5fe12a82050566 0x24c16383350475)) (q (w 0xb441758147088e 0x2bc0cd875c862f 0xc5c5c482c706ca 0x113424184810766) (w 0x9fa057c2eb02fe 0xa0401b85a107f6 0x27e0e7809f0486 0x18e409984d3153d))))))) (q (q (q (w 0x27c37680a702da 0x87415e8367069a 0x17e42f889390eaa 0x27e057820b11e2) (w 0x73c12180350501 0x124409986f111c2 0x82c2fb893909da 0xd140c38426806b)) (q (w 0xb1c1b2885f0896 0x113427680350922 0x27c1e788430b42 0x181c12b80e10bee) (w 0x24e403284f1028e 0x4c06f875d0ae2 0x36407040358306 0x181c01a80770bc6))) (q (w 0x19406f81830026 0x1dfa01ac0c50ae2 0x35c534876301c6 0x37c131818301be) (w 0x14d201ac0350306 0x17fc06f82eb07da 0x2b4c47585690a3a 0x65898e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,991319),(2,876645),(3,3910984495093021786156),(4,262474119626618944118568951814),(6,548888),(7,7181353014),(9,16711999542),(11,119860593524869),(12,127008962437301),(14,119860593524871),(16,119860593524883),(17,10939588632),(22,1035947774888738918),(26,1121523316110844001),(30,1474612),(32,1613965),(34,1121531563320606772),(37,25994340362177373765050388),(44,1121523315909517481),(49,30238247649287),(50,1121523316177567841),(52,609138438975003871658447847592),(53,609136323133350497794323972231),(56,6510231572),(61,3911124117676787703828),(62,3800484172986658922521),(69,8412152194057900466201),(84,32038821863774984626946052),(86,2150098843603716459575852614696964),(88,927846537203146886),(91,32039412254174128237494276),(92,5030631860632213167798103328366740),(93,136901345616019),(94,1787965339506745350),(95,630853),(100,8412535051709984899126),(101,105015642783906),(102,756691605595267097),(103,391835709247488007),(104,1116971880478351369),(106,3911115110478472429574),(109,1080990919263183001),(110,55531511652393),(111,16711999540),(113,55531847196713),(118,6174449683),(123,8412724156708201766937),(126,436862909092601864),(136,1026941673467609241),(138,126457864577158),(139,1099005867796832419),(140,1085494519158710445),(141,84023517582450822507331602),(144,1008927826257281164),(149,972895729294188679),(159,7895918115861831000198),(160,5050924176174584365496945503174788),(161,9187577554025397723300),(162,6510231629),(170,972861642219069573),(175,6510329933),(181,262474118076930293647676858374),(186,986388933775622291),(187,9224227823600260079763),(189,7932924193449842884740),(192,9445836480151899357343),(193,16711999512),(198,8412724196293506146329),(201,932349587141902486),(208,5030592245946603959424766556168351),(210,136901144248372),(211,224307217989731),(212,3173119234095066578965),(213,8117391650681425035412),(214,9445759841436422119449),(218,55528894308377),(221,463926290647719977),(222,238718270792957957),(224,1842008533156143110),(225,74357793388417197140197542),(226,55528894136325),(227,88255311515560969450618884),(228,10773348923201055662084),(229,97309530816537),(236,99517413400709),(238,43985632829465),(240,810742502202318980),(241,1026915284316102788),(242,1008924524299870304),(245,10268876852),(251,56628540227631),(252,10773348932546904498180),(253,9445746394417134674079),(254,262460819745340580137078677510),(255,88859811125191751070040070),(256,123156644495447),(257,140748831080607),(262,963857185367072791),(263,1121528813400113248),(264,16711942240),(265,819750800968704134),(266,1035923583082487942),(267,1035932929870848134),(269,9150301217023463555192),(276,463901001410486280),(277,614085362469514625425756831864),(278,91813382119477),(280,12148039704),(281,9076870068535266394247),(283,815244452159545492),(290,490943490231140372),(291,50581763162158),(295,53331481665553),(296,609136020532996765649718132870),(297,3910993502292410744876),(301,68917036616036405035302936),(302,274849892430330135542183084076),(303,274854728797776962301364633666),(304,14647106643980540108804),(306,1842008535169499161),(307,102266259734690),(309,29140346839060),(310,32040334546334672830668825),(312,3557138452),(314,9003042556542897758381),(315,74357830281905344559308966),(316,981902380337037433),(317,262461726476630302804435681284),(322,67102135280663800927477910),(323,125906229543065),(324,262459913014059858620387049476),(325,17614360195764928077464281604348329988),(326,119988322814696793961603095),(327,1126023616599310495),(328,17181843625),(329,56629546967087),(330,6174498869),(331,40878649520431437027892218338399928488),(332,8781695141208258961583),(333,131957436039345),(337,131957436039359),(338,1153054010120618070),(339,1121528812729024598),(340,1080982120351064196),(347,102266460979345),(348,132503634845858),(349,262468074185792063139716890644),(354,77379554463061319026835619),(358,16711860310),(361,32989308690452),(364,50581091942425),(365,981897982156013608),(371,1941564),(372,6778748980),(375,1117016417478754424),(378,5192868854843024789367963940757524),(382,12148048020),(386,1031429330310701218),(387,12148121733),(389,140749770662050),(390,761195758468890759),(391,385063),(397,1153045214564843628),(399,827469),(400,436871705521192977),(401,104465886920854),(402,8523409190731657109587),(405,29139205824534),(406,131953543258246),(407,4095636590562067726380),(409,33539064520726),(411,58280425259060),(414,999917327058460826),(415,32039928772014294062931988),(416,9445849990953130721400),(417,262472306053458114634320543810),(426,1085494516071522457),(427,9445818463005818880062),(431,860288145685758111),(432,134702926618783),(433,463904850171043881),(436,17181302951),(439,1121500773102297223),(441,80273342496835),(442,33551491960485439341019180),(444,3911083585281550499844),(446,887298196832829572),(447,896305396087570564),(448,950348591616016516),(449,124804368744580),(452,6913007695),(455,7748474768760792842387),(456,6308732987),(459,13691822212),(460,15302434948),(462,1098977826559041684),(465,968374537145335967),(468,97309530816520),(469,3911133113880859230252),(471,118209782268051),(472,4095636594410358423596),(474,8301953676907440758934),(475,126457663250566),(482,9187514495383337353363),(484,7181492294),(486,15053020595190753755202),(488,923326993851793540),(490,14610298719827592028177),(491,932334193106534532),(493,56631426015279),(494,986377388634980484),(495,16577372308),(496,119860593524899),(499,630854),(503,571993285661066193087746924678),(505,1085494519158989007),(507,72846340956972236466946222),(508,14499438108649850052614),(514,663631),(516,8191250689517163757703),(518,819738698689454101),(519,4058707082415199346758),(520,10810269458237556883522),(522,201217473757262),(523,12027736550504988786756),(524,5503361029),(525,74357424381469331744276617),(537,14160724036),(542,6510313551),(548,32039928772019792627572742),(560,548905),(562,53882311450674),(563,1026943872557416535),(564,64986330592854370226831414),(570,74962293160183062567575672),(572,745540),(573,16644292695),(578,62266690225089971408257168),(579,1085481869137510536),(580,999917878962077846),(583,105014904504479),(597,6308978714),(600,60480052543535),(603,26391030841351),(608,827483),(610,6510190624),(621,3911137633424411607046),(631,67707742028225169358766222),(644,972895727683575944),(646,75264524615086170844102863),(647,132506252140706),(653,663629),(655,15436906723),(659,454917993693224980),(663,8560329705974398378119),(667,1062977070777794724),(670,2150098843603716500108249126813702),(673,132506251968671),(674,1013428126947205273),(676,29139809861657),(677,7181492262),(679,74357977846845786507894990),(683,15034196175),(687,56631359103058),(703,6912958551),(705,32947139744644019507281964),(708,50581561843732),(710,6376087620),(711,47830433710100),(712,463926292795285545),(716,1639370194458083372),(726,1648378493358686254),(731,596758434119235748101247860910),(737,1153054011798724798),(739,53332152868889),(741,32038563582337454642085904),(742,68010010345071434842292356),(745,262472305868950137102397882384),(756,56631627259945),(757,1112516666678747300),(761,1121531562716496053),(780,1121531563320582360),(784,1040449723704950919),(785,140754200363224),(792,6174416941),(793,97309530832904),(797,968378385771700374),(803,1751936540138848260),(805,1769950938648330244),(806,1787965337157812228),(807,9003096605238333579460),(808,1751958533056086060),(809,1823994134176776196),(810,3318039),(814,8523409190178344132761),(815,131953476173845),(817,14647102117289021030406),(818,1085491220154376400),(819,262470492037476332793191841836),(821,1026904284635504661),(822,3219739),(825,3318043),(826,1008890439170834528),(831,3318049),(832,756683903913345044),(834,3252517),(835,6510272567),(838,3186983),(839,9003056068993060470933),(840,1121528813736173783),(841,56630687752217),(842,140749032407199),(843,125906363785385),(845,1783483730447679532),(846,1819512527466643500),(847,1842030525603495980),(850,3285297),(852,262470492037476332790977044486),(853,14499618272979467206722),(854,14794766178158820032578),(855,105007051874342),(856,3219773),(859,42540184482971909164453014456585412758),(860,120956950618259),(861,3187007),(864,9445746394416664862917),(865,65965089389670053909351535265074847765),(866,1040435979809554582),(869,3318087),(870,14942340130748496445506),(871,83572547723273),(873,463926290647785513),(874,73753330478608783041462404),(875,3187055),(877,56630687973455),(880,3318111),(881,454892702778163205),(883,6778749015),(884,80273342496875),(885,756685010740740136),(886,1026900988382969956),(888,131951194325124),(890,123314344760838651036319788),(891,963850593599782998),(894,819735405523927094),(897,1035908187637710950),(898,684627416702812184),(899,1008886589873487968),(903,92368640614409),(907,6778798125),(911,140753662918815),(920,463901001544704022),(927,3911164652823756742662),(930,1121528813467279513),(935,86871217586308),(941,647239),(948,29139809804310),(950,1826878),(951,127558718234793),(953,454900949786730537),(958,1085494515132055688),(962,270245117183557637),(963,17181393061),(971,2150098844208105591415719610859524),(977,91812912316438),(982,2150098844208105591415721020260358),(988,262473513614020486333089488900),(991,1117012568181407864),(997,252569994480491213132006965298),(1008,876636),(1009,141303956111456),(1010,32989040254996),(1013,17249017952),(1015,1116972980930379896),(1020,32039965665502441817620524),(1031,1121531562515169449),(1035,9445818456959310561485),(1039,51683221266458),(1041,1116994974048518160),(1043,56631157776466),(1044,1107989974220185750),(1045,33539064520742),(1047,6308945942),(1048,3959857177),(1049,32989040255001),(1053,4990022473165680848059294754390119),(1054,37387422310425),(1055,34088551882774),(1056,6174728212),(1059,84122774044758),(1060,60480052568134),(1061,136905574064343),(1062,6778748964),(1063,118209782366367),(1065,9076811512392851906713),(1067,968361341327933576),(1069,1153058410315161769),(1070,99516071198856),(1071,102266461036706),(1072,30240126828564),(1075,1153058410180837559),(1076,16376045715),(1078,9076766458802244731033),(1079,860288146155643045),(1080,3691421741),(1081,8523220012051395698710),(1082,105015844151461),(1085,9076811514592278274183),(1086,609133602644441458769637146649),(1087,1013432526134640680),(1088,63777072713835864866758788),(1090,1153044661251883104),(1092,118759403757704),(1093,118207768879236),(1094,968374537346662550),(1095,118209782243481),(1096,9076622338665963864214),(1097,1433767),(1098,118757524570245),(1099,269902968788186869195566759980),(1100,716156463324733575),(1101,74357940935341591244529842),(1102,824242854582845526),(1104,140748361293969),(1105,274854729019115366590001463342),(1106,1026940575633997924),(1107,88255274414892394825711620),(1110,73753330478608783041175685),(1112,30238717452295),(1113,6308945990),(1114,32989040255012),(1115,53330877685777),(1116,6778749010),(1118,136904298913973),(1119,671821),(1120,34088551882790),(1121,14905446626656480772140),(1122,22542538678277),(1123,134152700993684),(1124,74357940935341591244529847),(1125,121509793448084),(1126,105015642619928),(1127,968374535400382488),(1128,29140413874201),(1130,140749636329620),(1131,391843407708102681),(1134,9187541525778134745284),(1135,463918594938707993),(1136,96768567296159),(1137,43985163067417),(1138,9445854489604888641688),(1140,6778748948),(1141,1941596),(1143,6308749359),(1144,55531847196697),(1146,1153058410315260133),(1147,38487470710809),(1148,454892702174330905),(1149,140754133327992),(1154,137451504312479),(1155,134152700993700),(1157,963862685744357416),(1159,88255274428409790911946756),(1160,50582098714649),(1162,1441902),(1163,131956696907796),(1164,17181843601),(1165,30240126828569),(1167,12282364063),(1168,7181320242),(1169,22542136057876),(1170,2068969203979667413389927084244996),(1171,9076811514592278274246),(1172,77379554463060768196911254),(1173,50583373783065),(1174,53332152852505),(1175,972895729159970963),(1176,117661570228358),(1177,30240126844950),(1178,8191210145025285537832),(1179,463918594066292761),(1180,15570641059),(1181,7748434239112925577363),(1182,1441855),(1183,936845491127328910),(1186,6778290196),(1187,9003042556540749717573),(1189,1121496924475875478),(1190,1918569481602930360324),(1191,120960977199252),(1192,83016819294246),(1193,33551491928950896100589612),(1194,1130528863346401448),(1195,1783483732796751938),(1197,454896551404675113),(1200,495452588557656105),(1202,9445746394417134698655),(1203,9445818456959042117839),(1204,1153045214162190541),(1205,1153054010859258061),(1206,1153045214363582679),(1207,1153058409375604951),(1208,131951059804241),(1209,1564766),(1210,1107986125592780823),(1211,118757524684933),(1216,12148048025),(1219,29140413947945),(1221,12147826821),(1222,515036255277526834930227658884),(1223,490917101146767368),(1224,1153058409308528856),(1225,9076843046387410083975),(1227,15235195044),(1229,8892371100950437871782),(1230,999919526551478422),(1231,87421107724428),(1235,69823657410009289765150852),(1237,14027366532),(1238,534855082711522775972787028022),(1239,999899734335545494),(1240,120957353230469),(1241,56631627399206),(1242,8191250689517163823239),(1243,792725353370058887),(1244,8892357587952733921380),(1247,29139474219027),(1248,125355601207437),(1249,135252212474006),(1250,1121500773102297238),(1251,1153058409375260853),(1252,134152566751385),(1253,134152566751365),(1254,1026941673467609236),(1256,53881573138451),(1258,9076766473646993752159),(1259,2150190453584401461496005454520324),(1260,14647012062339038109700),(1261,6510305342),(1262,99516809420933),(1264,792728651904958600),(1265,6510329936),(1266,819741999438700567),(1267,7932901679850289528979),(1268,118209647992979),(1269,463901000940683289),(1270,2287643990609495269397),(1271,108312969494662),(1273,269902968788186869195566759997),(1274,614083549412826601206813065336),(1275,596759038729724023150615118005),(1276,30240126918697),(1277,463909248217538601),(1279,118209782390943),(1280,1040432130780577942),(1281,67),(1283,6510305348),(1284,6510305312),(1285,77681785922458677188673678),(1286,262472306053440095837630251028),(1287,1026918033095172228),(1288,463909248217456662),(1289,26391030824985),(1290,9150589481488032718968),(1293,140753663148177),(1294,9445818456959444779153),(1295,6510215200),(1296,876604),(1297,999917878961684551),(1298,884833),(1299,6308716599),(1300,463901001746030614),(1301,17181311039),(1302,53881573171255),(1303,14942340134597927993410),(1304,401455),(1306,7248584796),(1307,13355319304),(1308,3910970979345934680080),(1309,43985028849689),(1310,9445746394417134690449),(1311,69823657410009289765077124),(1312,3800421122591875735577),(1313,14610298741271156064322),(1314,56631425687559),(1315,711652309847171095),(1316,30240126869509),(1317,1153054010859307213),(1318,2150170653798176453410861072367660),(1319,14905446627756126617644),(1320,59380540940356),(1321,876638),(1322,17181311086),(1323,16375898164),(1324,15053020599040051101762),(1327,6510207008),(1328,7248535643),(1330,8892262985418564313228),(1331,454914694219014180),(1332,136905372221599),(1333,136905708413157),(1334,8892371093253319286929),(1337,477432143270805510),(1338,119988322846223092072783876),(1339,136905372770487),(1340,9076798001593969721415),(1341,17181253777),(1343,12147531873),(1344,1441886),(1345,876641),(1346,120407194763404),(1347,609136625549358428175966994566),(1348,999917878961578119),(1349,16174792849),(1350,8892267488468435869836),(1352,15089670863666976956420),(1353,6778798157),(1354,144296838723706290810587421937615168020501),(1355,8449469072804477657236),(1356,55531511422981),(1357,16846110911),(1359,67102983763327300746215558),(1360,17181368479),(1361,972895729294188692),(1362,32040076413529126165037072),(1363,14832410725),(1365,999917878962077875),(1366,1085491220154384592),(1367,9076784491345179041942),(1368,2150148368761922941734604606111768),(1369,1121523316177797284),(1370,262470492037476332793527459884),(1371,118757524668551),(1376,756688860038086696),(1377,136905372393634),(1378,1121530463808848055),(1379,84122707042437),(1382,815243901531111464),(1385,1121527164602982497),(1387,6778798116),(1389,1108013067185733795),(1391,125906229543045),(1394,548917),(1397,1121520017173348568),(1398,118758598451333),(1400,9445818456959444811921),(1401,125906229469332),(1403,995397782834733202),(1404,74357461301979076927676551),(1406,9150593971342556930210),(1407,1031423831812767891),(1409,1121520012542263444),(1410,15436669071),(1416,8191327264457945718919),(1418,136904567431383),(1421,8560081976655523029127),(1422,74357129229057803783684231),(1423,4496744501),(1427,3910993503941745344556),(1428,936861434247258248),(1429,1085480221950484616),(1431,120958427021465),(1433,29138736037896),(1434,9076798003793396162710),(1435,1107986124788383891),(1436,84122706968597),(1437,7932955736241568268438),(1438,126457663250599),(1440,136905372663977),(1441,1116976830227726456),(1444,71939646596776409689276550),(1445,16175079600),(1451,794684),(1452,981897982155882520),(1453,6174449709),(1454,9003096602489420095684),(1455,9150593984534481649812),(1456,8191322758108935544991),(1459,1787965337627672585),(1461,6912925718),(1462,7382769751),(1468,247607956756593339174915981316),(1469,1008926177124515936),(1473,56628540252207),(1474,999917878961954963),(1475,454892702778335252),(1477,9445746396616157954201),(1478,968389931113570457),(1479,34088551882799),(1480,32039965665502442019020853),(1495,968378385771577497),(1496,16577372324),(1499,9076770979996205498430),(1502,6778667028),(1503,55530840563737),(1507,6778789975),(1509,1826926),(1512,13691822217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2678449 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3c151829b06cd 0x17fc03288ad0daa 0xd456985690a3a 0x18fc42d806480ef) (w 0xd601a860700ee 0x259424484131149 0x4243aa84e703f6 0x1de51e868080cb)) (q (w 0x1dc45281fb0ea9 0x37c07981b500ca 0x124c320896d0306 0x1e740fd80cc80cb) (w 0x1dc17a82da80ef 0x37c079896d00ca 0x63432084930306 0x2212032c0df0306))) (q (q (w 0x15c402c89390fc6 0x1d4a032c06500b3 0x2a1c1d68b7b150a 0x50c02081410022) (w 0x246c0db868f1566 0xbac00983090c0e 0x14742ff80df0306 0x4602c80650ad2)) (q (w 0x4424986411321 0xa9a008c03500ca 0x1fec00880358eee 0x3cc2c740118022) (w 0x4c06f811300b3 0x1a6a008c1830022 0x280c4c387e50d86 0xbb4232401385a2)))) (q (q (q (w 0x18742ff857c80cb 0x249a03bc0110c46 0x138416d409f8c12 0x2be3b18a68814f) (w 0xb6a062c70f0785 0x2bc3a440cd92d6 0x2adc37540af8f4a 0x35e44481011316)) (q (w 0x58206cc44f08d9 0xb2c59440df8252 0x4064e5803c81c3 0x4ce03c80ef02a5) (w 0xd2a0a0c0010f31 0x1ab429486b505b2 0x244413980bf112e 0x5fe14787488287))) (q (q (w 0x17642eb852711a1 0x17408a418381e6 0x2c1404d893f0182 0x2d5c4f9862a8183) (w 0x136426a84c707ce 0x61e272850c822b 0x130454c8411038d 0x71e4e2803c831b)) (q (w 0x1dba0e7c2e10079 0xdfc24441fb8ad6 0x7400b80211116 0x7360e6803c843b) (w 0xf212bc9c90079 0xc0c01e426385fe 0xa3e183803c84ff 0xf2151c8290079))))) (q (q (q (q (w 0xbf401e42a78602 0x41e175810685c3 0xf2082c1050079 0x40c01e40fb81f6) (w 0xbb6300803c8207 0xf217ac2eb0c09 0x74c01e42fd8c06 0xb7616e803c83a7)) (q (w 0xf216fc2df0079 0x76c01e41d583aa 0x77e0ef803c83b7 0xf20f0c2eb03c1) (w 0x241c01e42ff9112 0xc0e4e3803c8603 0xf2183c98b0079 0x27a401e4317932e))) (q (q (w 0xcd657f803c863b 0xf219dc63b0079 0x27fc01e4345918e 0xdbe1b7803c872b) (w 0xf21e7c9cd0079 0x2bcc01e43e5959a 0xfb646a803c87d7 0xf21f8cadf0079)) (q (w 0x24bc01e43fb965e 0x10765d8803c8827 0xf220fca7f0079 0xa1c01e41118222) (w 0x1086175865e850f 0xf2211c6970079 0xf7c01e41ab8356 0x8de11b803c87bf)))) (q (q (q (w 0xf2212c9810079 0x21a401e44278bd6 0xe761ce803c886f 0xf2223c85d0079) (w 0x22f401e42318462 0x11364aa803c8897 0xf2182c3050079 0x6401e432d865a)) (q (w 0x115e4fb803c8033 0xf222cc88d0079 0x2e401e446393ba 0x11962f9803c8173) (w 0xf223bca970079 0x2ec01e41d983b2 0x46608c803c8177 0xf2064c2eb0191))) (q (q (w 0x35c01e42eb920a 0xf60fd803c81af 0x7ee23785db11a1 0x2c2014c02b0052) (w 0x190c152402b831e 0x18e2058c7770ff6 0x238a0c7c63704be 0x29d212fc4050eb6)) (q (w 0x11c42ed86df01e2 0xf1c05f88bf09be 0x10143ad83c0854b 0x11f64ec815288df) (w 0x3d607a878505f5 0xd9c19385e704e9 0x9d628e860f1402 0x1bda17dc1b905f5)))))) (q (q (q (q (q (w 0x14f209bc1370262 0x3bc0de447f869e 0x6f605887f081df 0xc4a240c2df04fd) (w 0x2ad431b448393f6 0x120e0f884828917 0x2782252c4bd0221 0x12b612c87231046)) (q (w 0x12be24685030921 0x2132259c1b9131d 0x6f225ac38b14ce 0x42451444bb898e) (w 0x58c0368224897f 0x138e0db8ad68993 0x2ada166c2cd0ff9 0xb840ef86f70936))) (q (q (w 0x184c0f58257039e 0x95e16680b105fa 0x1f02274c379177d 0xcea106c9e5041a) (w 0x177c2a742a98552 0x28bc47789da8a07 0x1bbc37988970ca2 0x14163148599087a)) (q (w 0x1192286c0af0f4d 0x10e455644658c16 0x2bc3d3814109ca 0x259c21f80a68a2b) (w 0x190c24a8b8b0a22 0x7040698680814f 0xde41e680d50bba 0xe341c383a50a82)))) (q (q (q (w 0x1c3c25183c30782 0x10a421f844505b6 0x2ab21bcc7950f42 0x1cac28a837910fe) (w 0x50431a85a9014e 0xde605787a70f4a 0x57c19882730a09 0x18e45ab84c70c56)) (q (w 0xde4198c79b02bf 0xde629087950f42 0x57a293c7f90c5d 0x14c629087950f42) (w 0x14f6000887f0f31 0x18d42d38a370ab5 0x144c21484450e1e 0x14f4306851d0c86))) (q (q (w 0x14c43cd80010f32 0x1e9c3d285670e56 0x14c61bc879f0022 0x1e9c00080a70f31) (w 0x14c41bc879f0022 0x14843ca87a10662 0x25440cd40a78f4a 0x20ac33381450bb6)) (q (w 0xa641ae829f0f26 0x9cc3ca87a10506 0x79c263862b16ae 0x1e941aa872a8663) (w 0x1e8400c83470286 0x2d5c263862b0f2a 0x157419880688287 0xb6a034c1430a3a))))) (q (q (q (q (w 0x11c41f980e7129e 0x2ad41f183870f4a 0x1e4c03485a70c6e 0x1d245ab82730286) (w 0x131c26a84d90c56 0x29c26987950f42 0x232413340698c1a 0x50e306851d0532)) (q (w 0x1d220bfc5f502fd 0x5fc2fe84b90332 0x50c109829d053e 0x16742cd82db08ba) (w 0x29c26987630f4a 0xeb411980690f36 0x183428e855d0ab6 0x5fe14b87a48287))) (q (q (w 0x125439580f303f5 0x26ac0bf8019170a 0xe140db804713de 0x134c0a185330a6a) (w 0x8cc034879b014e 0xb6200cc60d0a3a 0x1e92023c0f3048a 0x1a43cd87630a1e)) (q (w 0x24cc08489348287 0x1e4c109829d053e 0x79c00c82fd0286 0x29c26982330aba) (w 0x7ea00cc60d0a3a 0x14cc29a8385036e 0x170c289414381e6 0x18dc1a687a50c86)))) (q (q (q (w 0x1a43cd80a709a6 0x11c200cc0190b4e 0x3cc0d44069928e 0x66622a89d082ff) (w 0x6600c85670f49 0x124c04f887b076d 0x267435b409f8c12 0x1e4c3a486430276)) (q (w 0x134c31b834d06a2 0x16ac14187a5014e 0x20ea0fdc0190f3e 0x1e4c1cd86110342) (w 0x16ac1a683510526 0x1d242d584d30c6e 0x643cf81fb014e 0x10bc1de41a1815e))) (q (q (w 0x6a43c941fb870e 0x101c1c38342848b 0x1c3c25183c10786 0x10a421f844505b6) (w 0x1e843958515155a 0x11cc05384d30f2a 0x144214bc4f10f4a 0x29c2698297092a)) (q (w 0x194c461894c852f 0xf0c22a8027029e 0xe1c21788bf098a 0xe941398a73112e) (w 0x131c5ab81150c56 0xa5a0a7c4d509b2 0x6840a7879b0c86 0x14843ca87a10f4a))))))) (q (q (q (q (q (q (w 0x6600c879f014e 0x502053c0531265 0x27a00cc50d0032 0x29ca04fc01107b2) (w 0x39c1f281a18092 0x4d424842978f42 0xd1209ac61108be 0x6425e82fd052e)) (q (w 0x114c1c384108533 0x11b423880330392 0x1a14ec0f305b2 0x43c199831903ea) (w 0x70415286f483eb 0x2c9c31c807b03ea 0x1e8414e82990f26 0x18bc13985210f2a))) (q (q (w 0xa6600c84bd0c56 0x1cac14381cf01ad 0x1e7c192800881af 0x29cc05e869b1706) (w 0x12f429087950f42 0x20fa004c3ff0032 0xed2152c8c100a2 0xd343a485450252)) (q (w 0x35c1a38009054a 0x2c445608aa30f26 0x139414c872b092a 0x18bc3cc862b04e6) (w 0xffc05787a70002 0x13c426784cd05b6 0x912004c019097a 0x11c44ce834d06b6)))) (q (q (q (w 0xf8c1c3812909a2 0x141426984d71216 0x9cc1a3874902be 0x1e543d0862f0c56) (w 0x1e6c00c84bd0a42 0x48206bc72b0012 0x2382090c04107ea 0x76c3a4848f15fa)) (q (w 0x7ac14382e105be 0x2bc3b1872b01ae 0x27b426240d78012 0x35423584490bb6) (w 0x2c9c07581f513b6 0x1e841a2879300f6 0x10f4315862f04e6 0x10f414e82fd052e))) (q (q (w 0x1e84317862b04e6 0x6425e85210f2a 0x2606b80090f36 0x9fa00cc0bd14e5) (w 0xbcc548407b81ce 0x281c23883cd005e 0x10f42ca8597109a 0x1e84263862b0c5e)) (q (w 0x243ce838b0f2a 0x3364b380cc81af 0x3ae3ad84050779 0x1e94321896d0199) (w 0x11c2066c0d70f36 0x21fc52541f58c52 0x35c3cd87a50c86 0x2bc421480c4848b))))) (q (q (q (q (w 0x145416d84e10cca 0x190c004879d0716 0x33424a872b0f4a 0x31612280d70f36) (w 0x149407983ff0319 0x213423882db0b2a 0x31425e84cd146a 0x33424a872b048a)) (q (w 0x1e741c587950f42 0x2606b879b0012 0x2405781410f4d 0x1efc008802c8013) (w 0x2be002880c805b 0x2e3a062c1d305c1 0x137420740cd86a2 0x1dca06bc4050b52))) (q (q (w 0x108c0044141896a 0x9c027894c831b 0x191a013c3c3077a 0x7fa027c10b021e) (w 0x13c4998b33009a 0x13648786830d1a 0x42e1a88871149d 0x1f02087c1210309)) (q (w 0xb4402641218002 0x64e0c98484809b 0x8dc2128aa70221 0x95c3f9877703d6) (w 0x90c00441ff8ea2 0x1ffc12d82e88487 0x51c17080c503be 0xc1c0b242458206)))) (q (q (q (w 0x7fc0818245092a 0x287414880948207 0xbfc321863909a6 0x1bc4321836b069a) (w 0x1d4a122c4950826 0x40c1228707063a 0xc14154410383fe 0x178c2fc82a6848b)) (q (w 0xd9c0db83a884b7 0x1b4044800905c2 0xa4609681eb02ba 0xa5e0968089088d) (w 0xa1c21284e30ffd 0x7c418982cf0bb2 0xa5e1a682970012 0xaac1b885bf100d))) (q (q (w 0x16c4c982270aca 0x57412d81b700da 0x183409681eb084a 0xa4414b88010766) (w 0x1594035829a8533 0x82c3be83170472 0x1ac0db894480d7 0xf40ae87ff01ce)) (q (w 0xecc14c80090112 0x4b414b88010c1a 0x754004403d8522 0x116402d844680d7) (w 0x40c096803d0f86 0xaac540403d83fe 0x12540f58ab683ab 0xf60ff8103007a)))))) (q (q (q (q (q (w 0x107c08a888b1445 0x134c0a3800d0dd2 0x7542698a89060e 0x1b5c2d641038826) (w 0x88c15881f10d42 0xb841a681b70c6e 0xaac318843d06ce 0x25405984c71462)) (q (w 0x40c183815b00da 0x17ec15340b38012 0x134c1ef84910bca 0x564059805d1502) (w 0x2ce155810302b6 0x7fa011c0230f05 0x1092059c03d0166 0x1b40598227036e))) (q (q (w 0xbf415340b38012 0x3ec0e7841f0f8a 0x228a081c3070dfa 0x18ac51887550b2a) (w 0x2a0426a84d90c6e 0x3417081b70442 0x56c4d64159828e 0x12f40d541d581f6)) (q (w 0x25416081d502b2 0xd34182853f060e 0x32c1ac81e7042a 0xe5409784590676) (w 0x1b40048103111e 0x40e17487c4812b 0x13ec1ef85fb13a9 0x40c21a81eb050e)))) (q (q (q (w 0x17422c84c70e26 0x254096808500b6 0xf40ff80b3001e 0x3421e8ab0812b) (w 0x1d540ef82e08167 0x48c096841f0e9e 0x1f32081c15d0252 0x40a0acc15d025e)) (q (w 0xf40ff809503d6 0x40e0ef8462812b 0x1bb20d5c1d30849 0x4b40e9c4c705d2) (w 0x7ac1f5815d0246 0x7fc04a803d0356 0x8c40f582368357 0x21343aa41d5828e))) (q (q (w 0x3ec19a8425036e 0x23c04481d50e9e 0xf426380950356 0xdac16f8874807b) (w 0x1094143809586e2 0x48c09687ee81f7 0x7561c588b68357 0xf4239821b16bd)) (q (w 0x7fe000803c83bf 0x73405c82c911c1 0xb840d7803d08e6 0xae422682ea8173) (w 0x123c470836b0c8a 0x6bc05c81d90206 0x2e60ff81df05c2 0x77e2f085f5054d))))) (q (q (q (q (w 0x4460be8af70221 0x28a0ffc80f0011 0xfc4e083fd14f6 0xfb412c83fb02fa) (w 0xfe17080fb0f0e 0x224c55b86171635 0x3141ce885f0de2 0xbb401f82e1035e)) (q (w 0x28e0d282df0176 0x3ee17089c10221 0xf4c0bc88cb07f5 0x1bc455b86170daa) (w 0xb7c05180fb0206 0x191417681a50176 0xf2051c03f04b6 0xfc32080bb88f6))) (q (q (w 0x69405d403f8146 0x217c0e781768147 0xc3424788e10de2 0x6bc0ef81cd018a) (w 0x2632062c03f05c2 0x5740b081890a16 0x3ee378811f01ca 0x2adc088c507079d)) (q (w 0x283c1b3837101f6 0xfc0d280b90bca 0xb8415382fd1382 0x4440b240fb818a) (w 0x3ec0ec83070d2a 0x69415380b905fa 0x31401f82e1035e 0x114425288b881f7)))) (q (q (q (w 0xf4000803d1026 0xb7c3c38641018a 0x2ada062c2e101f6 0x99c09280ab1416) (w 0x40c0ed84770de2 0xb7c3c381cf035e 0x31401f82e101f6 0x59401c86f08157)) (q (w 0x2dac40040c5956e 0x42441784d70207 0x2e4008830702ba 0x44601e80ab007e) (w 0x5de23b84ef0da9 0x131c0bb86e708cd 0x4940ae8057100e 0x31430b81110de2))) (q (q (w 0x73c3c380ab0172 0x3ec2f382df05ba 0x96c01e8473007e 0x2e201fc2e1035e) (w 0xfc17081af14d2 0x18fc04a40ab8176 0xfc17080ab034a 0x1e1c16f80a2812b)) (q (w 0xfc04a86430a86 0xfe0f582e1035e 0x2204ac0890011 0x1f32051c2d10e62) (w 0x44011874d14d2 0xc2c03b40ab828e 0x8c0558ac30c16 0x1de24c81470022)))))))) (q (q (q (q (q (q (q (w 0x1dc3e18ac3100d 0x1de0a380110046 0x2ae3e6871f0e99 0x2ac56188271031) (w 0x51c008802309ae 0x206203bc07708a2 0x18fc22880110abe 0x1de03b87eb00ee)) (q (w 0x80c3ae40ab8d0e 0x19040a380110046 0x2e605582010e8a 0x8c3a98a69100d) (w 0x2ae05581470022 0x7c405181090991 0x2064004803f0932 0x8c1b8871f0556))) (q (q (w 0x2ac32081470022 0x210205dc0b900ee 0x2c0c07386db12ae 0x1d64051810904c2) (w 0x3420c80bb0eae 0x2e42288011028e 0x1de0558077007e 0x28e267843f1715)) (q (w 0x200404f8967005a 0x18fc01f80110bd2 0xb3424b8b410012 0x25a2016c61300ee) (w 0x27c4b388a51372 0x182430c802d0ffe 0x1dc16684970c7e 0x29a43aa402d8c26)))) (q (q (q (w 0x2ac07180088157 0x8c5a08619005a 0x125c01f81470022 0x184c03b82cd0c12) (w 0xfc2f48818805b 0x942055c02d0022 0x2bb442381630112 0x2241e288808113)) (q (w 0x1d7457681290a12 0x125c0a380110046 0x184c03b82cd0c12 0x2260558009005a) (w 0x37c20d80e701b1 0x131c3ae81290a12 0x20442ff884b100e 0xb3430484970022))) (q (q (w 0x224016861300ee 0x1de11f8008805b 0x22627684eb16f5 0xec2055c2c30501) (w 0x437b40b98816 0x165405f8a508177 0x3161c28478817f 0x3660d482a514e5)) (q (w 0x37e27084e507c1 0xf342e980b504c9 0x8a41cb847907c6 0xe6c1cc899b0e06) (w 0x20c51d83bf0802 0x241b986e90de2 0x13c41be81b1070a 0x38e08b8396816b))))) (q (q (q (q (w 0xfd40c240fb86fa 0xbf40208397020e 0x1b0207dc14701f6 0x1254321899b1356) (w 0x1bc407d87290046 0x1d1a07dc37d0362 0x8c05a876b0746 0x1bc407d85750ace)) (q (w 0xe641be81b10366 0x15cc2ff80e2816b 0x1bdc000878f0de2 0x2d61cc837d016a) (w 0x43a071c63f0de1 0x131c23880e70082 0x2d438380fb870a 0xae02f802a816b))) (q (q (w 0x22202fc13b026d 0x110c070408989ce 0x41e4e1889081c3 0x228a087c5850b05) (w 0x161444b41118b0e 0x4961f0821c822f 0x35a09bc4c71549 0x3c401440d7874e)) (q (w 0x3c62bc80088053 0x220bbc2bd0011 0x7340044179857e 0x6261598008830b) (w 0x220d2c2c70011 0x15dc00441a98592 0x73e2ba8008839b 0x220ecc56b0011)))) (q (q (q (w 0xad400441db8ade 0x246048800883bf 0x22047c08f0011 0x21c004408d811a) (w 0x7ae1178008810f 0x22100c2050011 0x82400442038416 0x7460e88008840b)) (q (w 0x220ebc1d70011 0x81c0044209846a 0x82e11d8008840f 0x2210dc2390011) (w 0x8f4004421d8482 0x84e10c82128013 0x78a10ac2190429 0x8640f041e38432))) (q (q (w 0x88610c857c83c3 0xdc204bc219012d 0x57c04442198352 0x6dc03d422789a6) (w 0x9b404189eb02a6 0x122455587050212 0x1d3c11381250a06 0xf441bf83730dd2)) (q (w 0x1ee38183d707ba 0x1bf4308817b0919 0x1ee1c0837f00f6 0x53a092c3050545) (w 0x15145bd815f13f2 0xf441bf83730dd2 0x12820bdc3d707ba 0x1bf4378817b0a86)))))) (q (q (q (q (q (w 0x164c2e2831a845f 0x139c32181b70a76 0xfc38284a113d6 0xe0c37e822f05fa) (w 0x14840e7807b016a 0x15cc2b387030e9e 0x89c5b0407b8de2 0xdcc374807b044f)) (q (w 0x14841e8838106fe 0x12cc316407b8e9e 0x9b417e422f8692 0x1ba44f581b70a72) (w 0x8c605a838306e6 0x2d8424684e70941 0x8c437e861100be 0x11cc1c0837f0e0a))) (q (q (w 0x17e309874f00f6 0xf441b986e9044d 0xf2113c38106fe 0x89c37e847302f6) (w 0xf63a7852100be 0xa841098bcb16c1 0x18342b0855b0b4e 0x1ec1c0837f0706)) (q (w 0x17c01e870280bf 0x1ac29c403d8e9e 0x744470405f85fa 0x14da0bdc6f10352) (w 0x131c0bd822791d6 0x6020bdc07b016a 0x14dc321859d091e 0x3cc43081b70a72)))) (q (q (q (w 0x15145b087050dfa 0x17c0bd87070112 0x1bc405a8383007a 0x1ec1e8838106fe) (w 0x38c30d403d8e9e 0xf43f785ff0c12 0x9f40f0403d80f6 0x17e2ff88dd0a72)) (q (w 0x158203dc1a90439 0x16ac25840e3840a 0x8c0ed820a82f7 0x6a40a381af0362) (w 0x1c1c2e682788303 0x8c2b3822683c3 0x437b803d035e 0x51c05a86f1098e))) (q (q (w 0x16ec16242278dda 0x190c29b8b490b36 0x6c4011856707e6 0x1bdc01e8495035e) (w 0x1bb411387070002 0x51c1c180b50de2 0x6fc1c581408047 0x8e011803f0283)) (q (w 0x21345ab82f311d1 0xf43768227898e 0x38e30780e28463 0x60401f82310175) (w 0xf5c0f086f10046 0x6041bf83d107ba 0x1fba011c6f10046 0x11a2011c023005a))))) (q (q (q (q (w 0x9b40c0c1b10366 0x8c38286e906e6 0x7860a086ed007a 0x14da02fc57300bd) (w 0xf42b381af05ce 0x8d638180b50de2 0x6045c8840311c5 0x164c2d3862b0c6a)) (q (w 0x2b6c29b8b490736 0xfcc11a81af0362 0x504376803d0ace 0xdcc0f087030c1a) (w 0xe0c05a86f10dd2 0x24a0a0c0230e0a 0x2432180df15e2 0x12f426381a90e0e))) (q (q (w 0x164c2cd81b10c56 0x2d401e81af0a6e 0x8c3788141039e 0x14a40fa883c8127) (w 0x18b2023c0f3008e 0x14b4295862b00ca 0x1c14032c183008e 0x24e04986ed0046)) (q (w 0xdc206fc63d12dd 0x1bc40a0c1a90c7e 0x24e04980ba8303 0x60402f81b50dd9) (w 0x2d437880930fde 0x17e01187050706 0x1bb45b589751365 0x1bf416e860b11ea)))) (q (q (q (w 0x8c382805f126e 0x1c0c1d086f10c7a 0x1a4c37e40938022 0x18f404980f10606) (w 0x17c01187050de2 0x1bf2049c0110e06 0x1bc407884650d0e 0x8c24e870700be)) (q (w 0x119205dc09308e6 0x1b9c37e86ed0ae6 0x1bc424e80bb126e 0x1c0c02f80230e0a) (w 0x1c1c26384730022 0x3c431140938126 0x24e04987ee8177 0x17c37880f10089))) (q (q (w 0x1fbc04986f70c12 0x15cc0d785388303 0xe0c05a86f1007a 0x1bdc02f87ef05da) (w 0x112c38340b58126 0x1bdc0c080b50116 0x8c38287ef0126 0x102c39f409380be)) (q (w 0x18c5de86390c6e 0x6a417e80e70dda 0xdc413182e1069a 0x1c1437886e906d6) (w 0x6cc0d7805f0046 0x1d3c1ca85430dfa 0x8e02f86f10c86 0x8c383805f03a5))))))) (q (q (q (q (q (q (w 0xbf452b803c8047 0x24a011c05f0046 0xf601186f70002 0x8e01c83af0045) (w 0x1cea049c61110d9 0x99a05ac011005a 0xf20c0c17903be 0x23c04a81eb166e)) (q (w 0x61e24981868307 0x32c49880670d89 0x15c061406781c6 0xdc04b4057818e) (w 0x4244b98322806f 0x82a0d7c20510e6 0x3e401e41b183ae 0x4bc55189770256))) (q (q (w 0x81c09e83228257 0x275c0288924827b 0x2e1c0e2815305aa 0x14647c8083037e) (w 0xe3a0d9c0e9137d 0x2c140cd417382e6 0xb8c0c041d38912 0x872049c093043a)) (q (w 0x606191832910de 0x75e01680011011 0xc6019803110c1 0x1da019c34705a5) (w 0xf6c52640778302 0x254c31b88490c6a 0xe345bc41818a32 0x76c100827683bf)))) (q (q (q (w 0x8400e805e83c3 0x5c01e41eb802e 0x10e400bc021003a 0x25b40518016803b) (w 0x23c02f402192ce 0x179453c40a3812a 0x75e0eb87f083eb 0x86c10e806b0af5)) (q (w 0x8d625385dc8403 0x546501828d02a1 0x7c00a801b0079 0x6e00087f0802b) (w 0x1ee200fc1a506cd 0x1f9443080330692 0x8e60eb8736846f 0x47e0b2811f0145))) (q (q (w 0x1ac17e868f05c1 0x99a0b2c51d03b2 0xbf40f0868f0902 0x5428e811900d6) (w 0xb7c131423b83b6 0x8fe0f984b6847b 0x1e5a120c29f0429 0xd1c5ab40bd817a)) (q (w 0x193414a869a84a3 0x289212ccae501da 0x9fa034c4c700d2 0x226a082c1051362) (w 0x26dc02f425b85be 0xfc04e8ac7056e 0x52c34188a680bf 0x902027c8c5009e))))) (q (q (q (q (w 0x18410a414b80c2 0x85601f872e80c3 0x18bc31684cb021d 0x98603a80d48483) (w 0x18aa132c2d1130d 0x1ce2139c62f04e6 0x11f434d4277807e 0x62e0c5817c84f3)) (q (w 0x80213ec1391639 0x1761db8b3d00ba 0x8065828409076d 0x45a13fc9d91265) (w 0x25c2143c62b16b6 0x131c3ae85011142 0x5427886130c8a 0xf041cd8134851b))) (q (q (w 0x6ca09ac06d0146 0x13a43428b6703f2 0x1cc01484d91486 0x10ac1dd80b68053) (w 0xebc05140b789fe 0x24e0ed82050126 0xa1a0fcc12f02b9 0xa4626c800d11d2)) (q (w 0x1c2c4458099090d 0x2a7a14ac85702ba 0x222c35c816d0aae 0x24404780a30e16) (w 0x12414880e7052a 0x342788a430032 0x136426984c51412 0x287c21a84f30852)))) (q (q (q (w 0xa4650f84f30fc2 0x287c279810b01b1 0x28bc0d4891f0e5e 0x1364148873d0e4a) (w 0x1314006828d08e6 0x10d42158136851b 0xa3452984ff09fa 0x140264137801a)) (q (w 0xe6c01483c9001e 0x11cc26984890096 0xcac08484c515ca 0x16079815700f2) (w 0x1cc0028a53016d 0x3cc262815700f2 0x184c09b81470942 0x89c143400589e2))) (q (q (w 0x7e2014c4d509b2 0xb94051803d01fe 0x12e308813d064e 0x3fc53980490461) (w 0x12600a80e701f2 0x1242026c13503f1 0x5b41cd80e50bde 0x1b405183c108be)) (q (w 0x1343a688570252 0x562026c4d309ee 0x2a0203cc9710122 0x13427d80790352) (w 0x10f4239800f0092 0xe1c36584168093 0xa4113810b029e 0x13dc06c8351087a)))))) (q (q (q (q (q (w 0x10f40068473009b 0x67c33f810a80f3 0x1e427d843501b2 0x1f84024843d08e6) (w 0x41a024c005098e 0xd9c0bb8189119e 0x1e63978611119a 0x10f439e800d0099)) (q (w 0x1aac0b3881e809b 0x10bc0cf86790cda 0x13427d8a27086a 0x131c076843d00f2) (w 0x1423980490e7a 0xc43254005801a 0x46c0bf866108e2 0x3b4168800d054a))) (q (q (w 0x23a4137829c8093 0x131c21e82d90b12 0x2b940798473001e 0x23a40ef404d800a) (w 0x1e657280ed08e2 0x246c031826f098e 0x14079804d1066 0x2ac0208536800b)) (q (w 0x64a020c59d03a2 0x2a843ae404d82de 0x184c32280b78f9a 0x1da439240d989e2) (w 0x1c6a072c1090276 0x5ea083c709036a 0xa40a781450bae 0x1f1c2f484c702be)))) (q (q (q (w 0x42e2308473001e 0x45409481f50c9d 0x1d343e2859309a6 0x89c315815f01f6) (w 0x13c4085860d098e 0x11cc007800508c2 0x10f419f410b81b2 0x1184085840d098e)) (q (w 0x42e239800f000a 0x46e1de82610781 0x88a09ac0d50865 0x2f203ac07503e6) (w 0xe4415880f5047e 0x124205ec249049a 0x3d61cd83a5026a 0x1d41348a310561))) (q (q (w 0x10d43538019047e 0x7ec08d8a2f1486 0xe2426984d501ea 0xa4c1a940f581da) (w 0x644ed80bd074a 0x19ec35586bb0d4a 0x67c33c86770cfa 0x13ec27e8435085e)) (q (w 0x11841c484c701ea 0x1844239800f000a 0x2f6085812f028e 0x15411182f10f95) (w 0x11ac23680d50772 0xe6c248844f028a 0x134c06e843d0236 0x10bc014405589aa))))) (q (q (q (q (w 0x11cc007846100aa 0x2f4085812f0c22 0x57c00284c701da 0x1423084c701ba) (w 0x452014c473001e 0x134c07284890736 0x131c06e815f01ba 0x184c08580290942)) (q (w 0x3c002846109e2 0x9ec053402988e6 0x21c40af811504b2 0x3740768a490c5e) (w 0x118426387e113f2 0xe8a014c029000a 0x291408e405583ce 0x24e00a8092814f))) (q (q (w 0x186a05ec1290ebd 0xc9a06ac5ff039a 0x541af826705c6 0x10ec220801681bb) (w 0x3d600a8ac281cb 0x83a05dc63f0175 0x66a085c015098e 0x4ec19189af00c2)) (q (w 0x21c10b406186b6 0x6dc00f820b0486 0xbea00fc1a51236 0x131c40340878692) (w 0x17fc110410b8216 0x46e00a871e822b 0x2d8209ac60d15f1 0x131c4044137936a)))) (q (q (q (w 0x384068410b8216 0x2c14248413d80da 0xa6c0d84145832a 0xebc2ae83ad007a) (w 0x147410280e30a5e 0x9d2071c1d90c22 0x143a01dc0150076 0x190c47d414f802a)) (q (w 0x64e0858159904a 0x4443381150c45 0x2bac273875c822b 0x42c25e81930926) (w 0x27c40b8016834b 0x18f424984bd030e 0x27e0858193034a 0x8624a86430041))) (q (q (w 0x1d7c085c0150cb9 0x5dc0c480dc830f 0x376308891f0276 0x28ba09dc7cf0ebe) (w 0xd2434e84fd098a 0x12b20c4c7e5068e 0x27d4244808d0056 0x54391848f142a)) (q (w 0x34606881568057 0x62209ec13d02ad 0x27c40d8b830fda 0x6a41b341579042) (w 0x16dc10482808313 0xac07084430b3e 0x123c060809b14ca 0x674391818906ba))))))))) (q (q (q (q (q (q (q (q (w 0x20940d484a102ae 0xae00a87431012 0x23406384290a01 0x5450a89a70132) (w 0x3440d484a1027a 0x209404f87431012 0x1e8c00440d18056 0x2340be81090086)) (q (w 0x269c0b88b350132 0x18340d48a15002e 0x2600a8a6d03b6 0x2344d3819106cd) (w 0x110c070809d0186 0x67439184a10012 0x202416881a901a2 0x54412802b0e86))) (q (q (w 0x1a7451784fc8013 0xd1c1a4869a8057 0x1d0c07980088087 0x2282004c13b0ebe) (w 0xe1c08b408d802a 0x11b4238862b08a6 0x5bc05582668133 0xdc04b817d0072)) (q (w 0x2742cd8057151a 0x5416580e10886 0x18345578016806f 0x123c04d80c114ca) (w 0xdc50a848906ce 0x1c8c16587690212 0x204c2a4819d0ebe 0x209400484a1036a)))) (q (q (q (w 0x2600a87431012 0x2d842fd814b1675 0x4dc1f74037960a 0x5413340398336) (w 0x25e00a848e80af 0x28fa055c0150571 0x5447040c1802a 0x32e00a80ca81a3)) (q (w 0x269a09bc0150509 0x54182413b802a 0x52e00a8a68827b 0x19a092c0150249) (w 0x541224067802a 0x5600a805e82af 0x46a004c1590011 0xdc0cd405f8c86))) (q (q (w 0x117c0b68144806f 0x24ec05141458252 0x17bc2f6812910ae 0x5dc04b836a82b3) (w 0x1d7c322816f86e2 0x39c0d08b4282ef 0x3e405141899042 0x225207cc16302c2)) (q (w 0x3e409181ab0146 0x28c3b6814482c3 0xe240c4885702b2 0x58e04f881b0012) (w 0x58a0c4c43513c5 0x58e3af81a9127a 0x28ba0b0c1610011 0x64621a84fb049e))))) (q (q (q (q (w 0x1c8a0c9ca150455 0xd3c34e81911516 0x261c5c18363069a 0x64641087ed05a2) (w 0x285400a81890e45 0xdc17182e509a6 0x1f3c1ad884f175e 0x206c04f81290322)) (q (w 0x563af800902c6 0xde44c8ac70fdd 0x5640480151049 0x2400a849502c1) (w 0x4a427381d282c7 0x1f3c1b1834d0ebe 0x2400a84950256 0x87200ac81b02c6))) (q (q (w 0x58e0ad8b430406 0x5f40ca80a11429 0x17e40f0805707de 0x5cc3af816d13ce) (w 0x28c04a809108be 0x6a40b1860d02ba 0x2400a81db02c2 0x2460bb8009017a)) (q (w 0x14dc0db817f05f1 0xb4407d862b0b26 0x4a40c940958ace 0xf8c51784fa8143) (w 0xd441a7869d0142 0x204c1f98095069a 0x1fb4239843503aa 0x209440480151042)))) (q (q (q (w 0x24416889870012 0x2d0c5424091813e 0x117404b81350136 0x25650a87bf0142) (w 0x2740ad899f006d 0x29b416580951656 0x2443e740378252 0x2401b872306aa)) (q (w 0x62a01bc825002a 0x27404280c31686 0x2540608b2b0886 0x4a453682cb02aa) (w 0x2140488722810b 0x5401b812b0f9e 0xde3af8009104a 0x2401b81870029))) (q (q (w 0x1f3430b801e8013 0x1d7439080dd011a 0xaa00ac011033a 0x1f945c183470692) (w 0x1f3406e875c803f 0x287c217801f0057 0x1fa440e8421002a 0x4404f87411032)) (q (w 0x3743a940158012 0x54403401f8f86 0x89200ac0090926 0x26201bc1ed1462) (w 0x6d45ab83890692 0x1d0440c87e90842 0x124c4038011010b 0x56004809f002a)))))) (q (q (q (q (q (w 0x540ff88f11021 0x2143a080090c12 0x2160048011013e 0x1d0407981ff122d) (w 0x2400a8609013e 0x6d458a88108123 0x240488085100e 0x139c25f81d2812b)) (q (w 0x1cbc1b1834d0e4a 0x1cec39b8641022a 0x21400a80950022 0x2401680090122) (w 0x14dc1fb8bd0802b 0x5e42ce81d10486 0x50400a408584aa 0x6d440540918012))) (q (q (w 0x9b204ac011016a 0x6b4491409d901a 0x41a04fc7390cd6 0x27e04f81d51232) (w 0x27a050ca0304d9 0x18fc048860914d6 0x27204fc009002a 0x1f604a807d1406)) (q (w 0x3dc0da814f0f89 0x1ce203ec57300fa 0x15cc04a807d0bd2 0x200c05087c280fb) (w 0x443488a771002 0x25406f80f6812b 0x2544b78736812b 0x2431f809f00fa)))) (q (q (q (w 0x240168091002a 0x9542d980668013 0x183c10281c30aba 0x1d0a00ac51d03b2) (w 0x16600487fd00b2 0x19e3218a4b0455 0x243fe892d0e85 0x19c23a851680fb)) (q (w 0x2024321892905de 0xd6c084882500fa 0x1d0c02c81130f9e 0x1d7c004849f0ffa) (w 0x19e088863480b3 0x1f600486870ff9 0xd9c165804d0155 0x1361ad81270646))) (q (q (w 0x1f43e788250ebe 0x23c44a405980b2 0x209402f847a80fb 0x243fe80591012) (w 0x23e016874080b3 0x3e2048c16f0eb9 0xb43924095823e 0x164495808e805b)) (q (w 0x201c26380090ff6 0x1d74320816e813b 0x27c52080b6813f 0x1fec32080111032) (w 0x23c02c809d0012 0x2401a409d80b2 0x162004c059013a 0x1d3201ac09d0296))))) (q (q (q (q (w 0x86404e409f8296 0x28604e80590c7e 0x4400488d70f8d 0x209a05bc0a100b2) (w 0x237c067810d09b6 0x1f2422880f316d6 0x2405080b7126e 0x27407a80588013)) (q (w 0xd402c802d0012 0x1a6c0b5827e8013 0x2764337402d9406 0xce426a883f02d2) (w 0xbc5018a27069e 0xb4417b80e9116a 0xd603f80fc805f 0x2430986450121))) (q (q (w 0x56071801480b3 0x1ce1d280730781 0x22009c02f0025 0xc2406c40918052) (w 0x1c843618320813b 0x4c04683470086 0x2743e689f910e2 0x118430986450eba)) (q (w 0x201c0048059103a 0x47409940138e82 0xd2401640038006 0x9e2021c7e500c6) (w 0x7bc23f40598066 0x52449983150512 0xb44077805901d2 0xe00181c8811b)))) (q (q (q (w 0xf204ec0010011 0x65c227816d026a 0x230408485dd069a 0x9409986e3034e) (w 0xb434f816b09ce 0xb4403180cd0eba 0x2042016c819103a 0x563e6801500ca)) (q (w 0x5443880330059 0x5600980f31032 0x18da016c9f90119 0x19612986390172) (w 0xe411285fb00a9 0xa0c1ad8721055a 0x31c01d803c8073 0xb0404d80e5014a))) (q (q (w 0x19414181370072 0xcf40cd817102da 0x206440e84e706b6 0x144408875d0f9a) (w 0x21c0a98109005a 0x20743f480331246 0x4c00a80f30106 0x5404e87fa802b)) (q (w 0xe7c28d86f4802b 0xc437183bf0786 0x19fc0d1807f00b2 0x1a6c34e869f02a2) (w 0x1fa427882d103ee 0xe61388033103a 0x4c3fd80f30056 0xa4c31b402b802a))))))) (q (q (q (q (q (q (w 0xf9c13889530cce 0xcc1d080d70afe 0x24000802a8077 0x1d7427380608057) (w 0xe629f80390f9a 0x1fa401c803b0ff5 0x5401580f3103a 0x1fd2009c7410026)) (q (w 0x560048801000a 0xae3e180050f81 0x8c29785f90c41 0x76c0d4807b0416) (w 0x13542454023840a 0x131452f84150b5a 0x1bec1fc81508073 0x21c401c88b10df2))) (q (q (w 0x18c03c4039819a 0x21c4079891b098e 0x1560e280428077 0x15c2cd83610285) (w 0x1041a6808903c2 0x1ffc460813b0a3a 0x10c02a816b004a 0x1284079803300c6)) (q (w 0x200c3f887530c1a 0x184c43880cd0076 0x4c00a81db0012 0x26200ac0090056) (w 0x131c138843d11d2 0x8c3e8402581e6 0x1fc2012c0250fba 0x5401288010046)))) (q (q (q (w 0xb401c40158026 0x118440a87c70047 0x8a012c083045e 0x8e041822f08c2) (w 0x13d4279844f10f9 0x294c490860d09a6 0xb4401187f70fc2 0x8c01487c08047)) (q (w 0x8e0048015004a 0x200c3e1802d0a91 0x20c11784610046 0xc3c1124023802a) (w 0x20c403240259462 0x20c012822f0053 0x8c184800f0612 0x5ac3574015802a))) (q (q (w 0x3cc019806306da 0x33443886430352 0x28aa011c013002a 0x161c31b86430352) (w 0x8e00a80130046 0x1043e280470191 0x1f1c0ed836d012e 0x4c0d486430e9a)) (q (w 0x4a011c0150046 0x8e0118015029e 0x162015c05f0ead 0x3bc02f875901e6) (w 0x3c014402d85a2 0x4c012822f005a 0x8c0418461002a 0x8e02f874c802b))))) (q (q (q (q (w 0x2200ac09d0029 0x6a45a54025800a 0xb61a3802e8053 0x602017c2d11529) (w 0x146454985dd08b6 0xbc099828b046e 0xb440fb8871163e 0x13e4087862a8073)) (q (w 0xc437183c3085e 0x54401c89d9029a 0xb440fb869b005e 0x2a0c0168b1f10e2) (w 0x18d42a08234805b 0x1b340878a610c56 0xefc1e1839f0862 0x5340d180310dc6))) (q (q (w 0xe433f815113b2 0x7dc019869d0d36 0xbe58f887105a2 0xb6016880301e6) (w 0x10bc2ca80730005 0x18e41ba8a2f0c56 0x94c32a86850c6e 0xcc007869d0d36)) (q (w 0x29c0a9400384e2 0x1a7434d865516ce 0x6cc17c85d902f6 0x16ac48a4031801e) (w 0xb40d480310006 0x5413880330026 0x15340bd81fc8007 0xc1bb800b06f6)))) (q (q (q (w 0xb4007803304e2 0x1fc2001c0f3002a 0x540168003003e 0xbc2c38a548007) (w 0x190c27881a901e6 0xd5c21f801c8017 0x137c2518a610b26 0x18dc31c86e10b52)) (q (w 0x3c27882530d3a 0x742d58a54803b 0x6a413880330c86 0x4c00180f30016) (w 0x9b2001c09d002a 0x18da005c1f10a96 0x28e412982250a8e 0x2c0078033010e))) (q (q (w 0xd4041803708c2 0x6e41358a12803b 0x13dc01983aa803f 0x7c491801d11c6) (w 0xdc230800b001e 0x1764522401d8106 0x2982016c7ad05ee 0x16a426f83c7021e)) (q (w 0x94c31c86370dc2 0x7401683470d3a 0x2c007803700a2 0x7c041815308c2) (w 0x2740798003002a 0x2e2d486f48007 0xc009811b0e49 0x4c04887370c86)))))) (q (q (q (q (q (w 0xe04e80030e6a 0x12ac0cf842d04b9 0x28bc27e84fb0c6a 0x194433b869d001a) (w 0x28c44a803c8027 0x5607c8123025a 0xc06d80210005 0x8440c401d837a)) (q (w 0x760de8003003a 0x3ac55a81110c6d 0x33418f84c10716 0x200c0a3800d10e2) (w 0x201c40080930f86 0x6f400e87ff0006 0x3e403e889c803b 0x125400a401f8006))) (q (q (w 0xbe0f28002805b 0x2c200ac0150005 0x342018c003005a 0x201c0d487530082) (w 0xc400e880103b2 0x22ca00ec0090002 0x135c5b68a27065e 0xc60668871003a)) (q (w 0x3e404a80ff108d 0x126c00180310ea2 0x7427880090c26 0x14fc00e80050a7e) (w 0x6bc09040318012 0x7426b80090062 0x126c00f40338a7e 0x13c430980330f82)))) (q (q (q (w 0xc4004853f003a 0x2429f801d000a 0xd34116821a803b 0x1240d4893c803f) (w 0x12ec3a8816f0c8a 0xc0a386130162 0x1912018c009013a 0x1d44019caa1009a)) (q (w 0xd600480030c26 0x27401887c10162 0xc200ac0150063 0x7c1b34025804a) (w 0xb4459c82f9036e 0x134c540401f8006 0x28c0ad8159028a 0x1d4c40381a9003e))) (q (q (w 0x7400a8495005e 0x7e01280310006 0x7c012802d0f85 0x1ffa00fc0310006) (w 0x86c0e781b7128a 0x39c33a820700ee 0x6a4097861103f2 0x147c17a85fc804b)) (q (w 0x117c0ba80851536 0x28c0ad818305ca 0x184c02580250196 0x1400f812f0c22) (w 0xc400a8003092a 0x144038009003a 0xc400a84950012 0x843a940058006))))) (q (q (q (q (w 0x43a00ac0030122 0x29640f5862b07c6 0x74c34f84ed09d6 0xe242a5834d069e) (w 0x340f883630da6 0x144fc8265028e 0x2a00ec0030252 0x134c044863507c6)) (q (w 0xd341a781d30d3e 0x7c41b186d30a96 0x27e41328147001a 0x2e0018129000a) (w 0x24400580211001 0x16a44b0401f8006 0x1d2012c0050eb6 0x1fe419f801905e6))) (q (q (w 0xd3c34d8241004a 0x200c40085e906c6 0x5400f84950122 0xc0a3800d13f2) (w 0x1d7400ac00504ca 0x206400e800a8033 0x201a005c0150032 0xc00584950122)) (q (w 0x843e1400b802a 0x2c3e680030122 0x1d4c010875c8017 0x283200ac0030122) (w 0x18e431b817f0816 0x660018147001a 0x1b404080e10e31 0x149c0df84b4803b)))) (q (q (q (w 0x1a7c00e846f0dea 0x341f18019069e 0x9942398003028e 0x144fc88071006) (w 0x2a7c04d8a848033 0x267457c80970cea 0x183400b845d02e2 0x256a00ec0890252)) (q (w 0xfcc3ff81bf096a 0x544038019003a 0x14001800b0122 0xc00a800b0216) (w 0x1f0a00ec74d0033 0x6400e80910216 0xca005c0030016 0x541ad8b8d10a6))) (q (q (w 0x184c001800b0c22 0x7ec009400b8012 0x19cc499805302ce 0x3b434e80ad04b2) (w 0x131c1288a4913f2 0x9940a3800d0fee 0x2c090800303ae 0x240008009000a)) (q (w 0x24000800b0162 0x2c058800b006a 0xfc001c0090002 0x26001825a800b) (w 0x2e00182570e69 0xe9406986630d35 0x120c18c83130b56 0x172a009c1f10c6e)))))))) (q (q (q (q (q (q (w 0x8a401b854b04d2 0x5604181f113d6 0x9cc08b83e903b9 0x11bc19b84d50c56) (w 0x284200cc0030106 0x1154013401d8742 0x45c1c3842f117e 0x18ac13984d50132)) (q (w 0x1cf4263815f087a 0x280c0018521007e 0x860028740803f 0xb8418b80e700d1) (w 0x9600182fd00d6 0xc21b83070079 0x6a4105824300b6 0xc17e806b039e))) (q (q (w 0x131c3f08018804f 0x94501801f0a42 0x7e0e08a728033 0x2392012c0030479) (w 0xc022863f0c12 0xc131402d8ae6 0xc6001828e805f 0xd2a019c00305c1)) (q (w 0xc17640358006 0xee00182fc8073 0xb7a01fc00305b9 0xc0e340418006) (w 0x11e001831c8087 0xd12024c0030601 0xc045404b8006 0x146001836e809b)))) (q (q (q (w 0xfc2029c0030201 0xc20e40558006 0x16e001841e80b3 0x109a003c003000d) (w 0xc59340618006 0x196001844a80c7 0x115a034c0030279 0xc123406d8006)) (q (w 0x116001804480e7 0xe5203ac0030231 0xc19640778006 0x1ae001806a80f3) (w 0x61203dc0030249 0xc0c6407d8006 0x206001815680ff 0x9da042c00302c9))) (q (q (w 0xc02e40878006 0x226001821480bb 0x412045c0030475 0xc027408d8006) (w 0x13e00287368007 0x63c00984c304e5 0xc4c2ed82d7117e 0x1b3c319401383e2)) (q (w 0x2463218a1b06da 0x280c2398013069a 0x1439b873d03e2 0x291a009c0270032) (w 0x4c39a801d00be 0x6401380050e6e 0x6402740138042 0x8cc1b48212803b))))) (q (q (q (q (w 0x292c5ac404f8aba 0x18d402b84d30012 0x183402785a70b62 0xfcc306808b0c86) (w 0x159c3a180010e6a 0x1cec008851d00ea 0x74009803b000a 0xc15d40138042)) (q (w 0xc4c18c85db05ae 0xd3c3fc80728007 0x8a401b82af0006 0x56041846f002a) (w 0x280c290802703e2 0x6400988071006 0x20ac1378006803b 0x84c31682230506))) (q (q (w 0x8cc2ae859303ce 0x18342b3851d00da 0x12f4046813a800f 0x1cc26987530082) (w 0x18dc31a805706a2 0xec00385a70b62 0x51c30984a100ea 0x6440180270106)) (q (w 0x201c00e88010026 0x6e00c801b0032 0x201c00d802d1011 0x6e00981470032) (w 0x7631b8587031d 0x8623786a902a5 0x560f8854b0029 0x4c0138a030a42)))) (q (q (q (w 0x2d740628342805b 0x132c506403787c6 0x16b4380801f0382 0xa00fc1ef03d2) (w 0x8941118a3104d2 0x11bc31b8639003e 0xc4401040038106 0x24426584c303de)) (q (w 0x20c40a814700e6 0x20540018351069a 0x18dc2c38002803f 0x2401b80168007) (w 0x169c2d8863500ae 0x64501803b000e 0xfcc03a851d08e6 0x1ac436e40078c1a))) (q (q (w 0x288452984df006a 0xd3c003824b0796 0x7c041846f0006 0x6c2398027005a) (w 0x148450180190026 0x2600080b0800f 0x190c0a3849f0681 0x5c008802a802f)) (q (w 0x6c0038009005a 0xd9410040078026 0x4e413e84af00ba 0x17ec3ae84e702de) (w 0x164019802f00f2 0xec035808500ca 0x130c1a180668013 0x7e03980178996)))))) (q (q (q (q (q (w 0x54237800306a2 0x280c29080090106 0x207400d80130032 0x182001c473000e) (w 0x24dc06a806b039a 0x209400888190c82 0x1c00187fb0002 0x1f0a001c0130036)) (q (w 0xc00c87cd0046 0x1e2278bb68007 0x2600080050e85 0xf2009c07f0005) (w 0x1c9200ac13100aa 0x240058077000a 0x154040400b8006 0xd9c0db81ca8033))) (q (q (w 0x1a4005803b0092 0x1fea005c0030026 0x2c53b803f0032 0x4fc02540138006) (w 0x1440098473000a 0x2c305807b00d2 0x1ec00a80030076 0xfc03480510c16)) (q (w 0x78a001c0030016 0xc7c0c7400b80a6 0x2c01240138982 0x1d52005c0030082) (w 0x1c200ac00300b6 0xf40738139000e 0xc41a6803300b2 0x6a4068836700fa)))) (q (q (q (w 0x1284023816f0c8a 0x1c92003c015000a 0x4a00ac08900ee 0x5bc32281a9127a) (w 0x1d4c40187d50ffe 0x1932003c003000e 0x28c451c83d500de 0x28b4056821f0446)) (q (w 0xe4c29485230332 0x18ac13980b308d6 0x1cf400684c7063e 0xc0268087000a) (w 0xc002804d002a 0x1fe40dd8016801b 0x741a7835104be 0x1439b831f0986))) (q (q (w 0xc3ff87d51006 0x1acc5168034802b 0x12a42c689d90a46 0x18c31c818f0152) (w 0x18bc54c862b04e6 0x1439b8015063e 0x343ff87d51006 0x1d4a00ac0070006)) (q (w 0x3400a87c300ee 0x16c3f94007800e 0x1e00180070fe2 0x2042006c0f10089) (w 0x1824006880700b6 0x2ea006c0070006 0x1c00287fb093a 0x22dc384400d801a))))) (q (q (q (q (w 0x1ce431f89190716 0x13400180050e82 0x36003800d0006 0x1e0068211000d) (w 0x2ac16183610015 0x1d7c1ad891f0352 0x171c00088250f9e 0x1a004c0070012)) (q (w 0x2b1404f400b8d0e 0x11cc002849d0072 0x2600380090016 0x1c0048bc71021) (w 0x252c3a940098006 0x1a005c03f0212 0x44081400d8002 0x8e4089800d1012))) (q (q (w 0x56003800908e6 0x44400800b16d5 0x543e1800d1012 0x1d52003c009000e) (w 0xc003881100be 0x1c02f87248013 0x602002c0050e82 0x1c278801d069e)) (q (w 0x146438b80bf1406 0x13041a880eb003e 0x1c27880130716 0xc00480af1406) (w 0x2e01480068007 0x18d420a85470121 0x1be40098343069a 0x130407588f70d56)))) (w 0xc7c501800b0716 0x140a3800709e2 0x16001800f0012 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,991319),(1,704567),(2,1974358),(3,224),(4,100),(5,1974312),(8,2040039),(21,132506588029030),(33,136901949841558),(47,16175079583),(59,14429905055),(68,12214255640),(71,16712073240),(90,16710942744),(167,16175079607),(262,963870386418819095),(712,463926292795285545),(1179,463918594066292761),(1461,6912925718)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2678449 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (w 0xc3e680770eb9 0x4001c0050ff6 0x16003805f0ebe 0x2405a85910111) (w 0x2600580050006 0x2c00889370055 0x240018005000e 0x2dac02f820c8017)) (q (w 0x1c004800b0f8e 0x14008800308e6 0x2092002c007029e 0x600180050002) (w 0x1f343ae835b0085 0x23c5b581090226 0x1400080111032 0x6)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h14 h15 h28 h36 h42 h44 h52 h56 h58 h59 h62 h63 h64 h78 h80 h92 h94 h96 h100 h106 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2678449 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4134,(R u1 Z3 1),(R u1 Z3 1)⟩,Z962,(R u37 Z1959 37),(R u121 Z2976 121)⟩,⟨(R u36 Z160 36),(R Z1128 u94 94),Z2201,Z3475⟩,⟨(R u78 Z497 78),(R (R Z1337 u92 92) u94 94),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3825⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R u101 (R u65 Z1703 65) 101),(R Z2698 u100 100),Z4003⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4156,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1012 u52 52) u148 148),(R u101 Z1998 101),(R Z3103 u92 92)⟩,⟨(R u78 Z293 78),(R u85 Z1168 85),(R (R Z2275 u100 100) u106 106),Z3545⟩,⟨Z541,Z1387,Z2541,(R Z3914 u56 56)⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),(R u36 Z1773 36),(R Z2800 u126 126),Z4028⟩⟩,⟨⟨(R u65 Z68 65),(R Z1040 u92 92),Z2052,(R u96 Z3309 96)⟩,⟨(R Z400 u80 80),(R u96 Z1222 96),(R u62 Z2332 62),Z3610⟩,⟨Z561,(R u85 Z1490 85),Z2606,(R Z3936 u56 56)⟩,⟨Z899,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2894,Z4055⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1068 85),(R u121 Z2109 121),Z3424⟩,⟨(R u65 Z449 65),(R u121 Z1271 121),Z2409,Z3755⟩,⟨(R (R Z614 u80 80) u92 92),Z1596,Z2644,Z3981⟩,⟨Z930,(R u101 (R Z1904 u69 69) 101),(R u121 Z2931 121),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4138,(R u1 Z10 1),(R u1 Z10 1)⟩,Z971,(R u37 Z1970 37),(R u121 Z3028 121)⟩,⟨Z175,(R u21 Z1133 21),Z2218,Z3495⟩,⟨Z512,Z1341,Z2475,Z3895⟩,⟨Z764,(R u36 Z1724 36),(R u37 (R u21 Z2719 21) 37),Z4008⟩⟩,⟨⟨(R u1 Z38 1),Z1016,Z2011,(R u62 Z3178 62)⟩,⟨Z335,Z1180,(R u37 Z2287 37),Z3551⟩,⟨Z545,(R Z1391 u92 92),Z2560,Z3921⟩,⟨(R u21 (R u1 Z842 1) 21),Z1785,(R u63 Z2823 63),Z4034⟩⟩,⟨⟨Z88,(R u21 Z1046 21),(R Z2059 u100 100),Z3318⟩,⟨Z406,(R u96 Z1226 96),(R u62 Z2343 62),Z3647⟩,⟨Z566,(R u62 Z1518 62),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3963 u15 15)⟩,⟨Z906,(R u37 Z1880 37),Z2903,Z4059⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1077 21),(R u42 Z2135 42),Z3430⟩,⟨Z462,Z1282,Z2417,Z3769⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u96 (R (R Z1654 u92 92) u94 94) 96),Z2675,Z3985⟩,⟨Z941,(R u37 Z1908 37),(R u121 Z2935 121),(R Z4095 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4144 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,Z982,(R Z1983 u167 167),(R u121 Z3041 121)⟩,⟨Z184,(R u21 Z1143 21),Z2222,Z3501⟩,⟨Z521,Z1358,(R Z2484 u80 80),Z3901⟩,⟨Z770,(R u42 Z1729 42),(R u101 (R u85 Z2746 85) 101),Z4017⟩⟩,⟨⟨(R u1 Z44 1),Z1027,(R u36 Z2024 36),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z352 u69 69),(R (R Z1206 u32 32) u56 56),(R u101 Z2311 101),Z3599⟩,⟨Z550,(R u21 Z1449 21),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3926⟩,⟨(R u85 (R u65 Z868 65) 85),Z1810,Z2839,Z4041⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1057 21),(R u57 (R u42 Z2067 42) 57),Z3323⟩,⟨(R u1 Z417 1),(R u57 Z1239 57),(R (R Z2376 u106 106) u126 126),Z3665⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u63 Z1571 63),Z2630,(R Z3971 u15 15)⟩,⟨Z922,(R u101 Z1890 101),Z2909,Z4083⟩⟩,⟨⟨Z149,(R u21 Z1083 21),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3446⟩,⟨(R u42 Z474 42),Z1296,Z2435,Z3811⟩,⟨(R u78 Z648 78),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),Z2682,Z3991⟩,⟨Z945,(R u101 Z1932 101),(R u121 Z2939 121),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4150 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,Z989,(R u101 Z1988 101),Z3099⟩,⟨(R u78 Z284 78),(R u85 Z1157 85),Z2268,Z3519⟩,⟨(R Z533 u15 15),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u57 Z2490 57),Z3909⟩,⟨(R Z774 u80 80),(R (R Z1762 u100 100) u106 106),(R Z2776 u56 56),Z4024⟩⟩,⟨⟨(R u65 Z64 65),(R Z1036 u92 92),Z2045,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z382,(R u96 Z1217 96),(R u101 Z2322 101),Z3604⟩,⟨Z556,(R (R Z1470 u61 61) u157 157),Z2591,Z3932⟩,⟨Z894,(R u36 Z1822 36),Z2887,Z4045⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1062 85),(R u57 Z2080 57),Z3328⟩,⟨(R u65 Z437 65),(R u57 Z1251 57),(R u63 Z2390 63),Z3689⟩,⟨Z600,(R u96 Z1584 96),Z2639,(R Z3975 u15 15)⟩,⟨Z926,(R u101 Z1895 101),(R u57 Z2927 57),Z4087⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1106 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3470⟩,⟨(R u78 Z486 78),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2450,Z3820⟩,⟨(R Z670 u69 69),(R u37 (R u1 Z1677 1) 37),Z2691,Z3999⟩,⟨Z955,(R u101 Z1938 101),(R u121 Z2943 121),Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4135,(R u1 Z5 1),(R u1 Z5 1)⟩,Z967,(R u37 Z1960 37),(R u121 Z2981 121)⟩,⟨(R u36 Z161 36),Z1129,Z2205,Z3488⟩,⟨Z499,(R Z1338 u92 92),Z2467,Z3854⟩,⟨(R (R u78 Z722 78) u94 94),(R u101 (R u65 Z1704 65) 101),Z2700,Z4004⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4157,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1999 101),(R Z3104 u92 92)⟩,⟨(R Z296 u69 69),(R u85 Z1169 85),Z2276,Z3546⟩,⟨Z542,(R Z1388 u92 92),Z2547,Z3915⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u36 Z1774 36),(R Z2803 u126 126),Z4029⟩⟩,⟨⟨(R u65 Z69 65),(R Z1041 u92 92),Z2053,(R u96 Z3310 96)⟩,⟨(R Z403 u80 80),(R u96 Z1223 96),(R u62 (R u42 Z2335 42) 62),Z3612⟩,⟨Z562,(R u85 Z1493 85),Z2607,Z3937⟩,⟨Z901,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2895,Z4056⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1069 85),(R Z2112 u106 106),Z3425⟩,⟨(R u65 Z450 65),(R u121 Z1274 121),Z2412,Z3756⟩,⟨(R (R Z616 u80 80) u92 92),(R Z1605 u127 127),Z2645,Z3982⟩,⟨Z932,Z1905,(R u121 Z2932 121),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4141,(R u1 Z11 1),(R u1 Z11 1)⟩,Z972,(R u37 Z1972 37),(R u121 Z3029 121)⟩,⟨Z178,(R u21 Z1140 21),Z2219,Z3496⟩,⟨Z515,Z1352,Z2478,(R Z3897 u15 15)⟩,⟨Z765,(R u42 (R u36 Z1726 36) 42),(R u101 (R u85 Z2736 85) 101),(R Z4009 u56 56)⟩⟩,⟨⟨(R u1 Z39 1),Z1021,(R u36 Z2016 36),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z343,Z1182,(R (R Z2299 u61 61) u173 173),Z3559⟩,⟨Z546,(R Z1392 u92 92),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3922⟩,⟨(R u21 (R u1 Z847 1) 21),Z1791,(R u63 Z2824 63),Z4036⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1048 21),(R Z2062 u100 100),Z3319⟩,⟨(R u1 Z408 1),(R u96 Z1228 96),(R u62 (R u42 Z2346 42) 62),Z3649⟩,⟨Z567,(R (R Z1521 u14 14) u32 32),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3964 u15 15)⟩,⟨Z908,(R u37 Z1885 37),Z2906,Z4060⟩⟩,⟨⟨Z139,(R u21 Z1078 21),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3441⟩,⟨(R u42 Z463 42),Z1288,Z2421,Z3773⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),Z2677,Z3986⟩,⟨Z942,(R u37 Z1910 37),(R u121 Z2936 121),(R Z4096 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4145,(R u65 Z21 65),(R u65 Z21 65)⟩,Z983,(R u101 Z1985 101),Z3052⟩,⟨(R Z189 u100 100),(R u21 Z1144 21),Z2255,Z3505⟩,⟨Z522,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2485 u80 80),Z3902⟩,⟨(R Z771 u80 80),(R u42 Z1732 42),Z2753,Z4018⟩⟩,⟨⟨(R u1 Z45 1),Z1028,Z2026,(R u63 Z3231 63)⟩,⟨Z353,(R u96 Z1213 96),(R u101 Z2313 101),Z3601⟩,⟨Z551,(R u21 Z1452 21),Z2588,Z3927⟩,⟨(R u85 (R u65 Z873 65) 85),Z1811,Z2851,Z4042⟩⟩,⟨⟨(R u1 Z103 1),(R u21 (R Z1059 u5 5) 21),(R u57 (R u42 Z2070 42) 57),Z3325⟩,⟨(R u1 Z420 1),(R u57 Z1242 57),Z2382,Z3666⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z1574 u15 15) u32 32),Z2632,(R Z3972 u15 15)⟩,⟨Z923,(R u101 Z1891 101),Z2910,Z4084⟩⟩,⟨⟨(R u36 Z150 36),(R u21 Z1085 21),Z2170,Z3447⟩,⟨(R u42 Z475 42),Z1305,Z2437,Z3816⟩,⟨(R u78 Z650 78),Z1659,Z2684,Z3992⟩,⟨Z946,(R u101 Z1933 101),(R u121 Z2940 121),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4151,(R u65 Z26 65),(R u65 Z26 65)⟩,Z992,(R u101 Z1995 101),(R Z3100 u92 92)⟩,⟨(R u78 Z287 78),(R u85 Z1159 85),(R (R Z2270 u100 100) u106 106),Z3521⟩,⟨(R Z534 u15 15),Z1378,Z2511,Z3910⟩,⟨(R Z775 u80 80),Z1765,Z2791,Z4025⟩⟩,⟨⟨(R u65 Z65 65),(R Z1037 u92 92),Z2046,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z383,Z1218,Z2325,Z3606⟩,⟨Z557,(R u85 Z1484 85),Z2592,Z3933⟩,⟨Z896,(R u36 Z1831 36),Z2888,(R Z4046 u56 56)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1064 85),(R u57 Z2083 57),Z3412⟩,⟨(R u65 Z441 65),Z1256,(R u63 Z2394 63),Z3690⟩,⟨Z606,(R u96 Z1585 96),Z2641,(R Z3976 u15 15)⟩,⟨Z927,(R u101 Z1896 101),(R u57 Z2928 57),Z4088⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1108 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3471⟩,⟨Z488,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3821⟩,⟨(R u78 Z704 78),(R u37 (R u1 Z1678 1) 37),(R Z2694 u100 100),Z4000⟩,⟨Z956,(R u101 Z1939 101),(R u121 Z2944 121),(R Z4129 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4136,(R u1 Z7 1),(R u1 Z7 1)⟩,Z969,(R u37 Z1961 37),(R (R Z2998 u106 106) u126 126)⟩,⟨Z172,(R u21 Z1130 21),Z2214,Z3491⟩,⟨(R u78 Z502 78),(R Z1339 u94 94),Z2472,Z3866⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),Z1712,(R u37 (R u21 Z2710 21) 37),Z4006⟩⟩,⟨⟨⟨Z35,(R Z4162 u56 56),Z35,Z35⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z2000 101),(R u121 Z3150 121)⟩,⟨Z331,(R u85 Z1170 85),(R u37 Z2278 37),Z3548⟩,⟨Z543,(R Z1389 u92 92),Z2548,(R Z3919 u15 15)⟩,⟨Z830,(R u36 Z1775 36),(R Z2804 u126 126),(R Z4030 u56 56)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1044 21),Z2057,(R (R Z3311 u126 126) u127 127)⟩,⟨(R Z404 u80 80),Z1224,(R u42 Z2340 42),Z3613⟩,⟨Z563,(R Z1496 u94 94),Z2610,(R Z3961 u15 15)⟩,⟨Z903,(R u37 Z1873 37),Z2897,Z4057⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1073 85),(R u42 Z2122 42),Z3427⟩,⟨Z455,(R u121 Z1277 121),Z2413,Z3757⟩,⟨(R (R Z617 u80 80) u92 92),(R u96 Z1641 96),Z2646,Z3983⟩,⟨Z934,(R u37 Z1906 37),(R u121 Z2933 121),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4142,(R u1 Z15 1),(R u1 Z15 1)⟩,Z980,(R u37 Z1973 37),(R u121 Z3039 121)⟩,⟨Z179,(R u21 Z1141 21),Z2220,Z3498⟩,⟨Z516,Z1353,Z2482,Z3899⟩,⟨Z766,(R u42 (R u36 Z1727 36) 42),(R u101 (R u85 Z2742 85) 101),(R Z4010 u56 56)⟩⟩,⟨⟨(R u1 Z40 1),Z1022,Z2020,(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R Z348 u69 69),Z1188,(R u101 Z2304 101),Z3560⟩,⟨Z547,Z1393,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3923⟩,⟨(R u21 (R u1 Z849 1) 21),Z1808,(R Z2829 u56 56),Z4037⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1050 21),(R Z2063 u100 100),Z3321⟩,⟨(R u1 Z414 1),Z1231,(R u78 Z2359 78),Z3661⟩,⟨Z570,Z1553,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3965 u15 15)⟩,⟨Z920,(R u37 (R Z1888 u5 5) 37),Z2907,(R Z4061 u56 56)⟩⟩,⟨⟨Z141,(R u21 Z1080 21),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3443⟩,⟨(R u42 Z469 42),Z1293,Z2426,Z3774⟩,⟨(R u78 Z645 78),(R u96 (R (R Z1656 u80 80) u94 94) 96),Z2678,Z3989⟩,⟨Z943,(R u37 Z1911 37),(R u121 Z2937 121),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4148,(R u65 Z22 65),(R u65 Z22 65)⟩,Z985,(R u101 Z1986 101),Z3090⟩,⟨(R Z190 u100 100),(R Z1154 u151 151),Z2256,Z3506⟩,⟨Z528,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2486 u80 80),Z3905⟩,⟨(R Z772 u80 80),Z1757,(R u62 Z2770 62),Z4020⟩⟩,⟨⟨(R u65 Z62 65),Z1031,(R u36 Z2029 36),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z373,Z1215,(R u101 Z2317 101),Z3602⟩,⟨Z554,(R u21 Z1458 21),Z2589,Z3930⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1813 u100 100),(R Z2856 u127 127),Z4043⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1060 85),(R u57 (R u42 Z2074 42) 57),Z3326⟩,⟨(R Z429 u137 137),(R u57 Z1245 57),(R u63 Z2385 63),Z3668⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u96 Z1580 96),Z2633,(R Z3973 u15 15)⟩,⟨Z924,(R u101 Z1892 101),Z2911,Z4085⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1103 85),Z2188,Z3449⟩,⟨(R u42 Z479 42),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2439,Z3817⟩,⟨(R u78 Z651 78),(R u37 (R u1 Z1666 1) 37),Z2686,Z3997⟩,⟨Z953,(R u101 Z1936 101),(R u121 Z2941 121),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4154 u56 56),(R u65 Z27 65),(R u65 Z27 65)⟩,Z995,(R u101 Z1996 101),(R Z3101 u92 92)⟩,⟨(R u78 Z288 78),(R u85 Z1166 85),(R (R Z2271 u100 100) u106 106),Z3524⟩,⟨(R Z538 u15 15),Z1381,(R u121 Z2516 121),Z3912⟩,⟨Z795,(R u36 Z1770 36),Z2792,Z4026⟩⟩,⟨⟨(R u65 Z66 65),Z1038,Z2047,Z3307⟩,⟨Z385,(R u96 Z1219 96),Z2329,Z3608⟩,⟨Z558,(R u85 Z1487 85),Z2593,Z3934⟩,⟨Z897,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2889,Z4047⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1065 85),(R u121 Z2102 121),Z3417⟩,⟨(R u65 Z443 65),(R u121 Z1265 121),(R u63 Z2399 63),Z3752⟩,⟨(R (R Z612 u80 80) u92 92),(R u96 Z1587 96),Z2642,(R (R Z3977 u15 15) u56 56)⟩,⟨Z928,(R u101 Z1898 101),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z4089⟩⟩,⟨⟨Z158,(R u85 Z1109 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3472⟩,⟨(R u78 Z491 78),(R (R Z1335 u92 92) u94 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3823⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R u101 (R u65 Z1692 65) 101),(R Z2696 u100 100),Z4001⟩,⟨Z957,(R u101 Z1940 101),(R u121 Z2945 121),Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4137 u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,Z970,(R u37 Z1969 37),(R u121 Z3027 121)⟩,⟨Z173,(R u21 Z1131 21),Z2217,Z3493⟩,⟨(R Z509 u106 106),(R (R Z1340 u92 92) u94 94),Z2473,Z3868⟩,⟨Z761,(R u42 (R u36 Z1723 36) 42),(R u37 (R u21 Z2716 21) 37),Z4007⟩⟩,⟨⟨(R u1 Z37 1),(R (R (R Z1015 u28 28) u52 52) u148 148),Z2009,(R (R Z3155 u126 126) u127 127)⟩,⟨Z334,(R u85 Z1171 85),(R u37 Z2281 37),Z3550⟩,⟨Z544,(R Z1390 u92 92),Z2551,Z3920⟩,⟨(R u21 (R u1 Z836 1) 21),Z1782,Z2806,Z4031⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1045 21),(R Z2058 u100 100),Z3317⟩,⟨(R Z405 u80 80),(R u96 Z1225 96),(R u62 (R u42 Z2341 42) 62),Z3645⟩,⟨Z565,(R u62 Z1507 62),Z2613,(R Z3962 u15 15)⟩,⟨Z904,(R u37 Z1875 37),Z2900,Z4058⟩⟩,⟨⟨(R u65 Z129 65),(R u85 (R Z1075 u69 69) 85),(R u42 Z2126 42),Z3428⟩,⟨Z459,(R u121 Z1280 121),Z2415,Z3765⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),Z2674,Z3984⟩,⟨Z936,(R u37 Z1907 37),(R u121 Z2934 121),Z4094⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4143,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z981,(R u37 Z1974 37),(R u121 Z3040 121)⟩,⟨Z181,(R u21 Z1142 21),Z2221,Z3500⟩,⟨Z520,Z1355,(R Z2483 u80 80),Z3900⟩,⟨Z767,(R u36 Z1728 36),(R u101 (R u85 Z2745 85) 101),Z4012⟩⟩,⟨⟨(R u1 Z43 1),Z1025,(R u36 Z2022 36),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R Z349 u69 69),Z1194,(R u101 Z2307 101),Z3598⟩,⟨Z548,Z1447,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3924⟩,⟨(R u85 (R u65 Z862 65) 85),Z1809,Z2838,Z4040⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1052 21),Z2064,Z3322⟩,⟨(R u1 Z415 1),Z1235,(R u78 Z2370 78),Z3663⟩,⟨Z576,(R u63 Z1566 63),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3968 u15 15)⟩,⟨Z921,(R u101 Z1889 101),Z2908,Z4062⟩⟩,⟨⟨Z147,(R u21 Z1081 21),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3445⟩,⟨Z473,Z1294,(R Z2429 u127 127),Z3810⟩,⟨(R u78 Z647 78),(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2680,Z3990⟩,⟨Z944,(R u37 Z1913 37),(R u121 Z2938 121),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4149,(R u65 Z23 65),(R u65 Z23 65)⟩,Z988,(R u101 Z1987 101),Z3095⟩,⟨(R Z191 u100 100),(R u85 Z1156 85),Z2259,Z3517⟩,⟨Z532,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2487 u80 80),Z3908⟩,⟨(R Z773 u80 80),(R (R Z1760 u100 100) u106 106),(R u62 Z2771 62),Z4021⟩⟩,⟨⟨(R u65 Z63 65),Z1034,(R Z2035 u56 56),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R Z375 u136 136),(R u96 Z1216 96),(R u101 Z2320 101),Z3603⟩,⟨Z555,(R u21 Z1461 21),Z2590,Z3931⟩,⟨Z883,(R Z1814 u100 100),(R Z2858 u127 127),Z4044⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1061 85),(R u57 Z2076 57),Z3327⟩,⟨(R u65 Z434 65),(R u57 Z1248 57),(R u63 Z2388 63),Z3670⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u96 Z1582 96),Z2636,(R Z3974 u15 15)⟩,⟨Z925,(R u101 Z1894 101),(R u57 Z2926 57),Z4086⟩⟩,⟨⟨Z155,(R u85 Z1105 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3469⟩,⟨(R Z480 u14 14),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2444,Z3818⟩,⟨Z656,(R u37 (R u1 Z1672 1) 37),Z2688,Z3998⟩,⟨Z954,(R u101 Z1937 101),(R u121 Z2942 121),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4155 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1997 101),(R Z3102 u92 92)⟩,⟨(R u78 Z290 78),(R u85 Z1167 85),(R (R Z2273 u100 100) u106 106),Z3525⟩,⟨Z539,Z1384,Z2537,Z3913⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u36 Z1771 36),Z2795,Z4027⟩⟩,⟨⟨(R u65 Z67 65),(R Z1039 u92 92),Z2051,(R u96 Z3308 96)⟩,⟨Z386,Z1221,(R u42 Z2330 42),Z3609⟩,⟨Z560,(R u85 Z1488 85),Z2594,Z3935⟩,⟨Z898,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2890,Z4052⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1066 85),(R u121 Z2106 121),Z3420⟩,⟨(R u65 Z446 65),(R u121 Z1268 121),(R Z2404 u15 15),Z3753⟩,⟨(R Z613 u80 80),Z1591,Z2643,(R Z3978 u15 15)⟩,⟨Z929,(R u101 Z1901 101),(R u121 Z2930 121),Z4090⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1112 85),Z2198,Z3473⟩,⟨(R u78 Z496 78),(R (R Z1336 u92 92) u94 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3824⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R u101 (R u65 Z1698 65) 101),(R Z2697 u100 100),Z4002⟩,⟨Z959,Z1958,(R u121 Z2974 121),Z4133⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
