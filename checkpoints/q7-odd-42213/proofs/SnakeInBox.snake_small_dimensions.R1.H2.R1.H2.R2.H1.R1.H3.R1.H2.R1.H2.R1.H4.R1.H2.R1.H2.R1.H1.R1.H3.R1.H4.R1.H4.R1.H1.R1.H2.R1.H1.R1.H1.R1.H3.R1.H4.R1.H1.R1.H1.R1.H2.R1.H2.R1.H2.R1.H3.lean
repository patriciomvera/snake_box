import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2716814 : Store4 := (node (node (node (node (node (lf 57349) (lf 3557187603) (lf 140202833862863) (lf 123157382692916)) (node (lf 1155085) (lf 17248493745) (lf 131407143362735) (lf 1155085)) (node (lf 10268893331) (lf 14027432077) (lf 2089087) (lf 10268893331)) (node (lf 8412526040113556504708) (lf 8191327264458147414166) (lf 3293533) (lf 8412526040113556504708))) (node (node (lf 2483101701) (lf 9002857885867424645268) (lf 53332622835744) (lf 117661971955796)) (node (lf 2951695242168969052172) (lf 14295801989) (lf 2007251) (lf 2951695242168969052172)) (node (lf 972861642219094152) (lf 16040714439) (lf 3162371) (lf 972861642219094152)) (node (lf 828759099802157192) (lf 6241869907) (lf 10200834072) (lf 828759099802157192))) (node (node (lf 1543577607) (lf 68723570860085) (lf 9003074083391570215076) (lf 15436873824)) (node (lf 46732801122323) (lf 14564253893) (lf 16443547861) (lf 46732801122323)) (node (lf 120958896783500) (lf 1728595) (lf 3244321) (lf 120958896783500)) (node (lf 11879686309) (lf 123709890978005) (lf 12080021539) (lf 11879686309))) (node (node (lf 13745036271623) (lf 16980091053) (lf 1925347) (lf 17046683755)) (node (lf 14295441557) (lf 1695939) (lf 17114816699) (lf 14295441557)) (node (lf 1368227) (lf 50583239802900) (lf 3277119) (lf 1368227)) (node (lf 16040468655) (lf 9298167940976811344076) (lf 16912769148) (lf 16040468655)))) (node (node (node (lf 1106053) (lf 12148170899) (lf 14967070935) (lf 15772057652)) (node (lf 13758472325) (lf 140750240579760) (lf 909421) (lf 13758472325)) (node (lf 118207768879239) (lf 15906480269) (lf 69827176415294) (lf 118207768879239)) (node (lf 127005338443943) (lf 9076798001593970114710) (lf 3309923) (lf 127005338443943))) (node (node (lf 4630683653) (lf 3355754518) (lf 1013431976714764496) (lf 14227955796)) (node (lf 936828446616682632) (lf 125908377182341) (lf 2023635) (lf 936828446616682632)) (node (lf 972878684850651272) (lf 16040714383) (lf 3252619) (lf 972878684850651272)) (node (lf 1417379) (lf 14832853203) (lf 13087473688) (lf 1417379))) (node (node (lf 4764917767) (lf 12685107381) (lf 1108016365720846502) (lf 139653010145376)) (node (lf 46732801122309) (lf 118761216065732) (lf 17114783959) (lf 46732801122309)) (node (lf 122058542629014) (lf 6107619411) (lf 3162407) (lf 122058542629014)) (node (lf 11611185293) (lf 14832853205) (lf 14227767331) (lf 11611185293))) (node (node (lf 9731907719) (lf 1432213954964701230) (lf 8389500973) (lf 9731907719)) (node (lf 12147925125) (lf 1925339) (lf 68727664902236) (lf 12147925125)) (node (lf 1315075282931302404) (lf 8117540287063797563540) (lf 3227975) (lf 1315075282931302404)) (node (lf 16040452239) (lf 53332690001999) (lf 14228455508) (lf 16040452239)))) (node (node (node (lf 1204359) (lf 32988906012708) (lf 17114587351) (lf 14362894422)) (node (lf 113809185431687) (lf 1630403) (lf 60480387940400) (lf 113809185431687)) (node (lf 1253401) (lf 6376005711) (lf 9445881521099733975230) (lf 1253401)) (node (lf 97318121824421) (lf 15101272279) (lf 3187075) (lf 97318121824421))) (node (node (lf 13221568645) (lf 101716973658265) (lf 1153045214430691536) (lf 123159664394326)) (node (lf 5570224147) (lf 14430101703) (lf 2056371) (lf 5570224147)) (node (lf 1532059) (lf 6510223437) (lf 3350935) (lf 1532059)) (node (lf 1532067) (lf 1810525) (lf 15302066200) (lf 1532067))) (node (node (lf 13355786375) (lf 1548469) (lf 9076870067985174806694) (lf 16913301628)) (node (lf 10268876947) (lf 118761216065672) (lf 8389615707) (lf 10268876947)) (node (lf 158331889188880) (lf 14698586323) (lf 3309863) (lf 158331889188880)) (node (lf 8707709976289488437388) (lf 15101305045) (lf 15033720928) (lf 8707709976289488437388))) (node (node (lf 92918464454789) (lf 17114325167) (lf 1135037413930598572) (lf 92918464454789)) (node (lf 7822230218758660702340) (lf 6241787981) (lf 141304224653533) (lf 7822230218758660702340)) (node (lf 125906229469349) (lf 9003002018649834291348) (lf 3195211) (lf 125906229469349)) (node (lf 11879702673) (lf 69825364418639) (lf 1884328) (lf 11879702673)))) (node (node (node (lf 1597587) (lf 6936804533563976614036) (lf 53332690051105) (lf 1597547)) (node (lf 13892706439) (lf 178125984538628) (lf 67076786634802) (lf 13892706439)) (node (lf 17593863946248) (lf 7449862223) (lf 17249067261) (lf 17593863946248)) (node (lf 828759099802173604) (lf 123709622493337) (lf 116557896908816) (lf 828759099802173604))) (node (node (lf 13221666949) (lf 4094124083) (lf 1099008066820260036) (lf 15772336214)) (node (lf 7748434236364146507923) (lf 15503777927) (lf 9224480056518695862450) (lf 7748434236364146507923)) (node (lf 14832279693) (lf 15101206733) (lf 3277079) (lf 14832279693)) (node (lf 4094042157) (lf 68725987057749) (lf 138548666662936) (lf 4094042157))) (node (node (lf 11208417415) (lf 2072765) (lf 876643) (lf 16913318012)) (node (lf 14295408787) (lf 1695949) (lf 17114833147) (lf 14295408787)) (node (lf 319523) (lf 14698569875) (lf 3260715) (lf 319523)) (node (lf 7449468967) (lf 139103053717709) (lf 1884323) (lf 7449468967))) (node (node (lf 11342520453) (lf 12819341489) (lf 8523735119) (lf 11342520453)) (node (lf 5838675991) (lf 5167947789) (lf 9445872513900345000124) (lf 5838675991)) (node (lf 125905692565637) (lf 47834259308566) (lf 3162451) (lf 125905692565637)) (node (lf 797232803100295312) (lf 15101321435) (lf 17047027838) (lf 797232803100295312))))) (node (node (node (node (lf 155653) (lf 483379) (lf 15101321423) (lf 15302295604)) (node (lf 9731940485) (lf 104466222612656) (lf 1144045712696983758) (lf 9731940485)) (node (lf 118207768879251) (lf 15906480325) (lf 69826438225983) (lf 118207768879251)) (node (lf 1368103) (lf 9076798002144061571222) (lf 3211615) (lf 1368103))) (node (node (lf 4630585349) (lf 4228276247) (lf 53332488618016) (lf 123159530176596)) (node (lf 114908697059469) (lf 15369543813) (lf 2007219) (lf 114908697059469)) (node (lf 972878684850667668) (lf 13893165199) (lf 3187075) (lf 972878684850667668)) (node (lf 385069) (lf 6376087635) (lf 10939990040) (lf 385069))) (node (node (lf 2617319431) (lf 68723570810925) (lf 1099008066820014244) (lf 15033262176)) (node (lf 29138736029701) (lf 14564335815) (lf 16443547829) (lf 29138736029701)) (node (lf 120958896734348) (lf 5839167571) (lf 3293473) (lf 120958896734348)) (node (lf 12685025453) (lf 139103322218715) (lf 12080930868) (lf 12685025453))) (node (node (lf 1188959098322862084) (lf 1564735) (lf 2056427) (lf 17047576702)) (node (lf 99516071190661) (lf 1794255) (lf 2072701) (lf 99516071190661)) (node (lf 1466531) (lf 46734747664404) (lf 3178821) (lf 1466531)) (node (lf 11745419407) (lf 1826911) (lf 17046986878) (lf 11745419407)))) (node (node (node (lf 1204357) (lf 12550824083) (lf 17114587355) (lf 138550545711156)) (node (lf 918828891648401540) (lf 140750240546992) (lf 7449976913) (lf 918828891648401540)) (node (lf 14429642899) (lf 8707854109071898083468) (lf 69826371108926) (lf 14429642899)) (node (lf 127004935774343) (lf 123709622509781) (lf 3342691) (lf 127004935774343))) (node (node (lf 4630814725) (lf 4161060886) (lf 1153045214564942040) (lf 15772319828)) (node (lf 936845489248256140) (lf 8412670172895966150788) (lf 2023603) (lf 936845489248256140)) (node (lf 155035032051730) (lf 8781650092566125265038) (lf 3260675) (lf 155035032051730)) (node (lf 1925293) (lf 16846135515) (lf 116558433779736) (lf 1925293))) (node (node (lf 4765048839) (lf 1548475) (lf 1071983720075411622) (lf 1884388)) (node (lf 10182836929063844724740) (lf 972891882010476680) (lf 16577781975) (lf 10182836929063844724740)) (node (lf 122058542629006) (lf 5839151123) (lf 3211559) (lf 122058542629006)) (node (lf 15906218149) (lf 16980353243) (lf 14228414548) (lf 15906218149))) (node (node (lf 92919001325703) (lf 1564859) (lf 139104127590605) (lf 92919001325703)) (node (lf 14295408773) (lf 1053962173398220994) (lf 68727664902204) (lf 14295408773)) (node (lf 99517413531813) (lf 9003002018649834406036) (lf 3293511) (lf 99517413531813)) (node (lf 1450033) (lf 69825498701911) (lf 14362673238) (lf 1450033)))) (node (node (node (lf 1335431) (lf 32988906012692) (lf 17114587343) (lf 15033983072)) (node (lf 11745239183) (lf 1728707) (lf 1007699) (lf 11745239183)) (node (lf 18143619768341) (lf 7449747535) (lf 9445881521099197104318) (lf 18143619768341)) (node (lf 101716168335525) (lf 123709622509721) (lf 3219847) (lf 101716168335525))) (node (node (lf 11074117765) (lf 12416524441) (lf 194620672466978) (lf 15302574166)) (node (lf 10134659219) (lf 15503843527) (lf 1859795) (lf 10134659219)) (node (lf 1794203) (lf 6510223377) (lf 3178761) (lf 1794203)) (node (lf 1925307) (lf 53332555817045) (lf 15436283928) (lf 1925307))) (node (node (lf 10134610055) (lf 16980091061) (lf 1925227) (lf 17047519358)) (node (lf 99516071190675) (lf 118761216049288) (lf 8389615675) (lf 99516071190675)) (node (lf 158336117121040) (lf 14295916691) (lf 3162411) (lf 158336117121040)) (node (lf 1433647) (lf 139103322218701) (lf 1867811) (lf 1433647))) (node (node (lf 9731907717) (lf 2089151) (lf 1067481769849749676) (lf 9731907717)) (node (lf 1237015) (lf 7315529805) (lf 141304224653501) (lf 1237015)) (node (lf 125905424130181) (lf 1761367) (lf 3244363) (lf 125905424130181)) (node (lf 11879686313) (lf 12913153249393756520526) (lf 1376363) (lf 11879686313)))) (node (node (node (lf 873787397950718084) (lf 9002857885867424759972) (lf 53332555735073) (lf 1925315)) (node (lf 927837190414786694) (lf 14295867589) (lf 2023669) (lf 927837190414786694)) (node (lf 17593863929864) (lf 14027448519) (lf 17249067233) (lf 17593863929864)) (node (lf 792726454291169416) (lf 14564368537) (lf 117657408552976) (lf 792726454291169416))) (node (node (lf 13221798021) (lf 4501284810151336230938) (lf 1099008066820260004) (lf 138552827412566)) (node (lf 1220629) (lf 127007486173319) (lf 16980549861) (lf 1220629)) (node (lf 103364428988556) (lf 14027432081) (lf 3244315) (lf 103364428988556)) (node (lf 4094009381) (lf 68725987057741) (lf 139648178307096) (lf 4094009381))) (node (node (lf 13355901063) (lf 12685058221) (lf 1007723) (lf 17047535742)) (node (lf 117110136283283) (lf 1679555) (lf 16980599003) (lf 117110136283283)) (node (lf 417827) (lf 1744981) (lf 3309867) (lf 417827)) (node (lf 4228243471) (lf 14832804045) (lf 1925155) (lf 4228243471))) (node (node (lf 10268844169) (lf 12819308721) (lf 8523735087) (lf 10268844169)) (node (lf 5838659603) (lf 14027432133) (lf 9445872513899808129212) (lf 5838659603)) (node (lf 125906229436549) (lf 51682885550102) (lf 3227987) (lf 125906229436549)) (node (lf 1466419) (lf 123710025162959) (lf 13087703092) (lf 1466419))))) (node (node (node (node (lf 155655) (lf 417811) (lf 17114603743) (lf 15436513332)) (node (lf 13758505101) (lf 1153025970829459632) (lf 1076488969238724782) (lf 13758505101)) (node (lf 10268893319) (lf 15906611405) (lf 69827176546398) (lf 10268893319)) (node (lf 1324083581831888902) (lf 9076770979996205891734) (lf 3318163) (lf 1324083581831888902))) (node (node (lf 2483134469) (lf 4161159206) (lf 141302345490649) (lf 15302557780)) (node (lf 114908697059465) (lf 125908377247941) (lf 2056439) (lf 114908697059465)) (node (lf 7969822186296669536392) (lf 16040845519) (lf 3195139) (lf 7969822186296669536392)) (node (lf 483375) (lf 4501428942933745877018) (lf 11275534360) (lf 483375))) (node (node (lf 4764803079) (lf 1423171021246464044) (lf 131407143297191) (lf 15772418144)) (node (lf 46730922074117) (lf 14027382921) (lf 16443416757) (lf 46730922074117)) (node (lf 14966546583) (lf 6107603027) (lf 3178789) (lf 14966546583)) (node (lf 11879686285) (lf 15101305051) (lf 1597475) (lf 11879686285))) (node (node (lf 1188963496369373188) (lf 8523341883) (lf 1941613) (lf 139654889193596)) (node (lf 117108257235077) (lf 1925327) (lf 68727731888189) (lf 117108257235077)) (node (lf 1859747) (lf 50583239688212) (lf 3227973) (lf 1859747)) (node (lf 16040452263) (lf 53332690034775) (lf 12080971828) (lf 16040452263)))) (node (node (node (lf 1335429) (lf 837768498751226002) (lf 140202699579599) (lf 139650057355316)) (node (lf 1216014783430647814) (lf 140750106329264) (lf 7449976881) (lf 1216014783430647814)) (node (lf 14429642887) (lf 1695823) (lf 9445881521099734106334) (lf 14429642887)) (node (lf 127005338427527) (lf 14564384981) (lf 3285391) (lf 127005338427527))) (node (node (lf 10000343173) (lf 12416622761) (lf 1153045214564942032) (lf 138552693194836)) (node (lf 936845489248256136) (lf 1630279) (lf 2056419) (lf 936845489248256136)) (node (lf 155037179535378) (lf 1712209) (lf 3293443) (lf 155037179535378)) (node (lf 1433763) (lf 14832853147) (lf 117657945423896) (lf 1433763))) (node (node (lf 10134560903) (lf 16980091067) (lf 1108012517094375590) (lf 1867883)) (node (lf 10182981044251920580612) (lf 114362498449544) (lf 2056315) (lf 10182981044251920580612)) (node (lf 122058542596238) (lf 12470404365078758055954) (lf 3227943) (lf 122058542596238)) (node (lf 15906349229) (lf 123709890928845) (lf 14362001443) (lf 15906349229))) (node (node (lf 10268778631) (lf 17114325179) (lf 139104127590573) (lf 10268778631)) (node (lf 14295670933) (lf 1679437) (lf 68727664771132) (lf 14295670933)) (node (lf 125905692598437) (lf 9002984002601856041108) (lf 3342663) (lf 125905692598437)) (node (lf 3288719377) (lf 69825498701903) (lf 15033761888) (lf 3288719377)))) (node (node (node (lf 1597575) (lf 29140413874196) (lf 9371954918371161194702) (lf 1867971)) (node (lf 13892722831) (lf 1859779) (lf 1007667) (lf 13892722831)) (node (lf 17593863946260) (lf 6375989319) (lf 9445881518900173848766) (lf 17593863946260)) (node (lf 101716705222821) (lf 14564384921) (lf 11275468816) (lf 101716705222821))) (node (node (lf 13221601413) (lf 101716906541208) (lf 15504023779) (lf 15436791894)) (node (lf 10403094675) (lf 15503909063) (lf 1859763) (lf 10403094675)) (node (lf 14698111123) (lf 15101206735) (lf 3293455) (lf 14698111123)) (node (lf 1053944579064430754) (lf 68725718605909) (lf 10201423896) (lf 1053944579064430754))) (node (node (lf 11208351879) (lf 1548461) (lf 893035) (lf 1884267)) (node (lf 117108257235091) (lf 745551) (lf 8523833435) (lf 117108257235091)) (node (lf 1335331) (lf 14698602707) (lf 3195179) (lf 1335331)) (node (lf 4228243495) (lf 15101305037) (lf 1867939) (lf 4228243495))) (node (node (lf 92919001325701) (lf 17114325179) (lf 1135037413930401964) (lf 92919001325701)) (node (lf 1677910035) (lf 6241755205) (lf 9445872513900345131228) (lf 1677910035)) (node (lf 99517413499013) (lf 51682885648454) (lf 3293515) (lf 99517413499013)) (node (lf 11879686289) (lf 123710025195735) (lf 1925288) (lf 11879686289)))) (node (node (node (lf 1089541) (lf 9002857885867424759956) (lf 53332622934096) (lf 16913031292)) (node (lf 1187857) (lf 15369609413) (lf 2056437) (lf 1187857)) (node (lf 119307280507029) (lf 14966989007) (lf 17249050849) (lf 119307280507029)) (node (lf 828755251310133384) (lf 15101272217) (lf 15436218384) (lf 828755251310133384))) (node (node (lf 7231862348606289805445) (lf 9224227824150620029082) (lf 1062975421309026468) (lf 139652339056726)) (node (lf 29138736029715) (lf 127008023044231) (lf 16980549845) (lf 29138736029715)) (node (lf 120956615032972) (lf 15101206673) (lf 3277083) (lf 120956615032972)) (node (lf 7315234853) (lf 68725718556749) (lf 1376291) (lf 7315234853))) (node (node (lf 7305658333200028598407) (lf 139100905971885) (lf 1941739) (lf 16912449643)) (node (lf 10268876933) (lf 1794253) (lf 16980598971) (lf 10268876933)) (node (lf 811043) (lf 51132995624981) (lf 3326251) (lf 811043)) (node (lf 7449600047) (lf 16980353237) (lf 1335403) (lf 7449600047))) (node (node (lf 11342585993) (lf 17248542897) (lf 140203773452495) (lf 11342585993)) (node (lf 5838659591) (lf 14832771277) (lf 9335178535360133824700) (lf 5838659591)) (node (lf 6641602578041397330052) (lf 119311441649815) (lf 3277139) (lf 6641602578041397330052)) (node (lf 434227) (lf 140202833862871) (lf 116560312827956) (lf 434227))))) (node (node (node (node (lf 1161947396767268868) (lf 12550840499) (lf 140202699612375) (lf 12080472116)) (node (lf 11610988677) (lf 140750240579768) (lf 1144045712696787118) (lf 11610988677)) (node (lf 14429659287) (lf 14832738445) (lf 69827176546366) (lf 14429659287)) (node (lf 96218610196615) (lf 9076798002144061472918) (lf 3162467) (lf 96218610196615))) (node (node (lf 2483200005) (lf 4161159190) (lf 141302345474265) (lf 15436775508)) (node (lf 792713258540826760) (lf 125907840311429) (lf 2023651) (lf 792713258540826760)) (node (lf 972878684850667656) (lf 14966972559) (lf 3227907) (lf 972878684850667656)) (node (lf 10994736881380318609442) (lf 14967087323) (lf 98966247473176) (lf 10994736881380318609442))) (node (node (lf 2617434119) (lf 1423205656064114732) (lf 1108016365720846534) (lf 138553498501216)) (node (lf 46732801155093) (lf 14027366537) (lf 17114783975) (lf 46732801155093)) (node (lf 104463940632718) (lf 5704933395) (lf 3309861) (lf 104463940632718)) (node (lf 15906250925) (lf 139103053766869) (lf 1597603) (lf 15906250925))) (node (node (lf 92918464454791) (lf 8523341871) (lf 8389501005) (lf 92918464454791)) (node (lf 117110136316053) (lf 1794243) (lf 68726792364093) (lf 117110136316053)) (node (lf 1351717) (lf 9003002018649834406084) (lf 3293509) (lf 1351717)) (node (lf 16040583343) (lf 69825498701915) (lf 1597608) (lf 16040583343)))) (node (node (node (lf 1597573) (lf 1482805) (lf 14967038159) (lf 14228676692)) (node (lf 9731956871) (lf 1614019) (lf 893009) (lf 9731956871)) (node (lf 963853893275631750) (lf 5436465223) (lf 9445881521099734106302) (lf 963853893275631750)) (node (lf 783718705347707014) (lf 119311441764505) (lf 3252619) (lf 783718705347707014))) (node (node (lf 11074084997) (lf 12416622745) (lf 1153045214564909264) (lf 139652204838996)) (node (lf 936845489248239752) (lf 179225630400518) (lf 2056403) (lf 936845489248239752)) (node (lf 1269907) (lf 6510223439) (lf 3326211) (lf 1269907)) (node (lf 1925295) (lf 9224371956933029675162) (lf 123155503644696) (lf 1925295))) (node (node (lf 11208302727) (lf 16980091067) (lf 1108016365720617126) (lf 1925348)) (node (lf 10182981059645083369476) (lf 118760544960648) (lf 8523849851) (lf 10182981059645083369476)) (node (lf 53328528744465) (lf 14430150867) (lf 3260711) (lf 53328528744465)) (node (lf 15906218125) (lf 139103322218709) (lf 14362632278) (lf 15906218125))) (node (node (lf 11342520455) (lf 1564847) (lf 130307497500845) (lf 11342520455)) (node (lf 117110136283269) (lf 5436448837) (lf 68726725247036) (lf 117110136283269)) (node (lf 99517145063557) (lf 9003002017000365523092) (lf 3162443) (lf 99517145063557)) (node (lf 11879702697) (lf 69825364451415) (lf 1867944) (lf 11879702697)))) (node (node (node (lf 1335443) (lf 32988905898004) (lf 1843297) (lf 1884355)) (node (lf 11745222791) (lf 1613893) (lf 679987) (lf 11745222791)) (node (lf 13745371906056) (lf 7449731143) (lf 9408965512754617893054) (lf 13745371906056)) (node (lf 6789194545579406164104) (lf 15101272277) (lf 98965710602256) (lf 6789194545579406164104))) (node (node (lf 11074183301) (lf 4228358203) (lf 130307497435301) (lf 14362173526)) (node (lf 10403111059) (lf 14430036103) (lf 1728691) (lf 10403111059)) (node (lf 12550627475) (lf 14027448465) (lf 3178773) (lf 12550627475)) (node (lf 1417261) (lf 53332555767885) (lf 15771828248) (lf 1417261))) (node (node (lf 13355835527) (lf 16980091053) (lf 909419) (lf 1925350)) (node (lf 12147925139) (lf 1486246157188972620) (lf 8523833403) (lf 12147925139)) (node (lf 303139) (lf 14430134419) (lf 3244331) (lf 303139)) (node (lf 3154436111) (lf 16980386013) (lf 1884195) (lf 3154436111))) (node (node (lf 10268778629) (lf 17114325167) (lf 1957999) (lf 10268778629)) (node (lf 1677910023) (lf 7315497029) (lf 9445872513900345131196) (lf 1677910023)) (node (lf 125906229502117) (lf 51682885648406) (lf 3342667) (lf 125906229502117)) (node (lf 11879653521) (lf 140202833862875) (lf 16912810108) (lf 11879653521)))) (node (node (node (lf 1409359877) (lf 9002857884217955877012) (lf 53332622934048) (lf 17047249022)) (node (lf 2951695233922430500872) (lf 15369674949) (lf 2007267) (lf 2951695233922430500872)) (node (lf 828746454143238280) (lf 16040730831) (lf 141304291885280) (lf 828746454143238280)) (node (lf 828759099802173576) (lf 6376104027) (lf 138548129792016) (lf 828759099802173576))) (node (node (lf 1105927) (lf 1548349) (lf 1099004218327990436) (lf 15302656096)) (node (lf 46730922074131) (lf 8486466157489704943750) (lf 16980549813) (lf 46730922074131)) (node (lf 120958896783508) (lf 1008921229322190992) (lf 3178785) (lf 120958896783508)) (node (lf 7315365933) (lf 12839366271999406669900) (lf 1376419) (lf 7315365933))) (node (node (lf 1122313) (lf 16980091061) (lf 1958123) (lf 16913358972)) (node (lf 12147957909) (lf 1925325) (lf 17114816731) (lf 12147957909)) (node (lf 1351843) (lf 50583239802948) (lf 3178813) (lf 1351843)) (node (lf 12819243183) (lf 16980353229) (lf 1925283) (lf 12819243183))) (node (node (lf 11342651529) (lf 17248526513) (lf 140203773452463) (lf 11342651529)) (node (lf 10256777027746147745798) (lf 15906513101) (lf 9445872510601273245884) (lf 10256777027746147745798)) (node (lf 8412490009117514285188) (lf 9076798002144061571270) (lf 3178845) (lf 8412490009117514285188)) (node (lf 3959857203) (lf 15101321431) (lf 117659824472116) (lf 3959857203))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x882333c0c70229 0x5bc10cc2190946 0x133c284466981d2 0x19b61a183768cd7) (w 0x19be274849306bd 0x9b613682710369 0x10c2138c4930a11 0x127427d46718a36)) (q (w 0x31c10944fb89fe 0x8bc10e44ff83fa 0xdfa33ac2510ce7 0x110a33bc4c9081a) (w 0x26a21ec43d093e 0x12d4224444383d2 0x3e408a46798956 0x12a4257850c8cf7))) (q (q (w 0x19fe24a82268cfb 0x1a0620183f905d5 0xda2341c49706ed 0xdaa1b4c3710942) (w 0x12f427a8371895e 0x1a1e0fe82268d0b 0xe0a344c34306c1 0x13b2345c1070992)) (q (w 0x41400d468d899e 0x12a41c3468f8202 0xfec15883818702 0x1a46150836c870f) (w 0x6d22a7c58d0a9d 0x17f2137c26b04de 0x146427c46938736 0xd0c1ba469589b2)))) (q (q (q (w 0x15c62c985708d2f 0x1a6612984bf0d29 0x101434dc51b0855 0xe741cd86228d3b) (w 0x1a8615a844c8d3f 0x1412351c2b50709 0x7f410a46a5899e 0x1aa624985048d4f)) (q (w 0x1aae117822d0b49 0x141a356c29b06cd 0x136427b46af899e 0x5c432781b48d63) (w 0x1ad60af86b382d6 0x87235bc2b70701 0x37c08f46b98956 0x1af60f981b48d77))) (q (q (w 0x75e0ed81d70449 0x179235fc29b06d1 0x17f2360c22f0466 0x15d2361c4bf097a) (w 0x69c16b855b0b0a 0x1b1e104821c8d8b 0x862364c2b70035 0x94c27c46cb82d6)) (q (w 0xa2a367c4bf0d9b 0x14c42ae46d184e6 0xd0c1b1455d834e 0x5ac13682848da7) (w 0x13740da428584a6 0x1a2e208868a8dab 0x1b5e06f80e10bf9 0x1b661ee84bd06d5))))) (q (q (q (q (w 0x1b6e16782fb05a1 0xe1236ec1c10369 0x3641b44385856e 0x2e236fc29b07b6) (w 0xa4436446e1825e 0x57c0b0819c8d93 0x156e2ad81a68dc7 0xeba372c18b033d)) (q (w 0x68209ac359026a 0x1a3a1acc1f302d6 0x1b9e08385cf0c22 0x1a3e30785cb0d1d) (w 0x482374c3db0d7d 0x37409446eb80f6 0x1bbe14f843e8ddb 0x149a378c4d90a19))) (q (q (w 0x72c23a46f38b1e 0x15ca37ac439087e 0x1bce16b80070de6 0x15ca37bc1fd0421) (w 0xfac1ba46f98b1e 0x4cc1e583ae8df7 0x1bfe23584388dfb 0x1c0610584dd0971)) (q (w 0x6d2381c1fd0449 0x14ba127c24f04c2 0xa5c21c42618a62 0x43e05b810e8a5f) (w 0x13a2298c0d70d8d 0x13840da46c7899e 0x1c1e07c837a8e0b 0xa34145825504dd)))) (q (q (q (w 0x1c2e19984208e13 0x1a386c32d0845 0x522293c5290a4e 0xbdc27445298262) (w 0x1c460c481b48e1f 0x1a9a389c1310281 0x155c0d34715818e 0xd8424984e88aaf)) (q (w 0x15ce2b982d68e2f 0x1c6612d82490369 0xeba38dc4b1043d 0x1c7626f840b0266) (w 0x1c0238fc46f0875 0x31c10a472186ae 0x1c96236843a8e47 0x1a393c4950a11))) (q (q (w 0x522290c5230a42 0x8fc1414523825e 0x1cae1f586968e53 0x1c8a382c4630e09) (w 0xd7a396c15702b6 0x1364287472f852e 0x1cce0fe82288e63 0x1cd61bc84970451)) (q (w 0xde239bc2a9087d 0x30c08d4739892e 0x1cf6097813e8e77 0x17e239fc2a906d1) (w 0x5323a0c5eb07d6 0x145a087c14b021e 0x3cc08f474384ea 0x1d1e1ee836a8e8b)))))) (q (q (q (q (q (w 0xd823a4c133027d 0x90c275474b8176 0x15c42c1474d88d2 0x13843a1457185ae) (w 0x78e0f1809a8b07 0x10a23a1c07f0251 0xc0c21d474f87fe 0x70410d4751887e)) (q (w 0x1d4e0e384f70962 0x1d561aa83f506fd 0x1d5e12582550369 0x121a3acc4050a21) (w 0xce421843218642 0x1a023aec3d30eb7 0x1bb2340c5fb0c12 0x7d4137475f80ee))) (q (q (w 0x8723b0c287051a 0x11323b1c4f90962 0x8f23b2c183055a 0xbc10c47678262) (w 0x4c409f402d805a 0x189c1a186348ed3 0x77e0ef86dc8ed7 0x77a36ec0510899)) (q (w 0xa3410e8221040e 0x886073836c83bf 0x1db624f84b50435 0x10ea3b7c4c70899) (w 0x98400347718eda 0x1dce1fe838084c3 0xa2a195c0950655 0xf3c1b5477584de)))) (q (q (q (w 0xb5c37c85648eef 0x9d428845658532 0x13da37cc705036a 0x8740ef84b108ba) (w 0x14520efc253050e 0x5fa252c513094a 0x110a289c0330392 0x1540f144438652)) (q (w 0x144e0af851283c7 0x120a106c1630419 0xa4415f448388be 0x121622f8484857f) (w 0xe1a155c28f0555 0x5840c743878722 0x121e22f8486831f 0x11d2239c45d08e5))) (q (q (w 0x1174238447588ba 0x5fe0af817e88e3 0x6020bec15f02f9 0x117c190418182be) (w 0x145606f86748643 0x10ca0c2c1590309 0x55c0b4443388b2 0x19d603786e482d3)) (q (w 0x1bba1acc22d06b1 0x12ec39246e58982 0x1c9626087368ddf 0x1d4a110c4c50441) (w 0x57c142425d84ba 0x14b62968006850b 0x1a292c525000d 0x154c0d340078a56))))) (q (q (q (q (w 0x154e2aa81a68a57 0xb5a0d3c559034d 0x15d416b45558ade 0xb5e2bb82d68ab3) (w 0xd322b7c57b0699 0x15e41a645758afa 0x15de2c58432869b 0x10ca2bcc5890865)) (q (w 0x16442a444338b0e 0x14ae2c8852a8a93 0xd322aac5910aa9 0x1644219434d8b22) (w 0x14962c985248867 0x15322a9c5930aa5 0x163c2b4454d8b1e 0x15be2c7856e8ad3))) (q (q (w 0x69a003c58d000d 0x161429a41a78b1a 0x150e2c285428a6b 0x15aa2b3c5850acd) (w 0x16142c0456b8b0a 0x14b62c2852c8af7 0x6a2acc5850ab1 0xb8400d457d8c36)) (q (w 0xa4e149801a85c3 0x6a147c28f0035 0x186400d45818b8a 0xa46148801a8b0b) (w 0x6a14ac2950035 0xb9c00d42db85b6 0x161e2f3801a85cf 0x6a2c4c6150035)))) (q (q (q (w 0x187400d458b8c1e 0x163e30f801a8b1b 0x6a2c8c6110035 0x16a400d45938c2e) (w 0x1716309801a8b53 0xbaa00dc5fb0035 0x171c17540198032 0x3e00782ea8b8f)) (q (w 0x171a00ac01505d5 0x177c2be42eb8bbe 0x16060aa85808afb 0xa522c2c5dd0b09) (w 0x5742bb429582ca 0x15e60ae85788aef 0x161a0aec15d0865 0x17542c444338b7e))) (q (q (w 0x16262e5858a8b0f 0x163a2c5c5e10b19 0x173c2c8458d8bc6 0x16462ec85928b1f) (w 0x17122c9c5a30b51 0x170c00d45a98ba2 0x97625f825c8037 0xa4a142c22d0509)) (q (w 0xdac1b483530542 0x13e22e2c4bd079e 0x12bc2e3c473039a 0x12f41b583690606) (w 0x6022efc3cf0d0a 0x62c33a819d0382 0x17ee0fe82128bcf 0x86a2e3c5c709e9))))))) (q (q (q (q (q (q (w 0x144c0a1460f806e 0xd1437946118432 0xcc42114613868e 0x13e40e386d48c2b) (w 0x1364288461789f6 0x7d40f881b48c33 0x187607a85268c37 0x1d9a30fc2630505)) (q (w 0xd5437e4685840e 0x2e236ac4db0812 0x824379c3570216 0x89a37ec0d7025e) (w 0xecc1af4737840a 0x1de626486188ea7 0x5323bdc497044d 0xedc30a477d811e))) (q (q (w 0x104413987788c2b 0xe341b547798a32 0x1e061ee84fc8eff 0x1ab23c1c2b10ced) (w 0x20c057478587b2 0x20c03980ae8f0f 0x1e2e28c86188f13 0xa223c6c3b106c1)) (q (w 0x3dc30e478f84e6 0xd3c1c683828c3b 0x1ade08686b68f23 0x9123c9c3b90845) (w 0x1e562aa82458abe 0x8dc13481a70ac1 0x1e6622d84e88f2f 0x12621c2c10d0709)))) (q (q (q (w 0x103c1c0479b8406 0x1e7e26984ec8f3b 0x1e8626582b506fd 0x33e2908537019d) (w 0x13e23ccc4550f31 0x94c3d1c21f0962 0x115c28247a5897e 0x135c284445788b6)) (q (w 0x1ea612882188f4f 0x111a3d1c4bf0f45 0xec14747ab856a 0x6400a85868f5b) (w 0xe3435147af801e 0x57c3d647b1869e 0x1ece11b82268f5b 0x19ba3dac0190521))) (q (q (w 0x107a177c2ef05e6 0x542c7466f8772 0x1ede31c8019001e 0x1e823dcc4ad0a2d) (w 0xb423d0c38d069e 0xf9c2ac47bb856a 0xd143a947bd87da 0x1efe208862e8ea7)) (q (w 0x1f060b1815f0435 0xade15882b70f69 0xdfa3dac1330275 0x63a3e1c2b1081e) (w 0x1f16226844703ca 0xc616880310591 0x1212307c60f0439 0xd5c14941e783ce))))) (q (q (q (q (w 0x1f2604281428f8f 0x8a23e5c31f090d 0xdfa3e6c15902b6 0xa7c0bf47cf880e) (w 0x1f4e19a842e8fa3 0x4e405447d58806 0x1dc07181288273 0x77e25f81de8faf)) (q (w 0x1f6608081050865 0xda23edc3e306e9 0x13c36e47dd879e 0x1b7628c8730809f) (w 0xa4a398c0f30cd9 0xccc21147df80da 0x1f8e08281268fc3 0x4a23f2c1e103f1))) (q (q (w 0x1f423f3c123009a 0x158c14c47d18542 0x2ec34445638a42 0x1fae262821c8fd3) (w 0x1a523e8c7d106d1 0x14123f6c25907ba 0xd3c1b347ef88f2 0x1fce30d82828fe3)) (q (w 0x1fd61cb829f06cd 0xd823e8c3970fa1 0x8921cfc39f0746 0xde23fbc15902b6) (w 0xe41b547f981f2 0x1d4376403986ce 0x1ff60fe84988ff7 0x1ffe25281e90299)))) (q (q (q (w 0x200607582a106d1 0x131c23e82b3088d 0xd3c1c7868a9007 0x201626587aa871f) (w 0x1292403c1910891 0xa7c1b648098802 0x96427d480b8982 0x203e1198122901b)) (q (w 0x1a8a408c07f0249 0x8b410c46a38996 0x10dc1b7481382e2 0x205e128821e902b) (w 0x13da3c0c4bd0f01 0x11b425d84d904ae 0x206e21a86e49033 0xe0a3bbc4bd0eed))) (q (q (w 0x11ca40ec37f00b6 0xc9424343038606 0x207e2268447031a 0x79e28681e70a21) (w 0x1e12286c29f0871 0x1e161a7838d097a 0x8aa410c14f0e15 0x3843a348238306)) (q (w 0x9bc1414825897a 0x20a60368120904f 0x1dba415c40f0d6d 0x1dbe15c84350316) (w 0x20b61ff83910d6d 0x4fa417c2511025 0xa7c1b4483184a2 0xd4c1b5483381ce)))))) (q (q (q (q (q (w 0x20de0e78474906b 0x10fa41cc3531015 0x100c214483b886a 0x1b3628e86cc907b) (w 0x12923f6c4bd0fd9 0x67241fc31d063e 0xe6c41948418316 0x210e1dc835e9067)) (q (w 0x1fc2422c2b9088d 0x35441c47f1853e 0x211e03681269073 0x21261e784bd06cd) (w 0x212e1ce807f024d 0x1622426c6830451 0x18ac00a800f0032 0x1a1613a8684909f))) (q (q (w 0x214606980e30b11 0xe041c182bd0f8d 0x3742c443838996 0x78424347c781a2) (w 0x5c4103821a90a7 0x1af60f786bc90ab 0x1ec242bc34306f1 0x99c36247b18996)) (q (w 0xec0be485984ca 0xcae19b832a90b7 0x217606080c904c1 0x3c00a80190b25) (w 0xce400a485f8b6e 0x1a0c1134861866a 0x13043f8486381f2 0x13241aa87ce8fe3)))) (q (q (q (w 0x219608281208f9f 0x4a2433c24309d9 0x13ba434c07f0736 0xca424244ef837a) (w 0x13bc10841e983d2 0x12c1bc44858486 0xaba277c0fd0452 0x8242c0486b861e)) (q (w 0x21be25080b890db 0x77a354c6a906ed 0x11cc27b41df81be 0x6240cc487187a6) (w 0x5c442a81b50d7a 0x11b42de85d7045a 0x94c25f85db02aa 0x21d60bb86ee90e7))) (q (q (w 0x202a3e6c0f90f99 0x1dc243bc34f071a 0x10d43d5477182e2 0x19e60f086788f57) (w 0x174c11688730ee1 0x1dc625f82530b7a 0x21ce28b84af0711 0x21e626783eb0a09)) (q (w 0x47a43dc3b90d11 0x8a4079887d80fe 0x144243fc15902b6 0xb44364881898e) (w 0x62c0c487190436 0x176c0aa81990342 0x7cc23a486d845a 0x10ec21f886d053a))))) (q (q (q (q (w 0x174c261843502e2 0x21523b8c5bd0ee2 0x215611684c30492 0xdba3b8c7710bad) (w 0x1bd2436c4c1053e 0xa7c436843507b6 0x176c2eb85d30982 0x62c15c844c8ba7)) (q (w 0x220e17f84388baf 0x221603f8233023d 0x221e3b8872d0b81 0x1a9a397c3b10e5d) (w 0x22263b885c102ae 0x222e18481cf08e5 0x16f23a1c39d0e85 0x8cc2de487f90fe))) (q (q (w 0x21fe44385a110fe 0x21fe43f80bb1111 0xa1a446c4af06dd 0x4dc05c488f8466) (w 0x1af42c0820b06a6 0x47c141807500d6 0x16f42ed81550466 0x222405d8211047e)) (q (w 0x21fc2e4815702b6 0x3cc2d087710b82 0x5643fb822904c6 0xe6c412413782b6) (w 0xc742184155895e 0x4de3e6813682b3 0x17322c0c0bb0e8d 0x17222edc137020e)))) (q (q (q (w 0xe54351472d8e5a 0xd3c25e877e8e8f 0x16823e6c3dd0eff 0x17341ca838d0e5a) (w 0x1cb63b885c1026e 0x203a2c0c4bd0b01 0x168435385db0176 0x17043968157110e)) (q (w 0x160410a45a18ee2 0x1704396815702b6 0x16842e4834f0ee2 0x174a2c0c1370b9a) (w 0x17342d085c9069e 0x55c10a80bb026e 0x16043b885c102b6 0xc2441b41378b7a))) (q (q (w 0x56e28c881882af 0x1fc22c0c0e710a1 0xe6c41c45a1871a 0x170626087f48b7b) (w 0x17122e4c4bf0d99 0x146414245c5872e 0x173600485e6850b 0x112e22584a7089d)) (q (w 0xbba227c06f0b99 0xedc16b42ef877a 0x12bc40a45cd8766 0xf7427c84fb0f46) (w 0xdba2e9c0ed04be 0x13ec25781cb0606 0x97c36787a30bb7 0x179e25e83dd01da)))))))) (q (q (q (q (q (q (q (w 0x13ec366c88b0285 0x158e09b85628d9f 0x1cb611b82390449 0x22023b8c0f9022d) (w 0x1eba3d1c4d90a32 0xec421147af8c9e 0xb5c1da835e8fe3 0x1fd609b82610ac6)) (q (w 0x1fde07d82050451 0x1c3e1de870f06bd 0x4dc29085370195 0x40c06981228197) (w 0x205607c884c8207 0x8bc073816f0f51 0x2096082811e9033 0x20de08281010b51))) (q (q (w 0x1ea611780e70f51 0x8241b687e7051d 0x39c262821d096e 0x57c1cd8819045e) (w 0x10aa3d4c2510f52 0x3f4065415982b2 0x1072065c0f901f6 0x1fba40cc3a10746)) (q (w 0x9cc3ac47ef8926 0xe8e1d185748eb3 0x89c112804701fd 0xffc085838281ff) (w 0x1d52005c0170016 0x141a2bac4cb056a 0x15b415747558cfe 0x148609b85209073)))) (q (q (q (w 0x1492003c137000d 0x4dc3094525826e 0x98609b82608c27 0x14b2293c1370a4d) (w 0x4dc2ad452d826e 0x157609b855c8ab7 0x14aa2abc1370aad 0x4dc2a9452b826e)) (q (w 0x69e09b81a68aa7 0x33a362c1370d89 0x4dc3cb40cf826e 0x187609b861c8f2f) (w 0x2172428c13710b1 0x15440c24137826e 0x206c31a48598a5a 0x1484299485d8c66))) (q (q (w 0x14b42a3406380c6 0xfc4285487f82d2 0x3c00a85a8910f 0x50a322c6450032) (w 0x1c42444c1cf039a 0x222e225871182c2 0x844109802710fd 0x224611787d690ff)) (q (w 0x1b1435781d90e05 0x9041de83b510a2 0xaf422648938486 0x15ca44ac4cb0316) (w 0xda244bc3e907ca 0x226615080e50736 0x226e0fe80f9044d 0x1a2640286890c71))))) (q (q (q (q (w 0x1ec05b808b0275 0x1f9c09481230afa 0x2ec06385b70ebe 0x10c23f3c2df0356) (w 0x1f9c13e833d0f1a 0x11223c6c27b04f2 0x10f421c81910936 0x1e340fc8363052e)) (q (w 0x1f9c40286390686 0x11740d7845f0356 0x193c13c827b08c2 0x7e61dc83608357) (w 0xec41dc84fb0cbd 0x19143f3868908ba 0xb9416f845f0356 0x9f413d846105d2))) (q (q (w 0x130428641ab84f2 0x19aa286c46108ba 0x9cc331868987d6 0x3cc3d8478d84c6) (w 0x1e343db81fd044e 0x19140d5862b04c6 0x1e3617482df05ca 0x117423184bd09ed)) (q (w 0x1f9c3c6865e8fcf 0x9f413c81ab0c56 0x1f9e0c184488f1b 0x118422f849b0e06) (w 0x384091489d84c6 0x226c11385b701e6 0x83244fc26303fa 0xd3c25c81b30016)))) (q (q (q (w 0x227444f87b70996 0xba417282df08c6 0x9ec3c6820f08c2 0x193a005c1ab0c56) (w 0xb0421e41ab8a1a 0x117c22484470322 0x112a106c46108ba 0x10ec21c81910582)) (q (w 0x117422f820d0936 0x193c2fa820d88c2 0x882005c00b0973 0x117c4034221896e) (w 0x21143d6478d88c2 0x12ac25b820906da 0x118422f8219043a 0x117c422436d898a))) (q (q (w 0x3b41b647ad88c2 0x182413d82790972 0x117c224436d8016 0x37c2db44b988c2) (w 0x18e41a187f9100f 0x86422382ad100a 0x117c25c818f0322 0x1eb43158461035e)) (q (w 0x182413d827906da 0x15a415744b98016 0x218c1cf85698ae6 0x1abc42b83170e1e) (w 0x133c1a1845301f2 0x35c2be803f100e 0x18e4331865f0176 0x131c27b860f043a)))))) (q (q (q (q (q (w 0x118c25c849b0996 0x9f413d826308ba 0x18ac005860904f2 0x1f9c112400b86da) (w 0x12ac131846108be 0x4a2005c00b03f6 0x1f8213cc1270166 0x2c32b427b829e)) (q (w 0xdb606381168017 0x1b12229c0290ac9 0x9042fd446388d2 0x1d0c05d85fa8973) (w 0x18ac28687ae89ef 0xba417282df10ae 0x26c087457381f2 0xb940d7818f03ee))) (q (q (w 0x1640a6410f8016 0x21341f1810f00aa 0x15cc156844b0306 0x1184402863901f2) (w 0x217c22f800b0cae 0x2e16f82e505d2 0x20e202ac2ad0895 0x125c3fc410f84c2)) (q (w 0xab407c818f8452 0x18e422484470306 0xb7e22f8461100a 0x10f421c849b0f19) (w 0x4a2172c46108ba 0xb9414b83630176 0x18ac119807f041a 0x2e32b800b0a1a)))) (q (q (q (w 0x83621d885b0871 0x201400583430c71 0x6ac32785f50c56 0x2e22f84610cae) (w 0xdda0d5c0dd023d 0x131c36e42e581f6 0x16c02b814c85d3 0x193c35a843a80af)) (q (w 0x118422e81b3035e 0x6ce3938224835f 0x15ce07c877b0ff1 0xd7a32fc07f0d75) (w 0x5bc2be46638762 0x130c0d746b58202 0x8c432f41af8c9e 0x15f6068857c8cbf))) (q (q (w 0x1aee26883b509d1 0x13aa36ec1070701 0xfac20e4727899e 0x1c1e1f587068ef7) (w 0x10a20ffc1ff0421 0x8461e883ff0716 0x1eaa1c5c3910e9d 0x81424c474f8996)) (q (w 0x1e361ee85a0840b 0x195a3d5c0f90cd9 0x117e230845f100a 0x10a23d6c2970da5) (w 0x10c0c747e1872e 0x152a0c7c0f9008a 0x14ba3f3c1850aa6 0x31c16f86d30936))))) (q (q (q (q (w 0x117c28686390c56 0x195c32781af0c12 0x17d42db846108ba 0xb7e1a1870e835f) (w 0x117628e83d71019 0x91a22fc0eb0e7d 0x6aa230c52b0abe 0x3f4293450d80ea)) (q (w 0x49607281248a5f 0x1e07f80070a71 0x1baa07fc395101d 0x3742be453981ba) (w 0x324293457d835e 0x18ae32f81ae8b6f 0x1ac0d081670d4d 0x8cc00580bb0afa))) (q (q (w 0x18ac304887d035e 0x15f60d785f50466 0x67c0d080590d69 0x15f40d7800b0462) (w 0x1ccc304462b8bea 0x2c0cf81830c56 0x6bc119857d01e6 0x6bc2fa807f0bea)) (q (w 0xdd418b86a48017 0x21ac1ba41af87e2 0x14741eb86ce86eb 0x17d613987a28afb) (w 0x182627e84cd0a09 0x158a315c4d309d5 0x8c2b2463985ea 0xe7c1bc8117062a)))) (q (q (q (w 0xd841b182f50cda 0x193e07c80238686 0x22a2bec2590af9 0x136c19a833d001e) (w 0x10b40a181cf08d6 0x117412c84bb09f2 0x73e005851d07ae 0x11760a681e90a2d)) (q (w 0xa322bcc56b0af1 0x126232bc2530a3a 0xb5a32fc45b08b2 0x142c284831709aa) (w 0x135613287a685af 0x142235ac08f00b9 0x18fa375c4d7046e 0x9040ff470f87ae))) (q (q (w 0xd8431c836283ff 0x2360ed808c8c73 0x76e28d84c70eb1 0x86239fc49509d1) (w 0x3ec39b47a3845e 0x1e9e236817c8e6f 0x6d2136c00b04d9 0x2c13741b58016)) (q (w 0xa16005828484df 0x93a384c00b0e11 0x2c38c424f8016 0x1bd600586f48e33) (w 0x1d823abc00b0ead 0x2c3ba47618016 0x1be600586f88eeb 0x185a007c00b001d))))))) (q (q (q (q (q (q (w 0x2c30d46178016 0x5600580148c37 0xada00cc00b0031 0x2c3f942b78016) (w 0x1af600586bc8fe7 0x209a403c00b10c1 0x2c445480d8016 0x2e0058710904f)) (q (w 0x17d630685f50c09 0x162a388c7990cb9 0x134c3cd48398202 0x12940f4814c8f37) (w 0x216e007801a908b 0x13aa122c52b0489 0x17d43054861892a 0xa1c12486bc90d7))) (q (q (w 0x222e139851b0516 0x4dc44ec1fd09dd 0x2ec417863e913f 0x216e00a885a905f) (w 0x7cc13648a18032 0x542451c287051a 0x9cc14348a583da 0x15044528556914f)) (q (w 0x2ec2be8600914b 0x9bc35e82829153 0x22b605d857c9157 0x87414282070d79) (w 0x12fc12987c10432 0x228c12686bc850b 0x6421946d18da2 0x1af414548af801e)))) (q (q (q (w 0x1464368428b84da 0x20340b681a08da3 0x1374438480d8466 0x97435e861710aa) (w 0x12fc129865703de 0x1ae624d86b890e3 0xf244fc343113d 0x31c30048b18106)) (q (w 0x9d442248b38b5e 0x211637c81b5098e 0x16c213bc2770ffd 0x21123ffc603018e) (w 0x5c441d427784ee 0x3cc42b48458986 0x92c12a828a916b 0xa2e28d824b9146))) (q (q (w 0x16a2451c0610231 0x6d245bc0d101ba 0x8cc36848b98262 0x2ec0e788ac9177) (w 0x22f605d887c915b 0x1760c3809700b9 0xb3204bc4d10749 0x4bc17f82db00de)) (q (w 0x55c444813d08ea 0x544574187887a 0x93c3b481b4874b 0x1da60ea818489a3) (w 0x522444c7f70e6e 0x22aa029c14b00a6 0x9bc02948ab8262 0x22ac09f40539156))))) (q (q (q (q (w 0x1204044800e915f 0x4bc0da88270036 0x50c09f81310266 0x7dc04540898b86) (w 0x22bc09d8283060e 0x21c2183c8ab04de 0x73c45448278a3a 0x532438c6010176)) (q (w 0x94c3b148a984c6 0x1af40d04763897e 0x209245fc17110aa 0x7cc137482580d6) (w 0xa36447828d1183 0x95c12686bd0ee9 0x1dd628e824d851a 0x209e25f87c1104d))) (q (q (w 0x982398c73110f9 0x141a447c0bf018a 0x6ec0b448c388f6 0xb5a463c213118b) (w 0x984293855704ce 0x986375802b0376 0x9820e7c1cf0af9 0xd8c10a821305ea)) (q (w 0xc2442f426183fa 0xec43a5828485af 0xc8619084488613 0xf2293c2970599) (w 0x15f621e803d82ae 0x52a375c1bf0489 0x5b437748c983d2 0x19a436583068ddf)))) (q (q (q (w 0x1c1434246cb84a2 0x21bc10e4685836a 0x21be10480d7025e 0x161a465c06b0fc5) (w 0x214c22348cd8202 0x2346025810e919f 0xb32420c06f1081 0x214c3e582d90556)) (q (w 0x19d415c844b03c2 0x1aca0f0c06f0316 0xaae10e8219040e 0x6a231c46708c5) (w 0xf5400c46b38202 0x10c0314853878a 0xf14429885a80c7 0xf0c1e988a090b7))) (q (q (w 0x20e6082883891a7 0x10f246ac4770895 0xa8c01e81730546 0xc54468403d82e6) (w 0xd0c1bc866d0452 0x235e0c1822891a3 0x14e0f9827f00a5 0x7cc13f88ab0281)) (q (w 0xef41da86c484ff 0x236e0ea879691b3 0x237e44d88dd8452 0x107213ac2750a51) (w 0x4cc09e437586ea 0x14a615688d4827b 0x85431c802b06c5 0xf2c045827e91ab)))))) (q (q (q (q (q (w 0x51c193841505ba 0x7dc13e80531156 0x143412c880d03e6 0x9f611f814280a7) (w 0x8dc13fc1bb08c1 0x14361378286882b 0x203638488c1050d 0x1a520adc15b04d9)) (q (w 0xc9430c48ab84b2 0x9ba287c4d90a1e 0x97632b828704ba 0x50a2e6c88f0b99) (w 0x10fc21c803309e2 0x6ae03b81aa8caf 0x12ec15180dd0cad 0x223e036811e8caf))) (q (q (w 0x12ec21c87a7087d 0xa8c0bd843e8f4f 0x238602c844c9183 0x7bc41d872f0c2d) (w 0x96425d8289032a 0x1bbc2d1834304de 0x16cc2d285b1086a 0x168c12c880c832b)) (q (w 0x15b20cac5a5032a 0xd0c1b08375026e 0x126c24f88ce86eb 0x98c26684f90512) (w 0xc3418b88870a0a 0xec41db83b30ad2 0x19b4156804906ea 0x14041a183eb0df6)))) (q (q (q (w 0x136c1e184f88093 0xe743ae87d5074a 0x1242f784bb0bda 0x932024c259032a) (w 0x15b6119807f0dc6 0x67a024c1950092 0x932397c6e30d7a 0x17642f8880d8466)) (q (w 0x1e9a024c1950092 0x5400c800f051e 0x56c30c850f074e 0x1a5435883050b7e) (w 0x12ec21a85f9098e 0x11fc17446198bde 0x16fc0ad824f05d3 0x186630c85ef0bf2))) (q (q (w 0x1122371c07f0dc5 0x15b430c444988fe 0x8cc125456d841e 0x15b432d85d90be2) (w 0x77a024c1950092 0x179411787c1045e 0x1242f784bb0b4a 0x65412985e4832b)) (q (w 0x20342d341958092 0x1af4005819883bf 0x10d442a81710dde 0x66412685b08333) (w 0x1b8a0efc1df0d56 0x77a125c5a30466 0x6560ca824b0092 0x1814117824d0be1))))) (q (q (q (q (w 0x1240ca85b30bb2 0x65611681988093 0xc3409f81330749 0x1e9c2b480bb053a) (w 0xec41db83b311aa 0x19b41ba80fb0cae 0xfac37d81fd113a 0x17e428e83430bda)) (q (w 0x77e10785ef0a32 0x14c4079888f0865 0x17b41f5866d01be 0x77c2f288c1045e) (w 0x14642fc851d086a 0x8320efc5ef0976 0x77c12b825309e6 0x169425d85f1086a))) (q (q (w 0xb5a0efc0490bde 0x4fc0a186090266 0x15a405d830d062e 0xec41db83b304c2) (w 0x1bec336837501f6 0x16c425d8343113a 0x16bc28c85bb07d6 0x20ea106c0490a3a)) (q (w 0x169a126c2a302e6 0x92c2d88195041a 0x22f4130420d83be 0x19b41ba80f301f6) (w 0xd0c0fe84ef0df6 0x8cc31f826187d6 0x14e082805285af 0xdcc1308307116e)))) (q (q (q (w 0xdd611985190a3a 0xdd21d9c0d10e61 0x1bbc25d807f049a 0xb5e28e82d7086a) (w 0xdcc1d980530035 0xfac03f82330a32 0x12ec126851d0c02 0x163216bc2d70c06)) (q (w 0x1474183805301a2 0x1fc1b982330a32 0x10d437784bb049a 0x14e28c82d70ca6) (w 0x8740f080d30b0d 0x2c39741e18c1e 0xd640f0820705af 0x14c25f819900fe))) (q (q (w 0x14641ad820d0466 0x14e0ef824b0092 0x192c45f82610c09 0x190432d823300fe) (w 0x14a0f0c24b0b66 0x14740ef81e104b2 0x17ca024c0490a32 0x1242da85dd101a)) (q (w 0x19841f5845680a7 0x14c28e85190c86 0x1fc16b40498092 0x186c04540538466) (w 0x786159844a83bf 0x93c12b826d05d1 0x8061008638841b 0x93e38a88c509fd))))))))) (q (q (q (q (q (q (q (q (w 0x8b432981990cb5 0x986063887084af 0x116c22c87fd0c0d 0xd0c174c64f05af) (w 0xfac1f18261060f 0x22b401143758f56 0x1d8a011c5f30bda 0x8b405d88130e1e)) (q (w 0x19540cc864c8767 0x8c11683b30c9e 0xfac1f1837501f2 0x1eb421f40238f56) (w 0xf8c13085d50976 0x6660b2815f07d6 0x12fc130c22d0f81 0x1eac01185bf0332))) (q (q (w 0x66606383068047 0x1eac27183e310d6 0x1a621bac0490046 0x22042f843098612) (w 0x17e42f784d902b6 0x8b418482568767 0xc261f183430766 0x12fc18482610b7d)) (q (w 0x1243d5802306ea 0xfac459402384b2 0x12408883070f56 0x193a130c0230a3a) (w 0xfac2f68643105e 0x147402482610f56 0x66430642618046 0x1242fc85e304ae)))) (q (q (q (w 0x8e13080230a32 0x131c0da800b0891 0x66614e86fe8093 0x14a212bc1fb11a1) (w 0xf7c27a42618306 0x1d74340430988d6 0xdd63ea88d30856 0x15d21d9c0e10f8d)) (q (w 0x130c2e944498722 0x13d628d875889e7 0x2302142c22d0509 0x12ec18445298986) (w 0x14c611688be8613 0x222a2b6c7190d09 0x8b44134575845a 0xf603c803c8ba7))) (q (q (w 0x1b2a155c7c10555 0x115423145dd845a 0x16002888888c7 0x61a2f1c6130fe9) (w 0x72c1814187807a 0x13f425b836f086e 0x12fc1ee821d0962 0xc0e12f80ed0432)) (q (w 0x174a21bc4f30bcd 0x8cc3ba44b784a6 0xa36119828c897f 0x3a279c479021d) (w 0xcaa27ec339066a 0x522195c41308fa 0x98428545d38266 0x142e1f586fb0366))))) (q (q (q (q (w 0x179e1e183f90855 0xa42304c3351079 0xab442b460f8572 0x1866167861381e6) (w 0x1aca31cc20b0479 0xc5c2b44657820a 0x171e26d85c6862f 0x1a061e383d90749)) (q (w 0x1a1606c83530db1 0x17d61f183eb0be9 0x185a355c20d0d29 0x217a30bc28903e2) (w 0x532359c3c707b2 0xf4c42746cb812a 0xe5c1ba43d38786 0x10d40b9872486eb))) (q (q (w 0x11dc02a85728db3 0x3e441180f90eaa 0x1b8e1a5885880ab 0x152c1a5865f0aa5) (w 0x6ec11b818510b2 0x17ec0ea8021031e 0x1a9c44d82290ee2 0xdd237fc0f903fa)) (q (w 0x98435443758a3a 0x1c3e383884d04c3 0x3e41ba86010bea 0xdd637f80230bfa) (w 0xf6445082730a1d 0x146426386ab078e 0x170c36183750c1a 0xdd601186ff0bfa)))) (q (q (q (w 0x1b8a2fac0d90e79 0x218c426837704ce 0x3e438746e381f2 0x1d7442f470f87d6) (w 0x1aac28786b28e63 0x9c428546b384e6 0x12c1bd450b87d6 0x1d5607e82290e7b)) (q (w 0x1a9c0b3881b0b61 0xdd42d380230b56 0xf3c25785c086eb 0x5400c828e8eb3) (w 0xa9615482a505d6 0xaa627c87590d9d 0xdbc2fa82a10b51 0x188c12c83dd097a))) (q (q (w 0x1c1c1bd83e3039e 0xfc44e804b0682 0x3e4114802310b2 0x2ec44d826703fa) (w 0xaa20e7c0bd0186 0xaa61ee82590a3a 0x1b8a367c1cf06e9 0x1b8e07c884d0e7a)) (q (w 0x1b0c2fe80bb0551 0x1c3c30042a98046 0xaa61ba86cf0552 0xdba361c1350031) (w 0x22742c683410542 0x12f42fa8859007e 0x8a40ea825907ba 0x2ec44d80f903fa)))))) (q (q (q (q (q (w 0xdd405e80c30552 0xf8c3c546cf8fda 0x98c0ea88590eaa 0x3e40fe889b0452) (w 0x8c367862f098e 0xdd405e80c30552 0x8c3f685fc8d9f 0xaa636782a90c1a)) (q (w 0xfbc367c34906ed 0xa6c30480148e7b 0x17141b587dd06a2 0x168c1ba80bb072e) (w 0x16ac2d783cf097a 0x3322e2c0230552 0xb92066c5210a6e 0x3cc02e42e58696))) (q (q (w 0x11dc0e486a909a2 0x62c037844b0336 0x4fc09881430d7a 0x164c2d282b904b2) (w 0x9642fa80cd003a 0x168c1ba80bb07ba 0xb9415480230b56 0x17141f581fd0eaa)) (q (w 0x17615485a70b76 0x12f42d185190d65 0xaa426380230b56 0x72607080cd80ba) (w 0x14742ef81590549 0x1ddc1a887dd079e 0x72606681c90732 0xdd617d831f0029)))) (q (q (q (w 0x17b21ccc0230d3d 0xe661cc80e1101e 0x4042d483dd1131 0x8cc41243998732) (w 0x41434f88288a6f 0x8c0e480e10732 0x172c25f41c9819a 0x33431185e90046)) (q (w 0xd9a1ccc1c90046 0x12fe25e83c706a2 0x19ca2d4c4af06cd 0xe5c0ac45c581ce) (w 0xaec2284159879e 0xa4a0c6c481031a 0xc2400a82bb85d6 0x2124342845f095e))) (q (q (w 0x1f7a184c3cf054a 0x22641b5812106a6 0x40414744518736 0xe6c2288369020a) (w 0x117e07083dd1132 0x17c22efc0e106dd 0x1a54340850f098e 0x12f42df85f902b6)) (q (w 0x8820adc5ef04b2 0x177a110c5c50736 0x12f427c84af053e 0x16742ec86168a1f) (w 0x10dc06645df897a 0x1424131850f0bbe 0x1c2c1d884f9099a 0xfac2f784bd083e))))) (q (q (q (q (w 0x13e220fc25902b6 0x1bea287c4bd0b52 0x4e4156880b0682 0x165403d80950596) (w 0x1a0420e832d0666 0xa7c1cd850f0762 0x185c2ce407b87d6 0x16cc2ec8263029e)) (q (w 0xf7427c84cd0a12 0xfac28084bd00ba 0x2560c6801480bb 0x17bc03d843700b9) (w 0x17b420f825902b6 0x1b340aa878080bb 0x1ee12c83dd01c2 0x1b34289871b0f01))) (q (q (w 0x33409cc0ed0286 0xf7412c807b0be2 0x1b343c04155897a 0x12f409c415b87ba) (w 0x1e9a09cc25907ba 0xb2e14f88331132 0x107e1cd80e106d1 0x13c41654437853e)) (q (w 0x17c414f84350872 0x25414942cb897a 0xdbc26884a906a2 0x14a427885f501da) (w 0x10e40cc825310ea 0x17c414f8435019a 0x105c02e84bd0596 0x117a02ec1550b7e)))) (q (q (q (w 0x1b5c4344095897a 0xe6c03f82d282ab 0xe6c40842cb853e 0x13c607d852e88bf) (w 0x1542284c0ed0bb9 0x8b4181450f8ad6 0x14be06685b28607 0x49c18d8105057d)) (q (w 0xe6c03f82cb059e 0x8cc1b9864b053e 0x21a407288cc857f 0x113c1cd807f024e) (w 0x183c16742cb8466 0xe6c03f85bd053e 0x174165856b8db2 0x14bc02e824b057e))) (q (q (w 0x1bfc0e7865a857f 0x44415487ed0c0a 0x57c2b542bf857e 0x1ea42d942cb9036) (w 0x8b43b686e48a5f 0x16c22b5c17104a6 0x14bc3d485a3032a 0x14be2b5864a832b)) (q (w 0x11cc2c3806f06b1 0x1ac407780db07b2 0x94c28c82850d32 0x1c3c32940ef897a) (w 0x1740ca852f01de 0x17615f805d0ad6 0x332077c00f0525 0x65640d82cb02e2))))))) (q (q (q (q (q (q (w 0xb22142c3510e39 0x252028c2d300a2 0x22aa04ac5b30bb2 0x17432083cf097a) (w 0x73e0e786fe857f 0x196c0e784b70c09 0x17432085f1057e 0x1ec2d74095812a)) (q (w 0x12d43e2407b80ba 0x4e415441cf8956 0x4e604a807b0222 0xaa215fc1f70505) (w 0x4e403d81110606 0x1740e4407b812a 0x176c2e44139812a 0x12f428e82530f4a))) (q (q (w 0x1ec09c80ed079e 0x726076886c80f7 0x2540ca805d0bd9 0xae4164405d80f6) (w 0x12fc06d8293100e 0xf3c1cb87d10b82 0x11b409c817b00ba 0xa7c0af8439032a)) (q (w 0x25403d84351036 0xe441bf405d897a 0x1dc092407b87fa 0x4961dc84ec812b) (w 0x4e624d84a70de9 0x17fa0cac3c30855 0x1622154c5fd0046 0xdfa181c05d0046)))) (q (q (q (w 0xd661fd83910562 0xf0e1c883fb0fa5 0xf663db8023109d 0x10aa239c4b306fd) (w 0xe4c25fc3d707fe 0xfd40ca452f8a3a 0x15ae0838126832b 0x12fa03dc4c900f5)) (q (w 0xa1225fc51d0722 0x11a443f42858792 0x46400f81148b53 0xa941e68366803f) (w 0xa44149837e854b 0x172614e85ee8b7b 0x176e011805d0c45 0x177e0b081650899))) (q (q (w 0x183e2e784cb056a 0xaa62ff805d0551 0xfca30bc393085d 0x32400343f38ae2) (w 0x21ca003c1fd0182 0x53426483230652 0x15c606085b68647 0xbaa2dbc34706c1)) (q (w 0x10bc1e083cd066a 0xf343ad46738856 0x19cc20083f705d6 0xff430b42eb8a36) (w 0x57c3a843f78a36 0x6a421d847502ca 0x1762200c16502be 0x5c00683030c1e))))) (q (q (q (q (w 0x14c219460f8026 0x6c40d485a30bb2 0x6a60098017001a 0x16240d8c81b0b21) (w 0x4c0068017018e 0x130c40b45a382be 0x168c2e1815f02c6 0x58e05d81a90baa)) (q (w 0x5c006815f0361 0xa5c21e41a98026 0x1c5c232815f06ca 0x17540d485cb0772) (w 0x58e30785e102c6 0x17520d4c3b90e2d 0x175426181b18802 0x176426586a08803))) (q (q (w 0xefa2d1c16502c2 0xc0c200457b8af6 0x5c00685a30b9e 0xc842ef44018026) (w 0x5840d885d90936 0x3418181ad02ca 0xbaa0b0c013002e 0x5840b185d1072e)) (q (w 0x58e06386fe82c3 0x5842e585bf0496 0x3400984010036 0x168c2c74161802e) (w 0x4c00b800d02c2 0x55c13e84ea801b 0x132c2c8401388ca 0x55e03d8644802f)))) (q (q (q (w 0x16420b0c38d0b11 0x341488295089a 0x2fc062852c82cb 0x111c0f28486835b) (w 0xa4428081b1889a 0x341708017052a 0x1bd43d740178b22 0x92c26187ae8497)) (q (w 0x5c208858c8497 0xc8626186f485d7 0x13fc343848511b9 0x6a2c8c1fd0803) (w 0xa541dc85910642 0x162c079828f0b0a 0xbac1c482db0ef2 0x132400682930522))) (q (q (w 0xdfc0b080170b1a 0x34149829105d6 0x58600b858d0992 0xdcc0b086e710bd) (w 0xe2416d82e705c2 0x34149829105d6 0x55c00b858d0992 0xa4417382e105b6)) (q (w 0x5c2c6800d0526 0xc0c37a40178b0e 0xa3c2c382950982 0xb8417380170f6e) (w 0x61a0abc00d05b6 0xe7443e83e10326 0x3e446a885f0176 0x13bc11487f701e6)))))) (q (q (q (q (q (w 0x4e40b2818303fa 0x10cc148828f0f5e 0xf643db85890686 0xb6c173801702ae) (w 0x164a09cc00d05c2 0xa3c167807f02c6 0xb9c00b87b70522 0x10cc00682db05c2)) (q (w 0x4e609c81570b12 0xa3c14a83030495 0xb8417380170f6e 0x4e400d800d05b6) (w 0x4e61fd881c802f 0xde20abc3f51039 0x220c37a41618926 0x1faa0c3c2c902cb))) (q (q (w 0x226c06740e781ce 0xee433241938e6e 0xaaa148c0230497 0x1a1a14ac21d0cf2) (w 0x23843e242ab91ba 0xf6c1e4800e85c3 0x2cc05b813a85cf 0xbae46e82268167)) (q (w 0xdaa181c3d10fc1 0x36e262835301b6 0xc861dc82ef0845 0xade15b82b1001d) (w 0x1a8400d87210015 0x93444a84cb0dde 0x179430284bb086a 0xbf4450400b8c06)))) (q (q (q (w 0xdea126c3a7063a 0xc7607c88150eca 0x23621bcc0dd0241 0xf2c45043a788f2) (w 0x43408585bc87f7 0x11dc35243838706 0x1616098813a8847 0xa9626082a51141)) (q (w 0x1e8415a824d0591 0x180c14f85a10c0a 0x163606c836e8b17 0xda22c5c38d0b15) (w 0xe5436e42c7858e 0x165c3f8814f0b4e 0xcb419a83370c02 0xcde18d82a9049a))) (q (q (w 0xfea2c8c3b10e19 0x180219bc2fd066e 0x122435743fb8b22 0x98c139860d0d8e) (w 0x66c24b88d68b23 0x3c405d803706c2 0x3cc3ab80b30276 0x52405180a50126)) (q (w 0x170c0fb85910296 0xfec2d3814f0b2e 0x93417e83e1075a 0xcdc30583b10bfa) (w 0x1812051c5e50c02 0x1dec2ff81070e8e 0x28c30083b1065a 0xcdc17e83e10752))))) (q (q (q (q (w 0x5c3ab8638814b 0x5cc0c4805304da 0x8cc0d0819f02da 0x180c3b7807d03ee) (w 0x183419f85e50c0a 0xeac1d680a3014a 0xbf42e183e105c6 0xcd442d4053866e)) (q (w 0x2282029c05305fa 0x1bd2051c3350892 0x180c14f84c1086a 0xbf40298605014b) (w 0x232428b4053866e 0xc6c33e86768167 0xa142fe424d863e 0xc6e085801a84db))) (q (q (w 0x1812005c00b0551 0x183219bc4770e9e 0x794226433f8ef2 0x121c26582b5086a) (w 0x35400d41e58906 0xea6038878681ab 0x17f21d5c6d71049 0xccc3bd415582aa)) (q (w 0xee42cb860d0bfe 0x7dc21a876f112a 0x2c33a844f0c16 0x8cc1d586050466) (w 0x180432b884a8757 0xeae00482330756 0xeb621780530855 0x104408682730ef9)))) (q (q (q (w 0x16321fdc14f0b2e 0x113e260829f06a6 0xeb61fe851b0759 0xc6a23bc6d70241) (w 0xf2409e431b821a 0x23e04780aa827b 0x7c430d87570e25 0x79e26f81e68157)) (q (w 0x1a9a241c00b0c15 0x121e39d80c30042 0x5dc21d81cd043d 0x3a400b41cd8986) (w 0x8c2d640e981ae 0x8c2f5421f8b56 0xed404b458d8bd2 0xe6c04a4097868a))) (q (q (w 0x8de11b86ea812b 0x11602280430e69 0x143e157850f0ed1 0x976129851d04b9) (w 0x16222c8c22f0505 0x19a4412868f10de 0x122118c23101be 0x5a2c4c4ad09c2)) (q (w 0x130c0bd821d0412 0x12c0c945938432 0x15cc33d822b003e 0x1da4114419381f2) (w 0xd5c00d4573844e 0x16f6098814a8b47 0x1f521e9c3cf07a5 0x12ec0cc45d1873a)))))))) (q (q (q (q (q (q (q (w 0x171626285c48333 0x9320abc35502ad 0x1314110424d881a 0xc8e20983228443) (w 0x28a1c1c4cb0705 0x115411b40a38672 0x1316025850e846f 0x1afa13bc00d04ed)) (q (w 0x1eb4167450f81b2 0x37405d801700b6 0x8cc09382790252 0x10a22eac39d00fe) (w 0x184c09082c50fb6 0xae400b80d110a6 0x17c41ce82ad0566 0x1b82162c5d50686))) (q (q (w 0x4040e787c50952 0x17bc21a801101a2 0x2ec43240118be2 0x1b416782970da6) (w 0xe741628011002e 0x186409040118baa 0x4403b80dd0546 0x461ce85d50bde)) (q (w 0xa2c3e585270da5 0x5c037800d0176 0x1ae424f844c839f 0x7bc12481cf052a) (w 0x62c33a872f0896 0x1bc298864b0572 0x73e116800d002e 0x64407c861f0455)))) (q (q (q (w 0x60c0c487190432 0x646116864b001a 0x73c06b800d0bb9 0x16c4074819081af) (w 0x5bc03c819d0a62 0x3411680d70012 0xc5442840d78022 0xbd442b81d50f2e)) (q (w 0x1cdc17286bb0486 0x17ec1b080fb0fee 0xa5c21e88d508ca 0x1a9c36984ef02ce) (w 0x16e42d885a703fa 0xc1c1a180230b6a 0x64600880d70176 0x73e011864f0b71))) (q (q (w 0x9261a180d705d1 0x59c27280130879 0x16c42d386a70bf6 0xa5c1d881cf0492) (w 0x44011836306c2 0xd0c06b82d70322 0x133c0ed85ba8493 0x227c2bb87fd099a)) (q (w 0x76e1a185b30b4e 0xca43ab8853027d 0xa5622684470312 0x1c9c1d8823f0111) (w 0x2144231835f036e 0x18341f782670aca 0x4bc0a58295098e 0x12c00b822b04c6))))) (q (q (q (q (w 0x80c08782df007e 0xc541568435092a 0x1fe430288d107c6 0x31405f80f90f56) (w 0x341a181db018e 0x31c30540898ffe 0xf404481db8b72 0x8c16b82490ffe)) (q (w 0x64406b80110686 0x159433188308113 0x131c2fc83ef025e 0x125400b87c505be) (w 0x2fc08788d1007e 0xab418a80bb018a 0xd0c42b87ab0c9e 0x179407c85f1086a))) (q (q (w 0x17dc2f985ef02c6 0x17c421a85290046 0x16942f781630bca 0x158a008c0890022) (w 0x95c0e6408985ee 0x3e405d80c5017e 0x10ec14e81cf08ea 0x16e42618171108a)) (q (w 0x194432c84350cba 0x76c0e740bf8046 0x1e6422940bf817e 0x5a062c35f06c2) (w 0x6f437b40d7801e 0x1b1a0b1c2430e4e 0x15542bf8463077e 0x736151843e8323)))) (q (q (q (w 0x1a820e7c2390f65 0x1e8a0edc4cb086a 0x36441a40e381c6 0x8c02e86268407) (w 0xc4435242398c6a 0x119c3ca42498626 0x13b427481cf037e 0x17dc02e85e884af)) (q (w 0xab620585d2852b 0x200203bc07706f1 0xf141d742c587a2 0xf042e042d78266) (w 0x53c2cf42e986a2 0x197405f85f6860f 0x60c3fb40bf8222 0x59c44e819d11aa))) (q (q (w 0x16e41a186a700fe 0x182a189c1fd017e 0x2fc2dc831301be 0x2fc2dc82330176) (w 0x1cdc26288568627 0x16e207dc0fb0fee 0x16e218ac0bf0466 0xc5418980bf10fa)) (q (w 0xc5401e8838862b 0xc4c05f85b90ca2 0xc4e0b981a0817f 0x2ca05fc0bf0bed) (w 0x112059c4df0266 0xe5442340418082 0x195c23b40458212 0x1fc2fe83b11132)))))) (q (q (q (q (q (w 0x38409441098bca 0xcf619e8302862b 0x1d7c13c805b002d 0x1ce41134279824e) (w 0xa8c03c82d286f3 0xb6417183e0877f 0x1b1c11b84ec8783 0xe5c1624237899e)) (q (w 0x107417984e8858b 0x25406a42f38776 0x14c055409588be 0x2a62e180a70152) (w 0x31206ac0790625 0xc4e35d84e90926 0x180a223c70f0b4d 0x180430284470596))) (q (q (w 0x111e2f2858b0bfe 0x88c15785790931 0xddc0d7866b01fa 0x133c1a183eb0e56) (w 0x182c30084470bfa 0x99c11b42238016 0xcdc30142378772 0x88c2ff82370d5e)) (q (w 0x2c30584470bfa 0xfa420e42238c02 0xabe3008237865e 0x8cc15783b902a9) (w 0xdcc154860b0bca 0x10d430141558c02 0x169c30284c7063a 0x88c30683e902aa)))) (q (q (q (w 0x15443b441558c02 0x124c1a482f30ab2 0x218c1bd83770096 0x3e40aa8607109a) (w 0xaa430586010b4e 0x1406742af86e6 0x45400f85510082 0xeec20c85590232)) (q (w 0x3e40aa86070772 0xdcc154860b0b4e 0x1630082af07ca 0x9a42b0854f0ae5) (w 0x13bc11481d5003f 0x125424984d30cfe 0x554111860704ae 0xaa430585a701f2))) (q (q (w 0x180415783e506e6 0x1a4c0844005800a 0xaa430586010772 0x17f2020c00506e6) (w 0x10404a811f0fd2 0x179403f83ab0d82 0x2ec01e4095800a 0x17f41a183610c06)) (q (w 0x1041b982a90bca 0x10407288688083 0x179436080950cae 0x148c00d4005800a) (w 0xd043a580fe8083 0x18342f2868b020e 0x182c1dc83950446 0x162c2fe86010016))))) (q (q (q (q (w 0xcfa005c0050bfe 0x25600285ff0446 0xea4020c31b0081 0xcb42cb827303ee) (w 0x104420e814f07f6 0x25430583b90cde 0x1794300858b0bfa 0x142ff82230c1a)) (q (w 0x1e4a067c00b0b4e 0x17f404a860b091e 0x142ff86010b16 0xc843c983110626) (w 0x25430583b9019e 0x142ff858b0bfa 0x60c0ed40e58c02 0x44c30286030452))) (q (q (w 0x182c1dc873f0e2e 0x17fc2c585fd012a 0x180407285a7000a 0x1402085fe81ff) (w 0x502020c0cf07c6 0x24c3ab81d11172 0xea404180530152 0x180c020807102e6)) (q (w 0xfec13980ff08ca 0x9ec2cb81f701ca 0x88c30685e50b86 0x25430583b90b4e) (w 0x142ff858b0bfa 0xc8a002c00b0c02 0x9b2005c10704e6 0x10600285ff0022)))) (q (q (q (w 0xce402083351141 0xf443384041800a 0x142ff80110bfa 0x442fe83970082) (w 0x10630680050bfe 0x102029c2e303cd 0x1041d680050722 0xb22020c60d000a)) (q (w 0x1419c83970536 0x1c624184e3014a 0x6c41df85a306b1 0x132c44a83910146) (w 0x1c42fe80110bfe 0x142f28603086a 0x10630280410a02 0xba415283530035))) (q (q (w 0x442fe83970db2 0xad415982b90bfe 0x10400285e50c06 0x179c3db40058c0a) (w 0x2154002401b8eba 0x1c612980048083 0x25602e85e10a11 0x28e0ab81390029)) (q (w 0x29626384df0a21 0x2a620784090f5d 0x1d9a067c3c90e91 0x230c36240e58416) (w 0x3fe33585070632 0x42613887ef10a1 0x5a089c06d0fc5 0x50608981398202))))))) (q (q (q (q (q (q (w 0x55631d80bf0c59 0x5a0abc40700a5 0x1a420e8c0eb01b2 0x31c43d40eb81d6) (w 0x88e416801683cf 0x1bca129c3f905ad 0x36409787910956 0x1f0c173426d8216)) (q (w 0x5c07588010936 0xe341a786b704da 0x101c09a86c881d7 0x9043cf413589be) (w 0x9c61e8842a84db 0x89c0e781d504fd 0xfc2b1427f8452 0x5c1a382f70056))) (q (q (w 0x1a9c0fc871706ca 0xee405d80d101ba 0xaa61e686be854b 0x1f5c0818045002d) (w 0x221429b8138808b 0xabe3d1816f0207 0x17c414f8435030d 0xe5402241878bde)) (q (w 0x1c1411e4045845e 0x14c2117c1b504e6 0x7140ef423d80fe 0x534209851f0512) (w 0xb6400680170132 0x52419381468133 0x77e2328716838b 0xb5e2d580110b59)))) (q (q (q (w 0xbde31e80110c5d 0x85a154c3970551 0x90c39381bd837a 0x55404a85f6842f) (w 0x5d407140958c76 0xc4615b838882eb 0x3a189c5db0c61 0x8c31842a7854e)) (q (w 0x200410180168637 0x8c43d80be8407 0xc861f286ce863b 0xb3c225837505a1) (w 0xcbe2088382864f 0x1a118c25f0461 0x7f41138225008e 0x97e18d8622800f))) (q (q (w 0x110a18dc47d1011 0xcbc0a680090a72 0x41c3ce4009820e 0xace159832a865f) (w 0x3ba018c4fd0061 0x3be19c8335100e 0xc9a007c00f0575 0x35a026c04d00b2)) (q (w 0x214c1e28059802a 0x6402c40d787aa 0x11cc170838080b3 0x11f420686f08577) (w 0x3e00a800e864f 0x561e583df00b1 0xe41d780b5051d 0xce402c403986ce))))) (q (q (q (q (w 0xa3e30e8686816b 0x210a077c35301dd 0x10dc2f4432b8686 0x14a19bc3b10772) (w 0x94400240538992 0xd2616e85c6867f 0x944103826b0ecd 0xd261e3834884d7)) (q (w 0xd863f687790b19 0xa6c2d084710615 0x3cc200430b87b6 0x1d9c13a800503f6) (w 0x17a41dc841104d6 0x1d5c13987050616 0x2bc0f881f50c36 0xcb41998595010a))) (q (q (w 0xd842fb85bf0be6 0x11140ed41f18bf2 0x17c42e48583059a 0xee420e83e30bde) (w 0x7d430d830b0bd2 0x17dc2df8085015e 0xe3416940af8992 0x9ec1dc85e90536)) (q (w 0x2be2fb80af0b2a 0x2004287881d0865 0x17a41f1834f071a 0x9ec0a783b90842) (w 0x2bc17e833b0b2a 0xd842fb84c903e2 0xe341b440af8bf2 0x46c2f480bb0536)))) (q (q (q (w 0x9ec0a783b10772 0x104408585228237 0x1cc219810b84e6 0x17c08d859500d2) (w 0x17e41b085f7015e 0x94427f800480d3 0x3a411a40af847e 0x20c05582830286)) (q (w 0xee4057827b0b2a 0x10cc07585e90782 0x9cc191810b021a 0x17dc08884170b7e) (w 0x2ae1d2840d06c2 0x125c23482ab09fd 0x3a40fc8717000a 0x110c041813b0176))) (q (q (w 0x4340a580af0866 0x17a41d8810b01e6 0x1c7415681330a2e 0x137c2038273050a) (w 0x17cc03480ab06aa 0x17e426483610bee 0x11741ca800880d3 0x41c26485bf0a2e)) (q (w 0x1a42d2841104e6 0x74c3cb40098bf2 0x5e435381b5000e 0x10cc153844102ce) (w 0x15c0df85ef08ca 0xe2409284e9000a 0x12bc25884cd0a2a 0xee4004849d095a)))))) (q (q (q (q (q (w 0x42c2f485d304ea 0xe3c208800b020e 0x17dc2df85f304e6 0x17e4264837306c2) (w 0x17ba004c0690b4a 0xec42d480050392 0x7c0e7862b09da 0x12c0ea84930682)) (q (w 0x213434183770bd2 0x17ac172866d06f6 0x17e41b085f70012 0x10cc09781c48017) (w 0x1ba403b806d074a 0x7e070839b0242 0xa4177830f0bc5 0xcac18e8697083a))) (q (q (w 0x169400f85e90772 0x3cc07c80fd055a 0x89a02bc2e50be6 0x17dc02b86830016) (w 0x242f5827306c2 0x106412b400b8bf2 0x17a42e285a50326 0x19fc1f283e90be6)) (q (w 0x14128822703f6 0x15e1b085f70d0e 0x12c02b82df0ad1 0x17cc33f822b06f2) (w 0xf941f483610bee 0xd0c16f80c480af 0x1a424a88d080d3 0xcac18e80fb0052)))) (q (q (q (w 0x131411440778772 0xfa402b849502c2 0x17e400485eb0016 0x8a40fe82568157) (w 0x13a40df879703aa 0x2ec00940c589da 0x10d42d284390cf6 0x17c419b84c1053e)) (q (w 0x17dc1d884190bde 0x17a405580c506c2 0x17dc2f9805700ee 0xf941f485f906c2) (w 0x4e00485eb0016 0x6d40a180870131 0x74c1f083a50eae 0x121444b855705da))) (q (q (w 0x32c24a84d309e2 0xc7403480bb0052 0x7c2f483b90656 0x52413a85a5025e) (w 0x4c07980f9055a 0x2c1f183e907ca 0x17dc20b85bf0be6 0x242f5827306c2)) (q (w 0x20fc06b40098bf2 0x101428d842f0d3a 0xe5c2f4400b84e6 0x2c1c885eb0022) (w 0x262fc80090bda 0xce419a82e90749 0x1274446400b8bde 0x15e158832e8027))))) (q (q (q (q (w 0x1b409980b90865 0x4841d284a10946 0x3843ec829b08a2 0x16fc1cd8899083e) (w 0x4f412a808a80d3 0xe2036c2dd019e 0xe9426d84090d6e 0xd3c1c687850efe)) (q (w 0xa5434084bd0bd6 0xe62f485bf0bee 0x1ba41d283c900d1 0x15a2034c39b01c2) (w 0xc841bd86830eaa 0xbcc131801f01e6 0x15c2f587410cd6 0x17cc03482e3061a))) (q (q (w 0xe6c00484cf0a02 0x21dc0768234803f 0x165411f85ef0ec2 0x133c2df827b09da) (w 0x140427184170a3e 0x15e00f85a50012 0x15c1d885a10bdd 0xc84025831680af)) (q (w 0x2054383887905e6 0x17cc2f5874101f2 0x15c00484cf0a02 0x10a200fc01f0b4a) (w 0xba41cb85c101de 0x130415c818680af 0xe5c27185ef0be2 0x5f2034c01f0bda)))) (q (q (q (w 0x11bc1e6843301b6 0xb4c21c86f5005e 0x130414f881b086a 0xe5c2f785f10016) (w 0x138c00f85ed00d2 0x7e1ad80390017 0xa542f5838d1055 0x7c101835b0016)) (q (w 0x17ac1c685f7097a 0xf741ad800b052a 0xd8a005c00b0bee 0xb3414b835f0b9a) (w 0x13c2f683410b4a 0xe1c1888395007e 0x17cc17082bb0f8a 0xad400585e90b7e))) (q (q (w 0xc7c19284350996 0x79418682e305b2 0x14042f785f10e9e 0x3b4002401f8012) (w 0xe606f8004805f 0x18a2027c2090009 0x972034c65d00ba 0xc4c2e58399045a)) (q (w 0xf4a03bc05d06e6 0x8c31340878ba2 0x1c3c03b85e88117 0x8c203bc08b0046) (w 0x2104313408b8046 0x2ec00286a702ce 0x17411980230766 0xd2c3aa84f28133)))))))))) (w 0xdec1bb86830d52 0x221408180f3003a 0x97c045809907d6 0x22e1b9805d0a3a))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1474612),(3,3173222820734786797589),(4,1376382),(5,1745064),(6,163),(7,981900731069595794),(8,15100207189),(9,1130524467044843668),(10,16980353230),(11,9798992004),(12,119860593524883),(13,77380587521266241991458902),(15,1761448),(17,16979255381),(22,846777897163235461),(23,14295408692),(24,1013429777422925957),(28,10268876852),(30,1135033011521355909),(32,125906632122420),(34,14429888665),(36,77077544414110445611589794),(38,8523377665533124206727),(39,12013690932),(40,118761216049287),(41,9445881510103007060183),(42,1040401338749927449),(43,8449622217735689380002),(44,14631420108),(46,16980287575),(49,175650282145914884),(52,68176902283348),(54,986405426315788420),(56,16980090932),(59,1139527262480818201),(61,1148541614467727558),(67,9445872500154905600084),(68,490930293742551044),(69,9482765957511435509847),(70,1216014784571498502),(71,936845489248239751),(74,138552827879548),(75,563001636575420442),(81,74357239914028594649202823),(82,9445881510652762874046),(84,125359292604620),(87,12684271641),(89,9408947489558941622462),(90,123709689569486),(95,138546787311701),(102,1139537711398584407),(103,120410818969748),(106,1031425481550143621),(113,846776246755074181),(114,1126004373065261203),(115,7859159753297432559769),(116,12147925126),(117,14899929301),(127,2576175541549732102265594014285868),(132,38387305905895951288598572),(133,17114521747),(135,351319804805693444),(137,118759605084295),(146,563017030140862524),(154,77077138554231571340345476),(155,1842018980395655174),(156,84122774061188),(160,972878684850675844),(170,138552828133500),(171,9445881518899636953303),(172,1153060607929000143),(173,9335178526562497036436),(174,3186787),(177,69827377405997),(178,9298258017367942111428),(180,160531650748420),(186,846776247359053957),(191,1026915284316102788),(192,1026919682631049348),(194,161631296610310),(198,9076838540037728886919),(199,47830433603591),(200,21104029996758301810114578389641150510),(202,9445872500154771898583),(204,139103590695117),(211,1806001728584532012),(212,563009333559468052),(213,101165338640517),(214,1824004580007124998),(215,572025877991931983),(216,9372054001961546662086),(217,69825297104934),(218,102266259734690),(222,490925348289355796),(226,113812205420694),(230,1099004218327728261),(232,14295408774),(235,3355828239),(237,127008962699430),(239,1067421837338255380),(240,130857387548838),(241,113260906021007),(242,1144045712361316558),(243,4612122915425703338009),(244,16040902799),(255,68723436593188),(256,25692699171557777468342276),(258,67076786634771),(262,1148557008704086178),(264,123709488275664),(267,572025875709927444),(268,846777897163456660),(271,1139528367697231896),(272,959374485387387033),(273,123709487726724),(279,77075957777940727406543002),(283,53332488675407),(284,16980426966),(286,1031423831812882585),(290,3910984495093021786156),(292,69827377635407),(293,9372080965826292457557),(294,9445881502405955821775),(295,1315097823993339908),(297,137454054760658),(302,1139534413132374178),(304,69820151979125755559075862),(309,16778748085),(310,68725651234869),(311,12819202210),(312,1153045214564909269),(315,1153061707238965398),(316,972886933268275336),(318,120956212314173),(319,4575269945378930466838),(322,17114554581),(325,1148541612387016866),(326,1153024870042583193),(327,1787963140483522564),(328,9371513496330056687701),(329,950348591616016516),(338,5645374791625587990581),(340,123709353992340),(341,38085074302353163111727126),(342,140202430939286),(343,846776247090618516),(345,140203236384913),(347,981902929958592674),(351,855787295642820753),(354,15101239429),(355,8117540287063730061449),(357,1040457422299537561),(363,1013427578130858008),(365,923326993851793540),(368,9076838540037124849815),(371,121510330744965),(372,125909182669013),(373,4649056921673768730646),(379,1144038014773264510),(385,123709958037712),(387,9297807599672186118169),(388,633901773121827541580049457358),(392,609133602755144512689226924182),(394,972894629849669768),(397,9445881510652964102334),(398,53332153114644),(401,1148536116372553878),(403,77380661434359820211380431),(405,563003285574426692),(414,123709958037649),(415,1548340),(420,9445872510600736366805),(422,14351972260597132320786),(428,1108009217821393103),(436,990910679573102740),(438,382835107062530056),(440,9261364524272049627284),(449,8523395679932774629508),(450,1108004270019068039),(453,123709823836368),(463,52232909922324),(465,14757823148216879308818),(467,2576175538225186111841110199746604),(473,84122639843412),(481,140752589611215),(492,9335034403677772824780),(505,32040076422541273759072332),(507,1148541614467711129),(522,4575269946479180365861),(529,131400163369054),(542,129757741613220),(545,131401304367238),(548,127008694296791),(549,130857387475110),(551,125908847075475),(555,8523702366),(560,4575269945379467411500),(561,4612176960270029504558),(578,563000534513369133),(579,29139205824517),(594,1153061708313116862),(603,139103321890985),(604,68723436593172),(607,16980386007),(610,42885718728743),(616,9335043388884110295188),(618,8523595835),(631,47834259144711),(634,140204511772897),(635,8301863588419735093301),(637,1153060608667254972),(639,46733271146521),(645,1040401339421220926),(646,1153024871049298082),(649,125355601207437),(650,134152566751385),(656,213856219611140),(658,216055242866692),(661,1751958533056086060),(662,222652312633348),(663,139103322169497),(666,3318031),(673,3318049),(676,3186983),(678,3252519),(681,1769972931565568044),(683,1783483730447679532),(685,1819512527466643500),(686,1842030525603495980),(689,342311506039324676),(691,3318085),(693,972895729361297544),(694,1148517422460141730),(695,14647120165776485146642),(696,1787975784867209222),(697,161631564906502),(698,1148541612185690274),(699,3342435),(701,14942295096402295554124),(702,76170776127303093832450181),(704,815235655193903188),(705,1148553160883421371),(706,103366643581068),(707,125354124558468),(708,9408970008103478436002),(710,139102583947432),(711,963850593599782998),(712,855787295441551513),(713,8449455563656137965702),(720,125908847091925),(731,50583239294995),(734,122058542899342),(747,1108012517094137991),(749,139103254085719),(750,99517145038996),(755,1153060607929049304),(762,120960574783635),(765,4026966036),(772,123709823844559),(776,68916889132204192324452500),(778,53332018831392),(782,218254736023556),(802,1008926177124515936),(815,7181320242),(819,382835107532316694),(821,69827377741886),(835,4161183766),(836,572025878663061566),(838,69827377725500),(845,1148541614937571544),(847,119307280056404),(849,1040450275608510614),(850,69827377872990),(851,3557064724),(853,9408979022453518598306),(854,9003002018649834406093),(858,7305658333200229924999),(860,1112492474403037332),(862,102266461036706),(864,12416393268),(865,9224371956932157210771),(867,69827377856604),(868,968383332164452484),(869,999912929481638033),(872,1148557005549805730),(874,16980336855),(877,118761014739080),(879,118761551667347),(881,572008835561234436),(883,84122774044758),(884,118761551667348),(886,972878684850552965),(890,9298258017367942070468),(891,4026966052),(892,77380661402821424854696098),(894,14429888659),(895,47832312782868),(896,76473634987712128386293907),(897,4161183782),(899,572010484829044761),(900,140749837828258),(903,1040401339421220889),(904,16912310364),(906,46732801245209),(907,563009333223923732),(911,9003042556543501705380),(913,382835108740366361),(914,1031448573777313925),(915,69827377856572),(916,104465954111549),(918,4094124070),(920,633901772974222062692798234648),(921,3557081110),(926,69825095983126),(929,1013411082570768532),(930,828746454008922135),(934,68727664451629),(935,130857387729111),(937,53332421550148),(938,51682885386247),(939,12685000866),(949,126458200227923),(950,1022420481855627428),(953,9408852906269715513494),(956,17114833111),(961,1148536666665402575),(962,139102651064525),(964,114361021636741),(965,1148557009710989502),(966,139103590605013),(967,140754602655920),(972,8389484636),(973,68726054076475),(976,127008492937429),(977,846776246755074196),(981,51682885672985),(984,127008023158934),(986,120409140920460),(988,9408947493957323702462),(989,1040450275608494216),(990,14942434715138039472204),(991,1004420928631717972),(994,9076838540037124849798),(996,990904630581035153),(998,139102651064468),(999,1148538315999994054),(1003,972878686729740421),(1010,1076457629264707728),(1011,3910970977696532979718),(1015,69825297277007),(1017,7010609527006506008721),(1021,972878685924434053),(1024,120960776315013),(1025,140203236540623),(1026,130857387704535),(1034,51682885287961),(1036,53332421533776),(1037,127008962683044),(1039,76775866384068991396659335),(1040,53332622385169),(1046,15101255815),(1051,1008890439305035872),(1061,1013411082570768534),(1062,51682885287958),(1068,207187024543793156),(1070,117662039703638),(1072,68726724984883),(1075,563017029805056045),(1085,563003285574426644),(1086,828755250437603476),(1095,828746454143238279),(1096,118759403757701),(1097,314474552821478172112336691253),(1101,47832916992025),(1102,47834259169287),(1105,144128933447737351),(1106,119687567112827634096283672),(1107,140754602655928),(1108,122055858176063),(1109,140204713083100),(1111,66497856883333220179132564),(1112,7231862348606625349765),(1113,8264952076524132671509),(1114,83018967064646),(1115,1008890439170834528),(1117,1148557004543115417),(1121,69827176153135),(1123,10773137257316902666244),(1125,972878685924434055),(1133,4649056922774018555943),(1135,2555846079644826292149080385855510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2716814,get4 s2716814 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2716814 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x93204cc1770c49 0x12055c3f70a36 0x5ac00240b984b6 0x32e28a8004818b) (w 0x1206bc21b0009 0x86400240db843a 0x38610780f081bf 0x12069c0d30009)) (q (w 0x8b400240ed8986 0x3c60b7800481df 0x1207dc2070009 0x5ec00240fd82e2) (w 0x41e10781808207 0x12016c02d0009 0x1bf4002411b8eda 0x4ce30880048243))) (q (q (w 0x1209ec7d70009 0x2244002414b8b02 0x5ae10788b282c3 0x120b7c56d0009) (w 0x12dc00241718aea 0x5e635c800482ef 0x120bdc5dd0009 0x83c066417d8442)) (q (w 0x6063d18004819b 0x12073c0e70009 0x1644002418784ba 0x3a607480048327) (w 0x120dfc5930009 0xabc00240e381c6 0x11602280048393 0x1204ac0950009)))) (q (q (q (w 0x8f4002417582ea 0x7c61358004839f 0x732002c0990009 0x100c2164099886a) (w 0x11ac31941cd866a 0x18ca0fac51d09f6 0xf6426d84f90976 0x73427f823f03ea)) (q (w 0x7d628e862107ae 0x7d42d6839d0035 0x6e28e83d7039a 0x6e00d81770bd5) (w 0x5de11980390e85 0x5a424c815d0a89 0x1bdc27680c906ba 0x133c0fe823f0bf6))) (q (q (w 0x1b9c42541cd82c6 0x11e424881eb01aa 0x18dc44984e70492 0x1fec21388ae81ab) (w 0xa0c37381f301ba 0x3cc3438263050e 0x232a0fac2330b9e 0x51c0a4809b084a)) (q (w 0x1af40f78131038a 0xa341198283057e 0x1c1cf80fe8137 0x18dc04d82630cd6) (w 0x5540b184cf0222 0x173c14582f703ea 0x18840bb801b0466 0x90406a86c708ce))))) (q (q (q (q (w 0xbdc0e6863309ee 0x5540bb82330516 0x1e2e786210036 0x1c0c46180f70fcd) (w 0x15ca04dc4cf0d0e 0x45408b815300c2 0x66c037858e80c3 0x5240f581e3025e)) (q (w 0x11e41f18491029a 0x139c084830d0492 0x2741a283bd1126 0xac0a9836306ca) (w 0x3cc30e801d090e 0x155c29f854d00c2 0x26c13182670a56 0x7f40638637082e))) (q (q (w 0x55427f82430482 0x16b438a81670036 0x9da030c621000e 0x7cc15580f3080a) (w 0xbdc28d82730512 0x13fc11f824300c2 0x6c0aa863703fa 0x18600385ad0c42)) (q (w 0x110204dc0bb02f5 0xa5c07680fd0236 0x1b1c1b2863308ca 0x19ac18c83f281ab) (w 0x18ca07fc4cf0a0e 0x98c14186bd0082 0x3541da83bd01fe 0x3bc17b809b015e)))) (q (q (q (w 0x1c2d6806102e2 0x5542e78637082e 0x45a003c6210036 0x1c2f5401b8c3a) (w 0xf241ed8058800f 0x18619a80b48083 0x14a04dc3910f75 0xff421780610892)) (q (w 0xdfc259880280a7 0x1e0a057c2b50996 0xb6a05ac34f071a 0x84206ac80101b2) (w 0x200411140ff8672 0x6206cc0d90722 0xa8400b86c307ea 0x28c1ac849d06d2))) (q (q (w 0xd3c06c836b0936 0x661e8839101fe 0x28e426826106f5 0xf409f812f002d) (w 0x1bfc2b980bb007e 0x154c122854b03fa 0xbc411f84910372 0x64436387270762)) (q (w 0x140c1f883ef08c6 0x154051826704ca 0x138c2f486290c4a 0x188431380f9082e) (w 0x1884313870f0c46 0x1dc368862e80ab 0x18ba06cc0ef0b96 0x16ac14688bb0116)))))) (q (q (q (q (q (w 0x188403885cb01b2 0xa1a045c0450bd2 0x19ac131851f067e 0x22c20b85010c5a) (w 0x52c091408b8d82 0x36609e81130282 0x1b0406c808b0d3d 0x172c0c3862307d6)) (q (w 0x114310408b8d82 0x8c05f408b8116 0x3660f2874e817f 0xff41fb82fd0d35) (w 0x16c05b801681ff 0x1c0a02dc2cd023e 0x1b9a05bc1d903ba 0x18c4152887d007a))) (q (q (w 0x73c1658621000e 0x1b4431d86350c66 0x9a201ec63d0b9e 0x17aa088c1a70ac2) (w 0x13c06d403d807a 0x1b9c447858e8227 0xcfc02781810206 0x32e07680390196)) (q (w 0x3a08ac3070b71 0xb32007c35306a2 0xfac37141318572 0x129c3dc413d8186) (w 0x141a0a3c413027f 0xf6c3e440b7816e 0x207c45481b28297 0xca40c187c505c2)))) (q (q (q (w 0x1d3c0ed82b503ca 0x2c21a858d0996 0x1d3a0b8c0090a02 0x5c42fb80090846) (w 0x1b1c244850482ef 0x17ac00885ed0772 0x5c42fb84cf02ee 0x17c400585e90012)) (q (w 0x5de1a3820482e3 0x442f683eb0011 0x17a400f85eb02e2 0x11c34340098016) (w 0x242f7400b8e06 0x7e26e81f08013 0x18ba023c0610715 0x12fc31e802300ba))) (q (q (w 0xd6c011800682e3 0x22ac24d84f482f7 0x5c60b884d907ae 0x147421885e700c1) (w 0x5ec28e8087073a 0x16b402e821e810f 0xf0c3984087810e 0x21c2978391032a)) (q (w 0x1dc00340878a3a 0x1de25f808702e2 0xc22043c51d02b2 0x10c20acc39705d2) (w 0xf3c28e834900c2 0x21c0ac8397097a 0x2203bc0770a3a 0x3c406f40878466))))) (q (q (q (q (w 0x99c05b415981de 0x10f405d81de816f 0x1ce15180731162 0x9cc024858901c9) (w 0x3d407b85208093 0xdb4021857281cb 0x15142a480e50e66 0x8c31e4171849e)) (q (w 0xad403d417b8c5e 0x61e0fe817080f7 0x32e36080cb0c65 0x36a0c8c1a10011) (w 0x220cac49f096a 0x11406540fd81fa 0x2e605c8174808b 0x38a065c3950ad5))) (q (q (w 0x34c08940e38206 0x40e1f184d481a7 0x223a089c32b017d 0x5d600b8105820a) (w 0x3b42f741a18d82 0x72436081a101a6 0x8c045817a81a7 0x1141b9817d0a3e)) (q (w 0xec13786c1050e 0x6040af80d30172 0x127425880da8047 0x1242eb85868077) (w 0x192c2f780c502b2 0x6040ca817902be 0x12636080db01da 0xb409d8145023d)))) (q (q (q (w 0x5d2045c17f0a26 0x64c0e0808b01c6 0x5e413985170392 0x13c0c086c10076) (w 0x7043f2403b8092 0x72413981930fe6 0x3ec0c0815f0d82 0x1201dc03b0092)) (q (w 0x114073817f0022 0x36c076803b0046 0x160e481810d82 0x143409484270265) (w 0x3b400280b9005a 0x57c36080db0046 0x160e4803b0302 0x4141ce8161002d))) (q (q (w 0x8c002804f0d82 0x1601c833f0076 0x22011c06b0011 0x1024322402d833a) (w 0xe4c0554039881e 0x11613388c28077 0xe2024c0bf00d1 0x13240ab403987fe)) (q (w 0x1a62638326809f 0x14a035c40d015d 0xe4c07f40538722 0x15e00680568117) (w 0x22055c40b0165 0x31400440af83e6 0x2e60f780088167 0x22062c1f70011))))))) (q (q (q (q (q (q (w 0x1f400440d381de 0x1fe03f800880fb 0x2203ac0750011 0x1bc004406780ce) (w 0x36e078800880df 0x22071c1890011 0x5b400440e78316 0x3c60b9800881df)) (q (w 0x2203cc0790011 0x67c00440ff832e 0x260cd80088267 0x4ee1c880610591) (w 0x85202ac0550c59 0x45e06181170042 0xa620a2c4970401 0x14b20abc36305ea))) (q (q (w 0x15f20acc1ad0b6e 0x18820afc0f10546 0x1742d5416187fe 0x33411c416d8b72) (w 0xb9c400417386e6 0x1f3c1e4813482eb 0x112a09ac0b502ea 0x1c920bcc2b901ce)) (q (w 0x49a0bdc43501e2 0x5f6043812780fe 0xb20bfc5db0c8d 0x82c117418181e2) (w 0x59c016405b80b6 0x62608f80bb0d4e 0xa601580290d4d 0x62441b81810c7d)))) (q (q (q (w 0xae03f8087000a 0x1ccc07988b7023d 0x1fc015818301ce 0xae3208005010e) (w 0x21c065c07f0195 0x13c04580588303 0x11fc05781b4809f 0x1444252828909c2)) (q (w 0x6d4077871e8117 0x1274270805908fe 0x3428880a5094a 0xec02740a5886a) (w 0x10141cb82708077 0x11b4077843a809f 0x1d400b40ef8976 0x72c0c840238046))) (q (q (w 0xab402c4075838e 0x24402c41898646 0x21604780ad010a 0x14640438259114d) (w 0x2bc05c816e811f 0x34c19f82730506 0xa41b24091801a 0x5be0c18008815b)) (q (w 0x47c082815f0271 0x8e431a831d0176 0x21c03f86410302 0xec00341058c96) (w 0xee082851b0022 0x59c37b82730e51 0x7a42c141058322 0x2bc05c81b50b7a))))) (q (q (q (q (w 0x341398411020a 0x42c00b41058992 0x57e03780790273 0x78c0044105820a) (w 0xdf4364814d01e2 0x16414e82cd05a6 0x43415180168317 0x62c1588323059a)) (q (w 0x38413e418b8822 0x10f40b380f10dee 0xbec17f830105fa 0xa8c24e843e81c3) (w 0x5c28b813f01e2 0x62402c810d063e 0x38620884c901c2 0x3143c48085002d))) (q (q (w 0x2e414086f8810b 0x384042818b015e 0x9cc208810b0156 0xec00681050992) (w 0x18d2042c64b02be 0x8e432c85b303ce 0xee32080850076 0x146c0088053000d)) (q (w 0x44003403b8076 0x189c01d809080a7 0x5c07880988077 0x1640da83550e02) (w 0x10d40cc84bb01de 0x2160ed80e301ce 0x1f3c03586db00b1 0x1ae15a807f072a)))) (q (q (q (w 0x22606080c90111 0x75c0a888a5013d 0x185419882f900ca 0x13414940658ab6) (w 0x1ec3b9803106ae 0x1ee1c88449056a 0x3425d80150d55 0x4e200ac51900d2)) (q (w 0x16e40c3801d803a 0x1ac0ed801501ce 0x1de432840158076 0xa40b84015802a) (w 0x78c078807280d3 0x200c085814d002e 0x10440ed80e7086a 0x8a411280f304c6))) (q (q (w 0x7f41dc81db0306 0x31c034836480e7 0x16c4034c1fd0772 0xec035801500e6) (w 0x5c4073801c802b 0x16bc31f81fd03b6 0x5601d806b002a 0x1e3c41080c50b35)) (q (w 0x16b4139878b07c6 0x18c428c820d011e 0x131c00680bf02aa 0x8a00ec0150076) (w 0x8e09181290202 0x30408788b5023d 0xc7411b80290176 0xd0c035c4ef0226)))))) (q (q (q (q (q (w 0xac1dc807f007a 0x16b201ec1fd010e 0x14cc032406980d2 0x148429685630f36) (w 0xa406085770a82 0x44c18e81370ae2 0x1a41a181e709de 0x138c1dc84850e22)) (q (w 0x1bfc318406583fa 0xf403285af02d6 0x562808015003a 0x1ea00ec0c70351) (w 0xec00a8053001a 0x1bc03c8016802b 0x5600a8090807b 0x39c033810d0d69))) (q (q (w 0x200c02c4053857a 0x1ccc1d9874480cf 0x16a034c18301ce 0x6d43ab80170766) (w 0xae413c82c30582 0x113405780b901e2 0x10d40348133005a 0x34043807f0c4a)) (q (w 0x16e00a803b098e 0x1ed4399803702dd 0x62402c875701e6 0x1e24053833b0126) (w 0x14c15980170106 0x42c01e8273018a 0xdc221814c806f 0x1c0c07982630f7e)))) (q (q (q (w 0x76c0c180e70e66 0x14043128435100a 0xde00a803b001a 0x1064276886711b5) (w 0x22743aa81190926 0x1ccc0ea8859031e 0x226c31680c3017a 0x188406686ff01f2)) (q (w 0x16c2d581fd006e 0x188c314803b0a02 0xc6c0524053802a 0xdec1f1851b0c4a) (w 0x1ccc0ea88590096 0x3e413180c3017a 0xdc310889b0dfe 0xec263805b0b56))) (q (q (w 0x56048801500a6 0x49201bc0c10b6d 0x662029c24109a6 0x1a602c805b886a) (w 0x1ce19f80e9037d 0x155a002c0050b61 0x1042d0401b8036 0x1b7c15b40798c96)) (q (w 0xe340ba81350d92 0xe341bf800d016a 0x20e30e873280f7 0x541a784c900f5) (w 0x354163407b8822 0xb3c164804d05fa 0xa6c1c682b50f62 0x21c141404d801a))))) (q (q (q (q (w 0x84c20a8214811f 0x19641dc86268127 0x296125862e8133 0x155a053c47b074d) (w 0x6d2055c2410486 0x3413740b5801a 0x32600687088183 0x134206ac00d0ead)) (q (w 0x341c140e1801a 0x406006831081e3 0x22a042c00d0109 0x304143400d801a) (w 0x4162c280b48117 0x22e06480af0115 0x34252847f01a9 0x237a006c4c70a36))) (q (q (w 0xdc2085c0f903fa 0x53c451410d893a 0x22c05c80d4821f 0xe6c18a408b8192) (w 0xd4009815a8193 0x13a009c14302f6 0x11f40f040358a36 0x44e2de80b4809f)) (q (w 0x1bfa091c25300c1 0x6143964125827a 0x1494123854b034a 0x9fc07280f50abe) (w 0x1f9c04140e58376 0x187429d40838aae 0x8ec1f38687025a 0x9c26b84d504ca)))) (q (q (q (w 0x7f410980bd0dee 0x126440c834c804f 0x3d60b4854502ba 0x4a623c83ed0a09) (w 0x138c096c51f0115 0x4de11c8658826b 0x4462ab8111051d 0x4e60fe826d090a)) (q (w 0x6a09ec0770cb9 0x1dc316401b8972 0x54603b863a827f 0x18d20adc8610425) (w 0x18ea0aec65b00f6 0x3d20afc66500f6 0x1a3406180bd0836 0x7f426785fb0dee))) (q (q (w 0x90401340f582c6 0x18dc03d8660804f 0x90c0de815a82d7 0x17ec0dd86a682b7) (w 0x5c6060811282df 0x27e245848d013d 0x188a0a8c1510c61 0xd5c01e413f827e)) (q (w 0x1841ff837f05a2 0xad426583910892 0x194c03d863282eb 0x5ec22780168313) (w 0x1f603e800882f7 0x103c20486e900b1 0x1e843c280388317 0xedc20c81088073)))))))) (q (q (q (q (q (q (q (w 0x121c3a9836306ca 0x42606381870052 0x1904325878d0c4e 0x2a203bc65900ee) (w 0x3cc399818303b6 0x2a63d887a10f0a 0x38c194840f02e1 0x76c3a781e501de)) (q (w 0x4243128171886a 0x18b2054c0a900f6 0x79419281090f42 0x1ec05486510e9e) (w 0x102402680588153 0x1da026c7a1081e 0x40c23040a98152 0x124c1a080450712))) (q (q (w 0xa408b836301e6 0x4fc06384ff030e 0xad426581fd0072 0xdb407986a28073) (w 0x26c1b1805f0682 0x4ec03080c7052e 0xe4400c8449027e 0x2a415a80390c8e)) (q (w 0x53c031403980ee 0x199c1b68733022e 0x18a41c4817701e6 0x190c32f87a10682) (w 0x132c0fe82b507c6 0x116432a8457027a 0x40201cc03908b6 0x21402d8341081e)))) (q (q (q (w 0x394014818906c6 0xbac36a80f301ee 0x18bc06384ff0e2a 0x57c0b581fd009a) (w 0xe40ae84cb00f6 0x164254818c8073 0x33c1b7817b01c2 0x85411f80bb07ba)) (q (w 0xa7c07781670dee 0x18d421a805b1036 0x11631981fd097a 0x18dc02281090c41) (w 0xe40a880390c76 0x10d402d8066808b 0x18f400a82850312 0xe431a863b008a))) (q (q (w 0xb1403680608073 0x2ec1f1833d0606 0x55437f80f90146 0xdcc09b812502fe) (w 0x454062807c808b 0x3437b817f02ce 0x4641bd83e30216 0x75442c818f0096)) (q (w 0x2f439982630306 0x1bfc07c889b0186 0x4dc02286650092 0x3601c817306e6) (w 0xe6401847d028d 0x2ec06387cd0c4d 0x44a025c65902de 0x6c40718329064a))))) (q (q (q (q (w 0x132c21a81db0e9e 0x1340608625056a 0x1ec0db816f018e 0x1a2025c00d0096) (w 0x240bc81070902 0x2e4071803d002e 0x38406780130bea 0x4e1ee81b704b2)) (q (w 0x1bdc02dc16710b9 0x31c009862080bf 0x334006816f0176 0x1942009c04b026e) (w 0x13c01f804102f6 0x2f4399818310b2 0x68c37f80f90186 0x4dc022866502aa))) (q (q (w 0x3402580130c76 0x4e20786ca801b 0x364194840f0299 0x12431b40458e9e) (w 0x51446387228093 0x2c40ab404b818e 0x151c290856702b2 0x12e063804b0a8a)) (q (w 0x1ec32480190c5d 0x19540268636809f 0x1874021873280c7 0x2ac25c80830036) (w 0x4c2ce401b8bf6 0x1c0c3d8826300f2 0x1f9c0a780f310ba 0x6c0008487022e)))) (q (q (q (w 0x7f410b84b900c6 0x59c00684cf016e 0x7431440138d4e 0x11402a401d88aa) (w 0x42413186250c4e 0x45c3f380f30e06 0x4c00e801b0002 0x140427181fd016e)) (q (w 0x3410b84b9099e 0xa2411f80f48027 0x140420b84e30a3e 0xe340c580ea808b) (w 0x166c062804480cf 0x4640058263021e 0x19c07b87330086 0x9c0b180630106))) (q (q (w 0x31c06184cf016e 0x18e00680130176 0x10c06280450231 0x43c13187330b32) (w 0x74041800b01ee 0x58c01380b700c6 0x30c063800d099e 0x12a005c1250026)) (q (w 0x13431780a5015a 0x3dc00684e300f6 0x19442e86208027 0x4c3538167001a) (w 0x5742fd816f05d6 0x4e00581fd02d6 0x7603d804d0c5d 0x17a013c05b03fd)))))) (q (q (q (q (q (w 0x7b405040438486 0x166c040814f0666 0x75c06a814b0286 0x9c021811103a6) (w 0xe402c804102d6 0xa140ae81fd04e6 0x30c00e86210c7a 0x3400980bb018e)) (q (w 0x4e2009c00b02ba 0x1d5408c84190f32 0x1ccc0ea8859031e 0x226c07c80c3017a) (w 0x2c00981fd0dfe 0x54317400b801a 0x2601e80088027 0x56c26780b70035))) (q (q (w 0x76243800d0037 0x4c31880350c79 0xc40784013809e 0x19240ba863c804f) (w 0x574009835b002a 0x76005801d0027 0x1a94046809f0d8d 0x15bc1d182d50742)) (q (w 0x61424c81530e06 0x15dc29a85430a9a 0xc0008021004a 0x15742ad8557034e) (w 0x7f435380b70036 0xe25c815b099e 0x53409781e30011 0x27413181eb0292)))) (q (q (q (w 0x54c381849107c6 0x139c18682490fde 0x15340c280f3014e 0xd941b188930a86) (w 0x156c2ab8001022e 0x6c014800302ce 0x7f42fd86a7016e 0x4c25c815b099e)) (q (w 0x600e800b001a 0xe31a80190c4d 0x1904318804d0c45 0xe440b080268013) (w 0x4e00c8449056a 0x434007825300b1 0xf441cb82a90c12 0xc0098621001f))) (q (q (w 0x2ec063800b0012 0xec40bd40018002 0xfc231863f0d8e 0x1b8c39e808307e2) (w 0x226c07c80b704ca 0x30c06386410c46 0xe267874d0dfe 0xe5c214810d0245)) (q (w 0x118c1a086c70762 0x20c1f183f109de 0x99402a86e30e7a 0x7f444d80f9016e) (w 0x133c3a6837309c6 0x30c06380bb0006 0x3400580010dfe 0x119c2bd85468007))))) (q (q (q (q (w 0x42c37b84eb02d2 0x13bc1d084930e9a 0x1ccc0ea88590272 0xc0fe889b01f2) (w 0x1bfc05e80c3018e 0x6006800b0002 0xec402384490ca9 0x6431480c70e2e)) (q (w 0x1932001c4550c6e 0x115c1d883e300ae 0x18a401a86610f32 0x432180030022) (w 0x6ba000c00b001a 0x16ca001c3f10fde 0x2600085ad02ea 0x10402c849b0d59))) (q (q (w 0x7442078409070a 0xe341a7806701d6 0x1ef409580968017 0x119c2ad84630a7a) (w 0x2dc0948037034e 0xee402981630d8e 0x3600085b5099e 0x342dc81710b61)) (q (w 0x242d7800b0b56 0x42d6807b0b76 0x5ea004c0010b66 0x1bd403083cd00a2) (w 0x10d414f82e90982 0xdcc16b805d072e 0x42d880010012 0x2e00085af0b66)))) (q (q (q (w 0xc140bd806f0261 0x130421c86f502ca 0x16c42718435053e 0x342dd40138002) (w 0x400980150b56 0x2e00085b30016 0x2400580bf02d9 0x260c080018002)) (q (w 0x1bb4043814102f9 0xac043807f073a 0x21c064400b8002 0x1b9a006c00100fe) (w 0x4e093802301ba 0x6604380150269 0x1aa009c0130001 0x18bc31e83430522))) (q (q (w 0x2c04381fd002a 0x56000807f001a 0x3420b80190001 0x2ec04940198016) (w 0x28c13380f3023e 0x21c0fe83eb0a16 0x2c000807f002a 0xb200ac0190092)) (q (w 0x85400b816701ce 0x47c0d580bb01a2 0x403f808703fa 0x2bc01981048037) (w 0x60c047802d0172 0x1b9c343873304c6 0x4c00d80f3023a 0x5403f808704b2))))))) (q (q (q (q (w 0x4006801902aa 0x4e00080870196 0x4c006803b0cb5 0xd7c04486c6802b) (w 0x1dac04c887b113a 0x5400680130c4e 0x4c09b800b09c6 0x1c043812c8017)) (q (w 0xec00584e30002 0x8e2000c013001a 0x3400081550026 0x2e405a40018012) (w 0x2608d843a800f 0x2052005c0d30115 0xfac3448707098a 0x1d400440038006))) (q (q (w 0x3f40c880ed0386 0x400f40098002 0x147c000800a801b 0x64400480068017) (w 0x1cc06b806f01f6 0x34c07e80ed067e 0x406f40098002 0x56000802e8027)) (q (w 0x48200cc00100e1 0x419f401b8002 0x7e00080e8803b 0x36a010c00101a5) (w 0x405940238002 0x9e0008094804b 0x12014c0010121 0x9407f40018002)))) (q (q (q (w 0x4a002c021015e 0x4e00f80170046 0x2005c5010015 0x2432540018012) (w 0x140038132802f 0x3401e801301ce 0x5c00c80210036 0x1600486330016)) (q (w 0x141b9805d004d 0x1c0018000800f 0x1eac3124003800a 0xc00083eb0012) (w 0x6004863f000a 0x443128015001d 0x6c00940038002 0x44168021003a))) (w 0x2400180090c66 0x1480090ca6 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h27 h28 h32 h33 h44 h52 h56 h58 h59 h60 h64 h78 h79 h80 h91 h96 h100 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2665 52) 56) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2716814 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 Z1245 57),Z2416,Z4041⟩,⟨Z247,(R u96 Z1650 96),Z2851,Z247⟩,⟨(R u79 Z539 79),(R u101 Z1935 101),Z3211,(R u79 Z539 79)⟩,⟨Z934,Z2218,Z3747,Z934⟩⟩,⟨⟨(R u1 Z38 1),Z1340,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4114⟩,⟨(R Z377 u136 136),(R u100 Z1753 100),(R u121 Z2933 121),(R Z377 u136 136)⟩,⟨(R Z613 u80 80),(R u101 Z1996 101),Z3317,(R Z613 u80 80)⟩,⟨(R Z1041 u116 116),(R u37 Z2281 37),Z3920,(R Z1041 u116 116)⟩⟩,⟨⟨(R u1 Z90 1),Z1507,Z2592,(R Z4134 u51 51)⟩,⟨Z469,(R u100 Z1846 100),(R u121 Z2980 121),Z469⟩,⟨(R (R u78 Z721 78) u80 80),Z2064,Z3471,(R (R u78 Z721 78) u80 80)⟩,⟨(R u85 Z1103 85),Z2356,Z3983,(R u85 Z1103 85)⟩⟩,⟨⟨Z146,(R u78 Z1546 78),(R u101 (R u85 Z2745 85) 101),Z4160⟩,⟨(R u78 Z498 78),(R u101 Z1894 101),(R u121 Z3144 121),(R u78 Z498 78)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3610,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1159 85),Z2376,Z4014,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u121 Z1271 121),(R u79 Z2421 79),Z4045⟩,⟨(R u78 Z291 78),(R u96 (R Z1656 u80 80) 96),(R u56 (R u52 Z2860 52) 56),(R u78 Z291 78)⟩,⟨Z547,(R u101 Z1941 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z547⟩,⟨Z969,Z2222,Z3773,Z969⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R Z2483 u80 80),Z4118⟩,⟨(R Z401 u80 80),Z1758,(R u121 Z2937 121),(R Z401 u80 80)⟩,⟨(R Z617 u80 80),(R u101 Z2000 101),Z3322,(R Z617 u80 80)⟩,⟨(R u85 Z1061 85),(R u101 Z2307 101),Z3927,(R u85 Z1061 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1527 96),(R Z2642 u116 116),Z4140⟩,⟨Z479,(R (R u100 Z1865 100) u116 116),(R u121 Z3037 121),Z479⟩,⟨(R (R u79 Z773 79) u80 80),(R u57 Z2076 57),Z3498,(R (R u79 Z773 79) u80 80)⟩,⟨(R u85 Z1108 85),(R u78 Z2362 78),Z3995,(R u85 Z1108 85)⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z1577 u15 15) u32 32),(R u56 Z2768 56),(R u100 Z174 100)⟩,⟨(R u78 Z502 78),(R u101 Z1901 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u78 Z502 78)⟩,⟨(R (R Z906 u20 20) u50 50),Z2165,Z3645,(R (R Z906 u20 20) u50 50)⟩,⟨(R u85 Z1171 85),Z2387,(R Z4023 u20 20),(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u79 Z2427 79),Z4084⟩,⟨Z333,(R u101 (R u65 Z1698 65) 101),(R (R (R u56 Z2883 56) u64 64) u184 184),Z333⟩,⟨Z565,(R u37 Z1960 37),Z3260,Z565⟩,⟨Z1016,(R u100 Z2254 100),Z3866,Z1016⟩⟩,⟨⟨(R u65 Z65 65),Z1434,(R Z2487 u80 80),Z4124⟩,⟨(R u1 Z421 1),(R u100 Z1796 100),(R u121 Z2941 121),(R u1 Z421 1)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u56 Z2025 56),Z3328,(R u79 (R u78 Z647 78) 79)⟩,⟨(R u85 Z1069 85),Z2329,(R Z3932 u50 50),(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u96 (R u78 Z1538 78) 96),Z2646,(R Z4146 u50 50)⟩,⟨(R u78 Z486 78),(R (R u100 Z1869 100) u116 116),(R u57 Z3111 57),(R u78 Z486 78)⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u121 Z2096 121),Z3505,(R (R (R Z798 u14 14) u15 15) u32 32)⟩,⟨Z1128,(R u78 Z2368 78),Z4000,Z1128⟩⟩,⟨⟨Z179,(R u96 Z1588 96),(R Z2801 u120 120),Z179⟩,⟨Z509,(R u37 Z1907 37),Z3198,Z509⟩,⟨Z924,Z2169,Z3663,Z924⟩,⟨(R u96 Z1216 96),Z2399,(R (R Z4027 u20 20) u51 51),(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1335,Z2439,Z4093⟩,⟨(R u79 Z344 79),(R (R (R Z1735 u33 33) u36 36) u50 50),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u79 Z344 79)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u37 Z1972 37),(R u96 Z3294 96),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R Z1037 u116 116),Z2262,Z3907,(R Z1037 u116 116)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1452 21),(R Z2588 u116 116),Z4128⟩,⟨Z455,(R u100 Z1801 100),(R u121 Z2945 121),Z455⟩,⟨(R u78 Z715 78),(R u100 Z2048 100),Z3427,(R u78 Z715 78)⟩,⟨(R u21 Z1078 21),Z2341,Z3938,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u96 (R u78 Z1542 78) 96),(R u37 (R u21 Z2719 21) 37),(R Z4152 u51 51)⟩,⟨(R u78 Z492 78),(R u101 Z1889 101),(R u121 Z3132 121),(R u78 Z492 78)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u121 Z2109 121),Z3522,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1142 21),Z2372,(R Z4004 u51 51),(R u21 Z1142 21)⟩⟩,⟨⟨(R u100 Z183 100),(R u96 Z1634 96),(R u56 Z2814 56),(R u100 Z183 100)⟩,⟨(R u27 Z522 27),(R u37 Z1912 37),Z3207,(R u27 Z522 27)⟩,⟨Z928,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3697,Z928⟩,⟨(R Z1231 u120 120),(R u79 Z2412 79),(R Z4033 u20 20),(R Z1231 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u57 (R u27 Z1248 27) 57),(R u79 Z2417 79),(R Z4042 u50 50)⟩,⟨(R u78 Z284 78),(R u96 (R Z1653 u80 80) 96),(R Z2853 u120 120),(R u78 Z284 78)⟩,⟨Z542,(R u101 Z1937 101),Z3231,Z542⟩,⟨Z936,Z2219,Z3752,Z936⟩⟩,⟨⟨(R u1 Z39 1),(R u27 Z1353 27),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4115⟩,⟨Z383,(R u100 Z1754 100),(R u121 Z2934 121),Z383⟩,⟨(R Z614 u80 80),(R u101 Z1997 101),Z3318,(R Z614 u80 80)⟩,⟨(R u21 Z1044 21),(R u37 Z2287 37),Z3921,(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1518,(R Z2593 u116 116),Z4135⟩,⟨Z473,(R u100 Z1849 100),(R u121 Z2981 121),Z473⟩,⟨(R (R u78 Z723 78) u80 80),(R u57 Z2067 57),Z3473,(R (R u78 Z723 78) u80 80)⟩,⟨(R u85 Z1104 85),Z2358,Z3984,(R u85 Z1104 85)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1553,(R u101 (R u85 Z2746 85) 101),Z4161⟩,⟨Z499,(R u101 Z1895 101),Z3158,Z499⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3632,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1167 85),Z2382,Z4016,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u121 Z1280 121),(R u79 Z2424 79),Z4048⟩,⟨(R Z296 u69 69),(R u96 (R Z1657 u80 80) 96),(R u56 Z2862 56),(R Z296 u69 69)⟩,⟨(R u79 Z551 79),Z1957,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u79 Z551 79)⟩,⟨Z972,Z2250,Z3774,Z972⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R Z2484 u80 80),Z4119⟩,⟨(R Z403 u80 80),Z1763,(R u121 Z2938 121),(R Z403 u80 80)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z2009,Z3323,(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R u85 Z1064 85),(R u101 Z2310 101),Z3929,(R u85 Z1064 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u96 (R u78 Z1529 78) 96),(R Z2643 u116 116),(R (R Z4141 u50 50) u51 51)⟩,⟨(R Z480 u14 14),(R u100 Z1866 100),(R u121 Z3039 121),(R Z480 u14 14)⟩,⟨(R (R u79 Z774 79) u80 80),(R u57 Z2080 57),Z3500,(R (R u79 Z774 79) u80 80)⟩,⟨(R u85 Z1109 85),(R u78 Z2365 78),Z3996,(R u85 Z1109 85)⟩⟩,⟨⟨Z175,(R u96 (R u79 Z1582 79) 96),Z2796,Z175⟩,⟨(R u78 Z503 78),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u78 Z503 78)⟩,⟨Z920,Z2166,Z3649,Z920⟩,⟨Z1182,Z2388,(R Z4024 u20 20),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u79 Z2428 79),Z4086⟩,⟨(R u79 Z334 79),(R u101 (R u65 Z1703 65) 101),(R u57 Z2924 57),(R u79 Z334 79)⟩,⟨Z566,(R u37 Z1961 37),Z3261,Z566⟩,⟨Z1017,Z2256,Z3868,Z1017⟩⟩,⟨⟨(R u65 Z67 65),(R u96 Z1437 96),(R (R (R Z2511 u33 33) u50 50) u51 51),(R Z4125 u50 50)⟩,⟨(R u65 Z434 65),(R u100 Z1797 100),(R u121 Z2942 121),(R u65 Z434 65)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u56 Z2031 56),Z3351,(R u79 (R u78 Z648 78) 79)⟩,⟨(R u85 Z1073 85),Z2330,(R Z3933 u51 51),(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z125 65),(R u96 Z1539 96),Z2700,(R Z4147 u50 50)⟩,⟨Z488,(R (R u100 Z1870 100) u116 116),(R u57 Z3112 57),Z488⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u121 Z2100 121),Z3517,(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨Z1129,Z2369,(R Z4001 u50 50),Z1129⟩⟩,⟨⟨(R u100 Z180 100),(R u96 (R u79 Z1589 79) 96),(R Z2802 u120 120),(R u100 Z180 100)⟩,⟨Z512,(R u37 Z1908 37),Z3199,Z512⟩,⟨Z925,Z2170,Z3665,Z925⟩,⟨(R u96 Z1219 96),(R Z2404 u15 15),(R Z4028 u20 20),(R u96 Z1219 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1336,Z2450,Z4094⟩,⟨(R Z349 u69 69),(R u100 Z1749 100),(R u121 Z2930 121),(R Z349 u69 69)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 Z1985 101),(R u96 Z3300 96),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R Z1038 u116 116),(R u100 Z2264 100),Z3908,(R Z1038 u116 116)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1470 u157 157),(R Z2589 u116 116),Z4131⟩,⟨Z459,Z1810,(R u121 Z2977 121),Z459⟩,⟨(R (R u78 Z718 78) u80 80),(R u100 Z2050 100),Z3445,(R (R u78 Z718 78) u80 80)⟩,⟨(R u21 Z1081 21),Z2343,Z3939,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u78 Z1543 78),(R u37 (R u21 Z2720 21) 37),(R Z4153 u51 51)⟩,⟨Z495,(R u101 Z1890 101),(R u121 Z3137 121),Z495⟩,⟨(R u21 (R u1 Z847 1) 21),Z2117,Z3524,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1143 21),(R u78 Z2373 78),Z4006,(R u21 Z1143 21)⟩⟩,⟨⟨(R u100 Z185 100),(R u96 Z1637 96),(R u56 Z2815 56),(R u100 Z185 100)⟩,⟨(R u27 Z528 27),(R u101 Z1932 101),Z3208,(R u27 Z528 27)⟩,⟨Z929,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3701,Z929⟩,⟨Z1235,Z2413,Z4037,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u57 (R u27 Z1251 27) 57),(R u79 Z2418 79),(R Z4043 u51 51)⟩,⟨(R u78 Z288 78),(R u96 Z1654 96),(R Z2855 u120 120),(R u78 Z288 78)⟩,⟨(R u79 Z543 79),(R u101 Z1939 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u79 Z543 79)⟩,⟨(R (R Z959 u20 20) u51 51),Z2220,Z3756,(R (R Z959 u20 20) u51 51)⟩⟩,⟨⟨(R u1 Z41 1),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2467,(R Z4116 u50 50)⟩,⟨Z386,Z1755,(R u121 Z2935 121),Z386⟩,⟨Z615,(R u101 Z1998 101),Z3319,Z615⟩,⟨(R u21 Z1050 21),(R Z2299 u173 173),(R Z3922 u20 20),(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1521 u14 14) u32 32),Z2639,Z4136⟩,⟨Z474,(R u100 Z1851 100),(R u121 Z2982 121),Z474⟩,⟨(R u79 Z763 79),(R u57 Z2070 57),Z3488,(R u79 Z763 79)⟩,⟨(R u85 Z1105 85),(R u78 Z2359 78),Z3990,(R u85 Z1105 85)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R u27 Z1566 27),Z2753,Z4167⟩,⟨Z500,(R u101 Z1896 101),Z3168,Z500⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3635,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1168 85),Z2383,(R Z4017 u20 20),(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1282 u91 91),Z2425,Z4049⟩,⟨(R (R Z326 u5 5) u15 15),(R u96 (R Z1658 u80 80) 96),(R u56 Z2863 56),(R (R Z326 u5 5) u15 15)⟩,⟨(R u79 Z556 79),Z1958,Z3258,(R u79 Z556 79)⟩,⟨Z981,(R u100 Z2251 100),Z3823,Z981⟩⟩,⟨⟨(R u65 Z63 65),(R u96 Z1431 96),(R Z2485 u80 80),Z4122⟩,⟨(R Z404 u80 80),Z1765,(R u121 Z2939 121),(R Z404 u80 80)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z2011,Z3325,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u85 Z1065 85),(R u101 Z2311 101),Z3930,(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1530 96),(R Z2644 u116 116),(R Z4142 u50 50)⟩,⟨(R Z481 u14 14),(R (R u100 Z1867 100) u116 116),Z3105,(R Z481 u14 14)⟩,⟨(R (R u79 Z775 79) u80 80),(R Z2086 u33 33),Z3501,(R (R u79 Z775 79) u80 80)⟩,⟨(R u85 Z1111 85),Z2366,Z3997,(R u85 Z1111 85)⟩⟩,⟨⟨(R u100 Z176 100),(R u96 Z1583 96),Z2797,(R u100 Z176 100)⟩,⟨(R u78 Z504 78),Z1905,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u78 Z504 78)⟩,⟨Z922,Z2167,Z3651,Z922⟩,⟨(R u56 Z1192 56),Z2390,(R Z4025 u20 20),(R u56 Z1192 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2429,(R Z4088 u50 50)⟩,⟨(R u79 Z335 79),(R u101 (R u65 Z1704 65) 101),(R u57 Z2925 57),(R u79 Z335 79)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u37 Z1969 37),Z3262,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z1026,(R u100 Z2258 100),(R Z3900 u20 20),Z1026⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1444 u91 91) u124 124),(R u121 Z2516 121),(R Z4126 u51 51)⟩,⟨(R u65 Z437 65),(R u100 Z1799 100),(R u121 Z2943 121),(R u65 Z437 65)⟩,⟨(R u78 Z651 78),(R u100 Z2042 100),Z3388,(R u78 Z651 78)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2335,Z3934,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u96 (R u78 Z1540 78) 96),(R u37 (R u21 Z2710 21) 37),(R Z4148 u51 51)⟩,⟨Z489,(R u37 Z1879 37),(R u57 Z3117 57),Z489⟩,⟨Z830,(R u121 Z2102 121),Z3519,Z830⟩,⟨(R u21 Z1140 21),(R u78 Z2370 78),(R Z4002 u50 50),(R u21 Z1140 21)⟩⟩,⟨⟨Z181,(R u79 Z1595 79),(R Z2803 u120 120),Z181⟩,⟨(R u27 Z515 27),(R u37 Z1910 37),Z3205,(R u27 Z515 27)⟩,⟨Z926,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3668,Z926⟩,⟨(R u96 Z1222 96),Z2409,(R Z4029 u20 20),(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨Z35,Z1337,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4100⟩,⟨Z353,(R u100 Z1750 100),(R u121 Z2931 121),Z353⟩,⟨Z595,(R u101 Z1986 101),(R u96 Z3306 96),Z595⟩,⟨(R Z1039 u116 116),(R u100 Z2267 100),(R Z3911 u51 51),(R Z1039 u116 116)⟩⟩,⟨⟨Z87,Z1496,(R Z2590 u116 116),Z4132⟩,⟨Z462,Z1811,(R u121 Z2978 121),Z462⟩,⟨(R (R u78 Z719 78) u80 80),(R u100 Z2055 100),Z3446,(R (R u78 Z719 78) u80 80)⟩,⟨(R u21 Z1083 21),Z2346,(R Z3981 u20 20),(R u21 Z1083 21)⟩⟩,⟨⟨Z139,Z1544,(R u101 (R u85 Z2736 85) 101),Z4158⟩,⟨(R u78 Z496 78),(R u101 Z1891 101),(R u121 Z3138 121),(R u78 Z496 78)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2124,Z3525,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1144 21),(R u78 Z2374 78),Z4007,(R u21 Z1144 21)⟩⟩,⟨⟨(R u100 Z186 100),(R u96 Z1641 96),Z2849,(R u100 Z186 100)⟩,⟨(R u27 Z532 27),(R u101 Z1933 101),Z3209,(R u27 Z532 27)⟩,⟨Z930,Z2205,Z3703,Z930⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2414,Z4039,(R u57 (R u27 Z1239 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u121 Z1268 121),Z2420,Z4044⟩,⟨(R u78 Z290 78),(R u96 (R Z1655 u80 80) 96),(R Z2856 u120 120),(R u78 Z290 78)⟩,⟨(R u79 Z545 79),(R u101 Z1940 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u79 Z545 79)⟩,⟨Z968,Z2221,Z3765,Z968⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2473,(R Z4117 u51 51)⟩,⟨(R Z400 u80 80),Z1757,(R u121 Z2936 121),(R Z400 u80 80)⟩,⟨(R Z616 u80 80),(R u101 Z1999 101),Z3321,(R Z616 u80 80)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z2304 101),Z3923,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1524 u14 14) u32 32),(R Z2641 u116 116),Z4139⟩,⟨Z475,(R u100 Z1857 100),(R u121 Z3036 121),Z475⟩,⟨(R (R u79 Z771 79) u80 80),(R u57 Z2074 57),Z3495,(R (R u79 Z771 79) u80 80)⟩,⟨(R u85 Z1106 85),Z2361,Z3992,(R u85 Z1106 85)⟩⟩,⟨⟨Z173,(R u27 Z1571 27),(R u56 Z2767 56),Z173⟩,⟨Z501,(R u101 Z1898 101),Z3178,Z501⟩,⟨Z883,Z2164,Z3639,Z883⟩,⟨(R u85 Z1170 85),Z2385,(R Z4021 u20 20),(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1288,(R u79 Z2426 79),Z4082⟩,⟨(R u79 Z331 79),(R u101 (R u65 Z1692 65) 101),(R u56 (R u52 Z2871 52) 56),(R u79 Z331 79)⟩,⟨(R Z562 u91 91),(R u37 Z1959 37),Z3259,(R Z562 u91 91)⟩,⟨(R Z983 u91 91),Z2253,Z3854,(R Z983 u91 91)⟩⟩,⟨⟨(R u65 Z64 65),(R u96 Z1432 96),(R Z2486 u80 80),Z4123⟩,⟨(R Z405 u80 80),(R (R (R Z1788 u33 33) u36 36) u51 51),(R u121 Z2940 121),(R Z405 u80 80)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u56 Z2019 56),Z3327,(R u79 (R u78 Z645 78) 79)⟩,⟨(R u85 Z1068 85),Z2325,Z3931,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u78 Z1536 78),(R Z2645 u116 116),(R Z4143 u50 50)⟩,⟨(R Z484 u14 14),(R (R u100 Z1868 100) u116 116),(R u57 Z3106 57),(R Z484 u14 14)⟩,⟨Z795,(R u121 Z2093 121),Z3503,Z795⟩,⟨(R u85 Z1112 85),Z2367,Z3998,(R u85 Z1112 85)⟩⟩,⟨⟨(R u100 Z177 100),(R u96 (R u79 Z1587 79) 96),Z2798,(R u100 Z177 100)⟩,⟨Z505,(R u37 Z1906 37),(R (R (R Z3184 u58 58) u64 64) u190 190),Z505⟩,⟨Z923,Z2168,Z3661,Z923⟩,⟨(R u96 Z1213 96),Z2394,(R (R Z4026 u20 20) u50 50),(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2435,(R Z4090 u51 51)⟩,⟨(R u79 Z343 79),Z1712,(R u57 Z2928 57),(R u79 Z343 79)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 Z1970 37),Z3263,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z1036,(R u100 Z2260 100),Z3901,Z1036⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1449 21),Z2586,Z4127⟩,⟨(R u65 Z443 65),(R u100 Z1800 100),(R u121 Z2944 121),(R u65 Z443 65)⟩,⟨(R u79 Z656 79),(R u100 Z2044 100),Z3412,(R u79 Z656 79)⟩,⟨Z1076,Z2340,Z3935,Z1076⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1541 96),(R u37 (R u21 Z2716 21) 37),(R Z4149 u51 51)⟩,⟨(R u78 Z491 78),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u57 Z3118 57),(R u78 Z491 78)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u121 Z2106 121),Z3521,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1141 21),(R u78 Z2371 78),(R Z4003 u51 51),(R u21 Z1141 21)⟩⟩,⟨⟨(R u100 Z182 100),(R u79 Z1599 79),Z2806,(R u100 Z182 100)⟩,⟨(R u27 Z520 27),(R u37 Z1911 37),Z3206,(R u27 Z520 27)⟩,⟨Z927,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3670,Z927⟩,⟨(R u96 Z1225 96),Z2411,(R Z4032 u20 20),(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1339,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4102⟩,⟨(R Z376 u136 136),(R u100 Z1752 100),(R u121 Z2932 121),(R Z376 u136 136)⟩,⟨(R Z612 u80 80),(R u101 Z1987 101),(R (R Z3311 u120 120) u124 124),(R Z612 u80 80)⟩,⟨(R Z1040 u116 116),(R u37 Z2278 37),Z3916,(R Z1040 u116 116)⟩⟩,⟨⟨Z88,Z1500,(R Z2591 u116 116),(R Z4133 u50 50)⟩,⟨Z463,Z1817,(R u121 Z2979 121),Z463⟩,⟨(R (R u78 Z720 78) u80 80),(R Z2061 u120 120),Z3469,(R (R u78 Z720 78) u80 80)⟩,⟨(R u21 Z1085 21),(R Z2351 u14 14),(R Z3982 u20 20),(R u21 Z1085 21)⟩⟩,⟨⟨Z141,(R u78 Z1545 78),(R u101 (R u85 Z2742 85) 101),Z4159⟩,⟨(R u78 Z497 78),(R u101 Z1892 101),(R u121 Z3143 121),(R u78 Z497 78)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3598,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1157 85),(R u78 Z2375 78),Z4008,(R u85 Z1157 85)⟩⟩,⟨⟨(R u100 Z187 100),(R u96 Z1647 96),Z2850,(R u100 Z187 100)⟩,⟨(R Z534 u15 15),(R u101 Z1934 101),Z3210,(R Z534 u15 15)⟩,⟨Z932,Z2217,Z3742,Z932⟩,⟨(R u57 Z1242 57),(R u79 Z2415 79),Z4040,(R u57 Z1242 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
