import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2570439 : Store4 := (node (node (node (node (node (lf 286739) (lf 4228341811) (lf 1153045214564843680) (lf 1376291)) (node (lf 14429642887) (lf 35738154827808) (lf 16980484269) (lf 17046683715)) (node (lf 161631296610338) (lf 3984911095072614285324) (lf 68727731888189) (lf 161631296610338)) (node (lf 167129056133164) (lf 999917878962176198) (lf 3195179) (lf 167129056133164))) (node (node (lf 13355901063) (lf 68723839311925) (lf 130307497435301) (lf 1597608)) (node (lf 103364831690900) (lf 1630403) (lf 17248936173) (lf 139653010145376)) (node (lf 1044936280432255142) (lf 14027448519) (lf 69826438225983) (lf 1044936280432255142)) (node (lf 12953460881) (lf 16846151899) (lf 3326271) (lf 12953460881))) (node (node (lf 927837190414786694) (lf 16980123837) (lf 1071984270166999206) (lf 126455917625396)) (node (lf 1318945) (lf 127008023109831) (lf 679987) (lf 17046683755)) (node (lf 3288703013) (lf 123709085556881) (lf 17249067257) (lf 3288703013)) (node (lf 29140413874196) (lf 69825364451415) (lf 3277149) (lf 29140413874196))) (node (node (lf 12147925139) (lf 12953575599) (lf 909419) (lf 139650862661696)) (node (lf 55528894341157) (lf 12175328519692063703106) (lf 2056315) (lf 55528894341157)) (node (lf 1433647) (lf 14497235140) (lf 3293443) (lf 1433647)) (node (lf 104465954128022) (lf 14967038159) (lf 3187075) (lf 104465954128022)))) (node (node (node (lf 1204359) (lf 12685107355) (lf 15504023779) (lf 1597475)) (node (lf 270357) (lf 7121298999747529801888) (lf 69826438291535) (lf 126458199326806)) (node (lf 15503532199) (lf 13758931085) (lf 68727664771132) (lf 15503532199)) (node (lf 106114751783057) (lf 999917328870719638) (lf 3326251) (lf 106114751783057))) (node (node (lf 112709673787525) (lf 11658900736126696767532) (lf 1062975421309026468) (lf 15436415078)) (node (lf 10805797015) (lf 6778626117) (lf 17248886993) (lf 136354743648356)) (node (lf 483373) (lf 16040714439) (lf 69826371108926) (lf 483373)) (node (lf 3557187603) (lf 68725987057755) (lf 3162443) (lf 3557187603))) (node (node (lf 7674638256168252850316) (lf 9298023808194401697964) (lf 15638257893) (lf 138550545711156)) (node (lf 1843361) (lf 1035945575865442498) (lf 2056371) (lf 139654889193596)) (node (lf 4094009381) (lf 1728595) (lf 141304224751841) (lf 4094009381)) (node (lf 101716973625493) (lf 123710025195735) (lf 3318163) (lf 101716973625493))) (node (node (lf 1220741) (lf 17114325179) (lf 1958123) (lf 15033983072)) (node (lf 95119098552453) (lf 1925325) (lf 8523833435) (lf 95119098552453)) (node (lf 4228243495) (lf 14497120404) (lf 3244315) (lf 4228243495)) (node (lf 12953526453) (lf 1843297) (lf 12080775220) (lf 12953526453)))) (node (node (node (lf 11074117765) (lf 12550824091) (lf 59930162274341) (lf 15435874339)) (node (lf 1532059) (lf 9445602264933327044768) (lf 17114718439) (lf 138552827412566)) (node (lf 15503515783) (lf 6376005711) (lf 140754468946156) (lf 15503515783)) (node (lf 97318390276241) (lf 136354476007638) (lf 3277107) (lf 97318390276241))) (node (node (lf 13758472325) (lf 139101174472891) (lf 60480052543526) (lf 16912810108)) (node (lf 10403111055) (lf 15369543813) (lf 1153052362329948336) (lf 15772467302)) (node (lf 1433773) (lf 1712209) (lf 1153061709118554302) (lf 1433773)) (node (lf 12148170899) (lf 1567320846287716428) (lf 3293515) (lf 12148170899))) (node (node (lf 3422724115) (lf 1432179870104240174) (lf 15638257833) (lf 117660629778496)) (node (lf 12953329809) (lf 581701) (lf 137454121795762) (lf 12953329809)) (node (lf 12685025453) (lf 1761491) (lf 17249018081) (lf 12685025453)) (node (lf 846776247694688404) (lf 15101321431) (lf 3309933) (lf 846776247694688404))) (node (node (lf 5838659603) (lf 2089151) (lf 68726792429645) (lf 15436636262)) (node (lf 125905424130181) (lf 1794243) (lf 16980598971) (lf 125905424130181)) (node (lf 12819243183) (lf 51682885648454) (lf 3309861) (lf 12819243183)) (node (lf 16711688377) (lf 436900847076114464) (lf 14362476630) (lf 16711688377)))) (node (node (node (lf 13221798021) (lf 35738222026805) (lf 486444291670442020) (lf 17046683683)) (node (lf 12684845197) (lf 581699) (lf 17114718383) (lf 15033262176)) (node (lf 828759099802173604) (lf 5302181903) (lf 140754468831420) (lf 828759099802173604)) (node (lf 11879686289) (lf 8255152219) (lf 3162431) (lf 11879686289))) (node (node (lf 13892722831) (lf 12953559221) (lf 128108608413863) (lf 13087703092)) (node (lf 999903581619568790) (lf 6912860231) (lf 1007699) (lf 16643981419)) (node (lf 1925295) (lf 15101206735) (lf 141304359002361) (lf 1925295)) (node (lf 1482805) (lf 69825498701915) (lf 3277139) (lf 1482805))) (node (node (lf 12013707411) (lf 140200686117051) (lf 136904835899561) (lf 12885778496)) (node (lf 319523) (lf 630851) (lf 140754200363224) (lf 319523)) (node (lf 15906218149) (lf 14430134419) (lf 3195139) (lf 15906218149)) (node (lf 12819308695) (lf 140202699612375) (lf 3285391) (lf 12819308695))) (node (node (lf 14429642899) (lf 35738289143856) (lf 16980484325) (lf 16643981379)) (node (lf 810742502202318980) (lf 7315529805) (lf 9372081034554964132026) (lf 810742502202318980)) (node (lf 16040583343) (lf 122610110881991) (lf 3260711) (lf 16040583343)) (node (lf 1531963) (lf 123710025113761) (lf 1925264) (lf 1531963))))) (node (node (node (node (lf 548883) (lf 8254906427) (lf 1153045214162190496) (lf 12080021539)) (node (lf 2214780949) (lf 106115691323553) (lf 15906480301) (lf 17047249022)) (node (lf 11745435815) (lf 14027432133) (lf 68726792364093) (lf 11745435815)) (node (lf 106114751783081) (lf 999917878962176150) (lf 3244331) (lf 106114751783081))) (node (node (lf 13356032135) (lf 68723839311917) (lf 1062977070778040516) (lf 14362673238)) (node (lf 103364831690892) (lf 1728707) (lf 16040960177) (lf 126459138850916)) (node (lf 1044936280432255140) (lf 14966989007) (lf 69827176546398) (lf 1044936280432255140)) (node (lf 7084346957107568115856) (lf 14967070875) (lf 3350935) (lf 7084346957107568115856))) (node (node (lf 792721505079378060) (lf 12685058221) (lf 1044962122311188646) (lf 12080472116)) (node (lf 6510092321) (lf 118211393151111) (lf 67076786634802) (lf 17047576702)) (node (lf 4094042157) (lf 14027432081) (lf 17249067233) (lf 4094042157)) (node (lf 32988905898004) (lf 69825364418639) (lf 3293533) (lf 32988905898004))) (node (node (lf 1220755) (lf 140200686117039) (lf 876643) (lf 14362001475)) (node (lf 1315079681447600162) (lf 1695949) (lf 8523849851) (lf 1315079681447600162)) (node (lf 3288719399) (lf 14497235092) (lf 3326211) (lf 3288719399)) (node (lf 101167016493206) (lf 17114587351) (lf 3219847) (lf 101167016493206)))) (node (node (node (lf 1597575) (lf 16845873339) (lf 1053968771944571074) (lf 14362001443)) (node (lf 2147663892) (lf 9445602264933595545776) (lf 69826438291503) (lf 14362173526)) (node (lf 127004935774343) (lf 1062963875027648652) (lf 563017030879117372) (lf 127004935774343)) (node (lf 12953460911) (lf 15101272279) (lf 3211569) (lf 12953460911))) (node (node (lf 11611021453) (lf 11658900734477227950124) (lf 1062977070777794724) (lf 1376363)) (node (lf 12819112091) (lf 1459221259950268482) (lf 1153052362330144976) (lf 138553766936676)) (node (lf 385059) (lf 13893165199) (lf 141304358985967) (lf 385059)) (node (lf 11289668610479358230546) (lf 68725987057741) (lf 3195211) (lf 11289668610479358230546))) (node (node (lf 936845490254913678) (lf 1564735) (lf 136904835916005) (lf 139650057355316)) (node (lf 12953329809) (lf 963883583311200390) (lf 1859795) (lf 12953329809)) (node (lf 7315234853) (lf 6107619411) (lf 17249050849) (lf 7315234853)) (node (lf 846777897163571364) (lf 140202833862875) (lf 3178861) (lf 846777897163571364))) (node (node (lf 1482901) (lf 17114325179) (lf 1925347) (lf 15301640259)) (node (lf 125905692598437) (lf 1695939) (lf 8523833403) (lf 125905692598437)) (node (lf 7449468967) (lf 1761367) (lf 3178789) (lf 7449468967)) (node (lf 12416622761) (lf 53332690051153) (lf 12886081600) (lf 12416622761)))) (node (node (node (lf 13221601413) (lf 16845856923) (lf 59380406698052) (lf 876579)) (node (lf 1794203) (lf 9445602263833815416992) (lf 16040911055) (lf 139652339056726)) (node (lf 1035923583082487942) (lf 7449747535) (lf 1153060609606910140) (lf 1035923583082487942)) (node (lf 11879686313) (lf 1794139) (lf 3178813) (lf 11879686313))) (node (node (lf 918828891648401540) (lf 12685107381) (lf 56631426072614) (lf 17047027838)) (node (lf 14966546583) (lf 1026932878448541828) (lf 1153052362061512880) (lf 136354877866086)) (node (lf 1532077) (lf 6510223439) (lf 1153061709118423230) (lf 1532077)) (node (lf 1532083) (lf 1567320846489067596) (lf 3342667) (lf 1532083))) (node (node (lf 3422740499) (lf 1432213954964701230) (lf 136904835915945) (lf 123158187999296)) (node (lf 15100813457) (lf 663623) (lf 2039929) (lf 15100813457)) (node (lf 15906250925) (lf 1794259) (lf 17249018049) (lf 15906250925)) (node (lf 846777897163456660) (lf 140202833862863) (lf 3342701) (lf 846777897163456660))) (node (node (lf 152837887811602) (lf 17114325167) (lf 68726792429613) (lf 876611)) (node (lf 99517413499013) (lf 1053962173398220994) (lf 17114816731) (lf 99517413499013)) (node (lf 12819226791) (lf 51682885648406) (lf 3326245) (lf 12819226791)) (node (lf 16711622825) (lf 53332622934048) (lf 15033565280) (lf 16711622825)))) (node (node (node (lf 11208351879) (lf 68723839311931) (lf 59380406452260) (lf 12080971828)) (node (lf 12684894357) (lf 680003) (lf 16040714415) (lf 15772418144)) (node (lf 8560118009301034123428) (lf 7449862223) (lf 2089087) (lf 8560118009301034123428)) (node (lf 106114751733905) (lf 6376087635) (lf 3211583) (lf 106114751733905))) (node (node (lf 11745222791) (lf 139101174472885) (lf 127008828350631) (lf 117659824472116)) (node (lf 999903581619568782) (lf 6912925767) (lf 1007667) (lf 16644923512)) (node (lf 1925307) (lf 123709085573265) (lf 17249067261) (lf 1925307)) (node (lf 33538661834789) (lf 53332690001999) (lf 3178845) (lf 33538661834789))) (node (node (lf 7748434236364146507923) (lf 12953575599) (lf 16712016041) (lf 15772155968)) (node (lf 417827) (lf 745549) (lf 140754200363192) (lf 417827)) (node (lf 12684992653) (lf 14698569875) (lf 3227907) (lf 12684992653)) (node (lf 12416508055) (lf 14967070935) (lf 3309935) (lf 12416508055))) (node (node (lf 1237127) (lf 35738289143840) (lf 15906676941) (lf 16644595832)) (node (lf 1026915284316102788) (lf 6241755205) (lf 2072701) (lf 1026915284316102788)) (node (lf 16040452239) (lf 122610110881943) (lf 3309863) (lf 16040452239)) (node (lf 4228358203) (lf 1153045214564909264) (lf 16644178040) (lf 4228358203))))) (node (node (node (node (lf 141841429446674) (lf 12819341499) (lf 1859683) (lf 12885426211)) (node (lf 188437) (lf 141300197744817) (lf 139104127590573) (lf 123159664394326)) (node (lf 127005338443943) (lf 15906513101) (lf 68727664902236) (lf 127005338443943)) (node (lf 97318524493969) (lf 972895731106496662) (lf 3260715) (lf 97318524493969))) (node (node (lf 891803995751956615) (lf 68723570810925) (lf 1062977070778040484) (lf 15033761888)) (node (lf 103364428988556) (lf 1859779) (lf 15906709713) (lf 15301697636)) (node (lf 385069) (lf 16040730831) (lf 69827176546366) (lf 385069)) (node (lf 1466419) (lf 16846119067) (lf 3227973) (lf 1466419))) (node (node (lf 936836693155233932) (lf 16980091061) (lf 1071984270166769830) (lf 15772057652)) (node (lf 1319057) (lf 127007486173319) (lf 2056419) (lf 138555109113976)) (node (lf 3288702989) (lf 15101206673) (lf 17249067201) (lf 3288702989)) (node (lf 103915996995749) (lf 12913288357932669026382) (lf 3342685) (lf 103915996995749))) (node (node (lf 12147925139) (lf 17114341567) (lf 1007723) (lf 14362894422)) (node (lf 1315106069726666786) (lf 1679555) (lf 8389615707) (lf 1315106069726666786)) (node (lf 4228259887) (lf 118761350267028) (lf 3350935) (lf 4228259887)) (node (lf 104465954029718) (lf 17114587343) (lf 1179683) (lf 104465954029718)))) (node (node (node (lf 1597587) (lf 12819325083) (lf 1876069) (lf 15033172003)) (node (lf 155035032051730) (lf 9445602264933595545760) (lf 13503516619794991923246) (lf 15772336214)) (node (lf 11745419399) (lf 1695823) (lf 68726725247036) (lf 11745419399)) (node (lf 11879702673) (lf 16711885015) (lf 3326257) (lf 11879702673))) (node (node (lf 13758505101) (lf 106115557187765) (lf 1892455) (lf 1925288)) (node (lf 14966595739) (lf 15369609413) (lf 1153052362330144944) (lf 139653278580836)) (node (lf 483363) (lf 16040845519) (lf 141304358985919) (lf 483363)) (node (lf 1482931) (lf 1567305453124927564) (lf 3244363) (lf 1482931))) (node (node (lf 936845490254913676) (lf 69823350956091) (lf 128108608659625) (lf 12885450816)) (node (lf 15100813457) (lf 1035941177349128326) (lf 1859763) (lf 15100813457)) (node (lf 7315365933) (lf 5839151123) (lf 17249050817) (lf 7315365933)) (node (lf 846777897163571348) (lf 15101321435) (lf 3195245) (lf 846777897163571348))) (node (node (lf 12147925125) (lf 1564847) (lf 2056427) (lf 15302418532)) (node (lf 99517145063557) (lf 1794255) (lf 17114833147) (lf 99517145063557)) (node (lf 7449600047) (lf 52232641470535) (lf 3195173) (lf 7449600047)) (node (lf 16711622837) (lf 53332555735073) (lf 1179715) (lf 16711622837)))) (node (node (node (lf 11074183301) (lf 9224227824150620029082) (lf 59380406698020) (lf 1925155)) (node (lf 12550627475) (lf 1597507) (lf 16040911023) (lf 125359358771296)) (node (lf 101716168335525) (lf 6375989319) (lf 140754468946108) (lf 101716168335525)) (node (lf 106114751766673) (lf 6376104027) (lf 3277117) (lf 106114751766673))) (node (node (lf 9731956871) (lf 16980091067) (lf 60480052314150) (lf 105565196386356)) (node (lf 855771900466610318) (lf 1630279) (lf 1153051262549885104) (lf 138553901154406)) (node (lf 1925293) (lf 6510223437) (lf 1153061708313116862) (lf 1925293)) (node (lf 1466515) (lf 1826911) (lf 3293521) (lf 1466515))) (node (node (lf 5570224147) (lf 12953575611) (lf 16712016101) (lf 125357211287616)) (node (lf 15101075617) (lf 663621) (lf 141303956185273) (lf 15101075617)) (node (lf 12684992677) (lf 1728659) (lf 17248821441) (lf 12684992677)) (node (lf 12416606375) (lf 15101321423) (lf 3211631) (lf 12416606375))) (node (node (lf 1237139) (lf 1581121) (lf 13429720636300764741676) (lf 1925187)) (node (lf 125906229502117) (lf 1679437) (lf 17114816699) (lf 125906229502117)) (node (lf 11745419407) (lf 47834259308566) (lf 3211559) (lf 11745419407)) (node (lf 106115288703145) (lf 53332622835744) (lf 15302000740) (lf 106115288703145)))) (node (node (node (lf 13355835527) (lf 68723570860085) (lf 125909316706469) (lf 12886278208)) (node (lf 846764701211852940) (lf 811075) (lf 140203773452463) (lf 136354475212896)) (node (lf 1044931881915957412) (lf 7449731087) (lf 69827243663455) (lf 1044931881915957412)) (node (lf 12953460905) (lf 8255168603) (lf 3277119) (lf 12953460905))) (node (node (lf 13892706439) (lf 12953559213) (lf 131407143297191) (lf 123157382692916)) (node (lf 999903581619536014) (lf 56630687948871) (lf 811091) (lf 16912449643)) (node (lf 128655344124076) (lf 14027448465) (lf 141304359002337) (lf 128655344124076)) (node (lf 32988906012708) (lf 69825498701911) (lf 3195229) (lf 32988906012708))) (node (node (lf 1220629) (lf 1581247) (lf 1925227) (lf 136352327729216)) (node (lf 811043) (lf 647235) (lf 140754200232120) (lf 811043)) (node (lf 15906349229) (lf 14564352197) (lf 3252619) (lf 15906349229)) (node (lf 12819161239) (lf 17114587355) (lf 3342703) (lf 12819161239))) (node (node (lf 14429642887) (lf 292768064666468384) (lf 15906676909) (lf 16912449603)) (node (lf 1026919682631049348) (lf 7315497029) (lf 68727732019293) (lf 1026919682631049348)) (node (lf 8781505959783715618958) (lf 119311441649815) (lf 3326247) (lf 8781505959783715618958)) (node (lf 4094124083) (lf 1013431976446263456) (lf 16912613500) (lf 4094124083))))) (node (node (node (node (lf 1597573) (lf 12685107379) (lf 6913040483) (lf 548899)) (node (lf 270359) (lf 106115557171377) (lf 1957999) (lf 125358687682646)) (node (lf 11342766215) (lf 15906480325) (lf 68727664902204) (lf 11342766215)) (node (lf 11879702697) (lf 999917878962077846) (lf 3309867) (lf 11879702697))) (node (node (lf 9731940485) (lf 11658630518499585720364) (lf 1044961022799544484) (lf 15302197348)) (node (lf 103364831641740) (lf 1613893) (lf 17248919761) (lf 15772450916)) (node (lf 368675) (lf 14966972615) (lf 69827176415294) (lf 368675)) (node (lf 3959857203) (lf 1126021967331868826) (lf 3342663) (lf 3959857203))) (node (node (lf 936845489248256140) (lf 16980091053) (lf 1071983720075411622) (lf 136351522422836)) (node (lf 1581217) (lf 127008023044231) (lf 2056403) (lf 139654620758136)) (node (lf 7315267629) (lf 1008921229322190992) (lf 17249050873) (lf 7315267629)) (node (lf 103916265447589) (lf 12913288357382577635406) (lf 3211615) (lf 103916265447589))) (node (node (lf 12147925125) (lf 1564859) (lf 1941739) (lf 15033172035)) (node (lf 99517413531813) (lf 1794253) (lf 8389615675) (lf 99517413531813)) (node (lf 7449485359) (lf 14094467220) (lf 3277079) (lf 7449485359)) (node (lf 104465551376534) (lf 9371954918371161194702) (lf 1376400) (lf 104465551376534)))) (node (node (node (lf 106662426886276) (lf 16845889723) (lf 59930162520101) (lf 15301640227)) (node (lf 1269907) (lf 9445602264933595480224) (lf 13503584176538449985582) (lf 136353804124246)) (node (lf 15503581351) (lf 5436465223) (lf 141304224768189) (lf 15503581351)) (node (lf 106114751766697) (lf 16711950553) (lf 3227955) (lf 106114751766697))) (node (node (lf 11610988677) (lf 12953559227) (lf 60480052543558) (lf 16644374648)) (node (lf 14966595735) (lf 13758931077) (lf 1071986469257216176) (lf 15435915366)) (node (lf 10994736881380318609442) (lf 8781650092566125265038) (lf 1153061709118554334) (lf 10994736881380318609442)) (node (lf 12550840499) (lf 1567320846489067610) (lf 3260747) (lf 12550840499))) (node (node (lf 1204243) (lf 69823350956079) (lf 16712016103) (lf 13087801408)) (node (lf 15101075617) (lf 5436399685) (lf 1728691) (lf 15101075617)) (node (lf 11879686309) (lf 12470404365078690807826) (lf 141304224555201) (lf 11879686309)) (node (lf 828761849185206420) (lf 140202833862871) (lf 3244397) (lf 828761849185206420))) (node (node (lf 1237015) (lf 17114325167) (lf 1941613) (lf 15435874371)) (node (lf 125906229469349) (lf 1925327) (lf 16980599003) (lf 125906229469349)) (node (lf 11879702695) (lf 52232641470487) (lf 3227941) (lf 11879702695)) (node (lf 12953526441) (lf 53332622934096) (lf 1597584) (lf 12953526441)))) (node (node (node (lf 13221666949) (lf 1548349) (lf 55531914428452) (lf 16912449571)) (node (lf 10805797013) (lf 565315) (lf 17114718415) (lf 126458870415456)) (node (lf 128104447402149) (lf 7449731143) (lf 139105000063164) (lf 128104447402149)) (node (lf 12953460909) (lf 6241869907) (lf 3309885) (lf 12953460909))) (node (node (lf 11745239183) (lf 106115557138605) (lf 131407277777095) (lf 12080144436)) (node (lf 999887088542466190) (lf 5839118407) (lf 1007715) (lf 139653412798566)) (node (lf 1532079) (lf 1513262256791076940) (lf 1148555359906676926) (lf 1532079)) (node (lf 12550824083) (lf 53332690034775) (lf 3227987) (lf 12550824083))) (node (node (lf 10134659219) (lf 12953575611) (lf 15638241449) (lf 126456722931776)) (node (lf 303139) (lf 5369282628) (lf 141303956054201) (lf 303139)) (node (lf 11611185293) (lf 14698602707) (lf 9482770506747171569856) (lf 11611185293)) (node (lf 12819308711) (lf 17114603743) (lf 3244399) (lf 12819308711))) (node (node (lf 14429642899) (lf 35738356260897) (lf 13429788191944845393964) (lf 1597547)) (node (lf 125906229436549) (lf 6241787981) (lf 16846119099) (lf 125906229436549)) (node (lf 16040452263) (lf 51682885550102) (lf 3227943) (lf 16040452263)) (node (lf 1116998273120764072) (lf 53332488618016) (lf 15436218470) (lf 1116998273120764072)))) (node (node (node (lf 11208417415) (lf 35738221977645) (lf 128108474179749) (lf 1376323)) (node (lf 87971266199692) (lf 1614019) (lf 9372022478413690945710) (lf 138553498501216)) (node (lf 1044936279962468516) (lf 4058707078566841466894) (lf 69827243663423) (lf 1044936279962468516)) (node (lf 11879653521) (lf 4501428942933745877018) (lf 3309887) (lf 11879653521))) (node (node (lf 13892968591) (lf 139101174472877) (lf 1071984270166999238) (lf 125356405981236)) (node (lf 999903581216882830) (lf 12027736550504854511682) (lf 811059) (lf 16913358972)) (node (lf 1417261) (lf 15101206733) (lf 141304359002305) (lf 1417261)) (node (lf 32988906012692) (lf 69825498701903) (lf 3244381) (lf 32988906012692))) (node (node (lf 3556941843) (lf 17114341567) (lf 893035) (lf 138551351017536)) (node (lf 1351717) (lf 745551) (lf 136904768684216) (lf 1351717)) (node (lf 15906218125) (lf 14564237461) (lf 3260675) (lf 15906218125)) (node (lf 104465954128038) (lf 140202699579599) (lf 3252619) (lf 104465954128038))) (node (node (lf 1761431) (lf 35738289045536) (lf 16980484301) (lf 16913031292)) (node (lf 1368103) (lf 7315628109) (lf 68727732019261) (lf 1368103)) (node (lf 1450033) (lf 122609976533143) (lf 3162411) (lf 1450033)) (node (lf 8254890043) (lf 1153045214564909216) (lf 17046831230) (lf 8254890043))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdc2365c2bb06e1 0x782366c2bd0776 0x138c29346cf835a 0x5540ab809c8da3) (w 0x964131813c8da7 0x98e25c852684b3 0xdda019c3090065 0xeac1f946d58576)) (q (w 0x1b6626684408daf 0xd8c23c80170565 0xd4c277851106c2 0xf541e682f28db7) (w 0x1b7e26083728dbb 0xd8c00b8063001d 0x131c1b146e186c2 0x13b428846e38a22))) (q (q (w 0x15e62ec85788dcb 0x1b9e34f80cf0cbd 0x95e12b82610279 0x1ba6276853f0a29) (w 0x1bae34e80cf0cb9 0x18c431384790dc9 0x178c2d546ed8c66 0x1bc613881e48ddf)) (q (w 0x108a379c27103c1 0x12e429146f588f2 0x4f237cc3710def 0x1bee07380ef0d4e) (w 0x4f237ec0e70279 0x148c12946ff831e 0x1462380c4bb034e 0x17242d8470388f2)))) (q (q (q (w 0x1c1609782e10b0e 0x1c1e23484990279 0x1be2384c10703c5 0x74a18cc319063a) (w 0x92c0f041d381ce 0x4bc2b28588863b 0x1be61a883628b13 0x4f2385c2450a29)) (q (w 0x53c09e470d89e2 0x19ee33d800e8e1f 0x1112388c47f0a31 0x9140e647138212) (w 0x79238bc06b0e2b 0x9a409e47198206 0x6742a6829284d3 0x1c7627485268e37))) (q (q (w 0x127a2c3c587025d 0x64c25a449f8652 0x98c1b9471f8902 0x1c560d687148e43) (w 0xf9a391c4e30a11 0x13dc26843a38746 0x1c9602e81c287cf 0x6fa393c4bb0a11)) (q (w 0xef41b847298982 0xb8437785d48e57 0x1cbe127872d891a 0xa8416583510dc1) (w 0xa9c16b46e18046 0x1cce2a084d88e63 0x156a39ac4ed0a5d 0x1cde00285830bbe))))) (q (q (q (q (w 0x141a39cc0c50179 0x132429b473b88de 0x1bf637e81ce8e7b 0xe9a39fc4b70829) (w 0x91c09e43a78126 0x15942b14235846a 0x15960d8805a8ac7 0x73413381550279)) (q (w 0x1d060d686cf039e 0x13423a1c061001d 0x1d1e27b87458366 0x1c523a4c1b30279) (w 0xad4395471580ce 0x1d3606183f28e97 0x11ec211474f8c6a 0xc8424182f28ea3))) (q (q (w 0x1d4e15084b3095a 0x1d5625981530955 0x1d5e29a837909b1 0xa8429a83270595) (w 0x1d640eb84da8eb3 0x10f421c802306d6 0x1d5e0eb87568eb3 0x5bc3adc4f50279)) (q (w 0xc9c25987550a5e 0x1d5c34682cb0642 0x8c150875909b6 0xa023abc43d0872) (w 0x31405c47598442 0xa4411e82568ebb 0x1d86063875f8526 0x4f412b822f0519)))) (q (q (q (w 0x1d9627185048ec7 0x156e2ae855b0009 0x2e21d2c3a500b5 0x16242ee455d8122) (w 0x1da6037808a8ecf 0x1dae087874903c1 0x13420e5c1ad0395 0x4f43b581b3041e)) (q (w 0x92c292476d821e 0x28e04880a28edf 0x198239bc737025d 0x160c09747718aa6) (w 0x1dce25b84128b07 0x4f22d6c5ad05c1 0x8cc09e422d845a 0x82c37e42338486))) (q (q (w 0x1b2237ec46d0992 0x1d123bac5410a8e 0x1d540b7813d09e2 0xf741d347458966) (w 0x5540e6477789e6 0x72e0f681ca8ef3 0xa223bdc4850849 0x8cc0e6477d84ba)) (q (w 0x73400a87428eff 0x6b40f682330396 0x85c1444743821e 0x1e0e03783768f03) (w 0xed43c2c2710a6d 0x1d6e236875a8f0f 0xbca3c4c3dd0a6d 0x13b4298478b8126)))))) (q (q (q (q (q (w 0x1e3e0f886508f1b 0x14523c8c2a10595 0x9343b34793846a 0x148c293816d091a) (w 0x1d1426387928ecf 0xb2c17787458642 0x10ec011836b0542 0x1e4e21e8439021e)) (q (w 0xe343c8868d0e89 0x10f4011810f0f26 0x10ee21c84d90876 0x10ea3a2c0c5014d) (w 0xac4213443b8a8e 0xb2c17787428f27 0xa840f684df071a 0xfca3a1c4390046))) (q (q (w 0x88439d4795877a 0x1e6601187908f2f 0x6fa3cdc02b0091 0xe3437047278e4e) (w 0x66402446e18f32 0x1872017c02f0f33 0x1e7e2a9879d8212 0xda2370c2c10dc1)) (q (w 0x42431847a18562 0x1741b3443b8876 0x5fc39d84ae8f47 0x138c06182210502) (w 0x10e421e83210c66 0x18ca21dc5410876 0x13423d2c623077a 0x1caa3d3c355036a)))) (q (q (q (w 0x23c02d47a98696 0xd540da87ab80c6 0x1d0c21d861a8f5b 0x9ac29b443b8f3e) (w 0x10ee084843a8e87 0x12cc3aa87390345 0x43c0f881d703b6 0xcac21d84db03e6)) (q (w 0x10f421c83270642 0xa8437082ca8347 0x2820d1c0230346 0xd441c141d78126) (w 0x84c10884d08597 0xb8437785c68423 0x8241244213878e 0xf1e27a87428413))) (q (q (w 0x8b2020c1750081 0x7b426d422d846e 0x10ee1c784d8846f 0x68c21c87570d42) (w 0x2e4195878a8873 0x1b8615086dd017a 0x10e40d185510d41 0x137a21cc4390a82)) (q (w 0x12f421746ef871a 0x115426d473986ea 0x1d5e01b804a8e87 0x1e2e22584090885) (w 0x1e7e1ab83c90701 0x8be117823d0279 0x1ebe010802303c5 0x1ec6244848b0e09))))) (q (q (q (q (w 0x11023d9c4bd0865 0x62c3b147b58812 0x10d23afc75f032e 0x62c1164763890e) (w 0x18e432286dc8f6f 0xa4c0cb82568dbb 0x112c26f47b9851a 0x1ef601b817c8f77)) (q (w 0x8523dfc10f03bd 0xe2c16547c18122 0x1f0e04880a08597 0x1c3a3e2c2bb06e9) (w 0x1314298417182e2 0x1f1e248852e8e1f 0x110a2b1c5630009 0x8b23e4c4090892))) (q (q (w 0x8b6149829104b6 0x9a23e5c0370179 0x5cc0f1426984de 0x10c20b9c1ad0d9e) (w 0x1de40e747cd880e 0x1f3e2a5865e8ef3 0x9b40f281750179 0x1f4e1a2804c8fa3)) (q (w 0xaec3eac4070865 0x1d060b987408faf 0x14c23ecc25f0d9d 0x6c02147db8eb6) (w 0x8fc118813c8fbb 0x1f8627185248fbf 0x14d429984990eb5 0x8b43db87b88fc7)))) (q (q (q (w 0x4f41358532845b 0x55c07d47b78eb6 0x4c01940fb8022 0x6e00d80408067) (w 0xb22020c46d09f1 0xa8416642c98542 0x102e152840a859b 0x127a159c29f0565)) (q (w 0x7a43ec449f88d2 0x11de22f847689f3 0x40223ac45f08e9 0x36c0d5410181b2) (w 0xd3e14d834e8357 0xafa155c2970555 0x35c07142bf8532 0x123e230848e81c7))) (q (q (w 0x392246c4610919 0x4d43a940e581ae 0x1b8606486e0826b 0xc6236dc2f10db5) (w 0x11843d843198786 0x15862b080048ea7 0x122acc5590009 0x15fc09740058abe)) (q (w 0x15fe2c0812e8abf 0x6aa097c585025d 0x16440d545818b1e 0x16162d482e08357) (w 0xb822c7c5ab05c1 0x16c417045918b5e 0xb862d982e08b53 0xd3a2d5c5b7069d))))))) (q (q (q (q (q (q (w 0x17842cc434f8b72 0x157e2f0855e8b33 0x15b22c2c5e10b09 0x178c2de456d8bc6) (w 0x16c62f185cc8b5f 0x15fa2acc5e30ab1 0x178c2c7457f8bc6 0x15be2ef856e8b1f)) (q (w 0x16922bbc5df0aed 0x177c2c045a58bbe 0x16ae2ef85aa8b03 0x4ba002c5d90009) (w 0x17642c8412f8bb2 0x16ce2e485b48b23 0x15822dac5c90b85 0x17242d445618b92))) (q (q (w 0x16862d185a08b53 0x15f22b9c5a30ae5 0x168c2c6457d8b46 0xbae175800e8b1b) (w 0x3a151c2a3001d 0x1824007429f853e 0x16de33b800e8b47 0x3a14ac295001d)) (q (w 0xa9400742a18542 0xb96172800e854b 0x3a178c2f1001d 0x19b400745b98c42) (w 0x170e327800e8b7b 0x3a2e4c67f001d 0x199400745cd8d06 0x177e338800e8bb3)))) (q (q (q (w 0x3a2f0c669001d 0x17bc00745e38c72 0x3600682f2801f 0xbca003c00705e5) (w 0x1dac0f2400b8016 0x17be17386da85e7 0x18260d481a70e6d 0x1c005800d0cf5)) (q (w 0x42422146218d76 0x193e13481e08c73 0x117c0a382fd0e09 0x1902332c415082e) (w 0xd342ad46698576 0x3b40e7466d86e6 0x19de08484408ce3 0x96c148467f8922))) (q (q (w 0x1a0e153836684b7 0x1c3207dc0fb014d 0x54e28c851502a6 0x4f235dc4ed0a65) (w 0x1c720cac1950312 0x147c26146db8772 0x6be0d787c08a3f 0xe9a386c52107e9)) (q (w 0x1c7627783db06ae 0x1cde1ac807700b5 0x6c6030808f0362 0x1603980050acd) (w 0x1ce115812f0b29 0xd8a115c0c50bd5 0xf6c310456780d6 0x342e1476b87c2))))) (q (q (q (q (w 0x17323d8c0070016 0x1f6636180070016 0x10a3f2c265051d 0x1fa601a87e78056) (w 0x35c06e84150c1d 0x1fb604085cc8fd7 0x117c23285070d79 0x89e2c982268fdf)) (q (w 0xaca3f8c05d06c5 0xd9c18487f38026 0x14123fac06b014e 0x139c28447f788ca) (w 0x5940b385248ff3 0x1ff60d681d08ff7 0x14ec3ffc2710d75 0x151406387e49003))) (q (q (w 0x16142e584769007 0x15143f2480588be 0x6b40f481cc8fcb 0x1ef613687bc900f) (w 0x1aea404c53b0e69 0x16042c1480b8a76 0x1722406c2010b03 0xe22407c08100f2)) (q (w 0x204e1a8881180fe 0x117c3fb4815856a 0x205e0a1850c8fef 0x1f9240cc21b0ff1) (w 0x103c26147e58196 0x20761f186609037 0x207e0b381630f99 0x10ba410c4070829)))) (q (q (q (w 0x104a411c3150636 0x9bc3c64825880e 0x79a413c49904df 0x132428a482980fe) (w 0x1184291482b83a2 0x13ac293482d88ca 0x1534330482f849a 0x151436448318a76)) (q (w 0x104a419c8310cbe 0x16fc1d8483585fe 0x20de1a883668b7f 0xc4c2914839854e) (w 0x141a41dc3bf07ea 0x9ea41ec4730286 0x13f440d483f849a 0x1dce3b9850689fb))) (q (q (w 0x20f240dc019053d 0x1fd239fc4730e7e 0x2c2de483d818a 0x205a420c007001a) (w 0x124429b4817828e 0x211629d85149087 0x31c053484789da 0x212e03583669093)) (q (w 0x3ec3fe484d86a2 0x213e125852681f7 0x14ca3d8c65b0f61 0x138429b48518a8a) (w 0x21562eb848c90a7 0x149242bc1a10bfd 0x125c39a485989d6 0xe419e80488e6b)))))) (q (q (q (q (q (w 0x1dbe243876e90b7 0x217603780ff03cd 0x31c3f18197051d 0x11d242fc54504ca) (w 0x1232430c5a90ba2 0x86c41f48638bba 0x12540878440907f 0x1c00585d890cb)) (q (w 0xf94433c68d001a 0x201e035880690d3 0x94a435c06b01f5 0x131429b459d8b3a) (w 0x16142dd83b090db 0x21c6417870490df 0x1f6a439c4f10a2d 0x15140cb818b04b2))) (q (q (w 0x21d620384168fb7 0x1412403c239100d 0x32c147487785f2 0x121c29148798342) (w 0x10fc0bb813c90f7 0x120426284f10886 0x12243ec5190a2a 0x1254222487f804e)) (q (w 0x13762a084dc9103 0xaca441c00b1035 0x13142204885800e 0x113c2a084910a5e) (w 0x14bc262843e910f 0x113c44384910346 0x9cc3f148878a82 0xefc1dc85a89113)))) (q (q (q (w 0xefc1dc85ac9117 0x223e19983f4911b 0x1f66361800d0fb1 0x14da448c07f0de5) (w 0x62c09e48938652 0x14bc3614197832e 0xe22297c46908da 0x1941504895856a)) (q (w 0x102e235840a912f 0x148a44cc3590545 0x6b4448489b89c6 0x227e23f86e4913b) (w 0x22860c680370091 0x1dfa3dfc26d0f7d 0xd4021477f80d6 0x20f61a8883c9147))) (q (q (w 0x229616b831507e9 0x214a453c1eb0c4d 0x8cc28482690932 0x2292429c2170486) (w 0x5940c048a58666 0x11cc281828104f6 0x37c10b87fc9153 0x1634454841b0ee6)) (q (w 0x213415388a505c2 0x18ac1d583a900d6 0x179a3b9c61d0c3e 0xed43168853107a) (w 0x155c0f5877307e6 0x9fa3b9c8a707d2 0x11c4209483d903e 0xaca453c2a910a7))))) (q (q (q (q (w 0x37c08e48a9860e 0xafe15f82d69157 0xfd2456c4f3074d 0xc3c21748239046) (w 0x170a411c8230626 0x12c0268035004e 0x1ec41ab88ac915f 0x67c4578343067a)) (q (w 0x187440e85eb0362 0x146c3b980c10186 0x123a3b9c3e90aae 0xa5c16b481d8baa) (w 0x1dcc44e48ad8532 0x38a3b9c3e90aae 0x114433f489d8296 0x10fc21c84408cff))) (q (q (w 0x88428344398a36 0x10dc19482cc9163 0xc9c1bf8790886f 0x83c020437f8042) (w 0x11e4288452d8a5a 0x1e4245ac4ef1167 0x12443ed48b78642 0x142e238850a8fb7)) (q (w 0x146245cc46f0825 0x10f408948bb8902 0x1e3245ec02302ee 0xdc05a48bf8a7e) (w 0xe0c19382cc9183 0x153430e48c3870a 0x231e015804c918b 0x3fc3d9c7b30d95)))) (q (q (q (w 0x1b54125806f03ca 0x1092464c2bb0da2 0x136a465c47d01ea 0x68c22048cd889e) (w 0x102421241a3887e 0x112c2048422919f 0x1d403d85b891a3 0x23561a8838491a7)) (q (w 0x1d0a46bc1110f15 0x90437448d98a8e 0x112c20481a291b7 0x237e22584da91bb) (w 0xb8433680710ac5 0xc6418f48e18b5a 0xc7e1c586f88633 0x23520b7c16f0225))) (q (q (w 0x2cc04f48e38102 0xedc1f940af815e 0xa02472c3a90167 0x17b240bc223102e) (w 0x8340b848e7868a 0x1342106c293051a 0x138c26148e98812 0xd8400b836291d7)) (q (w 0x4840cd85ec802f 0x23b624c85348337 0x11bc23c84130cd5 0x1002477c29d052e) (w 0x23ce2a588f1868a 0x23d614d82990e55 0x23de14d829906e9 0x23e624b83d30a69)))))))) (q (q (q (q (q (q (q (w 0x23ee00680070529 0x146247ec15901f1 0xf9429a48ff8482 0x145c33e4901892e) (w 0x11bc270821709fe 0xe0c19383849207 0x241e1c68382920b 0x199a484c5390d75)) (q (w 0x14dc34048f591ea 0x243622784d89217 0x1002487c44b09b1 0x841c1491181aa) (w 0xd441c689138702 0x245e03e8388922b 0xffa48cc33f0805 0x124421c491b8192))) (q (q (w 0x71e0e384248873 0xaca48ec3b507f5 0x12ca48fc47908fe 0xcc424385ed033e) (w 0xa5c14c82d7085e 0xf405e4921853a 0x249626389129247 0x23ea493c35506c5)) (q (w 0x14d247dc6750016 0x23aa192c323064a 0x1442475c29d0536 0xc0c1828361098e) (w 0x24a606483fc860b 0x6f2495c45309bd 0xb4026492d8442 0x1c0a498c343125f)))) (q (q (q (w 0x115c30f4933848a 0x209e29d8826926b 0x104a49bc49b0959 0x108a49cc29d052e) (w 0x47a47ec42711fa 0x11f4215493b8212 0x24fe2a58702927b 0x14424a0c1a503cd)) (q (w 0x250e27684790a76 0x78a4a2c16b091d 0x121c3c649478212 0xf4e1e987349293) (w 0xe4239ac15701f1 0x10cc337494b87d2 0xa7414c80ff0212 0x121c28e890a929b))) (q (q (w 0xa64217490b876a 0x32405e494f853a 0x110c1948791003a 0x253c337844d0882) (w 0x132426684c31216 0xa7414d81e7034a 0x15ea485c94d076a 0x122c08083370b66)) (q (w 0xa644a78433115a 0xcde16c829d05ba 0x11342d9c47d0849 0x3ac19b866f0812) (w 0x9b41338681027a 0x199c30f890b04e2 0xdc426986751296 0xa6414d837500de))))) (q (q (q (q (w 0x114408e43378cc6 0x130a485c10902fe 0x242c14081bb1206 0x105c209808701be) (w 0x187c14e82970536 0x6ee14c829b06ea 0x130c041820304f5 0x15fc10c81a7037e)) (q (w 0x5ac07081010aea 0x19bc3ea842f082e 0xdd419b866b0376 0x19cc303829b0532) (w 0x6ee331829d052e 0x138428e87850d01 0x160219bc487076a 0x181c406827b03fa))) (q (q (w 0x4020fec0030ce6 0x7f409481ab0af2 0x130c043816b0006 0xa642178433066e) (w 0xdd41b8829d0536 0x6ec331829b0532 0x7f613881e68357 0x6b40f181eb0c3d)) (q (w 0x6ee03781bb0c6e 0x19bc0dd81090c3d 0xa6c14c83750356 0x7ac0e641ab8cc6) (w 0x23ec27b87a68377 0x3ac156881b027a 0xcde33a84250846 0x11ec09e874711f5)))) (q (q (q (w 0xb1c24a833708fa 0x10243e484410582 0x42422883510cea 0x105c0cf88aa866f) (w 0x42419b866b0bda 0x187c14e829708a2 0x11dc27d8556866f 0x105c237814b0962)) (q (w 0xb6414e82971272 0x23bc2ab42d989a6 0x19ac49a8921095e 0x1774247851b05b2) (w 0x4042ba857d0b62 0x67c243816b0662 0x17b42178433115a 0xe2c30f83370cde))) (q (q (w 0x134c14e82dd0532 0x66a0d5c1ab04ea 0x187c0f7894d08ae 0x7f20cdc1ab0c9a) (w 0x10bc07f84870e7a 0xa5c20b42d98866 0x67408c4297853a 0x253414b80df03de)) (q (w 0x19340cd866b0c3e 0x88413d41198356 0x6ae13581ae8337 0xe1c1c182c71131) (w 0x9ae0c186fe835f 0xa5e17f839505c1 0x3e219bc4910889 0x108c0aa851d8032)))))) (q (q (q (q (q (w 0x144426284250af3 0x16062a384790e06 0x10bc219816b0201 0x19ae20486388b63) (w 0x21ca339c08707e9 0x1e3237fc13d046a 0x81409e473d84d2 0x81628a851102ba)) (q (w 0x1422304c609037d 0x64408e4747844a 0x113433547c981d2 0x35c06d892c8cd7) (w 0x1ec2d1480d8c06 0x226603385a290e7 0x9ea455c2bb0865 0x185411948ad8496))) (q (q (w 0x37406c88aa91df 0x23ee22b86009157 0x732338c06d0ce1 0x1e403281730dfa) (w 0x1c220b9c1eb035a 0x5cc2d186fd8102 0x22ac30584d10ce2 0x7ac22886110816)) (q (w 0x23ec26183490c02 0x6b406e80db09c6 0x45c13481de82e7 0x6b430a81cf0ef2) (w 0x1ec0f1411783d6 0x45c03285a3020e 0x5cc30c81ad03d6 0x45c30046718c02)))) (q (q (q (w 0x5cc30c867100da 0x5ce0d68716822f 0x18040f581170c2e 0x19c623787ea822f) (w 0x78c08380611131 0x47a030c1eb035a 0x45c0ee887301da 0x226208bc05703d6)) (q (w 0x15c08b81df003e 0x7e0f581ad00c2 0x186081826d03c9 0x9b40f2807510e5) (w 0x73c07688ef0206 0x7c0f581ad039a 0x45e08787b4803f 0x18020eec6f706e5))) (q (q (w 0x342d1401f803e 0x1dea37bc0070016 0x12443c6470981ea 0x1e3617e82d68e2f) (w 0x136a1a7c591069d 0xef429147b58a82 0x41444047eb89c6 0x21ce16783ee820b)) (q (w 0x220622083290f21 0x154c30a80c70ebd 0x203600f880c8ebf 0x1d7e406875f0c09) (w 0x484106828503c9 0x1e440508021023e 0x11041c8832901aa 0x424204866b06c6))))) (q (q (q (q (w 0x8364408638823f 0x47c3078683082d 0x114406e80d70c2a 0xdac45586010c22) (w 0x181406e84c30692 0x6f410b805d101a 0x35c06d875f0382 0x180208fc01f0c06)) (q (w 0x2034302811f03de 0xa1610b8802823f 0x97c1b983b510a1 0x35c06d81c1010a) (w 0x12e4270801f0c06 0x203430284e30c32 0x7cc26f411f823e 0x35c06d81c08d07))) (q (q (w 0x14523afc01f0c06 0x131c1b34803842e 0x22660c2875690a3 0x130a477c3230805) (w 0x37406d834b09d2 0xec617b83b091f7 0x200a3a6c3bd0e99 0x180c0de84e10a96)) (q (w 0x200e06d80d7003e 0x184430082c50cd5 0xacc2d188ab0016 0xd241b380130612) (w 0x37430a88030986 0x284049808f014e 0x17408f86170192 0x36c06b81bd042e)))) (q (q (q (w 0x183400f86030ebe 0xd9a401c74d0b47 0x1c4405384c70fe6 0x17410b85150e06) (w 0x36c06781c1037a 0x153c00f860301ae 0x98a3f9c11f0c2e 0x164c1b9859904a2)) (q (w 0x6f41f982290106 0x1fcc30683bd0ebe 0x35c06d88030c0a 0x47c096812b024e) (w 0x1c823f9c01f0c06 0xec41fa808304a2 0x164c2cb85990b6a 0x4b409581270452))) (q (q (w 0x1caa093c3bd023e 0x4ae41d830f0972 0xec417b85bb0b0a 0x6f409380c307ea) (w 0x36c1de875f11f6 0x47c309860701ae 0x168c3f9801f0c06 0x4b60d987c0824f)) (q (w 0x2112187c33107e9 0x186427681bd042e 0x185c06b80db024e 0x47e00f8603023e) (w 0x10e2093c0c30501 0x203430b4439889e 0x36c3f881c08b27 0xd4400f860301ae))))))) (q (q (q (q (q (q (w 0x165e08f860b071a 0x19c22d1c6150ded 0x6f410b85190e06 0x7c30180d701b6) (w 0x90438845b58c2e 0x16d640685b48c2b 0x18140ce81ef0525 0x181430080c70b6a)) (q (w 0x35c0de82170b6a 0x16d606d801f0c06 0xab42d182c10cd5 0x11e428b883709de) (w 0x482338c11f0c16 0x165c2ab81ef0212 0x47c305838b0b6a 0xee42d5888c8def))) (q (q (w 0x47c30986070002 0x67422886f68e23 0x47c305838b0aae 0x1bde2cb85b50c02) (w 0x105c388850310e5 0x37406b88a71042 0xcc404483f68e23 0x138c282846f095e)) (q (w 0xeac1d4834e8e43 0x1c4430784570e42 0x10cc2188317090e 0x67426186f70c22) (w 0x36430b855709c6 0x184c30380dd0002 0x35c06d81c1037a 0x16d4300838b0c1a)))) (q (q (q (w 0x47c305801f0c06 0x12ba000c5970c32 0x13bc24385a3067a 0x67c30885170862) (w 0x115c3388479055a 0xa9c20b860f0bca 0x37406c8001106e 0x70402e81bd042e)) (q (w 0x180c30080d701b6 0x608f860b003e 0x151429d85930c09 0xd441b185b50002) (w 0x1d7c02e811f0c16 0x7e1a889068003 0x185206bc53b0e2d 0x6843f240d98a9a))) (q (q (w 0x37622f829681b7 0x8b2082c4510209 0x50439f411f83d2 0x8b606288ae83d3) (w 0x220a14bc4550b01 0x644544581801a 0x20ac28c84c706ce 0x164e03582450e16)) (q (w 0x136a2cbc54311e1 0x1c41ba45a383e6 0x179615d85b5869a 0x10ba300c45b0b45) (w 0x181620386038576 0x181e276853f0a65 0xdca305c6a71081 0x171c1e2460d80e2))))) (q (q (q (q (w 0xf1634086c10b1e 0x225a2e3c73106d1 0xef436a460f80da 0x126c16480248c23) (w 0x14ac26842c982f6 0x14ae47783fe8937 0x10021e7c3cf0711 0x7bc0f24613867e)) (q (w 0xe2c1b0461584ba 0x6ee0d681ba8c2f 0x148a30cc2230a11 0x1c12338c4e90782) (w 0x1bde00083c10786 0x1c2e1a0833b000d 0xd9a388c53d0ffd 0xbdc1f947178996))) (q (q (w 0x43b3472187ea 0x1cfe00087528e63 0x1562332c0010cc9 0x42b145598002) (w 0x156e000855a8ac7 0x161a2b0c0010ac1 0x42c445878002 0x160e00085828b13)) (q (w 0x15fa2afc0010abd 0x4097457f8002 0x19b6000866c825f 0x21c2002c0010009) (w 0x438247538002 0x1ce00080728e0b 0x18223afc00111c1 0xccc38240018002)))) (q (q (q (w 0x1d9e03185b88c13 0x180222cc4590d05 0x16442e047e58a8e 0x15842c345918762) (w 0x1fce2ad85d68b83 0x1b2c3958317091a 0x5640a784ae9007 0x160c2bb8100901b)) (q (w 0x1c00585e09057 0xb82420c69b001a 0x2b405348458ac6 0x11c438240ad814a) (w 0x142428684e709ca 0x21ce264851090e3 0x57e0af815d014d 0x16162c285bb0759))) (q (q (w 0x220e1e182b706e1 0x6f22cec12f0b39 0xedc2d6489781c2 0x40c3a448a98776) (w 0x7cc0f281e10e93 0x7943a4864e9157 0x1d2613485368c9f 0x245a036c06d06cd)) (q (w 0x97429848af858e 0x23862a2846d08d2 0x11ac236835109a1 0x18b2478c1ad11df) (w 0x11ac23484410212 0x218e2c4886291f7 0x240e0f382b50f05 0x145c35f4907888e)))))) (q (q (q (q (q (w 0x109428e84229217 0x11b41a484d08a3b 0x11b43c3492188d6 0x1bec212478788d2) (w 0x119c09d81390d4e 0x11a433b413988d6 0x30c13f413b88d6 0x1bee110890a8cef)) (q (w 0x5a30bc3510c2d 0x114409d490b86a2 0x17e249ac62d0277 0x11b437d4939833e) (w 0x146237dc21708ce 0x6b40ef494b8a96 0x5240a68414929b 0x254613186ca929f))) (q (q (w 0x254e0f281ad03ed 0x1eca49cc9390c59 0x15bc2c147b38576 0x8c166495581c6) (w 0x256606f81bc92af 0x12b24adc4e30a0d 0x257649c846708d2 0x15044ae495f8aa6)) (q (w 0x258606f812292bb 0x16c44b1c5610af5 0x12bc1de830e92cb 0x1bbc34d868d0186) (w 0x24e42338469071e 0x137c361895f0cb6 0xea439f44df92ba 0x137c0f9862c92bb)))) (q (q (q (w 0x137c22d862c89bf 0x1b2c25e860289bf 0x171e03585c692bf 0xa424b3c01d0599) (w 0x7bc4b4c0d104ba 0x11a425882ef068e 0x18b4174893908ce 0x5407c496b8cb6)) (q (w 0x25be10b81be92db 0x25ac4b8c3450bf1 0x24e423384690962 0x16b41d483ee92d7) (w 0x25ce33a845d111a 0x105a464c3bd1191 0x3fc3e6496192c2 0x69c0ef873f12eb))) (q (q (w 0x258420881bd034a 0x24e433a840708e6 0x10940d2895892c3 0xeac4b086a711de) (w 0x85c39185070752 0x23c432280d10512 0x119c0f788c90d1a 0x974271893908d6)) (q (w 0xd1c31688fb0d62 0x24e425782e905de 0x2384361846708d2 0x155434d854d0d7e) (w 0x1e040df42e98cb6 0x17e402f81a901a2 0x19d415c89730ab6 0x1ac420388a71272))))) (q (q (q (q (w 0x15dc4b942ef8d86 0xbbc21784890b62 0x9743588407114e 0x17c2d542ef8d86) (w 0x1cfc10081bf0986 0x11cc36885230b5a 0x1c8c28383eb0752 0x17e40688289042e)) (q (w 0x7bc46482ef0666 0x24e433a845d04ba 0x1ac420388a709c6 0x23c434642ef8d86) (w 0x104a2fcc8c90b57 0x17e2209c417113a 0x1a9c177864503ea 0x1afc22884570d62))) (q (q (w 0x1a6c47086c30a9a 0x17c42242ef8aaa 0x1e060d381bc8bf3 0x196c17482ef0c59) (w 0xefc244852285d3 0xba6174896a85df 0x88413d824b0a6d 0x1a3232dc46908da)) (q (w 0x13ec26f82750ee6 0xaec1c885c68ee7 0x4e4206877306d6 0xfd41da865b0c8a) (w 0xfa413a84fb0aae 0xcc431684df0186 0x24e42338469095e 0x162c0c045c785d2)))) (q (q (q (w 0x21c41d4858f0cb7 0x101c0f488a71046 0x19d422e84570d4e 0x884140827b02ca) (w 0x7a631682e90186 0x1b2a3b9c8f10c89 0x1a340d687871242 0x171c0f486450ee6)) (q (w 0x9d427d83e90aae 0x1ac20f4c4df05d2 0x12ba0f4c1e9126a 0x24e4233846912e2) (w 0x1fec2bf865a89bf 0x117441f82810b8f 0x138c110850708e6 0xf441c583fc8f0f))) (q (q (w 0x122c044800090e3 0x304438868d0c0a 0x11cc33a845d0f0e 0x1a6c11084e30a0e) (w 0xaec2f28964913b 0x19d43b9868d114f 0xf041b84773880e 0x1dca464c2bb0696)) (q (w 0x115c35886a7113a 0x1b0c26f84a908a2 0x172a254c69b0a86 0x6a400244df8abe) (w 0x22762c287228ee7 0xba40f484a90c59 0x12a6125819a83d3 0xd540da80750f55))))))))) (q (q (q (q (q (q (q (q (w 0x30c4b8869a8f57 0x24e44b884b091c3 0x1912478c46708d2 0xfd43c383bd0b56) (w 0x1a6c1fa83b50a5e 0x18b422b86a711e2 0x12b4258833111c2 0x24e4233846903d2)) (q (w 0x22542d841e985d2 0x145a297c57700de 0x22c02f8645048a 0x22342ad83510a5e) (w 0x19d4233845d08da 0xef434683b5080e 0xaa441a83f68a5f 0x23bc34645ab866a))) (q (q (w 0x130c365868d834a 0xe5e1f98399072e 0x16a42bd82d30b61 0x16ac29783f5072e) (w 0x19d422e84071046 0x6f21cbc0c30d7e 0xfd437d83bd0d1a 0x1094198864501be)) (q (w 0x1a9c22b84af0272 0x24e4235846708d2 0x6042ac858a8273 0xe5c09d86b08733) (w 0x30c29d86c30272 0x144435f854b0d36 0xba40f486bf0c5a 0x216209cc46708da)))) (q (q (q (w 0xe54282413b849a 0x1c42b141e989ca 0x139c10e850685d3 0x11760f586ce872f) (w 0x66a233c0210f21 0x7bc148419b8186 0x11ae15482d688d3 0x11b6127824d0b0d)) (q (w 0x23fa234c25d08d1 0x1a43d0452f8a9e 0x18b607f84348af7 0x10c2322c1410379) (w 0x5b421844b7896e 0xf5c388467582d2 0x1a6e18b889a8d1b 0x14d22cbc3d70b2d))) (q (q (w 0x12441eb82710a86 0x1ac613880d68d4f 0x181a35fc4730a0d 0x139c283460784ca) (w 0x1b3e3ff86608d87 0x117c23288b10cb1 0x8a409785948df7 0x8a6120828e825f)) (q (w 0x165642f823d0fc5 0x1c4610f80e10385 0x1afa3c3c5a104a1 0x127413746bf8446) (w 0x1e86088844284df 0x1f8e270884f03c1 0x20d609c825703c1 0x216623284630985))))) (q (q (q (q (w 0xc5c42fc4e905c1 0x9244ac5290a4e 0x7ec2934025806a 0x4e439e44eb89d6) (w 0x1e0610e87808e7b 0x23862a5854d0ca5 0x1a8239ac0110e69 0x108a477c53b0a96)) (q (w 0x200432548f1898a 0x1024224842291f7 0x96609c82589243 0x95a09ec1390279) (w 0x4e417942578272 0x1db609c876c85e7 0x1d823a0c1390e81 0x4e411a47618272))) (q (q (w 0x8ce09c8232846b 0x1b82117c139045d 0x4e43dc46e18272 0x47e09c811e8f73) (w 0x9a20b8c13902e1 0x4e43ef42698272 0x1ede09c87b68fbf 0x54a003c139000d)) (q (w 0x4e40ca41538272 0x2e09c800a832b 0x21f2006c1390019 0x4e4442487d8272) (w 0x1dfe09c877e910b 0x1f6a0cbc139032d 0x4e410247db8272 0x9ae09c826a840b)))) (q (q (q (w 0x1c2a37fc1390dfd 0x4e42c0470b8272 0x22ae09c88aa8b03 0x193a3a4c1390e91) (w 0x1c2f141398272 0x24d603d81e48c9f 0x1ef2113c55f044d 0x43c0c68939892a)) (q (w 0x23ce06688f292b3 0x177a4b0c4810a2d 0x2596003800d0016 0x11a2115c0c70455) (w 0x2c3274469833a 0x3ac2d9464f801a 0x3ac49e496b88ae 0x9ac144493d88ae))) (q (q (w 0x342dc497184ae 0x9541354973800e 0x96a12ac293051a 0x95411887df04d6) (w 0x95613988ec8463 0x4f40d980a90429 0x12ec0de41398272 0x86410f8586842b)) (q (w 0x9ae10a850884b7 0x10a139c21f0e09 0x29c0588235030a 0x10a0c2c027013e) (w 0x64c09e428d806e 0x24409e4293830e 0x8d405380a10056 0x9b4133813c92ef)))))) (q (q (q (q (q (w 0x25ee20385b092f3 0x25f60f780d50461 0xa2c0c1818f0271 0x1204372413984be) (w 0xf741f287b08307 0x25fe24c84b08517 0x225a13ec81f04f9 0x64c256481f843e)) (q (w 0x25ca44bc4510922 0x114431c49738016 0x260e4a384cd1303 0x77a4c2c1ad128d) (w 0x2444b849878212 0x262626681de92e3 0x24d24b8c9710141 0x153c4be4935820e))) (q (q (w 0x1d403d85e092fb 0x26360a082809317 0x5b4246498f8292 0x26460a581bc891b) (w 0x264e2a583390801 0x15764bc855d0279 0x9e23e7c5550f9d 0x11e447849958ff6)) (q (w 0x11a2478c8b308ae 0x1b9e1f486e70f9e 0x3923e7c5770b59 0x265e0e081bf0292) (w 0x1aba17bc2f705ad 0x118407f81090862 0x1d433d499988c6 0x2204221499b80f6)))) (q (q (q (w 0x1f94324488188a6 0x89e0a68226933b 0x95c38c499f82da 0x4f40c981209343) (w 0x79422986d902f2 0x136a4d1c1e30366 0x3ac3bd49a588a6 0x8e40e989708ef7)) (q (w 0x8e624a844083a7 0x6ae09e875b0355 0x264a4b8c3d50c41 0xf7431049a787aa) (w 0x26ae2a588b29353 0x26b629284870881 0x1eda3f4c1910fd1 0xf944d447b79112))) (q (q (w 0x265612789949113 0x22024d1c1091345 0x25e445548818212 0x1d403d85c89353) (w 0x137e26f8474935f 0x27a440c07b1101 0x7cc4d249b18126 0x26ce0748978934b)) (q (w 0x1a72373c2750dcd 0x153432e49b58a96 0x70410f80e4936f 0xcc416b49b9837e) (w 0x26f63c884469377 0x14644dfc4810279 0x270e11c813c9383 0x25e40f384cd0366))))) (q (q (q (q (w 0x7ec0a4812e938b 0x8c42768138825f 0x7cc4d1413983de 0x41411a887c8293) (w 0x21f611a8514820b 0x68a4d1c0c50085 0xcb435d49c790f6 0x1b4a4e4c4ed0a62)) (q (w 0x2a405246d3811e 0x127445f40a9814e 0x9663ef823f04b2 0x270224ec481112d) (w 0x145426284f110ca 0x43c3a58444912f 0x544256474b892a 0x6343ab48bf8902))) (q (q (w 0x111423389c48eaf 0x8d4064810f134e 0x2706096813c88cf 0x8d412384990e79) (w 0x273644487fe9397 0x12d24e7c1a90381 0x274628e8425029e 0x274e28e814f0849)) (q (w 0x149c291824d0e7d 0x275e45c84ac93ab 0x131427888650279 0x91c24a846693b3) (w 0x25e405e4467846a 0x233e22488ce93b7 0x271e26284e1138d 0xfea4eec0c90805)))) (q (q (q (w 0x25e417943fb87aa 0x12144bc89c093bf 0x69c38249c18a2e 0x278e0aa842893c3) (w 0xfc01d817b1379 0x242e1c5890a82f7 0xf4a4c2c1eb1309 0x3342cb43d38a7a)) (q (w 0x165e06488708a7b 0x8c20d5c2330355 0x14ec4e5423183de 0x74e0fa81d290e3) (w 0xb220bac17502f5 0x13243f1417b892a 0xb26132859483eb 0x225209cc53f0271))) (q (q (w 0x20b4398453f8532 0x41622881048b2b 0x1fa22c9c9330b25 0x31c0e94731818a) (w 0x5de0bb817a83a7 0x14fa0bdc5450591 0x8d44e042c9905a 0x61606281848a7f)) (q (w 0x77a3f1c7af11ad 0x13c44df47e992f2 0x8d444ac5150a32 0x13c43bd813c937f) (w 0x79a29fc53f098a 0xf344b849c18992 0x25e43e5855c92e3 0x1f2e04980b88abb))))))) (q (q (q (q (q (q (w 0x10024e5c7c50d6d 0xcec20049e58192 0x3244b8840093cf 0x27a62a3890c92e3) (w 0x9a424088bf0a25 0x13b429d80d70922 0x27ae1e683fe917f 0x233a4f6c4cd03c1)) (q (w 0x9a22bcc4090af2 0x127629d80d7093a 0x121c0f3824b0a51 0x1bc2218445099a) (w 0xef43958373056a 0x27be03d85cc8a53 0x26fa4f8c4c50a29 0x25bc44b474b8e96))) (q (q (w 0x148c41d872e92df 0x25bc30d472f84c6 0x22fc319874b0982 0x25be2a3862e8e97) (w 0x152c21d474b8e96 0x189421d862e93e7 0x119e233889693eb 0x27de2f98959137d)) (q (w 0x1d2c4fa85471369 0x1d2c227862e8e97 0x26d638880008e97 0x27ce35489f30d29) (w 0x1e92493c063124d 0x1ba24fac3b50c0e 0x68411446e984b2 0x541b4422984ba)))) (q (q (q (w 0xa3c0c4815293f3 0x7d61de81f482a7 0x7d428a815d0a21 0x1bc4ef81830c66) (w 0x134c13a81f70116 0x1ea43af49fb8e96 0x18cc3d4c33305a6 0x27d439083f50dd2)) (q (w 0xdac30f862b0c3a 0x62c14746e993f6 0x9744fac241137e 0x187411485e693f7) (w 0x8a637480c30182 0x1ba64ef823512c1 0x25864ef81310992 0x1bcc31981f50dd1))) (q (q (w 0x1bc4ef813112c2 0x1d2c26981f70116 0x8a20fac2290a9a 0x7d60fa80c3118a) (w 0x6fc12b810f1281 0x8a610b823f0fbe 0x13240f184810ed9 0x21cc18e46e9898e)) (q (w 0x22ec10b815d04f6 0x7dc037861d13be 0x152c312431d89a6 0x22c3a581f5063a) (w 0x27c43748514863b 0x277c123854b0a32 0x9c03480a68dd3 0x2c438580448edb))))) (q (q (q (q (w 0x9c034809f0126 0x18942f386e911a6 0x1d2c26981f703ea 0x12a058c31d0182) (w 0xc7601c80bd0646 0x179a0fac1f50c49 0x974120854f02a6 0x2c40fa86e9819e)) (q (w 0x7d627d87748163 0x832385c8ad03cd 0x56408d420d8212 0x132414182570a26) (w 0x4240f7894703ca 0x93c13942838462 0xd2c13181bf1076 0x20bc39084c10972))) (q (q (w 0x472139c3bd0a52 0x27da289c28102fe 0x70c06f85130186 0x1da44e2474b8212) (w 0xef41fa83310e3e 0x1d2c31e864b0186 0x14a238fc49d0212 0x18d432986610e52)) (q (w 0x127444b82170e3e 0x1cc42ff471f8212 0x64c08e80e90b9a 0x1ca608489c50f5a) (w 0x20b4294829b04e5 0x1bc3944273877a 0x42406182730116 0x27043b7844084e7)))) (q (q (q (w 0x120428b84c509c2 0x6142f94729938a 0x424394898b00d2 0x14ec13988ef04e6) (w 0x8d40cf8938830b 0x37c28980c30be6 0x4240c282170386 0x12e41a5872e830b)) (q (w 0x30c1de87210a52 0x190c31b863d0c96 0x424216853b030a 0x240a0c2c0b10e3e) (w 0x92c24384450db2 0x14a425c82630a46 0x4244188273877a 0x2c438f81850ca6))) (q (q (w 0xdac2a58466830b 0x6160588451030a 0x22c03782290505 0x8a62a682310182) (w 0x192a09cc2590271 0x424114863d04e6 0x614228813912fa 0x114413940b18162)) (q (w 0x69c0df41398212 0x92c4c48446830b 0x77413182b5090e 0x178a114c37306ee) (w 0x26340e1423180c6 0xc144b94259843e 0xa0e4f584030a56 0x100e26284e11359)))))) (q (q (q (q (q (w 0x2714259807b116d 0x26fc1238187092a 0x4242288897020a 0x138443d8906820b) (w 0x138442784c50992 0x119e1b58104888f 0x131c277888506cd 0x2c006829e8967)) (q (w 0xd9a289c2b1055a 0x221400685298546 0x26fa38fc00b000e 0x1ec4de472f821e) (w 0x1efc4ef89a7099a 0x125408781310192 0x7dc1b589bf0e97 0x9ca233c4670c4a))) (q (q (w 0x4e4233476f8212 0x1bc12389de9063 0x8a622382290a2a 0x8a2427c0c304f5) (w 0xd8a114c3bd0e5e 0x7dc114487b8722 0x23da114c4671062 0xa6c1b84467810a)) (q (w 0xc5c42a48318532 0xc5e1bb81dd0cda 0x1ca242ac02103c9 0x8e4106823500f6) (w 0x11441c883630996 0x91c4e248858212 0x1ca608484510e52 0x152c312836b1109)))) (q (q (q (w 0x8a611480b100ba 0x110411a84a10a2d 0x221626384cb0472 0x784390824b0591) (w 0xdcc037808305d2 0xd8c26783490e56 0x1741b583911062 0x4e40fb83bd07d2)) (q (w 0x264a114c0b10452 0xed41c882c98192 0x12cc263844706c6 0x1cbc06c87030a2a) (w 0x174114836b0482 0x95c0a944478162 0x904053815f0066 0x8a42a684468067))) (q (q (w 0x4140fb874a82a7 0x186a0afc36b137e 0xcc42842298272 0x153c06a852f0a2a) (w 0x5b413140338482 0xc5e18b81dd06e6 0x13bc223c353074d 0x14be3f281528967)) (q (w 0x14442a7c2a71171 0x1d2e4ec84050e2e 0x26fc4f9813110ca 0x1742a3844f052e) (w 0x14bc058815309a6 0x271c087887c8a5f 0x151c22783bd04e6 0x96a0a9c1530a5e))))) (q (q (q (q (w 0x6d42e6452f8ac2 0x13b4137887c90a3 0x174019815e84df 0xce0a980b111de) (w 0x23bc019826f0d41 0x221443d403382a6 0x18cc2288109020a 0x2c402e803307d2)) (q (w 0xce0a986b106d6 0x41612e80c713e9 0x6449d415f8a9a 0x220403d85cd0e2e) (w 0x114c0f9814900ea 0x8e43a586ac8e2f 0x26fc39782970262 0xdac38b8775089e))) (q (q (w 0x2c402e803309f6 0x14e413740b182a6 0xdca019c0330162 0x25da058c3c10696) (w 0xd40224153818a 0x14e612b82f284df 0x21f238bc35306c1 0x13b444f828b04aa)) (q (w 0x11242bc425591b6 0x77a2bcc4790517 0xe8c05e472f899e 0xc7601b831d016a) (w 0x4f4151820709a1 0x102c00680070016 0x242406b890107ba 0x1454102882709da)))) (q (q (q (w 0x227c27689430306 0x13bc2894205904e 0x144a1d1c8b311e2 0x23744688493116a) (w 0x3544fd474b88f2 0x209e19f89728eeb 0x10a6214896d06cd 0xf2e31983cb0965)) (q (w 0xf2c4b983d30c65 0x1b9431943cb88fe 0x1f7c44a43cb8796 0x1b96132890087a7) (w 0x1dec14989370279 0x115c23c84c509e2 0x70c07080008527 0x1dee1e683a681c3))) (q (q (w 0xb223efc4ef06a6 0xa4c1d142c987aa 0xa5c26281c68527 0x11e445988d90e06) (w 0x153c1b441c788aa 0xfec4b942978dc6 0xe8e2f7847f094a 0xa5c1d1809b0a31)) (q (w 0xe3c26c84070506 0xa0e1c789e90c52 0x181214bc00b0545 0x182a1d1c2711292) (w 0xe8c3ff83e507ba 0x1ac431443a3913e 0xcd42c743a38746 0xd2c24485750ce6)))))))) (q (q (q (q (q (q (q (w 0x1b5436586050b62 0x18ac31987a50576 0xfee203836b0c3e 0x18a2252c8ff0cc1) (w 0xcc32b44d98066 0x18941fd81b9020a 0x21e42fa43fb8746 0x1b2c131824b0482)) (q (w 0xcc351454f877a 0x1954356854f0bdf 0x6e41d183fb0d2a 0x130440f882a87f7) (w 0x1f5c30286cb0916 0xef42a7c82f105a 0x6e426c460b8c66 0x18941fd83a30c16))) (q (q (w 0x92c0fb81e489b3 0x1b2c07f806f04c6 0x6e426987b30daa 0x1ab42f783bd04ea) (w 0x6e41fd84d90d2a 0x164c30d42638746 0x236c32b426384c6 0xfee2c986348747)) (q (w 0x129226cc4071045 0x1b52252c47904aa 0x23fc32b87b310ba 0x11e443981b90af2) (w 0x1384293824b0e06 0x17be25283bd1166 0xa9c25886691375 0x8fc2bc8429032e)))) (q (q (q (w 0x131438184790476 0xfec45984f1098e 0x138429184870bde 0x98c25283bd1166) (w 0x1bc07f89c08477 0x149c36a87b30496 0xdac37687a50c52 0x5fc258423f89c2)) (q (w 0x30c1fa82810662 0x8fa1fdc523090e 0x103427d81b90af2 0x8fe38188b31286) (w 0x12964a189330c95 0x22cc270847907f5 0x12941de8703042e 0x8ee131823b047e))) (q (q (w 0x189211fc18d0279 0x262c0f3423b8476 0x231411d42638496 0x187c40143fb87d2) (w 0x1b6c127867100e2 0x4ac2c8834b06e6 0x18ac061872107ea 0x187c31983fb0e9a)) (q (w 0x8ec29d87a509f6 0xfd211dc36b07d2 0x20b4360412b8256 0x1ac12280fa86e7) (w 0x4ae1de812a81f7 0x148a122c0270565 0x12f42d843fb891a 0x129636582bb091b))))) (q (q (q (q (w 0xec20c6c18d0639 0x12941a585750b5e 0xbbc2d6431d8d96 0x129425c834b0aee) (w 0x1aba1d8c82d0d96 0x191206bc6c101ae 0x1aba25cc1810e02 0x2072291c4610c0a)) (q (w 0x18143eb858f02d6 0xaac16b45238a46 0xaac2d288a88557 0xaae1fb82d705f6) (w 0x11ae15d846b0a45 0x146c27d883304a9 0x148e02f856284ab 0x15e633088330209))) (q (q (w 0x1984325806b03a5 0x12f41b6842e83a7 0x16961af815286db 0x15e20b9c1eb02e5) (w 0x1c8441884fb0762 0x1c841d8457984aa 0x19bc35787a88763 0xe8c35b83f50e42)) (q (w 0x180a1d1c5790066 0x1c14b4579890e 0x4f410383dd09a2 0x1aec29889c90932) (w 0x102c42787a70496 0x211c4a18183042e 0x13b4019853b113e 0xc741fa41838746)))) (q (q (q (w 0x1ea2103c4fb07e6 0x1adc39083f51062 0xcc10386af0306 0x148c174808a8307) (w 0xa5e3038658840f 0xc760c183b51001 0xdb61b689450865 0xaaa103c20705c1)) (q (w 0xeec1de82bb08d6 0x1a043608033076e 0x81c19a8183077a 0xef418e86c10d02) (w 0x23ec0c183b70776 0x81e0c183bd076a 0xef410388010d6d 0x60e0198183076a))) (q (q (w 0x24d2103c07513dd 0x5cc0c142ab92f2 0x30c12a41838476 0x90438d42558306) (w 0x77218ec0c103de 0x40c3de8487010e 0x129c37f4087833e 0x18c2e1822d0e62)) (q (w 0x21c4bb89bf00d2 0xc7433085eb033e 0x60c06180c10476 0x20cc367408784aa) (w 0xed41de84fb063a 0x60c061823b010e 0x60e390886e810f 0x13344f6811503cd)))))) (q (q (q (q (q (w 0x8ee2a5859283bb 0x3ea12ac0870c49 0x1dd430e40fb818a 0x1c7a18ec2550a96) (w 0x12cc06486131326 0x3842a7805d076a 0x187c2a582170796 0x1f5c0b5861b0c56)) (q (w 0x1fa2070c6270c0a 0x146428a84810992 0x189c3eb80ff01c2 0x9d40fb854b0c52) (w 0x38612a831d09a6 0x144a18ec9e30851 0x131c277831d0592 0x11e449f89ab098a))) (q (q (w 0x152c2c9825501c2 0x33c30e40e184aa 0xc761a987768593 0x194a1d1c07b03cd) (w 0x16c21e5c8e1020a 0x17944b184070576 0xd9a214c6670817 0x21c214446b80d2)) (q (w 0x20c2214c0870d2a 0x129e4738119123a 0x102e214854b0816 0x12962f289630949) (w 0x12941da88f30be9 0x10a4205854b094e 0x10a61a6860c8817 0x26aa155c2ab0b99)))) (q (q (q (w 0x5f2149c54b0526 0x9b4253c03b02ee 0xdac22b853f030e 0x15ec2f0898b020e) (w 0x134c1b58391124e 0x3842058293010e 0x17dc1a288988817 0x3842a580c9137e)) (q (w 0x21e20580870d2e 0x21a070c3cd12c9 0x9540b980878066 0x5cc11d808682e7) (w 0x5ce08883a2810f 0x8ee08481eb1299 0x273212ac547136d 0x18721d1c087113e))) (q (q (w 0x4160438255020a 0xec2102c2050745 0x187c3d286330186 0x814312836b0c52) (w 0x21c4b74105820a 0xa0c3134105820a 0x4142a580870c5e 0x3ee07d85fa820b)) (q (w 0xca102c95902a5 0x3ea12ac1050372 0x21c12a8647010e 0x151c2c9803281f7) (w 0x4f207dc10501f6 0x13d4432843f026a 0x1f6c29884c509e6 0x41612f85450922))))) (q (q (q (q (w 0x22c4321823b0c55 0x119422f80d70d7a 0x13e413886590d5e 0x127435e40d78d82) (w 0x35e03f80d6826b 0x1abc36084510209 0x196445881348477 0x119422f862b0476)) (q (w 0x190a09ac6af0d82 0x35e345813501ae 0x1bc209ac07f0d15 0x1b0409a862b1332) (w 0x19640f7862a826b 0x117c23288b10477 0x18aa12ac1350d7a 0x4d412a864303d6))) (q (q (w 0x95410b884684ab 0x209435242838d82 0xed41fa82cf1166 0x9ec125853b1016) (w 0x117c21782830476 0x954276846308c2 0x4d609a80d70d82 0x4d406183e3052d)) (q (w 0x4d634586c104aa 0x7f211dc38b0701 0xad407f83cf099e 0x118c230842f0862) (w 0x118421742558d32 0xd4411d428388c6 0x4d403f82548477 0x35e06b86c10d16)))) (q (q (q (w 0xb2a09ac5551221 0x1174315425580fe 0x2042db42978496 0x276426842cb80f2) (w 0x1abc20484490e12 0x6b42318461085e 0xe241da83728747 0x146c1a883a3056a)) (q (w 0x1c5416543a380fe 0x25d435742cb83d6 0x7ac165894703c6 0x11841d186a50c56) (w 0x1f82165c68b035a 0xb2c35e807f052e 0x1aba14bc68b08c2 0xad435e82830e52))) (q (q (w 0x133c32c83891162 0x117c4cc81e70c2a 0x118423285250496 0x146c1b9807f076a) (w 0xdce02e88368597 0xa5c32182cb0c55 0x1d2a14bc0d70d16 0x154434f42cb8a8e)) (q (w 0xec60cc813c8747 0x1a0a1e7c55508d1 0x1ebc3c8440b88b6 0x110c0f1849306fa) (w 0x21c328445d8882 0x22c3b981be88c7 0x8e01181e688cb 0x147224ec97d0dd1))))))) (q (q (q (q (q (q (w 0xb32259c42502ae 0xa7a27cc3210016 0x1bda28cc08100f2 0x160a29fc2230436) (w 0xb822a7c8171032 0xef43a687210752 0x166c12984e31076 0x94e06185890afe)) (q (w 0x16be15082a30701 0x1faa2f7c44b084d 0xf3a2fac1a3090e 0x64c4bc43cf819e) (w 0x193a305c1210c0f 0x18ea306c3df07b2 0x15444864615810e 0x195622a88fc8c8b))) (q (q (w 0x19661a5839506e1 0x161217bc2fb05ed 0xb3411d46a385fe 0x1a9619082cc8477) (w 0x6fa358c2b706ed 0x66a280c4bb0a02 0xf2411d46bb8496 0x1fc0fe423b85da)) (q (w 0x1b8e02f85608d9f 0x1572374c25d03cd 0xed418746ed80fe 0xd961c68364861f) (w 0x244a1b7c36f07e9 0x17c2ac47018792 0x101c33a827c8e07 0x19940a0895484fb)))) (q (q (q (w 0x9f4140827b0406 0x2552001c4070006 0x19d441e420383fe 0x13fc20a427d880e) (w 0x253c13e80730406 0x21641ce800303fe 0x22c02f80510986 0x81c4d44003880e)) (q (w 0x1ce06181d280a3 0x192c07680e700a1 0x81c0f140518d8e 0xcd41d583f683a7) (w 0x80e43a86b683ff 0x18ca1cec7450bfd 0x644fc405180a2 0x7c42a9874289ff))) (q (q (w 0x115622a87508ccb 0x74e0e989b303bd 0x1b4a384c3bb06ed 0x1b4e39885cd00c6) (w 0x1b1c31987710c01 0x1c6e03b87ec8e2b 0xd4400c801506c9 0x1bf449588c286cb)) (q (w 0x1740e081a503e6 0xd441b2871b06c6 0x74a1b2c0df071a 0x17340de8107034a) (w 0x7d436487ad0442 0x74e10380df03e6 0x272a054c2170151 0x69426081df0212))))) (q (q (q (q (w 0x22ac03780a9037a 0x3a400a81f312f2 0xd9434981d30022 0x18cc38a860101be) (w 0x1732028c6c700a2 0xe843ec40a980c6 0x107415682c309a2 0xd441b0891311c6)) (q (w 0x55c3ee86e883a7 0x20400a80f9029e 0x3e40f786fc81f3 0x173407cc5ff01a2) (w 0x54110866100c6 0x11e437f414f8c96 0x3ac2ad858302c2 0x198406182590c66))) (q (q (w 0x74c1c586a101f2 0x6a434086c10b9a 0x540a786c9034e 0x192c0e181c1034a) (w 0x1ac03180df00ba 0x12ac42b855681f3 0x53e2ff833d095e 0x21120e9c0f90df1)) (q (w 0xccc19a8393009e 0xb1c16b85810b9a 0x1b041c482b50582 0x7d600c82a70d02) (w 0x58408083930f9d 0xca424f84350b02 0xcd40cf84af090e 0xad416b83310666)))) (q (q (q (w 0xa9c34086c10712 0x17fc21086330d6e 0xe2c35082ad03ea 0x192a0fac35103a6) (w 0x13440d281c5037a 0x5fc19884b50a1e 0x1984061828107ea 0x71606f82170482)) (q (w 0xc8c257880d047d 0x13c42778513065a 0x1a841a881c50a2e 0xed4210841d0716) (w 0xcb40a741c583a6 0x53c1ed8580829f 0x7d40e2842109a6 0xab41c580510bfe))) (q (q (w 0x3e441b414f83a6 0x107c41b414f829e 0x3e603f80f9029e 0xe720a7c35106c1) (w 0x80c4c280fd02aa 0x6415386ad01be 0x6415983090e36 0x74e10186ac838b)) (q (w 0x74c1c282c70151 0x64153835101be 0x3e431981c506be 0x53c054c0190e36) (w 0x251c1638850829f 0x1e8c0e041c59306 0x14e407481c483eb 0x7020e2c1ef00fe)))))) (q (q (q (q (q (w 0x6940d6864b06e6 0xfc41d484768407 0xe242d685d1076a 0xb3c15c85610ab6) (w 0x4fc219804f056a 0x1bf441a80ff0b9a 0x1a04360820303c6 0x208420381ef06a2)) (q (w 0x1b4c07e42038552 0x30403981b90bfe 0x1ce35680df0406 0x95c0d987190279) (w 0x7bc03980e9106a 0x71435b81d300fe 0x1ce1c586a101be 0xfd42d8857d01b9))) (q (q (w 0x208c16a82d107ee 0x1adc0e984071042 0x71606186ad0d02 0x6a4110855b0b7d) (w 0x261432581f50386 0xd44340806f010a 0xe5415480df038a 0x30c16a83f507ee)) (q (w 0x2a403986ad0cc2 0xe2c35080f90c66 0x1e8c04541d3829e 0x1cc33080c303a6) (w 0x2a40a7838b0d42 0x74e1a880f90c66 0x80e076871b1309 0x7d425f81d3082d)))) (q (q (q (w 0x19840e282030c96 0x1a841a880df00e6 0x2a4356814f0716 0xa02039c0f90c66) (w 0x18ca054c14d028e 0x2440b0813d01d2 0x542b0809d0b0e 0x30434086c10022)) (q (w 0x8940d381a90116 0x21c36481c10386 0x1a4c325806f01be 0x444244015840e) (w 0x4600a805d040e 0x7bc4c388a70d6d 0x6f425f81a50d02 0x192c349863301be))) (q (q (w 0x440aa8257042e 0x460398051100e 0x7bc0ce80c70ef9 0x5544d0822e802b) (w 0x4431981ef002a 0xe5415b83c48023 0x194155401586ea 0x81c3a0409d83d6)) (q (w 0x3b4325809d03d6 0x170204ec64b01ce 0x39e140827b02ca 0x30c04180150dbd) (w 0x70c13580e7002b 0x27411081a9034e 0x37c34086c10c66 0x198434980870d92))))) (q (q (q (q (w 0x1b2423984710982 0x440398693010e 0x130400a409d80a2 0x9ec0b2859c802b) (w 0xbfc00a80a90502 0x8840d381c304d6 0x1ab431980ef0c96 0x1b2406f86c1013a)) (q (w 0x19840398693010e 0x18ca00ac0510022 0x85c325806b0376 0x12ec00a85071162) (w 0x1cc34980870d92 0x5602880110cc2 0x3b43bf820700c1 0x192c0d6863303d6))) (q (q (w 0x1b2406f8015125a 0x1a4c0088661010e 0x29a008c05100e6 0x17ba00ac09f0412) (w 0xcec32740518812 0x151c0e340738682 0x16ba073c0fb013b 0x3e60d7807d00ee)) (q (w 0x186a0a7c38d0c75 0x1e42f141af933a 0xb1c47141bb8102 0x71e38781a2838b) (w 0x5ea0e9c22f051d 0x7c432341f587c6 0x81e049864e8407 0x31c3dc818b045d)))) (q (q (q (w 0x191c104c5530ec2 0x7d432542038406 0xaae1f1864a8483 0x1641c183a109a1) (w 0x10241a8836300ae 0x144c23d892080b3 0x1fc06380b8859f 0xcb601a80b68647)) (q (w 0xcee1c683510701 0x14521a0c60d0f8d 0x193a1b2c5170942 0x18d21bac3db07c2) (w 0xf7c40440d981b2 0xfec2934381892e 0xe7606286ec8727 0xf161df833307dd))) (q (q (w 0x30c054898f0835 0x267c44d43df8c6a 0x1b4439181fb0a0a 0x8c21f8c0c309c6) (w 0x80c3a7423180d2 0x25439b43fb89a6 0x105e0cf861a812b 0x149220dc07f0705)) (q (w 0x3341fe441d8cea 0xfc61f883f2883f 0x13ac382822304a1 0x138c293889b02da) (w 0x9ba210c5a90b3e 0x17a437c8231018a 0xd441b083030612 0x17a403985968957)))))))))) (q (q (q (q (w 0xb0c1d3864e80e7 0xdd403e8387124a 0x12ac37c83510462 0x20e440a82d68957) (w 0xb0c10380b689df 0x8c4409807d006a 0x81e2f480c509de 0x3140dd80270089)) (q (w 0x21fc45083b08377 0x24416185e3004e 0x6ec05b8389011e 0xec606283510072) (w 0x2de06281bb016d 0x8c409e802b1361 0x13dc05b8035006e 0xec43278093074e))) (q (q (w 0x17a41988351018a 0x1f244e240b7840e 0x178c166810908a2 0x9fa0ddc0350072) (w 0xabc41b41438286 0x31404f808f0bc6 0x2dc1638231005a 0x3141a1826e840f)) (q (w 0xb41718207059a 0x2de2f48813016e 0x81e36d86d10b21 0x2b41d3c8a1045d) (w 0x2b60658231005a 0x2b605680350091 0xec60d080cb005a 0x108a277c2230b21)))) (q (q (q (w 0x115c289842b03ba 0x18fc16a83de83bb 0x256c324847f03ba 0x13bc14081470c36) (w 0xfb41f083db0ea6 0xccc103824f0496 0xed41bd837505ea 0x12ac1c5863d016e)) (q (w 0x77631a86370c86 0x11fc45085a50615 0xea432480c5005a 0x81c1d881dc840f) (w 0xcc405b83750bd2 0x776255838b0c7a 0xfc406180d90c91 0x18f432181dd07e6))) (q (q (w 0xdd41da84ab0716 0x68405640d9816e 0x28a056c02d0686 0x28e0c48195045e) (w 0x30406180ad0c69 0x17a41ba80d907ea 0xe2c31e80b7076a 0x2de12080ad8956)) (w 0xaaa06cc2b1106d 0x195815a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,32038969460250520578261012),(1,2089338281779071533674134981754899),(2,47283429367826),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,80274013601924),(8,17047003262),(10,76169410996188444139618444),(11,14497235077),(13,113260906021007),(15,136904097587350),(17,896320791397974151),(18,891803995751981191),(23,7674624745369370738821),(25,139103724535895),(32,1144052860663316666),(40,1121523316177797284),(44,8523427206779501207699),(48,101166815191190),(54,115461875736709),(57,1013429777355669556),(67,16979533911),(74,968376736168444051),(78,139104932896936),(81,869292045600170124),(84,59927746158624),(86,118209580621876),(87,122605681148044),(88,69825095983126),(89,436899747497435168),(91,118210453471284),(107,8456593494),(108,125908510998661),(109,140200686092433),(110,15053034108739421585474),(112,8486515706431924699238),(113,160532187676709),(114,160535408902181),(115,139104932397143),(124,1040453574210543748),(125,139103523110999),(128,19730382887),(130,140203303690433),(139,1071984270167023791),(140,14563614787),(143,140750441848992),(147,53330676514864),(149,572010484829118496),(150,137451705696443),(151,37480611406062145702838309),(154,123709957996737),(156,1040424431178752087),(157,69826370871355),(158,12483674284),(161,292768064733552672),(164,136904701190294),(167,1121515616307167284),(169,139099899068561),(175,2072769),(183,1035925232349929606),(184,105015844151461),(185,127006345150599),(186,1040455773099253903),(187,1076477970431000711),(189,17114579137),(193,2515281263461055165612601259868192),(194,32989308690452),(198,628941247698933842577433215121),(202,122609976377396),(203,12953534641),(205,563003284097843253),(209,9187550532977523703905),(213,140199880671404),(215,136901278269492),(216,14429888659),(221,492754543533139124854728024116),(226,127008090284167),(227,633902378322665666335762530401),(229,136901815607460),(233,9445602264932790157472),(235,120409141018772),(244,68726725271643),(250,17114521793),(254,140199679279254),(255,68725986926624),(257,106114952658996),(258,139103724273809),(260,16711688376),(262,8560329705974331154566),(264,124258908332187),(265,311992929939422362203222278210),(266,67623992074276),(275,32947139582506186584784942),(276,8523206479812238172212),(277,1318976),(278,7674710322558450933824),(279,12953559214),(280,98966046818356),(281,12685058222),(282,16980091054),(283,140754200363189),(284,1044962122311000230),(285,1035951624051941510),(287,102266461061265),(290,1026932878448140429),(297,20771337609743961784390301584445521964),(298,15101313239),(299,12953575596),(300,292763115857379348),(301,14905446628856040955950),(305,8264943077023875334207),(308,17114325164),(309,563000534983155748),(311,936836693155217543),(313,8560329672983143260247),(318,463926291318824992),(321,7181492294),(322,140200685994045),(325,8707903660211597377704),(326,792729752423243916),(329,139103590686889),(330,80273342496835),(331,876630),(335,108311694327940),(336,109411205955716),(337,116008275722372),(338,124804368744580),(345,125358017388676),(351,12027736550504988786756),(356,123706333732928),(357,1139547610426417249),(358,126457663250566),(359,1040457422635385037),(364,77077212210567736413929542),(368,15053020595190753755202),(370,112709740839044),(372,224855966892055),(373,113809252466820),(375,572024229798355023),(376,120406322233476),(377,1040435979876663446),(379,6241755206),(386,1153060607324987597),(391,122609573044256),(395,4685932413567103418390),(396,38387453479846891496267846),(398,2089179),(399,15101255828),(401,999917327729803418),(402,1153061706366836926),(406,8191075029339883053191),(411,1148545463832068262),(413,136904097587398),(416,633902378359527619938129182772),(423,262470492332655769768214151186),(434,139105000087740),(438,7423673906959867135798915797467206),(439,3579060209102335770647),(441,14430011413),(447,14966907031),(448,140204712845519),(457,13503588686185123004494),(459,68726724976693),(460,297264516528701458),(462,122060220498065),(465,1157563659410440288),(466,75868175800576053846638739),(467,7674714833305843409036),(482,69825498677327),(483,140203706269883),(485,139103254085696),(487,15101075625),(489,140754468479150),(499,1017933926403367090),(509,9187289249972906328116),(513,9261310487120478986302),(517,16711876777),(521,1315106623106613300),(523,98967925956660),(525,122060287959250),(526,4686022494356817854511),(527,1013431976446263441),(528,2576175536713586101950408737439805),(532,6308945939),(539,131407277514886),(540,140204444541154),(541,140754200363233),(547,16779034843),(554,1121522216464916676),(556,136904567357609),(558,70126220951343371092639910),(561,1139528366354800704),(562,3173137251242355195924),(563,5839020053),(564,140750441750688),(565,14094467205),(566,14905541226988472623148),(570,1639370194458083372),(571,1639378441399271468),(582,161635122176070),(583,1648386740299874350),(589,9482775003198496850098),(590,16980385985),(591,1144045712428294318),(594,56631157776450),(595,64684541904860423302332551),(596,860256252667011104),(601,71335183677961894102368397),(603,67627347927078),(604,6450558954754045017070289706950702),(620,463926293466570784),(622,140204444418232),(623,32947139744644019507281964),(629,69825297096763),(636,1035947775090065607),(638,37782953708079925550268453),(639,14496866437),(640,563017579627978772),(645,4612235513113438953532),(649,125908712800453),(652,118210721669252),(654,71335183677961894102401192),(655,4685972948162437439538),(657,224854557499413),(660,882786900624064644),(661,1153045214162182304),(662,1157563659545428159),(663,32038969482772917231403026),(670,17114603665),(671,21104029996757999467943174895263260718),(679,119688268305298858082418720),(684,26374324242),(685,26642759698),(686,999893686014886033),(687,1751958533056086060),(688,27179630610),(689,27448066066),(690,7748447747163028619411),(691,14497235125),(694,3219749),(695,3252517),(697,3350821),(699,3252519),(700,131398552535127),(701,15369699461),(702,3350823),(703,1769972931565568044),(704,981897982156251301),(705,1783483730447679532),(706,32040076413534073967444034),(707,1819512527466643500),(708,1842030525603495980),(710,3350833),(711,14499618272979467206722),(713,17181941941),(714,38387896237737305700835372),(715,15101255888),(716,3187007),(718,4649056922773817245740),(720,3350847),(721,140754200363177),(724,14942340130748496445506),(725,454917444944371744),(726,14610298737421724516418),(728,161635122298950),(729,1044961022799356068),(730,5839044627),(731,80273342496875),(732,92368775725188),(734,1026900988382969956),(736,3911007013090755969042),(737,864771401797632064),(739,4686022492154774298668),(740,1134987379439861884),(742,1143994578694602878),(748,963850593599782998),(751,1035908187637710950),(752,1008886589873487968),(753,810728206269186100),(754,6912925715),(762,616564265785070670788873166935),(764,32039854985043497655377941),(769,60480052543575),(770,60480052568151),(771,12819243177),(772,2150175605558518084890695901233196),(773,1044940129259823270),(775,109413554888838),(776,572013784035155990),(777,1153045214564819104),(778,1139528365549494324),(779,15101255876),(780,563017029805154349),(784,1117012568181407864),(790,91816603738182),(796,1044962122311188649),(802,136904701649112),(807,981897982156111924),(810,75264081897717705106325636),(812,51133398310982),(813,215507567755308),(818,16711983297),(820,1035926876180766772),(821,127008962560169),(822,1787980734951604246),(824,69826371084375),(825,53332622835735),(827,53330676531248),(829,1116972980930379896),(831,140203236540585),(833,136904768684201),(838,17114833121),(845,572025878461669447),(849,32947139726638968994381890),(850,126457864577158),(851,17114652897),(856,51682885623830),(861,860256254814593077),(863,563017030409134125),(865,68726724984891),(869,56631157776466),(870,463924093772251215),(871,140202162405542),(872,69827377741886),(874,56631157776406),(875,563003286044123168),(876,1071984270166614182),(877,69825498669118),(878,1013432525396541492),(880,1013422079700615318),(881,222655534243861),(882,140754602811585),(883,1135030814108885116),(885,1116981226327769152),(887,136904768676024),(888,140200081932438),(889,140200082030742),(890,1139538264443338948),(891,2576128491667288936085707345477676),(892,14497276052),(893,105561505751093),(895,139104060031148),(896,8302021240249378291847),(897,216058464477205),(898,262470492037476332793191841836),(899,140203773083820),(900,436896997912920086),(901,6567788570246478528544),(902,4685972947612547407904),(904,454899300049461268),(905,1071984270166769833),(907,14698610884),(910,16980336855),(911,1026940575633997972),(912,53332622811168),(913,69827377725500),(914,81917643235364),(915,563000534983155732),(917,572010484829143110),(918,274854729019115366590001463342),(919,116011228922022),(921,140204444549336),(922,98967322140813),(924,495452589698629654),(925,130300517498940),(926,1153061709319880876),(927,314470321470415540720478142508),(928,101167217688724),(931,563017029805056045),(932,1148555359906676908),(934,572010485164728385),(936,1044961022799618244),(938,1153052362061512877),(939,114360954650769),(940,562985691106377760),(941,140204578291884),(942,999903581216882833),(943,32040002613045330979684418),(944,140750441873584),(945,131398552305702),(946,69827377856604),(947,92368977051780),(948,10133700628),(949,1117015317564457080),(950,103364831617157),(951,8560329674632410701911),(956,828761849185280148),(957,137454054760658),(959,101167217918126),(960,68723436593188),(961,83019436843078),(962,140204511707358),(963,1842007436194955310),(964,1148555359906652350),(965,1121523316177813670),(966,59928753053766),(967,1121513967375269952),(968,117661570228358),(969,1044961022799282309),(970,572010485164728352),(971,1067421839351357493),(972,7674624745369370738828),(973,7674638263316085088398),(974,127006479278144),(975,1013430327178879174),(976,1044962122311188615),(977,14094467093),(978,1144031964371361887),(979,16779067539),(981,147),(984,981897982156210240),(985,56631157776422),(986,140204444549304),(987,140754602934444),(989,1121523316177961144),(991,127005942497455),(992,1126004373065261234),(993,103366643679380),(994,56630687973398),(997,999919526551486614),(998,60480052568102),(1000,999900284091367574),(1001,1013406683920212108),(1002,56631627399206),(1007,16980386011),(1008,69827377872958),(1009,9187519006127710158983),(1010,16980582569),(1011,792728652911616142),(1013,572025879535558743),(1015,16912310332),(1016,14497234965),(1017,24629493778),(1018,1026936176379338912),(1019,8389484636),(1020,68725651243067),(1021,69827176046639),(1022,103366241058964),(1023,140754603188446),(1024,17114833118),(1026,37480722203628425615786028),(1027,1581237),(1031,1135025313731870844),(1032,122060220809414),(1035,563000535318634528),(1036,68725651284027),(1037,108312969494662),(1041,463924644199129120),(1042,59380540940356),(1043,1013429776953229480),(1044,118210252128422),(1045,477413449425846311),(1046,8523702366),(1047,69825297129531),(1048,6308945987),(1051,14430011540),(1053,572024229395554336),(1055,572025876515348512),(1056,1008926177124515936),(1057,1148555359436914878),(1058,3911115110478942584850),(1059,17114833084),(1061,14094467253),(1062,14430011573),(1063,53330676531260),(1065,563005485335814212),(1066,896320791800758407),(1069,932341890627543180),(1071,123315119627687931564097602),(1072,269902968788186869195566759980),(1073,33551602663459632861003820),(1074,127558852821167),(1075,981902380337037398),(1076,9408843900169905340502),(1077,1026924081281564832),(1078,1148548762098712766),(1079,37480611536681379444654146),(1080,17114833085),(1081,140754468831411),(1083,563017029805285453),(1084,1153027620231151761),(1085,1117015867253211284),(1087,7674638256168252850309),(1088,9187519004480455909527),(1089,69824827506767),(1091,1148554809681100897),(1092,1148554259388268664),(1093,122408425186410819356295234),(1094,119688342092277903713206338),(1095,53332622827552),(1096,140202162454706),(1097,9408965499558397796542),(1101,69827377872990),(1102,2576175536713659888926703575646268),(1103,140754603188429),(1104,936844940499099788),(1105,792721505079361671),(1106,53331616104480),(1107,56631426211906),(1108,119687567288493311217205314),(1111,1040453574143393927),(1112,563017030878896181),(1118,131404995559591),(1119,140204712984807),(1120,7010550965915685666961),(1123,936845491127451793),(1124,69825901322327),(1125,1044961022799421613),(1126,140754200355000),(1127,129757876101284),(1128,1121526065091354820),(1129,11275526276),(1130,118761685827734),(1131,1121523316177813639),(1133,17114833089),(1135,1153058409308528824),(1138,563003285842878496),(1139,15101206595),(1140,1126026915805282482),(1141,69827377520690),(1142,1153061707239112879),(1145,139103322226833),(1146,123153825849411),(1148,1153061707440578750),(1152,140754602811582),(1154,972895731106570390),(1157,15101255813),(1158,140754200355032),(1159,1153058409308528856),(1161,999917878962176135),(1162,136904097587335),(1163,999917328870719623),(1164,1153045214162165920),(1165,140752589668568),(1167,139104127328388),(1169,8191286718314249896071),(1171,1769619),(1172,123709958062288),(1174,562985691106394148),(1175,936861434247381137),(1176,112711754317969),(1182,125907236135081),(1189,139104060448956),(1192,572013783833829438),(1193,74960485221613660066332822),(1195,126457663250599),(1197,69827377856572),(1198,21104030009139818081447655068085469228),(1199,60480052510807),(1202,1035947774888738918),(1203,126457663250575),(1204,1153027619828400273),(1205,125909249401001),(1208,9445849982155896750200),(1209,119860593524904),(1212,1564844),(1213,161635122323526),(1215,9445881513400602067119),(1216,127008761233577),(1220,124807321944230),(1221,123155436830816),(1224,490925348289396781),(1225,1139534415682724000),(1226,572024227247915055),(1227,1315106070330753044),(1229,136349576364152),(1233,96766755192972),(1234,140754200354985),(1235,139103322103968),(1236,136900741767318),(1239,138548599619708),(1240,120407261872268),(1242,262473816140708872359621541908),(1244,10773348934746800275476),(1245,14026326084),(1247,17181941934),(1248,138001461330070),(1249,8560329705972452130982),(1250,1044962118687047830),(1255,29139474219027),(1256,633896635297792662644333117608),(1257,71335183677961894102442152),(1258,2576168108166656024956687278940204),(1259,77380034150447230279761988),(1261,999893686014886030),(1262,140752589619408),(1264,2150158270771006118239079124811820),(1266,140752589668560),(1267,9445746397715132317841),(1269,1153045214363582624),(1270,124807321944214),(1272,140754468757692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570439,get4 s2570439 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570439 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19240eec53b113d 0x11a103c0ad0c96 0xe241a1802d003a 0x186c03785e9033e) (w 0x30c02e82310116 0xd4417380730c7a 0x9060ca80b70c6a 0x245c00e8417008d)) (q (w 0x11e0ca85e906a2 0x11c2f1804f0ab5 0xc2418188a50b5a 0x90441b82a7055e) (w 0x1cc31e80c30752 0xb9c17a86430c6e 0x11e05b8635040e 0x81e161831d0c9d))) (q (q (w 0x245c02380ad0c96 0x193a120c19506a2 0x67c18e80c510b6 0xacc00985e90c36) (w 0x11c056864b106e 0x4e1208231081a 0xa9c02788a51089 0x8c406c88370bc6)) (q (w 0x18d406186430c6e 0x1c1c3a44231816e 0x1f410383888483 0xea4009863f0462) (w 0x11c1a8863d0756 0x192c0ca88010c92 0xd0411d4013815a 0x1cc2a1891309e6)))) (q (q (q (w 0x192c1a880130716 0x4e0ca8047015a 0x10dc26a81d90a69 0x2b4399864a808f) (w 0x11c26e4073871a 0xcec48a801f00e6 0x2b43258647071a 0x1ce1bc8536808f)) (q (w 0x1b64222837f03cd 0x2d20cac4510212 0x6cc04881e70036 0x76624683708037) (w 0x81e3c883271125 0xa615780290615 0x8c61d982db075d 0xf9a11dc0870cf9))) (q (q (w 0x76c2b242ab86b6 0x79a0edc1ad039a 0x45e087811702f2 0x79c19480790f21) (w 0x83c00484430882 0x10240d6835509a2 0x2403281da8013 0xd5426882110416)) (q (w 0x4f2004c1ad0812 0x24204810f1196 0x4f40e485b280cb 0x6b402b811703c6) (w 0x15e20480650012 0x3d4212815d03a1 0x2403280571386 0x2a004c1ad0812))))) (q (q (q (q (w 0x13441a985130ea2 0x1e4401081e7041e 0x232c09e81ad087a 0x15e249840910ca) (w 0x444032c0f70b71 0x109c3c9829e822f 0x5e4335811682f3 0x2402b84430222)) (q (w 0x3dc0bc40578812 0x110421f81110542 0x15e02b80090812 0x240bc80ef00c9) (w 0xb1c3d040098812 0x102402b800900cb 0x144c21140098892 0x3de4a981e680af))) (q (q (w 0x59c18d83950e59 0x1fbc13c85270a4a 0x138c45882ff09f6 0x5c208bc2210e46) (w 0xbe438241718366 0xa0413d850d02ca 0x89a0bcc8171032 0xea430441c983f6)) (q (w 0x76e39083f307ea 0xbdc3b282f90f19 0xdc41a6855a83f7 0x226a107c5830dee) (w 0x2ea113c6d102da 0x151437240bb8122 0x9561e882548567 0x1c0204ac1b70129)))) (q (q (q (w 0x127437341b786ae 0xb9e2a683d285b7 0x722185c25d0645 0x118443141c988be) (w 0xca6062855c8647 0x28a19dc2b70e11 0x20c433640a381a2 0xd5602f89ce8683)) (q (w 0x10821adc7f70a9d 0x1fdc0bc4375905a 0x540aa80a682f3 0xf344f241558e6a) (w 0xb841e0839286f3 0x14221bdc85f0bba 0xffa1bfc4e5072a 0xf4447943af87a2))) (q (q (w 0x14ac07083fe8763 0x21c3598549071e 0xfe448d40e18d12 0xe3c2a4830501c2) (w 0x277434480870d66 0x21c359838f0a92 0x264c4b240e18d12 0x1004070871d067e)) (q (w 0x38406483d10a96 0xc1618a869a81c3 0xc4618983111135 0x13340d9896b0279) (w 0xc5604386308627 0xece0b4816d0869 0x18c41f483a30b45 0x1d021d1c63108b6)))))) (q (q (q (q (q (w 0x1b5418b43d383da 0xf7e084845c862f 0x71e2a08491038d 0xf9e27983dd0a65) (w 0x1ca1f6c1ad03c5 0x1f5431f4073917a 0xfe61de822687e3 0x1e121b6c4bd06d9)) (q (w 0xb5c17e850509c2 0x17542c783ab066a 0xeec1da86370c86 0xbf61de864b076e) (w 0x3fc0fb896b07e1 0x27042a085450de6 0x14d426284c90eb6 0x192c1da82710f0a))) (q (q (w 0x1bc0b082bb077a 0xc4c30d43f18f8a 0x181407f863f03ce 0x5841f88487086a) (w 0x15140fb43f18576 0x1bc44e083130a66 0x181407f863f03ce 0x134c2438499086a)) (q (w 0x9c43e2806f076a 0x10061de864b0576 0x1e14247862d1381 0x9c41f8840105fa) (w 0x185432487c500de 0xeec1da82bb06d6 0xdb217ec3bd0c96 0xef41dd82fd0fe6)))) (q (q (q (w 0x12942f282bb0c6e 0x1fcc24742fd8c6e 0x15642ba810086db 0x10bc0b5834d0c6e) (w 0xd3625e82bb0866 0xda21f8c9190db9 0x66411f4401855e 0x154406483f0847f)) (q (w 0x15441c7891b071e 0x18f400983fa87e3 0x11a1fdc3b507e2 0x1b42023c3fb09a6) (w 0xea441d85a908da 0x1b5c31b86430e9a 0x30c27186bf077a 0x80c31a83f10c7a))) (q (q (w 0x186a1fdc1af09a6 0xcc43aa44178816 0x192c22785f48843 0x18f40d7863b0872) (w 0xfd2215c04707e2 0x71c1da82690842 0x192c2a088870922 0xfc431e80c307f6)) (q (w 0x18fc26982030c6a 0x1024023863b089e 0xccc1fb43fb8856 0x15cc20384128843) (w 0x190c210885305c2 0x30c05984070c6e 0x134c1018635035e 0xfca209c3f10c7a))))) (q (q (q (q (w 0x17942ad44218776 0xaa4210842b8b5a 0x18dc32180b30826 0x18d41f8863d0186) (w 0x10aa059c4d30406 0xea431b86430756 0x6bc1f8863d0166 0x6be1dd888e8167)) (q (w 0x30c023863b0166 0x80c31a83f10c7a 0xfec320863f09a6 0x2ce2ba81d8808f) (w 0x131420285790a61 0xf9c289864f08aa 0x80e2a082711202 0xac408387ab0bc5))) (q (q (w 0x26a4189893d03c6 0xef43c181f300c2 0x192c30d83f10c7a 0xfec32086690406) (w 0x11e20b814f008e 0xdd4030c0a912b5 0xfcc39082530752 0x20fc1fc883b0da2)) (q (w 0x53e1de84e30186 0x138c3b281c90a11 0x80e114864a8393 0x114408486d903cd) (w 0x121c1bb806f0c36 0x1b4444d83050496 0x8a61e180330c92 0x16a417a84470c9d)))) (q (q (q (w 0xed41e7863508da 0x226c3388525027e 0x8e42438493027a 0x132426681b30db2) (w 0x8a427186370c86 0xcc324810908a2 0x92c0b9820c8473 0xdac22084870a4a)) (q (w 0x10620b9c10908a2 0x11c428280e305f6 0x93c2c186f70ade 0x1afc31b8643049a) (w 0x7ec42240e389c6 0xcc32486370c86 0x1c4c15a85b5056a 0x10140718525090e))) (q (q (w 0xf0411c845102e6 0x8a431f86bf0b2a 0x1924271842d0c6a 0x10240b940e38066) (w 0xcc32484e301c6 0x1e62071c3cf0472 0x1a8c4ad41738056 0x38c30d420d8e46)) (q (w 0x38e32582030c7a 0x192c07180ad0c75 0x80e1a283fc81c7 0xf1439184eb0645) (w 0x256c1d584748453 0x76c2e982770e46 0x20bc36883f90b12 0x65429b41db877a))))))) (q (q (q (q (q (q (w 0x19fc24884c504e2 0x1862071c61b01c6 0x19a40fd86f70b0a 0x19c429283c3049e) (w 0x18dc321813b1136 0x185432484e30c76 0xfa40238647015a 0xd34365413b81c6)) (q (w 0xf0429f889c832b 0x190c33481fb032a 0x185432483e90c6e 0x2b431d80470c8e) (w 0x38c32084890916 0x18dc0a7413b8276 0x1854324863b0c86 0x2b60238647015a))) (q (q (w 0x4ee056813b0c79 0xfda0a7c3eb05ad 0xbf431d417982f2 0x191c1f98013032b) (w 0x6ec05e4013808e 0x204430d87ab018a 0x4ec325827100fe 0x18ec2f48013076a)) (q (w 0x18f406180e30c82 0x11c323863d05fa 0x17a2009c0e30c82 0x4ee09d864b0a7a) (w 0x59c21a40138026 0x6ee1d9827f02c6 0x7f43c280ff0ec5 0x2b4365864b076a)))) (q (q (q (w 0x190415d87c500de 0xd2426784c701c6 0x18f400983510c76 0x21dc1f740138276) (w 0x132403940ad8756 0x38c0ca864080e7 0x4c05b863481c7 0x11e023864701c6)) (q (w 0x18f400983cf0c69 0x1cb2009c61b008e 0x231c09e40478752 0x38e1958966816f) (w 0xa3209dc4e90725 0x8ba051c22f0146 0x26606280991182 0x19e20cac261045d))) (q (q (w 0xb3c3d841198232 0x8e625189d283fb 0xa32129c21d0ff1 0x4a089c11302de) (w 0x201c009411f823e 0x9de2cd825082df 0x8944ad814b0385 0x65c11787c2851b)) (q (w 0x1a22154c0c70316 0x21c34242cf810e 0xbf6043868685f7 0x9da1a6c3ab12b9) (w 0x3140aa42778afe 0xc4e18983de8777 0x219431881f308b2 0xc4a1e0c4090896))))) (q (q (q (q (w 0x1024225886503e6 0x44442a88d68627 0x4c0d2892c879f 0x7821efc0df0012) (w 0x1f8c14f80750d76 0x108c212801907be 0x10240d184a109ae 0xf7e00480130896)) (q (w 0xd7c1ae83a50f4d 0x206c18180750b02 0x8e42498425096a 0x10240d180090626) (w 0xaac00643a58896 0xaac158829e8557 0xe9423e847b027a 0x10240d1849310ca))) (q (q (w 0x8438542ab8896 0x884155811111ae 0xf7c00480130186 0x4427188b08557) (w 0xaac468805108de 0x2400984090872 0xd1c00e89a280a3 0x12d4259881b0606)) (q (w 0x1e2c23e8423084a 0x6d40d981d5027a 0xfa41ef88df00a2 0xc4c11c849310ca) (w 0x2422584090346 0x1c941b1401d8782 0xe84020405186a6 0x6d41ac88e90706)))) (q (q (q (w 0x188c03285191036 0x6409980110fd6 0x128421184250a3a 0xf0400e8459121e) (w 0x68c24380090872 0x52200ec44b0812 0xb2c00e41339102 0x5263f58650803b)) (q (w 0x5220dac31308b1 0x112c0d18487071a 0x10e433082cb0cbe 0x16440d41498812) (w 0x10943f5878f00ca 0x243c3dd84a10846 0xb2c0fe865f0292 0x10e43308493090e))) (q (q (w 0x7422584090346 0x12ec458401d8cca 0x1961d1869e80b3 0x274424983bb068d) (w 0x10244e984ad084a 0x44402d829e8293 0x4f44e281b30422 0x2ac1e7405b90ca)) (q (w 0x1eac0aa80a50bc2 0xa2c259814909ae 0x262c02d847d084a 0xab41af835d0562) (w 0x1994225809d0812 0x234202dc38f0012 0x1a84271805b0f2e 0x24009838f0ca6)))))) (q (q (q (q (q (w 0x19420484390cca 0x1e5c28e405b813a 0x2400986530812 0xb14028800a814b) (w 0xab449385e111ae 0x108c21280df0032 0x1a8427180a508fa 0x194c11084090872)) (q (w 0x1994225809d00ca 0x16c32280090026 0x4ca00cc1b5003a 0x794266863906fa) (w 0x1a0c08481f303be 0x88c2c4401d88a6 0x16602c81be80a3 0x16e2ad833b0b59))) (q (q (w 0x72052c05f010a 0x7cc084844f0c16 0x2ba099c6250157 0x32400386130062) (w 0x154421d40318ef6 0x4ce099844f015f 0x26d20a4c233014d 0x556110827b049e)) (q (w 0x17c2b0846d0335 0x55635f80c302aa 0x188a0d1c38d1219 0x269422782370066) (w 0xcc4d286308067 0x9c40e340338346 0x83a0d1c133089e 0x18720dac595056e)))) (q (q (q (w 0x18ac30f862702aa 0xcc27189a50032 0x8dc00988cd03e2 0x18ca019c44f0266) (w 0xce0d18033134a 0x68e24982c10889 0x71e0d687bf0efd 0x113c37781390ca1)) (q (w 0x154c30e81f30266 0x1a415041d58066 0x1fc1c283630f56 0x188c1c68351038a) (w 0x2ae09981390156 0x4e601985470c62 0x138c31581550c4d 0x75400c80ab0c3e))) (q (q (w 0x71a00cc1330272 0x6600c801303da 0x6422786830c65 0x72055c0330a82) (w 0x113c008811b0c0e 0x18cc08480ab09ae 0x6601985410032 0x761a8838d06c1)) (q (w 0x4a019c6b10ebd 0xf6c42040ab8466 0x4e61d5850a8267 0x55611289910a0d) (w 0x77a0e3c33912e5 0x234c4bc80270226 0x643a0877900f6 0x102089c0c5035a))))) (q (q (q (q (w 0x5c2dc40418416 0x7c60f8820883ab 0x7f606881a1125d 0x5ea105c84b0025) (w 0x1bc019420f876a 0x25ca019c62b0c3e 0xdc1f280490686 0x8bc04c83290312)) (q (w 0xc74063825f047a 0xea41d5803301b6 0x179c10788db0c62 0xcc0fa86228067) (w 0x21e401683a68067 0x25cc1f783310bce 0x15140bd82b3076a 0x97c019831d018e))) (q (q (w 0x14f42f340338c66 0x18cc019862501b7 0x5ee03b85b88067 0xfe405684eb0e09) (w 0x18ac30f86230f4a 0x1414284814d0a36 0x26c20c4c03309c6 0xd44b985b900d2)) (q (w 0x216c02680430686 0x3141ce802b0332 0xed42ad85e7009e 0x187c446851b0f4a) (w 0xbc2dc40438c56 0x179c3d580c5073a 0x204416183210656 0x1f9a017c35107c2)))) (q (q (q (w 0x1a94025404f81c6 0x24c05a41f581c6 0x12c1a184f904ae 0x34402781f50042) (w 0x2d607185e70342 0x1b6c44d816d0451 0x1db42dc416d8772 0xb1c10b81f58f56)) (q (w 0xcc39185e70196 0x10b40b68189016a 0x1c8c0a680b5078a 0x5f2065c0330eca) (w 0x98424a8037021e 0x18c40a6c1a105ce 0x32e05a85e70196 0x2d4318814d0bcd))) (q (q (w 0x1cb41888672829b 0x1e943f583f906ee 0x146c315861f0c46 0x9c0bd809882db) (w 0x3440fa80a3032a 0x5341d4816d058e 0x10b42f380cb05ee 0x26615a8033016a)) (q (w 0x1cb42d0858d0971 0x18c400983a905c2 0x12c01b82350466 0x187c1fa83310666) (w 0x5fc10b80c50c56 0x184236403782ca 0x84c43785a900c3 0x24c44b940a3872a)))))))) (q (q (q (q (q (q (q (w 0x28c1df8633063a 0xa04427817f006e 0x187c06281f5042e 0x179c21680c30c56) (w 0x26430e82b505ee 0xde16382c106d6 0x84025830f0179 0xcac02540a3806a)) (q (w 0x5fc05187910642 0x30c0cd87590496 0xa9c0a783708147 0x1ac2b383690692) (w 0xc5406280a30026 0xfa401b86230722 0x18bc04c861d0bce 0x22a201bc2b50032))) (q (q (w 0x32e2da80b58ab6 0x36415789b10e3d 0x16e4013806d01a3 0xb0416381b106a2) (w 0x187c03580cb0c46 0xfdc19a83f30c56 0x179c06280c3006e 0x4c15a80990c3a)) (q (w 0x9c068883680db 0x8fc05b40cb818a 0x3142dc80950eae 0xcc416082c70196) (w 0x188c0518314812b 0x25403487668147 0x31403680a3058e 0x30c01b83f70bce)))) (q (q (q (w 0x6431780990c3a 0x54c0988328806f 0xd442b3806b06fa 0x54c1be87d080db) (w 0x7dc1a880c506c6 0x25604c84d300da 0x15d4029897b1371 0x157c2bf85610ad6)) (q (w 0x11940dd821904b6 0x4c02e808b04b2 0x18ac30f806d012a 0x179c01b86290186) (w 0x18c415a80990c3a 0x14e1da83150c46 0x25cc12583270175 0x5fc11f802d0cee))) (q (q (w 0x31438e804b008a 0x18c42f3803701c6 0xfd419883150c46 0x26430e80c300a6) (w 0x174c0018474808b 0x16242ad839b03d2 0xd6c19983350e0a 0x30c1fb8819102e)) (q (w 0x66c0094003810a 0xdf405e884d0496 0xa9c1b480c50722 0x17400183eb05ae) (w 0x179c26980e307d2 0x18a402280c30376 0xad404c861d006e 0xe1da861f0c56))))) (q (q (q (q (w 0x9a413f817f009d 0x10c05e86330496 0xdc07182f7018a 0x1bc1da82b50bce) (w 0x187406180030116 0x25ec23a40038132 0x16242bb81e90ba6 0xd6c19983350e0a)) (q (w 0xc1fb8819102e 0x18a402280c30376 0xad404c861d006e 0x1672001c61f0c56) (w 0x19dc0fc822306ea 0x12c0bf823f0502 0xea41988333018a 0xc1f983f50e42))) (q (q (w 0x187c2f380450376 0x187406182b50c56 0xdc07186290132 0x88410a88b08007) (w 0x10e061861c806f 0x884022c06b0025 0x255c0f340538c3a 0x9ec12581bf034a)) (q (w 0xb8c00c807f11aa 0x7c430e86310442 0xe341a8836300ba 0x1b60f8861d0186) (w 0xe3400983510acd 0x7b4089406d80da 0xf4a04ac0130bce 0x3142f3409980de)))) (q (q (q (w 0x18ac30f805a8147 0xb8202dc5e505ea 0xbd4315861f05d2 0x1b34199836e816f) (w 0x1874061805b016e 0x239400c862903e2 0x18c40f8861d0186 0x1c9a02dc06d0c46)) (q (w 0xf6c4b9406d8442 0x1fc1a8801f120a 0x15041f3401f80b6 0x1874061827b0496) (w 0x2f205bc1f100a6 0xf413880bf012e 0xf9403480630b72 0x1faa01ec0b712e6))) (q (q (w 0x93412c8097869a 0x18cc022819b0f2a 0x188c045806f007a 0x17400c86290c3e) (w 0xf60f8861d0186 0xf400fc38d003d 0x10a01ec63100b6 0xf844b9404383e2)) (q (w 0x4c04c86d4816f 0x2661da80190c52 0x16b2052c0a50115 0x294038855b035e) (w 0x30c47283f30756 0x18741da862b0c3e 0x27840df40bb83e2 0x9ec140816504b2)))))) (q (q (q (q (q (w 0x3461d483f2817f 0xf431880bb0131 0x14d204cc01f0c46 0x25cc2a084970952) (w 0x2ee0f8861d063a 0xcf4194887f11a5 0x5fc2f380c50072 0x16a4236813f0502)) (q (w 0xea4315861f061a 0x7c430e89510756 0x1d7206cc0190c52 0x24c05285e700de) (w 0x254412580d912e6 0x187c05d86330f4a 0x18a41d583a90c56 0x16c04a86230032))) (q (q (w 0x18c401e801f0132 0x26411080948133 0x18c401e81f10c3a 0x1e941f9403d8086) (w 0x240204ac973063a 0x1e5431982710a82 0xf4021805b012a 0x52201ec01f0c46)) (q (w 0xd42dc404380d6 0x5440ae879b0052 0x23c048822f0492 0xb404f80a702a6) (w 0x18c13785b88053 0xb4450802900d2 0x16e13883e68053 0x1bc12e83cd0f95)))) (q (q (q (w 0x184c0e3406381aa 0x1ae06a8555026a 0x187c03583b5062d 0x50410a408f8066) (w 0x87c05482811162 0x2661218012812b 0x4a04fc0f30025 0x73400940bb839e)) (q (w 0x3ce0f6801281b3 0x4a089c1d10025 0x3b4009406780ce 0x5260f5801281db) (w 0x4a0a6c1ad0025 0x3d400940ef81de 0x53e0dc81f681eb 0x92207ec1b901f9))) (q (q (w 0x72c00941518372 0x5763a0801282a7 0x4a0b6c2370025 0x2134009417b8362) (w 0x6563fe80128313 0x4a0d6c7f50025 0x164c00941b18efe 0x71e30780128377)) (q (w 0x274a0d5c1ab0025 0x21ac00941cb8372 0x73e0dc8654839b 0x4a00ac1b90029) (w 0xfb400940098012 0x4e021801283a3 0x1762014c1b90051 0x25fa021c07b00ea))))) (q (q (q (q (w 0x188a03ac22f050e 0x6e62aa80d508d2 0x7a610482750f1d 0x1a8a028c21b00a1) (w 0x7ae391895b06fe 0x185a0f6c0c90c25 0x7d64a5890b123e 0x20c2ad87210b59)) (q (w 0x1a7c12a869083ef 0x127412a84628413 0xc52107c2090796 0x21c32f869f05b6) (w 0x83e127820f0423 0x142445882ff08e9 0x20ec38242138442 0x99406381d2842b))) (q (q (w 0xf7443342258a8a 0x1f02114c343064a 0x65c0d984f5045e 0x1d2112c25f044a) (w 0x8a44b482170e76 0x17c412f854510f2 0x14c427088ed0316 0x97c2a282250932)) (q (w 0x4c424c873d0d22 0x1d63288545044a 0xcbc1e3803f0279 0x8a098c49707ca) (w 0x88402c40218042 0x2ac04f81948047 0x132403486f3029e 0x444421875b0b72)))) (q (q (q (w 0x9c407b87ab021e 0x163a02cc51b0066 0x14440c81390752 0x123c2ea85dd0afe) (w 0x121c29b84e10d7e 0x101c3e6827d1046 0x187c31580590c52 0x30c3178623062a)) (q (w 0x3fc30e80db0c4a 0x146c019827101ee 0x1b0c0d7886080b3 0x59430f862b0b3a) (w 0x4fc19485e681ff 0x20fc04b87948223 0xeac1d480fe812f 0x59404b859d1032))) (q (q (w 0x18ac061812704f6 0x187204bc3150c3e 0x24314809702de 0x49c2c240978c4e) (w 0x187c31589d5028e 0x138c284895b05fe 0x2ca07fc89b0912 0x4f40b0853f0afe)) (q (w 0x189406480a10122 0x18ac15d81fb03b6 0x3d4111821b0c3e 0x9d410b8053032a) (w 0x7ac31383150442 0xf0c30f862b0c0a 0x14e18a87eb1136 0x3fc111882b0865))))))) (q (q (q (q (q (q (w 0xaec1b884bd0696 0x93c12680530a42 0x14fa029c3150c56 0xf0c24581eb03f6) (w 0x1b443f082bb077a 0xc5430f862b00a6 0x88400481cc80a7 0x14c3148315042e)) (q (w 0x18ac06481eb0167 0x18941e183150c3e 0x18413d40ff877a 0x4e648c897280c3) (w 0x22c2f380c10405 0xda420085188317 0x1bc1c5818b00ba 0x76e19c8596839b))) (q (q (w 0xf440ed81cd12e5 0xf243f8818a839b 0xe2c1a8806f039a 0x179c198841e8317) (w 0xad41b082a705ae 0x62c1c58351070e 0x150c47c418b87a2 0x4e64f58138839b)) (q (w 0x12ba0dac4e30369 0x112400484090396 0x121c0da84730c4e 0x18a417f846f1136) (w 0x1c8c4ad824d01fe 0x18cc271899500a6 0x18ac2f3853d068a 0x62c31183150c3e)))) (q (q (q (w 0x3fc36840098c3a 0x242f3853d0c66 0x18740c58623062a 0x36c05986328013) (w 0x188c30e80c90012 0x234c05c40098316 0xf340eb809300d2 0xf5400d81968167)) (q (w 0x15540358879051e 0x188c059808f00de 0x2412e80cf0316 0x1e1c1bd406b842e) (w 0x187c0198275011f 0x2ce15d82b70c56 0x2ca05cc37f0b09 0x256c271850905fe))) (q (q (w 0x2418a803300d6 0x2e2059c18b0c46 0xbfc1f4861f0c56 0x36e01984e30a12) (w 0x47c2ed86e3037d 0xcc30f83930aaa 0x138c164820101b6 0xc54019806b12b6)) (q (w 0xaec15b800904ea 0x89a06dc18b0c46 0xadc06d80b30172 0x256c271850905fe) (w 0x188c18a803300d6 0x18ac30f83e90316 0xf0c2c240b38012 0xcc1f4861f0c56))))) (q (q (q (q (w 0x9442cc85ba8173 0xbfc05c8227075a 0x196413a83e912b6 0x138c03585090166) (w 0x188c18a80090066 0x209c25840db8316 0x16140cb8063061a 0x226c1bb81f9090e)) (q (w 0x19642aa80b901b6 0x142417f846f0166 0xcc035895b09c6 0xfa40c58623062a) (w 0x18e004862b0c3e 0x18c368837f0171 0x1ac4ad850905fe 0xc54004803309c6))) (q (q (w 0x1422004c18b0c46 0xea404781c9043a 0x18ac13a82bb0e5a 0x1b441fc87eb0c3e) (w 0xc141de84e3015a 0x18e0048625062a 0x18743a68053008d 0x187c315830500c6)) (q (w 0xef405683f90fd6 0xc5427180090c4a 0x14c095872c808f 0x1fac30f862b0186) (w 0x138c1de80ad07f2 0x7dc0df4053862a 0xccc339406386ea 0x14c30e816f00c6)))) (q (q (q (w 0x1cac1bb84c10696 0xef421480ad008e 0xc5430f862b09c6 0x6ba023c0090c4a) (w 0x11c019861d0186 0x6aa029c0090c4a 0xba2031c11301ea 0xea4422406b8c3e)) (q (w 0x10a41f98721011f 0x30c18a861f0c56 0x189402380330c3a 0x21ea056c0530012) (w 0x6ac09b8241098e 0x2b41da836b09a6 0x2ce02386330012 0x2cc04c809f0225))) (q (q (w 0x85c031409f829a 0x3dc3138097021a 0x234c2dc811100b2 0xed4269814d013e) (w 0x1874061808b00ba 0x2b43d5863304e2 0x18941b580470066 0x37436140598012)) (q (w 0x156c2b1859d06b6 0x2543ac805f02ca 0x18ac02c819b0442 0x2b402983150c3e) (w 0xcc30e80c30116 0x1660048625008e 0x16403581ff05c1 0x30c02980ad076e)))))) (q (q (q (q (q (w 0x18ac02380330c3a 0x2431283150c3e 0xa61a18028808f 0x20441c1807301ed) (w 0x92c1f1807f1122 0xcc30e814f0336 0x2431284d30c66 0xce023862306a2)) (q (w 0xea40a3883f0429 0x30c4ca82810756 0x138c11087231162 0x1661dc80d080a7) (w 0x2da017c02f12e5 0x24c017406387b6 0x188c01480630616 0x18742f380c7008e))) (q (q (w 0x189430f862b00a6 0x5bc014c0330012 0x4f40b08050805f 0x16a4048815700c2) (w 0xeac05080a705c2 0x1fec33b403380b2 0x186417c8705049e 0x164019876507ee)) (q (w 0x187c31584e3107e 0x1f449140338186 0x6240ab881b04d2 0x6540198633014e) (w 0xbc30e80090c4a 0x18c014817b008a 0x25cc18680470c46 0x4c419e85e68067)))) (q (q (q (w 0x9a405e836306fa 0x188c031804506a2 0x1464b9803f008e 0x1841d583a90b51) (w 0x2ac02886330e46 0xc3401982170132 0xa430f862b12e6 0x1894017861d0186)) (q (w 0x1242f340338012 0x85c140803b02fe 0xc0c0d685b90026 0x62415682af0612) (w 0x187406183510066 0x5ec0048625005e 0x28c02386230052 0x16e403e832c8027))) (q (q (w 0x24c2f380c50196 0x5ec00982ed07b6 0xa402280470c46 0xc03188108027) (w 0xd440348367055e 0x11c31180090c4a 0x11fc0cc86fe8053 0xb419880491142)) (q (w 0x20441da806307ea 0x3142dc80350006 0x30c01483510f56 0x11c31180130c62) (w 0xe2f380090c4a 0x18c4001815f0c39 0x1dc0ea40038026 0xe341a8838500fa))))) (q (q (q (q (w 0x82004c0030c5e 0x144427085270496 0xd84183854710e6 0xf840318633059a) (w 0xe341a883b507c6 0xc31780190012 0x18bc1c683510836 0x62c31240098006)) (q (w 0xc3178009003e 0xffc06685e68013 0xc3178551071e 0x1894073803c8027) (w 0x18bc00486230026 0x27431740138006 0x2431180fb0006 0xf5406481388013))) (q (q (w 0xf4312838f0026 0x1544001862f0012 0x18bc004803d0c4a 0x8640c240038006) (w 0x1e7c0db82cc8013 0x7e0a1827a8027 0xa63fd8163096d 0x26d2017c48b0fc1)) (q (w 0x30c427828102ca 0xd61ea89e68067 0x259201ec6d50d1d 0x32a023c6210032) (w 0xf0c18c404980d2 0x6ea028c3110912 0x1f9400140598a8e 0x18e0f4865080c3)))) (q (q (q (w 0x1ae3c488690a6d 0x1a4a039c2930005 0x48c001407580ea 0x2460ce800280ef) (w 0xa049c0ef0005 0xf84099409788b6 0x27618d83228133 0x5340ef81030155)) (q (w 0x36413680030292 0x1160a680450362 0x204204fc0c30be5 0xa7c29440a18542) (w 0x29e0a480028147 0x115c37a4045808a 0xee4417855e8157 0x2b623b88050b96))) (q (q (w 0x102a059c37f01a1 0xa05bc003071a 0x2a405640b98ede 0x32e0af85c8815b) (w 0xbc404380590c41 0x1662e482e505d6 0x1643f281cf01f5 0xa7c15280870c42)) (q (w 0x172417282f105d6 0x176414f818880b3 0x2ac00140d980b2 0xfd2055c29f054a) (w 0x96c412888b05aa 0x9f441185ab015a 0x26044b240ad880e 0x85c42385cd015a))))))))) (q (q (q (q (q (q (q (q (w 0x2ac2de80030066 0xa8414a82a50b6e 0x178406182e505e2 0x170c02c85d90c2e) (w 0xbac06c87a30196 0xce14f85c90546 0x262021c07f0085 0xd0c0fe405987a2)) (q (w 0xd606680348133 0x2182055c45f09bd 0x59c01440ad88be 0x6e133801a8053) (w 0x142065c4e31329 0x63c0014051857a 0x36e0c8800281b3 0xa06ec1930005))) (q (q (w 0x115c00140e781d2 0x3be226800281d3 0xa07ac4510005 0x7bc00140f783e6) (w 0x3fe0cf800281f7 0xa086c1870005 0x40c00140ed81da 0x42e08580028207)) (q (w 0xa084c1090005 0x3c400140eb81d6 0x44608a800281e3 0xa083c1070005) (w 0x48400141138236 0xe08e8002822b 0x109a08dc2550bc1 0x3ec0f040938126)))) (q (q (q (w 0x1740e081a50086 0xdac151825706ce 0x24c21380df02b2 0xbac1528057053e) (w 0x170a08ec0e905e2 0x11bc06f811d006e 0xbac1788057084e 0xa7c07480930066)) (q (w 0x4242214037854a 0x24e048811480af 0x109a08ec48b0839 0x44426d411f81d2) (w 0x82a090c67b012e 0x2112091c2a3053e 0x1e543f583ab0912 0x30c472812306aa))) (q (q (w 0x15042f085c30b9a 0x176409085510aa6 0x16dc14a81110dde 0xbc402380df0066) (w 0x19ec04b82e505d6 0x5943c0859c808f 0x3f409f884f0502 0xcc06182210b6e)) (q (w 0xe441b040fd81be 0xa8c14f80fd006e 0x10fa07ec51b0bc2 0x173415284910542) (w 0x7614f801c8223 0x4862db82951089 0x1732095c29f06e5 0x14041df8507050a))))) (q (q (q (q (w 0x22941fb83f50822 0x4c601980910666 0x442050c3b50141 0x177c1ba811181ea) (w 0xea428182d5104a 0xa5405083f307ea 0x6a409040a18066 0x4c405081bf0166)) (q (w 0x48601983510256 0x70c25f85030829 0xfdc1b9812b8382 0xcc0ff8121053e) (w 0xea42fc812a8263 0x7fc09085b7052a 0x4ae09883330066 0xccc09580a104d5))) (q (q (w 0xd440ff81210262 0xdc2de40a18066 0x40c11740378142 0x1fc12e81e50512) (w 0x3c0d080a181f6 0xde2e180370182 0x5e402f83ab1089 0x177c2038823136a)) (q (w 0x213c0b280b30222 0x3f408f85bd0502 0x3f611080530b9a 0xa541f480370186) (w 0xcc152829f0b6e 0x2aa00ec11b003a 0x14f42e680cb136a 0x52c17f800f034e)))) (q (q (q (w 0x1b401181bf0386 0xcc2db82950442 0x24407d8290801f 0xde067855504ba) (w 0x28a007c00f0b86 0xd82007c00f00ba 0x7414f83910546 0x19ea036c00f09a6)) (q (w 0x1b62e1806d03e2 0xccc170857d03b1 0xef43ca83ab07ea 0xaec47287b50b9a) (w 0x30c2db8295012e 0xcc00785e100da 0x742ec80190bbe 0x1b406180fd01ee))) (q (q (w 0xa7c01985b7052a 0x3e00785e1054a 0x76007809702d9 0x1040ef804702a5) (w 0xa8c17884d10a5a 0x534079801d0a82 0x19ec01984fb054a 0x3c091401d801e)) (q (w 0x3fc06987d28067 0x3d40014041804e 0x11e07f80038212 0x24a036c47d119d) (w 0x334026409381f6 0x33608380328147 0x3dc4f681e50f4e 0x34e07484ae819f)))))) (q (q (q (q (q (w 0x3ce06e810d0279 0x3f61a882af08d5 0x1e02088c0691335 0x46e2b6857f01ca) (w 0x1e4a08fc0ff00ed 0x3bc20480f181e2 0x78c0b8811481df 0x40c09e411583ca)) (q (w 0x48e10e81848243 0xba095c0970f69 0x17c000402f849e 0xbec1ec87fe8263) (w 0x4cc0ee88408267 0x4ce34f82fb0702 0x275a09cc0f510c9 0x125409c810d080a))) (q (q (w 0x3540e9414381ea 0x2c003803281ab 0xe2c1d74007801a 0x27ac1ea80068017) (w 0x3ac036400d9232 0x79c034803080db 0x131426684cb001e 0x5f40ba803f0076)) (q (w 0x1eac06a8495021e 0x3ac212400f84ba 0x33201dc4850063 0x2ea01fc11501ce) (w 0x2040e840bb81da 0x173a040c0a7020e 0x46a066c0e50ade 0x6042c5858f09b2)))) (q (q (q (w 0x1d6404a80b302ca 0x2ce06182210336 0x35634f853b0265 0x84a070c0e10d69) (w 0xf9c00340cd819a 0x1a075c543039a 0x3142fb40ed8072 0x59408d865a821f)) (q (w 0x30c04a812704f6 0x1b6436741158442 0x46e07a84910212 0x31401580db0099) (w 0x42c03e802481b7 0x7b4075407d858e 0x24c2075c54304e2 0xb4451410b81fe))) (q (q (w 0x31402480070066 0x2704078880e8093 0x1264081824110da 0x3c60748801026e) (w 0x121c24d8405085d 0x1d6c09e85370366 0xd4413487b701e2 0x4a4056839681e3)) (q (w 0x3c423e8030815b 0x101420386ab01d2 0x9c440086b505b2 0xd4403f8811056a) (w 0x103c16c810e8063 0x1e042738397019a 0x9ec0b280950b3a 0x9c428d82210502))))) (q (q (q (q (w 0xdac14b822b0182 0x204407180bd056a 0xc403f827106a2 0x71c1c440318236) (w 0x2ea066c35102ba 0x33403c803300ce 0xc40a680a70102 0x13e02788108063)) (q (w 0x12a018c3e30061 0x12e062893101da 0x24c4025833d000d 0xf844ed406781fe) (w 0x1fc19e803902e6 0x4bc0e04039818a 0x6cc0904079837e 0x2060f081e5027e))) (q (q (w 0x145a033c0c500cd 0x131401d40a78992 0x1aa423c85170dfe 0xe4024403b846a) (w 0x17ec01cc7ab01fe 0x2ee030871d0093 0x17ea012c1070049 0x38c05ec0bd018a)) (q (w 0xf8c138807f1022 0x1b1c08d86c706a2 0x1261ed8048819b 0xe2407186bb0179) (w 0x1261a8807f0092 0x120c25a83430bf5 0x1aec41440bd8ed6 0x3b6073800281c7)))) (q (q (q (w 0x37405e88af003a 0x4243d5807f138a 0x155c1a8804901ea 0xfa413a80cd0a36) (w 0x4aa00ec0bb0d8a 0x2dc00e404981ee 0x92c040846c803b 0x78205dc27b0103)) (q (w 0x2f64bc813d0366 0xd5c1ed804f0739 0x26c005404f818a 0x2e18f81f50a96) (w 0xcfc19c80130c41 0x1a741c5842d0b2e 0x3e2009c0b7003a 0x4c35983d1002e))) (q (q (w 0x7434e838b06a2 0xae42fc4013816e 0x7606380a0802f 0x4c32e809b8122) (w 0x2642fd4013816e 0x1fc06c82f28133 0x7607d801d04ba 0xf2050c71d0071)) (q (w 0x4c34786b3077a 0xb8c19c8970816f 0x4d41da803c819b 0x1acc2fd83450026) (w 0x1b1c32e80b70d3a 0x16c04c8620807b 0x197401e85450566 0x3d44c48056807b))))))) (q (q (q (q (q (q (w 0xddc15a80fb0212 0x1a3c36383bd0cba 0x197401e825d0026 0x16c07a810480b7) (w 0x6a02dc03d0cba 0x65c15480cd0222 0x1554009800f0342 0xf402d869d0dd6)) (q (w 0x8bc144400f8cba 0x794081801b818e 0x974037809101f6 0x44a007c65d001e) (w 0x129a01ec0fb0212 0x266c019826d0206 0x1034074857b0076 0x91438b403b924e))) (q (q (w 0xcc4025804d1262 0xec2fd83f5018a 0x13c4133812c8077 0xec08680f3046a) (w 0xee061868f077a 0x1b1c0ee88891001 0x29201dc6c50076 0xbbc1d582e105d2)) (q (w 0x12e06184e30f2a 0x1b1c18e80670bf5 0x19e401d88e50096 0x1a7406183910d72) (w 0x4c34786b3001e 0x1a3c07a80b8801f 0x1314103403b8026 0xcdc22086d90042)))) (q (q (q (w 0x1244084802184e2 0x3d401d86c70097 0x3e34e800f0026 0x75c27b815b02a1) (w 0x266a01dc4471362 0xf5c07540418082 0x1041e68328809b 0x17ec1a2806701b6)) (q (w 0x4244e2400f801e 0x16e136818c8083 0xca030c0610d21 0x4c031409980f6) (w 0x1da40404063801e 0xeac1d485a904f6 0x138c06182ef0442 0x19a05bc2210e46))) (q (q (w 0x17e2063c0271362 0x138c17783ab0752 0x18403180f7016e 0x1a2c00780190d12) (w 0x88439180130cc6 0x3c009806100c6 0x184057868480c3 0x186009800f012e)) (q (w 0x4c03080490d25 0x3dc26d4049801e 0x2f2030c00f012e 0x3fc03b805b007e) (w 0x1ec0638032807f 0x1eac2f5822b007e 0x1a404c803e80b7 0x1eac2f5805b0456))))) (q (q (q (q (w 0x3c04b801301ee 0x3c03085410aa6 0x32400683fe80b7 0x3c02d8551071e) (w 0x3143d5803e801b 0x30c045806f0bfa 0x1bc040895080b7 0x18441de805f0ac2)) (q (w 0x1ad435e867d00b6 0x25c00c801300ca 0x15442a38541001a 0x3c07b804900c2) (w 0x1c42b0808080b7 0x3441d580a500de 0x1a5c1de87950336 0x3dc00c866f0d5e))) (q (q (w 0x4f407380768033 0x6cc08180cf01e6 0x1bc0f081e50992 0x25c0cd824b0c22) (w 0x154402d801901ee 0x124007800d00c2 0x31401d806680c7 0x17413a83b50be6)) (q (w 0xee15d83770116 0x1c411085610175 0x199c34c803b00de 0x15442a3801900c6) (w 0x3c07b804900c2 0x31a00cc05b001a 0x1eac01f898b00d2 0x25c07b80c1013e)))) (q (q (q (w 0x150400c80c30026 0x3400780610aa2 0x25c08f85fe801b 0x1504006801101ee) (w 0x10ca006c00f00c2 0x158c2d3400f82d6 0xb3c35a4013857e 0x1a4424e86508033)) (q (w 0x1b4404e87e08077 0xecc3f0403f84ee 0x7ec146873f0e0a 0x48c15d80511192) (w 0x23240fd842a8093 0x1a22028c2bb00a2 0x17fa02dc6b70062 0x2842fb40618762))) (q (q (w 0x2842f540638d6a 0x102033c01d00cb 0xd5406f800301ba 0x3d4045806f000a) (w 0x16b4446813a8007 0x4c19a855b0bae 0x17c3d182a7114a 0x100a009c0c30006)) (q (w 0x29c28b80fd04c6 0x1c741238481000e 0x19c009807f0082 0x3d408481a306a2) (w 0x249c019401380c6 0x7142f6804709fe 0x3426980130232 0x26c4003401380c6)))))) (q (q (q (q (q (w 0x31402e802b0216 0x17f4001807f0082 0x1a7c33e865f0186 0x4240d1801d0026) (w 0x1942009c06301ea 0x8142f840638126 0x18c061800300ba 0x42407a86910cc6)) (q (w 0x3400986850032 0x26d2009c2550007 0x27c415382170f46 0x58409c81430996) (w 0x1cc2a58687137e 0x4c331803b0d22 0x17fa001c00301c2 0x2842ff4013808e))) (q (q (w 0x4e00880128077 0x22fc34940478062 0x16c07a80470d22 0x1a42001c2970006) (w 0x62033c6c90062 0x1a6006836b0172 0x9c01589af0081 0x3d41a280ff0146)) (q (w 0x21c034869f0bfa 0xc1b5801901ea 0x12c3644069801a 0x341b5801901ea) (w 0x34001808700d2 0x661a784fc8007 0x1a6344809b0cad 0x37403e80ed0065)))) (q (q (q (w 0x1fc02087ab0bd6 0x3d403180f5003a 0xa5c02980690212 0x694071864c80c7) (w 0x198c2618109003a 0x18c14d829d0cde 0xad44dd406389c6 0x15c05584b50822)) (q (w 0x133409f80dd125a 0x1fc4148041034a 0x1c8c125846f05fe 0x45c127824d1162) (w 0x742ab86530442 0x1a5c34280f50212 0x13ec26980630cce 0x3400184e30a36))) (q (q (w 0x9540dc8650803b 0x6a42ad4057803a 0x32c14681bf0b06 0x10c02040638442) (w 0x10607a806d01de 0xeb416f837f0b29 0x1a1c35f85890b8a 0x1a2408b824d0082)) (q (w 0x32c17f82550cc6 0x15c11088b10e46 0xfa400184e3052e 0x48c01f401d803a) (w 0x1cbc1b1403f851a 0x3ec12e801b0206 0x9ca02bc0910083 0x195c329879d01ea))))) (q (q (q (q (w 0x3ec0b0801a80d3 0x1fac34c401b84ba 0x17402b406d88c2 0x1a4048801b007e) (w 0x34269839100da 0x6e00e836b0006 0x17ac1a280ff0459 0x6e00d80370f56)) (q (w 0x171c03181270ccd 0x9d437d828d0246 0x262a01fc4e30442 0x1afc4e2869501de) (w 0x11b407a8109027e 0x45c02986e30d2e 0x23d427182750df6 0x220c106403f807e))) (q (q (w 0x55404184c10162 0x18c371846d012a 0x9d437d8117049a 0x24a202bc4e30442) (w 0x4644738831076a 0x134c01f83e900ae 0xc00e801b001a 0x198401886508037)) (q (w 0x1a4c2488020803b 0x16c07a8109008e 0x4401e40218036 0x198407a80910d6e) (w 0x3ec3b040118d6e 0xf632b80910a8a 0xdac01e80f50095 0x4600d80110042)))) (q (q (q (w 0x17c17480b50681 0x7fc05f82e10b5a 0x1a5c06188e5035e 0x9d437d82210cde) (w 0x3d40258013007b 0xdac00d8003007a 0x1ada001c0110042 0xc0098011809a)) (q (w 0xc00886a70036 0x26c34840038036 0x19432f401182be 0x392008c0110ca2) (w 0xd34445876508e2 0x9dc2b787e10da2 0x48c14b85870b06 0x4742e04013851a))) (q (q (w 0xa5c1aa81c1097e 0x85c07d82888037 0x1f8425f824b037e 0x6c009848b023a) (w 0x48c04884e30456 0x4e0088003051a 0xa74219811d1055 0x48c14680130532)) (q (w 0xc008829709c6 0x6e04481fe8027 0x226c1d983b9002d 0x8600d848b0fc2) (w 0x94c1d480190159 0x660d38781072e 0x17c177808f0e8d 0x642e084e30036)))))))) (q (q (q (q (q (q (w 0x17c17782970042 0x10200cc4e30036 0x4c02e80190232 0x44048800d09a6) (w 0x26c34240118006 0xe2008c0370022 0x17ac009c0ff009e 0xc0088651085a)) (q (w 0x1d404d801c8023 0x147c33b40118022 0x26e40c084070f9a 0x15fc415856f0b16) (w 0x93c33b40198b06 0x15400c401b8052 0x400282190352 0x30c12c808b052e))) (q (q (w 0xed441740018036 0x10cc1a883831056 0xa6414e81190cc6 0x964037801b0002) (w 0xa5c26980c30116 0x2842f94001801a 0x85c10481f5000b 0x160c2ad81310033)) (q (w 0x83c00c8278803b 0x4400180010052 0x414b801d001a 0x2600180110012) (w 0xd41bc810b000d 0x17c42a580c9068a 0x400486910d0a 0x1a7a004c0110006)))) (q (q (q (w 0x2c1044005800a 0x1cc17e4005800a 0x1c4400286910d0a 0x44000800d0012) (w 0x95433140098006 0xc00080090cce 0xe6409340018022 0xa5c297801b00be)) (q (w 0x1c32004c01b00be 0x4042d8843105a6 0x6f425f87030aea 0x87c00f81270282) (w 0x2600d80c30012 0x2408c86f90cc5 0x2602e800d09a6 0x9ec140820f0731))) (q (q (w 0x17c00680890033 0xa4107827e8037 0x22400ec00d0b82 0x17c14b801b0432) (w 0x86400e401b8012 0xc041cf8016803b 0x10c416882d30a42 0x8c408085b1011a)) (q (w 0x156c2e285750ad2 0x130402f85230e06 0x5140de84bb097e 0x7c14080a90282) (w 0x87c0928129052e 0x42c4d38006802f 0x1434285f10fbe 0x6c10480170182))))) (q (q (q (q (w 0xc00880010012 0x198c005867c800b 0x400480050cce 0x25ea000c0110006) (w 0x160c05582990aee 0xbc091828d00c6 0x884391895b05fe 0xbc41f85c0800b)) (q (w 0x1e002805f0112 0x17cc1ce810b00b1 0x2602e831f0182 0x10c0128177093d) (w 0xd14013803301a6 0x1a1c3d5801501fe 0x30400486850be2 0x1c09f80950d7e))) (q (q (w 0x146c13a842d00a6 0x256c23784e309f6 0x4002805d0442 0x1e0018011052e) (w 0x2240d380951055 0xa6414e88eb0866 0x40178005000e 0x60088003052e)) (q (w 0x1601880130bfd 0x85c00288470d25 0x1e21680c308ca 0x2600680d50d41) (w 0x2434680610d25 0x440018067000e 0x13434240078002 0x2cc002c0050d26)))) (q (q (q (w 0x884011872705fe 0x406b842d000e 0x1a02003c0030022 0xea004c6630062) (w 0xd94035400b8062 0x13b40ee827110e2 0x2e033800b0d26 0x49c04a827d0731)) (q (w 0x88402f80c3022a 0x2c002800901ae 0x440008009000e 0x1e2000c003085a) (w 0x1ecc4a884c102d2 0xa0c02483bd0e56 0x21c34f40058576 0x1240028210800f))) (q (q (w 0x1600682bb0506 0x257c36a848903ed 0xaec14185e5077a 0x84400640099192) (w 0xa0c002800900a2 0x6bc0c140058576 0x2e1de80c30e9a 0x26bc01986e10049)) (q (w 0xac013802d12f2 0x1eac07f83450146 0x2c00380870bfa 0xa0c00288c90092) (w 0x62003c00d0576 0x1f12005c00d003a 0x5040de84c1010a 0x1794005821f0502)))))) (q (q (w 0xaec141800900a2 0x1600280070112 0x12fc2038571132d 0x1e2f288a70ac2) (w 0x12f418d800f06d9 0xaec36a87c50e72 0x1400380850bca 0x1774146848e800b)) (q (w 0x48c0b5857d1056 0x119c30184330b62 0x1416e829d0476 0xc00082bb0506) (w 0x45001a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  intro h4 h12 h15 h28 h36 h44 h52 h58 h59 h64 h76 h78 h79 h81 h91 h100 h106 h110 h120 h122 h123 h188
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u3 := (R u36 (R u12 (R u4 Z150 4) 12) 36)
  have u2 := (R u36 (R u12 (R u4 Z156 4) 12) 36)
  have u8 := (R u36 (R u12 (R u4 Z159 4) 12) 36)
  have u20 := (R u36 (R u12 (R u4 Z161 4) 12) 36)
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570439 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u21 Z1458 21),(R Z2485 u110 110),(R Z3981 u20 20)⟩,⟨(R u91 Z558 91),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2794 120),Z4101⟩,⟨(R (R (R Z957 u3 3) u20 20) u27 27),(R Z1931 u166 166),Z3168,(R (R (R Z957 u3 3) u20 20) u27 27)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u56 56),(R Z2217 u123 123),Z3519,(R (R (R Z1205 u8 8) u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z129 65),Z1513,Z2586,(R Z4021 u20 20)⟩,⟨(R (R u78 Z720 78) u110 110),(R u101 (R u65 Z1698 65) 101),(R u120 Z2887 120),Z4140⟩,⟨(R Z1040 u68 68),(R u101 Z1985 101),Z3231,(R Z1040 u68 68)⟩,⟨(R u120 Z1228 120),(R u101 Z2316 101),Z3612,(R u120 Z1228 120)⟩⟩,⟨⟨(R Z349 u69 69),(R u78 Z1542 78),(R Z2642 u123 123),Z4043⟩,⟨Z777,Z1808,(R u57 Z2928 57),Z4160⟩,⟨(R u21 Z1077 21),Z2052,(R u120 Z3295 120),(R u21 Z1077 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2394,Z3746,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u78 Z491 78),(R u79 Z1587 79),(R u37 (R u21 Z2716 21) 37),Z4078⟩,⟨Z901,(R u37 (R Z1888 u5 5) 37),Z3105,Z901⟩,⟨Z1129,(R (R (R u106 Z2164 106) u110 110) u122 122),Z3325,Z1129⟩,⟨(R (R u91 Z1390 91) u123 123),(R u79 Z2426 79),Z3866,(R (R u91 Z1390 91) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1481 85),(R u121 Z2516 121),Z3990⟩,⟨(R u12 (R u4 Z576 4) 12),Z1653,Z2823,Z4126⟩,⟨(R u91 Z971 91),(R u101 Z1938 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u91 Z971 91)⟩,⟨Z1216,(R Z2222 u123 123),Z3525,Z1216⟩⟩,⟨⟨Z286,(R Z1524 u14 14),(R Z2592 u122 122),(R Z4027 u20 20)⟩,⟨(R u79 Z751 79),(R u36 Z1724 36),(R u120 Z2902 120),Z4145⟩,⟨(R u21 Z1046 21),(R u101 Z1996 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1046 21)⟩,⟨(R u57 Z1245 57),Z2332,Z3661,(R u57 Z1245 57)⟩⟩,⟨⟨Z403,Z1548,(R u120 Z2674 120),Z4048⟩,⟨(R u79 (R u78 Z807 78) 79),(R Z1812 u100 100),(R u121 Z2941 121),Z4167⟩,⟨(R u21 Z1081 21),Z2064,Z3302,(R u21 Z1081 21)⟩,⟨Z1328,Z2409,Z3756,Z1328⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),(R u91 Z1592 91),(R u101 (R u85 Z2742 85) 101),Z4086⟩,⟨Z921,(R u101 Z1892 101),(R u57 Z3117 57),Z921⟩,⟨(R u21 Z1140 21),(R (R (R u106 Z2169 106) u110 110) u122 122),Z3445,(R u21 Z1140 21)⟩,⟨(R u91 Z1421 91),Z2435,(R Z3901 u8 8),(R u91 Z1421 91)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u85 Z1490 85),Z2560,Z4003⟩,⟨(R u79 (R u78 Z647 78) 79),Z1657,(R u120 Z2837 120),Z4131⟩,⟨(R u91 Z982 91),(R u37 Z1960 37),(R (R Z3205 u110 110) u122 122),(R u91 Z982 91)⟩,⟨Z1220,(R (R Z2274 u76 76) u100 100),Z3559,Z1220⟩⟩,⟨⟨(R u78 Z291 78),Z1530,(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z4032 u20 20)⟩,⟨(R u79 Z761 79),(R u106 Z1758 106),(R u120 Z2909 120),Z4149⟩,⟨(R u85 Z1060 85),Z2011,(R Z3259 u123 123),(R u85 Z1060 85)⟩,⟨(R u121 Z1271 121),(R (R Z2354 u14 14) u42 42),Z3668,(R u121 Z1271 121)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z1574 u15 15) u27 27),(R u120 Z2680 120),Z4069⟩,⟨(R u78 Z817 78),(R u36 (R u4 Z1822 4) 36),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u78 Z817 78)⟩,⟨(R u85 Z1104 85),(R u121 (R u106 Z2093 106) 121),(R u120 Z3307 120),(R u85 Z1104 85)⟩,⟨(R Z1339 u122 122),(R u79 Z2415 79),Z3816,(R Z1339 u122 122)⟩⟩,⟨⟨(R u12 Z516 12),(R u91 (R u79 Z1598 79) 91),Z2770,Z4090⟩,⟨Z925,(R u101 Z1898 101),(R u121 Z3138 121),Z925⟩,⟨(R u85 Z1157 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3495,(R u85 Z1157 85)⟩,⟨(R u91 Z1427 91),(R (R Z2457 u44 44) u176 176),(R Z3908 u8 8),(R u91 Z1427 91)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1501,(R (R Z2566 u58 58) u178 178),Z4015⟩,⟨(R u78 Z705 78),(R u37 (R u1 Z1672 1) 37),(R u120 Z2841 120),Z4135⟩,⟨(R Z1036 u68 68),(R u37 Z1971 37),(R (R Z3210 u110 110) u122 122),(R Z1036 u68 68)⟩,⟨(R u120 Z1224 120),(R u37 Z2284 37),Z3606,(R u120 Z1224 120)⟩⟩,⟨⟨(R u79 Z335 79),(R u78 Z1538 78),Z2630,Z4037⟩,⟨(R u79 Z773 79),(R u36 Z1771 36),(R u57 Z2924 57),Z4156⟩,⟨(R u85 Z1068 85),(R u120 Z2045 120),Z3291,(R u85 Z1068 85)⟩,⟨Z1288,Z2385,Z3703,Z1288⟩⟩,⟨⟨(R u65 Z440 65),Z1583,Z2688,Z4073⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1874 37),(R (R Z3099 u122 122) u123 123),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1109 85),(R u121 Z2106 121),Z3319,(R u85 Z1109 85)⟩,⟨(R u91 Z1373 91),Z2420,Z3823,(R u91 Z1373 91)⟩⟩,⟨⟨(R u91 Z554 91),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2790 120),Z4097⟩,⟨(R Z930 u81 81),(R u37 Z1908 37),Z3155,(R Z930 u81 81)⟩,⟨(R u85 Z1170 85),Z2201,Z3503,(R u85 Z1170 85)⟩,⟨Z1447,Z2470,(R Z3913 u8 8),Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u21 Z1462 21),(R Z2487 u110 110),Z3983⟩,⟨(R u12 Z566 12),Z1640,(R u120 Z2795 120),Z4102⟩,⟨(R u91 Z967 91),(R u101 Z1932 101),Z3178,(R u91 Z967 91)⟩,⟨Z1213,(R Z2219 u123 123),Z3521,Z1213⟩⟩,⟨⟨(R u65 Z130 65),Z1515,(R Z2588 u122 122),(R Z4024 u20 20)⟩,⟨(R (R u78 Z721 78) u110 110),(R u101 (R u65 Z1703 65) 101),(R u120 Z2889 120),Z4141⟩,⟨(R Z1041 u68 68),(R u101 Z1986 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z1041 u68 68)⟩,⟨Z1229,(R u101 Z2317 101),Z3613,Z1229⟩⟩,⟨⟨(R Z400 u68 68),(R u78 Z1543 78),(R Z2644 u123 123),Z4044⟩,⟨(R u12 Z796 12),Z1809,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4161⟩,⟨(R u21 Z1078 21),(R u120 Z2053 120),(R u120 Z3298 120),(R u21 Z1078 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2399,Z3747,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z1588,(R u37 (R u21 Z2719 21) 37),Z4083⟩,⟨(R (R Z904 u2 2) u20 20),(R u101 Z1889 101),(R u57 Z3106 57),(R (R Z904 u2 2) u20 20)⟩,⟨(R u21 Z1130 21),(R (R (R u106 Z2166 106) u110 110) u122 122),Z3327,(R u21 Z1130 21)⟩,⟨(R (R u91 Z1391 91) u123 123),(R u79 Z2427 79),Z3868,(R (R u91 Z1391 91) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1482 85),(R Z2537 u81 81),Z3997⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1654,Z2824,Z4127⟩,⟨Z972,(R Z1957 u110 110),(R (R Z3183 u58 58) u190 190),Z972⟩,⟨(R u120 Z1217 120),(R u106 Z2250 106),Z3546,(R u120 Z1217 120)⟩⟩,⟨⟨(R u78 Z287 78),(R Z1525 u14 14),(R Z2593 u122 122),(R Z4028 u20 20)⟩,⟨(R u79 Z753 79),(R (R Z1737 u2 2) u42 42),(R u120 Z2906 120),Z4146⟩,⟨(R u21 Z1049 21),(R u101 Z1997 101),Z3239,(R u21 Z1049 21)⟩,⟨(R Z1256 u27 27),Z2343,Z3663,(R Z1256 u27 27)⟩⟩,⟨⟨(R Z404 u68 68),Z1553,Z2675,Z4049⟩,⟨(R u79 Z811 79),(R Z1813 u100 100),(R u121 Z2942 121),(R u79 Z811 79)⟩,⟨(R u21 Z1083 21),(R u57 Z2076 57),(R u120 Z3304 120),(R u21 Z1083 21)⟩,⟨(R Z1336 u122 122),Z2411,Z3810,(R Z1336 u122 122)⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),(R u79 Z1595 79),(R u101 (R u85 Z2745 85) 101),Z4087⟩,⟨Z922,(R u101 Z1894 101),(R u57 Z3118 57),Z922⟩,⟨(R u21 Z1142 21),Z2170,Z3488,(R u21 Z1142 21)⟩,⟨(R u91 Z1422 91),Z2437,(R Z3903 u8 8),(R u91 Z1422 91)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u85 Z1493 85),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4005⟩,⟨(R u79 (R u78 Z648 78) 79),Z1658,(R u120 Z2838 120),Z4132⟩,⟨(R Z985 u81 81),(R u37 Z1961 37),(R Z3206 u122 122),(R Z985 u81 81)⟩,⟨(R u120 Z1221 120),Z2276,Z3598,(R u120 Z1221 120)⟩⟩,⟨⟨(R Z296 u69 69),(R u78 Z1532 78),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z4033 u20 20)⟩,⟨(R u79 Z763 79),(R Z1761 u100 100),(R u120 Z2910 120),Z4151⟩,⟨(R u85 Z1062 85),(R u36 Z2016 36),(R Z3260 u123 123),(R u85 Z1062 85)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z2355 u14 14) u42 42),Z3670,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1579 u15 15) u27 27),Z2682,Z4070⟩,⟨(R u78 Z818 78),(R u36 (R u4 Z1825 4) 36),Z3052,(R u78 Z818 78)⟩,⟨(R u85 Z1106 85),(R u121 (R u106 Z2096 106) 121),(R u120 Z3308 120),(R u85 Z1106 85)⟩,⟨(R Z1340 u122 122),Z2416,Z3817,(R Z1340 u122 122)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u15 15) u27 27),(R u79 Z1599 79),Z2771,Z4091⟩,⟨Z926,(R u101 (R Z1904 u69 69) 101),(R u121 Z3143 121),Z926⟩,⟨(R u85 Z1166 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3496,(R u85 Z1166 85)⟩,⟨(R u91 Z1429 91),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3909 u8 8),(R u91 Z1429 91)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1504,(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z4017 u20 20)⟩,⟨(R u78 Z709 78),(R u37 (R u1 Z1677 1) 37),(R u120 Z2842 120),Z4136⟩,⟨Z1037,(R u37 Z1972 37),Z3211,Z1037⟩,⟨Z1225,(R u37 Z2287 37),Z3608,Z1225⟩⟩,⟨⟨(R u79 Z343 79),Z1539,Z2636,Z4040⟩,⟨(R u79 Z774 79),(R u36 Z1773 36),(R u57 Z2925 57),Z4157⟩,⟨(R u85 Z1073 85),Z2046,(R u120 Z3292 120),(R u85 Z1073 85)⟩,⟨Z1293,Z2387,Z3742,Z1293⟩⟩,⟨⟨Z455,(R u91 Z1584 91),(R u120 Z2691 120),Z4074⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1875 37),(R (R Z3100 u122 122) u123 123),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1110 85),(R u121 Z2109 121),Z3321,(R u85 Z1110 85)⟩,⟨(R u91 Z1375 91),(R u79 Z2421 79),Z3824,(R u91 Z1375 91)⟩⟩,⟨⟨(R u91 (R u79 Z555 79) 91),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2791 120),Z4098⟩,⟨(R Z932 u81 81),(R u37 Z1910 37),Z3158,(R Z932 u81 81)⟩,⟨(R u85 Z1171 85),Z2203,Z3505,(R u85 Z1171 85)⟩,⟨(R u21 Z1449 21),(R Z2482 u110 110),(R Z3915 u8 8),(R u21 Z1449 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u85 Z1475 85),Z2488,Z3987⟩,⟨(R u12 (R u4 Z567 4) 12),Z1641,Z2797,Z4124⟩,⟨Z969,(R u101 Z1934 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z969⟩,⟨Z1214,(R Z2220 u123 123),Z3522,Z1214⟩⟩,⟨⟨(R Z139 u68 68),Z1518,(R Z2589 u122 122),(R Z4025 u20 20)⟩,⟨(R (R u78 Z722 78) u110 110),(R u101 (R u65 Z1704 65) 101),(R u120 Z2897 120),Z4142⟩,⟨(R u21 Z1044 21),(R u101 Z1987 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1044 21)⟩,⟨Z1235,(R u101 Z2322 101),Z3635,Z1235⟩⟩,⟨⟨(R Z401 u68 68),(R u78 Z1545 78),(R Z2645 u123 123),Z4045⟩,⟨(R u79 (R u78 Z805 78) 79),Z1810,(R u121 Z2939 121),Z4165⟩,⟨(R u21 Z1079 21),(R u120 Z2057 120),(R u120 Z3299 120),(R u21 Z1079 21)⟩,⟨Z1319,(R Z2406 u15 15),Z3749,Z1319⟩⟩,⟨⟨(R u106 Z495 106),(R u79 Z1589 79),(R u37 (R u21 Z2720 21) 37),Z4084⟩,⟨(R (R Z906 u2 2) u20 20),(R u101 Z1890 101),(R u57 Z3111 57),(R (R Z906 u2 2) u20 20)⟩,⟨(R u21 Z1131 21),(R (R u106 Z2167 106) u122 122),Z3328,(R u21 Z1131 21)⟩,⟨(R (R u91 Z1392 91) u123 123),(R u79 Z2428 79),(R Z3898 u8 8),(R (R u91 Z1392 91) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1487 85),Z2541,Z3999⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1655,(R Z2829 u56 56),Z4128⟩,⟨(R u91 Z979 91),Z1958,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u91 Z979 91)⟩,⟨(R u120 Z1218 120),(R u106 Z2252 106),Z3551,(R u120 Z1218 120)⟩⟩,⟨⟨(R u78 Z288 78),Z1527,Z2594,(R Z4029 u20 20)⟩,⟨(R u79 Z754 79),(R u106 Z1755 106),(R u120 Z2907 120),Z4147⟩,⟨(R u21 Z1053 21),(R u101 Z1998 101),Z3241,(R u21 Z1053 21)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z2351 u14 14) u42 42),Z3665,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R Z405 u68 68),Z1557,Z2677,Z4065⟩,⟨(R u79 Z812 79),(R Z1814 u100 100),(R u121 Z2943 121),(R u79 Z812 79)⟩,⟨(R u21 Z1085 21),(R u57 Z2080 57),(R u120 Z3305 120),(R u21 Z1085 21)⟩,⟨(R Z1337 u122 122),(R u79 Z2412 79),Z3811,(R Z1337 u122 122)⟩⟩,⟨⟨(R u106 Z505 106),(R u91 (R u79 Z1596 79) 91),(R u101 (R u85 Z2746 85) 101),Z4088⟩,⟨Z923,(R u101 Z1895 101),(R u121 Z3132 121),Z923⟩,⟨(R u21 Z1144 21),Z2181,Z3489,(R u21 Z1144 21)⟩,⟨(R u91 Z1424 91),Z2450,(R Z3904 u8 8),(R u91 Z1424 91)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1496,(R (R (R Z2563 u52 52) u58 58) u178 178),Z4006⟩,⟨(R u79 Z656 79),Z1659,(R u120 Z2839 120),Z4133⟩,⟨Z1017,(R u37 Z1969 37),(R (R Z3207 u110 110) u122 122),Z1017⟩,⟨Z1222,(R u37 Z2278 37),Z3602,Z1222⟩⟩,⟨⟨(R u79 Z331 79),(R u78 Z1536 78),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4035⟩,⟨(R u79 Z771 79),Z1765,(R u120 Z2911 120),Z4152⟩,⟨(R u85 Z1064 85),(R u36 Z2022 36),(R Z3262 u123 123),(R u85 Z1064 85)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2382,Z3694,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u1 Z421 1),(R u91 Z1580 91),(R u120 Z2684 120),Z4071⟩,⟨(R u78 Z819 78),(R u36 (R u4 Z1831 4) 36),Z3096,(R u78 Z819 78)⟩,⟨(R u85 Z1107 85),(R u121 (R u106 Z2100 106) 121),(R u120 Z3310 120),(R u85 Z1107 85)⟩,⟨(R u91 Z1369 91),(R u79 Z2417 79),Z3820,(R u91 Z1369 91)⟩⟩,⟨⟨(R u91 (R u79 Z550 79) 91),Z1606,(R Z2776 u56 56),Z4092⟩,⟨Z927,Z1905,(R u121 Z3144 121),Z927⟩,⟨(R u85 Z1167 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3500,(R u85 Z1167 85)⟩,⟨Z1431,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3910 u8 8),Z1431⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1507,Z2577,(R Z4019 u20 20)⟩,⟨(R u78 Z718 78),(R u37 (R u1 Z1678 1) 37),Z2850,Z4138⟩,⟨(R Z1038 u68 68),(R u37 Z1974 37),Z3225,(R Z1038 u68 68)⟩,⟨(R u120 Z1226 120),(R u37 Z2290 37),Z3610,(R u120 Z1226 120)⟩⟩,⟨⟨(R u79 Z344 79),(R u78 Z1540 78),Z2639,Z4041⟩,⟨(R u79 Z775 79),Z1782,(R u57 Z2926 57),Z4158⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u120 Z2047 120),Z3293,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2388,Z3743,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z459,(R u91 (R u79 Z1585 79) 91),Z2700,Z4076⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1878 37),(R (R Z3101 u122 122) u123 123),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1111 85),(R u106 Z2145 106),Z3322,(R u85 Z1111 85)⟩,⟨(R u91 Z1384 91),(R u79 Z2424 79),Z3825,(R u91 Z1384 91)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z1630 u64 64) u160 160),(R u120 Z2792 120),Z4099⟩,⟨(R Z934 u81 81),(R u37 Z1911 37),Z3166,(R Z934 u81 81)⟩,⟨Z1180,Z2205,Z3506,Z1180⟩,⟨(R u21 Z1452 21),(R Z2483 u110 110),(R Z3916 u8 8),(R u21 Z1452 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u85 Z1478 85),(R u57 Z2490 57),Z3989⟩,⟨(R u12 (R u4 Z570 4) 12),Z1643,Z2806,Z4125⟩,⟨(R u91 Z970 91),(R u101 Z1937 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u91 Z970 91)⟩,⟨(R u120 Z1215 120),(R Z2221 u123 123),Z3524,(R u120 Z1215 120)⟩⟩,⟨⟨(R u78 Z284 78),(R Z1521 u14 14),(R Z2591 u122 122),(R Z4026 u20 20)⟩,⟨(R (R u78 Z723 78) u110 110),Z1712,(R u120 Z2899 120),Z4143⟩,⟨(R u21 Z1045 21),(R u101 Z1995 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1045 21)⟩,⟨(R u57 Z1242 57),(R Z2325 u110 110),Z3651,(R u57 Z1242 57)⟩⟩,⟨⟨(R Z402 u68 68),(R u78 Z1546 78),(R Z2646 u123 123),Z4047⟩,⟨(R u79 (R u78 Z806 78) 79),Z1811,(R u121 Z2940 121),Z4166⟩,⟨(R u21 Z1080 21),(R Z2059 u100 100),(R u120 Z3301 120),(R u21 Z1080 21)⟩,⟨Z1325,(R Z2408 u15 15),Z3752,Z1325⟩⟩,⟨⟨(R u78 Z502 78),(R u91 (R u79 Z1591 79) 91),(R u101 (R u85 Z2736 85) 101),Z4085⟩,⟨Z920,(R u101 Z1891 101),(R u57 Z3112 57),Z920⟩,⟨(R u21 Z1133 21),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3427,(R u21 Z1133 21)⟩,⟨(R (R u91 Z1393 91) u123 123),Z2429,(R (R Z3900 u8 8) u20 20),(R (R u91 Z1393 91) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1488 85),Z2548,Z4001⟩,⟨(R u79 (R u78 Z645 78) 79),Z1656,(R Z2830 u56 56),Z4130⟩,⟨(R u91 Z980 91),(R u37 Z1959 37),Z3188,(R u91 Z980 91)⟩,⟨Z1219,(R u106 Z2261 106),Z3557,Z1219⟩⟩,⟨⟨(R u78 Z290 78),(R u78 Z1529 78),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z4031 u20 20)⟩,⟨(R u79 Z757 79),(R u106 Z1756 106),(R u120 Z2908 120),Z4148⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2009,(R Z3258 u123 123),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u121 Z1268 121),(R (R Z2352 u14 14) u42 42),Z3666,(R u121 Z1268 121)⟩⟩,⟨⟨Z406,Z1562,(R u120 Z2678 120),Z4066⟩,⟨(R u79 Z813 79),(R u36 Z1819 36),(R u121 Z2944 121),(R u79 Z813 79)⟩,⟨(R u85 Z1103 85),(R Z2086 u42 42),Z3306,(R u85 Z1103 85)⟩,⟨(R Z1338 u122 122),Z2414,Z3813,(R Z1338 u122 122)⟩⟩,⟨⟨Z512,(R u91 Z1597 91),Z2753,Z4089⟩,⟨Z924,(R u101 Z1896 101),(R u121 Z3137 121),Z924⟩,⟨(R u85 Z1156 85),Z2183,Z3491,(R u85 Z1156 85)⟩,⟨(R u91 Z1425 91),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3905 u8 8),(R u91 Z1425 91)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1500,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4013⟩,⟨(R u78 Z698 78),(R u37 (R u1 Z1666 1) 37),(R u120 Z2840 120),Z4134⟩,⟨Z1019,(R u37 Z1970 37),(R (R Z3209 u110 110) u122 122),Z1019⟩,⟨(R u120 Z1223 120),(R u37 Z2281 37),Z3603,(R u120 Z1223 120)⟩⟩,⟨⟨(R u79 Z334 79),Z1537,Z2626,Z4036⟩,⟨(R u79 Z772 79),(R u36 Z1770 36),(R u57 Z2923 57),Z4153⟩,⟨(R u85 Z1066 85),(R (R Z2035 u8 8) u56 56),(R Z3263 u123 123),(R u85 Z1066 85)⟩,⟨(R u121 Z1280 121),Z2383,Z3701,(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z434 65),(R u79 Z1582 79),(R u120 Z2686 120),Z4072⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z3097,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1108 85),(R u121 Z2102 121),Z3313,(R u85 Z1108 85)⟩,⟨(R u91 Z1372 91),(R u79 Z2418 79),Z3821,(R u91 Z1372 91)⟩⟩,⟨⟨(R u79 Z551 79),Z1609,(R Z2777 u56 56),Z4093⟩,⟨Z929,(R u37 Z1907 37),(R u121 Z3150 121),Z929⟩,⟨(R u85 Z1168 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3501,(R u85 Z1168 85)⟩,⟨(R Z1446 u76 76),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3911 u8 8),(R Z1446 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1511,Z2583,(R Z4020 u20 20)⟩,⟨(R (R u78 Z719 78) u110 110),(R u101 (R u65 Z1692 65) 101),Z2858,Z4139⟩,⟨(R Z1039 u68 68),(R Z1983 u167 167),Z3226,(R Z1039 u68 68)⟩,⟨(R u120 Z1227 120),(R Z2299 u173 173),Z3611,(R u120 Z1227 120)⟩⟩,⟨⟨(R u79 Z346 79),Z1541,(R Z2641 u123 123),Z4042⟩,⟨(R u79 Z776 79),(R Z1791 u3 3),(R u57 Z2927 57),Z4159⟩,⟨Z1076,(R u120 Z2051 120),Z3294,Z1076⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2390,Z3745,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u12 Z462 12),(R u91 Z1586 91),(R u37 (R u21 Z2710 21) 37),Z4077⟩,⟨Z883,(R u37 Z1879 37),(R (R Z3102 u122 122) u123 123),Z883⟩,⟨(R u85 Z1112 85),(R u106 Z2158 106),Z3323,(R u85 Z1112 85)⟩,⟨(R (R u91 Z1389 91) u123 123),Z2425,Z3854,(R (R u91 Z1389 91) u123 123)⟩⟩,⟨⟨(R u91 (R u79 Z557 79) 91),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2793 120),Z4100⟩,⟨Z936,(R u37 Z1913 37),Z3167,Z936⟩,⟨Z1182,Z2214,Z3517,Z1182⟩,⟨(R u21 Z1456 21),(R Z2484 u110 110),(R Z3917 u8 8),(R u21 Z1456 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
