import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s2610296 : Store4 := (node (node (node (node (node (lf 57349) (lf 3288719377) (lf 68725718605909) (lf 3227943)) (node (lf 918828891648401540) (lf 16845856923) (lf 1859683) (lf 9663873040)) (node (lf 14966546575) (lf 98531217821735768159698950) (lf 13503516619794991923246) (lf 123157382692916)) (node (lf 468400752277372964) (lf 14966972559) (lf 68727664771132) (lf 468400752277372964))) (node (node (lf 1409359877) (lf 1482931) (lf 1826911) (lf 3244349)) (node (lf 7674638256168252833928) (lf 16980091061) (lf 495452590436827174) (lf 11274616856)) (node (lf 1843361) (lf 647245) (lf 17248919729) (lf 1925187)) (node (lf 483373) (lf 1728595) (lf 1153061709118554334) (lf 483373))) (node (node (lf 1543577607) (lf 103916265447573) (lf 15101321431) (lf 3342667)) (node (lf 10182836929063844724740) (lf 4228259873) (lf 15638257833) (lf 12080930868)) (node (lf 10773132750418740527108) (lf 1053962173398220994) (lf 2056403) (lf 123159664394326)) (node (lf 7315234853) (lf 52232641372183) (lf 3187075) (lf 7315234853))) (node (node (lf 2751537159) (lf 16711622837) (lf 53332622934048) (lf 3309923)) (node (lf 17593863929864) (lf 1859779) (lf 2056427) (lf 98967321215016)) (node (lf 56628003266567) (lf 1695823) (lf 8389615675) (lf 138553901154406)) (node (lf 7449468967) (lf 6376104027) (lf 3277079) (lf 7449468967)))) (node (node (node (lf 548883) (lf 11215841098488869093392) (lf 68725718556749) (lf 3162411)) (node (lf 13892722831) (lf 8389107771) (lf 129757943185572) (lf 13087408144)) (node (lf 122056529363086) (lf 963883583311200390) (lf 16040911023) (lf 136351522422836)) (node (lf 97318121824421) (lf 6510223439) (lf 1153060609606910140) (lf 97318121824421))) (node (node (lf 4630683653) (lf 1466515) (lf 69825498701911) (lf 3309887)) (node (lf 3422740499) (lf 8523341883) (lf 1071984270166999238) (lf 688152)) (node (lf 303139) (lf 745551) (lf 1071986469257216176) (lf 16912449603)) (node (lf 1433773) (lf 6107619411) (lf 1148555359906676926) (lf 1433773))) (node (node (lf 4764917767) (lf 846777897163571348) (lf 140202699612375) (lf 3178845)) (node (lf 12147925125) (lf 4161241120) (lf 2040041) (lf 688163)) (node (lf 99517145063557) (lf 7315529805) (lf 1728691) (lf 136353804124246)) (node (lf 15906250925) (lf 51682885550102) (lf 3252619) (lf 15906250925))) (node (node (lf 1677860873) (lf 4228358203) (lf 141302345490649) (lf 3244397)) (node (lf 1794203) (lf 46734412128261) (lf 1941709) (lf 117659019165736)) (node (lf 11745435815) (lf 6375989319) (lf 17114833147) (lf 16912449643)) (node (lf 11879702695) (lf 6376087579) (lf 3195163) (lf 11879702695)))) (node (node (node (lf 1335429) (lf 11879686313) (lf 139103322218715) (lf 3309867)) (node (lf 927837190414786694) (lf 8389107757) (lf 1892455) (lf 126453501706256)) (node (lf 122058542629006) (lf 4765294601) (lf 140203773452463) (lf 1597524)) (node (lf 101716168319113) (lf 15101206735) (lf 2089087) (lf 101716168319113))) (node (node (lf 13221568645) (lf 33538661834773) (lf 12913153249393756520526) (lf 3293509)) (node (lf 1220629) (lf 17114325179) (lf 1071983720075411622) (lf 876568)) (node (lf 1351843) (lf 1695949) (lf 1007715) (lf 14362001492)) (node (lf 1925295) (lf 14698569875) (lf 141304358969569) (lf 1925295))) (node (node (lf 11208351879) (lf 12819308711) (lf 14967038159) (lf 3342685)) (node (lf 1252013892092182534) (lf 1597507) (lf 1925227) (lf 15436374118)) (node (lf 12148121765) (lf 14027432133) (lf 141303956054201) (lf 15033262176)) (node (lf 15906349229) (lf 122060287959250) (lf 3326211) (lf 15906349229))) (node (node (lf 92918464454789) (lf 3959840795) (lf 123709890961569) (lf 3244399)) (node (lf 14832328853) (lf 1630279) (lf 15906480301) (lf 15771959336)) (node (lf 127004935774343) (lf 6375989263) (lf 17114816699) (lf 138555109113976)) (node (lf 11745419407) (lf 14832853147) (lf 3178789) (lf 11745419407)))) (node (node (node (lf 1597575) (lf 1466419) (lf 15101305037) (lf 3227955)) (node (lf 6493974569610265067656) (lf 139100906021045) (lf 495453140528414790) (lf 138548129792016)) (node (lf 6509830169) (lf 57179973926980) (lf 17248936173) (lf 15033983072)) (node (lf 8560081976655523119240) (lf 123709085556881) (lf 69827176415294) (lf 8560081976655523119240))) (node (node (lf 13221666949) (lf 32988906012692) (lf 140202833862875) (lf 3195211)) (node (lf 29138736029701) (lf 2089151) (lf 7047274537) (lf 17046683672)) (node (lf 1351717) (lf 1695939) (lf 811059) (lf 1925204)) (node (lf 4094042157) (lf 50583239802900) (lf 17249050849) (lf 4094042157))) (node (node (lf 1122313) (lf 12349489318) (lf 53332690051153) (lf 3318163)) (node (lf 18143619751945) (lf 811075) (lf 1007723) (lf 16643981347)) (node (lf 1368103) (lf 15906480325) (lf 136904768684216) (lf 139653010145376)) (node (lf 3288719399) (lf 136904298930391) (lf 3227925) (lf 3288719399))) (node (node (lf 11611021453) (lf 16845873339) (lf 9445746397716005191840) (lf 3252619)) (node (lf 990895282853200020) (lf 5839052807) (lf 139104127393965) (lf 12080144436)) (node (lf 8486285992611741450374) (lf 14966972615) (lf 68727731888189) (lf 8486285992611741450374)) (node (lf 16040452239) (lf 9224371956933029675162) (lf 3309861) (lf 16040452239))))) (node (node (node (node (lf 155653) (lf 3288703017) (lf 53332555767885) (lf 3260711)) (node (lf 1216014783430647814) (lf 9224227824150620029082) (lf 13060772241828601151522) (lf 10939924496)) (node (lf 14966841499) (lf 127008023109831) (lf 13503584176538449985582) (lf 126455917625396)) (node (lf 468396903785332744) (lf 16040714383) (lf 68726725247036) (lf 468396903785332744))) (node (node (lf 2483101701) (lf 12550840499) (lf 53332690034775) (lf 3277117)) (node (lf 1543675923) (lf 16980091053) (lf 128108608413863) (lf 12080021528)) (node (lf 15100813457) (lf 745549) (lf 17248886961) (lf 1597547)) (node (lf 483375) (lf 5839167571) (lf 1153061709118554302) (lf 483375))) (node (node (lf 2617319431) (lf 101716973625493) (lf 140202833862863) (lf 3178833)) (node (lf 10182981044251920580612) (lf 4094042145) (lf 16712016103) (lf 1597475)) (node (lf 99517413531813) (lf 1679437) (lf 2056371) (lf 126458199326806)) (node (lf 7315365933) (lf 51682885648454) (lf 3195139) (lf 7315365933))) (node (node (lf 22541666164741) (lf 16711622825) (lf 53332622835744) (lf 3342691)) (node (lf 155037179535378) (lf 1613893) (lf 1941613) (lf 11274838056)) (node (lf 10846892702916925472774) (lf 5436465223) (lf 8523833435) (lf 139653412798566)) (node (lf 4228243471) (lf 8255152219) (lf 3293463) (lf 4228243471)))) (node (node (node (lf 9518817198302440767492) (lf 11879702697) (lf 12839366271999406669900) (lf 3195179)) (node (lf 11745222791) (lf 68723570860085) (lf 127558517031076) (lf 9664364560)) (node (lf 122058542678170) (lf 1035941177349128326) (lf 17114718415) (lf 138550545711156)) (node (lf 101716168335525) (lf 6510223437) (lf 1153060609606779068) (lf 101716168335525))) (node (node (lf 4630814725) (lf 12550824083) (lf 69825498701903) (lf 3350935)) (node (lf 14161191059) (lf 8523341871) (lf 1071984270166999206) (lf 14362001432)) (node (lf 319523) (lf 876623) (lf 1153052362329948336) (lf 16913031292)) (node (lf 1417379) (lf 5839151123) (lf 17249067261) (lf 1417379))) (node (node (lf 4765048839) (lf 828761849185206420) (lf 14967070935) (lf 3195229)) (node (lf 98966046916740) (lf 34088887386144) (lf 1908905) (lf 1335380)) (node (lf 12148088997) (lf 6241755205) (lf 137454121795762) (lf 138552827412566)) (node (lf 12684992677) (lf 119311441748167) (lf 3260675) (lf 12684992677))) (node (node (lf 2751602697) (lf 4094124083) (lf 141302345490641) (lf 3309933)) (node (lf 10805797013) (lf 11953868503918561476612) (lf 1941677) (lf 123156577386536)) (node (lf 127005338443943) (lf 7449731143) (lf 16980599003) (lf 16913358972)) (node (lf 12819243183) (lf 4501428942933745877018) (lf 3178785) (lf 12819243183)))) (node (node (node (lf 1597573) (lf 11879686289) (lf 15101305051) (lf 3326251)) (node (lf 1771031555610981269512) (lf 68723570810925) (lf 61029808365639) (lf 9664552976)) (node (lf 1318945) (lf 7047012361) (lf 131407143362735) (lf 14362001475)) (node (lf 128105521225897) (lf 123709085573265) (lf 69826438225983) (lf 128105521225897))) (node (node (lf 11074117765) (lf 29140480991253) (lf 12913288357932669026382) (lf 3342661)) (node (lf 29138736029715) (lf 17114325179) (lf 1908841) (lf 1925144)) (node (lf 1368227) (lf 1679555) (lf 1007699) (lf 15033172052)) (node (lf 1053944579064430754) (lf 981902380672499858) (lf 17249067233) (lf 1053944579064430754))) (node (node (lf 13355835527) (lf 12819259559) (lf 17114587351) (lf 3211615)) (node (lf 1252047976952643590) (lf 565315) (lf 893035) (lf 1925155)) (node (lf 11611185285) (lf 14832771277) (lf 140754200363224) (lf 15772418144)) (node (lf 15906218125) (lf 118761685926086) (lf 3350935) (lf 15906218125))) (node (node (lf 92368171745412) (lf 4501284810151336230938) (lf 141302345441489) (lf 3285391)) (node (lf 12684845197) (lf 5839118407) (lf 16980484301) (lf 136350717116456)) (node (lf 11745419399) (lf 7449731087) (lf 16846119099) (lf 139654620758136)) (node (lf 16040452263) (lf 14967070931) (lf 3195173) (lf 16040452263)))) (node (node (node (lf 1335443) (lf 3959857203) (lf 16980386013) (lf 3277107)) (node (lf 7674566190327676371080) (lf 16980091067) (lf 495453140528414758) (lf 139647641436176)) (node (lf 6509830161) (lf 57179302821896) (lf 16040960209) (lf 15435874371)) (node (lf 8560118009301034123400) (lf 14027432081) (lf 69826371108926) (lf 8560118009301034123400))) (node (node (lf 13221798021) (lf 29140413874196) (lf 15101321435) (lf 3244363)) (node (lf 46730922074117) (lf 17114325167) (lf 8121032745) (lf 11274616867)) (node (lf 29140078370853) (lf 1794255) (lf 679987) (lf 16643981396)) (node (lf 7315267629) (lf 46734747664404) (lf 17249018081) (lf 7315267629))) (node (node (lf 1140924423) (lf 12752191654) (lf 53332690051105) (lf 3342687)) (node (lf 17593863946260) (lf 1614019) (lf 1941739) (lf 16644333688)) (node (lf 25841275035655) (lf 13758931085) (lf 2056315) (lf 15435915366)) (node (lf 4228259887) (lf 15034163414) (lf 3277077) (lf 4228259887))) (node (node (lf 13758505101) (lf 12819325083) (lf 9445746397716005126304) (lf 3187075)) (node (lf 990895282853200012) (lf 6912794631) (lf 1957999) (lf 13087703092)) (node (lf 1384489) (lf 16040714439) (lf 68726792364093) (lf 1384489)) (node (lf 8781505959783715618958) (lf 1810525) (lf 3326245) (lf 8781505959783715618958))))) (node (node (node (node (lf 155655) (lf 3288702993) (lf 68725987057749) (lf 3309863)) (node (lf 9731956871) (lf 1548349) (lf 1892579) (lf 92368640737296)) (node (lf 14966841487) (lf 118211393151111) (lf 17114718439) (lf 12080472116)) (node (lf 468400752277372936) (lf 8781650092566125265038) (lf 139104127525053) (lf 468400752277372936))) (node (node (lf 4630585349) (lf 12148170899) (lf 69825498701915) (lf 3211583)) (node (lf 3422724115) (lf 1135011022429913260) (lf 127008828350631) (lf 548888)) (node (lf 15100813457) (lf 876621) (lf 1153052362330144976) (lf 16643981379)) (node (lf 876603) (lf 6107603027) (lf 1153061709118423230) (lf 876603))) (node (node (lf 4764803079) (lf 103915996881045) (lf 15101321423) (lf 3211601)) (node (lf 10182981059645083369476) (lf 34088887386144) (lf 15638257833) (lf 1335363)) (node (lf 95119098552453) (lf 5436448837) (lf 1859795) (lf 14362173526)) (node (lf 11879686309) (lf 51682885648406) (lf 3219847) (lf 11879686309))) (node (node (lf 1677795333) (lf 136351858458792) (lf 53332488618016) (lf 3178861)) (node (lf 1269907) (lf 5704884293) (lf 1639370194860736556) (lf 13087604776)) (node (lf 10847144904496058220550) (lf 6376005711) (lf 8523833403) (lf 16643981419)) (node (lf 7449600047) (lf 6376087635) (lf 3326231) (lf 7449600047)))) (node (node (node (lf 1106053) (lf 11879702673) (lf 12839492374438441861196) (lf 3244331)) (node (lf 13892706439) (lf 4094074925) (lf 129757540286628) (lf 117657408552976)) (node (lf 999903581619568782) (lf 5436399685) (lf 17114718383) (lf 139650057355316)) (node (lf 128104984289447) (lf 6510223377) (lf 1139548160517701820) (lf 128104984289447))) (node (node (lf 10000343173) (lf 1482805) (lf 69825364451415) (lf 3178821)) (node (lf 14161240211) (lf 1432213954964701230) (lf 1044962122311188646) (lf 15033171992)) (node (lf 417827) (lf 876635) (lf 1153052362061512880) (lf 17046683715)) (node (lf 1532077) (lf 14698602707) (lf 141304359002337) (lf 1532077))) (node (node (lf 11208302727) (lf 846776247694688404) (lf 17114587355) (lf 3277149)) (node (lf 47830433718291) (lf 4161142816) (lf 16712016041) (lf 14362632278)) (node (lf 11342749829) (lf 7315497029) (lf 2039929) (lf 139652339056726)) (node (lf 11611185293) (lf 122610110881991) (lf 3293443) (lf 11611185293))) (node (node (lf 2751668233) (lf 8254890043) (lf 123709890961617) (lf 3342701)) (node (lf 12684894363) (lf 13758931077) (lf 16980484301) (lf 126455112319016)) (node (lf 11342766215) (lf 5302181903) (lf 16980598971) (lf 17046683755)) (node (lf 16040468655) (lf 14967087323) (lf 3293473) (lf 16040468655)))) (node (node (node (lf 1204359) (lf 11879653521) (lf 16980353243) (lf 3178801)) (node (lf 2951695242168969052168) (lf 11658900734477227950124) (lf 61029808365607) (lf 15771762704)) (node (lf 2214797329) (lf 5436383241) (lf 140203773255855) (lf 14362894422)) (node (lf 6789194545579406164104) (lf 14027448465) (lf 69827176546398) (lf 6789194545579406164104))) (node (node (lf 13221601413) (lf 33538661720085) (lf 12913288357382577635406) (lf 3227975)) (node (lf 46730922074131) (lf 1564847) (lf 8121032807) (lf 16643981336)) (node (lf 1466531) (lf 1794253) (lf 1007667) (lf 15435874388)) (node (lf 1417261) (lf 51132995510293) (lf 17249050873) (lf 1417261))) (node (node (lf 13356032135) (lf 104465954128038) (lf 17114587343) (lf 3244383)) (node (lf 18143619768341) (lf 581699) (lf 909419) (lf 1335403)) (node (lf 12148056197) (lf 15906513101) (lf 140754200363192) (lf 136354475212896)) (node (lf 8707709976289488437388) (lf 122060287959238) (lf 3244303) (lf 8707709976289488437388))) (node (node (lf 9731940485) (lf 12819341499) (lf 9445746397716005191888) (lf 3309935)) (node (lf 846764701211852940) (lf 6912860231) (lf 16980484269) (lf 138549740404776)) (node (lf 15503581351) (lf 4058707078566841466894) (lf 9372081034554964132026) (lf 139654889193596)) (node (lf 12819226767) (lf 16846151899) (lf 3227941) (lf 12819226767)))) (node (node (node (lf 1597587) (lf 3557187603) (lf 16980353229) (lf 3309875)) (node (lf 7674638256168252850316) (lf 12685058221) (lf 468430992672604198) (lf 286744)) (node (lf 1297089471455625232) (lf 57179973926920) (lf 16040960177) (lf 15436636262)) (node (lf 8560118009301034107016) (lf 15101206673) (lf 141304358756543) (lf 8560118009301034107016))) (node (node (lf 7231862348606289805445) (lf 32988905898004) (lf 123710025162959) (lf 3260747)) (node (lf 46732801155093) (lf 4228358193) (lf 1908967) (lf 11275624488)) (node (lf 29139809902597) (lf 1794243) (lf 67076786634802) (lf 16912449620)) (node (lf 4094009381) (lf 50583239688212) (lf 1157564759124410592) (lf 4094009381))) (node (node (lf 22541666164743) (lf 12752142502) (lf 53332689952801) (lf 3162467)) (node (lf 13745371906056) (lf 1630403) (lf 1958123) (lf 16912769148)) (node (lf 56628003282983) (lf 15906611405) (lf 8523849851) (lf 15772467302)) (node (lf 7449485359) (lf 16644776150) (lf 3211543) (lf 7449485359))) (node (node (lf 13758472325) (lf 16845889723) (lf 9445746397715736690848) (lf 3219847)) (node (lf 990895282853150860) (lf 56630687948871) (lf 69826438291535) (lf 12080283700)) (node (lf 26940786663433) (lf 13893165199) (lf 68727664902236) (lf 26940786663433)) (node (lf 1450033) (lf 53332555817045) (lf 3162407) (lf 1450033))))) (node (node (node (node (lf 548871) (lf 3288670225) (lf 68725987057741) (lf 3326247)) (node (lf 11745239183) (lf 4094124085) (lf 129757943185604) (lf 98965710602256)) (node (lf 104464343318670) (lf 127008023044231) (lf 16040911055) (lf 15772057652)) (node (lf 468400752277356552) (lf 1712209) (lf 1153060609606910172) (lf 468400752277356552))) (node (node (lf 2483200005) (lf 1532083) (lf 53332690001999) (lf 3277119)) (node (lf 1812127763) (lf 1564735) (lf 131407143297191) (lf 1597464)) (node (lf 1335331) (lf 647235) (lf 1153052362330144944) (lf 16644595832)) (node (lf 10994736881380318609442) (lf 5704933395) (lf 1153061708313116862) (lf 10994736881380318609442))) (node (node (lf 2617434119) (lf 846777897163571364) (lf 17114603743) (lf 3293521)) (node (lf 12147925139) (lf 4161241136) (lf 136904835915945) (lf 1597603)) (node (lf 11611218085) (lf 6241787981) (lf 1859763) (lf 15772336214)) (node (lf 12685025453) (lf 47834259308566) (lf 3227907) (lf 12685025453))) (node (node (lf 22541666230281) (lf 1531963) (lf 123710025212121) (lf 3195245)) (node (lf 1532059) (lf 5704818693) (lf 2072813) (lf 11274977320)) (node (lf 10847144907794593103878) (lf 7449747535) (lf 114248139091603012690067514) (lf 16644923512)) (node (lf 4058562945784431820814) (lf 8255168603) (lf 3162395) (lf 4058562945784431820814)))) (node (node (node (lf 1204357) (lf 97318390276241) (lf 12839492372788973043788) (lf 3260715)) (node (lf 13892968591) (lf 8389107765) (lf 129757942939812) (lf 123154966773776)) (node (lf 122058542678158) (lf 7047012421) (lf 16040714415) (lf 688195)) (node (lf 101716168335497) (lf 12396644407632502292496) (lf 1153060608667254972) (lf 101716168335497))) (node (node (lf 11074084997) (lf 33538661834789) (lf 69825364418639) (lf 3227973)) (node (lf 945853788618653843) (lf 1564859) (lf 1071984270166769830) (lf 15435874328)) (node (lf 811043) (lf 12175328519692063703106) (lf 1153051262549885104) (lf 17047249022)) (node (lf 1925293) (lf 14430134419) (lf 17249067257) (lf 1925293))) (node (node (lf 13355786375) (lf 12416606375) (lf 140202699579599) (lf 3293533)) (node (lf 47830433718279) (lf 4026925088) (lf 16712016041) (lf 15033720928)) (node (lf 99517413499013) (lf 7315628109) (lf 141303956185273) (lf 126458870415456)) (node (lf 15906218149) (lf 999917878962176198) (lf 3318163) (lf 15906218149))) (node (node (lf 92918464454791) (lf 4228341811) (lf 141302345474265) (lf 3211631)) (node (lf 10403094669) (lf 112163408068740) (lf 16980484269) (lf 11275165736)) (node (lf 15503532199) (lf 7449862223) (lf 17114816731) (lf 17047576702)) (node (lf 12819226791) (lf 14832853203) (lf 3326241) (lf 12819226791)))) (node (node (node (lf 1335431) (lf 797232803100295312) (lf 139103322218701) (lf 3211569)) (node (lf 97316511015049) (lf 12685107381) (lf 61029808136231) (lf 136349106503696)) (node (lf 53328528744465) (lf 7046995977) (lf 9372022478413690945710) (lf 15033172035)) (node (lf 8560118009301034123428) (lf 15101206733) (lf 69827176546366) (lf 8560118009301034123428))) (node (node (lf 11074183301) (lf 32988906012708) (lf 123710025195735) (lf 3162443)) (node (lf 46732801122323) (lf 17114325167) (lf 66527500754985) (lf 16912449560)) (node (lf 1859747) (lf 1925325) (lf 811091) (lf 876628)) (node (lf 3288703013) (lf 50583239802948) (lf 141304224751841) (lf 3288703013))) (node (node (lf 891803995215036551) (lf 12752191666) (lf 1843297) (lf 3293535)) (node (lf 13745439023113) (lf 680003) (lf 876643) (lf 1925283)) (node (lf 6641602578041397330052) (lf 14832738501) (lf 140754200232120) (lf 138553498501216)) (node (lf 1433647) (lf 122060220809414) (lf 3178773) (lf 1433647))) (node (node (lf 95117487743109) (lf 12685107355) (lf 8302034753247350751392) (lf 3342703)) (node (lf 990879889287708812) (lf 6912925767) (lf 15906480301) (lf 139649252048936)) (node (lf 15503515783) (lf 14027448519) (lf 2072701) (lf 15503515783)) (node (lf 16040583343) (lf 14698569883) (lf 3260709) (lf 16040583343)))) (node (node (node (lf 873787397950718084) (lf 11289668610479358230546) (lf 1135030266232520908) (lf 3326259)) (node (lf 7674638256168252850312) (lf 139100905971885) (lf 495453140528185382) (lf 1335320)) (node (lf 1319057) (lf 57179973910536) (lf 17248936113) (lf 876611)) (node (lf 385069) (lf 1008921229322190992) (lf 140203773386943) (lf 385069))) (node (node (lf 1105927) (lf 103916265447589) (lf 140202833862871) (lf 3293515)) (node (lf 46732801122309) (lf 4228358177) (lf 16712016103) (lf 12080021539)) (node (lf 10773096719422698307588) (lf 1925339) (lf 2056419) (lf 17046683732)) (node (lf 3020201997) (lf 1761367) (lf 3162371) (lf 3020201997))) (node (node (lf 1677795335) (lf 12416622761) (lf 53332622934096) (lf 3228003)) (node (lf 17593863946248) (lf 1728707) (lf 1925347) (lf 17046986878)) (node (lf 56627600613383) (lf 8707854109071898083468) (lf 8389615707) (lf 136354877866086)) (node (lf 4228243495) (lf 16644833497) (lf 3227927) (lf 4228243495))) (node (node (lf 13758734477) (lf 12550824091) (lf 9445746396616225063072) (lf 3309947)) (node (lf 12819062927) (lf 56630687883271) (lf 69826438291503) (lf 117659824472116)) (node (lf 26940786647049) (lf 16040845519) (lf 68727664902204) (lf 26940786647049)) (node (lf 3288719401) (lf 68725987057755) (lf 3211559) (lf 3288719401))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf0a2b3c4d90acd 0x88412b477785ee 0x1dee2ae85988ef3 0x3d23bec3a30789) (w 0xeda3bfc1cb039a 0x16623c0c57d0a66 0x2f411c47838a66 0x1e1e17b83c88f0b)) (q (w 0x161a3c4c5470955 0x10ec1a0478b89ce 0x15a42c3478d888a 0x1e461d183b88f1f) (w 0x1c2a301c6730c05 0x139c39e479389ce 0x1e3e273878e8f2b 0xf0a3cbc67d0c71))) (q (q (w 0xae412d47998746 0x1e7615c82568f37 0x16523cfc44107a1 0x16223d0c3c30a66) (w 0x8843ce47a38ad2 0x17a633e85e88f4b 0x177406847a78ca6 0x1eae273858e8f53)) (q (w 0x18fa2e7c5cf0bc5 0x69c19786110cb2 0x1eb60b682588bc7 0xdb61b683730f41) (w 0x162a1b9c2a704ad 0x184a3d0c3fb050a 0x162a309c1a70ba6 0x19e42ef47af8542)))) (q (q (q (w 0x17962e985e48bbf 0x1c9e36d8727003d 0x10743d8c4ed0b1d 0x1ed61d183ba8f67) (w 0x96a3dbc2a10491 0xac40d947b982d2 0x1eee2b185988563 0x9623dec4e70a49)) (q (w 0x15ac1fc47bf8a92 0x1f0e20a83408f83 0x69a3e2c53b0775 0x106c3d746118c22) (w 0x1f261bd85168f8f 0x1f2e099813504b1 0x12223dbc2210f6d 0x15742c047cd89c6))) (q (q (w 0xd441aa84868f9f 0x1f4e13086a28fa3 0x152a3eac28f0f9d 0x14ec11c47d78ae6) (w 0x1f6e14785808fb3 0x1f7619787970cdd 0x1f8615587df8a02 0x169a3f1c4290785)) (q (w 0x15a42d047e584a2 0x1fa603586808fcf 0x18343f5c6790b8d 0xb8c24347ed8016) (w 0x170431682ea8fdf 0x18b61ff832f0c6e 0xa6614c829f0365 0xcbc00587eb0c75))))) (q (q (q (q (w 0x1fc6271857e8fd7 0x2c2e185c50f51 0x95c13e85748b8b 0x15d23f9c2290a96) (w 0xa3c2bf47f58502 0x1fe6110824a8fef 0xeda3fdc3a30fc5 0x3a41fc47fd85c6)) (q (w 0x3a420a83f88fff 0x200e27984889003 0xa6e14d82a30365 0x12223e1c41d0f85) (w 0x174c2e848058296 0x174e11280ae8ba3 0x15f2403c0b10779 0x156c2be47cd8f9a))) (q (q (w 0x138c2be48098a96 0xabc0e581b29017 0x8843bc824b0492 0x203e063801e901b) (w 0x1f4c11082490192 0x2046142828f0d46 0xeda409c2270a95 0x14cc27187ef8fde)) (q (w 0xb7440885810b06 0x129425180550266 0x204635486b7080a 0x89c0d948158b6a) (w 0x20662ae857c902f 0x15b41a084f90365 0xa6c2c7858b0ad6 0xf6c2a947c38f86)))) (q (q (q (w 0x205425184571037 0x1f4c2aa481d877e 0x1ada40fc8150946 0x2086359828f0f86) (w 0x15ac35b84050af9 0x149c1aa84e30682 0x208e2ad86b30a5a 0x208c412c1fd059d)) (q (w 0x5d441086a9094e 0xb740998303103e 0xf2c2aa824f0a96 0x1aac25188150aa6) (w 0x1fd240fc4a5103a 0x44c08587c301d2 0x944127854b103e 0x15541e583cd02ea))) (q (q (w 0x128c09982dd0aa6 0xc0c40a86b3094a 0x1aaa3e1c81d0d56 0x16841e684210f32) (w 0x204417885690aa6 0x128c35488150f86 0x4642304799894e 0x1fd616e83088f87)) (q (w 0x149c1bb84f10681 0x1492408c2dd0a5a 0x168240ac52d0392 0xf342a9481d879a) (w 0x46416443cd8b4e 0xf32410c28f103f 0xb221e6c55504a2 0xde43f24823851e)))))) (q (q (q (q (q (w 0xb741e685550612 0x47c04f47e580aa 0x128c25387e4904f 0x15c62b881b28fcb) (w 0x149a414c28f059d 0x46441481fd0fe2 0x128c13086fd051e 0x1e6439f855d094e)) (q (w 0x128c2aa482b8fca 0x171c005482b9056 0x4e43e645c78b92 0xa3c11c823d0a6a) (w 0x2f425284a3080a 0x1f3641585c98f32 0x15d2416c11901c1 0x1c1c0ab8335035a))) (q (q (w 0x93c13082ef0a96 0x138c24484870076 0x15dc099855d0afa 0x20bc130870c905f) (w 0x39c085482f880a 0xf6c1e5882e9063 0x129422b82dd0aa6 0x1f94415816f0f9a)) (q (w 0x1f3625185550946 0x20ae01d835105dd 0x1f5a417c4890a52 0x6cc1a08833875a) (w 0x20d626d84eb09d2 0x20d4417c82f090d 0x20de0998175049e 0x9840e2803b02ad)))) (q (q (q (w 0x20dc2908489090e 0x184c33b45218266 0x128c16e8520906f 0x1f3418184a5094e) (w 0xd342be452182de 0x170433284e49073 0x203a41dc32f0c6e 0x205c12b480f806e)) (q (w 0x20d241ec13302ea 0x4cc0ba883d04a6 0x1fca129c4db09d6 0x7c1778335066e) (w 0x1fce24384890076 0x15641e5825384a6 0x128c02a813305ba 0x16442bb8303094a))) (q (q (w 0x20fe1108246906b 0x1fca290c5211069 0x1fce16e85590796 0x69a41ac2a70b2d) (w 0x1b418e47ed8fda 0x210e0a8883e9083 0x15409982610fe5 0x211613087f88fe7)) (q (w 0x20223f9c5af0fe5 0x55400f83af044a 0x138c02a813305ba 0x211e1c684649013) (w 0xd6417780391089 0xb743f988090916 0x14d411c47f38aee 0x1f6c14780bd1013))))) (q (q (q (q (w 0x2112424c6e1108b 0x16bc386484b880a 0x128c29087f31096 0x1f342028799094a) (w 0x183630681a68a43 0x1fce1dc85330af9 0xcba426c06d0635 0xa5c0d9463b8c76)) (q (w 0x14cc2c04297853a 0x1dd2428c3b7109f 0x154a429c5af0b6a 0x204a40ec569103a) (w 0x20540f481b30ada 0x1ffa42ac1330a5a 0xf323ffc56f089a 0x129c251877510a6))) (q (q (w 0x215e2738488879b 0x2154273882b090d 0x20741e5876f10ae 0xb741e688530aa6) (w 0xf3625284a70946 0x163c11f81cb02ad 0x121c01d82ef06ae 0x152a40ec18b0266)) (q (w 0x13cc1a0856b049e 0x155416e881d09b6 0x129425185530796 0x2f4070481d8606) (w 0x20762da881c9057 0x8ea42cc02f00e5 0x1e40ea485b817a 0x217e401834090bb)))) (q (q (q (w 0x1a12430c261107d 0x217a431c06d00d2 0x9843bc485f8ad6 0x219e27a848890cb) (w 0x163a434c2e30775 0x21541a98811038e 0x138442f481189f2 0x215616e824f0a96)) (q (w 0x215442fc5b50aa9 0x215618184a50946 0x21541e585b50aa5 0x14d42cc48558946) (w 0x207640e885490d7 0x2a42ac403076d 0x1c2a2dfc5c10b7e 0x170603682611056))) (q (q (w 0x15641e5813304a5 0x4640b786f50b82 0x1294251805505ba 0x20741e685910606) (w 0x922129c7990a42 0x98414b8861101e 0xf6c2ac43cd8442 0x1dd442985a68a43)) (q (w 0xbc41e187e30842 0x1d2c1d18251094e 0x128c22b852104a6 0x2f43c845c184a6) (w 0x9843ce480f880a 0x13842b8481d8442 0x214e20284608ae3 0x1c341e6c1750799))))))) (q (q (q (q (q (q (w 0x4cc16e85af0ede 0xe8c17887e300aa 0x4a4096885a90db 0x21b6407886c90df) (w 0x15409982dd0799 0x21b42e486ff0e8e 0x1e6412985c10f9a 0xf3609983cc8b83)) (q (w 0x17022e4c0e90681 0x15a42d145c18b6a 0x94c2e0881a90db 0x20da129c4a308ae) (w 0x16640f285010552 0x2e407045c18b2a 0xd0440881b2906f 0xf2c2a5856b0ada))) (q (q (w 0xb7439c83db0606 0x129425384a308ae 0x94c0ba8133049e 0x16d425185550aa6) (w 0x15439c83cc8797 0x16a21e6c25305ba 0xb7441748118572 0x1fc614787f0905f)) (q (w 0x16bc438c73f0aba 0x21cc412882e90e7 0x129c2518119051e 0xf3437e8799094a) (w 0x94c1e5873d0f9a 0xf2e15382c884a7 0x16021e6c0790139 0x179a3ccc2390a6a)))) (q (q (q (w 0x62424445e78cf6 0x1f36109809c8313 0x1bda412c38d08c5 0x1182417c6e90852) (w 0x39405748738852 0x21de072810690eb 0x9fe140827f0a95 0xa0619787970ca5)) (q (w 0x9dc1524435886a 0xa960f8809084ef 0x11923cbc207059d 0x5541254879880a) (w 0x21f6130855490f7 0x122c43fc1390479 0x139c3ba828f10d2 0xddc39f80bd0a4a))) (q (q (w 0x1d34184873f0746 0x21f4386855307b2 0xb743f286b90eb2 0x129c25284a300aa) (w 0xdf42e4430984a6 0xb743c6810f0216 0x94c2dd8758894b 0xd6424445c98612)) (q (w 0xddc23b47e58916 0x220e03681849103 0xc2618485af0b91 0x17261e385370931) (w 0x27a442c3d90aad 0x12142564887810e 0x3f2445c4bf1113 0xebc1e9488d80f2))))) (q (q (q (q (w 0x224625f8554911f 0x1232449c4470b49 0x15412c489585c6 0x13f427f85e2912f) (w 0x226e24284aa9133 0x1efc12b81ef02f1 0xc341db489d8a92 0x22862ae8594913f)) (q (w 0x1e3637d87070f19 0x952451c4bf0ab1 0x39c14148a582ea 0x22a6271848c914f) (w 0x12b2455c4e70b11 0x174400548ad809e 0x22be21f83d48ba3 0x22c624284bd0959))) (q (q (w 0x9620e4c1c90919 0xbdc1e348b382ee 0x22de043810e916b 0xac245cc085013d) (w 0x7bc12c42b1856e 0x96a45dc2210ef2 0x9e42a548bd854e 0x96c0f8810e917f)) (q (w 0xac43bc48c1856a 0x23161ce80a09187 0x2032463c55b0b19 0x13242aa480d9176) (w 0x232e24284a89193 0x15c2466c55d0b2d 0x233e2d385a50a1a 0x161c468c53f0919)))) (q (q (q (w 0x6cc15985a491a7 0x14415248d58ae2 0x15d62708574854b 0xc2a28bc4dd0a2d) (w 0xb7c1d9430b85ba 0xbbe16d82ee8767 0x55a0bcc13302f1 0x13743e441578262)) (q (w 0x139626984e48f93 0x58a0b2c12b02c9 0x4ac0b341638256 0x4b6096821e82cf) (w 0xc0210fc2d305d5 0x135428142eb85aa 0x140626a85008603 0x4fa241c4d70905))) (q (q (w 0x4a40a0413f8252 0x129609084a48283 0x22621b6c42f06d9 0x1734005450389aa) (w 0x170e2e1800a8b9b 0x69a005c5cb0015 0x182c0d345cb8c12 0x69e30781a68c13)) (q (w 0x4b2305c6190259 0x1874096460f8c36 0x4b630f812c8c33 0xcba30dc637065d) (w 0x18f4197461d8c72 0x18de31f832e8c3f 0x120a197c641065d 0x198c24146398cbe)))))) (q (q (q (q (q (w 0x18fe33084828c7b 0x159a241c65d0905 0x19ec2fe45678cfe 0x172e33d85ca8bfb) (w 0x120a30dc67b0c35 0x19f42f944838cf6 0x190633e864a8be7 0x170a325c67d0ccd)) (q (w 0x19f430445c38cfa 0x187633e861c8c13 0x17d22ecc6790bb1 0x19e430045f58cf2) (w 0x18be33c862e8c03 0x182a31ac6790c69 0x19e431c460b8cf2 0x17de33985f68c73))) (q (q (w 0x69a005c6730015 0x19cc30f41a78ce6 0x17b632c85ec8c3f 0x191a318c6590c61) (w 0x196432746478cb2 0x195e32c86568c9f 0x18da2e6c6590b99 0x18ac2fd46378cb2)) (q (w 0x181e31586068bf7 0x4b22f7c62b0bdd 0xce400f412d8c56 0xb7e16f801e8673) (w 0x7a16dc2db003d 0x1c8c00f462b8d86 0xb46168801e8cb3 0x7a16ec2dd003d)))) (q (q (q (w 0xccc00f42e185c2 0xcf619e801e8667 0x7a32ec6e5003d 0x1cac00f465f8e22) (w 0x198e397801e8cc3 0x7a333c715003d 0x1a9c00f46738e3a 0x19ee38c801e8cf3)) (q (w 0x7a33ec6fb003d 0x741a0401f8d12 0x19fe3638340803b 0xd02009c0130681) (w 0x1b5c33f40198032 0x18ae093862a8683 0xb4232cc6d50cb1 0x4dc17042d18d8a))) (q (q (w 0x18f6097863c85c3 0x120a31fc12f0c7d 0x4bc31c4483825e 0x18e635e865c825f) (w 0x198232ec6cb0cbd 0x1b7c331465f8dba 0x198e36686668cc3 0x19e2333c6d10ce5)) (q (w 0x1b3c33d46738d3e 0x19ee360867c8cf3 0x96a00fc683003d 0x14e411d467d907a) (w 0x1a0e45485828cff 0x1a2610e821b0fd9 0x1a9e11e8239027a 0x4c00c801d0e4d))))) (q (q (q (q (w 0x5bc25646c38ece 0x13a41cb85248d8f 0x1b9615882568daf 0x149a37dc2f70e05) (w 0xbe42e347118a0a 0x1c561e283c90756 0x1c6611081490495 0x141438ec16f0955)) (q (w 0x165a391c4cb090a 0xdc123472b89f6 0xe9c1d287ea8e5f 0x1f163e282388fd7) (w 0x20f60ae815f0fd9 0x1eea44cc5690b49 0x31c32e47bb884a 0x29e05380e29153))) (q (q (w 0x229a46bc54107a5 0xeb440042238446 0x2ba400c56b0896 0x31c0728225075e) (w 0x34c00585e0815f 0x23661fe83b6844b 0x236e1fe842508c1 0x162a46ec4531131)) (q (w 0x69c31148df8ada 0x2c2ed4623852a 0x238e210859891c3 0x1982472c0750141) (w 0x239e3b780130032 0x37a474c3fb0771 0x15fc3b448eb80da 0x15f2476c4d309b2)))) (q (q (q (w 0x15842c048ef89b2 0x76c0ee859691e3 0xb5c16983b691e7 0x76c0ee859a91eb) (w 0x136426a859691ef 0x23ee110824c91f3 0xc7247ec0470305 0x4e40c148ff85e2)) (q (w 0x190e30d86429203 0x2262481c5ab0fcd 0x16ac44c49058572 0x23be26988ee920f) (w 0x4a609581290305 0x23c2095c1b90b05 0x238406248f18512 0x2426024849c91c3))) (q (q (w 0x242e03180bb01c1 0x2422486c36f0931 0x114c3ba4909808e 0x24460368182921f) (w 0x171c32680b5081d 0x1652489c63b0c3e 0x166248ac4d909aa 0x237248bc2a90aca)) (q (w 0xd9c2ca48dd8b56 0xb2248cc42b08c6 0x28c470491b8552 0x247e01d82da923b) (w 0x60a490c06d01c1 0x13942be4923804e 0x4ae0dd812a924b 0x972493c5050b51)))))))) (q (q (q (q (q (q (q (w 0xa9c2cc492982ee 0x247e098891e9257 0x24a496c42107a9 0x15942cb40838106) (w 0x24be28587e68127 0x24c614f84ef0f45 0x24ce04483950139 0x1e0249ac15904b9)) (q (w 0x20ea3c0c3450692 0x19dc28049378386 0x1e427781d49273 0x1fb614887ec9277) (w 0x246a49ec55f0b01 0x80c308491b8512 0xaac166493f83fe 0x14240ba84aa9283))) (q (q (w 0x4c00c86629287 0xab24a2c747003a 0x14fc2d449478c4e 0x24c415885a49293) (w 0x178a498c5690b56 0xe941db494b922e 0x253e15781b2929b 0xf524a8c56d0b19)) (q (w 0x1d404e495385e2 0x255e3d986c292ab 0xc6a4acc56d0b11 0x56c0c2495b85c6) (w 0x257615d88ce82b7 0x257e21584250c6d 0x258621584250c75 0x239a46cc3a511b1)))) (q (q (q (w 0x1cfa473c76f003a 0x2c43db496388a6 0x259e1bd85a892cb 0x12b24b4c2f107ad) (w 0x2724b5c3d70a8a 0xa44167496d841a 0x25c63e5889c92df 0xb7a397c72f0491)) (q (w 0x21c04e4973875e 0xaec2d14975841a 0xad445249778a1a 0x25e62d78552914b) (w 0xe2418c836908c5 0x243617a890c92f7 0x12624bec4530b51 0x22e24bfc36706c6))) (q (q (w 0x81416748b980de 0x16a427d849a9303 0x260e2c0855b0a62 0x164425483090955) (w 0x261633284e48613 0x163208bc1171049 0x7d4048498789ce 0xcec21d810b0212)) (q (w 0x155e2db855683eb 0x22b24c4c5b90b0d 0x13a424748ad809a 0x263600986389317) (w 0xc2a4c7c4c90ab1 0x26461e983d106f2 0x644c64993875e 0x12d43764995803a))))) (q (q (q (q (w 0x12a412984aa932f 0x2666242848884a7 0x1dda4cdc5af1191 0x1214243499d8746) (w 0x31c31c499f897e 0x268e2da88c89343 0x269625f848504a5 0x17424d3c0bd0771)) (q (w 0xcbc38a80cd019e 0xdb41ba47158c76 0xdd60a8886086db 0x210a430c1e902f1) (w 0x3244d049a9853a 0x26ae21184609343 0x4ac16749ad87fe 0xba41de49af8522))) (q (q (w 0xba630e85c30812 0xf961f083e50771 0xb4c16b80bd0775 0x26ce242854a9363) (w 0x23d24dac55d0a79 0x14342d349b7880a 0x26ee1ce847a9373 0x55412649bd8b72)) (q (w 0x2706047810e937f 0x1f8a4e1c5050b41 0x22024e2c2d705aa 0xb541e34881887a) (w 0x110c2d349c785ae 0x12ec18d49c98a16 0x273616982d51397 0x27324e7c1cf02ad)))) (q (q (q (w 0x11144e049d180da 0x274e4e886e29383 0x169a4eac4470b4d 0x1f1a4ebc50b08aa) (w 0x13cc2c649d98ad2 0xf441bc83d293b7 0x1e7e1ec879e93bb 0x154a4efc2070599)) (q (w 0xc141ea49e18986 0x27963d982ee93c7 0x279e1ec85bb0aa5 0x11e24f4c2ef0915) (w 0x8fc24449eb8242 0x27be2a083d093db 0x27c627383fb0b0d 0x14aa4acc4e712b1))) (q (q (w 0x121424549f383d6 0x1f0621b87c093eb 0x27de16982d50635 0x27e616c82d71369) (w 0xfe24fdc12108f9 0xeb41e843f98826 0x27fe4e2871693fb 0x282500c28f046d)) (q (w 0x1eaa501c39b00f6 0xa844554a058542 0x143c2934a078ad2 0x282620283b68a1f) (w 0x282e1d6844b07a1 0x962506c2a704b9 0x273c2434a0f8452 0xae412e49cf8916)))))) (q (q (q (q (q (w 0x1eaa509c5491423 0x86412e4a158b72 0x161a50cc53d142f 0x286e2b484e70b56) (w 0x8e250ec16f04b1 0xae44834a1f8432 0x24be221892e9443 0x55a511c60102cd)) (q (w 0x12d424c4a25839a 0x14c090810e944f 0xe3c32386049453 0x28b627584889457) (w 0x28be12f814b0ff1 0x2c44d886f913a6 0x1c3c16986a50776 0xa8412649d385ae))) (q (q (w 0x27464e886a49463 0x64009801d0cb9 0xacc1114a338e72 0xf4418389728447) (w 0x1ec07b42b387aa 0xe8c1e349738832 0x28de28284ae946b 0x72c51cc03b02ad)) (q (w 0x14fc2448a3b890e 0x16d427387ab0b0e 0x12740f08162947b 0x12143634a3f8932) (w 0x6cc14d89509483 0x2dc05f85d092a3 0x291620288509487 0x4c00c801d0ce5)))) (q (q (q (w 0xeb43e04a478d66 0xac443647c18822 0x74413a81b29493 0x8e2525c58b0b0e) (w 0xa4c2c046898d12 0xc0c1c083d6949b 0xac2e240918122 0xed411c823d043a)) (q (w 0x17162608a408703 0xa4c11b81c10b05 0x253e0a8894e9483 0x23aa094c06d0251) (w 0xb8c2474a4f8232 0x1b4c093829694a3 0x253a529c2611176 0x294c12386d3024e))) (q (q (w 0x219413088bb0442 0x4a426586ba848f 0x1a724a7c69d0966 0x71c39741298252) (w 0xb40ce82af0366 0x5b4063862b0292 0x49c12c88bb0ef2 0x97c4a782210da6)) (q (w 0x5d444d4127945e 0x18ae2dc87bc8293 0x1b6409384bb0d75 0x4a435d4247848e) (w 0x1552093c247024e 0x5444334129899a 0x1aee282886c848f 0x1552369c34d0631))))) (q (q (q (q (w 0xd6417746d98b5e 0x16a42a083d68f7b 0x1574214859490db 0x253e20287909137) (w 0x126a529c4e50afd 0xc3422f4a55896e 0x29661bd87f494af 0x29763638a5b8956)) (q (w 0x1562184c5050611 0x21bc35f4a5f84c6 0xfec3fe4127824e 0x1ff62dc878a8d7f) (w 0x21be1db83fb130d 0x1a724c3c5ab1155 0x98c0944127824e 0x1a762b1853c8253))) (q (q (w 0x43a3e1c4290f85 0x49c3644a61856a 0xc262618308824f 0x161a364c4c90aa5) (w 0x71c10b4a63883a 0x299e01d82ee94cb 0x163c2448487083a 0x14ba534c8ab0a7e)) (q (w 0x1712535c4ed072e 0xb6431f4a6d8606 0x4be16c812e8c7f 0x120a31ec2d90c79) (w 0x26c4352448385b2 0x1aee2d586ba9363 0x281a38cc25f0e31 0x4944b94a078b56)))) (q (q (q (w 0x264e00a899292e7 0x1e0251ec4c91479 0x100c19747818812 0x106c5024a6f87fa) (w 0x265e25d8996940b 0x60a3f4c06d0fd1 0x1f9a538c15f00ba 0x16cc4dd47e78b5a)) (q (w 0x155613185549377 0x161a539c2130a5d 0x10543d74a7591d2 0x139c5344a778ad6) (w 0x1b406e4a698b6a 0x29ee1ab8a6694f3 0x3341e34a7d8912 0x11e21d5c2f70756))) (q (q (w 0xbdc24c4a7f87ba 0x13bc14f858e9503 0x2a1602181629507 0x2a1e30e86530865) (w 0x20e62048839076d 0xedc2c080290fd9 0x3023f6c1270772 0x2a2609385bf0bae)) (q (w 0x1632545c1b70281 0x10fc1eb4a8d8836 0xe5c20c847a951f 0x2a4e14885809523) (w 0x16524c0c1151301 0x11da54ac563085a 0x10bc2f148e991d2 0x241254bc127085a))))))) (q (q (q (q (q (q (w 0xd1c2304a998b5a 0x49c2e04a9b88c6 0x140e09385028b83 0x20f2353c1270d4d) (w 0x49c2df483d824e 0x2e093800a8b7f 0x1faa2e1c1270b85 0x49c2e847eb824e)) (q (w 0x171e09385c68ba3 0x18422e6c1270b99 0x49c3094611824e 0x1836093860c8c27) (w 0x18222e5c1270b95 0x49c0d34609824e 0x8960938224834f 0x178a4a5c1271295))) (q (q (w 0x49c49f45e3824e 0x188e0938622927f 0x2382489c1271225 0x49c48e48e1824e) (w 0xba609382e8923b 0xe0238ac1270e29 0x49c3444381824e 0x49e0938a428d13)) (q (w 0x290e0fe83870a5d 0x4a254ec4cd14bd 0x187c3264a9f8b6a 0x2a8e2e686109543) (w 0x19c2552c2fb0939 0xdac17c85010b8e 0x12aa553c7770fc6 0x2aa6242816f0982)))) (q (q (q (w 0x14a2555c5170a51 0x58a556c1cf038a 0x155a0b1c60d0c02 0x6433c455787b2) (w 0x2abe3a9801d0026 0x291a558c5d1065d 0xf42559c41d082a 0xbc0cb4ab5875e)) (q (w 0x150c2c34ab78336 0x74c0e880fc9573 0x186c324840a83a7 0x2af60a9848e9577) (w 0x2afe21782f30785 0x251a3d4c5c30f51 0x97c41f4947834e 0x5c418384ac907f))) (q (q (w 0x2b0e0518a889583 0x2b1621384230c75 0x205a563c1dd0a01 0x96c12b881782d2) (w 0x205c3724ac984c6 0xac42d4481784b6 0x2b361728ab09597 0x1622567c2ef0919)) (q (w 0x1222568c4db09c2 0x136c19b848714ce 0x13c3fa4ad389be 0x2b5e25e84aa95ab) (w 0x12c256cc12f0c75 0x13243b344b18fea 0xc7c09c889495b7 0x225626f84db030e))))) (q (q (q (q (w 0x184256ec0bd01b9 0x13844be4adf8516 0x220c378497d89ba 0x1374255815902de) (w 0x12f43ae4ae189be 0x2b9601c82ee95c7 0x2b9e26d84e10b0d 0x28e62448a39090d)) (q (w 0x1492574c12f0a79 0x94c3a985bb073a 0x2bae26f84db09ba 0x7f435984bb15c1) (w 0x85c57587670de2 0x2942570c1b1035e 0x12f45704aeb89b6 0x137c26d880495c3))) (q (q (w 0x137c26e871c900b 0xa3c546876a8e3b 0x1efc1e84a8d8e0e 0x2bbe26e8aa895db) (w 0x85434a4ae195c2 0x1c1a578c7530236 0x88412c4805900a 0xa1c146861295e7)) (q (w 0x2b9e573876a95eb 0xb3257bc5c712c1 0xa442f14af98232 0xfec2028ae695f7) (w 0x137427085a295cf 0x2bf656985230572 0x15f257fc5f50c19 0x224a580c55f0802)))) (q (q (q (w 0xa9c4ea4b038572 0x132456949d589ba 0x2c1e3df83d6960b 0x1bc2584c1130599) (w 0x2c41f24b0b8996 0x20e43838503049a 0x15741478289119a 0xe842c487390ed6)) (q (w 0x1c8426d84e10a92 0x2bf43b78ae10eba 0x2c360de8139050a 0x1acc587c06d030d) (w 0x1c1c110854b161a 0x22ac3b5877b051e 0x1bc425984df09c2 0xb1c1428ad30a46))) (q (q (w 0x2bf657e876f03fa 0x974586c22104c9 0x2c1457e82a7117a 0x8845468af095fb) (w 0x96414284db09c2 0x64c45e82cd058e 0x64e56981fd15fa 0xf5a45ec0b70f51)) (q (w 0x6340c44a8d88a6 0x6260c984df09b6 0x2b3a578c0550615 0x5e40c0800d0272) (w 0xcdc0d8818d0de2 0x5640fe84df09b6 0x2b843ae84b50326 0xcde09c8236831b)))))) (q (q (q (q (q (w 0x2b6c0c6c18d15a5 0x2b9c57583bc959f 0x1374292839d0ea6 0x8b40ab821709b6) (w 0x64c0d88179001a 0x2b3c0d7818915c2 0x212c3b541af817a 0x6bc2dd85b50ea6)) (q (w 0x6be359818d0ece 0x22143598af90ea5 0x2194153826103fa 0x1384110854b0766) (w 0x1d9c0d7870709be 0x6240bc8015031a 0xcfc57081930362 0x6242918ad28313))) (q (q (w 0x15742bf41898e72 0x28fc2e68604831b 0x1ddc29b8a808327 0x6c605e87c4835f) (w 0xb1a165c2850595 0x464167433f850a 0x2b3e029830a910b 0x1d1a470c02911c1)) (q (w 0x1b447f4adb87aa 0x2b8610d823691ff 0x10ac573c4fd0b29 0xb2415385a895d7) (w 0x2bf626e84e1051e 0x16f42318421100a 0x2c1408c84570aee 0xa448e48058d66)))) (q (q (q (w 0xc7c588c2fb123b 0x1b442080df01c2 0x101457e88050de2 0xe1c23184650842) (w 0x1c8426d84dd0a52 0x115c2de81190312 0x1d9c35984b50aee 0x108457e4805960a)) (q (w 0x2bf6359811908c6 0x87a4bec2a712f9 0x33c18d85d10c66 0xe2c4be874705ee) (w 0x37c07080a315fa 0x132c378806d106e 0x1c84147884b0592 0x1d9c35984b50232))) (q (q (w 0x10145884747960a 0x1c842328841063e 0x1b45828767096a 0x2bf6202873892fb) (w 0x184c2af866d1249 0xa9c16681ff0bc6 0x26bc47884210b52 0x13742708afd08c2)) (q (w 0xe2c1c4872109a2 0x1b406f80e112fa 0x20143a384cb0de2 0x115c2de86b30232) (w 0x23fa3a3cb050aee 0x137429484a9070e 0x12ec0c484df09b6 0x1bc425e8b050ece))))) (q (q (q (q (w 0x1acc3a3875d15de 0xbc417b8ada8e8f 0x2c143b384b5063a 0x201438e875c900b) (w 0x11cc1ce869500d2 0x1374294838708d6 0x2532235c18909b6 0x132c23544738802)) (q (w 0x28c551446b8ea6 0xa4402582ab004e 0x61c48d80df01c2 0x4541678883059a) (w 0xe744208695040e 0x12ec39084d1070e 0x1c760368b050ece 0x23cc3aec5cb0cc9))) (q (q (w 0xb3c1a781bb09ca 0x157426887cf0afe 0x125c18d48059236 0x20f415e8029119a) (w 0x23ec09c8183030e 0xa1414782910e0e 0x38405180b1100a 0x1c84268891b01be)) (q (w 0x1b458287670976 0x892402c6b30de2 0x125c0c1483d843a 0xb0424688cd0272) (w 0x210418f889505c6 0x1d9c25d84df09b6 0x187244ac06d160a 0xbd41c7864508e6)))) (q (q (q (w 0x249639084d1061a 0x15fc27e84011075 0x80c16188cd0f9e 0x123409c81870582) (w 0x1e04492831b05c6 0x1c8426f84db09a2 0x2c143b384bb0aba 0x201408a88950e72)) (q (w 0x1acc3b786f100da 0x20162e6893e89bf 0x2b8a321c643071d 0x1bc438e852909be) (w 0x1d4c2d9876f08d6 0x62426d84dd0e8e 0xe7434a446b8d66 0x137e08c81150ea6))) (q (q (w 0x1dbc10389d50599 0x137c1ce871d0d2a 0x62426d84dd0a56 0x101c1b4863a8e3b) (w 0x1d4c232846307fe 0x28c01485c70e3a 0xc7c06f80e10092 0x1c84268884100da)) (q (w 0x137c1c385270966 0x62426d84dd0a56 0x137423585271616 0x11ae359818909b6) (w 0x1184538838b15ed 0x23ec1fd813908ca 0x2f438382a10b1a 0x136c26884e11216))))))))) (q (q (q (q (q (q (q (q (w 0x2c42d5876f0e42 0x12ec06f80e10146 0x1d4c08c86f100da 0x1acc235876b0b72) (w 0x1192383cb050ece 0x1c761c5831f0696 0x1c1e57187070e71 0x118c024802915ed)) (q (w 0x14a41c38841063e 0x384051871d0e0e 0x46403684bb01be 0x16ac2dc876f0ea6) (w 0x1c8426d84d109ba 0x2c143b386b30312 0x1c1e378846b0ed6 0x6f415582350c45))) (q (q (w 0xb34070818704d2 0x134610384d1059e 0x1dbc4ea82cb15a1 0x1a543f4820709a2) (w 0x1bc4235876b073a 0x14ac26f85270966 0x62426d84dd0e0e 0x27c423242cb8d66)) (q (w 0xe1c26f82cb0ea6 0x137427087070a56 0x1dac359818909b6 0x132c569418988d6) (w 0x17c2e186168597 0x622235c20900ca 0xaa404941898596 0x1346036831e8597)))) (q (q (q (w 0x136e2af83e10af9 0x13763be80d50f21 0x137e06680cf0ba1 0x13862b0828b0afd) (w 0x171a34ac25f0ef1 0xb8c3da46b38042 0x187c326840c8de3 0x37a326c42f0c3f)) (q (w 0x187a383c0cf00be 0x100c23247218696 0xd941b483188e73 0xaac15486108e8f) (w 0x43a3b3c95f0ea7 0xe8c41c42a5854a 0x61c09d87528ed7 0x1dbe103806b058e))) (q (q (w 0x126a3f4c36b065d 0x1ac18e48958a62 0x25360af8aa4924b 0x16024bec03105dd) (w 0x8a443a49d5880a 0x277a552c3af10eb 0x132c29449df8236 0x2b4e05f85c695a3)) (q (w 0x2b6e02e80cf01b9 0x2b0a571c04b0309 0x1df41e18aef8092 0xa0a57bc6a50746) (w 0x740728573055e 0x22431c82970366 0x1af41108085010e 0x111c54c4afd8312))))) (q (q (q (q (w 0x2c1601581869533 0x2262585c369078d 0x6f43084b118b5a 0x61c2e681df04d2) (w 0x33c16682cf030a 0xf1a589c0d501ae 0x2c5626f85d105fe 0xbfc0c280411469)) (q (w 0x7c40bc4b1782be 0xae458cc10f00a2 0x1f1a58dc1211422 0x9c41f547c78b72) (w 0x694307853c84e3 0xf8c29e41a589b2 0x2c6e2238b1a87d7 0x10bc1e1836b1141))) (q (q (w 0x1ecc2228994963b 0x16e41508a7714fe 0x10324cac1890242 0xf0c26f83e50ca2) (w 0xeec1a582d3078e 0x103253bc3a30772 0x111c4dd4b1f8652 0xf1c02e8ae29643)) (q (w 0x169a571c4df0ba2 0x141422382b90b66 0xae435d4b238eea 0x10bc5638092964b) (w 0x692593c60d0ea6 0x100447841a589ae 0x24f2594c63b0c1a 0xff431d493d8802)))) (q (q (q (w 0xf0c54d846106c6 0x1bd2595c3a308c6 0x68e0d081a31652 0x9c629a82710c31) (w 0x59a137c26f0c31 0x2ca60c1818703b2 0x29dc32483690c35 0xeec1a583e5081a)) (q (w 0x29ba53bc3a30772 0x116c21380db09be 0x372596c3a30772 0x2cbe26f85d100ba) (w 0xf1c025c04b0305 0x1032598c0cf00ba 0x68430c4b338c92 0x2ca429e8b358282))) (q (q (w 0x1c542ff85f907c6 0x173431e806d05e6 0x33c06684df0b86 0x2cde1a583c305aa) (w 0x2ce62c6855b0b29 0x1d64502c5b91409 0x183259dc2211422 0x61c0ec86010406)) (q (w 0x9401581831652 0x33c48a8917166e 0x2c0d28b36967b 0xf0c16a80cf019a) (w 0x2cfe17b82e7166f 0x1994529c56114a5 0x2d06200861b0bc6 0x2d0e3ba82211421)))))) (q (q (q (q (q (w 0xeea5a2c5610afd 0xf0c11683b9167e 0x59a59fc77d0746 0x2a2c0a08185033e) (w 0x24fc5894b479652 0x33406785cd122e 0x6f415682c49693 0x2a2c0a081a1033e)) (q (w 0x17e417b8b46858b 0x35c2e185cd0bfe 0x8b459f8b4b8176 0xb543be80cf019a) (w 0x2cda59fc3a30786 0xcba59bc3c305ee 0x2c0d2884106ca 0xf0406682d309be))) (q (q (w 0x10bc47c861a969b 0x103432482c11676 0x14f247cc45b0aee 0x24e1358093092a) (w 0x125630d8b411665 0x179c2e580a704e5 0x14c42bf84e50cca 0x10bc24c8b430a72)) (q (w 0xb04476849506de 0xf0447c82c30406 0xb4c0ec815908b6 0x9401581870306) (w 0x2b6c1a58b4d1216 0xee411683bb07ca 0x2d0a053cb3f0746 0x13943048b451676)))) (q (q (q (w 0x187421782c30406 0x17fc301864b034a 0x33416980a71652 0x7640ac890b08b6) (w 0x9401581870306 0x2b6c1dc834b169a 0xeec1168b3f07ca 0x294a053ca790746)) (q (w 0xed418d45e78512 0xb2247cc3c101ae 0x60c15485650126 0x10cc5898a8b127e) (w 0x29c47c8b3e8127 0x61c103838e91f3 0xca42168841058a 0x171c1e08b4d158a))) (q (q (w 0x2c0d286450c4a 0x33c2e185cd0bf2 0x35404942c5845a 0x2d1c00581a50ca6) (w 0x170c2ff85cd0bf2 0x119411680cf01ae 0xb141908323068a 0x2cfc1d188f9076e)) (q (w 0x35c06a80b50176 0xd142324093814e 0x24a0d2ca6f076e 0x24e05380d7139a) (w 0x2b8c2e88a8b1661 0x125c2cb42c58bf6 0x159c29e43298aca 0x17fc2fc8b468acf))))) (q (q (q (q (w 0xbe447cc5c30b9a 0x271c1e3806d05ee 0x27361d180bb016a 0x24e11680a70126) (w 0x612053c4770ea1 0xfaa529c1831516 0x186417b840d0c7a 0xd2c26f85cd0ca2)) (q (w 0x29821f5c0cf019a 0x39c03d81b315fa 0x93407c80fd02a2 0xe8c17383ea94c3) (w 0x14021f5c6e3045a 0x19bc096853d0926 0xdac0f282e9065e 0x157420088a10ef6))) (q (q (w 0x1b8c116891707d6 0xee41dd834b0dde 0x33c06683a30786 0x18e2096c0930efa) (w 0x3944d08297137e 0x2c6c085817702ea 0x1bdc15c8a11088e 0x88435e8121025a)) (q (w 0x4640c480930dd6 0xeec1e1831101c2 0x3944c6412d8746 0x42c0bb839901d2) (w 0xae45088b1b0d0a 0xc7437b88e900d2 0xd841b2842f07ba 0xefc2a684df065e)))) (q (q (q (w 0xeec1a586ef0dc6 0xf9421083a30772 0x88409683c10242 0x2982174c1890126) (w 0xe660c482210d7a 0xe8c1dd82e705d1 0xf1c18880dc85d3 0x124e01280e087d7)) (q (w 0xeec1dc8b2d08b6 0xba437548e98746 0x1b8c09683eb11d2 0x24c1d183bb0dde) (w 0xe8c1f583ba825b 0x1bd454c86f685d3 0x9c429e855f0ac6 0xb94179863d065e))) (q (q (w 0x1bbc11683b505ee 0xe8c1e186e30b9a 0x1664137853c84e3 0xcbc22383e30dee) (w 0x18f41c3834708ee 0xbdc179831f07ba 0xf0c13883b707f6 0x8b41d183bf0a9a)) (q (w 0x48437185cd0dde 0xe6404042718dd6 0x93407e815502a2 0x206437a841b0542) (w 0xc8c1a1834d0866 0x1bac09082210642 0x139426d40818842 0xf9c37a83999526))))))) (q (q (q (q (q (q (w 0xd9423b832f0836 0x20418e83dd070e 0x1bbc1df854d076a 0x1b8c336865b0162) (w 0xc6c21086eb0242 0x2b12040c2710782 0x2045958427034a 0x35406b84df0b8e)) (q (w 0x1bbc37183a3019e 0x24c09680b50176 0x186454c81a28103 0xf9c216853d0dee) (w 0x17442e3863f065e 0xe8c17b82f90b9a 0x8b41b486ef0dc6 0xe8c1e3877d05ca))) (q (q (w 0x4b405a80bb0dd6 0x17420d1c0930102 0x1bbc371832f05f2 0x9c61f083c706d2) (w 0x9c420489950de9 0x1bac0d183b707f6 0x2d405d83bf0a9a 0xe8c040877d025a)) (q (w 0x69419741a38126 0x37c02285d1034b 0x1b8c0d181190846 0x4b405a80bb0dde) (w 0x1df41d183c706d2 0x1c32040c0930102 0x77c16340938f3a 0x8bc308893f1106)))) (q (q (q (w 0xcb41f1853d0436 0x18fc5978651081a 0xbdc594813b0b9a 0x33418885c30bfe) (w 0xd2c1e182d5019e 0x1df41dd83b9166e 0x13643fb412d8746 0x100438a81a389a6)) (q (w 0x1df459b82f3025a 0xeec1a583c305aa 0x1c32096c3a30772 0x9c638587011532) (w 0x9c459e84970b35 0xf0c16082c3047a 0xe8c1dd83b90efa 0x1c04590868684e3))) (q (q (w 0xb0c3bd823d0e1a 0x44c13881150582 0xac4858183030e 0xeec1fd812d004a) (w 0x224a096c3a30772 0x1c342a182b90b66 0x1c143808b490126 0x99409680bd0176)) (q (w 0xe8c1e182d50efa 0x178a096c54d0102 0xb54450891506d6 0x44c053832e84e3) (w 0xf74070838706ca 0xf0426f806d1082 0xba41698421077e 0xeec1a583fb07ca))))) (q (q (q (q (w 0x4b42a683a30772 0xfae2e68618814f 0x2c4c10389bd0d0d 0x106c38286f90242) (w 0x10844e687010e16 0x29fa328c0bd016a 0x1dac197498d8242 0x2656216842f0aba)) (q (w 0xe624dfca9309c9 0x19b419183e107ce 0xe8c05a80bd058a 0xda41b288408733) (w 0x265432d83990866 0xe8c05a82c50ca2 0x20409686f90e0a 0xeea053c0a7017a))) (q (q (w 0x29c1d180bb05ce 0xeec59b877c814f 0x242a096c3a30772 0x3345a5812d0232) (w 0xf0c16a877d019e 0xbcc197412d8746 0x20b21ccc2d509be 0x2f41dd86518622)) (q (w 0x4b61d183c3025a 0xd14416c11908c9 0xb141978a6f076e 0x1c1447480bb016a) (w 0x108c21383a30df2 0xb160538081025a 0x14f410c82650f39 0x23a426c84d70eda)))) (q (q (q (w 0x10a416289b1017a 0x2041d180a7025a 0xf8c3f440a78a9a 0x4b63a985990b36) (w 0x1bd410c828f0471 0x4b2162ca990f3a 0xa9c33e47e98b9a 0xbdc2cc81b50dda)) (q (w 0xe642e683e3025a 0xd2c37786e309be 0x4b60c480cf019a 0x216c11e82bf10d5) (w 0xc44070812d0056 0xeec13282c50dee 0xf0c37080bd0772 0x1534040877d0746))) (q (q (w 0x794138412d814e 0x1baa138c8a10ef6 0x1032096c0a7025a 0x1924015823d051e) (w 0x10bc197861b09be 0x99417482c50dee 0xeec1a586ef0dc6 0xf9437583a30772)) (q (w 0x29c37080bd025a 0xf0a096c54d0102 0xeec09688e90ca2 0x1b8437186ef017a) (w 0x2061d18081014e 0x1ae435b85ad13b1 0x29fa096c6a30d5a 0x18045a342c58b66)))))) (q (q (q (q (q (w 0xe6630d863b0be2 0xe62328c607168d 0xe66179831105ee 0x120c31e85f10ca1) (w 0xc4417b853d0ca3 0x12435287a90152 0xf8c1cc49cd8786 0x1241a586a5139a)) (q (w 0xb9c1d1877d0786 0x27362e780d08733 0x12524ecc1410301 0x125620085e30512) (w 0x1822530c2891689 0x17fc2f3c64b0bce 0x80c24a82fd1652 0xac0c3818303b2))) (q (q (w 0x2ac2325c34b004a 0xeea53cc2e705e6 0x2041d183b90732 0x1fa21ccc0810d62) (w 0x288c30647e98ba2 0x9b6136853c9447 0x12b2558c0251609 0x24ac12b4ac582ee)) (q (w 0x844914ae38ab6 0x8401381869247 0x27364e6893e95fb 0x1ea402480a315fa) (w 0x1a9448a8917160b 0x1241cc80a30102 0x2c4e3be83a30786 0x167c15881d30a55)))) (q (q (q (w 0x4944dd85b304ba 0x1ae43408221073a 0x5640c4869f0d5a 0x2bf40c181fd040e) (w 0x2c457b8021004e 0x135c29e459f87f6 0x2c4c2cf4b2189b2 0x1eba2cfc3990102)) (q (w 0x1ebe35c85690b56 0x8b42cf4b2b8d6e 0xf0c02487a88b3f 0x2cb6352877d0746) (w 0xedc1e1802915dd 0x20435283a30efa 0x167c1168aef8732 0x4ec146823c8b3f))) (q (q (w 0x61c15e886a965f 0x94015823b047a 0x22f605f88bc90d7 0x21ac3f44b318d4a) (w 0x1fa61dd8b2f0696 0x28c02486a51609 0x2041cc8705122e 0x1df41d183c30b3e)) (q (w 0xdac2b1832e8b3f 0x61a435c59b0b32 0x1a943d44b058376 0x21aa59bc0491667) (w 0x21ae0ff82bd0c26 0x166c2b1836b0c3d 0x59c0c24b3b8b32 0x1834300831105ee))))) (q (q (q (q (w 0x245c4358b3b0556 0x180601488f882cf 0x21ae18882f71651 0x23e602480bf0f51) (w 0x2cf605b80bf1659 0x1df41e1804902cd 0xe8c1dc83bb0696 0x9c20b3c239122a)) (q (w 0x8e40b384010516 0x4f409d8b2d043a 0xeec1a583c30d4a 0x1fa20b3c3a30772) (w 0x59c138c23b043a 0xf0c02486a5122a 0x22f41d183b90efa 0xe8c1e180490d4a))) (q (q (w 0x59e040859f0efa 0x166202bc08500ad 0x166a2cfc56504d2 0x23dc0c2875303c2) (w 0x245431b85e30622 0xbcc2cf840307fa 0x4ec596821d0472 0xeec1e186a5027a)) (q (w 0xee413883a30772 0xf0c02489150d4a 0x1a9445e877d0746 0x1df41d183c30092) (w 0x59e0b380811626 0x9c625e85051195 0x124352813d0f51 0x944e681868fd3)))) (q (q (q (w 0x1fa411d821b166e 0xe8c1e183bb0092 0x139c24647e98efa 0x14f424082e3117b) (w 0x1d821f1c3a307c6 0xf8c3ab82f71646 0x186a1f1c28f0272 0xd2c206864905e6)) (q (w 0x1a9414783e3139b 0xbcc17b8ad887c7 0x2c4c31b85669627 0xf8c11c456785e6) (w 0xeec3f4821d0476 0xf8e1d183c30772 0x1fa6476828f0ed1 0x1d443b685b30f1e))) (q (q (w 0xe641dc83fb07c6 0xe660b380810746 0xf8e20484010c75 0x1802570c28b15c1) (w 0x2c7a300c2f70622 0x28c47c4b1f8642 0x2c8e1e186a511f3 0x2cb61cc80811679)) (q (w 0x2ca410383471455 0x840138afd063e 0xbdc30083b715ee 0x28ae35283a305e6) (w 0x28aa57bc0a31665 0x1241cc80a30102 0x2cb43be83a30786 0x28ae1a685828733)))))))) (q (q (q (q (q (q (q (w 0x8bc1438b210acd 0x61c22f83fd0702 0x1a94188830d05ca 0x8be1d183c30092) (w 0x29bc3b68a1b0ed1 0xeec1fd8b2d824e 0x124352822f076e 0xe8c1e182f30efa)) (q (w 0x118c1618380845f 0x2cce02486a5061a 0xfec5998b2d0775 0xbcc02486a50746) (w 0x295e52b83b6965b 0x8e2596c3a3165a 0x29e410e856704da 0x49c1dd83a31626))) (q (q (w 0xe8c1fe840314de 0x2cb4117426d85e6 0x8be1d1877d0786 0xf0c117840514ad) (w 0xe640b380810746 0x1c3450d870a845f 0x59c0408b2b05e7 0x8bc1cc840507f6)) (q (w 0x59c1178aee82cf 0x8be1fd8a1a82cf 0x16e4142887f11a5 0xc721ccc4e7142a) (w 0x106c3a845678082 0xb9417c8a7890ff 0x295e2108a2091a7 0x1ae404081670d6e)))) (q (q (q (w 0x1140254a798102 0x11c02081828097 0x1da2025c04b078e 0xd2c30f87510732) (w 0xee41dd83fb05c6 0x8d43b7838e95df 0x234c030804b063a 0x18dc30e81270c8a)) (q (w 0x191605b83a3065e 0xb1c16482070239 0x1dbe09d82350ea6 0x1a94322c2e50c89) (w 0x1ab42dc898c9657 0x1ac459583b707f6 0x2bbc21083bf0a9a 0x59c214842d085e))) (q (q (w 0xe8c04086a514f2 0x19163b48644931b 0x6040ff8203164d 0x12f4256876f02b2) (w 0x1d842f58677090a 0x16fc2e885c70b9a 0xc6403082f105ee 0x1da421486a5063e)) (q (w 0x19141db861f068e 0x2fc05b898d0ed2 0x20435283a315de 0x59c217842d0852) (w 0x2a6435c45eb94f2 0xce0198a248c8b 0x1dbe09a813304a9 0x26124c6c0610639))))) (q (q (q (q (w 0x8f409e8b2f0b7e 0x56a4c2c239043a 0x18dc2f18061127e 0x19940ff85ca82b7) (w 0x10402384e5030a 0x26140ad8369078e 0x23b429a821b0afe 0x15dc1478b2f0472)) (q (w 0x10cc281849e82b7 0x178c097865302ba 0x56a4c2c63b0c3a 0x1a941dc83e50812) (w 0x21ac1e3415b8746 0x12c2e185ff0f52 0x2dc05f83a30466 0x1ea458545c38d4a))) (q (q (w 0xe8c02585c707c6 0x21ae35280b7017e 0x8c42e183b711da 0x56c1d185770466) (w 0x170e1a684e48467 0xa3c5208a258b06 0x141456b4a798cda 0x49c53c4ad7890a)) (q (w 0x56c1da82330d4a 0xd942b383c694f3 0x1a945438aef86d2 0x24f451583a31642) (w 0x29e402582350f9e 0x56c1d18233076a 0x28ae04081670bd6 0x108c2c1834d1075)))) (q (q (q (w 0x4ec11a8a2b084e 0x1a941da8a790096 0x17ac1198b2102b6 0x28ae1d1808102ce) (w 0x29e61b480d1078d 0x49c005832f0bc2 0x2dc05f86a50746 0xbe4030831a8017)) (q (w 0x10240ff8b40964f 0xb1c3a984329657 0x18dc30e86531656 0x2cae20483e1080a) (w 0x189c08e82ad0591 0x2cb630881a70bda 0x4be272812f0cd1 0x2cb42b08b450a7a))) (q (q (w 0x61424f820703fe 0x10bc1e38041008e 0x1a94595836906de 0x102420283a31642) (w 0x14f4097857e9667 0x8d4599800a825f 0xf84204886b0276 0x8cc5908a2b076e)) (q (w 0x17ac0b3808102b6 0xc445a3415b8746 0x2a4119c3c7116a 0xca41e345eb8ba2) (w 0x1ab2194c0d10866 0x1774194486b94fe 0x1814594861d0ca6 0xca60c186a50c6e)))))) (q (q (q (q (q (w 0x9ac194845b0591 0xac012861904de 0x17e430285eb0006 0xf943528637065e) (w 0xe8c1dc83bb0696 0x943018b2884df 0x3443d485e10056 0xdbc1e384990152)) (q (w 0x14e4352826f06d2 0x2cd2137c3a30776 0xd944c643298bf2 0x12c194863706d2) (w 0xd2c13780050002 0xe8c1dc83bb07ca 0x56c0b380810d4a 0x9bc04086b084df))) (q (q (w 0xca63c786b884df 0xca42d585b90eb1 0x1c02194c3fb0d6e 0x1934194445b8b72) (w 0x9bc59080810d4a 0xeec1a5816707ca 0xf1a137c3a30772 0xca60308a53008e)) (q (w 0x2bbc31b85f905f2 0x1ebc17945e18002 0x1adc1d183b907f6 0x59c040826f0852) (w 0x1814119426f82b6 0xf1a119c0a30bf2 0x1a941d187a90c02 0x18dc11982f38052)))) (q (q (q (w 0xe8c01482e50bc2 0x14fc24342338d4a 0x180e35882328c03 0x1a0230cc42d085e) (w 0x48c14282cf040e 0x153453f8a150226 0xe8c1db83fb077e 0x1ab2326c4210d5a)) (q (w 0x4b430c864d0b72 0x56c0b380810d6e 0x2884386412d84de 0x180a30cc4290842) (w 0x1eba301c423084e 0xe8c30183b707f6 0x4b435b86190852 0x56c0b3808104de))) (q (q (w 0x9be25e8486825b 0x180e3b68ad70eb5 0x9ba30cc1c10301 0x1c0c3c9826f890a) (w 0x6ce0c481b28c9b 0x203233ec1890cf9 0x62414d478f8312 0xa5e0c482968537)) (q (w 0xac2252c1890949 0x62414c42b18312 0x1ebe0c488d48533 0x1b92406c1891185) (w 0x62400946e58312 0x660c480188027 0x24c200ec1890039 0x62452548c38312))))) (q (q (q (q (w 0x24c60c48a4891ab 0x2b224a8c18912a1 0x624565498d8312 0x6260c488169457) (w 0x4b240bc6a51511 0x1da2524c17b0aee 0x7040a04a4b91de 0x14f4135860e9593)) (q (w 0x2b242f885f70906 0x8cc1f384db127a 0xed409680a711de 0x2bbc02580050052) (w 0xe8c0bd816702b6 0x14f4188865084d7 0xbcc05180a5078e 0x5ec0ad80a70746))) (q (q (w 0x59c11983e70052 0x9ac0bd80a702b6 0xbcc57b8b0a85e7 0xa4358816704d6) (w 0x9ae1d1817b014e 0x4cc36f8ad70da1 0x17dc1b4832885e7 0x1ac42eb85db0c36)) (q (w 0x1a9400280010182 0x2c4c4da8a86800b 0x2a241e380a506d2 0x29e2052c6a515ee) (w 0x17fc302861d0b9e 0xc01080271652 0x29600286a5014a 0x12c58b85f71515)))) (q (q (q (w 0xe8c0608a890bb6 0x5ec05386a502b6 0x306009867a8097 0x109c0ad80a70465) (w 0x292452581670846 0xe8c504817b080a 0x12c05188b48653 0xe8c1db802904d6)) (q (w 0xf1c1b48a868097 0x1a940ad83a31586 0x59c1f08329014e 0x1772135c40902f6) (w 0xf1c241c0d10bce 0x7fc101849506d2 0x14135800315fa 0xe8c02583e10812))) (q (q (w 0x29c352815b02ce 0x29c358832902f6 0x2ba4306404b82f6 0x176e144857904d7) (w 0x2940028ac31169 0x10b4194855d0ed6 0x1a9402583a302b6 0x160bd8167014e)) (q (w 0x2bf40ff82030929 0xe8c11983b7000a 0xca405386a502b6 0x1dac0b3842f085a) (w 0x1ac40bd804b0aba 0xb32002c17b014e 0x1ac0ef804b823a 0x17ec2f781410302))))))) (q (q (q (q (q (q (w 0x19442ed863d03fe 0x2962bc853d0522 0xc74035817d0095 0x69c2f68627055a) (w 0x29424f815d0c22 0xdbc1e387a90152 0x1784543836906ca 0x12e14882890d4a)) (q (w 0x2960ff82071659 0x17b40d3c06b0239 0x6040c281410bf2 0x8cc0ef8a228467) (w 0x158405282c7059e 0x47416740a5825e 0x17bc18e806b02fa 0x14c42bf84e50cda))) (q (q (w 0x2960528499093e 0x18a42f689250239 0x80c16382cf055a 0x2a405281a1033e) (w 0xd941b783c70f52 0x1a942f08a8706d2 0xf94053815b0096 0xee4204894f02ce)) (q (w 0x12e0bd83a3000a 0xf1c0ff82030905 0xac012864b030e 0xeec2f0894f0006) (w 0x141f283b90812 0x29c352816702b6 0x2612052c3a302f6 0x61a08ec2890522)))) (q (q (q (w 0x80c0e082cf034e 0x2c4c08e8b2b0afe 0x181c2f785eb0a7a 0x10bc2ae89950bf6) (w 0x56c2f080a50096 0xf941dd80a70d4a 0xee4204894f02ce 0x1ac40bd83a3000a)) (q (w 0x5ec096817b014e 0x7840ef88cc800b 0x1ae42d9886a8097 0x29e00e865e814b) (w 0x4c00e80190ccd 0x1404086a0823b 0x1c344d386b88103 0x30600c80c0825b))) (q (q (w 0x51c516412f803a 0x13ac247415b8996 0x5f6265814702cf 0x10ca0cfc2850d05) (w 0x18e20d3c3210646 0x26e2119c013003a 0xd542c342bb8576 0x1c0c05a8b148643)) (q (w 0x622194c3a30d46 0xb8c15c817d0ede 0x62604083a3076e 0x260a1aac25f0101) (w 0x1adc3578047051e 0xc3405e800b078e 0xd1419787230652 0x23d421184270842))))) (q (q (q (q (w 0x2041d183b70052 0x6241aa87910572 0x14d419b848e861b 0xcde2c1858109c6) (w 0x1adc35184cb051e 0x6241aa830d105a 0xe8c1db82e30102 0xc364848a3e8313)) (q (w 0xf1a219c28f0b05 0x137c06f85d1008a 0x120e1d18119016a 0x1a8a24ac535046d) (w 0xcba2edc6b70fb6 0x23d44168483068a 0x1e441d183b70052 0x17740c486b88bbb))) (q (q (w 0x27d20c4c4270846 0x6405345dd8982 0xa3430840a78026 0x54437245e1850e) (w 0x1435e86f70ff2 0xd5411087910162 0x179e3c880b1145e 0x17ae35680bd0e01)) (q (w 0x126424784c10d5d 0x8dc1b4836f0272 0x10cc1478a8709c6 0x176c35185350a62) (w 0xedc17188f50312 0x17b604085e70746 0xd941e380d70639 0x6242f68a8706d2)))) (q (q (q (w 0x17b63c883a311ea 0xca40d3c65b034d 0x69a194c2f10b8a 0x1a8c19483c709be) (w 0x6242f6834d0866 0xe8c1db802911ea 0x62604085e70f22 0xf042e288b50e05)) (q (w 0x13920d3c3a305e2 0xf1c26f83298cda 0x176c54980bd034e 0x62419183e709b6) (w 0xedc01488f50102 0x6262f387910746 0x1ada0d3c4950b01 0x1c2c1dc8323817a))) (q (q (w 0x6261d181890bce 0xf0626584e7091d 0xe8c1aa89650771 0x4c412545e78312) (w 0x1054557424b826a 0xa6c27787b30b1e 0x16ac36782b10a16 0xa342f145ed856e)) (q (w 0x4b452b81888bdf 0x120a096c3a30bce 0x52c41f41898176 0x1e922f3c2a10907) (w 0x52c2ee45f786aa 0x183e4d4880c8bbb 0xf842028409150d 0x189e1f08a868c37)))))) (q (q (q (q (q (w 0x1c2a314c18911d1 0x4b421084051442 0x189c096464b8bee 0xb1609082c48c4f) (w 0xfec210854d077e 0x17dc096864b0e02 0xbc42e286fa8bef 0x12640b7874e8c97)) (q (w 0x8e410c85391422 0x186c1b4836f051e 0x1c5c2fb822d0bd6 0x4b420280050dd6) (w 0x19462e2874e8c37 0x1a0e10582110365 0x2f4368ca210d6d 0x1b42372c5f70842))) (q (q (w 0x1b944d8842111d2 0x8bc3ab46d18bee 0x8be30d812d0da2 0x3e403c80e70365) (w 0x29230dc29b01fa 0x4fa052c4570842 0x15fc2df81c10be2 0x8e411e85350056)) (q (w 0x2f406780cd0362 0x48405246d1800a 0xda41478a350da2 0xfec2a683bf150e) (w 0x8bc22b85f707c2 0x17dc4d8812d0812 0x191632286b6814b 0x17f42e5816503cd)))) (q (q (q (w 0x126416182bf051a 0xdc41b786490436 0x8ec33f823d06d2 0x430f840d01c2) (w 0x29dc1a580250056 0x191405e89b10776 0xf8400283a3014a 0x8bc22b85f7025a)) (q (w 0x5962e286ae814b 0x6ca0f3c5670701 0x26a4117c2b5055e 0x127c0ac825b06e3) (w 0xda41b78a1d0ec6 0x189c2b3c2210dbe 0x1437b870d06aa 0x4b420284090e5a))) (q (q (w 0x17143b145f7814a 0x189c3688b0a8bfb 0x1024202872d0746 0x17dc052828f025a) (w 0x1d1c0f383c68c4f 0x189c543836906ca 0xf841d185f7051e 0x4b420284090e5a)) (q (w 0x18a453741e7814a 0xd2c1dd45f7884e 0x1edc2b380b10c3e 0x1bdc09683e10746) (w 0x79c3ba872d000a 0x1ae42fb8355014a 0x159e09680a50e5a 0x79c3ba83fb0731))))) (q (w 0x4b439685f70eb2 0x2f41dd82e3014a 0x1ae42b3870d0746 0x13743d440a5814a) (w 0xf0c23080290092 0x1e4405183b711ea 0x96c3a30efa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,544992735355641897),(5,17614197995917986568899581444951810054),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(25,98967322140813),(37,69827377356839),(43,891803995416363143),(64,756671264831758421),(65,5476443726140886613743508215889926),(72,69823399128548118870745222),(73,828761299429081140),(82,38085627907365398196707413),(83,1135026966690889852),(87,14429888659),(96,8043708269822869651508),(139,53332622385169),(142,1035947774888738918),(147,15089819494550180372486),(148,17181909161),(149,68725651152941),(150,436900847076171861),(151,981897982156111924),(159,1315075283132653572),(160,1315079681447600132),(164,130857454854319),(171,810742502202318980),(173,15168020649),(177,32038674249289998237229062),(178,108862993383448),(179,127556503576740),(188,1035923583082487942),(190,13154754729),(196,123616244115806034021523477),(198,69827377856572),(201,2109625644049131934415444317880324),(207,8338811130758537650268),(209,8389484597),(210,8275485590897981956027835883208736),(211,563000534983155748),(215,495453140528382039),(216,382843355748802585),(217,102266259734690),(228,1017921279804940452),(233,1067474069577007252),(250,8302021209458958532742),(271,1459212463857246212),(273,1148555356550946997),(274,3173137230899041058820),(279,12819202210),(281,8043708269822064246824),(291,1139538264241643693),(293,101167217795220),(297,9187550532977523703905),(309,302089409883357692843901960236),(310,171522918112263258247004662220743783129094),(311,15839584452),(312,17114652870),(315,1135011022027194523),(319,124258908332187),(320,12950091770787864870978),(331,103915996954786),(332,1139514621721690274),(333,139100905914530),(338,8191282214715092369552),(344,140200551743650),(345,8523395679932774629508),(349,140754602934447),(354,9408956494009417302230),(357,8523726907),(360,80273342496835),(365,887298196832829572),(366,896305396087570564),(367,950348591616016516),(368,124804368744580),(372,391859898503315476),(373,12027736550504854511622),(375,13691822212),(377,10939777126),(384,1648386740299874350),(388,140204444541154),(389,126457663250566),(390,88859885128367218314510359),(400,9445872513898734297293),(401,1134975281522974741),(404,224307687555116),(407,15053020595190753755202),(409,923326993851793540),(411,8560172024453847810101),(412,932334193106534532),(414,986377388634980484),(415,12684083248),(416,119860593524899),(426,6826110525332521672789),(438,38387453479846891496267846),(440,105015709966498),(441,12349489215),(442,136901815607469),(448,1886474563802689492889026456379398),(460,9335065932172624306196),(469,56630687506451),(473,119861130453138),(480,139101375635620),(485,12818284576),(486,7674638263316085088398),(497,119688268305299409180672066),(498,52232909922324),(501,19949416080169151068422148),(508,9224385468831423414426),(537,68726725247029),(538,311992929939422362203222278210),(557,1157564204535513140),(565,1338760365869130634451910846971913),(569,68725584339012),(577,12617949353),(585,310765968152494085),(586,67623992074276),(594,123708749963454),(600,71939609680763667063554182),(616,468418346275381273),(621,68726725271643),(623,15089828501747556081668),(624,68726724976693),(626,200118431744044),(640,1648378493358686254),(641,314470321470415540720478142508),(647,9445795942808591663279),(651,1144045712428351662),(656,1121523865598214328),(682,140754200363177),(683,1139547610023649464),(696,1148555905367113890),(698,1144052860663316666),(719,69825297096763),(735,1751936540138848260),(736,38387896255756103330676780),(737,200118431686700),(738,15503769769),(739,1787965337157812228),(740,4058752127208035762198),(741,1751958533056086060),(742,1823994134176776196),(743,3318039),(744,1842008532686258180),(745,945855437886095507),(748,3252501),(749,1135006070331899928),(750,127006747828393),(751,3252503),(752,1819512527668027438),(753,262470492037476332793191841836),(754,3350807),(755,16980025513),(756,3219739),(757,1008905279020638229),(758,9408979019704269529184),(759,2150158270771006118243477641142318),(761,3219749),(762,3252517),(765,3350821),(766,1144023168345686118),(768,138004548878532),(769,91267921698918),(771,3350823),(772,1769972931565568044),(773,1787960941393371154),(774,1783483730447679532),(775,140200082055330),(776,1819512527466643500),(777,1842030525603495980),(780,4021858608821228085286),(781,76472675441733133845823633),(782,14499618272979467206722),(785,37480611392548597437677612),(789,1139541563179540688),(790,20771337609745775837261064124471197700),(791,3252549),(792,3318085),(794,3252551),(795,14942340130748496445506),(796,756685010740740136),(797,14610298737421724516418),(798,27381252195),(799,27112816739),(800,3219805),(801,262472305868950137102397882384),(803,3318097),(805,810740847498289204),(806,882804491333451828),(807,3318109),(808,1008915179524374624),(811,3318111),(812,80273342496875),(814,80273342496852),(815,1134987379439861884),(816,1143994578694602878),(817,963850593599782998),(819,1035908187637710950),(825,80273342496792),(828,1008886589873487968),(829,810728206269186100),(830,127006345199788),(833,102266461036706),(836,2150098844208105591415719610859524),(842,12752167081),(846,572011034853392434),(851,2150098844208105591415721020260358),(857,14647012043646870560774),(861,140204712976574),(863,121509256011858),(865,1117012568181407864),(867,1044962122311188649),(868,17181909208),(872,20771641863219177810422761392789725207),(873,490949539357368390),(875,1153052362061652173),(876,140204444549304),(888,108307734503444),(893,1035926876180766772),(899,47830903496711),(904,9445881513402213130416),(906,2150168177918503742550628370685956),(908,99517144924293),(910,468427692728123400),(912,307041169819187842248950194242),(915,1116972980930379896),(917,131400163344446),(919,846777897163571333),(924,436895898468458528),(931,57180980633668),(937,1819524075560099884),(942,1643872141999194156),(947,314468810091802611547632033836),(949,563017029469773901),(955,56631157776466),(956,12752191669),(957,69827377741886),(958,51682885672982),(959,779213455983067284),(960,68725181653069),(961,69825297276990),(962,382838957232504857),(963,56631157776406),(964,1071984270166614182),(965,140754468946140),(966,1013432525396541492),(967,101167217787028),(968,50583374045204),(969,130304208502836),(970,15905816660),(971,32988100558865),(972,563000534983155732),(973,17114267814),(974,17114267826),(975,136904298914002),(976,1153060609605738557),(977,1153061709319864508),(978,17114267829),(979,2875675),(980,2435078316766309433348),(981,140754468700348),(982,101167016517767),(983,9445881505701738938530),(984,1153060607593390268),(985,140754468577468),(986,47834460618772),(987,139100570427540),(988,104465954103465),(989,69825498669118),(990,15906414724),(991,14161477798),(992,1139534415481462938),(993,572010485164728345),(994,382843355748802580),(995,139104999973045),(996,1144045712428294318),(997,1507491),(998,7674624745369370738828),(999,69827377725500),(1000,127558517137613),(1001,136901613223960),(1002,69827377725493),(1003,1017933926403367090),(1004,45633759518740),(1006,13540387581146570522690),(1007,274854729019115366590001463342),(1008,2576140874392781259207890914787391),(1009,572010484829143110),(1010,127558517104804),(1011,1148557009174143198),(1012,16912310325),(1013,262468981064678267941168398340),(1014,170161456337568176345753891790966115942406),(1015,8707908162155446968402),(1016,130300517498933),(1017,563009333223923732),(1018,117661570228358),(1019,68727664902197),(1021,572010484829167686),(1022,139104999973084),(1023,140202498285778),(1024,16980336855),(1025,1139538264241840292),(1026,262463237744567271133242507268),(1027,81919790981188),(1028,67623992074260),(1029,130300517498972),(1031,4612122915425703338009),(1032,140204511707358),(1033,137454121795771),(1034,1153052362061512877),(1035,1918569481602930360324),(1036,69827377856604),(1037,1153058409375596758),(1038,17114800309),(1039,53330475188249),(1040,563003283896442905),(1041,68723637919776),(1042,53332622442513),(1043,936845489248256136),(1044,68723033899040),(1045,382835107532316680),(1047,9371909852130196578344),(1048,122058542899360),(1049,1017933926738911410),(1050,105011884277870),(1051,238708374114467845),(1052,563017029335531597),(1053,32947139699609123953328172),(1054,25994340330651076257693700),(1056,468418346409599001),(1057,103366442524845),(1058,563000536660877337),(1059,53332488224785),(1060,54407860551667615931891737),(1061,563003285439946777),(1062,468412848717242393),(1063,68725651431484),(1064,563000536661000252),(1065,563003286044188704),(1066,436895898602676292),(1067,139103792021668),(1068,92370050818182),(1069,382835108740366361),(1070,8707709976289488437393),(1071,139104932921528),(1072,1035925232349929606),(1073,92368640614409),(1074,16711663797),(1075,1139538264241578148),(1076,108307600261140),(1077,633900261706276086060728188952),(1078,9408911456363406213310),(1079,9335178504563673677892),(1080,1144044605869293621),(1081,572010485164728352),(1082,14094074003),(1083,104464343261326),(1084,563003285440167968),(1085,828761849185075333),(1086,140754200363189),(1087,139103052849248),(1088,68010194893611054185111712),(1089,468400752277372953),(1090,53330340872217),(1091,7674638264415596716168),(1092,127558852591782),(1093,136904701427878),(1094,8117414164280642797713),(1095,118761685827731),(1096,140754200355000),(1097,1153061709118447806),(1098,554003234286264358),(1099,109413756452999),(1100,1153061709319749822),(1101,572025879535558743),(1102,8486452634594114289798),(1103,414377900465856583),(1104,69827377872990),(1105,136904701575352),(1106,127005942497455),(1107,1126004373065261234),(1108,815233455163998292),(1109,140754468946108),(1110,1044962122310688903),(1111,1148541614534877382),(1112,15503769766),(1113,127005942497415),(1114,56630687973398),(1115,999903582626250897),(1116,7674638261117061832839),(1117,12349513903),(1118,139103389122724),(1119,1017928977191755954),(1120,122058140147872),(1121,1148557008100040866),(1122,8301827554674377588872),(1123,1139540462862303355),(1124,17181909176),(1125,130857454854342),(1126,69827377872958),(1127,9445881505702812680354),(1128,138004548583588),(1129,262470492369558261266127536146),(1130,77380587633858430155210914),(1131,138003206561990),(1132,53332421550148),(1133,572010485097603104),(1134,140204712845502),(1135,1153060607593251003),(1136,25389988159855548705161222),(1137,122604070322238),(1138,7674638256168252801157),(1139,1144034165945630846),(1141,22542136057878),(1142,16912310332),(1143,8389484636),(1144,8389361723),(1145,69827176046639),(1147,69825296998447),(1148,25692293401736050794225685),(1149,103366241058964),(1150,3837107434709061795847),(1151,896273505820418073),(1152,743151115872550920),(1153,140204713033950),(1154,140754603188446),(1155,140204712902846),(1156,468430992672219143),(1157,382828510462550021),(1158,468430992672809039),(1159,1135029716073300092),(1160,468396903785332761),(1161,168797668150216573936684183442075429158916),(1162,8523702366),(1163,8523595835),(1164,572024229395554336),(1165,69827377455136),(1166,25389988159855548839403526),(1167,108312969494662),(1168,22542136057876),(1169,468396903785209861),(1171,1148555359436914878),(1172,127006345150599),(1173,105011884277854),(1174,118761685827679),(1175,1153061709319774415),(1176,9445881522748464136354),(1177,932341890627543180),(1178,12752142375),(1179,32947139699609123953328189),(1180,1837529677708247086),(1181,9334899274795613192337),(1182,68725584339004),(1183,1819512527466668073),(1184,69822209974304),(1185,127558852821167),(1186,981902380337037398),(1187,4649056922773817245740),(1188,1148548762098712766),(1189,2576128491365168170659189658861612),(1190,468430992672366599),(1191,563003285574426644),(1192,9335115471767049961634),(1193,122060287959111),(1194,7674638256168252850309),(1195,77380587624850132395589752),(1196,140754468438203),(1197,108308875231240),(1198,9445881505701806047394),(1199,122408425186410819356295234),(1200,119688342092277903713206338),(1201,122609975935060),(1202,139100570427413),(1203,9408965499558397796542),(1204,122060220809287),(1205,8560329703775375245478),(1206,7674633752568625479820),(1207,68722698330144),(1208,1035943925121351814),(1209,1013422626436186257),(1210,936844940499099788),(1211,140754603163823),(1212,140204444549336),(1213,468427692862636064),(1214,13691822217),(1215,468430992672694351),(1216,32988368936977),(1219,140204713132220),(1220,1139548160517742812),(1221,127557107744932),(1222,1121500772364001442),(1223,16711876792),(1224,1035946675981140102),(1225,126458334470291),(1226,1010197460063806521014512951362),(1227,126455112474729),(1228,129757943226532),(1229,17114800312),(1230,56631157776469),(1231,136905037242564),(1232,815243901531111464),(1233,16980582584),(1234,136905171460193),(1235,414377900465627161),(1236,12349513901),(1237,436899747497435168),(1238,563003285842878496),(1239,68725651120160),(1240,5704802357),(1241,137454457340082),(1243,68725986992195),(1245,9408852909568585629841),(1246,9335065933273747423377),(1247,13429792702691499802700),(1248,1013423728363954336),(1249,1153061709118496990),(1250,69825498636355),(1251,5839020054),(1252,1153061707440578750),(1253,544974042382540808),(1254,2515281263158786803708347927797826),(1255,8560307171481238175876),(1256,8120721449),(1257,991299),(1258,563017030140862524),(1259,140754602811582),(1260,722988416932649641539545645060),(1261,1139548159443837116),(1262,118761685926095),(1263,53330475032593),(1264,140754200355032),(1265,999917878962151559),(1266,1153060606049747076),(1267,136904768757975),(1268,1044959372055445636),(1269,1153045214564942040),(1270,8707908162161957347509),(1271,138003609223383),(1272,140754468946013),(1273,9445804952206936891567),(1275,6979870728),(1276,69827377520690),(1277,1153045214564909264),(1278,122060489294039),(1279,123153825849411),(1280,68723033915428),(1281,923334691372802184),(1282,16980385973),(1283,17114833077),(1285,14698610903),(1286,11946737727),(1287,12349390995),(1288,17114218662),(1289,17114488998),(1290,139103322210492),(1291,12752044083),(1292,855775196853583954),(1293,17114833116),(1294,127005942497449),(1295,98410317651988),(1296,17114833118),(1298,13429792686196140769324),(1299,544996034964373574),(1300,1013431975305265287),(1301,9408965508355497230498),(1302,127558516842660),(1303,12148088980),(1304,1139510223473770644),(1305,119860593524820),(1306,47834460635158),(1307,1148545463832068262),(1308,8707908162161353261224),(1309,71335183664430754255143077),(1310,1139547609687818408),(1312,563000534513369133),(1313,1153051262548844593),(1314,563003285440069692),(1315,119860593524760),(1317,16912310364),(1318,563017029805056045),(1319,53329065615382),(1320,129757942677573),(1321,88255421988844984502124548),(1322,4464607518428148080678),(1324,131406002446470),(1325,70126220951341722831732870),(1326,70126220951341720818466950),(1327,136904768684201),(1328,8389492795),(1329,1153060609606910157),(1330,851277648030400656),(1331,13691822245),(1332,139104932921532),(1333,9445872504003465158832),(1334,127008023109801),(1335,123314344747336099095494722),(1336,3837386660635610390535),(1337,9445795942808658747537),(1338,77380587633867219133939732),(1341,14832672933),(1342,1062977070576672965),(1343,77380403053828803833544864),(1344,495453140528414807),(1345,1153060607593193645),(1346,1324083581899038729),(1347,311992929976338370547801489474),(1350,140202162667718),(1351,1148541614467727558),(1352,1153045214564819104),(1353,68727664771117),(1354,69826371084375),(1355,2576128491667288936085707345477676),(1356,17114833121),(1357,53332622811168),(1358,16711876777),(1359,16980582569),(1360,12876304794493026664514),(1361,262463237744553761983627837444),(1362,14429618323),(1363,21103746020740325405992512624756146180),(1364,15973802153),(1365,628944875140655635248625090734),(1366,1071984268623061157),(1367,1008926177124515936),(1368,468412297619251205),(1369,139103053660184),(1370,122060287959187),(1371,8560118009301034123397),(1372,1153060608667254963),(1373,262472305979671137239970709570),(1374,1062977068563013765),(1375,69824827506767),(1376,8560329705974398263431),(1378,1044962122311188615),(1379,1648378493358686257),(1382,2150158272886700103058918511525892),(1383,126457663250575),(1384,1071986467646341289),(1385,119989023840511190087385094),(1386,117661570228361),(1387,17114652838),(1388,32040297801484556246286402),(1389,391835709247488007),(1390,382835107062530056),(1391,122106119944511073196294188),(1392,68723436593188),(1393,1130504673486168158),(1394,13691822229),(1395,572024229798330447),(1397,572024229798355023),(1398,999917878961963174),(1400,126457663250599),(1401,12349513894),(1402,1842030525804879918),(1404,53330475089945),(1405,2535563670948496279326199804018734),(1407,1319612968828518444),(1408,68726725238869),(1409,140754603163873),(1410,4021858607171692167176),(1411,999917328065298598),(1412,10805035056),(1414,136351858450600),(1415,468400752277356569),(1416,1148557008301703358),(1420,8486502177488550289568),(1421,1148544363917623464),(1422,572025877991931983),(1423,1567320846489067599),(1424,7181320242),(1425,232759024658543926704322306069),(1426,17114833127),(1427,468422194566078471),(1431,29140078370836),(1432,3136185196506557620230),(1436,76473265944723366846775390),(1437,21104009714348698306058638328865505342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610296,get4 s2610296 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610296 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x62426f84930775 0x179c35b41898746 0x29ba0f3c0810d46 0x6260c4846306c6) (w 0xf0c16a81e70232 0xe8c09684050efa 0x212c598412d814a 0xe8c1e18049129e)) (q (w 0x2cc43c841e78efa 0x1df41d183c30092 0xf0c02489b104da 0x4b40f3877d0746) (w 0x6244d341e7814a 0x26c41e181e70232 0x2941d1812d0efa 0x6260e5858e825b))) (q (q (w 0x79e06380c90ce5 0xf0c3cd816f0df5 0x20405283a30f4a 0x16cc0be88ce84db) (w 0x1b041d183b705c6 0xfec1624493888e 0x1c0422382b90926 0x15341df826d06aa)) (q (w 0x1b42136c081025a 0xbdc32842c5851e 0x2941d183c305e2 0x4b609680050dd6) (w 0x8e41dd821d11a5 0x1632249c93d0746 0x2cc424944dd89f2 0x1244d8828f058a)))) (q (q (q (w 0xbdc2e28760858b 0xb140408a9905e2 0x4b43be83a30786 0x8ca096c0a504da) (w 0xbdc2fe42338032 0xf0c00286f705e2 0x296052812d0746 0xcba096c2211439)) (q (w 0x236c54d84df06c6 0x10a406a80bb08c6 0x5bc12a426d85aa 0x124e1738acc858b) (w 0x13e605a80bb0ba1 0x159e09687b70ec1 0x1eb22fbca2f0101 0x17f60f3822106aa))) (q (q (w 0xba406680cf0925 0xb4c217842d0bfa 0x2941d180b10776 0xc6a2fbc0810bee) (w 0x17f617c83c70082 0x65230fc2b50f71 0x1fb20cac29903d6 0x34415585df07c6)) (q (w 0xb5448b855d0ef6 0x1df41d183c30092 0x2ec26f40d1814a 0x1dac0688401065e) (w 0xedc1e182d50aba 0x1df41d183bb0146 0x2c42b340d1814a 0x159e1d183550776))))) (q (q (q (q (w 0x189e35783550259 0xf0c17b80d10acd 0x34605283a3157e 0x137c1f5863d0d39) (w 0x34406682e711a6 0x245c04082f70c4e 0xe8c1e1804905aa 0x34605285f70efa)) (q (w 0x11dc1c3864b0631 0x15341df812107ba 0x1c0421080050dc2 0xedc1fd80d10852) (w 0xf1a1f5c3a3014a 0xb94197864b09be 0x1a8c37c83a305ce 0x1b84216842f07d6))) (q (q (w 0xf1e06880a5000a 0xf0c068864b0dc1 0x34600283c70746 0x102423c85b90d6d) (w 0x2f42f5800b0242 0x8b41d185fd0776 0x10b4214842101a2 0xefc1ee83fb014a)) (q (w 0x484435400b8a9a 0xf1e11680bd0bd6 0x2e1d1800b076d 0xb1a1f5c1c1046d) (w 0xf1a2b3c597158e 0xe4423d43c78b72 0x6ca2fec5b90bef 0xb1a313c22f1062)))) (q (q (q (w 0x10b4390462991e6 0x29421482d3085e 0x704015813e8c8b 0x1926147857f047a) (w 0xb4c4ca85fb076a 0x294068800b0aba 0x269c2ed464b800a 0x15742bb822d0c96)) (q (w 0x176e1d180d1014a 0x2e2ed86450015 0xefc3c8841b078d 0x10a435684210a9a) (w 0x2c4d386b7014a 0x2e2ed83a301a2 0xf8a1e3c5b908f5 0xedc05b80bf0b8e))) (q (q (w 0x17d432445db8776 0x176c2ae83b507c6 0xf0c02488a106d6 0x2a8a2edc3a31362) (w 0x29342cf80b7017e 0x7942ed87cf0772 0x1df41e188a10092 0xe8c2ae877b1362)) (q (w 0x2c06880a5000a 0xf0c05e88f88bb7 0xe8c4d8877d0776 0x9aa322c00b01a2) (w 0xe043d4828d043a 0x2cec4e682ab0ac6 0x1241a582d30746 0x9ae17b82e7122e)))))) (q (q (q (q (q (w 0xaac26f89391529 0xb4c59d826b139a 0x2afc17b82e70696 0x1df41d183c3014a) (w 0x176c22b80d10016 0x140c2cd426b8c8a 0xff438a81648703 0x2afc17882f70ca2)) (q (w 0xb4c17383a30786 0x2c13586450696 0x2c8c3be40a5814a 0xe8c1dc89a70016) (w 0x2e04080d1014a 0x8e4040c1bd027d 0xd1c18c40a58476 0x1d6c15382c481a3))) (q (q (w 0x135426c8a810b2e 0x1bbc110835509ae 0x2c38280050016 0x5bc24d875a82cb) (w 0x9ae26b84d502b2 0x1bbc13582b904a9 0x8840b2876d000a 0x596005870506aa)) (q (w 0x136429e826b142d 0x1437784d70746 0x1db42cb82a70016 0x1da426a87511532) (w 0x134c26c81650fee 0x28443b641658016 0x8640b28429058b 0x14f400286ef04d6)))) (q (q (q (w 0x2c26b83a309b2 0x5942ca82c482cb 0xe8c29e821904d6 0x1bbc26b84d509b2) (w 0x1552002c0050016 0x12b2005c4cd0b76 0xb16263816594b6 0xe8c3be826d0785)) (q (w 0x656122819484db 0x464122c40510e5 0xd561d188b4868f 0x6cc1088ad50335) (w 0x1e2436381f706f6 0x89c2a3825b098e 0x10141dc419b84b2 0x176e0a38866898f))) (q (q (w 0x1b0a284c5090955 0x2a441c886458826 0x88a324c47d08f2 0x211a111c1b30ae2) (w 0x11144ab464b8236 0x111436146518ad6 0x16e43288a7e8cff 0x4843b882a10f8e)) (q (w 0x1a7622285fc8ca3 0x1b4627384cb0911 0xbba372c4f50365 0x1ef4244472386ae) (w 0x1ef23c8c48b0edf 0xe624584890072 0x1ea620984190039 0x1ede20283a3076d))))) (q (q (q (q (w 0x37a328c41b0ca1 0x27aa3dcc069022a 0x25743d747bd8836 0x191620c86448fb7) (w 0x3023f6c4850da1 0x18a2060c4130f52 0x20243fb46298556 0x13ec25747f9851e)) (q (w 0x66e0b7819a901b 0x1952416c0e50e4d 0x5bc16246558b8e 0xac3e242c5890a) (w 0x20fe117898c9063 0xb72435c4050fa9 0xefc1ed4873912e 0x1272474ca5f11a7))) (q (q (w 0x178a47ac31b0086 0x139247cc4090802 0xe5c177475d8eba 0x142c275852a924b) (w 0x25761bd8ad492af 0x11fa4c1c2b504b9 0x11143618645072e 0x27223fc6490876)) (q (w 0x111c4f54105820a 0x4c409981968c93 0x2036178880c930b 0x1d7a412c11b1049) (w 0x1c841dc498d8eee 0xc441e147218776 0x4641dd83a301c2 0x1dca4cac3a3017a)))) (q (q (q (w 0x11fa4d3c429120a 0x6ca23fc12107ba 0x9742a382270a12 0xf743de49b5845e) (w 0x269e21089a68f7b 0x66a4dcc38d0639 0x14e4052419b84c6 0x1e863d08238939b)) (q (w 0x2acc27784550f5d 0x25dc14d858b0b12 0x1b424bbc69f0ad2 0xddc23d49eb8262) (w 0xdfc44c49f586f2 0x1dda504c5690b46 0xb4c2494a178842 0x8bc14c88428927))) (q (q (w 0x8bc14c83749087 0xdd613088651176 0x1b0a296c5070a59 0x4dc42b4a2387da) (w 0x1fb251fc4b30262 0x2c443447ed8296 0xfec29f87ee90d3 0x1fbe27387ab1156)) (q (w 0x239a524c4f30f45 0x221a52bc5050a0e 0x14fc4a14887841a 0x149a52dc58d12a2) (w 0x25dc35c4a5f83d2 0xe8c2c28a75017a 0x25de28689308b0b 0x25da2c2c5850b0d))))))) (q (q (q (q (q (q (w 0x297a4bbc29b0546 0x288c2d241f383e6 0x13b449882b10a16 0x1b6c3d1858b09de) (w 0x14ba498c5ab0ad2 0x25dc3d14a23838a 0x121453e899e8f47 0x139c3d14a5f8992)) (q (w 0x28e451184888f47 0x28e40e284889447 0x1654154850294df 0x250c0d94a758b32) (w 0x29e629f856d14ef 0x206a534c4c914d1 0x16d426483bf0836 0x8bc0874a7d947a))) (q (q (w 0x72c01d89e49513 0x121451c84870912 0x1dda4f2c4e7097a 0x1d7c3aa83a3134e) (w 0x2ce24d3ca7d13ca 0xd4420e852909f6 0x29bc151803b05de 0x121451c84870912)) (q (w 0x263421484e7097a 0x269c2d587730852 0x263653e83a30eaa 0x269e2dc841b0f55) (w 0xe8c1dd82e30731 0x279405e86b493cb 0x29f4384898d0836 0x266625e8998931b)))) (q (q (q (w 0x38233ec22f0cf9 0x1b92033c067022a 0x13cc53146e58ada 0x298e02e80de93cb) (w 0x178a53ec1191241 0x49404f4a8b8436 0x162c372858e9547 0x5d44c146e58536)) (q (w 0x13d40c488669587 0x219e20d86e48313 0x8da288c5110291 0x150c5714ac78276) (w 0x2b41fb83b29593 0x89c4098283015b 0xfde03081848507 0x23c04581f90961))) (q (q (w 0x23e12f812c8117 0x29aa096c5ad125d 0x4dc4f541f98b72 0x1fae16b87ea8963) (w 0x1932461c4531185 0xa5c111464d8aee 0x24be2d589768447 0x1e8a125c24b0f1d)) (q (w 0x7c4045478f8b56 0x65612081948117 0x210a120c9150b81 0x22ec12c88650266) (w 0x17064c6822104c2 0x1a407047a3953e 0x5c0cd4843822a 0x150c12e419b858a))))) (q (q (q (q (w 0x19fe21d867e858b 0x139c2d585851261 0x161638487730ad2 0x1d542c284291329) (w 0x16163d186b50e12 0x11fa498ca1f04b9 0x1e8c1df85850b72 0xb8c300858c88ff)) (q (w 0x29f435a458587f6 0x11fa300c7a30eaa 0x1e8c30086f30bce 0xefc2bb86508bcf) (w 0x179e3d185e708fe 0x180611788b70c4d 0x8ea328c0e90215 0x167c311413d827a))) (q (q (w 0x2be416481ff0406 0x9b435a46238232 0x1dcc21487650bce 0x26322e0c5c10eaa) (w 0x11ea2e0c5c1140e 0xe4c23d47a38242 0x1704502898c916f 0x25942f345c184be)) (q (w 0x144e28987f48bcf 0x11fa2e0c5c108fd 0x296a23fc5c10bce 0x16141dc45c18d7e) (w 0x1425983a30f6a 0x12dc3a7458588fe 0x12dc35745e78dd6 0x8fc2e046bf8d42)))) (q (q (q (w 0x12144cc8247090e 0x12ec4cb86bd09ce 0x99400284b30746 0x20222e0c47f0a9a) (w 0x12ec37b4809857e 0x25de23f800512cb 0x1f8c59c836b0481 0x16342ad83a30852)) (q (w 0x29bc38889768483 0x139c23f80050966 0x29e4437436b890a 0x121c17182470532) (w 0x1c46242894309ce 0xdae4bb85ab06d5 0x1fbc14c81f30a11 0x25924bbc4e7090a))) (q (q (w 0xe8c1b589770b56 0x11fc0028a3f0966 0xdae23f8005132e 0x72c12084bb0dd5) (w 0xfec4cc8491036a 0x121424382e3076e 0xe8c00284b309ce 0x1c42120c47f06d6)) (q (w 0x11fc00284b3147e 0x12141208a390746 0x139c23f80050966 0xdae2a382568483) (w 0x11fc0028241132d 0xb8c150886e8483 0x121451d89988e23 0x139c259899710df)))))) (q (q (q (q (q (w 0x26344bb8996931b 0xe8c12085b90fde 0x11fc0028a3f0966 0x12cc0b789b48483) (w 0xa9c2cd47ef800a 0x12bc2a384fb04ba 0x10a43f182f1095a 0x12c42ed87ee92ef)) (q (w 0x142598241090a 0xc5c07044b188fe 0x4e41e045db8f6a 0xeec14282e3047a) (w 0x139c12083a30b0a 0x1fbe25a87028b0b 0x2f44c6c4b50d5d 0x12c423f80050b0a))) (q (q (w 0x11fc00284b10fde 0x38418887e288ff 0x12c61d181190f6a 0x1b441e0853f0e21) (w 0x11fc12083a30296 0xa6446f81b28483 0x7400982e08783 0x24643f0447f8032)) (q (w 0x8ea2c2c7830b2a 0x33c1e24711843a 0x139c52f8a3c8fc3 0x237c120873a91bf) (w 0x22e04581fa932b 0x2b220fdcb250e7d 0x1f0c0fd49eb8852 0x24fa503c3fb0482)))) (q (q (q (w 0xb2457c85cd050e 0x27ac049876d0e5a 0x24e15c82a70a86 0x13d42c681cb1331) (w 0x287e12b854313d7 0x19f450f809313d5 0x3840318adb140e 0x99406d87cb019a)) (q (w 0x1b9a049c9950a9a 0x24e08c80930482 0x24c4f5c2410d51 0x281e0ff89408127) (w 0x1ccc33e81a910cd 0x5d437248678f96 0x15341328866943f 0x219c2dc873290cf))) (q (q (w 0x24e4ca82410126 0x19f2433c8a50535 0x224087467d8f96 0xefc0cd4995888a) (w 0xf2e1e5825c8337 0x297251dc1eb0365 0xaac2f74a3f82de 0xea43c182391232)) (q (w 0x245c54d853b0a66 0x11822f7c42912ee 0x284421082190f42 0x17bc39f8569120a) (w 0x1cdc37e87330232 0x1e860b782410e1e 0x1ccc0fd81190bdd 0x5bc120870f0e6e))))) (q (q (q (q (w 0x14cc1d485848bdf 0x4642148a9b12ee 0x1c1437c87010e1a 0x5bc24885ab0bde) (w 0x9722c2c0930f42 0x165415384fb0f12 0x10a44bb85330f06 0x1a742b58a328bdf)) (q (w 0x106c09087b30b16 0x10ec53f47a18482 0x4dc46a49059466 0x257436349778a7e) (w 0x7f40cc89770956 0x97456182a7058e 0x8f410c813902de 0xefc3d082850472))) (q (q (w 0xb7436347a18836 0x16e43d046c785c2 0x161404982410dfa 0x24e4f580930982) (w 0x16160b784c10bdd 0xb3a2f7c21b0471 0x1e86146823d036e 0x24ae2ad892b0589)) (q (w 0x61a4aec1231379 0xa8c33e4977840e 0x279451949bd8b16 0x1084222843b1256) (w 0x5bc12083bf0f7a 0x1ecc55c88668f7b 0x99434e890509da 0x1b2c20d81210f7a)))) (q (q (q (w 0x1ef612083bf0e66 0x287a433c92b1379 0x99421488670266 0x46423083fb0b0a) (w 0x271a3dec7bd0852 0x144c256486781ae 0x241612087328a27 0x2a9a495c7bd0b72)) (q (w 0xea454a87bb0556 0x26f621483890e2a 0x1cdc08c84631536 0x90449584290e1e) (w 0x24ae04980b30172 0x220a50fc3450635 0x33c5314a5b82b2 0x37c06689bc94bb))) (q (q (w 0x46425d806d1246 0x2a6c153825b02b2 0x994370862308c6 0x116c21481190b0a) (w 0x1c1404985770f7a 0x24e49587090df2 0x237c049419b8336 0xaa449f40938336)) (q (w 0x1eca0cdc2cf0592 0x9040fd445b925e 0xea41e240938126 0x24c4f541fb885a) (w 0x16fc2eb80c28127 0x47c30d40c38d4a 0x161615a82c4878b 0x24e22ebc0850135)))))))) (q (q (q (q (q (q (q (w 0x13244bc461b8c26 0x1ef625e886e8c47 0x14dc1e1486f89ce 0x248e034869691bf) (w 0x27b2495c4391385 0x268c3d58a3d0a7e 0x24be26484e70f16 0xf021a0c34105bd)) (q (w 0x1ac4bb43c19506 0x25de0f4825c9273 0x103a4dec20d0365 0x18c26f440f9542) (w 0x18e03188369387 0x140241bc9150ed9 0x1d6a280c59503ca 0xb3a35dc76d0d76))) (q (q (w 0xfec14284651486 0x286c2d589eb9156 0x87a4f6c4e70ad2 0x290e18e8319004a) (w 0x174252fc027027d 0x127a531c0b90166 0x24c3574a6b85e2 0x139c4f58a1a9507)) (q (w 0x145c29349eb8ad2 0x2a9e54d840e9543 0x972561c4b50ec5 0xdae2a3836b0316) (w 0x11ea426c2f71099 0xbfc1e44acb8246 0xeac0c942ff819e 0x172c30a419385ee)))) (q (q (q (w 0xfc420f43c98412 0x3f407a835308da 0x101439b43f18142 0x1aec236c7691496) (w 0x26a230ac76d0572 0x1fdc382860304a2 0x1f9c2d387690562 0x1b5426985050b66)) (q (w 0x1db421f875b09b2 0x180e3a286150ea2 0x126c1788159160d 0x12d426b84d50932) (w 0x1b543074615887e 0x1aee25989ec8c1f 0x167427a829b0b11 0x96c1eb82b1056e))) (q (q (w 0x126c17881590f7e 0x15a408c86bb0932 0x1b5430787050fd2 0x1d443b684d709aa) (w 0x1d143b686030c2a 0x1d944cd876c8b3b 0x7432c459d8b3a 0x261a307c0190026)) (q (w 0x1db423682850ad2 0x10844f884608c2b 0xb2415385ab120e 0x1db423685690c2a) (w 0x1962236c6b10232 0x235420b80190026 0x15a436a8ab513fa 0x2a3a30ac43f1132))))) (q (q (q (q (w 0x126c17881591426 0xf643b284b50932 0x126e3a884d709aa 0x22641bd82b70c29) (w 0x22bc21f87e70b5a 0x16b625b8498856f 0x98412f87650dde 0x1c1230ac4d709aa)) (q (w 0x1da430a86bb8fee 0x126c45782f1056e 0x11b43a884d909a6 0x1db43a286b10b3a) (w 0x114c51042b78c06 0x126e08d879688db 0x167626b84d514a9 0x17f2301c0bd0e6d))) (q (q (w 0x185622b812110fe 0x12d43778a6d0eb5 0x141c46547978976 0x1fa652d825c8f7f) (w 0x1c1424182210dde 0x15fc14287f7057a 0x165c15384d309b2 0x1e5c3b484d509b2)) (q (w 0xe442dd89fa8f2f 0x1e5e3cb876507b2 0x1e5a43fc4bf0951 0x1d1415b86b10c2a) (w 0x1e5e41a825c8c2b 0xf5457688a315e1 0x98435d483587b2 0x1da426c84d3106a)))) (q (q (q (w 0x1b425d89008d77 0x5bc25186ef0916 0x9740ac84a10eb6 0xf541e882f10a92) (w 0x612250c4d709aa 0x56403684bb057a 0x88434a825d0dde 0x68c38284a3854e)) (q (w 0x136426988cd0afe 0x1da415b86b109aa 0x18543a286bb0eca 0x20d618583d68d77) (w 0x8843d683af011e 0x65412a408f84be 0x1c6414c802d02d2 0x1eb404786590e5e))) (q (q (w 0x23e11086d504be 0x65620884170c1d 0x9740ba85b90781 0x136436a8597054e) (w 0x1e5a38cc22109aa 0x1c643ad859d02b2 0x1bbc11084d509b2 0x95a047c195011e)) (q (w 0x9942dc84e71572 0x8922cec54d02f6 0x36c07082e70082 0xe9c20682bf077a) (w 0xc9410c853d0472 0x19042bb871f09ae 0x13642cb84310ca6 0x20dc195832d09aa)))))) (q (q (q (q (q (w 0x23c38286030e6e 0x164435886150d76 0xc9622b8745056e 0x5bc13584b50eb5) (w 0x1bbc192825d04d7 0x23c2cb82a70b3a 0x1d1415b84d509b2 0x23e30a86bb032a)) (q (w 0x15041d683210c1d 0xc8447f83ce8643 0x154c37783870966 0xf642db826308ea) (w 0x65404787650aae 0x1d1435886150d76 0x165a047c7450882 0x65626a84d906e6))) (q (q (w 0x12d437787ed0eb5 0x256c25043218976 0x1bbc2a282f100da 0xa9c12f83d107aa) (w 0x20dc2cb81950842 0x13643b283df0642 0x1ac4110859109aa 0xc863a286d506ea)) (q (w 0x65611082610329 0x1d9446684a311d9 0x13541908769032a 0x135451341958d62) (w 0xf7c1e8432189ae 0x9ac12e8549064b 0x13642cb82a70a9a 0x164441b842109aa)))) (q (q (q (w 0x1174301892084d7 0x12ec2c888371082 0xcb61ef83d48657 0x9ac377832b05e2) (w 0x16442a688370842 0x65438287510d62 0x9ae15b8745011e 0xee2195c0bd1241)) (q (w 0x248437743738fb2 0x1c1439b80bd153e 0x1c1439b884b0ed2 0x65413587650232) (w 0xadc358808f0ea2 0x171c1f180c2811f 0x16ec3ab40c38d4a 0x25fc1b288de832b))) (q (q (w 0xade10981b284d7 0x20f21bac9690639 0x38411c804100ca 0x5a4132440d81b6) (w 0x128615a825d04ae 0x1bfa251c05504b9 0x1a2a26cc6fd0482 0x90432e455380d2)) (q (w 0x12240e68a388aaf 0x25141208a32839b 0xddc00c830a8b3b 0x228440683c28c07) (w 0x1856101896e8c1f 0xa2454b46418232 0x23c430646bb8522 0x10fc58846d5935e))))) (q (q (q (q (w 0x1c7e242887e8e33 0x1cbe138805515ad 0xf423cbc293158d 0x1eb62a0855b11c6) (w 0xcba3f6c1bd0301 0x10a43e18a9b07fe 0x1894156855d1232 0xab608c86130c12)) (q (w 0xee402080250fd5 0x189606d80e1077a 0x122a406c549079d 0x13ec44d483d897e) (w 0x10b43bb487f84a6 0x2c412548a38752 0x1fc424748af81c2 0x8f411c81390a6a))) (q (q (w 0xd4455548cb851e 0x4dc25648d58662 0x16ec4f048df8266 0x23fe26489ce91c7) (w 0x4c4480c4e71331 0x4d4506495b8dba 0x5c0b2496f8266 0xf0a0b2c1370266)) (q (w 0x3424bfc3a907c2 0xd3c55d40d18696 0xa0614084308697 0x23323f3c43f0fcd) (w 0x13cc2464987941a 0x4dc09888bc9337 0x273e20e89da917b 0x43c1be838310d9)))) (q (q (q (w 0x21b605b8ad28707 0x276e05b83a70771 0x1f924f6c3770615 0x1b023f2c1370262) (w 0x4d405880bd1462 0x15e411c49f18262 0x10b43f045798a6a 0x2cc20585cd0752)) (q (w 0x102e32780b9017a 0xf5a3f0c9f50fe9 0x27ee16f89f585ba 0x284e05a80bb0b99) (w 0x64a0e2c1c50391 0x11920c9c06500be 0x1efa0e4c38b080e 0xa3c0d34a278606))) (q (q (w 0x213625c884c9463 0x295626484e9090d 0xdfe1bd837f07a9 0x29b602f804701bd) (w 0x2a3e0e181bb059d 0x2c3a54bc203161d 0x9dc07e4aab8976 0xd1410f427781ee)) (q (w 0x10de21b89fc843f 0x12cc563c2e31195 0x1dcc566c0050f6a 0x121441e4ad3817a) (w 0x6e40db823c907b 0x10143c0846495ab 0xe5c1c880c095c7 0x2ba61cd89748183))))))) (q (q (q (q (q (q (w 0x13e44214aef80f6 0x2bf6499851695ef 0x4ba585ca9f0e15 0x1a1c20a820d0a1e) (w 0xa1414d849b083a 0x1b045348a3d0992 0x1e4c3858b0b0dc2 0x4ba106c70b0b6a)) (q (w 0xb22287c391072e 0x136438547938372 0x13641ec86c889b3 0x1c2c10687010b6e) (w 0x13661be8ace841b 0x1f82056c0ad04fd 0x121438f84ab00aa 0x13a413745b7897e))) (q (q (w 0x19402f85c68e3f 0x28f608c86a28fc3 0x1192567c3df13f9 0x28f438083fb070e) (w 0x1cbc3fa4a3d8e02 0x30451e4b0b84e2 0x163428c858a8183 0x112c228812e8b17)) (q (w 0x2c461d083d6947b 0x240a589c07d06bd 0xeea227c50b089e 0x9e0a082e7004e) (w 0x21521c0c9170701 0x12f4513485585ca 0x140628085989207 0xc6418f804505d5)))) (q (q (q (w 0x180608f860085d7 0x289e215838908bd 0x255403788770cf5 0x239243bc087110e) (w 0x22e433d488780e2 0x21dc0d9822b110e 0x1304560422b8d82 0x1fac1db4877890a)) (q (w 0x167c57d48878176 0x15742cc88a103ca 0x22e603c89328b3f 0x1d44aa8975056d) (w 0x23960dc82cc856f 0x87e18e821f0635 0x121a560c0850139 0x2621b5c48f06d6))) (q (q (w 0xd6c1774afb823e 0xd8c1354035806a 0x9d40e38a3a84d7 0x1fd41bc8966838f) (w 0xec61d887d686b7 0x5d40a481f704b9 0x121452c84ac83ef 0x9223ebc3af002a)) (q (w 0x926110827504a2 0xa0c3bc823f0f21 0xebc2a0800f090a 0x9243eb84aa84eb) (w 0x2ae24280ab04ea 0x9262a5827d04b9 0x174c3bc82430071 0x2ac2a5827f04fa))))) (q (q (q (q (w 0x932055c221090a 0x54424481d1018e 0x88424281750366 0x28b213ac0ab0036) (w 0x7dc12c81b30486 0x9d4055801b0442 0x7441264275890a 0x6ca13fc1510912)) (q (w 0x2ac13a827f03ee 0x2ae11084850036 0x9d60aa803910f5 0x198c33087fb0cf1) (w 0xecc45f45d38cba 0x13ac19d824d0366 0x55424487f50072 0x22cc2e9433b801a))) (q (q (w 0x2ac110848504ea 0x162c39184868ba7 0x7dc14c84e714f2 0x91c11081770956) (w 0x1704331458b890a 0x97c055858b0cba 0x198444d86788b17 0x21cc25681770cc6)) (q (w 0x2ac110848504ea 0x1c8e25d80048b83 0x97c44d87330dd6 0x1f5e08c88528f23) (w 0x1cec3aa83470d69 0x2b8c2f143478f22 0x1604212842b0522 0x101442982a90556)))) (q (q (q (w 0x1c4c3a08119119a 0xd1c35587450e62 0x1c8c3b943478aba 0x1d3437b873f0e8b) (w 0x237a1a3c25f068e 0xd1c2e985c105e2 0x6cc53c8282868f 0x8bc11088a50532)) (q (w 0x522123c485048e 0x93414c81750a26 0x162c00681550072 0x91e1108485048e) (w 0x1da435b826d0961 0x1cf43a587570852 0xd1c4ad82470eea 0x5dc19d82dc848f))) (q (q (w 0x12ac25481490266 0x5260558221090a 0xe413f426d8a0a 0x9fe110848502a2) (w 0x121c28c851b08e9 0xfcc1f7833505de 0x91c13e854b0766 0x225c130825d07ba)) (q (w 0x8842428177095a 0x9f60a484fb0156 0x146443e87230e4d 0x198c31c82db090e) (w 0x121413e86c70cba 0x9b40d981490156 0xfbc23a427d84fe 0x146c2a5801307e6)))))) (q (q (q (q (q (w 0xf7413c85070a32 0x984176824d048e 0x9d424584890072 0x6cc136827d02aa) (w 0x52427d8221090a 0xe611081f704fe 0x4cc179898712b5 0x12440a484fb0072)) (q (w 0x1b44e540398442 0x7de1838ac48293 0xb6c17685070025 0x165421089fa848f) (w 0xb7c2a58a570ab6 0x91c24581550666 0x13ec13f81b31066 0x12b425488df02ea))) (q (q (w 0xe40fb80ab0442 0x20cc53b4247890a 0x55424582ed0026 0x2ac110827f05ba) (w 0x91c181848503ee 0x1f944f440398072 0x121401c80110262 0x4c176899a8073)) (q (w 0x32401e40ab82aa 0xe625e8038807b 0x91e0a8829f0499 0x9b635482410d55) (w 0x9d637382410dd1 0x1bfa13ec66d0b85 0x9fe37e8709000a 0xa0e39d82410e91)))) (q (q (q (w 0xa7e12e8b0d04b5 0x7741b783e10fbd 0x23b416385990b2e 0x15743fb834f0aee) (w 0x178a19ac28f0f9e 0xb242c181db0692 0xcee4d788f1059e 0x139c1378a7b1201)) (q (w 0x159c1a787dc868f 0xf842ae87cf0afe 0x1dec1b7855d0b02 0x12d417943f3919a) (w 0x11d61ce8aca85e7 0xed4360819f0499 0x4c409a80b1017a 0x26ea09bc2e3026e))) (q (q (w 0x221c1de419f824a 0xb1c0dd857e895b 0xd2436944b18522 0x2282289c0d11032) (w 0x160e3bd856783ca 0x26522c5c0e70219 0x106c4ae45c18246 0x1b1e25e87be8ba7)) (q (w 0x186a1c1c4550705 0x15a44e7461b89aa 0xd661ac88d48da7 0x64a388c0b30e21) (w 0x23bc36a419380da 0x167e48a859e8dab 0x1d8219dc8ef0675 0x2f43854791896a))))) (q (q (q (q (w 0x1bc446547bf8d6e 0x1bc600284b3017a 0xa3c17183b5066d 0x9dc0e580fc866f) (w 0xa9c50c41cb8066 0x1f761d1855d119a 0x1ed4171817d1369 0x1b740b780050966)) (q (w 0xb6456c47df8482 0x15743ee876b09ae 0xe8c1e1842f152a 0x104c21d87a289af) (w 0x4c16e82708ff7 0x21ce473801d0032 0x21ee2d9856f1255 0x123a443c4b70ec1))) (q (q (w 0x21a60a58a2f10d2 0x21a414284e30319 0x28bc3df48698906 0xa444c048a58162) (w 0xe441cb88729167 0x12cc282887b102a 0x6ae0d585b30b22 0x6640ce82510b49)) (q (w 0x4c018856f0872 0x14bc1c8839705de 0x844275817d028e 0x16cc25981ab132e) (w 0x9461c883848357 0x6ac2c882f30561 0x111c0d588cf000a 0x16cc002859105e6)))) (q (q (q (w 0x2c8456c853c8357 0x12cc1df8a3e90e7 0x17740a5876e90f7 0x13ec3ee45dd890a) (w 0x22943ef476f9552 0x1dd456986b88fbb 0x135c3ee47df8482 0x171455482f109f6)) (q (w 0x15343ef84910482 0x1dba26bc1ab02e2 0x2afc21686370c7e 0x1be42ae876b0c1e) (w 0x135c382870d0e16 0xe8c12081710bba 0x12440d580050966 0x12ec37a400d801a))) (q (q (w 0x12ec01c86e089af 0x90456684d68b8b 0xcba2eec0050b8a 0x14f4216823111da) (w 0x49c33b863d0a02 0x2c742e285dd1362 0x12441d1855d0ed6 0x90400684d7007e)) (q (w 0x140068965000a 0x2934272400d8356 0x49c061866d1032 0x30e2ae80bf016e) (w 0x28d443980a90925 0x1ed41dc830f0802 0x2a6002876b0746 0x1214006887b0009))))))))) (q (q (q (q (q (q (q (q (w 0x8c600284bb0d42 0x28d2187ca3f0ded 0x8c611880cf05f2 0x2a217cca3f0ddd) (w 0x2c742ae87b505a6 0x28fc2e240a98746 0xbe405480bd0bbb 0x121424884b3077e)) (q (w 0x8c400680050976 0x12cc1df84bb061e 0x121400681ab000a 0x34259830e8c1f) (w 0x12ec1df81ab090a 0x30c2ee430f800a 0x12cc1df82f90152 0x12ec35284850922))) (q (q (w 0x1dac1d18b1d000a 0x8c4006830f0aba 0x28fc26b40c38c1e 0x142598485077e) (w 0x3612080c3001a 0x30e006898d0009 0x2f417480cf0151 0x1d6c43487ef0186)) (q (w 0x265c25983a3096a 0x3456182410f22 0x1602006c1ab000a 0x1ce2054c55f07c2) (w 0x13c41af40c38716 0x5441a407f80fe 0x8c626489e68357 0x7ac10989590365)))) (q (q (q (w 0x16e41ce852b038e 0xba61ce896c83d7 0x174a17cc2410e69 0xbe43a1430f8882) (w 0xe5c2fe811c85f3 0x11ec17c88010836 0x48422085b90836 0xd94450411d85f2)) (q (w 0x56c0d9436786ce 0x127a26bc547044e 0x15520f2c1df03ca 0x133437a8457032a) (w 0xdc43bc45558dea 0xdc610682610dba 0x23222afc42f0925 0x157a2eec457032a))) (q (q (w 0x3342afc99d085a 0x183e4268355019e 0x1dd458185431635 0x1d842ee85510c1e) (w 0x1d2c2aa817b0ed2 0x177639e86b707b2 0x1fec05384e91445 0x15540bd85bb073a)) (q (w 0x177424284bf045a 0x205430040a786e2 0xe4c22285bb0a0e 0x45434c80a70727) (w 0x177425f86b70dba 0x2f42aa806d01c2 0x29e39e83710d6e 0x92a1b8c89712e1))))) (q (q (q (q (w 0x16c4581424b84c2 0x29c0ca86c88aab 0x3a41fc40a788ae 0x29c0068770832b) (w 0x1dc42ed800487f3 0xd8c1fe89128b63 0x118c3be84610092 0x1ca43b483c31536)) (q (w 0x2ec1fc87570746 0x37c1898a348bb7 0x108c0d2800509be 0x16c405d85db084e) (w 0x1d5c1d187290ed2 0x1d5c08c877107f2 0x13240d2c6b707f2 0x9841df85210627))) (q (q (w 0x108e1fc81a5041a 0x14862b7844d0b49 0x1d5c35b87bf14f9 0x1bd4211822d07f2) (w 0x16c613085588847 0x176e0af805d0309 0x108c0d283f911d1 0x112c1eb41a58626)) (q (w 0xe9c2494313875a 0xfe61de83b9074a 0x108e20084090c85 0x382249c0b11241) (w 0x160a2eec0db1386 0x287c18e460f8852 0x19bc338861d0fc2 0x46443c463d8602)))) (q (q (q (w 0x19c620286fc8c7f 0x12922aac53f0aa9 0x84c4de43318662 0x1fec1c9812e8d93) (w 0x130c2dd86c109d2 0x16ec1ce8a23073a 0xe4e24284c30016 0x13a410b852d025d)) (q (w 0x12143fd8a2309d6 0x73457280fc842f 0x16dc28d826f0f7a 0x48410b83970182) (w 0x130c24289430726 0x85e00585bb077e 0x1bec35183871081 0x20a1c9c7030972))) (q (q (w 0x6140a0815d037e 0x171c2fc85d5030e 0x1be405d80b51426 0xd8425c85db00da) (w 0x1b43fd812f01c2 0x20c50b8a908107 0xe8c38185bb0242 0x1a8c08a82070726)) (q (w 0x22e2041c00b0dc2 0x1804548812f0426 0x6fe09186c10ff6 0x1ec4ba85170dad) (w 0x16ec223878d088a 0x20c34381230726 0x1a1c0df800b0dc2 0x16ec37e83930106)))))) (q (q (q (q (q (w 0x132410b800b0dc2 0x2c11886fe8017 0x20e47c857c8017 0x2c38086710419) (w 0x1c043eb86a2837f 0x83437e84210016 0x72c1ae841e842f 0x15141d6848b090e)) (q (w 0x47c42386868397 0xedc05882e30396 0x1bf41e883a10772 0x85c26486a30232) (w 0x1c042bb81bf153a 0x178a0e5c20d0016 0x464231838b0c82 0x1c143f183a90852))) (q (q (w 0xaa408c8a070df2 0x26943818aeb0ef6 0x1bfc21488a109f6 0x13244bc870d0aba) (w 0x8340e58a9d0dc2 0x269437d800b0e02 0x1c3421488a109f6 0x1c0410684c912f2)) (q (w 0x1f4c0e586ff0016 0x130c43f41cb931e 0x83437f83090e1a 0x1c0210bc00b0e02) (w 0x83437e800b0fae 0x84455b867a8727 0x98c0b7883f141e 0x1a1a1d1c4c30d82)))) (q (q (q (w 0x6d414886010936 0x1b044af85970ea6 0x8342ae86f90e0a 0x1b8400587010842) (w 0x2c0618700883f 0xe4c08c841f0dfa 0x1c044d284fb0d46 0x12fc0fb83a30016)) (q (w 0x85e18482170e1a 0x85a1c9c38908c5 0x1c1c2e84217890a 0x2c46981ca8747) (w 0xd644be819c8397 0x20fc0a3817d0422 0x1b0426682630c3e 0x1ffc09744c3842e))) (q (q (w 0x14bc28580c106a2 0x5f410885450a4e 0xaec3d784eb02b6 0x1bfc2d786c108a6) (w 0x130e26184cd0396 0xaec3d784eb14e5 0x132436084530b5e 0xa2414885028577)) (q (w 0x1184212841f0f9e 0xe3434382bb0e1a 0x130c23283870716 0x1c0435181190df2) (w 0x6fc10b87030016 0x2e10681cb0dfe 0x19b419784e51601 0x167c547818c837f))))) (q (q (q (q (w 0x118454d82ad07fe 0x246c30789190ef6 0x1c14214855d0232 0x1c34049870b0df2) (w 0x83625d88408397 0x63210bc0790f99 0x1bf2156c7cf0696 0x2c3848701001a)) (q (w 0xf7c1e941cb8396 0x8a412442bb8882 0x51c33d81b3075e 0x972124c6c1029a) (w 0x1c2c46682a709ae 0x142427d82491202 0x13142428aa910ee 0x72c37f86c102de))) (q (q (w 0x2c14f42498e1a 0x193438588cd054e 0xbc4036831b05c6 0x1c2424888890b8a) (w 0x107e25e800b0dc2 0x19ec51c81531331 0xf5c09783af09d2 0x12f40fb89030626)) (q (w 0x4be4508421090a 0x247c50a83df111d 0x1934480886f068e 0x12f40fb84910016) (w 0x4bc3854313890a 0x13ec20f84a70626 0x92438681cb0dfe 0x17ec1b381be825f)))) (q (q (q (w 0xb9c48081410e16 0xc6c09c81b705ca 0xbc40c18185041a 0x12f425584a902b2) (w 0x121409785c500da 0x1c3437e86f90e0a 0x2c12486e10e12 0xc455e412f8d46)) (q (w 0x6cc2b888128397 0x13ac55684888493 0x5d41ad83770ae2 0x1cbc25e82711616) (w 0x4bc360848515ae 0x16a2189c12f0a0a 0xc921bbc3d7094e 0x169c2d9800b0a82))) (q (q (w 0x4bc28285a90626 0xae4189812f08a6 0xd40ea412f825e 0x26bc41d88188627) (w 0x101446d8aeb15c6 0x1fba192c55d0232 0x107e0058709025e 0x29c21b5c4cb06d5)) (q (w 0x17ec27c86e10282 0x138c17181bf06d6 0x10d405d8b0111b2 0x2b8c4d783650c4a) (w 0x464429863f080a 0x4bc38186f90e0a 0x1c2c38480050d46 0x1c3422982b9120e))))))) (q (q (q (q (q (q (w 0xdae005841f04fe 0x15041628af107ad 0x16cc44989d7094f 0xae4229836b0e02) (w 0x107c13f812f0e1a 0x56c313436b8016 0x9fc22086c10242 0x95c132800b083e)) (q (w 0x2c2a485450942 0xcc4514830a8943 0x110409784a107ae 0xcc6005841f04fe) (w 0x81c171817d0dc1 0x45403482cd0636 0x12862758ad082fb 0x108c0df88f10c25))) (q (q (w 0x1c2c466836709fe 0x5241a284eb03d6 0x84c25086e11082 0x1f240be8687073a) (w 0x1c1436083d705e2 0x9fc38487030df2 0xa9c38085910016 0x9941b8417d836a)) (q (w 0x1a0c25041eb8a92 0x4bc36087c903d6 0x2c13f83ad0a1e 0x81c551868686e3) (w 0x1440ac888303fa 0x99444e8b07009a 0x143c1b8815b0dc2 0x8bc0be8545075a)))) (q (q (q (w 0x110419882af056a 0x1a8c09786c10e02 0x1644005841f04fe 0x10841c0417d86d6) (w 0x1be41ef80c307a2 0x1a8c08c88db08ae 0x12840f543318016 0x163449680c10f92)) (q (w 0xcc406187ad0702 0xc9438584ef07be 0x207c0da81fd050a 0xa9c15a822f15f2) (w 0x9fc37c87050d82 0x236c22b8591083e 0x4bc381817d0232 0x3061b5800b0d46))) (q (q (w 0xdec0b484a10365 0x2bc413288a713da 0x97412b892d00aa 0x30c3d685490702) (w 0xa140dc83df0662 0x1b0457c881f03fa 0x115c20f827f0df2 0x1c0c0be811911b6)) (q (w 0xdac00586a3025e 0x62c36841b98182 0x151412e825704ca 0x56c11541eb8a92) (w 0x1a1c1c38547023e 0x45c231829f04ba 0xf4c4ee842115e2 0x1c2c1ef81eb07a2))))) (q (q (q (q (w 0x1be438281fd064a 0x107c13f812f0e06 0x5f408c84570016 0x56e1b580c10d46) (w 0x13b416283fb0b19 0x108451e8af108c2 0x4bc1e883d313ba 0x9fc38583df03d6)) (q (w 0x46422b800b083e 0xa1406086a302fa 0x214c14887668017 0x1c140ad82cf0016) (w 0x5f408c836b0df2 0x46406181b90d46 0x1192005c6a302fa 0x77424f40c18676))) (q (q (w 0x4be0f282cd03b2 0x15f2005c00b0df9 0x56e203845f0692 0x1eaa0bec2e509a1) (w 0x1fac1dd41b990de 0x169c0e3852a83d7 0x2514221850b0722 0x139c4558411082e)) (q (w 0x8ae2b486cd0ffa 0x25d213fc4430bed 0x21c08f810d01e6 0xc964e98724821b) (w 0x1cf2198c0390015 0x29ba19dc74b034a 0x10ec0ca436b8a3a 0xdc61d084c6832b)))) (q (q (q (w 0x1f6a1c0c44913f9 0x3439f441f887e 0x28ca250c74d0887 0x96a254c945001a) (w 0x70411e44c3809a 0x131e149818d098b 0x1fda287c9050e81 0xd1c497451b8aba)) (q (w 0x14b601d89248a3b 0x16de03681191055 0x66e50385e10335 0x2e405985c58b9a) (w 0x176e2db873c8bab 0x17de37a80390016 0x98c26bc4d71439 0x250c4ad86b70bee))) (q (q (w 0x135a2fbc485097e 0x98c094851f130a 0x4a624284bf1286 0xe400582191401) (w 0xa9c41044d78272 0x154424484d704ae 0x12fc24282530a32 0xbba26bc0390016)) (q (w 0x1224297803b06a2 0x94c01c812906d6 0x7228fc4bf090a 0x20cc1ed43b18762) (w 0x6cc1d882db0026 0x115c28f84eb09d2 0x121412985071286 0x5dc1e543b1897e)))))) (q (q (q (q (q (w 0x2c08c828f0762 0x267a1d8c4d70072 0x121418483b110e2 0xec601c800b1096) (w 0xe7c456805315f5 0x14bc0e6891f06a2 0x222c27584870912 0x8a4113824f0366)) (q (w 0x115c26b88910762 0x4a41b585071286 0xe425f848504a6 0xe4005884b0d96) (w 0x13ec44d86b8849f 0x121418484bf04a6 0x73442c83f086a3 0x73624284890f7a))) (q (q (w 0x13a4300844b148d 0x1a0408f81cd09d6 0x1a8435581f70936 0x2c434f836b0a0e) (w 0x2c14784050f32 0x93c01c86a906a2 0x12fc24282530252 0x101435441cd8bee)) (q (w 0x4e401c800b1462 0x15d2127c4850912 0x26cc1e8835187ea 0x7dc48f8229075e) (w 0x212c39f889b0e62 0x122451c81ad049e 0x2a744f08519090e 0x2c18485f7039a)))) (q (q (q (w 0x121412984fb0072 0xcdc42841cd897e 0x16d454f851c849f 0x26ca0e6c1cd04a7) (w 0x7dc48f8229075e 0x19421b5c4bf090a 0xbb4009439f889a 0xf2e05e87b48763)) (q (w 0x1d62053c0a70ead 0x1b1a1f8c00b0a36 0x104c2c5801306fa 0x9da1bec47108ce) (w 0xfc4117837d0242 0x4c401980370366 0x23fc52a84e309d6 0xc2401c899f107a))) (q (q (w 0x29c24284bf1286 0x14b4511403384a6 0xe413b40378912 0x2b9401a82530242) (w 0x16ec01b84eb09d2 0xdf624284bf0072 0xfbe2b983ef1365 0xecc409827901e9)) (q (w 0x2b41be847107de 0x2b941778227001e 0xdc27584e90366 0xf642dd803502ca) (w 0x121425f89430072 0xa3c2f587c4801f 0xcc171800f0e66 0x94c05380390016))))) (q (q (q (q (w 0xdac1a882b2801f 0x13ac24384890076 0x121418484bf035a 0x89c4198aae8067) (w 0xcc51c81b309d2 0x12fc4a180391206 0x238c3678253090a 0x1fc451c4033801e)) (q (w 0xde01c800b090a 0x121c17183cb0e65 0x1d042ae803709d6 0xc243ac86ad0066) (w 0x12fc12980a7090a 0x3c47180390016 0x4a4554400f839a 0x2cc1d1400f801e))) (q (q (w 0xa4430940338172 0xce01985dc806f 0xe620c84130025 0x2b62838303095d) (w 0x69207ac0c91151 0x692094c241101e 0x3820b2c241129e 0x93c3cc41ad80b2)) (q (w 0xd020e6c405051e 0x3a4557424f8026 0xc2600c824e84a7 0x15fa1a0c84b0e61) (w 0x26e21a8c29307d6 0x1a121b5c68510c6 0x9e42ba437d873a 0x14ac2ad880a8747)))) (q (q (q (w 0x2e406e43b38b42 0x2b3c11943cb80ca 0x84c49980a10736 0x218c08f860100f2) (w 0x115c35e80e100b2 0x1644417854d0842 0xfbe481899687d7 0xfc604f895500e5)) (q (w 0xf3404c804f13d9 0xfc204cc4d900f2 0x1ba21fac4d913da 0x2062233c6e7000a) (w 0x101428989d5126e 0x11c621584250aba 0x116430e866f0a01 0x116452144af8712))) (q (q (w 0x2bc0558638897f 0x25ec0f540ab9002 0x19402f871f05c6 0x2ac00580bd01c2) (w 0x1bd440084850466 0xc0c18386e7080a 0xbc406881190dde 0x34600286e68157)) (q (w 0x3c37980ab08cd 0x25d414b88fa8157 0xacc03a81550192 0x1b9c00283df0dd2) (w 0xe1c22b86bd0016 0x2ac230842108ca 0x1bcc1b5811f0232 0x189226bc2f1001e)))))))) (q (q (q (q (q (q (q (w 0x135c3738507817a 0x11941c583890dde 0xfaa055c1190156 0x30c197843509f2) (w 0x46437786e30dce 0xb8c0e2809889af 0x24343a382b10902 0xfac26b86f7021e)) (q (w 0x34426c86bd07ca 0x1bb408c836b023e 0xbc421086e70156 0x18e4182823287d7) (w 0x23ec37b81550da6 0x171c05782a112c2 0x2ec05e80b50016 0x1ba440083eb0162))) (q (q (w 0x1b9c08c80c301a2 0xfae37a86e30dde 0x180417184810389 0x29b41fa831b093a) (w 0x47c1f5803f00be 0x2ac37681190d7a 0x71621082f106d6 0x8cc15383790b15)) (q (w 0x7f4364807b15f2 0x47c400809f0136 0x2ac26c86bd00b2 0x1ba437a82f106d6) (w 0x714231838701a2 0xed4373409b8232 0x118404d831b01c2 0x26e08c82f1038a)))) (q (q (q (w 0x34623088530c59 0x178c309827d09b5 0x34422c88f1135e 0x38438e83890052) (w 0x464097831b063a 0x184c19484da81a3 0x26bc1c4838b0bc6 0x71608c846511e2)) (q (w 0x4bc0e284050dcd 0x2ac376809b0232 0x71637186ef05e2 0x99c148859f128d) (w 0x7f436482cf15f2 0xe1c1c4811f013e 0x11842318a9b07fe 0x4bc0688059038a))) (q (q (w 0x1bbc371836b0136 0x1bb408c82f10d7a 0x168a04dc0ab09b2 0x1f6a055c50d13e6) (w 0x207400540d188a6 0x2c26485b0838b 0x9f6213839284cf 0x1014350824b1091)) (q (w 0x594374424b8dea 0xdae147879882cb 0x43a1bcc8650015 0x1b9a075c11101d6) (w 0xf5a0b2c0b102ca 0x225c3eb842106e2 0x88457988bb02f2 0x594058800f04c2))))) (q (q (q (q (w 0x1a8437384051092 0x596373824b0dea 0xfb4125c4510465 0x1e84545823886e3) (w 0xe4e16482cf03b6 0x8141f5c6010d09 0xfb653085e2840b 0x275a1fac1190d41)) (q (w 0xae429044278b5e 0x1fdc0db849489af 0x12561468a8f059e 0x1ecc03d89750535) (w 0x16e434e87fb1466 0x106c09186cb073a 0xa7614e800a89b7 0x2a0a7c14f0015))) (q (q (w 0x1de400541438286 0x986130800a89f3 0x32a126c24d0015 0x32400540cb845a) (w 0x31e063800a8193 0x2a121c2430015 0x884005425f84be 0x52e0a5800a8443)) (q (w 0x2a0a8c1510015 0x8b4132415582aa 0x55e116815684cb 0x2a11fc23f0015) (w 0x8b442442a18542 0xa5e14b800a8a37 0x2a28ec87d0015 0x2bc00542998532)))) (q (q (q (w 0x147e461800a815f 0x2a296c8fb0015 0x268400545738f4a 0x162e4d4800a8aeb) (w 0x2a2cfca050015 0x1f1c00545a38d2a 0x177611685ea8b63 0x2a0f3c1e70015)) (q (w 0x120c00542238446 0x17ae116886e8907 0x2a0a049c22d0125 0xf0400545f7845a) (w 0x183e457800a8783 0x2a13bc22d04ed 0x91c005403d807a 0x6e611681b8848f))) (q (q (w 0x216a005c0f50015 0x9401183bb0a76 0x3d60078734804b 0xdbc140422d8e76) (w 0x18762ae85970ef6 0x187e05f88310479 0x88a09ec0b90279 0xda316c297111a)) (q (w 0x104c0cf40378512 0x2a41a544398872 0x2a421a5c7cf031a 0x11242d046418242) (w 0x6ec0c6464d8ade 0x194609d82930302 0x3542e38a9b0c75 0x9040d2466f8172)))))) (q (q (q (q (q (w 0x6561d68194834b 0x11a61e9846907ad 0x1732338c13b1609 0x2cc0cd84b914e2) (w 0x66e03680e10172 0x1fdc33dc34f09c9 0x19b4341c28f0b02 0x4ec503891b0c26)) (q (w 0x66e2ae81190336 0x61a343c9190bc5 0x1014219405d80ba 0x68433d84e0830f) (w 0x13ac0a8848e8343 0x19ee19886ec89c3 0x1af40da88b307d5 0x1bac0068aba8d2b))) (q (q (w 0x1bbc53a81bb110a 0x16040c6834f0dc6 0x1a8e45084fd0aba 0x1b9a360c1a50dcd) (w 0x1b0444d86eb001a 0x58c4cb849c8d8f 0x14dc1d486a30522 0x164c17b82ff0786)) (q (w 0x1bbc15582a90d8e 0x1aea1e1c6c10922 0x344cb834b0a26 0x10a421784ff0dd6) (w 0xf0c3bd88cd05ee 0x1b0437186ef0922 0xf0e2d989c88697 0xa5c12681510445)))) (q (q (q (w 0x11602285d08d47 0xa7435dc14f0499 0x1b1e0a8824c8d83 0x1a1a369c07b12e9) (w 0x101c1ff81bb1236 0x1fdc08c8629059e 0x1a1e2ae828f0f9e 0x172c4af85670f75)) (q (w 0x289c332866b1076 0x92a2b3c57b09ca 0x70c2b3424b8896 0x1be62da892e8dc3) (w 0x92a37dc2870bdd 0xa8c14d860115de 0x69437486f50d7a 0x46c342824b8dce))) (q (q (w 0x8c40b286ea8dfb 0x22cc1be85248dff 0x146c3fb88f909c6 0x13f437585bb0a3a) (w 0xaa4264816509f6 0x1dec379855d1142 0x9d41a581a50b06 0x1b9c37186ef0dd2)) (q (w 0x6fc02485128697 0x210c3a986131426 0x11d434288b30f72 0xaac37186ef132e) (w 0x12622086e70552 0x20e425283a108d1 0x1bbc30981bf0686 0x1bd42ae86e70dc6))))) (q (q (q (q (w 0x1bd422080490d2a 0x12615482ab054e 0x13f402487d70dd5 0x1bfc3bd88a10de6) (w 0xd2c24886e70dea 0x47c1f840498d42 0x7c40b981170d0a 0x140c0da895103d2)) (q (w 0x236c48b84e70d7a 0x46423183871536 0xa9c37186e7053e 0x7a602486f90d42) (w 0x14d414287850541 0x2be214fc5951672 0xa7c28181e90f26 0x1b8c08c88db1536))) (q (q (w 0x1a84024891709ce 0x218429541e98dce 0x9741eb805513da 0x165415384fb0882) (w 0x2ae42a0855b0b32 0x7a437585b91312 0x1a841a5804909ce 0x9a437040498922)) (q (w 0x2754202881902b6 0x11820adc55d0ef6 0x286c37a840507ea 0x7a637380490dee) (w 0xa7e21f83970f45 0xe1c11983ad06e9 0x484431847b04fe 0x12444cb86a1033e)))) (q (q (q (w 0x8c4379829f087e 0x12414fc6f70b66 0x210a024c1e90dd6 0x2b1c0d841e9817a) (w 0x1ba21a5c28f017a 0x1263738049133a 0x3f20cac56f0329 0x231a1bac0750192)) (q (w 0x118c4ba84af0536 0x46446c868508c2 0x1af437786eb022e 0xdf637386f70dc6) (w 0x18ac0dc81ed0781 0x12f43e885b903f2 0x47c1be41b9890a 0x6e437581170d0a))) (q (q (w 0xec17783430fa2 0x240413782e3006a 0x121435e8a1b09ce 0x12437684bd0d42) (w 0x1b9c1a583308373 0x1a8425e81b90dea 0xcc2024c0490dda 0x6e637a86e7039a)) (q (w 0xec22b83df0565 0x3c27384871202 0x12421081b9090a 0xd2c35041b98d7a) (w 0x17ac50a41ed8dce 0x6e437581ed0dea 0xcfa0dcc4bd0662 0x2254273858d03b2))))))) (q (q (q (w 0x23342cb86f50ab6 0x6e437684ff0556 0xace37c86fe83db 0xb1c0db82370541) (w 0x163442a82850bc6 0x165c29a855b0a66 0xcfe37386e30dde 0x30c2f181b50409)) (q (w 0x1b8c35e86ef0582 0x44c37e42058dce 0xa1410282cf06fb 0xf5c0ac8a6a840b) (w 0x8142c68541058a 0x12d4165833f054e 0x8162bb86ed0de6 0xb16172838b0631))) (q (q (w 0xf3a19fc8e50591 0x1bcc35083df0136 0x12d4210854108ae 0xb221e0c6ed0de6) (w 0xf042c6828506fa 0x15dc21082050b26 0x7b4024842b084a 0x1bb415986f3096a)) (w 0x102c4e70372 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66527433515093),(5,81922609545268),(6,123703179010133),(7,2040039),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(18,3136185197056112009221),(19,10773281390098171396133),(25,123615875086331373792002073),(26,1613965),(27,1842040974185308206),(28,123709890871429),(30,7231862344207974834228),(34,15089756444153048276996),(36,120957554114600),(37,69827377356839),(43,891803995416363143),(46,3837138962656105013255),(49,238713322386694149),(51,22541666254865),(63,990906280989720749),(64,1315084628981489668),(65,20771662155538044174073443522212905004),(69,589329282504815951789214261414),(71,876630),(72,69823399128548118870745222),(73,139103723774005),(76,8486398587000874860689),(77,60150258176829303877337113),(82,10773137257317103992836),(83,138555176222816),(84,68725852823612),(85,9445881521099062771887),(86,1044962121573064870),(87,14429610036),(96,309514329667076999896671682592),(97,53332018831392),(99,10000425012),(100,10000310324),(101,81923415244853),(104,1153061706769203362),(117,122058542588046),(122,16710942804),(130,67405289149334536252956812),(134,8191291221915823628433),(139,53332622385169),(142,139103657795686),(147,15089819494550180372486),(148,436896998315434009),(149,68725651152941),(150,140204712927439),(151,468430990793367584),(155,6014201564716610035733),(158,238718270792998917),(159,1315075283132653572),(160,1315079681447600132),(161,95119098552372),(164,544974042382540825),(165,11342749748),(167,95118829854772),(168,11611185204),(170,11074052148),(171,774711505958502453),(173,38388006936217796808974402),(177,32038674249289998237229062),(178,1135044006570106920),(179,127556503576740),(188,1035923583082487942),(190,3837305617285546057753),(195,563009333559468085),(196,9445872504003532390573),(198,69827377856572),(201,31435871780660139377500169),(202,140202833830103),(205,2576175536713918174862334287487001),(207,1148541614937571473),(208,1639378990081204277),(209,8389484597),(210,8322211925),(211,563000534983155748),(213,8486502191235264528531),(214,75318694191124),(215,495453140528382039),(216,382843355748802585),(217,102266259734690),(220,1040452474631421992),(223,1010196854899825853960200667180),(226,17114800180),(227,105016045478050),(228,68725986926624),(229,1062977067019214981),(230,1044903839536947253),(233,1067474069577007252),(242,468430990793498671),(243,81922609283096),(244,46732801155089),(245,262468980880201815603684622340),(246,66498852935430863082348584),(249,1153051262549614759),(250,8302021209458958532742),(251,1044962122311327879),(252,1139538264174731440),(253,69825095983126),(258,76472675626384014887886888),(262,544979540074897433),(267,936843840987472014),(271,11953958580309222031364),(272,1466420),(273,1148513574035144756),(274,3173137230899041058820),(277,9445881522747592065110),(278,8053899348),(279,12819202210),(280,16711950551),(281,981897982156013608),(287,103916265316404),(288,16979255381),(289,101715899752500),(290,4686035998007800537120),(291,1139508573870653492),(292,9408857406568056324258),(293,6973625952570270777384),(294,846774597487591476),(295,8043730788922128744582),(296,8781663611061588770958),(297,1008919579920130144),(303,12416524340),(304,16711622708),(306,136351858360373),(307,16711876660),(309,468430991934496847),(310,16980295704),(311,15839584452),(312,17114652870),(314,139102583586856),(315,76170443977821176980406325),(318,53332153065504),(319,9445881507354093674656),(320,262472306053458114634320543810),(321,139104865665144),(331,103915527094324),(332,1139514621251829812),(333,139100905914530),(334,12684992564),(335,68010194889081610597883944),(336,16980090932),(338,8191282214715092369552),(342,2576175536713659888930002244747324),(344,140200551743650),(345,1121517267924090920),(347,62871005538427247334113413),(349,1117015317564506310),(354,468427693265363014),(357,8523726907),(360,80273342496835),(365,887298196832829572),(366,896305396087570564),(367,950348591616016516),(368,124804368744580),(372,8301823051074750234764),(373,98531291680774055686422596),(375,13691822212),(377,89618654371945),(380,139103657705574),(383,463922444504342535),(384,1648386740299874350),(388,981900731069595794),(389,126457663250566),(390,88859885128367218314510359),(391,139103322169489),(393,8707750515283405938852),(400,66527634972742),(401,1134975281522974741),(402,2031683),(404,224307687555116),(405,382835108136353817),(406,1117015867790123206),(407,15053020595190753755202),(408,1892404),(409,923326993851793540),(410,4686036000755170132021),(411,8559852246888528388117),(412,932334193106534532),(413,16913186940),(414,986377388634980484),(415,4161118240),(416,7895769466833195147289),(419,16980435165),(421,1044903838731378713),(424,563017027187785773),(426,56630687997974),(428,76775349870719781284741294),(429,9408965495159814340742),(435,69827377635407),(437,68725651185684),(438,38387453479846891496267846),(440,8228243270603300470824),(441,414377898989232148),(442,8117414157132810461236),(443,631424986422665533904655990951),(444,16711663668),(447,131406136795343),(448,140202431152343),(449,1148536116372553888),(457,2150158270771006118242927549612052),(460,9335065932172624306196),(463,140202430939296),(465,1144052860663316669),(469,56630687506451),(472,119860593467525),(473,633902377916765225922283413596),(481,140202833731774),(482,9335043388883439091857),(483,9335065933273747816608),(484,32038674262801896899411984),(485,29138736037893),(486,7674638263316085088398),(497,119688268305299409180672066),(498,52232909922324),(501,8191129080232797339664),(502,2535568627544799430176282276905004),(503,968387730613411945),(505,38388006936220543708807228),(506,92365486620705),(507,468400752277372935),(508,3911124121526621863942),(517,67294743390343628106073905321132367893),(518,25994340362177373765050388),(519,307041169708493863709275947074),(527,9445881507353757843618),(529,2535563672762438451610998977085456),(531,140204444344510),(537,68726725247029),(538,311992929939422362203222278210),(539,123709756735703),(540,140202833830033),(545,1144038008866938967),(551,140204712845519),(557,1153061709319610530),(563,963862687355043880),(565,1338760365869130634451910846971913),(566,17114833111),(568,2576175536713955068366426772914242),(569,68725584339012),(570,1153045214564941969),(575,124809201172684),(577,12617850932),(585,81916367994905),(586,68723033874464),(589,53330340814865),(592,1144038014772559993),(593,109414159106183),(594,123708749963454),(595,9261301474976710901950),(596,8302016735549635264633),(598,262471096758649569837196713990),(600,68727664525357),(607,802216581107332641890356527174),(609,104465953792135),(610,490925348289355796),(611,572025875709927444),(616,468418346275381273),(619,17181958363),(620,15436669071),(621,139103321595988),(622,9335178522163913654445),(623,15089828501747556081668),(624,127556503576628),(626,200118431744044),(636,12752191540),(640,13503588686185123004494),(641,314470321470415540720478142508),(643,262471096758649569836190138393),(644,1044962122311000230),(647,139103255052384),(648,140203303690415),(649,572025879132741702),(651,1144045712428351662),(653,50779496524210751244927001),(654,140754200363060),(655,1148557007630123060),(656,140754602909886),(662,103365100077108),(681,79170474549257),(682,140204444508385),(683,1139490979067232343),(687,314468810313127516583130972166),(691,21104030004188964618594278248811020332),(696,1148555905367113890),(697,17114267700),(698,756686660007526440),(700,563017579627978772),(706,16845758630),(709,12349448244),(718,1139530566855147724),(719,16980385844),(721,12752068660),(726,4464607518428148318249),(728,139104999972916),(731,436895896656224281),(735,1751936540138848260),(736,123708951216273),(737,200118431686700),(738,2576128482901322207637952239026180),(739,1787965337157812228),(740,4058752127208035762198),(741,1751958533056086060),(742,1823994134176776196),(743,3318039),(744,1842008532686258180),(745,139103322226833),(746,2576128482901322207637952708911110),(747,7674566190327542120583),(748,3252501),(749,9297717512833279008793),(750,1008859098793811989),(751,3252503),(752,1819512527668027438),(753,262470492037476332793191841836),(754,3350807),(755,8486511172590022500448),(756,3219739),(758,9408979019704269529184),(759,32989308690452),(761,3219749),(762,3252517),(763,1139466786656657432),(765,3350821),(766,9335065933273747808416),(768,122057334734993),(769,1035947775090065607),(771,3350823),(772,1769972931565568044),(773,1787960941393371154),(774,1783483730447679532),(775,828690920886181896),(776,1819512527466643500),(777,1842030525603495980),(778,68722496970784),(780,4021858608821228085286),(781,4095636594410358423596),(782,2576175536713659888931101622157374),(783,46733271146501),(785,17114800344),(786,262471096758649569834780794900),(787,999894786331918496),(788,69827176136751),(790,631415917375819353564583698484),(791,3252549),(792,3318085),(794,3252551),(795,14942340130748496445506),(796,756685010740740136),(797,14610298737421724516418),(798,171520758116787438012234715197076230316050),(799,563003285440167961),(800,140752589668557),(801,262472305868950137102397882384),(802,1117016417478754424),(803,3318097),(804,1153061707440685272),(805,6510313489),(806,1153061708313092311),(807,3318109),(808,38388006927186405009727526),(810,1580799754298769412),(811,3318111),(812,80273342496875),(814,80273342496852),(815,1134987379439861884),(816,1143994578694602878),(817,963850593599782998),(819,1035908187637710950),(823,1182071540700742911100902374766373612128714758),(824,4021858611570007154696),(825,80273342496792),(828,1008886589873487968),(829,92365822263336),(830,15503655084),(831,1117016417612955768),(833,1639378992027312172),(835,38388006936217794929664025),(836,2150098844208105591415719610859524),(846,1139534415548506272),(849,9408641213993927737396),(851,2150098844208105591415721020260358),(857,14647012043646870560774),(861,6936777507566152359988),(863,1035920281392979992),(864,801735851360952372),(865,1117012568181407864),(867,846774598091571252),(868,102266460979345),(872,139103388901540),(873,936861434180272273),(874,1783494178089844768),(875,1153052362061652173),(876,140204444549304),(882,1153060607593136290),(888,4612231001816760229913),(892,139104932823208),(893,3959857172),(899,47830903496711),(904,29139474259987),(906,2150168177918503742550628370685956),(908,1148557008301646014),(910,468427692728123400),(912,2515281263158676100723159224303636),(913,66526292647977),(915,1116972980930379896),(917,131400163344446),(919,17114652807),(930,9372062951427111821353),(931,57180980633668),(937,1819524075560099884),(942,4021867631414518071340),(949,563017029469773901),(955,56631157776466),(957,69827377741886),(959,779213455983067284),(960,68725181653069),(961,69825297276990),(963,56631157776406),(964,1071984270166614182),(965,140754468946140),(967,17114833058),(968,1135033558257049705),(970,15905816660),(971,562979093835259945),(972,563000534983155732),(973,17114267814),(974,17114267826),(975,136904298914002),(976,29140078297108),(979,2875675),(980,123709890871443),(981,140754468700348),(984,1153060607593390268),(987,563003285574426692),(992,1139534415481462938),(993,572010485164728345),(994,382843355748802580),(997,1507491),(999,69827377725500),(1000,127558517137613),(1002,69827377725493),(1004,45633759518740),(1008,1787965337627672585),(1010,15570935971),(1011,1148557009174143191),(1012,7010564445921127768089),(1013,32039670540121858879045636),(1014,3837197513300155637798),(1017,563009333223923732),(1018,117661570228358),(1019,68727664902197),(1020,68726724927508),(1021,140752589643984),(1024,16980336855),(1025,1139538264241840292),(1026,262463237744567271133242507268),(1027,81919790981188),(1028,553977392339886100),(1030,999917878962077875),(1032,140204511707358),(1033,137454121795771),(1035,1918569481602930360324),(1036,69827377856604),(1037,1153058409375596758),(1039,53330475188249),(1040,563003283896442905),(1041,68723637919776),(1042,6510329873),(1043,936845489248256136),(1044,68723033899040),(1046,1116977928732704888),(1051,17046528094),(1052,563017029335531597),(1053,32947139699609123953328172),(1057,1677885457),(1058,563000536660877337),(1061,563003285439946777),(1062,463918594938707993),(1063,68725651431484),(1065,563003286044188704),(1066,53332018872397),(1067,139103792021668),(1070,8707709976289488437393),(1071,139104932921528),(1075,391850002898657289),(1077,572025878663045173),(1078,14647097636781151133702),(1082,14094074003),(1084,563003285440167968),(1088,68010194893611054185111712),(1089,468400752277372953),(1090,53330340872217),(1091,9298194909241751183401),(1092,127558852591782),(1095,118761685827731),(1098,554003234286264358),(1100,1153061709319749822),(1103,414377900465856583),(1104,69827377872990),(1105,69825901322327),(1112,15503769766),(1113,68722496839697),(1114,56630687973398),(1115,77379554490089513927573649),(1118,16980148387),(1120,122058140147872),(1122,8301827554674377588872),(1124,17181909176),(1126,69827377872958),(1128,138004548583588),(1131,138003206561990),(1132,53332421550148),(1133,572010485097603104),(1134,140204712845502),(1136,25389988159855548705161222),(1141,22542136057878),(1144,8389361723),(1145,69827176046639),(1146,3837386691973973835783),(1147,69825296998447),(1148,2535563671855448907461402672087084),(1150,3837107434709061795847),(1152,16980435108),(1153,15503909071),(1154,139103254085719),(1155,140204712902846),(1156,468430992672219143),(1157,382828510462550021),(1158,468430992672809039),(1159,1135029716073300092),(1160,468396903785332761),(1162,8523702366),(1163,8523595835),(1164,572024229395554336),(1165,69827377455136),(1166,25389988159855548839403526),(1167,108312969494662),(1168,22542136057876),(1169,1116971880478351369),(1171,1148555359436914878),(1172,127006345150599),(1176,855775192692465684),(1177,932341890627543180),(1178,12752142375),(1180,57177356402705),(1181,9334899274795613192337),(1182,68725584339004),(1183,1819512527466668073),(1184,69822209974304),(1185,127558852821167),(1186,981902380337037398),(1187,4649056922773817245740),(1188,1148548762098712766),(1189,2576128491365168170659189658861612),(1190,468430992672366599),(1192,9335115471767049961634),(1193,122060287959111),(1195,9445881498007372169389),(1199,122408425186410819356295234),(1200,119688342092277903713206338),(1201,122609975935060),(1204,122060220809287),(1205,8560329703775375245478),(1207,1335359),(1209,1013422626436186257),(1210,936844940499099788),(1211,104465551466671),(1214,13691822217),(1215,51133398310982),(1216,32988368936977),(1217,11946811558),(1221,127557107744932),(1222,126451958226968),(1224,1035946675981140102),(1225,126458334470291),(1227,126455112474729),(1228,15839584420),(1233,16980582584),(1235,16980385980),(1237,436899747497435168),(1238,563003285842878496),(1239,68725651120160),(1240,5704802357),(1242,1044962118687047842),(1243,68725986992195),(1244,468427692258238472),(1247,13429792702691499802700),(1248,1013423728363954336),(1250,69825498636355),(1251,5839020054),(1254,10773344424549230477316),(1256,8120721449),(1258,563017030140862524),(1260,722988416932649641539545645060),(1261,50583239565331),(1262,118761685926095),(1263,53330475032593),(1265,999917878962151559),(1266,140754468946125),(1269,9445881522748060868640),(1271,138003609223383),(1272,1139500321626857493),(1274,67103316034408606292033668),(1275,6979870728),(1276,69827377520690),(1279,123153825849411),(1281,923334691372802184),(1283,69822142816288),(1284,1153061709319626942),(1285,14698610903),(1286,11946737727),(1287,12349390995),(1288,17114218662),(1289,14942245541958624911366),(1290,139103322210492),(1293,17114833116),(1296,17114833118),(1298,13429792686196140769324),(1299,69825498677327),(1301,9408965508355497230498),(1307,1148545463832068262),(1312,563000534513369133),(1314,563003285440069692),(1315,119860593524760),(1316,1153061709319610556),(1317,16912310364),(1319,53329065615382),(1320,129757942677573),(1321,88255421988844984502124548),(1322,136904365940932),(1325,752158315597078553),(1326,391835709717291015),(1327,1315075283132653589),(1328,8389492795),(1329,15089733919008555704326),(1330,851277648030400656),(1331,13691822245),(1332,16980582588),(1336,3837386660635610390535),(1338,314473646016437503046470615084),(1340,9335183032362355490978),(1342,53329065615380),(1343,77380403053828803833544864),(1344,495453140528414807),(1346,1324083581899038729),(1347,311992929976338370547801489474),(1348,999893686149185678),(1350,140202162667718),(1352,1153045214564819104),(1353,68727664771117),(1355,468399103009914905),(1356,17114833121),(1359,16980582569),(1360,633902075611568394063066824878),(1362,14429618323),(1363,20605184110272963916698432820180697120),(1365,544961945942655001),(1367,1008926177124515936),(1368,468412297619251205),(1369,139103053660184),(1370,122060287959187),(1372,1153060608667254963),(1375,69824827506767),(1376,7674638256168252833927),(1380,138001058357342),(1386,29140346839060),(1387,17114652838),(1389,391835709247488007),(1390,382835107062530056),(1391,122106119944511073196294188),(1392,68723436593188),(1393,563003285440143392),(1395,572024229798330447),(1396,923334141616988300),(1397,572024229798355023),(1398,999917878961963174),(1400,126457663250599),(1402,1842030525804879918),(1403,15089819494548301291526),(1404,53330475089945),(1406,628945781760990156851004973196),(1407,1319612968828518444),(1408,68726725238869),(1411,999917328065298598),(1412,10805035056),(1413,140203236442318),(1415,468400752277356569),(1416,122060220710995),(1417,8707854109071898083461),(1420,8486502177488550289568),(1421,1148544363917623464),(1423,1567320846489067599),(1426,17114833127),(1427,468422194566078471),(1431,29140078370836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610296 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x174c34281e90d41 0x1bac50a82a10dce 0x8160248421040a 0x3642e68adf102d) (w 0x30c18f83a70042 0x20ec172838b1072 0x206417d81c307f2 0x10ac20289d508e2)) (q (w 0xdf62ae84b5084a 0xe9c18f82fb0d65 0xef41db87810a26 0x12d440c85c309ca) (w 0x127c542831c8783 0x23e4281836906ca 0x17fc1e0840907c2 0xdc304860d0cda))) (q (q (w 0xf3e25a82890522 0x164c24f82211269 0x157426384b1054e 0x1d741b782ca87c3) (w 0xed41f043f19076 0xfc414083690e8e 0x63405487cf0812 0x81437a837d079e)) (q (w 0xacc37984b503da 0x12437386e30dde 0x7b60dc86ed077e 0x76647981d91129) (w 0x20ea102c11f0495 0x69c05481c110aa 0x1bbc1478433109e 0x1b9c37a84050dc6)))) (q (q (q (w 0x1d740eb862c8497 0x2c0454980b1023e 0x1bbc21a83e707ca 0x23c437b86e30d7a) (w 0xa0637386f5080a 0x18fc17d8021102d 0xb1418f83bd074e 0x101417288550716)) (q (w 0x192c342824b0502 0x59420286f3096a 0x1bb41df80490dea 0x286c37381ed0372) (w 0x1bda125c1ed0dee 0x1192140c1ed1436 0xa0437a840507ea 0x92e373824b0712))) (q (q (w 0x92c37581ed053d 0x265a0dcc1b90dda 0x73433d84670922 0x119c00684b30dd6) (w 0x1b9c0dc86e9034a 0x14740f4868483db 0x1a8426485bb08ea 0x59437586e70842)) (q (w 0x6e413a81ed0de6 0x146c19840498092 0xfec20d86f50d42 0x16820b2c0490dce) (w 0x160437b855b0a2a 0x1af414282970f9e 0x7b60a8841e8373 0x2c42ba803f07f1))))) (q (q (q (q (w 0x2332125c6e70dde 0x1d4c308827589fe 0xa7e1d783d68503 0x18e401f8a1307f1) (w 0x15745498281053e 0x14b40aa81ed0dee 0x1b8c35e86ef0372 0x23c400686e9087a)) (q (w 0x1bcc0b286ed0496 0x8cc1b086a10a36 0x106c37a84190826 0x12423783fb0dce) (w 0x554057863882cb 0x59418281b90a5a 0x34374843d08de 0x1a8428d86f30496))) (q (q (w 0x1064209823306c2 0xfec373841b0dea 0x145451541658092 0x1f3c2c086f70ab6) (w 0x14b41428297053a 0x1af455a863902aa 0x1241fd86a10a36 0x92c0b289e30dce)) (q (w 0x1bcc00686e9087a 0x1064209823306c2 0xfec20d86f50a36 0x59637386a10092) (w 0xde40dcc58b045d 0x1bd428d86bd04c2 0x1a8402483fb0836 0xca20b2c1650dce)))) (q (q (q (w 0x2154219813f0bf6 0xa3c4ea8533034e 0x29020f6c36b017e 0xa3c4ea81ed0a6a) (w 0xa24571856683db 0x1f3c40c81c30232 0x1b9c1fd86e30dde 0x1a840b286eb0092)) (q (w 0x75c11086a28387 0x92c47881bf0c26 0x11941c4838b135e 0x70c37b851b0232) (w 0x1b8c35e86ef0d42 0x594375804907f6 0x113c11941c38dce 0x1bd40248415083a))) (q (q (w 0x1b9c0e181a50dd2 0x54c02d83ea8503 0xfc17d82df063a 0xee4171886d091a) (w 0xf5c1d083af076e 0x1bb427386e30d7a 0x69437483ef1206 0x1bd420a841d0466)) (q (w 0xfec22f84210386 0x1bac37386f30092 0x26c350405b82ca 0x8cc1f7805b053f) (w 0x1ba437a8415083a 0x1bcc02481c3034a 0x16e0b286eb0dce 0xbc418e8a850939)))))) (q (q (q (q (q (w 0x16c2a2848107ae 0x1ba41f789030dda 0x105420e8233034a 0x181421081c30dea) (w 0x117c377896112be 0x1b9c379804907f6 0x1bac14086f70dc6 0x21b41fc405b82ca)) (q (w 0xb141d089688567 0x117c210805b10aa 0x1bac37983ef07f6 0xa0437b84ff02ca) (w 0x107411989030dda 0x1ba437a8049082a 0x16e37381c3034a 0x1bbc22e85070d41))) (q (q (w 0xca61c583610dce 0x1144044829f0709 0x16c1c3838d0d0a 0x69437483ef09f6) (w 0x12420a841d0466 0x1bac37981c30dea 0x126202dc6e702ca 0x16542988533113e)) (q (w 0x215214fc6e70652 0xbec15989611622 0xd8437186ef05e2 0x108420a841d0466) (w 0xca637383fb08be 0x127c4b080430565 0x117c19482c5063a 0x1bcc1f7805b053e)))) (q (q (q (w 0x1bac1fd86e30dde 0x240c376836102ca 0x12420a841d0466 0x70c0d286e90dea) (w 0x10e14086f70dce 0x2f442182050d09 0x1b9c0218a690d42 0x265a021c1c30dea)) (q (w 0x934406809b0606 0xdc44f1863902aa 0x1ba435083df015e 0x10c12582a1034a) (w 0x59437586f3144e 0xfec14086f70dce 0x12420a841d0466 0x29a2024c1c30dea))) (q (q (w 0x1bd402180490542 0xd1431240438386 0x201c1264049877a 0x26e058824c80b7) (w 0x5962dc82a10b1d 0x1ec20e1c4bb07ed 0x111445b4205882e 0x92e21084748467)) (q (w 0x1712140c4db0d15 0x1bc393429f80c6 0x29d2162c04300e2 0x10bc1b6430387e2) (w 0x2752194c36709fa 0x1afc3568483050a 0xcc43548005001a 0x9b435c86b70aba))))) (q (q (q (q (w 0x5cc4c1426d877e 0x124419a833082e7 0x298404143678d4a 0x183433683c08107) (w 0xdb6144857b006e 0x1f3c05484091075 0x13f427f808306da 0x1a9425885990b2e)) (q (w 0xd9c357855d0d62 0x10a041c6a9054e 0xed42f743678906 0x1ae21b6c28911e2) (w 0xeca041c0830572 0x84022437187f6 0x1fca010c31f0632 0xec44c54045880a))) (q (q (w 0x14fc2c443198026 0x139c26485b50912 0x106c37c431f8542 0x2f4398437d953e) (w 0x29f43a043858d56 0xe161c286ab06fa 0x8fc4d1431f863e 0x8fe1c2831f14d2)) (q (w 0x206a0a5c14b0085 0x10c1be84cf0b6a 0x25dc532423f847e 0x1b5c29584cb0d92) (w 0x13ec34e8945072e 0x15b42cc8595054e 0x1e2c55c855b0ad6 0x8ac3a684e70d9a)))) (q (q (q (w 0xe5c1e384210b72 0x1e2c2b5869d128a 0x269c09085b90836 0xc7e395852a8457) (w 0x6920cec19d0085 0x12dc002437d8f6e 0xec60078992870b 0x2aba1e0c4cd0085)) (q (w 0x20b21e3c4510896 0xf3e087810b010a 0x18721f0c36f0c35 0x2140bc43e78812) (w 0x114c300810f0352 0x1435443eb8572 0x9741f586ab07df 0x1afc15c869f0442))) (q (q (w 0x7142b9825f0d6a 0x716089811b0d02 0xae42d18b1904b9 0x1ab40898221088e) (w 0x88458d41c5838a 0xfc412f879c87e3 0x1439943f18442 0x1d543a085e707eb)) (q (w 0x28441bc85a307d6 0xfc4367868f0572 0x46408a81130442 0x53c29641c5838a) (w 0xfc619881c487d7 0x1a3434b800d0d15 0x2c006866287ef 0x9b613686aa87f3))))))) (q (q (q (q (q (q (w 0x2442026c04d0bad 0x6e427c441582b2 0x46434741b98f96 0x46c35644338d02) (w 0x1d4174443d822a 0x1ec2eb4075810e 0x8bc30084c30cfe 0xe7436d8085042e)) (q (w 0xa5c35d862688bf 0x1440f881e70ce6 0x9740578441021e 0x25c01e44678442) (w 0x53c1ae835703aa 0x79c3398a4701fa 0x224074829d00f2 0x43c085860100a2))) (q (q (w 0xf6110825d015e 0x1aa44ea82bf0ef5 0x10cc01e84210aba 0x20c233843d0d5a) (w 0x9b435c869f0226 0xfc40dc82610d6a 0x128c46b84dc807b 0x39c08183df0366)) (q (w 0x1ec33980fb02e6 0x11445598a4706ea 0x200415080af0442 0x40e10981d4812f) (w 0x1a7c1e2824309de 0x53e03c81a90542 0x22408480f1048d 0x25c300814f1566)))) (q (q (q (w 0x44c110843d0866 0xf435b826d0d3e 0x6e413086b507e2 0x106c2778164812f) (w 0x1adc04b8467045e 0x1a7c35a826d007a 0x6e413083f10226 0xb7422083d6807b)) (q (w 0x4c2ce801d0032 0x1a742a0856b09da 0x106c08985b102ca 0x7c18786cc812f) (w 0x6c00880170aae 0x7e01e8115012e 0x25e40c8b0107cd 0x11ca078c34902f9))) (q (q (w 0x3c430e83e5026e 0x166436280970976 0x1b744b786cb0aba 0x25e1df86df0db6) (w 0x3c6127801313e9 0x3f430e82850151 0xccc064807d064a 0x1f63bd83430832)) (q (w 0x324300807901ed 0x104c074833d03ea 0x2702054c441015e 0x53e14e8297045e) (w 0xfac11789c10c4d 0x3c419c80c9029e 0x23c220807d0152 0x94203ec0af077e))))) (q (q (q (q (w 0x236220808d060a 0xe5c03f82e308e5 0x20e4184861d0832 0xf5c1d083ad064a) (w 0x15741df808f0882 0xb8c239861c8153 0x10641cb807f064a 0x42407480190686)) (q (w 0x189c04680a900a6 0x233427d807d02e6 0x23c22080af0442 0xe41ba4053877e) (w 0x284499808500e6 0xe74109829d042e 0xe6220860100f2 0x14c15382c10fd1))) (q (q (w 0xe425d86990442 0x7c1df808f012e 0x4541f882610232 0x6e412f80430226) (w 0x1a6c3458697007a 0xefc04780970072 0x10c13083f10226 0x46408a81b904be)) (q (w 0xdd201cc01f007a 0x14e1e78601053a 0xa5c1ba804d0e4d 0x14c33f807b12ea) (w 0x88412e85c10c8a 0x191407d404d873a 0x84c10b893301fe 0xad4117829700f2)))) (q (q (q (w 0x1360268053873a 0x21c174807b0cfd 0x1f61ce8297021a 0x3e2046c5c10c89) (w 0x13404bc0e5018e 0x1a5c029807d011a 0xfe40428106809b 0x14e04b837501f2)) (q (w 0x1f61fc80ef1581 0x1972046c5c10031 0x1ec0468663001a 0x39c364807d01fa) (w 0xdd41ce805301d2 0x1f407d4053812e 0x8bc03c821301fa 0xe741ba809700a6))) (q (q (w 0x7416f854a80a7 0x1ec00c847f0746 0xba403a84450876 0xa5c117810d010e) (w 0x1d61ce8221053a 0x39c04682b705b9 0x85c084822f01ca 0x1084254808904a2)) (q (w 0xafc466877b09f6 0xcec250855d0b02 0x14c1fd84130832 0x13400f839d00ea) (w 0x6e4130803d022a 0xfdc1f880390226 0xf408a81b904c2 0x34365401f8072)))))) (q (q (q (q (q (w 0xe400f86db0d9a 0x1d3a00fc1b904c2 0x186447c40398662 0x9743e7818d02b2) (w 0x13fc27e82a7057e 0x13648b88a10ef6 0x97411780790205 0x2aac441813902b2)) (q (w 0xa8427387550d9e 0x1d3c399804d0eae 0x97c02182210662 0x1d4438b81150866) (w 0x98400f83f10eb2 0x13601e81190372 0x29c427e8a130e41 0x1ccc19880270e9e))) (q (q (w 0x158c2f887510e2e 0x16643c1893f0b96 0xb043bd89170b36 0x10c02681ff0406) (w 0xfc43ac875104be 0xf408c81b9003e 0x2abc20e83c4804f 0x84c0ea89330486)) (q (w 0x18040d484ef00f2 0x1b3c150850f1002 0x1dfc1cd8252809b 0x138c0ea831f0486) (w 0x15743e78819057e 0x84c03c8933053a 0xe6c10b40538226 0x19e407480850032)))) (q (q (q (w 0x14c1fd837501f6 0xa7403c82131266 0x16f436780af0c02 0x9c210804d0eae) (w 0x1d6408981150866 0x6e4130801f07e2 0x1d02013c03d0232 0x7c3aa802707ea)) (q (w 0xf408c81b904c2 0x9c19885e6804f 0xf408c801f0eaa 0x7e0dc826104be) (w 0xbba013c5b90409 0xcba01ec2db0fca 0x12b4239842315ee 0xeec1d28642809b))) (q (q (w 0x13436e89f11086 0x134418d836305f6 0x1b432e82ef0686 0x12f4021869f0cce) (w 0x196401e84b30996 0x115c16d82e305a2 0x136264851c807b 0x26a029c28500b5)) (q (w 0x14c522405b850a 0x2f434f4053880a 0x4d42028053077a 0x10c4f88a7c80a7) (w 0xb8436e86d10d3e 0xb6c01e8679123e 0xb8c32e80530cba 0xb6c01e8679123e))))) (q (q (q (q (w 0x1d632f88bd007b 0x1c3a03ec31508c5 0x6c03a408d834a 0x25e22083c680eb) (w 0x9fa04dc43d0865 0x9140d240a98b66 0x39e0918232818f 0x6aa077c76b0349)) (q (w 0x16cc20f40f1875e 0x3f6269875c81f3 0x762081c4d31075 0x1574314410d83ba) (w 0x4d617e83288247 0x10a012c0bb0049 0x844021414f841e 0x5160a2804282cb))) (q (q (w 0x10a0a1c1430085 0x1304021417d8996 0x6e613180428357 0x10a0ecc2150085) (w 0x1c402141dd8416 0x1be037804280e3 0x10a0f3c25f0085 0x5ac021416982d2)) (q (w 0x5c60b8804282d7 0x10a0b7c16f0085 0x5340214147828e 0x63e0c78042829b) (w 0x10a0c5c18b0085 0x5b402141918322 0x65e0cb804282db 0x5e2021c1990085)))) (q (q (q (w 0x5ec0ab417982f6 0x1ce0bd807282af 0x18f20bdc17b04c9 0xaec1eb419989aa) (w 0xb8427384870992 0x167416f82dd007a 0x1d41998339067a 0x56c04b41f58cbe)) (q (w 0x2064330415b8842 0x114c0ad8660840b 0xb74168865907ae 0x19740fa833305be) (w 0xa4c338818c82b7 0x83e0a5848a8417 0x121c24581cf02ad 0x8460be820e839f))) (q (q (w 0x73a102c2710409 0x5ec3e541cf8992 0xb8401e815b039e 0x8ce0be834a842b) (w 0x8560fa8673042a 0x68436a42438cba 0x2cc2e685c7127e 0x2974031866d0d4e)) (q (w 0x23220d0c28f0066 0x19e42dd82458372 0x19cc32e81f51096 0x340948678848f) (w 0x197412186630ce6 0x1c9c0e782468253 0x4a6170803d0252 0x99a026c5bb009a)))))))) (q (q (q (q (q (q (q (w 0x1341df812907b6 0x4c4245404d8e4e 0xb8401e815b0992 0x13602686630e4e) (w 0xa9c490805b0591 0x4cc3e5825d03ce 0x11041eb82df0262 0x16e09482210ce6)) (q (w 0x1f2c0f381370291 0x16c17882dd0cba 0x4a433981f501c2 0x23cc1e4405b809a) (w 0xf403682108267 0x16c094867305c2 0x16c094801e80b7 0x138c09b804480b7))) (q (q (w 0x56c0988053091a 0x19e40fa82e1007a 0x11632e867300b6 0x138c33382dd0409) (w 0x122c24384b70262 0x4a4170803d0422 0x19e420280050966 0x114331804d001a)) (q (w 0x247406f404d83ea 0x1b400f8a5d1242 0xb441988667109a 0xb840948211009a) (w 0x1143318673007a 0x14e09288c4807b 0x4c60b781ab0085 0x221a09bc8890f21)))) (q (q (q (w 0x10a0bbc16d02ee 0x10e4da8165028e 0x1e4409b84bb009e 0x10a027c6dd02ee) (w 0x283c02240438dba 0x2662017c02f0322 0xbc4da804589d6 0x12ac1bd87f50086)) (q (w 0x1e4409b84bb090a 0x87405240438dba 0x5de57f80a4826f 0x284415c83830549) (w 0x53c03880a08323 0x13c021407780ee 0x1b02027c16f0087 0x6ca064c5430192))) (q (q (w 0x116a0e7c16503ba 0x110439841dd8b56 0x816042817883eb 0x96a108c633043d) (w 0xb4039416d82da 0xefc04982f8805b 0x2b8452f82388127 0x17cc304828b0436)) (q (w 0x200c0a38950848f 0x114c0c8424f89e6 0x95c0f781788323 0x6ca0f7c229141e) (w 0x5940ce425182d2 0xd1432142538782 0x8643cb80fc84bf 0x99614585ee84c7))))) (q (q (q (q (w 0x1b62133c34f01f9 0x71c0cb426d8782 0xaac13a419784aa 0x95621482fe838f) (w 0x161c14c83530155 0x2ae2b484ed1492 0x112432685ed1131 0x279455742758a1e)) (q (w 0x143c227856904ea 0x5c03a42758eae 0xc2c19640758022 0x6ac0b5850884ff) (w 0x6400e805a82d7 0xa6620b84110026 0x121c42b81f914cd 0x1e2c13c853f039e))) (q (q (w 0x139c2bb80750f56 0xec0ab41cf82fa 0x14ba0abc1890077 0x6260be84eb02ca) (w 0x7e60be814b091d 0x234213cc07501a1 0xa9627b815305da 0x4c00e80190251)) (q (w 0x10fc1e185a50ade 0xaee1c88956856f 0x7400c80130079 0x4400b81288027) (w 0x136408440198036 0x4260438204803b 0x14ec1d4813d0e29 0x51c02241298eee)))) (q (q (q (w 0x1e40a781d4808b 0x12220eac147027b 0x9fa102c4f5028e 0xf542a4837b0946) (w 0x114c15c83d11022 0x1cc420281ec8583 0xb460f3857283db 0x8605b83b50041)) (q (w 0xb6e09f85f50cd1 0xb762d5817d13d5 0xb7e1c1839f0025 0x1d62bb80750f1d) (w 0xb02170c11905b9 0xb062a6845313de 0xf7c16081ed0675 0x1d603a80050a9a))) (q (q (w 0x34415885190b51 0x83c0fc84e10a7e 0xb420f6c17d08a6 0x2794009407580ea) (w 0xe042b485ab089e 0x7e425a874283f3 0x12cc0e68791034a 0x65c0b4829683f3)) (q (w 0x79c110819786ce 0x1644179814b0966 0x15341ef807503f2 0x26b408183ec80eb) (w 0x12540e4827d025e 0x26e20fcc4b505ee 0x45c034842112a6 0x8241238616841f)))))) (q (q (q (q (q (w 0x2084414849503b6 0x2b0401e41db8232 0x24cc00983190736 0x5f40a581ed006a) (w 0x76c057811f03b2 0xb8439e820f0d16 0xf7c39b86cb0702 0x1cd425a86a90a9a)) (q (w 0x12fc06041db80ea 0x66401b862f035e 0x7244d6832f0c76 0xb7413e873d025e) (w 0x76c39882f70756 0x1cd425a86a90232 0x164403a87370e1e 0x1d5c2d58274806f))) (q (q (w 0x65a060c23300eb 0x79c367817d0296 0x1ccc35680c10442 0x4743b04037806e) (w 0x4be54c87608183 0x2b720a5ca990d6d 0x17c42df805f1212 0x8f429c821d027e)) (q (w 0x187c0a580bd0472 0x6407c81b51362 0x4b414c412f825e 0x4be0978036825b) (w 0x1e44096c12d039d 0x4be09780370b66 0x4bc0a5c22b0675 0x163a097c037001a)))) (q (q (q (w 0x16cc22784ef0532 0x6cc13d87c0832f 0x9c0cb850d0026 0x9e38c87e7089e) (w 0x1a620cbc4190025 0x9e42758147027a 0xc8c35b85b31086 0x640978285004e)) (q (w 0xdc006814b006e 0xadc1cb8188804f 0x6407c85b30106 0x4f616d8682825f) (w 0x2f4422823d0af2 0x4bc0c4c28f0c3e 0x9c00c80f9036a 0x13143fc4019806e))) (q (q (w 0x1aac05e8189025f 0x34013828f0032 0xa640e74019806e 0x4b62d9812c804f) (w 0x16cc1e185210025 0x76e04480128313 0x594275831303d9 0xdc07c829d0286)) (q (w 0x142c1d940198032 0x142c1b880a88287 0x19040ca80130722 0x2a621f85b30242) (w 0x6c008801700b5 0x12a200cc0370032 0x192423e84130722 0x111c2d981210c82))))) (q (q (q (q (w 0x153400c805b87ba 0x5940544019806e 0x16cc096873d01a2 0x6600c86cb006e) (w 0x16a096c1e102c5 0x6601b854d0032 0xde13280fd0ff1 0x75202dc78f0675)) (q (w 0x5c026419589ea 0x4a008c01b0022 0x113400940178892 0x4600886ca8037) (w 0x282026c16f15ad 0x28608f8079029e 0xc1c0b8806f00ad 0x66026801880af))) (q (q (w 0x9fa026c15f0385 0x152425185a906fe 0x53e1e883d50a82 0x1a220b8c1f102f1) (w 0x15844ea41d590da 0x15241bb41ed8516 0x83e3ce85430f36 0x24ea119c29d0d8d)) (q (w 0x53a123c2a102a2 0xa9c3f4427587be 0x5c6028817084f3 0x6213dc01f0599) (w 0x1440bc427f8976 0x15242d48a110a1a 0x1364546428b8a82 0x237435b428b8516)))) (q (q (q (w 0x1d42db82c18d56 0xb4600c81a5054e 0xa5216dc1a50581 0x6f40a085f50c42) (w 0x88450881590302 0x464442890b04d2 0x147c3ab41bd8032 0x9fc0de42698e82)) (q (w 0x4416882db04d2 0x16fa0dec1a5054e 0x251c33281df0386 0xdb40c3813b0b86) (w 0x1a9442783b7034e 0x1e6405f80b71096 0x14047828f080a 0x2fc25981cc817f))) (q (q (w 0x2fe0de80190b22 0x14442b882a50429 0x69e493872f097a 0x3940d384530515) (w 0x44c087810b05be 0xa3c1538011059e 0x42e22981bd0032 0x42c3a086f10d59)) (q (w 0x276205fc1bd017e 0x251c0df81df0bf6 0x214c1488ae306ca 0x221408c890b10f2) (w 0x101447889b7011e 0x14407582328217 0x28440eb81790446 0xa44144894708a6))))))) (q (q (q (q (q (q (w 0x88400f82cf0662 0x442c883bf011e 0x6f405f8019054e 0x1408586aa834f) (w 0x1382085c0190b22 0x75c111837d05c6 0x16443a1875b128e 0x6425b84b30022)) (q (w 0xa44144810b0662 0x6f40d3801f059e 0x12dc01c410b817e 0x1ab452d8a108073) (w 0x2fc08582210072 0x2ac00b40398032 0x5e2d58907089e 0x2912055c34d01f9))) (q (q (w 0x3f205fc405144a 0x42e2c0857f0812 0x111c0c4c6410311 0xe601c85b3054e) (w 0x69e03a8af90581 0x69c0dec28f003d 0x1401c82cd058e 0x6f416341a78572)) (q (w 0x2c2454841bd859a 0xae421f85b3056e 0xe413d81a70072 0x6f40d380050296) (w 0xe600c84bb0072 0x7b40c380ab1489 0xcac16040ab851e 0xb020c3c019000a)))) (q (q (q (w 0x1d40c3c1870232 0xbd418d41a7800a 0x2b841a7810302fe 0x80c53088f106da) (w 0x6f6147893d1362 0x42c0ea85311299 0x80c0ff81bd0c1a 0x6f6147861f1362)) (q (w 0x1d3a0e1c409006d 0x80c0ff80ab037a 0x2ac15c81a68157 0x6401c8005011e) (w 0xf7c487814e8157 0x4400b85910a9a 0x6fa00bc2b90156 0xb0c57184650712))) (q (q (w 0x172c3098665017e 0x2fe4db840511e2 0x69e2a6845304e9 0x13ac0a8828510b9) (w 0x69c15382b10592 0x5c05f868f038a 0x81c0ff82030156 0xe40fe80190022)) (q (w 0x16a00bc005011e 0x7fc10180bf0022 0x1404780170e82 0x6425d80390032) (w 0x16e0ff80be802f 0x101409585771496 0x1014095805a8157 0xcc415c818680b7))))) (q (q (q (q (w 0x2fe03a8005002e 0x2ae00c80390156 0x5fc0308ae11009 0x2de05b83370636) (w 0x187c05b81c30f31 0x9c419882f1051e 0x7fc3a88717097a 0x5c05f80390406)) (q (w 0x6425d80190156 0x286c0cf8698802f 0x104c0cb40ab887e 0x16cc0fe82bb0156) (w 0x3e401c8019040e 0x340a58011002e 0x7f405440ab802e 0x2a600b80ab0072))) (q (q (w 0x2a441fd81430025 0x2ac2d981fd14fe 0xfdc21c8125073a 0x64103854d0152) (w 0x5c22380170072 0x15244108232802f 0x53c1e882a70562 0x153449083df0162)) (q (w 0x64510873d0022 0x5c39986a90232 0xe600b859112c6 0x221430a81ff0341) (w 0x1cdc14786a90232 0x288439e87310e1e 0x5c00c80390e66 0xeac47089208153)))) (q (q (q (w 0x7143548a5d109a 0x1cd438780a90157 0x5c00c80390e62 0x28240ee801a8153) (w 0x5c39e85ab0022 0x464354401b8572 0x1c3c39b81f9016f 0x1cc4054801b0e6a)) (q (w 0x2ac01c80170e66 0x5c39887350e1e 0x83a00dc0190072 0x153416482a702f6) (w 0x6c592873d051e 0x1ccc05b80170032 0x6c3988331002e 0x6843544039802e))) (q (q (w 0x1cdc24a882903fe 0x2c9439e80390e1e 0x2dc00b80190036 0x22a00cc0170e66) (w 0x9244a181750a46 0x2c43a803d0192 0x24a42d389490a82 0x6411082b91022)) (q (w 0x14140088039077e 0x2c2a005c0170036 0x2c00d845308aa 0x16cc15c81888017) (w 0x2c223800b002f 0x66034846a8017 0x263200dc09907ad 0x28da01cc4b303ee)))))) (q (q (q (q (q (w 0x20043ba408b82de 0xb340868af48133 0x2a63d087530592 0x17d43f080810e21) (w 0x7aa040c02512c2 0x2ae2318389062a 0x4ca05fc00b0d71 0xb3410080a50a6a)) (q (w 0x1d4c14385e105ce 0x2a43d0839305d6 0x30c46d832f0042 0x1dc0ad402188ca) (w 0x47c01f8601156a 0xe3422c86810566 0x10841df8021070e 0x18d42fa895f0856))) (q (q (w 0x30c35286b112c2 0x115c2a683df0022 0x23dc1664021817e 0xfe31b894b0ea6) (w 0x14e428082fb11e9 0xed40db82370a6a 0xa343d082cf024e 0x19d41978461007e)) (q (w 0x236c23183890c6e 0x2c01088370186 0x27a010c0bf0d4a 0x84354403f83b6) (w 0x4c43c80988043 0x1f204cc3610712 0x1fac1fe83bb086a 0x47c50180990c4a)))) (q (q (q (w 0xefc3b6869b03b2 0x30c05e89b10016 0x17c034806500b2 0x1034047808080d3) (w 0x38406189b1077e 0x20dc055407d817a 0x19402f806900fa 0x2c05e80c301c2)) (q (w 0xe540ec882680d3 0x4c02c85530112 0x103c40083430e3a 0x1f638787370e7a) (w 0x1cfc38787370d0d 0xfa040c0690016 0x2a9201fc11f1406 0x1c4070803d0162))) (q (q (w 0x26601f805900de 0xe1c1c6868b03b2 0x1cf403e880108ca 0x1cfc21584250102) (w 0x1f6005802100d2 0x1a1c39e88010131 0x1c3c39b800b0e7e 0x1a2c0ec8463070e)) (q (w 0x84034807d022e 0xfc1ca80128043 0x1fa034c1d91406 0xc6c1cd89b505c6) (w 0x2acc00981ab02de 0x223c4ee899105e2 0x1bc038815b075e 0x1adc400806900b2))))) (q (q (q (q (w 0x153443583df0136 0x8405f811308ae 0x1aa401081190022 0x166a010c0210232) (w 0x4a03ec5951012 0x282c0218ab3049e 0x240c2428943039a 0x15341ef898d02de)) (q (w 0x4401084b308ae 0xe9c18b83ba8087 0x3840208025044a 0x8408c89b101b6) (w 0x9602180bd077e 0x1a1c39e82051369 0x5bc242870f0e6e 0x44005873f0d52))) (q (q (w 0x12cc01284b50e6a 0x78c2f140218042 0xa3418e83e506d2 0x30c04a8235050e) (w 0x24e4035838d104a 0x46c103849b13be 0x3cc5748012804b 0x21c300810708a2)) (q (w 0x47c14d82a3056a 0x2a22020c0111002 0xe54044821708a2 0x1ae2021c011023e) (w 0x1ae010800b0b6e 0xad40bc805507ad 0x2b2412b82590842 0x16b202ac5410a86)))) (q (q (q (w 0x2bac27e82f50a62 0x1840af818280ff 0x154559858c80c3 0x1adc27380430082) (w 0x942db817b0d02 0x280a02ac54d10d6 0x4c0fb815300e6 0x240408f88010426)) (q (w 0x19f42428903097a 0x5ec02a86b70d02 0x153443580250b6e 0x23c010806b13a2) (w 0x89c1284025877e 0x15612b825b036a 0x164035c11f00d1 0xf040dc885e8103))) (q (q (w 0x3840408696810f 0x21c05e88011086 0x10ac27e859a8103 0x21c04086b4812b) (w 0x20408c86b48103 0x206043873b010e 0x2043b884050e75 0x26e0dc826c8133)) (q (w 0x14fc27887d10a5d 0x109c29085a50026 0x59441185af054e 0x2dc1e0896301a2) (w 0x44202873f0b5e 0x6d453a409f8132 0x96c11381690366 0x157441082a704ae))))))))) (q (q (q (q (q (q (q (q (w 0x1543a940a98022 0x257c1648011054e 0x101c14781b90152 0x1014387873707fe) (w 0x27c11680b70d52 0x1dd202ac4050132 0xc4c247409f8136 0x2a60b284eb028e)) (q (w 0x3840a2805904a5 0x89c0b482430366 0x5b412b825b0452 0x440dc8119054e) (w 0x6cc11382568157 0x2a405bc011045e 0xa1414685e303ae 0x2ac16480950df6))) (q (q (w 0x1da439483c10372 0x2f408c800f0ec2 0x1cf41fe84030e7a 0x26402a86b7013e) (w 0x129c2d240558102 0x16bc00782b9084e 0x101439f89630103 0x8b439b870f0336)) (q (w 0x1aa402a84050e76 0x16dc39d4095880a 0x27e35a80550133 0x14fc42b803b090d) (w 0xee26484e70f16 0x2a62da86e50352 0x13243c581f30b09 0x1cf42da86e50f2a)))) (q (q (q (w 0x441fd8095013e 0xee2da803a8157 0x2a600883fb0151 0x2a435b832314f9) (w 0x20622980808153 0x25404f80a90155 0x188c3ac405580aa 0x1541188732812b)) (q (w 0x6a401d8086813f 0x21e00885b50dca 0x2a61e081b90ab1 0x21a055c2a30329) (w 0x32c13b408787f6 0xd7c1ac82ed0426 0x13a41cd807b12ea 0x326021811f0026))) (q (q (w 0x132400783b11416 0xfec0f4868f0197 0x25604a85910d5a 0x13a44ba85170a49) (w 0x34608f839b00f6 0x6a410984eb1541 0x10c06880970c02 0x540f740978022)) (q (w 0x741eb4015801e 0x3241d6844b01d2 0x47c04b8551002a 0x19c34784c9001e) (w 0x2542ee83fb0b22 0x2043ac40158d5a 0x41412b4015802a 0x3c4114839b00f6))))) (q (q (q (q (w 0x47c00780c90026 0x6c300401d8086 0x4408f83ad0896 0x3c0ec801d0037) (w 0x4f200ec1b90782 0x7a4347409585ce 0xfec2c886ad003a 0x26c3ac401d802a)) (q (w 0x27c0438015003a 0x153c3e8401580aa 0x2204578860315da 0x1e7c21b83d50a8a) (w 0xf6423b8479001e 0x541fd81210882 0x4a00ec73b002b 0x110409086410bfa))) (q (q (w 0x16e43c5856b0b72 0x25e0f48696810f 0x1543aa83fb010d 0xc2c583409b802a) (w 0x230422f804302f2 0x1ca04fc1210882 0x14c25e80c98396 0x1e404f84eb010a)) (q (w 0xe7430082170426 0x110409081e90d2e 0x7435a80550eaa 0x216008801502f6) (w 0xf204fcb2f0d05 0x3c4050807700de 0xe7400880430c02 0x1d5404b81210882)))) (q (q (q (w 0x1ad400e808500aa 0xa3c0d8406f802a 0x39407d81d114a2 0x1dc03c802f007a) (w 0x1104300816f0142 0x1bc02b81ab073a 0x1543aa8121012e 0x7404d877107f6)) (q (w 0x4404280150d6a 0x762dc81ce802b 0x15605b816904b5 0x1a2037c92301c1) (w 0x1bc505811f035a 0x46439d83df017a 0x4a034c6b50eaa 0x1ad2037c0431416))) (q (q (w 0x1a603487550132 0xf5c2a4817104b9 0x440d9407789b2 0x25e0088296810b) (w 0x8ba04cc01112a1 0x44111409b8022 0x3c600889b481cb 0x1802079c01114f1)) (q (w 0x4436440fb8022 0x4600880f8820b 0x1cea07cc44101f5 0x106c00e4107908a) (w 0x21e20d8086803b 0x54083406980d2 0x1a603487710d6a 0x1dd203bc077021d)))))) (q (q (q (q (q (w 0x612083c73f1096 0xdca08bc15d021a 0xd644be411b850a 0x13ac0a3819d091e) (w 0x29a2092c1a902ca 0x26c02a40418082 0x132400781b9024a 0x29e42280a680ab)) (q (w 0x38405e80410d15 0xa1403681190936 0x176a092c05514d2 0x15409281070faa) (w 0x1ccc08d8a6880ab 0x1ccc2ee80a70462 0x3ea02ac23100aa 0x6e225801b0426))) (q (q (w 0x15141e984a31321 0x32c1ab8a550a8e 0x145c2948105055e 0x13a408f807b12ea) (w 0x3c00d80130736 0x2da053c4c90086 0x14a410980a70aa2 0x1ec1cd89750a2e)) (q (w 0x6c00984e901a2 0x1a0408f80410086 0x132402a86ad0c96 0x1a400a800f0462) (w 0x1cd44258760802b 0x1a404080148083 0x156084810e802b 0x1cea034c2830ee1)))) (q (q (q (w 0x1ad43aa80691096 0x14fc1ad4081802a 0x29e25587890946 0xe2c1978a631241) (w 0x10a438384631146 0x1a205bc11904fa 0xf7423b4069802a 0xf3416280890f52)) (q (w 0x1b0a065c0fb0142 0x3dc01880e91626 0x1914016807303a6 0xf3403c808900a6) (w 0x2f439d40318426 0x32a039c6b501c2 0x70404a40898242 0xa3c3fc87c5047a))) (q (q (w 0x3dc39d80b1012b 0x191403d809d0202 0x76404484450cfe 0x1cc08a8697073a) (w 0x1a435a80150aba 0x5a034c0810242 0x1a43b98017888e 0x175407040698102)) (q (w 0x48401840738e0e 0x1b4c0bc4031873a 0x3ec33e825b0cfe 0x48422f80310136) (w 0x1cc08a8697073a 0x543a487650e4a 0x1a40bd80810d6a 0x1dcc00b80808063))))) (q (q (q (q (w 0x10ec07d40318062 0x1b402c806b0142 0x1ad40188923073a 0x5bc07840318102) (w 0x1ce11f874a80d3 0xab2040c3db0151 0x1d02044c42f085a 0x1043a7409d8682)) (q (w 0x2f42ae80948083 0x32e00a87308153 0x10ec068c0d10025 0x1a34073c47501ce) (w 0x164442281e907f6 0x1cc04e85bb001e 0xc406580150992 0x32c00b874c8197))) (q (q (w 0x540188073013a 0x276122803080e7 0x2742dd80150101 0xa8c01d40818062) (w 0x271448a80b68077 0x33c14f409d8852 0x3f205bc8eb019a 0x2bf429340cb8552)) (q (w 0x6a410984eb00f2 0x3543ec877681d3 0x2dc0448787051e 0xbe40204089851e) (w 0xc40078015013a 0x27622b808100e6 0x29a4018841b0075 0x27439980310102)))) (q (q (q (w 0xec044833a8077 0x5439a87370e1e 0x1cc04e8031001e 0x16ec073403b8102) (w 0x3c02084c90d22 0x19c12085910062 0x2f4147879907f6 0x204039803b034a)) (q (w 0x1a4c2dd824a8083 0x3342af8751122a 0x1041aa884d15b6 0xa3c033879907f6) (w 0xc401d81a5017a 0xee04e808100e6 0xc2020c42f15cd 0x137c108406781ea))) (q (q (w 0x1b452780630113 0x19c25c82f70232 0x2132031c0730102 0x1cc033806305a6) (w 0x78424e40638102 0xec00b873e80cf 0x1d3a031c0630e66 0xc40078763002e)) (q (w 0x1cc0d2884b0076 0x1704068409d80c6 0xe7407487fb0136 0x13242dd81210d36) (w 0xc4007875903d2 0x1cc0d2884b0076 0x29542aa83da8077 0xae421380130c46))))))) (q (q (q (q (q (q (w 0xc400a85af09ae 0x27442682e30076 0xee040807300c6 0x13240e640638d52) (w 0xec35581a50062 0x27a039c063002a 0x18dc33580810aba 0x3c35780410802)) (q (w 0x1ac4352855d0062 0xec35581a50812 0x21b204ec063002a 0xf8c04e83b5164e) (w 0x20425c86b10d4a 0xc400786af0082 0x1aac03181a50aba 0xa3c3e780150076))) (q (q (w 0x543558063034a 0x5c35c400f8076 0xec03986ad001e 0x3c4e88686801f) (w 0x3c01286a8802b 0xee17c87608063 0x18e00180d30795 0x1a22039c9b10e1d)) (q (w 0x206070805f00ca 0x173404ec2fb043d 0x2de05e873e813f 0x222066c86713ed) (w 0x34605c808981ae 0x140c2f181e51199 0x4d44518513098e 0x3c13282f7096a)))) (q (q (q (w 0x1d3c010874281af 0x8439840e7801e 0x1a32074c00f0e66 0x3d6007868f0042) (w 0x1d3207bc00b0ec5 0x2c39f8759004a 0xc3c34d4101801e 0x2c3ba80b71086)) (q (w 0x1a2082c00f0296 0x1c4409c813102ca 0x16402f8065044a 0x41e0d580e101b6) (w 0x3d40d580ab00d1 0x8405e87571086 0x2ae00780e701d2 0x3a405e8119020d))) (q (q (w 0x2ac3a087130076 0x2b42dc80268157 0x59a013c1ab02de 0xbc178831b05c6) (w 0x15c050896b00b2 0x5bc0d5844101f6 0x1cf40f48699073a 0x52c05580c1004e)) (q (w 0x47407340278156 0x73a017c00f0f22 0x13c02bc5b9068e 0x12cc007802f0156) (w 0x2c3ba4027804e 0x6ac0228068805f 0x9c1df803b008b 0x3c0128734804f))))) (q (q (q (q (w 0x1d0c00780270976 0xec060874e8077 0x56417888b08077 0x4e417181830292) (w 0x12ec273890104de 0xec007802700da 0x3c012873c8077 0x12ec01d874b0eae)) (q (w 0x14a012c00f004e 0x84c27580790192 0x7a40bd86990cfa 0x121425e81f70e7a) (w 0x94007874b0a9a 0x96013803b0ec2 0x941df80930675 0x9e0478686804b))) (q (q (w 0x5bc10c8a0d1041 0xb5c16c871b0a7a 0x3f2013c55d004e 0xee1a78069036a) (w 0xaac15487f70f9e 0x1d3c0d5828f066a 0x942ae80270e2e 0x23cc0258184804f)) (q (w 0xd3c131404b8aba 0x1f3c153804f84ae 0xcd415487f702f6 0x27442ae854d051e) (w 0x3c25d806d0096 0x280a013c027004a 0x1294048803d00e2 0x5942a48229060e)))) (q (q (q (w 0x9744b5810f0352 0x6ac0b7812101e2 0xcd4153873503ea 0x3f2029c0a900e6) (w 0x1fdc1a78123098e 0x16614787cf0aba 0x9402980450e85 0xd3c0654027804e)) (q (w 0xa3c3fb83350f9e 0x2744036820b0096 0x942ae80270976 0x131c01b4027801e) (w 0xa3c3e7834f0246 0x3c201bc55d0fee 0x1160d5816f036a 0x1a1c205874f0ea6))) (q (q (w 0x1f3c1a781a3066a 0x27fc2ae87f7051e 0x2afc156404b806e 0xd4406a853b03f6) (w 0x1642058753092a 0xd3c0d183350552 0x15743fb828f0f9e 0x12c22b832500a7)) (q (w 0x12e007854d0152 0x274400a800500a5 0x9c0d1804b0976 0x1d6200ac025001e) (w 0x12f41a540278016 0x3c07b800b0e7e 0x22a00ac015004a 0xaac57c4025814e)))))) (q (q (q (q (q (w 0x8740bb404b821a 0x23c0408225050e 0x19402f87a101b6 0x12d4025811901c2) (w 0x2422025c073001e 0x3740698001139a 0x17d400784b50fc2 0x14c001813680a7)) (q (w 0x184430685cf0bea 0x18c0524003802a 0x194c32d85f30bca 0x2254486843102c2) (w 0x165c29a85310ac6 0x12d427f82ab0b36 0xc00780150096 0x1d02001c6fb011e))) (q (q (w 0x1aa029c74b0456 0x9744008257031e 0x1cf202cc7570d1e 0x3e434c40638502) (w 0xee417183fb0732 0x210c02c80630362 0x14c11c853b0432 0xa3456a82c7054e)) (q (w 0x540258003036a 0x1f8404e400380e6 0x12e30686310b9a 0x14e05e845701d1) (w 0x6402cc631013d 0xb2416782ab0ea6 0xfa40714019896a 0x86c48b856504e6)))) (q (q (q (w 0x82430b85e90c12 0xb1c0868069858e 0x45406c80590ea6 0x2f400784b50032) (w 0x1842035c0b30172 0x2502025c4b50096 0x3c25a804b021a 0x58432a843080e3)) (q (w 0x14c42b18895121a 0x178427f859b0b2e 0x1c406c82bf00b2 0x23c25a806b050e) (w 0x2cc05c80bd001e 0xa1c038405380a6 0x260403180e880d7 0xc05e8053051a))) (q (q (w 0xc05e870f002a 0x71c48d804a8007 0x1a402c87528097 0x12d4025811501b2) (w 0x2e414780a9038e 0x12e00780370166 0x1cc407480f90d15 0x2a402581b51166)) (q (w 0x12e00a808f0006 0x36410d849502c5 0xb644fb89f9093a 0xdc02582d5000e) (w 0x12d40478003038e 0x402001c00f002a 0xde00784b508ae 0x414025c0750eb1))))) (q (q (q (q (w 0xde0018015006e 0x1d02029c00b0e7d 0x14a034c74d002e 0xa3c3cc8579012a) (w 0xde0078003006e 0x2da038c00b0e59 0xdc00780738016 0x24143ab40038006)) (q (w 0x1e1c27e866e806f 0x12d42148255035e 0x228c17b83210756 0x9f45534075801e) (w 0x20621481190f86 0x210c0408063006d 0x228c25a800501ae 0x20600782f70642))) (q (q (w 0x66007806b0031 0x8dc29d80891169 0x6414682cf036e 0x12d400280b90756) (w 0x6600782f70642 0xc6c18e842f04bd 0x45406a80d90f0e 0x228c04080750032)) (q (w 0x3c17b8321096a 0x14e42fc80a48033 0x33c03281930b9a 0xeac25a80db01c2) (w 0x17c10f406b801e 0x17c42fc85bf0c62 0x22d4023812c80bf 0x14e429d8a81093a)))) (q (q (q (w 0xc8425a813f0476 0x1272023c00f05ee 0xa4c29c8a81025a 0xc6c015823d0476) (w 0xc8425a800100ca 0xae007826505ee 0x17c0238293025d 0x1417b82650056)) (q (w 0xae00783ab096a 0x110a023c11900d5 0xac0238037002e 0x662015c019001e) (w 0x14dc1d4836f00ce 0x12d43c388b50b92 0xde00783ab05ee 0x6401580b90112))) (q (q (w 0x3c25a800505ee 0x19dc26383008033 0x9940f0860702c6 0x334540849d061a) (w 0x1c16c808d138e 0xbdc1908019064e 0x3c00a84b50006 0x4ec56a8b0e8007)) (q (w 0x165c2b18430800f 0x195c441849700fa 0x1a9c2f082bf0586 0x1c49082fb05ea) (w 0x1b408b89d1011e 0x6653e800f096a 0x1a9c11c85391211 0xe3c58f89da8057)))))))) (q (q (q (q (q (q (w 0x13455885c7043e 0x183431886470c9e 0x210c37d85e10586 0x641068149068a) (w 0x45c0158a7d1242 0x1b406e8007011e 0xa3c00784b513a2 0x274404781170056)) (q (w 0x12d4003806d01ba 0x110403b4007801e 0x3fc01689728033 0xfc00980771582) (w 0x11041098079079a 0xe7407c80430036 0x1a4005869b0eb2 0x44c00388430232))) (q (q (w 0x3c00a84911242 0x16430840078006 0x1b400789d1096a 0x4e05980b9017a) (w 0xfa421887a701c5 0xb2c40f827309fa 0x86c48b82a90aca 0x4ec54b401b850e)) (q (w 0x45c047801b0026 0x2cc036800f096a 0x54003800f00e6 0x45401940078006) (w 0x228c214832f0c86 0x274442683450252 0xc8425a820d04d6 0x12a009c00f05ee)))) (q (q (q (w 0x25fc421836b00c6 0x14490845d150e 0x9ac42683450252 0xbdc19084b5041a) (w 0x34400789d10026 0xbdc0028013006e 0x12d400189d1000e 0xc4001c00f002a)) (q (w 0xc02b86ad000b 0xa3c0418930800f 0x1c35b4013801e 0xc357816f0026) (w 0xf41d78812800f 0x8140a680f3010a 0xe400986b71202 0x12140b581ab02de))) (q (q (w 0x1abc355800f000e 0x15c2ee40078006 0x1aac35786a90042 0x1e0078003000e) (w 0xaac15482670fed 0x157414787cf066a 0x1ae435280070d6e 0x114001800f0016)) (q (w 0xea003c0030d5e 0x1f3c0c681230552 0x1abc0d586a5066a 0xc2fb86b7051e) (w 0x20c0124013800e 0x1ae428281ab02de 0xefc2fb86b70026 0xc00786af000e))))) (q (q (q (q (w 0x8400e86ac800f 0xc35586b70027 0x24f41814015801e 0x1f3c3fb834f0d52) (w 0x71c2ae828f0037 0x1c35886a5002a 0xc007800b0d72 0xc00986aa802b)) (q (w 0xd42474013801e 0x97412b818b04ee 0x864167817d0226 0xfec27181bb0162) (w 0x63426383510106 0x4c35b855d0f9e 0x1ae400a81b5051a 0x4e00780030016))) (q (q (w 0x12d4009800307dd 0x12003c00f000e 0x1600780070976 0x139c137829902ad) (w 0x240c24284bd1202 0x1ab2009c0070b72 0xc35b8013000a 0xa9c154804e8027)) (q (w 0xfcc3fb87cf0246 0x1a942a6817b051e 0x4c2ae80070d62 0x3c00586b90d5e) (w 0x21c35640138006 0x1aac35b8003000a 0x71c00d40058006 0x4c35886a5051e)))) (q (q (q (w 0x2c35c80050aba 0x4e001800f0d56 0x8640ac808304b9 0x4c00287970ca2) (w 0x12ec001800b0d72 0xfba002c00f000e 0x1400780070976 0x26c12e40038006)) (q (w 0x37c0148088800b 0x1b4426892105ee 0x3e1a48102800f 0x177c062800101a5) (w 0x37c30680a30bb2 0x248430a8a071236 0xc036808f003e 0x1194212800e8003))) (q (q (w 0x15f2007c91908c2 0x13ac42e4013937e 0x6e08c80c6802b 0xa7200ec003015d) (w 0xc12640218006 0xa60018220804b 0x542015c0030281 0xc0aa402d8006)) (q (w 0xce00182a08063 0x25a01ac00306f1 0xc30540378006 0xee001858a8073) (w 0x294a01fc0030b3d 0xc07240438006 0x11e001860e808b 0x982025c0030661)))))) (q (q (w 0xc00f404d8006 0x13e00181e6803f 0x91a02bc00306cd 0xc11940598006) (w 0xa2414883e08007 0x17e1f9877b119a 0x17ec2e8815f0085 0xcbc20080128087)) (q (w 0x2d402140138cda 0xeac2e840438176 0x213417382e50026 0x18e2ae804115b6) (w 0x18c02180ef0025 0x27 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4686035991960284897305),(1,11946795156),(2,11946786982),(3,257522661221325981361063067673),(5,2089081),(6,123703179010133),(7,314473646237811943828707704864),(8,140202833797292),(9,11602063208964359515175855372659707716280787345416),(10,846773498580074641),(11,2089185),(12,8486515702032804085801),(13,572010484829167641),(14,1761427),(15,33),(16,1548461),(18,103366039732372),(19,123153759019104),(20,179),(21,160531650748420),(22,1417381),(23,138546921832569),(24,1351813),(25,2072765),(26,2039998),(27,1548462),(28,218256950845458),(29,1507501),(30,9798992004),(31,2072801),(32,572024229798273103),(33,8295763050554680661320953738993672),(34,17114185900),(35,101157217443848),(36,262471096758663081733174534164),(37,231),(38,2039993),(39,1515560),(41,8456708180),(42,69521425837985653746442281),(43,1540136),(44,139100033491089),(45,4612163453319907778601),(46,3837138962656105013255),(47,38388006936220543708807214),(48,468430988847120391),(55,118761685876881),(56,8456708163),(63,4686017986908496977961),(65,105011750051864),(71,876630),(76,1139540462862188716),(77,1564844),(95,8456708120),(97,53332018831392),(117,122058542588046),(123,126452293902438),(124,123709487939729),(125,14899576977),(133,37783433251350104408178732),(180,11745419304),(185,11946811527),(188,1035923583015108649),(200,1148536114426151056),(210,8322211925),(223,1010196854899825853960200667180),(228,68725986926624),(242,468430990793498671),(274,3173137230899041058820),(277,139103322161238),(316,6567509299239684743193),(318,53332153065504),(407,15053020595190753755202),(413,16913186940),(415,4161118240),(450,544992185599828009),(522,752158315127275545),(538,311992929939422362203222278210),(566,17114833111),(585,81916367994905),(647,139103255052384),(762,3252517),(774,1783483730447679532),(776,1819512527466643500),(778,68722496970784),(795,14942340130748496445506),(799,563003285440167961),(913,66526292647977),(930,9372062951427111821353),(937,1819524075560099884),(999,69827377725500),(1014,3837197513300155637798),(1036,69827377856604),(1065,563003286044188704),(1132,53332421550148),(1133,572010485097603104),(1141,22542136057878),(1144,8389361723),(1150,3837107434709061795847),(1157,382828510462550021),(1165,69827377455136),(1168,22542136057876),(1183,1819512527466668073),(1187,4649056922773817245740),(1189,2576128491365168170659189658861612),(1199,122408425186410819356295234),(1210,936844940499099788),(1233,16980582584),(1237,436899747497435168),(1243,68725986992195),(1256,8120721449),(1263,53330475032593),(1276,69827377520690),(1283,69822142816288),(1288,17114218662),(1289,14942245541958624911366),(1336,3837386660635610390535),(1353,68727664771117),(1393,563003285440143392),(1404,53330475089945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2610296 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1d52029c0530e75 0x2c3a64027804e 0x2fc35a40638e92 0x96c0b4803680cb) (w 0x15c14282c9054e 0x9201bc01f009e 0x1aa401b80290926 0xb420a8004809f)) (q (w 0xdc25b80290272 0x13a002c04b0e6a 0x7c35480050066 0x1344d140058e7a) (w 0x1639e80050e76 0x1402983bf0001 0x11a000c6a9006e 0xdc026806d003e))) (q (q (w 0x3ea000c0010d52 0x252c34080590842 0xb3419f89df03fa 0x1a9401b801f140e) (w 0x5643f682ce800b 0xaa43a9825d127e 0x30c31b8005054e 0x12dc35688db00fe)) (q (w 0xefc047801f0052 0x1adc3528001006e 0xcba002c04b0d5e 0x248403f80c30086) (w 0x1ca446d804780da 0xefc047801f0eae 0xdc25b80050002 0x15e09c8060809f)))) (q (q (q (w 0x11e01b84b7008d 0x23c00f88db13a2 0x140008037077e 0x89402b802480c3) (w 0x37c05880b50066 0x1c5c02bc06d1242 0xa425b804f00c2 0xdc000890b077e)) (q (w 0x23f2027c005003e 0xcc01282250272 0x248447580b1016a 0x1c6c3b084bb00da) (w 0xa4002890b009e 0xefc00f80370096 0x25d404c40058002 0x1641cd841d00f6))) (q (q (w 0x1a5c273806f023e 0xce01b81fd040e 0xcc13c801f0599 0xdc01483df0972) (w 0x1dc435a804b0ebe 0x242c02b4005800a 0x3dc03884b7017e 0xdc0258029005e)) (q (w 0xefc0028001003e 0x1dc42368772805f 0x62002c005005e 0x2c400181210136) (w 0xa435b802f9242 0xfc01b801f0096 0x48400c4005800a 0x2062019c2a70033))))) (q (q (q (q (w 0x1ab42ae8405001e 0xdc00f80010c2a 0x284c490400f8d4a 0x12ec027ca71007f) (w 0xdc02587170e9e 0x2b8c4af885280af 0x242c0158057136e 0x183430885f5001e)) (q (w 0x7c30a891b140e 0xdc00083bf011e 0x12c0418018801f 0xda007c00f006e) (w 0xaf402f4019807e 0x184400c8a7100ba 0x23c30685f50056 0x1574085890b077e))) (q (q (w 0x3c503891b0c2a 0x3e01b801f0002 0x3c004803913f1 0x246c30a8a070c1a) (w 0xefc0478037003e 0x792004c0370976 0x23644a380430622 0x12421a8af9037e)) (q (w 0x214c02d88f106ca 0x23c2028ae30c7e 0xefc07b84b700e2 0x12c00080090c2a) (w 0xa007c01f006e 0xbc01340198162 0x12c0328029001e 0x140048037003e)))) (q (q (q (w 0x3ec01680148013 0xdc0fe82070d2e 0xa14166800f8012 0x7c23087cf0842) (w 0x1d540008005080a 0x47c02a40158012 0x1a5c2308421004f 0x97401b801f040e)) (q (w 0x10140148015054e 0x1d540258001000a 0x8c015402d8012 0x18342fa8181030a) (w 0x5640168a93006e 0xa9c15582a904ba 0xa43aa8405002a 0x157400083bf011e))) (q (q (w 0x3a000c009000a 0x422080f90042 0x2401b82070d2e 0x4019801f059a) (w 0xdc25c80370096 0x602580090ebe 0xae4508845300a9 0xa41038697023e)) (q (w 0x43b980370096 0x1d5435a8af90012 0x3ac00140058012 0xa40bc804500a2) (w 0x92001c0370096 0x3ac088803101da 0xc0b981f1007a 0xa45088191003a)))))) (q (q (q (q (w 0x2844229802708a6 0x12c0148005054e 0x240008773006e 0x248401480188007) (w 0xdc00180110d6a 0x240008773003e 0xd401d809a8003 0x60008003809a)) (q (w 0x160298745006d 0x8ac28788db008d 0x1c4c047801f0676 0x1cc4355804b0e86) (w 0x2600080630e92 0x18442fa802b009d 0x2430a891b0c1a 0x18c25b8a071216))) (q (q (w 0x23c398801f0e92 0x1aac02587430e26 0x600180370002 0x12c35783850d69) (w 0x2600086a9006e 0x1cd439d84b7000d 0x4025801f0e1e 0xda003c0370012)) (q (w 0x3e00080070e46 0x24007801b0ea9 0x4a007c001000e 0x1574020803700da) (w 0x12c3af8725034a 0x4007800d0eca 0x1d7c25c8009000e 0xdc025800f001a)))) (q (q (w 0x382006c001000e 0x26ac0e4832f0086 0x101403684b904fa 0x2401b801f0eaa) (w 0x1d7c3928007034a 0x1400587650096 0x1400b8001001a 0x18001001a)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h15 h28 h32 h36 h44 h58 h59 h64 h75 h76 h78 h79 h91 h96 h100 h106 h114 h120 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2610296 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 Z1190 32),Z2335,Z3501⟩,⟨(R Z296 u69 69),(R u85 Z1493 85),Z2488,(R Z3895 u76 76)⟩,⟨(R u79 Z765 79),Z1791,(R Z2829 u56 56),Z4041⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1999 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z37 1),(R u121 (R u91 Z1265 91) 121),Z2382,Z3601⟩,⟨Z405,(R u78 Z1545 78),(R (R Z2620 u59 59) u179 179),(R Z3922 u76 76)⟩,⟨(R u79 (R u78 Z807 78) 79),(R u37 Z1873 37),(R u120 Z2900 120),Z4092⟩,⟨(R u21 Z1046 21),Z2064,(R Z3258 u123 123),(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z90 1),Z1326,(R u79 Z2415 79),Z3670⟩,⟨(R Z480 u14 14),(R u32 Z1614 32),(R u114 Z2677 114),Z3984⟩,⟨(R Z908 u50 50),(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121),Z4124⟩,⟨(R u21 Z1083 21),Z2188,Z3318,(R u21 Z1083 21)⟩⟩,⟨⟨(R u36 Z151 36),(R u91 Z1424 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3773⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2746 85) 101),Z4017⟩,⟨Z955,Z1958,(R u57 Z3112 57),Z4152⟩,⟨(R u21 Z1142 21),(R u37 Z2278 37),Z3427,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R Z1205 u56 56),Z2346,Z3517⟩,⟨(R u79 Z335 79),(R u32 Z1504 32),(R (R u114 Z2589 114) u122 122),Z3905⟩,⟨(R u79 (R Z772 u75 75) 79),(R Z1813 u100 100),(R u120 Z2839 120),Z4047⟩,⟨Z1016,(R u36 Z2016 36),(R Z3206 u122 122),Z1016⟩⟩,⟨⟨(R u1 Z44 1),(R u121 (R u91 Z1277 91) 121),Z2388,Z3611⟩,⟨(R u1 Z420 1),(R u32 Z1557 32),(R Z2641 u123 123),(R (R Z3929 u76 76) u106 106)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1879 37),(R u120 Z2908 120),Z4099⟩,⟨(R u85 Z1060 85),(R u57 Z2076 57),(R Z3263 u123 123),(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1337 u122 122),Z2420,Z3742⟩,⟨(R u78 Z502 78),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u120 (R u114 Z2684 114) 120),(R Z3995 u106 106)⟩,⟨Z923,(R u37 Z1908 37),(R u121 Z2944 121),Z4130⟩,⟨(R u85 Z1106 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3322,(R u85 Z1106 85)⟩⟩,⟨⟨(R u36 Z159 36),(R u21 Z1449 21),Z2467,Z3813⟩,⟨(R u79 (R u78 Z648 78) 79),Z1730,(R u120 (R u114 Z2791 114) 120),Z4024⟩,⟨(R u91 Z967 91),(R u37 Z1969 37),(R u121 Z3132 121),Z4158⟩,⟨(R u85 Z1156 85),(R u37 Z2291 37),Z3443,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u120 Z1221 120),Z2358,Z3524⟩,⟨(R Z349 u69 69),(R u32 Z1515 32),Z2594,Z3911⟩,⟨(R u79 (R Z776 u75 75) 79),(R u36 Z1822 36),Z2850,(R Z4082 u106 106)⟩,⟨Z1029,(R u120 Z2045 120),Z3211,Z1029⟩⟩,⟨⟨(R u65 Z65 65),Z1294,(R Z2404 u15 15),Z3639⟩,⟨Z459,(R u91 Z1592 91),(R Z2646 u123 123),(R Z3934 u76 76)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1889 101),(R u57 Z2923 57),(R Z4114 u106 106)⟩,⟨(R u85 Z1068 85),(R u121 Z2109 121),Z3296,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u91 Z1372 91),(R u79 Z2426 79),Z3749⟩,⟨(R (R Z533 u15 15) u27 27),Z1659,Z2700,Z4004⟩,⟨(R u114 Z927 114),(R u101 Z1932 101),Z3097,Z4135⟩,⟨(R u85 Z1111 85),(R (R Z2219 u75 75) u123 123),Z3327,(R u85 Z1111 85)⟩⟩,⟨⟨Z179,(R u21 Z1464 21),Z2474,Z3821⟩,⟨(R u78 Z704 78),Z1765,(R u120 Z2795 120),Z4029⟩,⟨Z972,(R u37 Z1973 37),(R u121 Z3144 121),Z4165⟩,⟨(R u85 Z1167 85),(R u101 Z2311 101),Z3488,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1235,(R u78 Z2370 78),Z3557⟩,⟨Z400,Z1533,(R (R Z2615 u59 59) u179 179),Z3916⟩,⟨(R u32 Z796 32),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u120 Z2887 120),Z4086⟩,⟨Z1038,Z2052,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1038⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2411,Z3663⟩,⟨Z473,(R u91 (R u79 Z1598 79) 91),(R u36 Z2657 36),(R Z3939 u76 76)⟩,⟨Z883,(R u101 Z1894 101),(R u57 Z2927 57),(R Z4119 u106 106)⟩,⟨(R u21 Z1078 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z3304 120),(R u21 Z1078 21)⟩⟩,⟨⟨Z141,(R (R u91 (R Z1391 u75 75) 91) u123 123),Z2437,Z3756⟩,⟨Z576,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2720 21) 37),Z4011⟩,⟨Z936,(R u101 Z1937 101),(R (R Z3102 u122 122) u123 123),Z4140⟩,⟨(R u21 Z1130 21),Z2255,Z3415,(R u21 Z1130 21)⟩⟩,⟨⟨(R u78 Z287 78),(R u85 Z1482 85),Z2484,Z3854⟩,⟨(R u78 Z720 78),(R u36 Z1774 36),Z2799,Z4036⟩,⟨Z985,(R u101 Z1995 101),Z3168,Z985⟩,⟨(R u85 Z1171 85),Z2325,Z3495,(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u32 Z1193 32),Z2340,Z3503⟩,⟨(R (R Z326 u5 5) u15 15),Z1496,(R Z2511 u50 50),Z3899⟩,⟨(R u79 Z766 79),Z1808,(R Z2830 u56 56),Z4043⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z2000 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z38 1),(R u121 Z1268 121),Z2383,Z3602⟩,⟨(R u1 Z408 1),(R u78 Z1546 78),Z2630,(R Z3923 u76 76)⟩,⟨(R u79 Z812 79),(R u37 Z1875 37),(R u120 Z2903 120),Z4093⟩,⟨(R u21 Z1050 21),(R u57 Z2067 57),(R Z3259 u123 123),(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1328,Z2416,Z3689⟩,⟨(R Z481 u14 14),(R u32 Z1620 32),(R u120 Z2678 120),Z3990⟩,⟨Z920,Z1905,(R u121 Z2941 121),Z4126⟩,⟨(R u21 Z1085 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3319,(R u21 Z1085 21)⟩⟩,⟨⟨Z155,(R u91 Z1429 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3774⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1712,Z2753,Z4020⟩,⟨(R Z957 u27 27),(R u37 Z1959 37),(R u57 Z3117 57),Z4153⟩,⟨(R u21 Z1143 21),(R u37 Z2284 37),Z3428,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z1215 120),(R Z2351 u14 14),Z3519⟩,⟨(R u79 Z343 79),Z1507,(R (R u114 Z2591 114) u122 122),(R Z3907 u106 106)⟩,⟨(R u79 (R Z773 u75 75) 79),(R Z1814 u100 100),(R u120 Z2840 120),Z4048⟩,⟨Z1017,(R u36 Z2022 36),(R Z3207 u122 122),Z1017⟩⟩,⟨⟨(R u1 Z45 1),(R u121 Z1280 121),Z2390,Z3613⟩,⟨(R u65 Z441 65),(R u32 Z1562 32),(R Z2642 u123 123),(R Z3930 u76 76)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1880 37),(R u120 Z2909 120),Z4100⟩,⟨(R u85 Z1061 85),(R u57 Z2080 57),(R u120 Z3292 120),(R u85 Z1061 85)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1338 u122 122),(R u79 Z2421 79),Z3743⟩,⟨(R (R Z509 u76 76) u106 106),(R (R (R u32 Z1630 32) u64 64) u160 160),(R u120 (R u114 Z2686 114) 120),(R Z3996 u106 106)⟩,⟨(R u114 Z924 114),(R u37 Z1910 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4131⟩,⟨(R u85 Z1107 85),Z2198,Z3323,(R u85 Z1107 85)⟩⟩,⟨⟨(R u36 Z160 36),(R u21 Z1452 21),Z2469,Z3816⟩,⟨(R u78 Z698 78),(R Z1737 u50 50),(R u120 (R u114 Z2792 114) 120),Z4025⟩,⟨Z969,(R u37 Z1970 37),(R u121 Z3137 121),Z4159⟩,⟨(R u85 Z1157 85),(R Z2299 u173 173),Z3469,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u120 Z1224 120),(R u78 Z2359 78),Z3525⟩,⟨(R Z374 u136 136),Z1518,Z2606,Z3912⟩,⟨Z777,(R u36 Z1828 36),Z2851,Z4083⟩,⟨Z1033,Z2046,Z3231,Z1033⟩⟩,⟨⟨(R u65 Z67 65),Z1296,(R Z2406 u15 15),Z3641⟩,⟨Z462,(R u79 Z1595 79),Z2647,(R Z3935 u76 76)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1890 101),(R u57 Z2924 57),(R Z4115 u106 106)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2112 u106 106),(R u120 Z3298 120),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u91 Z1378 91),(R u79 Z2427 79),Z3752⟩,⟨(R (R Z538 u15 15) u27 27),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2710 21) 37),Z4006⟩,⟨(R u114 Z928 114),(R u101 Z1933 101),(R (R Z3099 u122 122) u123 123),Z4136⟩,⟨(R u85 Z1112 85),(R (R Z2220 u75 75) u123 123),Z3328,(R u85 Z1112 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z1470 u157 157),Z2478,Z3823⟩,⟨(R u78 Z705 78),(R u36 Z1770 36),(R u114 Z2796 114),Z4031⟩,⟨(R u91 Z979 91),(R u37 Z1974 37),(R u121 Z3150 121),Z4166⟩,⟨(R u85 Z1168 85),(R u101 Z2313 101),Z3489,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1242 57),(R u78 Z2371 78),Z3559⟩,⟨Z401,(R u78 Z1536 78),(R (R Z2616 u59 59) u179 179),Z3917⟩,⟨(R u32 Z797 32),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u120 Z2888 120),Z4089⟩,⟨Z1040,(R u120 Z2053 120),(R (R (R Z3236 u59 59) u64 64) u191 191),Z1040⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2412 79),Z3665⟩,⟨Z474,(R u79 Z1599 79),(R u36 Z2667 36),Z3981⟩,⟨Z894,(R u101 Z1895 101),(R u57 Z2928 57),(R Z4121 u106 106)⟩,⟨(R u21 Z1080 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z3307 120),(R u21 Z1080 21)⟩⟩,⟨⟨(R u36 Z148 36),(R (R u91 (R Z1392 u75 75) 91) u123 123),Z2439,Z3757⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2736 85) 101),Z4012⟩,⟨Z942,(R u101 Z1938 101),Z3105,Z4148⟩,⟨(R u21 Z1131 21),(R (R (R Z2271 u76 76) u100 100) u106 106),Z3417,(R u21 Z1131 21)⟩⟩,⟨⟨(R u78 Z288 78),(R u85 Z1487 85),Z2485,Z3866⟩,⟨(R u78 Z721 78),(R u36 Z1775 36),Z2806,Z4037⟩,⟨Z989,(R u101 Z1996 101),Z3178,Z989⟩,⟨Z1180,Z2329,Z3496,Z1180⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1196 32),Z2341,Z3505⟩,⟨(R u79 Z331 79),Z1500,(R u121 (R u114 Z2516 114) 121),Z3900⟩,⟨(R u79 Z770 79),Z1809,(R u120 Z2837 120),Z4044⟩,⟨(R (R Z1014 u28 28) u148 148),Z2009,Z3204,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z39 1),(R u121 Z1271 121),Z2385,Z3608⟩,⟨(R u1 Z414 1),(R Z1548 u96 96),Z2636,(R Z3926 u76 76)⟩,⟨(R u78 Z818 78),(R u37 Z1876 37),(R u120 Z2906 120),Z4097⟩,⟨(R u21 Z1057 21),(R u57 Z2070 57),(R Z3260 u123 123),(R u21 Z1057 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1331,(R u79 Z2417 79),Z3690⟩,⟨(R Z484 u14 14),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R u120 Z2680 120),Z3991⟩,⟨Z921,(R u37 Z1906 37),(R u121 Z2942 121),Z4127⟩,⟨(R u85 Z1103 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3320,(R u85 Z1103 85)⟩⟩,⟨⟨(R u36 Z156 36),(R (R Z1446 u76 76) u96 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3810⟩,⟨(R u79 (R u78 Z645 78) 79),(R u36 Z1723 36),(R (R Z2776 u50 50) u56 56),Z4021⟩,⟨(R Z960 u27 27),(R u37 Z1960 37),(R u57 Z3118 57),Z4156⟩,⟨(R u21 Z1144 21),(R u37 Z2287 37),Z3430,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u120 Z1218 120),(R Z2353 u14 14),Z3521⟩,⟨(R u79 Z344 79),(R u32 Z1511 32),(R (R u114 Z2592 114) u122 122),Z3908⟩,⟨(R u79 Z774 79),(R u36 Z1819 36),(R u120 Z2841 120),Z4049⟩,⟨Z1022,(R u36 Z2029 36),(R Z3209 u122 122),Z1022⟩⟩,⟨⟨(R u65 Z63 65),Z1288,Z2394,Z3632⟩,⟨(R u65 Z450 65),(R (R Z1579 u15 15) u27 27),(R Z2644 u123 123),(R Z3931 u76 76)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1885 37),(R u120 Z2910 120),Z4101⟩,⟨(R u85 Z1062 85),(R u121 Z2102 121),Z3293,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1339 u122 122),(R u79 Z2424 79),Z3746⟩,⟨Z516,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u114 Z2688 114),Z3998⟩,⟨(R u114 Z925 114),(R u37 Z1911 37),Z3052,Z4132⟩,⟨(R u85 Z1108 85),Z2201,Z3325,(R u85 Z1108 85)⟩⟩,⟨⟨(R u36 Z161 36),(R u21 Z1456 21),Z2472,Z3817⟩,⟨(R u78 Z700 78),(R u114 Z1757 114),(R u120 Z2793 120),Z4027⟩,⟨(R u91 Z970 91),(R u37 Z1971 37),(R u121 Z3138 121),Z4160⟩,⟨(R u85 Z1159 85),(R u101 Z2304 101),Z3473,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u120 Z1227 120),(R u78 Z2365 78),Z3545⟩,⟨(R Z378 u136 136),(R Z1525 u14 14),Z2607,Z3913⟩,⟨(R u32 Z794 32),(R u36 Z1831 36),Z2852,Z4084⟩,⟨Z1036,(R u120 Z2047 120),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1036⟩⟩,⟨⟨(R u65 Z68 65),Z1305,(R Z2408 u15 15),Z3645⟩,⟨Z463,(R u91 (R u79 Z1596 79) 91),(R u36 Z2655 36),(R Z3937 u76 76)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1891 101),(R u57 Z2925 57),(R Z4117 u106 106)⟩,⟨Z1076,Z2135,(R u120 Z3301 120),Z1076⟩⟩,⟨⟨(R u65 Z130 65),(R (R u91 Z1389 91) u123 123),(R u79 Z2428 79),Z3753⟩,⟨Z566,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2716 21) 37),Z4007⟩,⟨(R u114 Z929 114),(R u101 Z1934 101),(R (R Z3100 u122 122) u123 123),Z4138⟩,⟨Z1128,(R (R Z2221 u75 75) u123 123),Z3385,Z1128⟩⟩,⟨⟨(R u78 Z284 78),(R u85 Z1475 85),Z2482,Z3824⟩,⟨(R u78 Z718 78),(R u36 Z1771 36),(R u114 Z2797 114),Z4032⟩,⟨(R u91 Z980 91),(R Z1983 u167 167),Z3155,Z4167⟩,⟨(R u85 Z1169 85),(R u101 Z2316 101),Z3491,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1245 57),(R u78 Z2375 78),Z3560⟩,⟨Z403,(R u78 Z1543 78),(R (R Z2618 u59 59) u179 179),(R Z3920 u76 76)⟩,⟨(R (R Z799 u14 14) u15 15),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u120 Z2889 120),Z4090⟩,⟨Z1041,(R u120 Z2057 120),Z3247,Z1041⟩⟩,⟨⟨Z87,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2413,Z3666⟩,⟨Z475,(R u32 Z1608 32),(R u120 (R u114 Z2674 114) 120),Z3982⟩,⟨Z897,(R u101 Z1898 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4122 u106 106)⟩,⟨(R u21 Z1081 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3313 u96 96),(R u21 Z1081 21)⟩⟩,⟨⟨Z149,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2444,Z3765⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2742 85) 101),Z4014⟩,⟨Z943,(R u101 Z1939 101),(R u57 Z3106 57),Z4149⟩,⟨(R u21 Z1133 21),(R (R (R Z2273 u76 76) u100 100) u106 106),Z3424,(R u21 Z1133 21)⟩⟩,⟨⟨(R u78 Z291 78),(R u85 Z1488 85),Z2486,Z3868⟩,⟨(R u78 Z723 78),Z1782,Z2823,(R Z4039 u106 106)⟩,⟨Z995,(R u101 Z1997 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z995⟩,⟨Z1182,Z2330,Z3498,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u32 Z1199 32),Z2343,Z3506⟩,⟨(R u79 Z334 79),(R u32 Z1501 32),(R (R u114 Z2588 114) u122 122),Z3901⟩,⟨(R u79 (R Z771 u75 75) 79),Z1811,(R u120 Z2838 120),Z4045⟩,⟨(R (R Z1015 u28 28) u148 148),Z2011,(R Z3205 u122 122),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z43 1),(R u121 (R u91 Z1274 91) 121),Z2387,Z3610⟩,⟨(R u1 Z417 1),Z1553,Z2639,(R Z3927 u76 76)⟩,⟨Z830,(R u37 Z1878 37),(R u120 Z2907 120),Z4098⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2074 57),(R Z3262 u123 123),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1336 u122 122),(R u79 Z2418 79),Z3694⟩,⟨(R u78 Z491 78),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2682,Z3992⟩,⟨(R u114 Z922 114),(R u37 Z1907 37),(R u121 Z2943 121),Z4128⟩,⟨(R u85 Z1104 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3321,(R u85 Z1104 85)⟩⟩,⟨⟨Z158,Z1447,Z2462,Z3811⟩,⟨(R u79 (R u78 Z647 78) 79),(R u36 Z1727 36),(R u120 (R u114 Z2790 114) 120),(R Z4023 u106 106)⟩,⟨(R Z962 u27 27),(R u37 Z1961 37),Z3129,Z4157⟩,⟨(R Z1154 u151 151),(R u37 Z2290 37),Z3441,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1220,(R Z2354 u14 14),Z3522⟩,⟨(R u79 Z346 79),(R u32 Z1513 32),(R (R u114 Z2593 114) u122 122),Z3909⟩,⟨(R u79 (R Z775 u75 75) 79),(R u36 Z1821 36),(R u120 Z2842 120),(R Z4081 u106 106)⟩,⟨Z1023,(R Z2035 u56 56),(R Z3210 u122 122),Z1023⟩⟩,⟨⟨(R u65 Z64 65),Z1293,Z2399,Z3635⟩,⟨(R Z455 u75 75),(R u91 (R u79 Z1591 79) 91),(R Z2645 u123 123),(R Z3933 u76 76)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R Z1888 u5 5) 37),(R u120 Z2911 120),Z4102⟩,⟨(R u85 Z1064 85),(R u121 Z2106 121),(R u120 Z3295 120),(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u91 Z1369 91),Z2425,Z3747⟩,⟨Z521,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u120 Z2691 120),Z4000⟩,⟨Z926,(R u37 Z1913 37),Z3096,Z4134⟩,⟨(R u85 Z1109 85),(R Z2217 u123 123),Z3326,(R u85 Z1109 85)⟩⟩,⟨⟨Z173,(R u21 Z1458 21),Z2473,Z3820⟩,⟨(R u78 Z702 78),(R (R Z1760 u100 100) u106 106),(R u120 Z2794 120),Z4028⟩,⟨(R u91 Z971 91),(R u37 Z1972 37),(R u121 Z3143 121),Z4161⟩,⟨(R u85 Z1166 85),(R u101 Z2307 101),Z3475,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1229 u96 96),Z2369,Z3546⟩,⟨Z385,(R u78 Z1532 78),Z2613,Z3915⟩,⟨Z795,(R u36 Z1834 36),Z2858,Z4085⟩,⟨Z1037,(R u120 Z2051 120),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1037⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2409,Z3661⟩,⟨Z469,(R u91 Z1597 91),Z2656,(R Z3938 u76 76)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1892 101),(R u57 Z2926 57),(R Z4118 u106 106)⟩,⟨(R u21 Z1077 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3302,(R u21 Z1077 21)⟩⟩,⟨⟨(R Z139 u75 75),(R (R u91 (R Z1390 u75 75) 91) u123 123),Z2435,Z3755⟩,⟨Z567,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2719 21) 37),Z4008⟩,⟨Z930,(R u101 Z1936 101),(R (R Z3101 u122 122) u123 123),Z4139⟩,⟨Z1129,(R (R Z2222 u75 75) u123 123),Z3412,Z1129⟩⟩,⟨⟨Z285,(R u85 Z1481 85),Z2483,Z3825⟩,⟨(R u78 Z719 78),(R u36 Z1773 36),(R u114 Z2798 114),Z4033⟩,⟨(R u91 Z982 91),(R u101 Z1985 101),Z3158,(R u91 Z982 91)⟩,⟨(R u85 Z1170 85),(R u101 Z2320 101),Z3493,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1256 u27 27),(R Z2376 u106 106),Z3561⟩,⟨Z404,Z1544,(R (R Z2619 u59 59) u179 179),(R Z3921 u76 76)⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u120 Z2894 120),Z4091⟩,⟨(R u21 Z1044 21),(R Z2059 u100 100),Z3257,(R u21 Z1044 21)⟩⟩,⟨⟨Z88,Z1325,Z2414,Z3668⟩,⟨Z479,(R u32 Z1609 32),(R u114 Z2675 114),Z3983⟩,⟨(R Z906 u50 50),(R u101 Z1901 101),(R u121 Z2939 121),(R Z4123 u106 106)⟩,⟨(R u21 Z1082 21),Z2170,Z3317,(R u21 Z1082 21)⟩⟩,⟨⟨(R u36 Z150 36),(R u91 Z1422 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3769⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2745 85) 101),Z4016⟩,⟨Z946,Z1957,(R u57 Z3111 57),Z4151⟩,⟨(R u21 Z1140 21),(R (R (R Z2275 u76 76) u100 100) u106 106),Z3425,(R u21 Z1140 21)⟩⟩,⟨⟨(R u78 Z293 78),(R u85 Z1490 85),Z2487,Z3871⟩,⟨(R u79 Z764 79),Z1785,Z2824,Z4040⟩,⟨Z1001,(R u101 Z1998 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z1001⟩,⟨(R u32 Z1187 32),Z2332,Z3500,(R u32 Z1187 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
