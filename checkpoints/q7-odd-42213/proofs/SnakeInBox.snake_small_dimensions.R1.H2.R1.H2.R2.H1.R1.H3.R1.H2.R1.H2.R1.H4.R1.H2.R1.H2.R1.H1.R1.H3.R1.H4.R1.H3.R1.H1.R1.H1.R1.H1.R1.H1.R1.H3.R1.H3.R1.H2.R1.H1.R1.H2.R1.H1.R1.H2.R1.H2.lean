import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2753263 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10469859356) (lf 155655) (lf 155655)) (lf 4094042157) (lf 6510223377) (lf 17114816731)) (node (node (lf 112711552868493) (lf 15302418532) (lf 112711552868493) (lf 112711552868493)) (lf 1482805) (lf 1024077) (lf 3326231)) (node (lf 120407060603027) (lf 8389107765) (lf 1062977070777794724) (lf 3440961)) (node (lf 8412490009117514285188) (lf 6912794631) (lf 16040714415) (lf 3539303))) (node (node (node (lf 9592613182895642705925) (lf 15301640227) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 3288719399) (lf 14698602707) (lf 69826438225983)) (node (node (lf 7674638256168252850316) (lf 126458870415456) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 34638307680295) (lf 123710025195735) (lf 3326245)) (node (lf 12819112087) (lf 1135011022429913244) (lf 1071983720075411622) (lf 3244363)) (node (lf 127005875314855) (lf 180324605132808) (lf 17248919761) (lf 3408249))) (node (node (node (lf 4765048839) (lf 117659019165736) (lf 4765048839) (lf 4765048839)) (lf 12819226767) (lf 118211661586583) (lf 141304359002337)) (node (node (lf 7748434236364146507923) (lf 139653412798566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 855785096552530070) (lf 1843297) (lf 3309867)) (node (lf 1335331) (lf 140200551833775) (lf 1007723) (lf 3473751)) (node (lf 1333091880732508168) (lf 1925339) (lf 679987) (lf 3539325))) (node (node (node (lf 73733) (lf 15772057652) (lf 73733) (lf 73733)) (lf 11879653521) (lf 16846151899) (lf 3350935)) (node (lf 118209782145171) (lf 94905178124558541550665754) (lf 6913040483) (lf 3408183)) (node (lf 55528894275589) (lf 630853) (lf 139104127590605) (lf 3514795)) (node (lf 8560118009301034107016) (lf 7449747535) (lf 141303956054201) (lf 126453501706256)))) (node (node (node (node (lf 1335429) (lf 11274616867) (lf 1335429) (lf 1335429)) (lf 3020201997) (lf 14027448465) (lf 2072701)) (node (node (lf 11745239183) (lf 16644595832) (lf 11745239183) (lf 11745239183)) (lf 169328347856932) (lf 12839492374438240419868) (lf 3473689)) (node (lf 1286173) (lf 68723570810925) (lf 1612349146651181094) (lf 3211591)) (node (lf 30239321546759) (lf 127008023109831) (lf 140203773255855) (lf 3342701))) (node (node (node (lf 13221568645) (lf 1925155) (lf 13221568645) (lf 13221568645)) (lf 3154436111) (lf 22817685572) (lf 1720444884026638398)) (node (node (lf 1812127763) (lf 138553498501216) (lf 1812127763) (lf 1812127763)) (lf 1396149973036711958) (lf 140202833862871) (lf 3309863)) (node (lf 14966841495) (lf 4228341815) (lf 16712016103) (lf 3178833)) (node (lf 127005875298439) (lf 876621) (lf 15638077617) (lf 3506553))) (node (node (node (lf 11208351879) (lf 11275165736) (lf 11208351879) (lf 11208351879)) (lf 1450033) (lf 972895731106496662) (lf 17249050873)) (node (node (lf 98966046916740) (lf 16913358972) (lf 98966046916740) (lf 98966046916740)) (lf 101717107974313) (lf 123710025179297) (lf 3211569)) (node (lf 811043) (lf 4228358193) (lf 2056427) (lf 3195229)) (node (lf 101716705222823) (lf 7315529805) (lf 2056371) (lf 3441023))) (node (node (node (lf 2751602697) (lf 13087719478) (lf 2751602697) (lf 2751602697)) (lf 3959857203) (lf 794715) (lf 3482023)) (node (lf 118209782145159) (lf 12819325083) (lf 1876069) (lf 3522871)) (node (lf 88255274414894044026257412) (lf 565253) (lf 9298226494919463764140) (lf 3342691)) (node (lf 876603) (lf 14027448519) (lf 140754200232120) (lf 138548129792016)))) (node (node (node (node (lf 1597575) (lf 12214255651) (lf 1597575) (lf 1597575)) (lf 12685025453) (lf 15101206673) (lf 140754468946156)) (node (node (lf 1187857) (lf 125358687682646) (lf 1187857) (lf 1187857)) (lf 101716973625493) (lf 53332690001999) (lf 3244315)) (node (lf 720662262378037388) (lf 139100906021045) (lf 131407277777095) (lf 3375433)) (node (lf 56628540137479) (lf 1035941177349128326) (lf 16040960209) (lf 3342703))) (node (node (node (lf 13221666949) (lf 16644333688) (lf 13221666949) (lf 13221666949)) (lf 91277957943850287122137102) (lf 1540282755446358086) (lf 141304358756543)) (node (node (lf 10403094675) (lf 15772450916) (lf 10403094675) (lf 10403094675)) (lf 101717107957927) (lf 17114603743) (lf 3424553)) (node (lf 999903581619568790) (lf 8523341871) (lf 15638241449) (lf 3391829)) (node (lf 8486322024707295297670) (lf 1695949) (lf 1153052362329948336) (lf 3309947))) (node (node (node (lf 13356032135) (lf 139649252048936) (lf 13356032135) (lf 13356032135)) (lf 3288702993) (lf 15034163414) (lf 3162371)) (node (node (lf 3691175943) (lf 139654620758136) (lf 3691175943) (lf 3691175943)) (lf 101717040857256) (lf 141302345375905) (lf 3309875)) (node (lf 1859747) (lf 175926021685296) (lf 13429720636300764741676) (lf 3277151)) (node (lf 101716168319113) (lf 15906513101) (lf 137454121795762) (lf 10939924496))) (node (node (node (lf 92368171745412) (lf 126456051843126) (lf 92368171745412) (lf 92368171745412)) (lf 92484965266054652776169490) (lf 745501) (lf 3547567)) (node (lf 18790662152) (lf 9224227824150620029082) (lf 1603340847750594628) (lf 3178813)) (node (lf 99517145063557) (lf 112163408068740) (lf 69826438094895) (lf 3457381)) (node (lf 1925293) (lf 13893165199) (lf 8523849851) (lf 92369446043676)))) (node (node (node (node (lf 1089541) (lf 14362001443) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 745555) (lf 140754468831420)) (node (node (lf 114910844559501) (lf 136353804124246) (lf 114910844559501) (lf 114910844559501)) (lf 828761849185206420) (lf 69825364418639) (lf 3178789)) (node (lf 846764701413179532) (lf 139100905971869) (lf 1071984270166999238) (lf 3490121)) (node (lf 100617059377319) (lf 5436399625) (lf 17248936113) (lf 3506547))) (node (node (node (lf 2617319431) (lf 17046986878) (lf 2617319431) (lf 2617319431)) (lf 16040468655) (lf 119311441748167) (lf 1153061708313116862)) (node (node (lf 12013723795) (lf 15435915366) (lf 12013723795) (lf 12013723795)) (lf 101717107859607) (lf 140202699579599) (lf 3162411)) (node (lf 10805813393) (lf 12819325111) (lf 1925227) (lf 3539285)) (node (lf 26940786663433) (lf 1695939) (lf 1007699) (lf 3416479))) (node (node (node (lf 73735) (lf 123157382692916) (lf 73735) (lf 73735)) (lf 11879702673) (lf 778331) (lf 3252619)) (node (lf 47832446984199) (lf 1531963) (lf 1153045214564843680) (lf 3473717)) (node (lf 29139809902597) (lf 1630403) (lf 15906676909) (lf 3408225)) (node (lf 8560118009301034123428) (lf 1062963875027648652) (lf 3080313) (lf 13087408144))) (node (node (node (lf 95117487743109) (lf 138550679928886) (lf 95117487743109) (lf 95117487743109)) (lf 12550856883) (lf 794653) (lf 3293453)) (node (lf 1270064576834265106) (lf 8389107771) (lf 1062977070778040516) (lf 3277119)) (node (lf 125906229502117) (lf 5839118407) (lf 16040911055) (lf 3408231)) (node (lf 1925307) (lf 1712209) (lf 114248139091603012690067514) (lf 117658213859356))))) (node (node (node (node (node (lf 1161947396767268868) (lf 136349911810076) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 3288702989) (lf 12396644407632502292496) (lf 17114816699)) (node (node (lf 95118293049477) (lf 15436636262) (lf 95118293049477) (lf 95118293049477)) (lf 33538661834789) (lf 630813) (lf 3375385)) (node (lf 12550627475) (lf 4094009373) (lf 1892455) (lf 3506497)) (node (lf 1368103) (lf 56630687948871) (lf 140203773452495) (lf 3178861))) (node (node (node (lf 9463472261) (lf 15302156388) (lf 9463472261) (lf 9463472261)) (lf 4228259887) (lf 14430134419) (lf 1720444884832075870)) (node (node (lf 7674638256168252850312) (lf 15033262176) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 30239992635415) (lf 140202833862875) (lf 3162407)) (node (lf 14966595727) (lf 1135011022429847708) (lf 15638257893) (lf 3260747)) (node (lf 127004935774343) (lf 180325276237832) (lf 17248919729) (lf 3424633))) (node (node (node (lf 10134560903) (lf 123156577386536) (lf 10134560903) (lf 10134560903)) (lf 16040583343) (lf 122609976533143) (lf 17249067257)) (node (node (lf 99516339626131) (lf 16643981419) (lf 99516339626131) (lf 99516339626131)) (lf 828762948696850582) (lf 6510338129) (lf 3326251)) (node (lf 303139) (lf 17114325175) (lf 1941739) (lf 3490135)) (node (lf 1333091880732491784) (lf 1053962173398220994) (lf 1666398938913718322) (lf 3359103))) (node (node (node (lf 2751537157) (lf 136351522422836) (lf 2751537157) (lf 2751537157)) (lf 797232803100295312) (lf 14698569883) (lf 3416479)) (node (lf 12282159239) (lf 12819341499) (lf 13060772241828668530722) (lf 3424567)) (node (lf 88253503491431971867082756) (lf 6778626117) (lf 139104127590573) (lf 3539297)) (node (lf 385069) (lf 6375989319) (lf 136904835801273) (lf 9664552976)))) (node (node (node (node (lf 1597573) (lf 11275624488) (lf 1597573) (lf 1597573)) (lf 7315234853) (lf 15101206733) (lf 8389615677)) (node (node (lf 13892722831) (lf 16913031292) (lf 13892722831) (lf 13892722831)) (lf 169328817643556) (lf 1826911) (lf 3490073)) (node (lf 1279055281468424204) (lf 68723570810909) (lf 1612345298024710182) (lf 3227975)) (node (lf 56628540153895) (lf 127007486173319) (lf 9372022478413690945710) (lf 3211631))) (node (node (node (lf 11074117765) (lf 1335403) (lf 11074117765) (lf 11074117765)) (lf 7449468967) (lf 1761367) (lf 14093884496544365527102)) (node (node (lf 3422740499) (lf 139653010145376) (lf 3422740499) (lf 3422740499)) (lf 1396146124410372118) (lf 15101321431) (lf 3326247)) (node (lf 14966841487) (lf 8523341883) (lf 15638257833) (lf 3211601)) (node (lf 6715398561535624495238) (lf 876623) (lf 1153052362330144976) (lf 3539321))) (node (node (node (lf 13355835527) (lf 15771959336) (lf 13355835527) (lf 13355835527)) (lf 3288719401) (lf 999917878962077846) (lf 141304224751841)) (node (node (lf 1237015) (lf 17046683755) (lf 1237015) (lf 1237015)) (lf 136901614297269) (lf 141302345490641) (lf 3309873)) (node (lf 1351843) (lf 175926021685296) (lf 1941613) (lf 3277149)) (node (lf 128104984289447) (lf 630853) (lf 1859795) (lf 3506559))) (node (node (node (lf 335881) (lf 117659958689846) (lf 335881) (lf 335881)) (lf 3557187603) (lf 8389402715) (lf 3490053)) (node (lf 963870385950048390) (lf 16845889723) (lf 59930162520101) (lf 3359035)) (node (lf 99517413531813) (lf 6778560517) (lf 1957999) (lf 3375461)) (node (lf 10994736881380318609442) (lf 14966989007) (lf 136904768684216) (lf 139647641436176)))) (node (node (node (node (lf 1335443) (lf 12215148598) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 1008921229322190992) (lf 1153060609606910140)) (node (node (lf 26939175837705) (lf 126458199326806) (lf 26939175837705) (lf 26939175837705)) (lf 103915996881045) (lf 69825498701911) (lf 3326235)) (node (lf 846764701413228692) (lf 139100906021021) (lf 128108608413863) (lf 3408201)) (node (lf 88858040197222780681601030) (lf 1035945575395639430) (lf 16040960177) (lf 3482023))) (node (node (node (lf 13221798021) (lf 16912449571) (lf 13221798021) (lf 13221798021)) (lf 11879702695) (lf 1540282755446358038) (lf 1153061709118554334)) (node (node (lf 12013707411) (lf 136354743648356) (lf 12013707411) (lf 12013707411)) (lf 101717107957911) (lf 140202699612375) (lf 3457321)) (node (lf 999903581619568782) (lf 69823216705591) (lf 136904835899561) (lf 3424597)) (node (lf 1384489) (lf 1679555) (lf 1153052362061512880) (lf 3342715))) (node (node (node (lf 7305658333200028598407) (lf 100067638165556) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288670225) (lf 16644776150) (lf 3187075)) (node (node (lf 5838659591) (lf 139654889193596) (lf 5838659591) (lf 5838659591)) (lf 136351858475188) (lf 1153045214564909264) (lf 3375413)) (node (lf 1351717) (lf 21475344432) (lf 13429788191944845393964) (lf 3318163)) (node (lf 101716705222793) (lf 15906480325) (lf 2039929) (lf 92368640737296))) (node (node (node (lf 9887797121270329483268) (lf 12214689846) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12282405043) (lf 8389353501) (lf 3383707)) (node (lf 18790662152) (lf 1548349) (lf 1603340847750594596) (lf 3244349)) (node (lf 125906229469349) (lf 1026932878448541828) (lf 13503516619794991923246) (lf 3506533)) (node (lf 1532079) (lf 16040845519) (lf 8389615675) (lf 98966515908636)))) (node (node (node (node (lf 2483101701) (lf 14362632278) (lf 2483101701) (lf 2483101701)) (lf 15906349229) (lf 679955) (lf 2089087)) (node (node (lf 6493974569610265067656) (lf 138552827412566) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 846776247694688404) (lf 12913153249393756520526) (lf 3195173)) (node (lf 10805797015) (lf 139100905906333) (lf 1071984270166999206) (lf 3539273)) (node (lf 96218610196615) (lf 5436383241) (lf 17248919785) (lf 3539315))) (node (node (node (lf 4764803079) (lf 98967321215016) (lf 4764803079) (lf 4764803079)) (lf 12819226791) (lf 119311441748119) (lf 1148555359906676926)) (node (node (lf 14161207443) (lf 15772467302) (lf 14161207443) (lf 14161207443)) (lf 105015642841255) (lf 14967038159) (lf 3195179)) (node (lf 15100813469) (lf 140200551866551) (lf 893035) (lf 3359063)) (node (lf 26940786647049) (lf 1794255) (lf 1007667) (lf 3441021))) (node (node (node (lf 2751537159) (lf 125356405981236) (lf 2751537159) (lf 2751537159)) (lf 97318390276241) (lf 1007707) (lf 3260675)) (node (lf 10256777044238822162438) (lf 4228358203) (lf 9445746397715736690848) (lf 3506485)) (node (lf 55528894308389) (lf 1728707) (lf 16980484301) (lf 3440993)) (node (lf 8560081976655523119240) (lf 1695823) (lf 3080313) (lf 117657408552976))) (node (node (node (lf 112709673787525) (lf 139650191573046) (lf 112709673787525) (lf 112709673787525)) (lf 12282388627) (lf 8389402701) (lf 3326221)) (node (lf 10537361555) (lf 68723570860085) (lf 1062977070778040484) (lf 3350935)) (node (lf 125905692565637) (lf 6912860231) (lf 16040911023) (lf 3424615)) (node (lf 1053944579064430754) (lf 6510223439) (lf 17114833147) (lf 123155772080156))))) (node (node (node (node (node (lf 1106053) (lf 138548935098396) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 15101206735) (lf 16846119099)) (node (node (lf 112711552966797) (lf 1597547) (lf 112711552966797) (lf 112711552966797)) (lf 1387141674136125476) (lf 1024029) (lf 3408153)) (node (lf 14698111123) (lf 8389107757) (lf 61029808136231) (lf 3522881)) (node (lf 30239724216359) (lf 56630687883271) (lf 140203773452463) (lf 3244397))) (node (node (node (lf 10000343173) (lf 15435874339) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 14698569875) (lf 1720444884832075838)) (node (node (lf 7674638256168252833928) (lf 15772418144) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 34638307581975) (lf 15101321435) (lf 3211559)) (node (lf 12819062935) (lf 1135011022027194524) (lf 136904835916005) (lf 3293515)) (node (lf 100617059360903) (lf 180325276221448) (lf 17248886993) (lf 3449251))) (node (node (node (lf 11208302727) (lf 125355600674856) (lf 11208302727) (lf 11208302727)) (lf 16040452239) (lf 999917878962176198) (lf 141304358969569)) (node (node (lf 99516339626117) (lf 16644923512) (lf 99516339626117) (lf 99516339626117)) (lf 855785096552431766) (lf 193520556818512) (lf 3457327)) (node (lf 319523) (lf 17114325167) (lf 1958123) (lf 3539287)) (node (lf 101716168335525) (lf 1679437) (lf 2056419) (lf 3383707))) (node (node (node (lf 2751602697) (lf 138550545711156) (lf 2751602697) (lf 2751602697)) (lf 1466419) (lf 16846119067) (lf 3449251)) (node (lf 14429642887) (lf 12685107355) (lf 15504023779) (lf 3473719)) (node (lf 88255274414894044227608610) (lf 5167947781) (lf 130307497500845) (lf 3228003)) (node (lf 483373) (lf 7449731143) (lf 140754200363224) (lf 15771762704)))) (node (node (node (node (lf 1204359) (lf 12080021539) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 123709085556881) (lf 8389500989)) (node (node (lf 13892968591) (lf 17047249022) (lf 13892968591) (lf 13892968591)) (lf 103916265447603) (lf 53332690034775) (lf 3522841)) (node (lf 103914654638235) (lf 95509714816837451367415836) (lf 1612349146650951718) (lf 3260743)) (node (lf 56627600613383) (lf 127008023044231) (lf 16040960233) (lf 3285391))) (node (node (node (lf 13221601413) (lf 1925283) (lf 13221601413) (lf 13221601413)) (lf 4228243471) (lf 52232641470535) (lf 141304358985967)) (node (node (lf 5570224147) (lf 126459138850916) (lf 5570224147) (lf 5570224147)) (lf 1396149973036613654) (lf 140202833862863) (lf 3375401)) (node (lf 855771900466610318) (lf 4228309039) (lf 136904835915945) (lf 3293521)) (node (lf 8486322024707362447522) (lf 876635) (lf 1153052362330144944) (lf 3187075))) (node (node (node (lf 11208417415) (lf 136350717116456) (lf 11208417415) (lf 11208417415)) (lf 3288719377) (lf 999917328870719638) (lf 17249050849)) (node (node (lf 3691175955) (lf 17047576702) (lf 3691175955) (lf 3691175955)) (lf 136901614297257) (lf 141302345441489) (lf 3326257)) (node (lf 1368227) (lf 175926021685296) (lf 68726792429645) (lf 3342685)) (node (lf 101716168335497) (lf 893005) (lf 1859763) (lf 3539327))) (node (node (node (lf 92918464454791) (lf 123157516910646) (lf 92918464454791) (lf 92918464454791)) (lf 3959873587) (lf 6510305309) (lf 3514795)) (node (lf 18790662152) (lf 12550824091) (lf 55531981545509) (lf 3391803)) (node (lf 95119098552453) (lf 6778560517) (lf 69826438291535) (lf 3391845)) (node (lf 1433773) (lf 14966972615) (lf 1153058409375531192) (lf 10469269532)))) (node (node (node (node (lf 1597587) (lf 1597475) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 1728595) (lf 140754468946108)) (node (node (lf 114908697059469) (lf 14362173526) (lf 114908697059469) (lf 114908697059469)) (lf 846777897163571364) (lf 69825498701903) (lf 3490077)) (node (lf 846764701413228684) (lf 103915996946589) (lf 127008828350631) (lf 3424585)) (node (lf 88859811084653856798556166) (lf 5436399685) (lf 16040927441) (lf 3359091))) (node (node (node (lf 7231862348606289805445) (lf 16912769148) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819243183) (lf 1540278906820018198) (lf 1153061709118554302)) (node (node (lf 14161191059) (lf 138553766936676) (lf 14161191059) (lf 14161191059)) (lf 105015777091751) (lf 14967070935) (lf 3506473)) (node (lf 999903581619536014) (lf 69823216672815) (lf 16712016041) (lf 3473749)) (node (lf 26940786663461) (lf 1794253) (lf 1153051262549885104) (lf 3375485))) (node (node (node (lf 1122313) (lf 13087703092) (lf 1122313) (lf 1122313)) (lf 11215841098488869093392) (lf 16644833497) (lf 3195139)) (node (lf 5838921751) (lf 136351858475176) (lf 1013431976446263456) (lf 3391797)) (node (lf 29140078370853) (lf 21475328048) (lf 16980484325) (lf 3342687)) (node (lf 128105521225897) (lf 13758931085) (lf 3080313) (lf 98965710602256))) (node (node (node (lf 9887797121271134814221) (lf 15772074038) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 12550840499) (lf 794701) (lf 3195149)) (node (lf 2293768) (lf 4094124085) (lf 1603336999258325028) (lf 3277117)) (node (lf 125905424130181) (lf 125357547602052) (lf 13503584176538449985582) (lf 3539301)) (node (lf 1925295) (lf 16040714383) (lf 8523833435) (lf 100066027552796)))) (node (node (node (node (lf 4630585349) (lf 15033172003) (lf 4630585349) (lf 4630585349)) (lf 8707709976289488437388) (lf 6107619411) (lf 69827243663423)) (node (node (lf 7674566190327676371080) (lf 139652339056726) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 846777897163456660) (lf 12913288357932669026382) (lf 3227941)) (node (lf 14966595739) (lf 851282596235411612) (lf 1044962122311188646) (lf 3162443)) (node (lf 127005338443943) (lf 180325276237892) (lf 15906709713) (lf 3252619))) (node (node (node (lf 2617434119) (lf 100066832859176) (lf 2617434119) (lf 2617434119)) (lf 11745419407) (lf 122610110881991) (lf 141304359002361)) (node (node (lf 12013756563) (lf 136354877866086) (lf 12013756563) (lf 12013756563)) (lf 105015642742935) (lf 17114587351) (lf 3244331)) (node (lf 15100813457) (lf 17114325179) (lf 909419) (lf 3408215)) (node (lf 10920688686960707141640) (lf 1925327) (lf 811091) (lf 3473789))) (node (node (node (lf 1140924421) (lf 126455917625396) (lf 1140924421) (lf 1140924421)) (lf 11879686313) (lf 6376087579) (lf 3293443)) (node (lf 12282159251) (lf 4094124083) (lf 1153045214162190496) (lf 3522869)) (node (lf 55528088969221) (lf 1859779) (lf 16980484269) (lf 3473761)) (node (lf 8560118005452542083208) (lf 5436465223) (lf 3080313) (lf 123154966773776))) (node (node (node (lf 95118293082253) (lf 14362894422) (lf 95118293082253) (lf 95118293082253)) (lf 12550824083) (lf 6510190621) (lf 3227927)) (node (lf 12550643867) (lf 4094074925) (lf 1044961022799544484) (lf 3375425)) (node (lf 125906229436549) (lf 6912925767) (lf 17114718415) (lf 3457383)) (node (lf 1417261) (lf 6510223437) (lf 16980599003) (lf 125354795368476))))) (node (node (node (node (node (lf 1204357) (lf 139648446742556) (lf 1204357) (lf 1204357)) (lf 4094009381) (lf 123709085573265) (lf 9372081034554964132026)) (node (node (lf 9731956871) (lf 1925315) (lf 9731956871) (lf 9731956871)) (lf 169328817643570) (lf 8389238813) (lf 3424537)) (node (lf 14698373275) (lf 8389107741) (lf 1612349146651181126) (lf 3547567)) (node (lf 56628003282983) (lf 12027736550504854511622) (lf 131407143362735) (lf 3309933))) (node (node (node (lf 11074084997) (lf 15436374118) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 981902380672499858) (lf 1720444884831944766)) (node (node (lf 1204243) (lf 136354475212896) (lf 1204243) (lf 1204243)) (lf 1396149973036711974) (lf 123710025162959) (lf 3227943)) (node (lf 12819062927) (lf 1564735) (lf 128108608659625) (lf 3342667)) (node (lf 127005875364007) (lf 745549) (lf 17248886961) (lf 3473785))) (node (node (node (lf 13355786375) (lf 126455112319016) (lf 13355786375) (lf 13355786375)) (lf 8781505959783715618958) (lf 999917878962176150) (lf 17249067233)) (node (node (lf 85771907383428) (lf 16912449643) (lf 85771907383428) (lf 85771907383428)) (lf 855784546461073558) (lf 123710025179345) (lf 3178801)) (node (lf 417827) (lf 1144019321196298414) (lf 1925347) (lf 3178845)) (node (lf 128104447402149) (lf 663629) (lf 2056403) (lf 3408255))) (node (node (node (lf 139273) (lf 139650057355316) (lf 139273) (lf 139273)) (lf 3691421747) (lf 1126021967331868826) (lf 3457285)) (node (lf 14429905047) (lf 16845873339) (lf 8634112179769926238370) (lf 3506487)) (node (lf 88255274378863047984037892) (lf 827461) (lf 139104127393965) (lf 3309923)) (node (lf 483375) (lf 7449862223) (lf 140754200363192) (lf 136349106503696)))) (node (node (node (node (lf 1335431) (lf 12080930868) (lf 1335431) (lf 1335431)) (lf 11879686309) (lf 14027432081) (lf 1711436586065690684)) (node (node (lf 927837190414786694) (lf 123159664394326) (lf 927837190414786694) (lf 927837190414786694)) (lf 103916265447589) (lf 69825498701915) (lf 3162395)) (node (lf 6936696433977169445004) (lf 103916399665309) (lf 13208364209366475784230) (lf 3293511)) (node (lf 56628540203047) (lf 963883583311200390) (lf 17248936173) (lf 3309935))) (node (node (node (lf 11074183301) (lf 16643981347) (lf 11074183301) (lf 11074183301)) (lf 7449600047) (lf 52232641372183) (lf 141304358887615)) (node (node (lf 10134659219) (lf 15301697636) (lf 10134659219) (lf 10134659219)) (lf 11437260579116744491030) (lf 15101321423) (lf 3408169)) (node (lf 999887088542466190) (lf 8523341879) (lf 16712016101) (lf 3375445)) (node (lf 8486285992611741450374) (lf 1486246157188972620) (lf 1071986469257216176) (lf 3219847))) (node (node (node (lf 13355901063) (lf 138549740404776) (lf 13355901063) (lf 13355901063)) (lf 3288703017) (lf 136904298930391) (lf 17249018081)) (node (node (lf 5838659603) (lf 138555109113976) (lf 5838659603) (lf 5838659603)) (lf 136901614280873) (lf 123709622460577) (lf 3277107)) (node (lf 1466531) (lf 21475344444) (lf 68726792429613) (lf 3211615)) (node (lf 101716705222821) (lf 14027432133) (lf 1728691) (lf 85771570872336))) (node (node (node (lf 92918464454789) (lf 125356540198966) (lf 92918464454789) (lf 92918464454789)) (lf 3691405331) (lf 1024091) (lf 3522821)) (node (lf 2293782) (lf 16845856923) (lf 59930162274341) (lf 3440955)) (node (lf 125905692598437) (lf 125907840311429) (lf 69826438291503) (lf 3424613)) (node (lf 1532077) (lf 16040714439) (lf 2056315) (lf 10940022812)))) (node (node (node (node (lf 873787397950718084) (lf 1597603) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611185293) (lf 712787) (lf 139105000063164)) (node (node (lf 114908697043081) (lf 15772336214) (lf 114908697043081) (lf 114908697043081)) (lf 846777897163571348) (lf 69825364451415) (lf 3522845)) (node (lf 846763051944411276) (lf 139100905971885) (lf 131407143297191) (lf 3457353)) (node (lf 88859811120685952352403462) (lf 4765294601) (lf 17248936145) (lf 3391859))) (node (node (node (lf 1543577607) (lf 17046683683) (lf 1543577607) (lf 1543577607)) (lf 11879702671) (lf 1540282755446259734) (lf 1153061709118423230)) (node (node (lf 10403111059) (lf 139653278580836) (lf 10403111059) (lf 10403111059)) (lf 105015777091735) (lf 17114587355) (lf 3522857)) (node (lf 999903581216882830) (lf 11732696719070832541742) (lf 1117020816129425576) (lf 3490133)) (node (lf 22542605918217) (lf 1925325) (lf 1007715) (lf 3391869))) (node (node (node (lf 2751537159) (lf 117659824472116) (lf 2751537159) (lf 2751537159)) (lf 11879702697) (lf 1794139) (lf 3227907)) (node (lf 47832446984211) (lf 136351858458792) (lf 1153045214564909216) (lf 3424565)) (node (lf 55528357437477) (lf 1614019) (lf 15906676941) (lf 3375457)) (node (lf 6789194545579406164104) (lf 15906480269) (lf 3080313) (lf 100065222246416))) (node (node (node (lf 86321394720901) (lf 136351656640566) (lf 86321394720901) (lf 86321394720901)) (lf 12148170899) (lf 1024097) (lf 3244301)) (node (lf 1270064574820999186) (lf 4094124061) (lf 1603340847750348836) (lf 3309885)) (node (lf 99517413499013) (lf 1630279) (lf 17114718439) (lf 3359079)) (node (lf 1532067) (lf 8781650092566125265038) (lf 8523833403) (lf 13087506460)))) (node (node (node (node (lf 4630814725) (lf 15033720928) (lf 4630814725) (lf 4630814725)) (lf 1433647) (lf 5839151123) (lf 69827243532351)) (node (node (lf 7674638247921714299016) (lf 125359358771296) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1499191) (lf 12913288357382577635406) (lf 3309861)) (node (lf 10805764239) (lf 1135011022429913260) (lf 1071984270166769830) (lf 3195211)) (node (lf 100616656707719) (lf 1477224662940811272) (lf 15906709681) (lf 3375481))) (node (node (node (lf 4764917767) (lf 13087604776) (lf 4764917767) (lf 4764917767)) (lf 16040452263) (lf 119311441649815) (lf 17249067261)) (node (node (lf 14161240211) (lf 138553901154406) (lf 14161240211) (lf 14161240211)) (lf 855785096552530086) (lf 17114587343) (lf 3260715)) (node (lf 123705863938193) (lf 12819292335) (lf 876643) (lf 3424599)) (node (lf 1333088032240467976) (lf 1794243) (lf 811059) (lf 3506557))) (node (node (node (lf 2751537157) (lf 12080472116) (lf 2751537157) (lf 2751537157)) (lf 11879686289) (lf 14967070931) (lf 3326211)) (node (lf 14429642899) (lf 8254890043) (lf 1859683) (lf 3359031)) (node (lf 55528894341157) (lf 1613893) (lf 15906480301) (lf 3490145)) (node (lf 8560118009301034123400) (lf 6376005711) (lf 141303956185273) (lf 125353990062096))) (node (node (node (lf 112710479126669) (lf 15033983072) (lf 112710479126669) (lf 112710479126669)) (lf 6863008549520194945170) (lf 8389402653) (lf 3277079)) (node (lf 14698127515) (lf 4094074909) (lf 1062975421309026468) (lf 3408193)) (node (lf 6641602578041397330052) (lf 5839052807) (lf 17114718383) (lf 3506535)) (node (lf 3288703013) (lf 5436448785) (lf 16980598971) (lf 126454307012636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10c22fcc5410bf1 0x124421848d586fa 0xc5414e48d78706 0xb0246cc0c502ee) (w 0x5c414e48db84e6 0x17c431348dd818a 0x238620b843291bf 0xfda471c5b90c4d)) (q (w 0x8e42578135009e 0x1ee43b648e5846a 0x19cc39d84368edb 0xa1a473c0f30d06) (w 0x1f1439d48e984ce 0xaaa476c71111d7 0x1b7a477c50b0b7e 0x23ce34188f18f8a))) (q (q (w 0x23d613380ef0552 0x45a47bc7b90f6d 0x173428d48f987aa 0x23f606a80ee91f7) (w 0x1a0a47fc5c70c65 0x3cc219890191d6 0x16ec154490380ce 0x19b43e486e70c4e)) (q (w 0x241639f87430cca 0x241e25784a50785 0x1842484c5c10865 0x1f143e1490b8bf6) (w 0xa1a487c7b5121b 0x244e2e0891185fe 0x219c48ac63d1215 0x216a48bc86310ca)))) (q (q (q (w 0x141a48cc8650aaa 0x1f143cf491b89c2 0x1cba48ec5d90f86 0x1bfa48fc73b0f8a) (w 0x155448549218f72 0x24963d7871e9247 0x1d5a493c5fb0c29 0x24a626287c30f8a)) (q (w 0x170a48fc91f0851 0x7ea3cac6730f2a 0x1e9436b492b868a 0x1df43c987408daf) (w 0x24be47886d2925b 0x13d2498c3430589 0xd0c16049338b7a 0x24de3dc8730926b))) (q (q (w 0x1d7a49cc55509f1 0x24ee381875f8ec2 0xd2c49ec9210da9 0x1cce3d28732927f) (w 0x1d624a0c4ab088d 0x17ec30949438f72 0x251e1398934928b 0x5ac0b988b103f5)) (q (w 0xcbc31349498296 0x25360d180529297 0x249a4a7c7c50df9 0x1f143da49518c82) (w 0x255647886fc92a7 0x7ea4abc353054e 0x8a4153495982d6 0x1b7c1534229845a))))) (q (q (q (q (w 0x256e1338288845b 0x1a524aec5550c31 0x1d4c39246958cda 0x257e0f583af0d82) (w 0xa5a4b0c19f0585 0x5ac14e496384ee 0x7ac33086c292cb 0x1b543dc87a08d87)) (q (w 0x256c4b4c5d912cf 0x25b6471843092d7 0x18524b7c5bf09e9 0xc9c1a949718632) (w 0x19f63ce867c92e7 0x24ee262893b06a5 0x7ea340c6610d01 0x1ee436a4975841e))) (q (q (w 0x20c4444801692ef 0x25e62ad86189113 0x1cdc4bdc7610db5 0x25fe214828912fb) (w 0x26063b887930e69 0x147a4c1c4f50852 0xc6414b49858342 0x26260cc82c4930f)) (q (w 0x1f0a19dc33b03f5 0x262e1a9894f929e 0x179a39bc7610e6d 0x152c30c498d859e) (w 0x26463d287a2931f 0x26562eb89938e02 0x24dc3d0499786a6 0x266620b85d90852)))) (q (q (q (w 0x1dda4cdc4ab0895 0x17d4313499d8f8a 0x26862aa85aa933f 0x119a4d1c5cf0585) (w 0x170421449a58bfa 0x1b0636081ea934f 0x4ba4d4c1a303bd 0xfbc2c549ab81fe)) (q (w 0x10940808466935b 0x26be47184328203 0x5340a782c31025 0x261e13989869363) (w 0xaaa4aac955069d 0x1eea4d9c6730dbe 0x1e943dd46d78dae 0x26de1248354936b))) (q (q (w 0xa9a4dcc32f054d 0x1eda4aac32f12aa 0x1ee435747b79242 0x1e9438049218daa) (w 0x18142e849bb8d62 0xebc492878a937b 0x25b24e0c573137f 0x199433687c90e86)) (q (w 0x124c15386e30dce 0x1e9439f496d865e 0x10c44e1c7c90e7f 0x16ec2e0894b138b) (w 0x1c524b6c49312da 0x271e3ad87158f4a 0x18ca4e4c4c50746 0x1e9437149cb8bf6)))))) (q (q (q (q (q (w 0x189c15389cd8f92 0x27463ce8656939f 0x7ea4e9c0030d7a 0x1e9435849d5862e) (w 0x275618889d48d63 0xebc00189d10e41 0xb04175860693a3 0x181a4ebc27b0ba2)) (q (w 0x9dc2e880c105de 0x25664ac829893b3 0x13ca4edc2670509 0x9cc14c49dd8b6e) (w 0x2786249843093bf 0x278e39887b90e25 0x255a116c6730459 0x3fc2334957865e))) (q (q (w 0xd46179835093cb 0xa9a4f3c32f06a5 0x99c15349e98b7e 0xc4c18d81fa93d7) (w 0x27b60ad84f48627 0x4d409782e9068d 0x197e330865e93df 0x782330c2770181)) (q (w 0x5cc27d89f18b46 0x16f427849f3859e 0xce410a81fa93eb 0x9cc46d8299052e) (w 0x27e613c85d093ef 0x1d0a4fdc4210c0a 0x27fe37389fd8ec2 0x5c4b1c0c312c5)))) (q (q (q (w 0x9e40fd4a0191ba 0x281606289869407 0x1742503c32f13d5 0x159c0fd4a098bfa) (w 0x18542fe85ff0786 0x1792505c3130c32 0x250c36a4a0d88a2 0x283e0a982889287)) (q (w 0xd3a508c30111d1 0xf0a49ec287127a 0x16cc2d683e90abe 0x10ac2284a1386b2) (w 0x285e2af85aa942b 0x28662d982130b55 0x179250dc43d0c65 0x15a250ec639087a))) (q (q (w 0xe3a50fc5ab1432 0x7240d54a2187da 0x288431c4a238466 0x289e30181fa944b) (w 0xd54514c7b70c1d 0x8cc2d94a2b8602 0x28be4ff82aa945b 0x28c606a8267086e)) (q (w 0x28ce1c783e90b65 0x1ad438cc7610e31 0x28de34280f4946b 0x19c43464a398cc6) (w 0x3d251dc0f50d1b 0x1c0451ec6650d0e 0x111a520c355147f 0x1ac1d14a43896a))))) (q (q (q (q (w 0x1cce39987ba948b 0x291e32c86570005 0x15a2524c3f90b55 0x15a62d685b307a2) (w 0x28da525c06b01e9 0x3f40984a4d80d6 0xcc1e78370949f 0x294e21089bc94a3)) (q (w 0x15642ab81fb0786 0x1ac1d04a558a86 0x29661b3885a94af 0x195252dc6c30f21) (w 0x15cc001878b0f5e 0x51c06884950a7a 0xa9c156894b0c4a 0x297e1b3886e94bb))) (q (q (w 0x5340d38a030581 0x280c15d8a549407 0x150c2ac814d034e 0xed41db89d68577) (w 0x13ec019801706e2 0xdd215dc2bb09f2 0x9cc14a49d78066 0x298617585d09407)) (q (w 0x1ba235bc6710d6d 0x6740fd46e98ce2 0x19c633886dc94c7 0xe7236ec9d303d5) (w 0x5e450149d38e26 0xa41e9837094cb 0x5cc4f984fb09fa 0x29a616589de94cf)))) (q (q (q (w 0xeba35ec6bd03d5 0xc3c0fd4a6b8e42 0xb9c4ac4a6d862a 0x234a4acc5490b92) (w 0x1792537c6430c92 0x27e250dc5fb1436 0x7240fd81ab0bfe 0x5342d98a190466)) (q (w 0x19a434480f494e3 0x1ac1d08a738e2e 0xd9c505819d10a2 0x234c46688b7100e) (w 0x11e40a6837706b2 0x180425b89e49417 0x15a4509842114eb 0x232440281ab0392))) (q (q (w 0x287450d823b056a 0x1440a68a0b0bce 0x11e41c485170a26 0x282e02a80f48ad3) (w 0x13ea2b4ca6f0ad1 0x7141e181fb0aca 0x18cc0d586010c06 0x287421e823b056a)) (q (w 0x5341ac85e50bce 0x23244698a6f00a2 0xe2428a85170a26 0x29e62aa84fa94ef) (w 0x1b5636a87b90d09 0x29c42aa8a5109f1 0x286c21c88cd14f2 0x29dc53785e50bce))))))) (q (q (q (q (q (q (w 0x144c02883590ad2 0x1c4a2b4c5150a2e 0x269c1444a1b8eda 0x29c638c839c94a3) (w 0xa5a53bc76d0d5d 0x85414b4a7b805e 0x1744176846694fb 0x156c0fd83c30bfe)) (q (w 0x7242d685430aba 0x17942f3843d0872 0x29fe0a683590c92 0x1892540c5e1088d) (w 0x1fd2541c4290b72 0x67453f4a8588f2 0x144c28b85150712 0x2a1e23c87f294ff))) (q (q (w 0x1a24544c7930e2d 0x2f605e827e9517 0x10a213fc07d0439 0x16ec4a549e393c6) (w 0x2a3636f87c31372 0x2a3e26287570ce6 0xd4a548c2cb1405 0x3f41784a938e02)) (q (w 0x1ac03387d2952b 0x2a6616588da952f 0x10a254dc56309f5 0x84430c4a9d86be) (w 0xf0c0fd85671426 0x17442a485fd0bfe 0x5341ac85e10562 0x2a7e32485e68acf)))) (q (q (q (w 0x145c28984470ace 0x159e0d383890a2a 0x10e4550c6490bc9 0x10f421f85669547) (w 0x159e2898aa31542 0x2a964f588f301e9 0x1744168828d0c29 0x16b42ad83c30bfa)) (q (w 0xe2428b83590bc2 0x5340d5823303ea 0x29fc2b38a9f00a2 0x189a146c5130a2a) (w 0x29fe4dc85678b76 0xab4553c8f301e5 0x2a82555c0cb1553 0x144c5518513051a))) (q (q (w 0x41405889d8851b 0x4dc00c80170846 0x87c11e823b14ba 0x9bc2dd861b029a) (w 0x60c15680cb1372 0x24dc3424105865e 0x3d452ec42913b3 0xeba556c0611547)) (q (w 0x195c32c872108ea 0x22d41b38aad0006 0x34408281ab14ce 0x12542e0826f10ca) (w 0x27ac156848b091e 0x1b7c3e18a8d1372 0x231c0c1814d0a06 0x21e419788331192))))) (q (q (q (q (w 0x194c32880028caf 0x213c53388b48ca3 0x3d4214806b06ce 0x194e2e0826710ca) (w 0x213c32cc06b037d 0x54c144886514ce 0xd7c1b388b509fa 0x20141678a008e43)) (q (w 0x3d40358479109e 0x2806028814d06b2 0x213c2458a8103c1 0x32c0a9841511c6) (w 0xa24214805500d6 0x28044328aa511ea 0x1b8c33287c90e42 0xcbc0c183591372))) (q (q (w 0x924179865310f2 0x1bf43978353069e 0x19cc34186ad0da6 0x144c02883590cae) (w 0x15a443c832f0a2a 0x179421f812e8ca7 0x4e407f8115012a 0xf0c2458479100a)) (q (w 0xfe41e88a8f0826 0x92417985ad0b66 0xd6437e8353069e 0x25619788c90982) (w 0x21944c681050355 0x1f0c54689eb0916 0x194c04a86730dbe 0x140c1ac8879065e)))) (q (q (q (w 0x144c0288183029a 0x23241c485150a2e 0xddc52b40958ad2 0x22d452a84f8820b) (w 0x1c5c082835f06ce 0xac407a86890cd2 0x416035814d06b2 0x295a158c14d0575)) (q (w 0xac445a836714e6 0x4142f5843f0872 0x6840d3884f00d6 0x1441bb8359012a) (w 0x186c1c485150a26 0x25623b828d0ad2 0x1cec339868301e5 0xa3606a8435020b))) (q (q (w 0x21e42f3832f14dd 0xb3c035884e8563 0x19b437382ad0562 0x21e406a84350e86) (w 0x105c289818306ee 0xaee05d85d08563 0xb2c2b4c4510bd5 0x144c32bc4c10ca7)) (q (w 0xac41464665812a 0x105c1bb866510f2 0x1b4a146c0951136 0x256c21a82b191d6) (w 0x1aca332c41701aa 0x19b634486698f26 0x122c4698a6f0c71 0x145c1bb843113c2)))))) (q (q (q (q (q (w 0x19cc3418a4a8d67 0xad442786b30e76 0xddc33288790342 0x240421a4665882e) (w 0x354359c8fd0ce7 0x198c52646df882e 0xd7c21486638e62 0x213c0ad88b509fa)) (q (w 0xddc36f88790342 0x54c20b85150a26 0x226c14688650cca 0x144c2608569012a) (w 0x28bc21a428d812a 0x1b8e06a82670ccb 0x18ea38bc0cb086d 0x19c414447218686))) (q (q (w 0x289e2a48a269403 0xa2252ac9d901dd 0xa32533c143028e 0x344079428d88ee) (w 0x2a361cd84c49503 0x1c04343c7a50d0d 0x19241464aa581de 0x2ab62fd8634851b)) (q (w 0x2782511c14d1445 0xc9c1564aaf882e 0x144c1468a0c9563 0xe3a04ac4c1012a) (w 0xcac52d428d86b2 0x188c313822f0ae6 0x3d436a828894b7 0x2ad603080f49567)))) (q (q (q (w 0xaaa55bc4c108a1 0x17041554ab984ce 0x1ac0794abb886a 0x2afe34180f4957b) (w 0x183a560c06511cd 0x56c0df4ac38602 0x2b1e028828c958b 0x1a3a564c07d0141)) (q (w 0x25ec143468f8f5a 0x239a4bdc0ef0d16 0x2a2c0794acb80d6 0x2b3612f80a09517) (w 0x2b12567c06b147d 0x124c4284ad180d6 0x28d45624ad39082 0x18ea51ac06b14ae))) (q (q (w 0x28ec3b14ac5867a 0x2b5e23c880495ab 0x16ca56cc7c50d59 0xbb42e84adb8c92) (w 0x110c51042ef85de 0x24943a7444386b2 0x127e24f8925875e 0x2b12172c2e5063d)) (q (w 0x8f4047431f8c06 0x2b1612983549443 0xabc4ffc9ff0869 0xc8e10a8322855f) (w 0xc9256ec0bb084d 0x252a190c32103de 0x287451243258be2 0x5340d5823b143b))))) (q (q (q (q (w 0x1b8a512c05106b2 0x284c51346e3882e 0x53456fc5490c02 0x2b8e258863295c3) (w 0x288c512819d15c2 0x2b9602885170a26 0x21b44478a3110b1 0x2b84319848b15ca)) (q (w 0x14451183770306 0x254512819d131a 0x18ca518c5130a2e 0x28c40a684bd15be) (w 0x1445118a25033a 0x2872512c5170a26 0x1441ac8a25056a 0x144c2f385170a26))) (q (q (w 0x113c371889c943b 0x28ca371c3770bca 0x6ac2f28233089e 0x5343718867131a) (w 0x144455887b06b2 0x145c04a8a1d0306 0xb2c2f346e38a26 0x28c61b38a34944b)) (q (w 0x2a8a519ca390e61 0x24840de4a3586be 0x28d427e81530516 0x9242aa88d30602) (w 0x214403585b30b56 0x105c1f48a31116e 0x1794227889d071e 0x6844288a2510ce)))) (q (q (q (w 0x60c50e88ab0dc6 0x144c028835906ee 0x6f604a85170a2a 0x6f404a864f1155) (w 0x14561e984fa871f 0x2a941aa46e389fa 0x6f4321838e9243 0xe3e3e2876a837b)) (q (w 0x287614485bf09e5 0x28c62d983d10b59 0x70251ac38908a1 0x2b742e84a3980d6) (w 0x15241e08547110e 0x10d42de85068783 0x2a9622785e89547 0x1f0a56ec0890145))) (q (q (w 0x1e943e447c3871e 0x2b8632785e695bf 0x139428e4ae58a52 0x7ea574c52515cf) (w 0x1c4c1d24aeb8b0a 0x2bbe4da876e95db 0x29ee1398a7b1521 0x2bc621084a10889)) (q (w 0x2bce07084230891 0x24ce1b389330851 0x18da57ac0e11111 0x254c3bb4af78962) (w 0x9d40c0829492a7 0x1ee43bc4af983de 0x254e4a9850695f7 0x2bf602780510585)))))))) (q (q (q (q (q (q (q (w 0x257a57fca1b0741 0x142a580c56d0ade 0x23b41d04b038b7a 0x2c1e272851a960b) (w 0xe4e1ac844f0725 0x268c160823b035d 0x1dfc2854b098b9e 0xabc3a185bf0ec2)) (q (w 0x1e943b742af886a 0x1dbe3b087728e87 0x1dea4c0c98109e1 0x21844834adf95be) (w 0x1e4c3be490790aa 0x1cc657d87308efb 0x105c57dca590851 0x2c3625584da9617))) (q (q (w 0x2c3e20284a709b5 0xb0a3bbcad90eed 0x1dc256cc1830196 0x14942f547718f26) (w 0x193c29485ec9623 0xa5c17183229627 0xddc28e43238532 0x69c15f4b158306)) (q (w 0x1e8e4da87a2962f 0x1e7a4dacb030869 0xd7c1ec4b1991d6 0x2c642194b1b8a96) (w 0x237a58ec4170baa 0x1340d54b1f923a 0x184a590c23b057a 0xe3c39d4b238aaa)))) (q (q (q (w 0xd9c21a84f5071f 0x25d239dc4e106fa 0x11c28e4975846a 0x2c9e2e28634964b) (w 0xa62594c5cd0529 0x197c0014b2b8b9a 0x2cb6254844a8cbf 0x2cbe27285230a39)) (q (w 0xb0a109c21309fd 0xdf41574b318352 0x4d259ac4171667 0x21c0514b378112) (w 0xcee1a0833a9673 0xafa59dc17d0531 0x17ec1a08635047e 0x236c11d82c2967b))) (q (q (w 0x253c3144b3f84e6 0x17fc59f81fa9683 0x2d1627085089687 0x111a53eca7d0531) (w 0x278c1d04b478952 0x2d2e17385d09693 0xafa382c7070e09 0x8f409a4b4d864e)) (q (w 0x236a5a7c33f058a 0x10440524b518676 0x2d56015811896a7 0xdf45abc4e10a15) (w 0x2d6e2f7861696b3 0x27da4e1c9c30865 0x2cf44ea49f7967e 0x1dbc3454b5d84e6))))) (q (q (q (q (w 0x3400280c68edf 0x2d8602682be96bf 0x1dea5b1c3970851 0x139428c477b8f4a) (w 0x2d962b585208f4b 0x289a5b3c5f10c49 0x2da631c86370afe 0x2dae45f83070ffd)) (q (w 0x15dc18f892b16d1 0x2db62e284fe9257 0xcf431b4b6f8c22 0x22d25b8ca2703f6) (w 0x1245104b7386ce 0x2c860a68b209443 0x181a0d6c14d0359 0x15142c546078a92))) (q (q (w 0xe461ac83908b17 0x109a273c35d09cd 0xd5c1b8442786b6 0xdce1ab837286e3) (w 0x6aa1bac35706e9 0x5340d841ab829a 0x6be0a681ae8363 0x5fa0c0c14b0301)) (q (w 0x15144d6417f8296 0x275e1ab89d6935b 0x25d205ec2ed0179 0x14ec2a942ed8296) (w 0x154629d85508aa7 0x65a0c9c1450325 0x5140ca4197828a 0x9c60a38270832b)))) (q (q (q (w 0x15d20b1c14302c5 0x14f42b945758a7a 0x138e29f84e28ae7 0x5a20b3c14302cd) (w 0x50c0b241698286 0x25d61658a7a82cb 0x2be2509c1f11425 0x14f458041f783ee)) (q (w 0x8de11b88e494f7 0xa32ec65d0005 0x196c00146558caa 0x196e33580208007) (w 0x82333c6670041 0x1ae40f540218cde 0x19be35d81ea8cd7 0x8c20f5c6bf03d5))) (q (q (w 0x1b3c13842318d8a 0x9c636882708d73 0xb8235dc6eb05c1 0x1bbc17046bf8dda) (w 0x1b1638e83ae85c3 0xeba367c71f075d 0x1c941d746d18e46 0xebe39383ae8dd7)) (q (w 0x138a376c76509c5 0x1d9c27146ef8ed2 0x1c763cb85c289c7 0x170a38fc79b0b85) (w 0x1ecc2fc45c38f32 0x17e63d885f88e47 0x1afa35dc7c50d75 0x1ee438e46bf8f72)))))) (q (q (q (q (q (w 0x199e3c986668e3b 0x1a2a118c7930461 0x1d8432d468b8ec2 0x1a5e38386968cb7) (w 0x1a8a010c7070041 0x1eb433546a38f5a 0x1b163d686c48cd7 0x1a6a33ac7af0ce9)) (q (w 0x1ebc3a4469b8f5e 0x19563d786548e0f 0x1b3a337c7af0cdd 0x1e7434e46cf8f5e) (w 0x1a9e3ce86a68d3b 0x1bb2385c79d0e15 0x1e3438646ed8f3a 0xe3c680028e1b))) (q (q (w 0x1b420f5c78d03d5 0x1d4c33c46d18f1a 0x1c3e3a9870e8cf3 0x1972392c7530e59) (w 0x1d4c375465d8ea6 0x1a8637d86a08dd7 0x1aaa349c6fb0d25 0x1bec33d46ab8df6)) (q (w 0x1b3637d86cc8cf7 0x5a37dc887002d 0xd6c00b43b98772 0xd5e1ab801686b7) (w 0x5a393c815002d 0xd6400b472d910a 0xd761ae801686b3 0x5a1d9c3b3002d)))) (q (q (q (w 0x20fc00b43bf877e 0x1d4e44080168e93 0x5a3b0c88b002d 0x21f400b4765911a) (w 0x1da643480168ecf 0x5a3c6c883002d 0x215400b479390fe 0x1e663ec80168f2f)) (q (w 0xf0a00bc7f7002d 0x205c1e14015802a 0x2e00583c28f37 0x1e6a008c0110785) (w 0x20b437d43c3905a 0x139e0a884e68df7 0x1c9a05ec14f0179 0x20ac39647278282))) (q (q (w 0xd760a8835c8e5b 0x138a377c1490ddd 0x52437644e38292 0x1d2640587488ddb) (w 0x1d823a9c8230ea5 0x20e43b24761906a 0x1d9e40d87668ecb 0x1e323b4c8130ed1)) (q (w 0x207c3c9478d904e 0x1e5e40787968f27 0x5a3ccc7d10f31 0x14cc4f940178fde) (w 0x1e762df82888f37 0xd523d6c15b1439 0x25bc14247af932a 0xc0440247b182b6))))) (q (q (q (q (w 0x9a436e47b385fe 0xa1c0ac87b984d6 0x1db43d847c58516 0x5444447b192ee) (w 0x1f46462800b0022 0xaa23ecc1a10a39 0xc723f7c7cd0dd2 0x18442da85ff04ba)) (q (w 0x1fde29885550c32 0x20562ab840b0b55 0x205e2eb8967050d 0x264c1a7482d84ce) (w 0xbfc3d7483f8bb2 0x21a61be885c90ab 0x10dc20f837f148d 0xd9c45b487d8866))) (q (q (w 0x9cc0b8829890ff 0xc0418387f29103 0x221620284d29107 0x146a443c90511c1) (w 0x22362bb888b8342 0x272a472c5f71295 0xbc14a496f897a 0x7de0fb82751327)) (q (w 0x265620d841913a1 0xa1a4f9c48b0899 0x28764bb8937134e 0x6360c3818d0db9) (w 0x60257cc5fb0c6d 0xa5414b802f0432 0x2c0630c86150b92 0x7de13a81f7052d)))) (q (q (q (w 0x267a5bac0cd148d 0x187438e499f891e 0x2a605480f68c3b 0xab25bbc5c90c2d) (w 0x62c5a24b798372 0xc33f80da96f7 0x2df613a8a948cff 0x2dfe07982a50381)) (q (w 0xa9c0ae826d0db9 0x10844f246dd837e 0x3025c0c5fd096a 0x9dc5c1c42301be) (w 0x2dfa13bc0c301f6 0x3ba5bfc6b70d1a 0x15c32f4b85819a 0x2e1407a8b8780be))) (q (q (w 0x9b406682a89713 0x6240c286c30cbe 0x70c0e0815d02ae 0x2e3613782a89717) (w 0x2e1c5c54b8f819a 0x19a43d34b87971e 0x2e4625e8af89717 0x70415184ed0e39)) (q (w 0xaa25c9c0f30386 0x12f431d4b958b82 0x2e662ff8614972f 0x1bd618681eb0de9) (w 0xeba5cdc48b0c4d 0x1adc5c34b9d970e 0xbcc3d74b878dd2 0x2e8603b80a4973f))))))) (q (q (q (q (q (q (w 0xe925d1c5bb054d 0x2e9e0358ba586ce 0x233400580110ec9 0x1ee03d80a49753) (w 0x57402f836d0ccd 0x2eae27988208ccf 0x3ca5bac0d116e9 0x24343414b7996f2)) (q (w 0x150430788c6975b 0x3944444baf8a76 0x3a457a4bb181be 0x88c112862495eb) (w 0x2ed61a18af89767 0x2ede36287830aa5 0x2ee629d82050792 0x8145dbc53b176d))) (q (q (w 0x2ef60a981be9777 0x88c1108ba31765 0x1ca636287289747 0x272a5dfc2050aa5) (w 0x1a041d74bc18c7e 0x2f0e3468a4a8d03 0x2be25e2c5dd0f56 0x8fc4ea4bc78c7e)) (q (w 0x142a5e4c14d0a8a 0x50c0df4bcb8b7e 0x2f3e0358bcd828a 0x2d125e8c03f0a15) (w 0x3d25e9c2250442 0x1dc43d34bd580be 0x13842ed84f317af 0xf8c1f3850697b3)))) (q (q (q (w 0x6ee0dd80f497b7 0x1eaa01ec03d17a1 0x176c0798bd18d1a 0xf261e48bbe97bb) (w 0x16ca5efc4bd11a5 0x13842784be18aee 0x2f961fd8a6a97c7 0x2f9e1e583cd09ed)) (q (w 0x2fa614d85c90c29 0x1e225f5c3cd1775 0x2fb629d8bbf0d86 0x2fbe2a0853d0c45) (w 0x2fc619585f70c4d 0x17725f9c3cd09e1 0x138401e4bd197a2 0x2fde179834e97eb))) (q (q (w 0x125426283e10c45 0x153c100860e97f3 0x2ff6195834e97f7 0xd5a5ffc4bd10f5) (w 0x10041d24c018066 0x153c4ee8bfa9807 0x2a0602b8a8093bb 0x2c00a80110ea5)) (q (w 0x30162bb863a97f7 0x301e0ae805f0385 0x302634486690381 0x302e07a866d0385) (w 0x147a606c7190f51 0x16dc5fc4c0f8aee 0x304e19386269823 0xb1a600c14b1801))))) (q (q (q (q (w 0x28ec3d54c1581ce 0x189a60cc5dd182f 0x14fc2784c1b892a 0x17dc3124c1d8a76) (w 0x30862be89ca983f 0x176c611c77d0f4d 0xc5c2ae8944984b 0x7de0fb81fa984f)) (q (w 0x30a604584090141 0x10242bc838907ed 0x249a615c4bb0116 0x1e1c2a84c2d8c7e) (w 0x1e442b94c2f8dd6 0x1f42ae821c9863 0x30d600587529867 0x2c8631d8b210899))) (q (q (w 0x2ff261bc57f13a9 0x93c3604bfd85f2 0xcc41a94c398496 0x15ec0d3851a9877) (w 0x2c0088766987b 0xe9261fc897002a 0x189a4e3c4c5138e 0xcda620c6fd121a)) (q (w 0x26ec0e043378df2 0x29cc1d246f986a6 0x61419686f89887 0x3cc06680f6988b) (w 0x1bf438086bb0d0e 0x17cc194826d069e 0x30e45c340f785f2 0xe94349871b01ee)))) (q (q (q (w 0x125426186eb075e 0x11ac23d847f065e 0x28ec3e640f780d6 0x18ea624c94b188f) (w 0x1c141a74c4b8b8a 0x313e49b8428989b 0x314651d871b174d 0x314e03588b30986)) (q (w 0x314a62aca3f069d 0x30dc4934c57978a 0x18fc613833b155a 0x233c61bc8c51062) (w 0x3106620834e98b3 0x189a56acad50989 0xcac2fb8a3b0f9a 0xd9c4e383fb12be))) (q (q (w 0x92c127847508d2 0x1ac45988c3105e 0x13da62dcc5911a2 0xcac1868157041a) (w 0x28f4380835306aa 0x11a41b386c50de2 0x13141e383fb08f2 0x316c51d87630eea)) (q (w 0x1ac45988c30502 0x257a378cc5911a2 0x315c3784a3d97e2 0x1bc65e2847710ee) (w 0x18420fbc9d503ed 0x12e43e88c578ab6 0x7dc2bf89cb0966 0x20c42fd863f184e)))))) (q (q (q (q (q (w 0xd3a0fbc8cf118a 0x2e2262cc6870e02 0x28f41d787cd0d1a 0x11a45c4c24f0496) (w 0x7dc46888c3105e 0x1ac45ce4c5b8366 0x1c044cf8b9d91e2 0x28ec1a987cd0dfa)) (q (w 0x2b541e383fb18b6 0x1ac45988c3105e 0x7dc4688c53065e 0x1bc40d9829f05aa) (w 0x7de5e284771132 0xd4a378c90d0c51 0x17fc30b4b419682 0x316e3bb81c098a7))) (q (q (w 0x31763448a890749 0x6fa62fc36b0741 0x13840c584f514ee 0x318e0c581be98c3) (w 0x13845bd83e50a15 0x47c04f4c658316 0xddc225411f814a 0x8fc0fd4c678196)) (q (w 0x17142ff851d0a32 0x31a630c86150aba 0x184a635c9790fa1 0x90c5b84c6d8bfe) (w 0x309e6138af91396 0x3d2637c8f3171d 0x25d40c04c718ede 0x147a639c2cb1406)))) (q (q (q (w 0x28fc1a94c758af6 0x54c1798a90947f 0x19a438081bf069e 0xc9c07a86890d0e) (w 0xb2c16181831532 0x19b40df4c7784e6 0x184a63dc0f518f3 0x31f60fd89d50aba)) (q (w 0x113263bc0e718ed 0xd7c1d04c7f8846 0x320e23b88789903 0x32164098875184e) (w 0x1dd42a5815709ed 0x11a451d861912be 0x32163218c84990f 0x28f2644c6491905))) (q (q (w 0x321c51d81e50f9a 0x87c62884c307f6 0x18642ff855d03f6 0xc64234847512e2) (w 0x28ee644847710f2 0x11e43fa8c8510f6 0x21d4409887314be 0x1ac63b886f1022)) (q (w 0x446004c5183ee 0xdce0058372990b 0x11e43fa8a3b17fd 0x21d4409887314be) (w 0x314463b886f1022 0x146a51dc06b03ee 0x190c2bb86330b8a 0x171428c4c518a52))))) (q (q (q (q (w 0x15dc04a8c778c66 0x321e321852918a2 0x292a644c6e90f01 0x323635a8c8b8d16) (w 0x29b4647c34516d1 0x28a41a74c91862a 0x125424786ea9453 0x2e1c0dd81be9927)) (q (w 0x31120ddc68d0d6e 0x123c5354c458496 0x30e45c94c95892a 0x1704136868d0d6e) (w 0x267c4e787cd0f8e 0x2a3c1fd8a6b0bea 0xd8c5ba865d192a 0x2aa406880cd06d6))) (q (q (w 0x1f343124b93865e 0xebc3c781bb0ae6 0x325e24784951926 0x310e5c983fd1885) (w 0x1c6c1d08c61070d 0x1c2c5ba81bb02ba 0x123c6218c95075e 0xcbc55480d1092a)) (q (w 0x55c36e41bb9726 0x1ba435b876d09ea 0x273c3e687c70b7e 0x8044af46dd8c4e) (w 0x17dc2fa895512ae 0xfec1fe86dd0b76 0x3445c981bb151e 0x31141978aa9019a)))) (q (q (q (w 0x291c63780f28377 0xfec4e449cf96ea 0x267c3148a6b07ca 0xd8c4e78c95188e) (w 0x30e24cfc32f06d6 0x1c445c3890d183e 0x15cc1c38a570e36 0x32541d7878f0e16)) (q (w 0x123c24a832f1926 0x17dc37a8954891f 0x1a345ba80f2951f 0x5740ab87810d7a) (w 0x22fc2b58c61168a 0x2e1e6438af90c72 0x20e4294838918d1 0x106c52e4c43919a))) (q (q (w 0x1af45ba8a4701e6 0x2304630815d02ae 0x2e044bc8ba91886 0x234c403831904ee) (w 0x11e423b8a6f170e 0xca4197832706ce 0x11a43754b87865a 0x2e9c61c83fb07fa)) (q (w 0x1a243348a890382 0x31bc5408b8698df 0xd245d74b878652 0x190c57c8b7f0f7a) (w 0x307446587750ee2 0x20923dec32f064e 0x50c41b8c61190e 0xd9c19787bd170e))))))))) (q (q (q (q (q (q (q (q (w 0x22ec4138c2696ff 0xf245d34b87917e 0x1b943b68a8909e2 0x1af413682a70dc2) (w 0x31840ae89cf0f0a 0x2aa4068836709c2 0x2e1e6438b868793 0x9dc62189791751)) (q (w 0x201c4608b810632 0x29bc5c38c4391a6 0x1be412784770792 0x1ab264cc479188a) (w 0x704136822d845a 0x273c0ab83c90d7a 0x3441b38c6102ba 0x26ec1a543c99552))) (q (q (w 0x79c125830d0382 0x55c4e786f30792 0x3441b38c6102ba 0x11d464b43c99552) (w 0x34406683670dba 0x16ec54746dd9552 0x1be41e4824f0dba 0xa0464c8477188a)) (q (w 0x307236ecb7f08f2 0x1b761b386dd18e2 0x5245e68a7709e9 0x55c0e146f38286) (w 0x1c24387866f1872 0x2e9c1d083fb070e 0x3cc34486691512 0xd9c3798329054a)))) (q (q (q (w 0x1c3e0c481850316 0x2e224e7c643170d 0x11d424789c707f6 0x2e7253bc3670de6) (w 0x271c37e870107f6 0x11d453b848f06a6 0x123e1b386f308d2 0x29de46680151751)) (q (w 0x273c2478a6f1885 0x6140c5847908ee 0x1bcc36e870f0312 0x189446549cf86ce) (w 0x22e43b58c51121a 0x150429e8c1d0f7a 0x1b740c1818b139e 0x3ca36ec3670de6))) (q (q (w 0x11dc45a47bd98f2 0x22dc3218af9139f 0x6fa547c327065e 0x1af40b4826d045a) (w 0x22bc3288b750d32 0x8b606880cd1042 0x19246138b89116d 0xe9445a83fb0986)) (q (w 0x2a24234847708ea 0x8b41b48bd50d12 0x2a3c55486f9049e 0x22c44118281188a) (w 0x30d2116c821115e 0x9dc1c488b10022 0x25c44bc8c690bfa 0x11dc45a86490632))))) (q (q (q (q (w 0x22c441184790ffa 0x2a3e45681f70a52 0x7dc36e822d0316 0x29fa116ca3b00d6) (w 0x2afc47886dd921a 0x2afe25e88b694ff 0x30725bfc7cd0c51 0x3d43428c6f0eda)) (q (w 0xeba5c3c3670de6 0x199c3444b8988d2 0x19ec07a865f00ea 0x2aa406680d11712) (w 0x2e1c0f281e90652 0x199e1b386f308f2 0x199a379c4bd1195 0x271c20083fb07fa))) (q (q (w 0x13da333c48b06ce 0xd4c0da846917d6 0x1a14343876d0e02 0x271c1fd847701ea) (w 0x122c37983670e1e 0x29fa333cabf0cce 0x2fba379c48b065e 0xd9c2478c1d0f86)) (q (w 0x6140c5848b065e 0x1bcc0c58a8f0312 0xc644bc46678cce 0x199c11646f38c92) (w 0x142a116c06b1476 0x199e270818b18b6 0x24d2076c68b01d9 0x18f44a2470f81ce)))) (q (q (q (w 0x28ee139870e928b 0x704336c66d01e5 0x123c0c583c894ff 0xf26197847908ee) (w 0xf2406881891551 0x123e1f7863a8793 0x23324e3c401138d 0xa52547c5490c66)) (q (w 0x2a3a55fc14f0296 0xddc2264a8f8a8a 0x14725c4c0cb170f 0xaa25cec44d0b96) (w 0xd525d4c6fd11e2 0x8fc0d547b78f6e 0x2a4a5f5c51d0a32 0x151c2734a938d0e))) (q (q (w 0x1be60c586f889cf 0xa7c22089b11611 0x264e4c982968883 0x1fd261ac90d0c49) (w 0xd6a621c47912e2 0x17c43114c518846 0x31be0358ad498b7 0x2ada63cc57d143d)) (q (w 0x190c2f24c97845a 0x325e0fb8c971933 0xb2c64dc4510bd1 0x96404480a0993b) (w 0x15fc1a28634993f 0x8b423b889a9943 0x25142c686349947 0x328463e89d5067a)))))) (q (q (q (q (q (w 0x206c44b8ca30bf6 0x7dc1168c970c86 0x2c5e19f8b16992f 0x195e116865703ed) (w 0x17c403580f71891 0x2e4c0c4899e81ef 0x206432b886b01ee 0x2274448806b112a)) (q (w 0xf2207bc22d192e 0x28944358c45065e 0xa0407b889b0c92 0x1ac44a881903ee) (w 0x8b464b889d1122 0x226c3248c9a81ef 0x130443582cb08ee 0x6ea1e4c22d03ee))) (q (q (w 0x14a444983c90316 0x225440c81f701ee 0x325c44e889100d6 0x21c04d40f7845a) (w 0x7de0338c028377 0x8b61ce83e30989 0xf2642282c910dd 0x1eba116c3fb0459)) (q (w 0x2f4c1a94657860a 0xd8c2a684f0933f 0xe7402c83869727 0x300e5ed84c497a7) (w 0xa9a5e9cbd30749 0xaaa622c32d031e 0x19745ba8c498322 0x141a64bc6c10d7a)))) (q (q (q (w 0x300c64dc3e107ba 0x32863c585749807 0x28259cc06d1671 0x16ba011c0a30046) (w 0xd52651c52b0aee 0x66415f425184a2 0x329e03380f4994b 0x58a654c4b30889)) (q (w 0x14ac4464cab8416 0x32b63d085d8911b 0x146a657c56b0a11 0x186c28c81bd837a) (w 0x14441f783909963 0x110e02784428a23 0xd3a659c4010989 0x12143f84cb5865e))) (q (q (w 0x4bc120808e996f 0x192c2f442418262 0x32ee32285e89973 0x10c265ec64d0c21) (w 0x15543084cbf8916 0x330e1b383a09983 0x2c92662c54b0a01 0x2c3a44b25808a)) (q (w 0x33261be89c8998f 0x13c25b2cb650c51 0x268c2244ccb8a96 0x111c1f68390999b) (w 0x292667c4230892 0x23ec15f4cd180fa 0x2c0e58188d499a7 0x33562ac817909f5))))) (q (q (q (q (w 0x179a66bc8eb11c1 0x25428d4cd98a52 0x139427d4cdb8a32 0x337e29785e699bb) (w 0x139427c4ce18c86 0x2d8454c4ce38a4a 0x192466f4b6184e6 0x339e4ce8b5899cb)) (q (w 0x33a62a583f90b61 0x336a675c04d035d 0x179a676c52509ca 0x82c5db4cef8a4a) (w 0x33c069865e99e3 0x21f653583af10fa 0x58e0b1869d14d5 0x260a679c92d0a15))) (q (q (w 0x1ed267ac4e106ce 0x26745514cf7986a 0x8cc0d74aa391d6 0x33ee56f862499f3) (w 0x29924c0c9810851 0x31459d4a65862a 0x33fe4fa842899fb 0x17c4680c91d0c49)) (q (w 0x5140a382a69a07 0x341e06a84349a0b 0x175258ccb190bb1 0x23c43cf4bd797ae) (w 0x342e1548d098bb2 0x2412686c4e50ba1 0xa1a687c493065e 0x15fc31c4d1192fa)))) (q (q (q (w 0x18e412281349a27 0x345e09e84d49a2b 0x193468cc41109b1 0x2c6658c84349a37) (w 0xe8268ec5770c65 0x18e268fc5d9181a 0x348e2be8d21895a 0x18e2692c21902fd)) (q (w 0x141a693c57d097e 0xd1457b4d29984a 0x25c2695c64b0bf6 0x19c43ba4d2d8c96) (w 0x34c648080ee9a5f 0x34ce22383ed0891 0xa1a69acd310869 0x250269bc7950da6))) (q (q (w 0x18f457c4941889e 0x1b643b884f49a73 0x34ee5d4834e8db3 0x9745184d3d8602) (w 0x350612983529a7f 0x350e4fe87cb0649 0x295a6a2ca890741 0x17926a3c77f0e32)) (q (w 0xcbc3124d498a52 0x353629285e49a97 0x28e26a7c70506a5 0x1ac61a987010d62) (w 0x136a6a8c6450bc9 0x13c22344db827a 0x193c2f24d53888a 0xdc427e4d55889e))))))) (q (q (q (q (q (q (w 0x35664768d069aaf 0xaa26adc13b09ad 0x357e1338d5d865e 0xaaa6b0c28f09f5) (w 0x1e043748d6381aa 0x359e03380f29acb 0x35a63c086e91371 0x342a4b6c18b12d9)) (q (w 0x24744a54d0b8b76 0x8de11b80a29ad7 0x1c726b6c5c71aa5 0x8e42d54d6f84ce) (w 0x35ae2f88d6a9ae3 0x13f2636c55518d9 0x12844d24d7389ca 0x344668884289aeb))) (q (q (w 0x24426bbc32f0699 0xc2c1434d7984ce 0x35ee38e86e08617 0x357a6bec13b09a9) (w 0x12c426d4d7f81aa 0x360e2108d529b03 0xa126c2c52d0bd5 0x1ba45bf4d878602)) (q (w 0x3626494862896ff 0x362e207807f0149 0x25726c6c9d901e1 0xc645914d8f8632) (w 0xbcc41f4d918bf6 0x309e31f8c269b27 0x14da6cac5810b59 0x15f42d94d978366)))) (q (q (q (w 0x366e1c884449b33 0x111a521c4211485 0x349427c4d9d8842 0xd0c1634d2589fa) (w 0xb1a6d0c5cf1b3f 0x19344ae4da392e6 0x155431f86109b4b 0x18f42f44da78bf6)) (q (w 0x36ae32185e69b53 0xb0a6d6c0510721 0x122c26a4daf8342 0x36ce2948a9e9b63) (w 0x18ca6dac56b1559 0x12b46104db78952 0x36e610b817e9843 0xa5a6ddc7250d51))) (q (q (w 0x5cc4ef4dbd8592 0xc041a74dbf8592 0xec42028c789b83 0x24241554c798c8e) (w 0x2df619e8b7c9b87 0x9640fd8a2714da 0xe346284dc584be 0x2532628c44b088e)) (q (w 0x4424a6c38d010e 0x9d414a4dc780fe 0x95c2d64dc982e6 0x372e30c83130af6) (w 0x37360ce825703bd 0xe8258cc4171631 0x373e5ac837d036e 0x37461e68459075d))))) (q (q (q (q (w 0x8546e9c03302fd 0x171427d8dd589f2 0x19242aa895d0c22 0x142c11581929baf) (w 0x13943ec4dd98a0e 0x7ec1898c529bb7 0x35d62108d749bbb 0x2ab26efc64115ed)) (q (w 0x24241544de18676 0x378e47588f101aa 0x184410d82e303f5 0x940eb4de58c2a) (w 0x1ee414341d7805e 0x32a62108ca88f73 0x1bc0b6825b03b5 0x376e2938dda9bcf))) (q (q (w 0x37a61978493135d 0x20846f5c36709e9 0x50c0a38d869bdb 0x2f465e880ee9b0f) (w 0x20746f7c64f1549 0x1cee20b873a9be3 0x31ea6f9cd3111c1 0x51429a880900d6)) (q (w 0x19a45e64c7b8286 0x37de07a86891beb 0x34c42194df980d6 0xb2c63d8a9e9bf7) (w 0x37f623b883298f7 0x38c3934dff98f6 0x38c06287269c03 0x31640774e03815e)))) (q (q (q (w 0x381610881d698b3 0x20cc70184850fd9 0x19b45e64e0398f6 0x14d4404866d80d6) (w 0x1ef603587bc979b 0x282a336c0cb0cd9 0xbb438081df0d0e 0xafc19382e3069e)) (q (w 0xbcc16582731052 0x256427382ba85db 0x1340cc81a10e4e 0x20246df817105da) (w 0xa5c5e681410cda 0xb2c0658e0314d2 0x121441942bb84e6 0x20a4176ca6d0fda))) (q (q (w 0xaec63d8141167e 0x37e4404466d8596 0x28fa0e3c1c70fdb 0x207251fc06504a6) (w 0x71c2f3864f1bfe 0x9cc33682950586 0x142a0e3c2bb0596 0xaee0a4814506fa)) (q (w 0x1adc5e785311011 0x1e843b68ded0f56 0x20bc0a481430baa 0x258607489608cdb) (w 0x2f3a336c1c70cd9 0x2f362eb87ab0d6e 0x265a63dc0e70585 0x2f344174ded864e)))))) (q (q (q (q (q (w 0x308c2844bcd838e 0x139c5304c238bae 0x5040b5817303f6 0x15460c4df99052) (w 0xa5410881e11bff 0x2d46fc833903f6 0x2cfc33688290282 0x9cc16181a111b6)) (q (w 0x37e60e3882f0592 0xce40fd82111325 0x1c9c0b8802503c2 0x2cfc46d819f1bf2) (w 0x9cc41481410586 0x772336c2c90cda 0x2f42393c171004a 0x20bc3368df98196))) (q (q (w 0xcfc16241c7838e 0x5044ea82ec8cdb 0x37470042ed9052 0xbb40cc833f058a) (w 0x9cc14b829902e2 0x2c1a0e3c1c70592 0xaec41242ed834e 0x71c5e68808960f)) (q (w 0x2f3603280f4838f 0x20dc700cd091371 0xc9c2548af89c07 0x5144dc8d05106e) (w 0x380c4174e07828e 0x51c0a2864b0c82 0x2062701c1c71022 0x51470382ab01aa)))) (q (q (q (w 0x20447018d09028e 0x5f41b84e07838e 0xb3c6fb88089c13 0x381c4178e030bce) (w 0x179c167880900d6 0x37de703882f1c06 0x25142a585631755 0x12c469589d516e2)) (q (w 0x5040a389b9106e 0x20bc70181491052 0x23c4357876d1c0e 0x51403581bf0d5a) (w 0x2eae0e388110286 0x1dfc4fe84171a0d 0x209440c8b5906fa 0x14cc2968aa51042))) (q (q (w 0x37dc5d58809059e 0x5147018e07105e 0x179a5d5c1c71022 0x36d26fbc2cf0a6a) (w 0x34142848837064e 0x1ab4478899d1372 0x514412806b037e 0x20240a48143028e)) (q (w 0x36d60e388111bee 0x37d60358df50dc9 0x2dc4701c1791535 0x26e441b84bd0b0a) (w 0x3dc2728ced1bea 0x5040a381451032 0x20746fb88091052 0x36d40e388111756))))) (q (q (q (q (w 0x1b9c3458abc8283 0x5140a080d50556 0x20240e38811028e 0x19a432c41419bee) (w 0x51406a82ab0dca 0x37dc4048143028e 0x3da414c1c71022 0x20245d5881d0a5e)) (q (w 0x50641481411bee 0x2e4216ac1b305a9 0x2ab2414cd05064e 0x5144dc4b918aee) (w 0x20a440c4bab828e 0x26e4155883701aa 0x20446848147028a 0x5060a0882f038e))) (q (q (w 0x502414c06d1299 0x1924417494d8c7e 0x504478879f0bba 0x20440a381451372) (w 0x5064a68837038e 0x2cb24a6c5291aa9 0x142c065883706ee 0x23c44ce82ab1372)) (q (w 0x36d60a48147028a 0x20946da86ad0cb1 0x50c0a2844f129a 0xb3c40481c71022) (w 0x5060a08dfc9b6b 0x36d66da8e07903a 0x382e19789cd0c49 0x1132706c3d306e1)))) (q (q (q (w 0x111a707c63b0b8e 0x113c65d4e118b8e 0x36d40a08df09977 0x51c0a28d628283) (w 0x20640e388111b6b 0x14a45834df18282 0x384e32285e6960f 0x1b943be8b0715c1)) (q (w 0x2c1e0a088191be2 0x202406a8df50555 0x51c0a28b07059e 0x50440c81c71022) (w 0x20946b282ba960f 0x20440a381450a52 0x35960a08819038e 0x37c62f884930c45))) (q (q (w 0x20dc40486431319 0x1f340798de900d6 0x1b9c374868b13fa 0x20746b280d51b6a) (w 0x20440a08819160e 0x15443074141838e 0x20bc6848db4960f 0x34260e388110282)) (q (w 0x15ac2bb85091049 0x5240a286470c72 0x171c5c3850e9acb 0x12f46b24b878ad6) (w 0xc9c7038d091032 0x1ba45d588371a0a 0x1e7c4ce81c71022 0x2e1c31b41c78f56)))))))) (q (q (q (q (q (q (q (w 0x5260a481450c72 0x50441781c70bb1 0x71e2ab83708283 0x11325c3c19d18e9) (w 0x26fc2ba4bab8196 0x31d61f7828c8aeb 0x25dc6c34d058a36 0x2f3a684c141101a)) (q (w 0x20246848d658d5e 0x1e842ec882f059a 0x358c4084d879a12 0x1b840a381451b0e) (w 0x34246564d639a12 0x6841938cd2995b 0x2044404834f0ad6 0xc046da8d651be2))) (q (q (w 0x179c40e8643106e 0xaec412852915ca 0x1b8437f8141101a 0x358c68487c70ef2) (w 0x32c215dccad105e 0xb342f54cad8aee 0x256c4978db499a7 0x24be0a0880d0286)) (q (w 0x504406896914cd 0xb343f6482f905e 0x19242f3892f1022 0x14bc15dc2bb1066) (w 0x2f3c3bb8b588fdb 0x1fb44108529104a 0x1e023bbc2bb028a 0x20844128b591402)))) (q (q (q (w 0x51c0a285330a5a 0xaec0a0880d0286 0x50c3bb88088287 0x51e1f584dc8287) (w 0x27820a1c143105d 0xaee5fc83dd0b72 0x32b21f5c64319b1 0x19246fe47778a52)) (q (w 0x206429a8d55103a 0xc9c0a447ed8286 0x12f4643882513d6 0x281c07788370196) (w 0x1b6c478899d0d16 0xb3453388110da6 0x355440e87ed0bce 0x50440681450a6a))) (q (q (w 0x1b6a0a1c1431032 0x299c0a188091916 0xdc20a0c141101a 0x157430c41438066) (w 0x156c20585b4828b 0x5060a0882e8293 0x2e423f6c2cb16c1 0xb2444048098c7e)) (q (w 0x204631f8d90901b 0x373240cc0e51051 0x4fc6e3481d8a56 0x209629d8dd09043) (w 0x333a414c52b170d 0xef463c482f801a 0x20de0ff89dc9067 0x249a440c52b1b95))))) (q (q (q (q (w 0x14bc6eb492f8c7a 0x27761ea811492d3 0x11a4503c475075d 0x27b627089ec94cf) (w 0x1e825b0c0151909 0x28025c3c5db143a 0xe5c27a4b9184ce 0x142c0df8b910eea)) (q (w 0x1e525c8c4e10316 0x5841444bcf8dde 0x321632089ca98f3 0x179a645c6471a31) (w 0x25f41454cad859a 0x333e2fe897092fb 0x1742684c535153d 0x1cc45ac4d6389ce))) (q (q (w 0x35966e784f48e63 0x17a26c3c3d30c31 0x23ac6e14d918596 0x24046834db591e2) (w 0x354035837d01e2 0x107c06784349b87 0x33a26e5c37d1b8f 0x70c1d184f30492)) (q (w 0x33a63348a890ee2 0xa226e6c5351959 0x114c26b46d98db2 0xb6c16e82a69b9f) (w 0x27a64f4850885bb 0x141a6e8c2250446 0x37a62708dd786fa 0x2fea6fac0d501e1)))) (q (q (q (w 0x17ec2e84bfb9162 0x157418b86189bfb 0x86c6f28b689c0f 0x2fec25189cb0afe) (w 0x30844a886110ab6 0x38562fd88231162 0x10ca70bc0390325 0xe0c4e84e19819e)) (q (w 0x5044708431019e 0x1b3c3a7849c93a3 0x10d270ec8cb1c37 0x10842264e1f86fa) (w 0x18b631685d09c43 0x388e3e7847f0fd1 0x2baa712c5850c75 0x154a575c5210a8a))) (q (q (w 0x16f427a84f10416 0x51e0a384d69c4f 0x1132714c63d1395 0x102c26c4e2b8952) (w 0x1eb63b687ac9c5b 0xd326dec2731b79 0x2ea619782671752 0x38be02680510895)) (q (w 0x38c62fa84970c45 0x257a685cd0b0c49 0x38ce0a084970932 0x29c62ec8a710f51) (w 0x2ed271ac269050d 0xf1c2624e378c82 0x296e0a08a5a9c73 0x1f1253dc14114f5)))))) (q (q (q (q (q (w 0x5040c647c58282 0x19460a08650831b 0x1952001c1410005 0x5044ca46558282) (w 0x197e0a0865e932b 0x1972523c141148d 0x504360465d8282 0x1b0e0a086c28d83)) (q (w 0x19aa35ec1410d79 0x504337466b8282 0x7ae0a081ea8cdf 0x28f233fc1410cfd) (w 0x5044af4a3d8282 0x30e60a08c3892bf 0x2fb237ac1410de9 0x5045ba4bed8282))) (q (q (w 0x325e0a08c9696eb 0x1ee243ec14110f9 0xfec4af41418282 0x38ee2998cd28f73) (w 0x65271ec6491b99 0x1b0271fc65d0d52 0x149c28d4e418cba 0x16ba721c4e50342)) (q (w 0x31343e64e458b16 0x391e6e68878989b 0x392635e86a70325 0x37ca65cc44f1971) (w 0x443c94e4b81aa 0x393645280150016 0x30e2727c65f075d 0x39461a783550652)))) (q (q (q (w 0x394e1fd83790739 0x395621180e1088d 0x45e08b811d0231 0x4760ef802703b1) (w 0x298a72bc5c90c21 0x2bfc2784a63829a 0x39660bd850095ff 0x280a0f5c1eb066d)) (q (w 0xe3428e43378592 0x12345354e5b8346 0x8942b94e5d8922 0x39861b08e4e9cbf) (w 0x398e13380d50551 0x39962a185490c25 0xedc27c814309f5 0x146a733c5470a86))) (q (q (w 0x11c1464e698306 0x39b6291851a9cd7 0x39be28d80510a31 0x1482738c5470a8a) (w 0x151c2a281a915fa 0x176c5c581c09ce7 0x399673288c89717 0x375a73ac18b13d5)) (q (w 0x62c0e04e778b7e 0xafc67582c09cf3 0x1060208a4699d7 0x147a73dc45912bd) (w 0x3546da4e7d86ee 0x151c2a285189b6b 0x2e2e0358b8a9cff 0x146c0c181a11096))))) (q (q (q (q (w 0x1c5a740c5470a8a 0xdc238bc2c706ee 0x15243084e838062 0x374c27c4e858a86) (w 0x150c0f88dd389f6 0x185c4644e878a8e 0x193c20885aa9d13 0x151466d8e8b914a)) (q (w 0x1742746c5470a86 0x3a3e2a38549082a 0x3a3446282491d01 0x39c40d581f104c6) (w 0x15142a3851b03ea 0x3a3606a8b189d03 0x3a4643a832f132d 0x3a4e027804b13dd))) (q (q (w 0x295a5c5c1831715 0x17743d4871906ce 0x148c458884b06ee 0x3a567408529118a) (w 0x151474a8b8b0a41 0x231442582490a8e 0x39925c5ce810a52 0x2e2a732c2f30602)) (q (w 0x252427d4e818a56 0x150c0fc81f51162 0x151444541f98a8e 0x2334748888b8a8e) (w 0x15147408cdb118a 0x2e2c45282490a8e 0x1e7c37486dc9293 0x3a462ec86dd8f56)))) (q (q (q (w 0x23144a48ded0c75 0x15244528e8119b6 0x252612485470a8a 0x341a74ac2650529) (w 0x1ba406a8e97972a 0x3a663cf88eb0f56 0x3a6e17983011d11 0x18ec4664e9d869a)) (q (w 0x15142a48327065e 0x3a7c12489969d3f 0x3a86227828c9d3f 0x39c428c81c90bd6) (w 0x3a7c462852d0a36 0x2e2c2a383bd0a8a 0x268c22349499292 0x252407388749ce3))) (q (q (w 0x1e8474d8a1c9d3f 0x9cc43085d506ce 0x150c2a48e9f1b5e 0x151472188b103aa) (w 0x21d4445852d118a 0x3a7274dcb8b1292 0x1eac19388610e0a 0x39cc2ea82c504e6)) (q (w 0x231474d828d009e 0x222c290852d03aa 0x15244a488750342 0x151c2a183bd0a8a) (w 0x3992290cb8b0492 0x189c466834d0c62 0xb14139832710c2 0x122c5c582491b5e))))))) (q (q (q (q (q (q (w 0x35443a49498a42 0x10c421b85b91292 0x1e7c38288eb121a 0x75446285d50f56) (w 0xddc2458b8b0a5a 0x225c02885210886 0x1514028851b071a 0x12f429049498a8e)) (q (w 0x23341978e909ce7 0x60c290848b1ce6 0x39ce2a285470a36 0x72473985eb1189) (w 0x151c2a28e810a36 0x39ce290843d1716 0x7544628ded0589 0x21d40d0888b0a5a))) (q (q (w 0x110c4a4828d1ce6 0x14845c58249077a 0x1514740851e8a43 0x25240e585189293) (w 0x14845c585470a8a 0x252612489e68a43 0x29c25c5c7ab0e0a 0x13845db837b1936)) (q (w 0x10641e685211176 0x1db449b84f10852 0x17643cf899d0f42 0xbf429088bb09c2) (w 0x399c45883670602 0xcbc5cb88cc94e3 0x1524254863a972f 0x29c41aa4e738a8a)))) (q (q (q (w 0x17643d587050492 0x1bee0b886fa94e3 0x17543d58705136d 0x3a0621782ac936f) (w 0x3a3c74dc0cb1c3d 0x22ec16482730586 0x23f274ec8970a42 0x3a7e2ea87ab0d1a)) (q (w 0x1e7c4758e9d10ea 0x29c443088970baa 0x15241938b969d3b 0x8342794b978a8a) (w 0x2e5c4cb44f3840e 0x772751c249172f 0xb2413989610df6 0xb2413982c301c2))) (q (q (w 0x29c44308ea310ea 0x9cc63d46fb9d3a 0x25845cb887492c3 0x218474e86fb03a6) (w 0x36da0e9c24914e2 0x23d237dc5450a92 0x12f444b896181aa 0x2634193887510c2)) (q (w 0x38a431e8aad195a 0x11dc4644a718a8a 0x74c4628a71172f 0x31ee3228ae294e3) (w 0x15142a48a71114a 0x31ea538c1d3118a 0xb0a63dc5450a92 0x32b21e0c2730782))))) (q (q (q (q (w 0x36de0e988c50c9e 0xd9c1ce864f1491 0x2a24731886103f2 0x341c3a287410dd2) (w 0xdf46db8875065e 0x15142278897082e 0x23340e988c50a86 0x7e629088bb14e2)) (q (w 0x36de0fb82610fc9 0xd4c380871506ce 0x22c274ec32f0492 0x229474e8ea39cce) (w 0x1c0438a8db69d3b 0x3a9607382c49b6f 0xd9c6db8353064e 0x9242288e671162))) (q (q (w 0x233474e8875059a 0x22940e988c514e2 0xbf436141f983f2 0x193c4524db785ea) (w 0x3a9e74288c89d3b 0x23c44bb8c79192d 0xbd417e80cd031e 0x23d44ab86fd0dfe)) (q (w 0x92429c8353127a 0x22c413385211176 0x73c16784fb10c2 0xcbc2a385430bd6) (w 0x23340fc8cd310ea 0x73e0e988c514e2 0x74e134826b0319 0x1ac458815b1815)))) (q (q (q (w 0x92416588611d0e 0xcbc35841f99096 0x9240fc88750316 0x7e642585211176) (w 0x1c4a4abc4931991 0xd9c43083010f62 0x22c407b88c9174e 0x22ec4ab8e67153e)) (q (w 0x2e5a3d8c06b0a42 0xfe42d589578c92 0x7e42a185450f62 0x151474581cf1096) (w 0x7c40e782630a86 0x39c22541f983ea 0x62c5e589b88f63 0x1e7c4ce87ab0dd2))) (q (q (w 0x2f2e182895e94e3 0x212a664c36713d9 0x2314743c1cf178a 0x32c16341f983f2) (w 0x16aa754c3271d17 0x150c2a284110c8e 0x2c0e1be8b029d57 0x2c0e58184bd112d)) (q (w 0x3661c280d91369 0x2c0a4dac4771d4d 0x22ec24588750316 0xd0c4ce88eb0a42) (w 0x122c1fc893a9607 0x18d431985ab064e 0x229474388c50c86 0x98c0fc88cd1d56)))))) (q (q (q (q (q (w 0x15142a481f1039e 0x73e124854303ea 0x9241a98b030df9 0x152431a8633064e) (w 0x152431a41f98a8a 0x1eac38289730a8a 0x231249dc2490bba 0x7e4425893b0a6a)) (q (w 0x7e60e785a7039e 0x1eba49dc69d0d79 0xd0c57b4b038602 0x1ac73c88751d0f) (w 0x148445d82490a92 0xe3c6644e798d6e 0x105c4308431071f 0x3a9e44b837d0782))) (q (q (w 0xdac1b1856d10f9 0x10c427a8de9083a 0x1ab43a0876d133a 0x56c0e18ce90d5e) (w 0x1514165886100d6 0x7e446682490a72 0x22c427085a71096 0x22ec0e7837d0a5e)) (q (w 0x1ac3334ce98a42 0x148445d82491d57 0x33a424584da9d5b 0x212c2f18ead10ea) (w 0x22c42d485a704c6 0x7d40f8837d0a5e 0x136e29088bb039e 0x122c756c13d09b1)))) (q (q (q (w 0x21d2753c42b1d4e 0x92426d8ea71d56 0x16a42d382631096 0x7c41be852f1162) (w 0x148445d81cf03ea 0x16a63b68cc889b7 0x9cc430838f155d 0xdf44b688750586)) (q (w 0x148445d81f9119a 0xe3c0658aca871f 0x7e4466837d0926 0x14bc45885211176) (w 0x212c0e784db114a 0x124c4b6887519d2 0x22ec1be84db114a 0x212c0fc88cd0a42))) (q (q (w 0x70c2d486ae871f 0x169c4da44db82b6 0x92426d45a9839e 0x14bc45885211176) (w 0x73c42584db80d6 0x25b6065899a8d5f 0xddc35688f1055a 0x62c19786670382)) (q (w 0x21842f482cb10ea 0x2294227806b0d5e 0x22c41c788970b52 0x92442585a70a5e) (w 0x23340e785211176 0xe3e0e7853503f2 0xc9c1978ea510e9 0x39c4d1844c8b53))))) (q (q (q (q (w 0x7e45c588cc8d5b 0x1abe1c788c50bba 0x340c240845914f5 0x152430988c905f2) (w 0x231429088bb0a86 0xbcc0fc88cd071e 0x1ac0e1499b840e 0x232458f899b1597)) (q (w 0x14842a485371646 0x73c2d3884b0d6e 0x2314124834d05e6 0x1c140fc88cd071e) (w 0x9cc16b499b8f56 0x16a407382c71717 0x23341c7899b064e 0x1abe357887503f2))) (q (q (w 0x1abc0ea85a906a5 0x73c12487ab0e0a 0x23142eb81f9119a 0x3a6c6d141d5871e) (w 0x148445d82491d1e 0x1e7c47587ab0e0a 0x23140ea88970bba 0x3a642ec45a9871e)) (q (w 0x225c46288bb06fa 0xcbc29081d5071e 0x7e446685a910ea 0x1b743748e808b53) (w 0x62c19787ab14e2 0x218473282868d5f 0x1abc338887504e6 0x212c2d385dd0f56)))) (q (q (q (w 0x231429088bb039e 0x225c0fc88cd071e 0x1abe2d4826503aa 0x266e1c789b71189) (w 0x2e4c43a8e330649 0x2184464827305f2 0xbcc73284f30c26 0x13846f4856f1336)) (q (w 0x15242d385311162 0x148445d85430a72 0x1abc2d481d5112e 0x24344ce87a10eda) (w 0x23140e785dd0f3e 0x73e0fc88cd071e 0x75671782bd0361 0x1e420fcca391095))) (q (q (w 0x193430c438f8d86 0x1ebc17983011192 0x225a2d3c2490a86 0x37e446d45a986fa) (w 0xc9c197886110ea 0x1c1412483530b4e 0x17740e781c90f56 0x73c0c181f88b4f)) (q (w 0x17743d586b70492 0x37b473941f98b4e 0x23342e9824908a6 0x2cb22d3c8a503f2) (w 0x225c2548e7303aa 0x26745ab8dad06fa 0xef40fa85db0f3e 0x148445d81cf0306)))))))))) (q (q (q (q (q (w 0x169c45281f9119a 0x191c73c41d59d46 0x72c2ed884b0f56 0x22940fc88cd03aa) (w 0x11dc74441d5839e 0x2e7c0ea85430a92 0x35459a41d58492 0x7542f388c483f3)) (q (w 0x72e0e781cb0392 0x72c0ea89571189 0x72c0ea88c51d3a 0x75426d88c48397) (w 0x229226dc1cb1096 0x15142d58411136a 0x72c0fa82630a86 0x22920f8c4db03e2))) (q (q (w 0x136e3278649172e 0x7c60ea88c503e2 0x212c0c182490d61 0x21840d687ed064e) (w 0x6bc0ea88c503e2 0x14840e781f50396 0x150c2a285ad035b 0x73e2f8860e8397)) (q (w 0x1aa20eac6490395 0x2e5a0f8cdd90cba 0x72e0e58e9d03aa 0xe720eac1530515) (w 0x212a290c4f11436 0x23522d3c1cb0a6a 0x1ba44fe82a70b82 0x62c5ac87810efe)))) (q (q (q (w 0xc9c245834310ea 0x15142a486350c66 0x225c29788b10b4e 0x1abe0e585291176) (w 0x169c3ad87151489 0x1abc4668493098a 0x150c2a285b107f2 0x22ec44b837d035a)) (q (w 0x2182357c1cb0a52 0x70466481830782 0x1c6c38986b70eda 0x199c43a8367073a) (w 0x10443f2806904a6 0x225c1be86af114a 0x22c429488bb0b4e 0x16c41fc81cb0a5e))) (q (q (w 0x1a60d685430a8a 0x1a44da8aa51149 0xf0623b88a480d3 0x1fba034c4db00d1) (w 0x35419289051212 0x31ec45244db865e 0x199e3bd8dd68b4f 0x1c144308e65069d)) (q (w 0x13141be876301ee 0xc9c547848b1392 0xfe429488bb0a5e 0x18d40d685430b62) (w 0x152403485df119a 0x14d4425806b0a8a 0x169e46685a70396 0x3a12357c15b0509))))) (q (q (w 0x2e5c03481cb0bbe 0x1be619786f88fdf 0x56c1aa89bb0385 0x21d416588611cca) (w 0x10443f282530df2 0x22c403587ef114a 0x14bc2d8884b1176 0x150c2a285350a52)) (w 0x72c03485df035a 0x698b4e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289377796),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(16,15975186632399147565061),(17,7674638256168252850309),(30,1612345298024325127),(32,1787968087346266116),(52,2040043),(61,62871706577752443080212613),(74,1121523314164293729),(84,1270064574820999191),(94,100067639189659),(108,108211478892374322535776263),(118,28789882888),(123,1026920227353051177),(128,1126021967331434643),(130,23018520584),(139,1004406081533935756),(142,8560118009301034123397),(143,7674638251220450508936),(160,762603102947862041928107343876),(161,13691822245),(162,140754468438189),(163,1153045214162182304),(164,9445872504003465158832),(177,2150158270771006055183735801028612),(178,10773348927599370633253),(179,10773348923201055662084),(180,10773348927599370608644),(191,810742502202318980),(192,1026915284316102788),(198,262474420308376188456381071364),(201,10846928735012546469894),(202,10847144907794660253702),(203,10847144912193109417990),(213,819750800968704134),(214,1925297),(215,1035923583082487942),(216,1035927981531652230),(221,6493974569610130817159),(222,75264413966151874183225470),(227,130307497435268),(231,1711437685778645052),(233,262474420123940274566078980100),(234,169335864131637),(235,6789194545579406041221),(245,38085074311363111413989420),(248,7261357683376656168054850616082436),(251,180326417072145),(252,463918594536169510),(265,8449626707038779580580),(276,1396146124410445839),(278,1585447395251576900),(280,128452426897000134244352014),(283,4564057206446336809721012212007047),(288,67102983767830900373586054),(296,175925887344657),(312,14905230450026009223186),(315,118209647976595),(319,71333560125763489279221905),(326,117661570228358),(343,255041945254946268964603609110),(344,2810165),(349,945892588104301574292467490895),(362,136351858475049),(366,1396149423549374502),(368,126941712344346214680379418),(370,1135011022027194523),(374,8781695141208258961583),(375,124258908332187),(389,1387177408264028189),(393,9335106447525364908189),(399,140203706269883),(400,138551150149788),(401,76169374120719644240347284),(402,1720444885033271351),(411,846777347407683748),(413,9408893424920318804130),(424,175934544527408),(427,887298196832829572),(428,896305396087570564),(429,950348591616016516),(430,124804368744580),(440,13691822212),(441,8634103167071704154309),(442,15302434948),(455,1652879341253935148),(456,126457663250566),(457,9187514500331274297478),(471,1837526928123871308),(473,923326993851793540),(476,932334193106534532),(479,986377388634980484),(480,15772418173),(481,119860593524899),(484,8412548563055132721192),(501,140204444541112),(531,119861130453138),(544,569517405619501529370367164550),(545,14966907031),(583,9408965499558397796542),(591,38085074455495893823635532),(621,572025878461734967),(625,222108194734179),(627,15436906723),(633,1603336999258267693),(648,131407277514886),(650,8560320698774472663204),(656,3984951637365066612804),(680,1639370194458083372),(681,1639378441399271468),(691,1720444882952634419),(692,1121523865598214328),(697,1648378493358686254),(698,38085258972476226283339822),(709,1144045712428351662),(724,129206978404423),(737,1927607717301207090),(764,14905536733288342437946),(771,1144052860663316666),(782,126035202667773253900558386),(790,9482775003198496850098),(808,213856219611140),(809,9187523506980571766965),(810,216055242866692),(811,68727597301805),(812,162730472685604),(813,15827612679809471152133),(814,222652312633348),(815,224851335888900),(816,7748447747163028619411),(817,2793513),(818,26297162157928486757777430),(819,1896075923175522391),(820,3481897),(821,1751958533056086060),(822,828762948495523990),(823,1769972931565568044),(824,3547445),(825,1265559329550417942),(826,3219725),(828,3318029),(829,3350797),(830,3252503),(831,3173083187703512612868),(832,1256562576193077324),(835,3449113),(837,3514649),(838,3547417),(839,3186971),(841,3350811),(842,3514653),(843,3547421),(845,3219749),(846,3252517),(848,3350821),(849,3186983),(851,3252519),(853,3350823),(854,8191322751510926254246),(855,11363649245956354228265),(856,34088082022438),(857,391858252256043030),(859,3547433),(860,14757656497436332810258),(861,124826092160020613624643610),(862,1783483730447679532),(863,126035017979635242799349786),(864,1819512527466643500),(865,1842030525603495980),(866,1751958535203831884),(870,3350833),(871,1769972933713313868),(872,1806001730732277836),(874,2531609),(875,3121461),(876,3726683693039764258852),(878,13909417040410885677094),(879,5839044663),(881,1044961022799618212),(884,3547447),(885,1824016129241759820),(886,218259904036963),(887,224307217989731),(888,1860056472475123774),(889,1139547608681193629),(890,307041168527758110209454997532),(892,4685936895723636596744),(893,1153061708111814871),(898,3547457),(899,3219805),(901,3252551),(902,3285319),(903,1148536114828992690),(906,3449161),(907,846811137941312940441556729943),(908,3514697),(910,1878068121400131634),(911,1945622115810689074),(912,1148555359906676919),(913,15053110685878018850874),(914,3318097),(915,70124486754712069675851909),(916,1517771354580566092),(918,80273342496875),(920,1535784104560877606),(921,3121493),(923,3514709),(925,463926292795129878),(927,3449175),(929,3449189),(932,756685010740740136),(937,1026900988382969956),(943,3514721),(944,1134987379439861884),(946,1143994578694602878),(947,963850593599782998),(948,819735405523927094),(950,3416421),(951,2924825),(952,3481957),(955,140204444541154),(957,3449191),(958,3481959),(966,1035908187637710950),(969,1008886589873487968),(970,1860053722890649650),(971,810728206269186100),(972,657604719426961424),(973,77682671420237203461447816),(974,169331434889252),(977,3121529),(978,1071984270167023814),(982,15385971725539402489897),(983,8120664112),(984,999917878962077879),(985,138548934582325),(987,25568968752),(988,262472608100405039658971807788),(990,22542538801174),(993,3137893),(994,762603102947862041928107630598),(1000,1117012568181407864),(1004,8560329705973257527465),(1014,1121500773102297223),(1019,77380587539276240172425372),(1028,140204712976574),(1030,824258248953725061),(1032,1148557008569802909),(1034,9445804950009323200717),(1035,66524480446514),(1036,1040449722765156487),(1038,1040432680737775752),(1040,8301958157414907936913),(1042,224307687710798),(1044,127006881996969),(1046,66524480462901),(1047,1035946675980648595),(1049,9408974512256620175567),(1051,14021128846212858257453),(1055,8120680508),(1066,66524010643485),(1076,1035926876180766772),(1086,846783026873813153361980653572),(1087,139653278580805),(1088,633901773380122498152300560541),(1089,98966516506685),(1090,1153045214564909263),(1091,4685896380920115945494),(1092,1116972980930379896),(1093,1058473471284535465),(1094,1148544913740587177),(1130,1540287703718486098),(1131,12618036870511105556559),(1132,828761848849604741),(1133,855785096552554646),(1134,6936804533563372576901),(1135,1720444885033271358),(1136,188022797295638),(1137,1720444882952806462),(1138,1720444882952609847),(1139,423386198426435592),(1140,169328817659957),(1141,3383639),(1142,2810185),(1143,108210298300744259275636758),(1144,3383607),(1145,2547993),(1146,34088551882774),(1147,3416445),(1148,7564052382712138514580),(1149,1071984270166614182),(1150,18791194679),(1151,1153061708313116883),(1152,2810137),(1153,423386199231741969),(1155,1013432525396541492),(1156,1540282755446104086),(1157,140754603188460),(1158,3383679),(1159,3137917),(1160,169328347856925),(1161,169330361147421),(1162,140204713124076),(1163,8707673920001390084148),(1164,1067452076055625780),(1165,1612349146651205702),(1166,3137657),(1167,23019012164),(1168,4026925078),(1169,140754603188453),(1170,1580821749363753036),(1171,140754603188412),(1172,210562987049040),(1173,77380661348783180349800610),(1174,2941271),(1175,140204713124028),(1176,1148519072331514006),(1177,195735887585316),(1178,1148519072331612310),(1179,3416405),(1180,1139538264443338948),(1181,1319612968828518444),(1182,34088887427122),(1183,169878707732528),(1184,1121520016703504534),(1185,2892085),(1186,1148557009912430780),(1187,1148519072331636886),(1188,175933739753527),(1189,1720444884831944759),(1190,136904701649111),(1191,3137857),(1192,140204712927420),(1193,1715931938080702534),(1194,571990141716283430),(1196,621503028255454755554388623508),(1197,169328482099236),(1198,140754468774076),(1199,32039854985043497118449708),(1200,47832917008437),(1201,846777897163399315),(1202,6936804533563641110676),(1203,3088693),(1204,1139547610291798184),(1205,66524144902180),(1206,1013428677844189207),(1207,1153061709319880919),(1208,1153060609606459549),(1209,21476401200),(1210,1121499673590669445),(1211,3416373),(1212,140754468577468),(1213,32988906012694),(1214,187470759501860),(1215,369332556396904484),(1216,486444291670556740),(1217,454917443937665060),(1218,8781695141206178586793),(1219,9334881264245931221140),(1220,7010591510958125162646),(1221,25703202864),(1222,1153058409375244457),(1223,140754468438125),(1224,3449209),(1225,846777897163571333),(1226,3911083585281550499844),(1227,8120680496),(1228,8120885316),(1230,3383655),(1231,13209309965288424849455),(1232,9445872507302470000848),(1233,950360688727212182),(1234,1139532766213980314),(1235,22817570867),(1236,70126220762169645747732615),(1237,8191340745016902598798),(1238,1144045712428294318),(1239,115465033918152339079282710),(1240,101166009729078),(1241,1860016886029533206),(1244,1396185707164614694),(1246,1017933926403367090),(1247,1652879343401680972),(1248,33551602663466231273193518),(1249,1724930340168548374),(1250,1724930340168548422),(1251,436900845464985608),(1253,1153061709319880926),(1254,3137847),(1255,138553766740065),(1256,56826647010267201814057762170823819268),(1257,228703787860036),(1258,9335106447525834768546),(1259,15302434981),(1260,2793753),(1261,1387141674270367780),(1262,7564052382712339865754),(1263,828762948898160788),(1264,12618144956902162448454),(1265,22079488068),(1266,1126021967331868829),(1267,175930383720496),(1268,108210298332287599078989862),(1269,1396149973036736550),(1270,13134545706772720951337),(1271,76774980719648480066453646),(1272,77682228711867142764789896),(1273,968389381894357087),(1274,1603340847750471748),(1275,70728949673533180319285396),(1276,1126024165750956215),(1277,1017933926738911415),(1278,3514711),(1279,1400667318371532822),(1280,238047824592932),(1281,846777897297813668),(1282,9334881264245931221125),(1283,1837526928593731662),(1284,1139534965237235890),(1285,2293897),(1286,1153058409375596758),(1287,169335864074290),(1288,169333179736117),(1289,77380034150470326601253037),(1290,15034163287),(1291,9445804950007913750701),(1292,1153052362061512877),(1294,229252738285621),(1295,633901471222454571343560704204),(1296,113260906021007),(1297,833265998501306502),(1298,1153058409375260853),(1299,1148555905367113890),(1300,563017030878871612),(1301,563017030878797872),(1302,9445804950007913504935),(1303,1544764912113598486),(1304,1153052362061488304),(1305,2793480),(1306,1040454673789214919),(1307,3407880),(1308,162730942472230),(1309,1148536114828992693),(1310,7748194937404919201578057411706924),(1311,4161085457),(1312,4026925064),(1313,120411020517526),(1314,180325276237865),(1315,218254266122244),(1316,1153052362330144849),(1317,2293801),(1318,3407913),(1319,8191210155471317213334),(1320,1531393202660483108),(1321,1017933926738911410),(1322,2793494),(1323,180324605132841),(1324,125356405727284),(1325,945824577910286286126261583916),(1326,18858262596),(1327,125356539945014),(1328,1017928977325973682),(1329,8634116660276118233255),(1330,8449437548707872874653),(1331,224307486400590),(1332,1121496924677243028),(1333,1783483732595425356),(1334,8633927506343123763357),(1335,141303955308668),(1336,13909417045359224873001),(1337,2695176),(1338,140202431103133),(1339,1144034165945630846),(1340,1139538264443338916),(1341,38387490413869084560539692),(1342,828761849185280148),(1343,216195324652470280),(1344,153935319212039),(1345,14094843766013774299198),(1346,100066027905078),(1347,98966516277300),(1348,3481929),(1349,22078996488),(1350,1585320401457160201),(1352,1121499673590669476),(1353,18858098736),(1354,9224227824150620029085),(1355,11275468809),(1356,1121500773102297238),(1357,9335097462319832473764),(1358,22818627666),(1359,139104932921528),(1360,139104932921560),(1361,15237506057473788264470),(1363,20871036936),(1364,279253416017051656),(1365,680077632284704776),(1366,1153061709319880894),(1367,1540300898059345990),(1368,1396220891536605206),(1369,29140413874184),(1370,2293765),(1371,14564376673),(1372,1396146124611698710),(1373,103374594950228148538884118),(1374,18790817814),(1375,103366442524835),(1376,3468379737510635552785),(1377,1711436586065690677),(1378,175925887311889),(1379,117661570228391),(1380,62870636653085369849487502),(1381,162730942472228),(1382,7674624745369370738828),(1383,2629673),(1384,1333121018595975206),(1385,9371909852130196578344),(1386,53332622835720),(1387,138548935098465),(1388,828762948695810071),(1389,9335174028461703037104),(1390,7674638264415596716168),(1391,3137895),(1392,136904768757944),(1393,1153061709118554337),(1394,136904701649080),(1395,1044962122512515238),(1396,1121523316177813670),(1397,631419243840446821342454792354),(1398,228703787843592),(1399,3121509),(1400,1013430327178879174),(1401,972895730301067411),(1402,9150553435095270719608),(1403,1153061709118447806),(1404,1153061709319749822),(1405,1531349229711802420),(1406,896317493198864519),(1407,3984951637364395507720),(1408,77380587534761645697310888),(1409,68727597342768),(1410,188570942341128),(1411,940944446718709452740841930796),(1412,569516195697485668369336287366),(1413,1531349229711843380),(1414,9445746394417134698656),(1415,9445746394417134690464),(1416,1121523316177961144),(1417,1121523315909525688),(1418,1044962122310148135),(1419,1040432681274720431),(1420,66526292525078),(1421,936861431831044165),(1422,66526762426390),(1423,572025880273731646),(1424,5172633490890096238072543470485671),(1425,1153060609606852796),(1426,1044962122310688903),(1427,1153061708313157822),(1428,1022420481855627428),(1429,1022418282630906004),(1430,9408852906269715513494),(1431,127008962560166),(1432,8523224525002509566087),(1433,31133049957874784706805782),(1435,8191210148874247389329),(1436,7674638261117061832839),(1437,8449437547608159715461),(1438,77380661434325732129390767),(1439,828762948898250902),(1440,572017632124321840),(1441,5132071146352543551689834926194838),(1442,1612349146651205670),(1443,9408852906269715611798),(1444,45084674916360),(1445,1017928977191755954),(1446,828762948696850495),(1447,8191183131675536392342),(1448,631420148985217473379543826582),(1449,8301827554674377588872),(1450,6936718953624775065733),(1451,1612345298226036774),(1452,1612345298226176038),(1453,139104060145787),(1454,5192928284428055190603983178080418),(1455,10470203527),(1456,8634058124478226407589),(1457,186922480230409),(1458,945856013818933400168695578686),(1459,1720444885033402430),(1460,9445881505702812680354),(1461,1135033560404377661),(1462,1130533264211607716),(1463,9445872506202756776100),(1464,77380661348778229326250146),(1465,138553766936645),(1466,218256749289476),(1467,139104060145843),(1468,93702081476068455144038422),(1469,13208364209366676987945),(1470,9408965480865357799581),(1471,1400689310483333182),(1472,139102919516317),(1473,968371786755506323),(1474,18790932499),(1475,66525017374773),(1476,999917328869679127),(1477,1116994424695840936),(1478,1396149973036482579),(1479,170428463505427),(1480,886454532439467932373360123940),(1481,1603350193599430733),(1482,1396161518378606614),(1484,140754468438203),(1485,1720497661725851710),(1486,70126220933327874010955926),(1488,62870636594536924620849285),(1489,14094708658021262041135),(1490,180326685605896),(1491,180326685605929),(1492,4685743240939995267094),(1493,999917328870719511),(1494,3137817),(1495,208924121587772),(1496,1117010915222388856),(1497,1720444884831576111),(1498,1153061709319749815),(1499,4575283472122610548780),(1500,4575283472122811891761),(1501,4575283472122610548785),(1502,1333156202162733064),(1503,1639378441399271473),(1504,140204713033950),(1505,3547177),(1506,991273),(1507,140204712902846),(1508,1139542110049312935),(1509,309517049676330112222100930606),(1510,18790817809),(1511,124836643967869845626306610),(1512,991254),(1513,99143944944950097314693188),(1514,18790817797),(1515,2924665),(1516,544994935452770340),(1517,1612345298024915023),(1518,8120352776),(1519,1135029716073300092),(1520,9445881511203122577584),(1521,1603340847884836932),(1522,14610298741270820560972),(1523,195719848370212),(1524,9445872479811256221844),(1525,70126220951332925597876358),(1526,37480722140567033904218156),(1527,210015244607582),(1528,210015244501051),(1529,1603336999258398788),(1530,1612345298225651719),(1531,21476384830),(1532,14094897809210108289103),(1533,1026940575633997924),(1534,175930384293947),(1535,1004420926618452022),(1536,108312969494662),(1537,13209454080476299665487),(1538,1148555359436914878),(1539,1333121018260430853),(1540,1265537886321950728),(1541,26391030824968),(1542,3088713),(1543,1148545463832068262),(1544,14094897809208564785231),(1545,1720480069539807326),(1546,968378385771675814),(1547,3088392),(1548,991240),(1549,14093884496543492988990),(1550,195720251220036),(1551,1720444884026376251),(1552,1153061709319774415),(1553,544996034964373542),(1554,2941049),(1555,9408979016955356160162),(1556,932341890627543180),(1557,127008023109777),(1558,17114833084),(1559,32947139744651717431099436),(1560,1837529677708247086),(1561,76471494859125663271723153),(1562,1860056473280561214),(1563,9408979024649320308856),(1564,1819512527466668073),(1565,175930383663151),(1566,1044962122311065775),(1567,981902380337037398),(1568,572024229194088508),(1569,77380587633837538762563638),(1570,1396172513025081391),(1571,3137544),(1572,11437445226701466550279),(1573,1148548762098712766),(1574,25703202876),(1575,27985068100),(1576,69823657410009289765077124),(1577,139104060145851),(1578,4161241096),(1579,140754468946125),(1580,4161241110),(1581,1720444885033402462),(1582,154486752968712),(1583,1477236207812411397),(1584,31133566403654604560826376),(1585,10920936392636995239944),(1586,13208332683068297371689),(1587,999917878961037335),(1588,633901773306326514660153983138),(1589,77380587624850132395589752),(1590,1153060608197230779),(1591,53332622835753),(1592,2924552),(1593,75264044833085625088704680),(1594,131406002446470),(1595,77380661366798129219485894),(1596,1387164214124494853),(1598,633901773896631307477961785506),(1599,999917328065020051),(1600,180333127974920),(1601,138550679707702),(1602,1148557009174143198),(1603,1148554809681100897),(1604,2941239),(1605,1148541614937079953),(1606,2433065),(1607,9445881505701806047394),(1608,633902377769191262887582384285),(1609,14942434715138039472204),(1610,14610393321811267543116),(1611,51509735027116656698627264127892078596),(1612,140204444549336),(1613,1612345298024800335),(1614,9445854485206170788021),(1615,936844940499099788),(1616,1765480330611507246),(1617,9408902454111483855017),(1618,7010591510958326538409),(1619,2293777),(1620,1148538315999994054),(1621,10773389459995748507652),(1622,1153058409375260841),(1623,1612420065151172646),(1624,9408961004756541432034),(1625,193520556818449),(1626,175930383761463),(1627,92369446740008),(1628,1139547610023649464),(1629,1148554809278390456),(1630,139105000063201),(1631,1540353673946349638),(1632,140754468946149),(1633,180326685523976),(1634,1044961020786016365),(1635,579421832443704351003906195496),(1636,1603338098971156521),(1637,1603411766250586180),(1638,65289927250955564112724118),(1639,1153060607526084765),(1640,62870636653085369849487496),(1641,1121523865061089449),(1642,1044961022799421613),(1643,227055460081686),(1644,140754200355000),(1645,9187550532977523703905),(1646,1062977070912282788),(1647,140754200338616),(1648,140204444524728),(1649,1121526065091354820),(1650,139104932896952),(1651,1860043277731553318),(1653,69520245219352135872135336),(1654,1121527164602982497),(1655,1153058409308528824),(1656,4575283472122610548773),(1657,1544791303614152742),(1658,56631627497508),(1659,1715941285204705342),(1660,1035925232349929606),(1661,1616862093402554430),(1662,8449437547608159789189),(1663,1603468391569203268),(1664,572024231006421054),(1665,572025880273862718),(1666,70126220951341722831732870),(1667,1540278906820018231),(1668,139104932528297),(1669,115457101791187840623108118),(1670,1126026915805282482),(1671,12655038445049581330454),(1672,369332556866691122),(1673,1153061707239112879),(1674,77380661294717441678770326),(1675,1013431976446263441),(1676,1153045214564450449),(1677,1139534415682338961),(1678,1153061709118496990),(1679,66525151657992),(1680,9445881514501254799550),(1681,1153061707440578750),(1682,70126147164355531113824388),(1683,140754602811582),(1684,544996034964373574),(1685,1148557009912340655),(1686,9335178538108174377117),(1687,2924853),(1688,2809878),(1689,972895731106570390),(1690,47834259308566),(1691,4501446951832616607794),(1692,1148557009912316094),(1693,279256165937201174),(1694,4611965271844411818006),(1695,9445804950007712161961),(1696,175926021529617),(1697,1544804499565822007),(1698,233650919079944),(1699,197367035363369),(1700,140754200355032),(1701,1720444884832075831),(1702,1153058409308528856),(1703,29058646064),(1704,1148554809748234456),(1705,999917878962176135),(1706,136904768757975),(1707,8560320698774405283972),(1708,1481732111664201783),(1709,1153045214564909213),(1710,1396185707164614678),(1711,1396185707164639254),(1712,71335183677961894706487477),(1713,1126026365982359730),(1714,7261984150550986895125064903589929),(1715,18790662161),(1716,1616862088905768998),(1717,572025880273731639),(1718,1130525566757953671),(1719,15385134050509878386741),(1720,9445795942808658780335),(1721,1044962122512498852),(1722,1139534415481462938),(1723,1441221703773904944),(1724,169328482099229),(1725,1400686560898859058),(1726,1013431976446263453),(1727,1396185709312139317),(1728,9445881507353825247377),(1729,999919528296767623),(1730,1121523315305283753),(1731,1153060606586691772),(1732,4685968444013859700798),(1733,7563957791726800871560),(1734,22884302856),(1735,1153060608197173405),(1736,1153058408301519029),(1737,12684566590),(1738,9445795942808591663279),(1739,1117020816129425449),(1740,9445881511201579065520),(1741,69521425955105635693084806),(1742,999919528296767638),(1743,1148518522240155798),(1744,1148533915738488982),(1746,139103590686908),(1747,17114833125),(1748,1148557009912266936),(1749,140204444549304),(1750,126457663250599),(1751,8523224525002509721750),(1752,1013428677374115935),(1753,139104932913336),(1754,1860038328989442086),(1755,1842030525804879918),(1756,810740302977540228),(1757,2760999),(1758,846777347407683732),(1759,1031424932129874068),(1760,175930249560117),(1761,463918595878346793),(1762,77077654891907956163715217),(1763,188022327394323),(1764,8449455565305607004329),(1765,188023401275411),(1766,140754199961769),(1767,9445849982156836356256),(1768,108210298300736012535848998),(1769,71335183677961894102401192),(1770,584377824689863841435209760933),(1771,1612349146651181143),(1772,886453927976544622506294968326),(1773,1040457421293019305),(1774,76473266007766068068892829),(1775,1148557009979449534),(1776,633902378470239620021729198242),(1777,1860038328989499447),(1778,77380587633866126736605346),(1779,8560068465856640852101),(1780,1612349146651205719),(1781,195719848542244),(1783,136904298913976),(1784,14093884498193632993367),(1785,6308945942),(1786,153937466810376),(1787,140754199945385),(1788,1237113),(1789,51682885648406),(1790,1148557008368713906),(1791,1122425),(1792,572023676820930598),(1793,9335097462319832539309),(1794,57128534157826009028796549),(1795,140754468380845),(1796,1031436478075805861),(1797,1400689311288770615),(1798,15906414724),(1799,77077802650529023699435670),(1800,1130525566757953686),(1801,1148554809748234424),(1802,9445881522747793481828),(1803,10846928735012546469897),(1804,1540282755446358035),(1805,38085074460002242498510924),(1806,76771438557433324471173196),(1807,1540287703248683030),(1808,999919528229519510),(1809,1134992877668802576),(1810,9408965504507206680751),(1811,110025384225213620800815172),(1812,1148557009912447198),(1813,9408852905719624155286),(1814,1153045214564819104),(1815,999917878961823879),(1816,1720444884026613847),(1817,314468810017979606455237853228),(1818,169328817692725),(1819,1148557008301703351),(1820,193520556818509),(1821,1121522215793647785),(1822,139104932520105),(1823,30829305680793252013326340),(1824,32038674249289996760563716),(1825,1071983720276615337),(1826,628944875140655635248625090734),(1827,9445868009745927864374),(1828,262460819745340580137078677510),(1829,6308945975),(1830,1008926177124515936),(1831,32039854985043494433767428),(1832,14906410421716219519017),(1833,1477234009930588228),(1834,999917878961954963),(1835,140754468831411),(1836,8707908163811694452869),(1837,8560329705974398263431),(1838,14610298741271156154444),(1839,1648378493358686257),(1840,32039854985039646143070212),(1841,1396163717401862197),(1843,15772483813),(1844,1071984270166999079),(1845,117661570228361),(1846,1071983720276967590),(1847,1071984270166999175),(1848,67103352950426848959185046),(1850,11437445230550093045801),(1851,1612349146651090995),(1853,32040039452484234213965868),(1854,1071984270166507591),(1855,129208187412678),(1857,13691822229),(1859,1153061709118447799),(1861,855784546461073431),(1862,66526292525111),(1864,4686017981958345646118),(1865,76774980796214072717869191),(1866,846777897163456563),(1867,103374594950228149008785430),(1868,1697904892972613687),(1871,8120885303),(1872,9187491977934352736390),(1876,824256599484260375),(1878,1153045214564843665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753263,get4 s2753263 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753263 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10a20e5c04b0721 0x16a41d145a786ce 0x1f9420980670df6 0x16a61fc83bd076e) (w 0x1c7237dc44b112d 0x291c13580f1015a 0x13c23f7c3a506d6 0xa9a430c4f51956)) (q (w 0x15b4311490584da 0xdf437d4957892a 0x27ba37dc3a306ee 0x35444b8e5b011e) (w 0x1bec45d888b10ea 0x1f9403380f30196 0x132c26884cd0822 0x7d42a285af07f2))) (q (q (w 0x6b42a38543077a 0x2fd43f7408f8c8e 0x1b2412a806701e6 0xd545d986bd0cde) (w 0x1a34382853917fa 0x1e7c486899d0f56 0x153c27087a90e32 0x1e8447b83010c1e)) (q (w 0x17c403488c50bb2 0x132e1b38a1c83eb 0x1b043928ca70805 0x14e45fe83551766) (w 0x24343d5868d0e0a 0xc04307854f0f3e 0x23142ec87a111ee 0x7d464d85f100d2)))) (q (q (q (w 0x13845c9879f133a 0x23142ec87a10eda 0x20dc72044cd80d2 0x340c4cb8b8f0ade) (w 0x1db43748539065e 0x1c145fe87a111ee 0x1a446285d90f56 0xdec2a7816289a3)) (q (w 0x11bc1ce84f109ea 0x14e45d2806106ce 0x2e4c0d987a90e32 0x17643d0876d09c2) (w 0x37620b1c069118a 0xe6426884031b76 0x2e4c030806700b2 0x138464d87a10eda))) (q (q (w 0x23142ec879f133a 0x1eac34680f500d2 0x22c403488c50bb2 0x22ec45884cd02c6) (w 0x6cc047852b0a62 0x1ea438c87ab0d1a 0x229432388cd0bb2 0x2312047c069118a)) (q (w 0x133603580691832 0x212a268c66b0f05 0x9ac33f4547899a 0x55c12781c28df7) (w 0x1ca639484028e4b 0x23e23b808f0a8d 0x2fd421780d51bb1 0xdb427a47e589c2))))) (q (q (q (q (w 0x12641d747ef82ba 0x23340fa8162906f 0x1c641fc84110b52 0x1a446285dd0f52) (w 0x14c4458852b1176 0x16b42d884cd1096 0xf042a18545035a 0xf2c1d2408f811e)) (q (w 0x26542d3416387fa 0x18402c853903eb 0xd8c5f943c181ea 0x13365ba80ee86c7) (w 0x138460183630781 0x1db449b87ab0d1a 0x1d7c3cf899d0f42 0x1a446285dd0f52))) (q (q (w 0x22c42988e668783 0x16432a86c88a73 0xe8c2d4c25500c2 0x2e3c1bb8ba30402) (w 0x39fc0488353069e 0x21d41fc8413065e 0x22ec295888b0b5e 0x243438c85390782)) (q (w 0x1e7c3d487050dd2 0xedc2a285dd0f56 0x6cc0d68543077a 0x1934452863f119a) (w 0x184403488c51192 0x152404788c90a8e 0xcac60f40698a86 0x6b602f865c811f)))) (q (q (q (w 0x291a1dbc06b0749 0x197a1dec6bd0312 0x18621e0c0cf01a6 0x13c146441385e6) (w 0x150e23a895e8a73 0x2aea2a2c32f107d 0x151e06a803b0072 0xd3a2a4c66f0d49)) (q (w 0x15240ca484b864e 0xcc419586c08a93 0xa2c0aa87c490eb 0x225e0c1850c9117) (w 0x1422452c1830559 0x11ac3dc48b18b6e 0xd340da89ea8f73 0x3660c880d89177))) (q (q (w 0x2316113822f0a11 0xdc2464cbb909e1 0x12c09748cd8052 0x15c06980f09337) (w 0x26d62588e3680af 0x2be24dbc3e30869 0xe1421a49bb8c82 0x6ba4e4c3c10cbe)) (q (w 0xd0c09a8049047a 0x25c250dc13b1b3e 0x1ae43ca4a8f8c9a 0x286a0f4c54103d2) (w 0xf9462d46b98962 0x2a9624c84311437 0x1d2e368874b0911 0x1222060c0c30181)))))) (q (q (q (q (q (w 0x10c41e084590e9a 0xf2c3cf88eb086a 0x1e8449b84170852 0x2e5e20b85a6966b) (w 0x176c3d08b9f926e 0x2ee62588c8a974b 0xd0c63dc6470c71 0x7a2655c5770962)) (q (w 0x153c30741e98a7e 0x33a649b85a68a9f 0x6fc0e18221032d 0x1d1c1f186c4832f) (w 0xf2c22c8489166a 0x1e8449b84170852 0x368e1e08a66966b 0x9c26ddc49117a2))) (q (q (w 0x65c3ca816903ca 0x21f4352869f08b6 0x1974377806b06f2 0x33c06a83c10caa) (w 0xf2c475843101a6 0x185c2f78622832f 0x363e3268d8e8ddf 0x35400181e9032d)) (q (w 0xdf41b480d3019e 0x1e0c2f98b06832f 0x17ce2f9860e960f 0x1adc14081970851) (w 0x10c43d089370f56 0x176c3cf88eb082e 0xeba0cbcba5163a 0xc0f48a4507be)))) (q (q (q (w 0x10bc06780d50782 0x1a3402b83cb17aa 0x1c640cb84590f56 0x10a4140879f0f52) (w 0x176c3d08937082e 0x176c3d5868d157a 0x65e2fc87948007 0x7a6218839701e9)) (q (w 0x1e7c47587ab0d1a 0x24dc20b84290bf3 0x331a5d2c5db0f42 0x6a420680ff01f6) (w 0x367c35c87d30262 0x214426a80670686 0xf7c24c84530746 0x174c1e083af07b6))) (q (q (w 0x1ea438c88490856 0x122c20b84290796 0x176c3d0893708b2 0x2e9421780cb0276) (w 0xc06a883d04e6 0x105c214836900d2 0x331e2ed87a1126e 0x37b621a839701e1)) (q (w 0x36ec71bc01d01e9 0x105c21487ab0d1a 0x36ee2ed87a1126e 0x26d41e0883710a1) (w 0x121407a884f003a 0x36ec4218cc70fe2 0x11646f680d5107a 0x1eac3468849174a))))) (q (q (q (q (w 0x10a41e5879f11d6 0x176c3d08937082e 0x37b421440038006 0xab2663c417106f) (w 0x18341454ded8a0a 0x191c2588dce9c83 0x14ec2a08ac29ccb 0x21644da88669ccf)) (q (w 0xa2a739c85310ca 0x9c273cc15b05fe 0x4ec6e742718cba 0x3a0624083ae9cff) (w 0xeba742c4970932 0xa2a744c3c106f2 0x205a747c2fd02be 0x24d442782650602))) (q (q (w 0x38dc1e04e9b936a 0x3a6c4288499075e 0x331c06580d5107a 0x23ac3d5868d05ae) (w 0x10a41e588490f3e 0x2e9422c8843082e 0x1e8449b8bc51076 0xe2e980030bb6)) (q (w 0x10a40018dbb03d1 0x24dc4758bc51092 0x1eac3d0879f0d1a 0x153a001c4170bb6) (w 0xd1455641e9860a 0x191c6e7454f8b0a 0x399609d8e64974b 0x393a74dc2f90be5)))) (q (q (q (w 0x2d0a727c36906f2 0x6a428e4b4380d2 0x17bc60982c09d3b 0x1fd432089709827) (w 0x1e52751c5fb10da 0xa2a752c5410a7e 0x70a753c15505fa 0x21c02941c3840a)) (q (w 0x17dc16d86269d57 0x3ac61ee84c49d5f 0x148c759c5770f49 0x227c4da88b69d6b) (w 0xde43624eb790de 0x1d1e1e584890e8e 0xde41be86eb09c5 0x138c375819689c7))) (q (q (w 0xc04463419786f2 0x11bc53544e3975e 0xb7c3914eb98902 0x7545b7445b88b6) (w 0x3694326872385e6 0x1c8c4ae4ebb8aaa 0xdfc72747238aaa 0x2ed44364e4f86c2)) (q (w 0xac6dc4ebd9156 0xa0e14187948057 0x36e60a7814d057d 0xaa40c5861f179d) (w 0x15dc736461f8556 0x193442c4bcf89ca 0x3afe2e284f89cdb 0x3212760c64d10d9))))))) (q (q (q (q (q (q (w 0x148c27c4ec38b0a 0x35e06b8b8c9d8b 0x216c4338bcf10b9 0x232c5e788b8971b) (w 0xf7c1ce4ec7915e 0x3b162728ec49d93 0x3b2e42d885d1232 0x27da0fdc06903f5)) (q (w 0x1a418949f780d2 0x29b60348a6c8627 0x24aa50fc069143d 0x1a419d492b80d2) (w 0x275603489d48677 0x2d725b8c06916e1 0x1a45a84b5d80d2 0x2e034800a96a3))) (q (q (w 0x52008c0690021 0x1a4613401580d2 0x31a60348c68984f 0x324263ec06918f9) (w 0x1a41b94c9180d2 0x37960348de486e7 0x22026f0c0691bc1 0x1a46e2488180d2)) (q (w 0x37760348ddc9b8b 0x298a5b0c06916c1 0x2f3c413406980d2 0x298e0a688231072) (w 0xb12766c00b0f2d 0xf8c70d4ecf81c6 0x3b4e19686c09da3 0x1da276ac3671839)))) (q (q (q (w 0x1d8276bc00b002a 0x443c64ed9802a 0x18ca76dc00b002a 0x14ac6074edd8b8a) (w 0x3b861bb84349dbf 0x3b32764c3e31d91 0x13ea766c0150022 0x14c40b78ee38ab2)) (q (w 0x53c0a582989dcb 0x3ba62ac85009dcf 0x1d22775c53102de 0x344a776c00b002a) (w 0x3bbe4ea8d13868a 0x1842778c34503f5 0xf46ec4ef387a2 0xd603b80349deb))) (q (q (w 0xa1277bc03b0869 0xb240014ef98b76 0x35ce2938d729df7 0x3b6600580111db1) (w 0x3bf617a82fd0d81 0x140277fc21f13a9 0x138427a4f018aaa 0x34561a28d149e07)) (q (w 0x1362777ceef1645 0xd147124f058276 0x3c1e18989269c4b 0x1fec19d83130289) (w 0x3c261a0863f103e 0x2e92785cd070fe9 0x174c4368ba58276 0x23ac7858d070916))))) (q (q (q (q (w 0x386c1f185db0f3e 0x120422c84170856 0x174c2158ba49e17 0x20144548f0d8916) (w 0x3b447464f0b9e16 0x121424188791da3 0x309a785c4591e16 0x3c3e785848b1026)) (q (w 0x1d2c3d083cb189d 0x105c74683e30bb6 0x3b42788c60908b2 0x11647878f110906) (w 0x35ca768cdbb1e16 0x13842904d7382e6 0xcec53689649e17 0x32c49a49658682))) (q (q (w 0x3c3e77d827317a2 0x3b42612cc251689 0x120470d4ed19e1e 0xf8c787c45908ee) (w 0x3c1a746ce8d1e23 0x116470d4f078c82 0x36ec78688589e27 0x39cc76884850fe6)) (q (w 0x3b467688e9f1b76 0x367c28381a11141 0xc0414382650b7e 0xf8c1f384350196) (w 0x19c4475899d1e1e 0x3a343d5879f10da 0x210c76884170bb6 0x7ea786c477178a)))) (q (q (q (w 0x331a787c25704ba 0x38dc59a4f1581aa 0x3af278bc429166b 0x3c54454848b0c7e) (w 0x1e7c346893711d6 0x36ec2ed87ab0f42 0x1a640b34ebd9e1a 0x183c32884ef0416)) (q (w 0x205c14585bb003e 0x2f1406980cf170e 0x2c6433888f71e1b 0x175418087ab0f42) (w 0x3b4422c8e1b07c6 0x3c562408ebd0982 0x1e8434689371e2d 0x105c78a85db0f56))) (q (q (w 0x215278acebd0982 0x8240a08073049a 0x19dc34880f90216 0x38d4145801f148e) (w 0x10d406980cf05fe 0x23ac2148e1b07c6 0x1e7c3388697126e 0x105c2ed87ab0f42)) (q (w 0x3b4475e84c108b2 0x20f242acf150906 0xcda75ec84f136a 0xce40fd4ed182e6) (w 0xb145328f15867e 0x143448d8183116e 0x10d40658daf1182 0x9cc41c83e307ce)))))) (q (q (q (q (q (w 0x23ac4ce8e1d1e2f 0x219c77d85d50f3e 0x2f144288459082e 0x121440384770902) (w 0x230270ec85510f6 0x3c344db4f199bb6 0x120423b84171e26 0x23dc3d586710602)) (q (w 0x17543cf88eb0f42 0x10a24dbce8d1c3a 0x3a363a58e1d8796 0x116420b81091e2e) (w 0x21544db8bc510a2 0x3bfc7684f179df6 0x1f9428688b70326 0x36bc32a88c10d4a))) (q (q (w 0x32c06980cf003a 0x2f4407a83e307ce 0x201c2418f130852 0x105c1398efb1e2e) (w 0x234c41c8bc510a2 0x1eac346887b136e 0x267447587a1126e 0x21546dd85db0f3e)) (q (w 0x1a344db8b348327 0x105c2148dbb0f56 0x1f962ed87a1126e 0xd2c104809300e5) (w 0xb1c07c83270216 0x291c0d086770d22 0xa2c283801d1182 0x9942df826901ea)))) (q (q (q (w 0x33c3f2891105fe 0xf9c21a80cb01a6 0x10a41e58f1307c6 0x26746dd819310ce) (w 0x19c434b893711d6 0x1e843cf87050d1a 0x116420b85db0f56 0x215443d8bc510a2)) (q (w 0x38dc21440739d3e 0x299a049c4170782 0x10c404984c507ba 0x1a3449b88eb0ebe) (w 0x1eac3d0879f0f52 0x1cc20b85d5163a 0x64e06a8b1c8127 0x21b2104c16b066d))) (q (q (w 0x19de58e80cb128e 0x10ac3fa84b11cfd 0x12144a386978c8e 0x1f9658e80cb0ba6) (w 0x7476189d110e1 0x12c421480f513aa 0x190424184710c2a 0xfc43c85fb1d46)) (q (w 0x251c42ac4170862 0x24dc47589b10fca 0x1e843cf80cb0d1a 0x19dc2ea8b1d0f56) (w 0x21a233bc09300e6 0x23ac21889310342 0x176c58e879f0196 0x1cc20b867710a6))))) (q (q (q (q (w 0x121434b46778006 0x215443646978ba6 0x3bec43686971026 0x24dc3d5868d163a) (w 0x176c3cf88eb0f42 0x12145d287f28d2f 0x1a5c42c8e730962 0x1cc2e9842b0cee)) (q (w 0x19de03981930126 0x10a234bc24912e5 0x1f9623884171c9e 0x1eac33883011e19) (w 0x21562ed87a111ee 0xd9c4508ddb113d 0x10a4218837706fa 0x1e7c436893711d6))) (q (q (w 0x105c2ed81930f42 0x24c5e2884300e6 0x10ac73f87f48127 0x1f9425886410ba6) (w 0x23ac218885510f2 0x1e8449b84170f3e 0x1f9658e80cf0bb6 0xdf45b98ddb117d)) (q (w 0x26d420b842906ee 0x23ac21888550006 0x1e8449b84170f3e 0x24c3f28b1d0bb6) (w 0x1cc0c980730cee 0x38942e28aea8007 0x16b2049c1fb00d2 0x19de295857704ba)))) (q (q (q (w 0x3b5a3f2c0111dd9 0x11e440348558022 0xdf478c887e928f 0x23ac218842906ee) (w 0x176c3d0879f126e 0x1cc20b819310f6 0xe0018bc510a2 0x13f2039c2731b5d)) (q (w 0x89c0ca497382a6 0x27461b483a0936f 0x2622575c2f103f5 0xc5c59ac9d51e2a) (w 0x246429885ac974b 0xda4730491990b6 0x38de1e3874a9b77 0x398606e80e30f25))) (q (q (w 0x24dc3d5868d106d 0x1e8420b879f11d6 0x7fc3d74e738baa 0x36ec2144ea3840e) (w 0x17543d08937082e 0x33c0018499092e 0xe72001ce7301a6 0x13841b14e73878e)) (q (w 0x397c1a64ed78eda 0x101426c4eed8c4a 0x7ea77fc64d1df7 0xd32527cf15149e) (w 0x36bc4134f0d9766 0x155475f4f13829e 0x175275fccc10a62 0x266400184170bf2)))))))) (q (q (q (q (q (q (q (w 0x17e674484308007 0x59a744ca7b0c51 0xa241438f17840e 0x3c6e24c8dba9e33) (w 0x22e278ec90d1a95 0x14f40c181a10a12 0xd9c2784f1f8a7e 0x22e46ed88af1e43)) (q (w 0x14fc29e853b1bae 0x3c8e5e280031092 0x22e41b38d73115d 0x212429f853d1bae) (w 0x10a41af8bc50006 0x1e7c4ce893710be 0xc20b85db0f42 0xddc74584349e4b))) (q (q (w 0x994475876d1e46 0x1c7413388731e3e 0x14fc20b85410f42 0x21243cf899d1e4a) (w 0x18941938003178a 0x14f445189b51196 0x2b0c463879f121a 0x105c38e826710e6)) (q (w 0x17543d088f70a7e 0xc29d85411e4a 0x3c8e0658d9e9d17 0x3a2c24988cb17a2) (w 0x1e7c4ce8f1f04ca 0x99c5e2884910e6 0x15042ea87a10e3a 0xc792853f082e)))) (q (q (q (w 0x32c6cf88ca9d17 0x3c7c7458b1d0c46 0x2434132826710e6 0x1e843cf871d133a) (w 0x14f42a084170baa 0x2f1400188490a7e 0x29b46de40039e4a 0x203c5348830963b)) (q (w 0x3c546524dbd8296 0x9cc14b8a7d14da 0x38c06e8888994b 0x387c4968b589d17) (w 0x3416682851c9e4b 0x1c4c1d04f278a5a 0x3cae71e88649e53 0x259415f81991639))) (q (q (w 0x23024b2c27311a2 0xd0445b873b15ca 0x66459f82bf0196 0x29a414b815314da) (w 0xc1398dbf12ca 0x2c762998e1292cb 0x3292796c5330bd5 0x22aa652c0031b7a)) (q (w 0x234c4b28f2f88ee 0x29b40cc82bf0682 0x25961398987052e 0x139c2e880bb06b5) (w 0x114429a85ea930f 0x3cce1e5874a9e63 0xcfc78a8a6d0411 0x67c74582c50413))))) (q (q (q (q (w 0x329406180c51112 0x2cd279ac0031062 0x1214467829714fa 0x203441882731d16) (w 0x75a406c0031006 0x275418881991e1e 0x20c41398e8b1326 0x75e0018485119e)) (q (w 0x3c545a1898915d5 0xcdc063816b0162 0x9cc0eb8ba51326 0x200c24288cf1062) (w 0x2c679a880d0006 0x29b40cc8209057d 0x13fc3a941d784e6 0x183c1af83670a96))) (q (q (w 0x1cf449b88f70852 0x2b9441384171c3e 0x3c2f884770f26 0xa4c0eb883502a2) (w 0x30c06582f30632 0x33d43c64293818a 0x3c543a982bf0342 0x9cc0a9841701c6)) (q (w 0x2a447688abf02d6 0x329406180c50526 0x53410442938162 0x9cc1498a990586) (w 0x36f44b242098162 0x66451342938006 0xd741ad82bf0ba2 0x5ac0718f150eca)))) (q (q (q (w 0x30c13981d71522 0xd0c6dc41d7818a 0x2d420ebc1d71072 0x29b43b28a9102d6) (w 0x2cfc161814d033e 0xa4c06180c503ae 0x75e05882730412 0x8261398a7d1e29)) (q (w 0x6640d08959130d 0x5c410487ed057e 0x9cc6df8a69052e 0x381478a42098162) (w 0x3c943fe4293857a 0x289215ec7ff0196 0xaf4299850113e2 0x391a15ec417090a))) (q (q (w 0x201423c88a90c9e 0x6640d089d5057a 0xc414982bf0306 0x31c4ba8171004a) (w 0x9cc14f8209015e 0x3b9a104c1d70162 0x8240098009018e 0x193c6e6420983ae)) (q (w 0x121423b87fb0527 0x11e414988a8857b 0x174215ec2bd100a 0x5ac27380b51686) (w 0x25d45488ed1018e 0x5344fb82bd13aa 0x8240398b3f0586 0x2c60eb80b104e6)))))) (q (q (q (q (q (w 0x75e1ae835b0ba1 0x2162104c4df195d 0x20c08742bd88ee 0x14d412b811c866f) (w 0x11dc1498858901b 0x218c795800310c6 0x1142058c0030162 0x39ac0ef42938c96)) (q (w 0x90c1f781fb04ba 0xb1429688fb0fb2 0x256616182790b9a 0x179a4b2c47710c9) (w 0x5bc54d49878a5a 0xb3416488629313 0x1352058c0030162 0x19c3f345a58b4a))) (q (q (w 0x29f662786e093e3 0x350c4704a9b882e 0x54c4c14abf8926 0x15ec28d4aeb852a) (w 0x23ac770851e966b 0x13d445e876b0af6 0x16940ec81530e76 0xd9c001841709ae)) (q (w 0xc4188a6d04ae 0x2e966c684288b4b 0x16fc0c185a515d5 0x2a6c15482ad04ca) (w 0x114c06a84db0916 0xcbc20b842b06ce 0x169600188770276 0x229c55fc0d5157d)))) (q (q (q (w 0xc05888770b4a 0x2bae24288028b4b 0x39922d2c0030b4a 0xc652c8d10856) (w 0x7ec5138b7c995f 0x16962d28cae96fb 0x23f2657c41109b9 0x276620b842913b2)) (q (w 0xc6a1c477114d 0x33ce6798d069b1b 0x2baa2d2c5a51b19 0x32ba2d2c5a50006) (w 0x12bc6354caf8c9a 0x12bc3e84c6b8bfa 0x19346358dce9b73 0x4ec4678319151e))) (q (q (w 0x3bfa635c8a70856 0x1041564dbd895e 0x29ac478832f01ae 0xf8c1b686831c36) (w 0x1b7c72589d901de 0x31ac401848308e2 0xc43b80d50006 0x31ae25b87d08083)) (q (w 0x36fe2498d0f11c1 0x18fc23c89711005 0xd9c4ec4e058bf6 0x36fc70288d09cd7) (w 0x233c43b804101aa 0xbcc62c40418006 0x2c42d280409c0b 0x23442588c7a8083))))) (q (q (q (q (w 0x8ec45e8b33065e 0x7640c18069047e 0x29b4187831504ae 0x11444445a59062) (w 0x3c3c06181e103b2 0x16946e4829d11ba 0x16960b988310a62 0x1a2c599c9fd198d)) (q (w 0x31ee37086e7126e 0x21dc20b85a515d5 0x35400188a71166 0x2c423b800310ee) (w 0x31ec15445a58082 0x254413288d1065e 0x33026e4c319052a 0x14c427d4ee18c9a))) (q (q (w 0x3a541544f2b8aaa 0xcbc24e4e059c0a 0x11c436887511c0a 0x31ec72583e30906) (w 0x13046e488030dbe 0x233c459817310ee 0x11e440146d18006 0x36fc46888111b93)) (q (w 0x229c00188cf1166 0x35400188770da2 0xc43b80410b4a 0x24c45e40418162) (w 0x24e245837706fa 0x169629a864f0bd9 0x13ea368ca6d16f9 0x381627e88119c1a)))) (q (q (q (w 0x3a56312856b0a35 0x37de020864f1bed 0x2b8279ac18303b9 0x24b46f44ae18a6a) (w 0x10ac6fb8f30925b 0x15ac52440418082 0x29261be8de9073a 0x13f427d80311c19)) (q (w 0xe140c882ae9bef 0x383619888de855f 0xa7413a816b03f5 0x341a798ca6d052e) (w 0x3546df4f3786ee 0x21a45828e1e9e73 0x54c79a4b0590ba 0x1cee20b873b1e4a))) (q (q (w 0x1cec79acae510b9 0x2c442980d50a6a 0x1cee020800310c6 0x1cec02a8ae51609) (w 0x2c442980d510b2 0xc431885b14b2 0x219423b84170082 0x197c742473b8082)) (q (w 0x217458282af00c2 0x2a6c06b80d5082e 0x2b9454dc32f09b6 0x2c7443380b110a6) (w 0x2c16020800310c6 0x1d146dd86e9171d 0x35420b8e1f055e 0x126424b8b051e6a))))))) (q (q (q (q (q (q (w 0x214c432832f09b6 0x218c58e88670162 0x15a4020873b0006 0x218c215873b0a66) (w 0x218c68480410006 0x21da020c0410006 0xb3c00180b11cd6 0x13c4cd42af8082)) (q (w 0x1f4428f80ff051a 0x4ec20285970816 0xb3c15788b28e77 0x3b22157c0030082) (w 0x266e70d83791ab2 0x2c164ec8e4f0dbd 0x105c4cd4b1d88de 0x31ec5c78b1c9337))) (q (q (w 0xc167887701aa 0x386c1f186b2963b 0x35420b8b1d065e 0x120400182cf10ee) (w 0x136c65246b388de 0x229c43b8aeb0d66 0x3ca359c003059e 0x11dc3594a939526)) (q (w 0x31ec5c78b048d67 0x392c582c45901aa 0x23442fd8dde963b 0x233c58e8327065e) (w 0x392a58ec003114e 0x2df40f986df0126 0x200c18c86170ac6 0x23442fd883108f2)))) (q (q (q (w 0x2c7400180d51b7e 0x21dc15786b3119e 0xc02080b1059e 0x24e62e80f28083) (w 0x216a157c13f1a35 0x10405888531cd6 0x2ba44758f368d67 0x266c2148a9b0e5e)) (q (w 0x266e0018863082e 0x36ec24c8bdb1719 0x1a343be80f100b2 0x393c68387450e82) (w 0x13a406a84171336 0xaa42df8e4b0306 0x35463d8b8f055a 0x1b7a4cdc46f0902))) (q (q (w 0x1f544818e1b06f2 0xcbc433813b1772 0x121423787f31336 0x216406a84170902) (w 0x12c46958b709207 0x221c43389170ac6 0x192c06a880f160a 0x214c359890310ca)) (q (w 0x10443188590162 0x17ec57b499b8006 0xc9c19788671537 0x240c432864b1336) (w 0x1acc42c80b110a6 0x1ace001804110c6 0x1792481ca890745 0x11dc432863d0a6a))))) (q (q (q (q (w 0x3543598dbf10ce 0x10443180b110a6 0x1acc26084510006 0x323c5b840418856) (w 0x1ace299898c8163 0x1f524cdc4bf18d5 0x1a459a4b0580ce 0x2c762e285ff03f6)) (q (w 0x1ba43be8e770551 0x2df670f87450e82 0x2e3620b891f1c3d 0x1cec26a4c5d86ce) (w 0x1cee39e88e10916 0x99c1978a7d0551 0x132c39d4a7d882e 0x29f443b81a108a6))) (q (q (w 0x317445e813b0a56 0x121440183670856 0x1cee32388d10602 0x504635c3311e19) (w 0x19c41458e8f02c2 0x10a437f87c70e72 0x1cec0698c8f8996 0x17c4180841706ce)) (q (w 0xc020864711a2 0xc46780031166 0x34c02c80f08e77 0xd9c2658c8f0d0a) (w 0x35662f88ca5882e 0x25626efc56b0a3d 0x29542144e778342 0xa0c3974a5596e6)))) (q (q (q (w 0x1cea141c4291306 0xcbc4b0473b8c9e 0x2b0c1af8cc49d0b 0x75418088f7143a) (w 0xc043a2873d0ce2 0xfe450e89d283ab 0x122c24c84d51b76 0x387c6e5843101a6)) (q (w 0x10c24e9c41706fa 0x390c1bb85971b62 0x4ec4e988bd1bb6 0x23442f8853103aa) (w 0x11bc180873b082e 0x233c02084851006 0x191c21584530006 0x2426484828693a7))) (q (q (w 0x27f45358e1f0dd9 0xd8424c84970e3a 0x29f444386e10dce 0x17c413384170552) (w 0x29f606a86ed865e 0x10d447083791c35 0x120423786d311d6 0x29f406a8417050e)) (q (w 0x13a418082670982 0x331600188770082 0x23ac3458737198d 0x23a4663c6d30db6) (w 0x233c4e98cc49b63 0x3c9a39dc73b0006 0x1ccc56149d38342 0x13ec1af854b0852)))))) (q (q (q (q (q (w 0x199c3e4473389fa 0x212e42582c08ccf 0x287261ac3271869 0x3546d84cc5803e) (w 0x1cee327873a9b63 0x60c0d08b591179 0xc6a188ce9e1b 0x13ac3074f358e76)) (q (w 0x25dc47b871d050a 0xb1431788fa89d7 0x22aa317c1a11b5e 0x10439d83011ab2) (w 0x2d126accf350c86 0xd9c4c04cfb99f6 0x1cec6ac889e9e6f 0x24b446a4d5988ee))) (q (q (w 0x18be296862e925b 0x356420b80cb14a9 0xd9c48f88d494ab 0x39dc24988bf082e) (w 0x22d441a842b11a6 0xb3439d8d591152 0x142a48fca551e6a 0x190c48f4a55885e)) (q (w 0x3a3c4af491f9e6a 0xf8c194832d12ee 0x392c47a86850796 0x35447e89d90dbe) (w 0x11a445a891f10f2 0x1cec6ac88a90082 0x3bd42df8286923f 0x287439c87790ce2)))) (q (q (q (w 0x28546694d598852 0x1cec79a891f0a66 0x1cec6d8886c9e6b 0x3cee79a80410602) (w 0x3cea79ec1830555 0x38c3b04f3b88ee 0x11d40cb4f3f81ba 0x36fc47a86830652)) (q (w 0x35447e86df08d2 0x22a479a887904ce 0x105c48f84e91e76 0x257a0cbc73b0082) (w 0x10a239dc48108de 0x13442a844ed89da 0xaa427586e089a3 0x17c418084170dda))) (q (q (w 0xdc2275c32f04ce 0x102c3e846ed8816 0x137426b8147094a 0xcfc163414788a6) (w 0x51e09d8146923f 0x10ac45384851006 0x11dc00188cf032e 0x137279ac003119e)) (q (w 0x4ac0504f3b8816 0x274e07189d29e83 0x3d0e0cb8dcd1e69 0x3562570cae11e69) (w 0x12646dd8eb90d4e 0x387c6e5843101a6 0x1040d9841706fa 0xddc65f4d5988de))))) (q (q (q (q (w 0x2cd4793851d1d26 0x1ccc0e285350856 0x7546ac887109ca 0xc046528a7d10de) (w 0x1042f88535082e 0x7567a18f3515c2 0x36c2275c0d509d5 0x754399c87b0602)) (q (w 0x3aca0eac0411e86 0x19dc4954a7d86ee 0x26042a58a4910e2 0x344438987790b7e) (w 0x105c4378a5f0996 0x29f443849819026 0x105c6988e1f086a 0x137c3bc8dd69493))) (q (q (w 0x13ec438856b143a 0x156433b85ad06be 0x2dc412e8eeb02de 0x204c52480cb1a2a) (w 0x373429a84b11302 0x1040cb8f351b62 0x341c78888e08cef 0x19da4c0c6d311d6)) (q (w 0x7560ea80410602 0x36c433bc4850fe9 0x7546e6813b0602 0x75679a81970082) (w 0xcb41b083791cf5 0x23d44ec86df1c96 0x3546d882fd05ea 0x1040ea8dcd10f2)))) (q (q (q (w 0x32b20eacf35032e 0x12c46ad4a498a66 0x35420b898094fb 0x261e16689869303) (w 0x21b4275898111d1 0x754020830108ee 0x39ac72344eb9e86 0x26062758f35032e)) (q (w 0xbf417a832d0a85 0x36c447a83e3091a 0x123606a86df1c96 0x260445a8a4910f2) (w 0x1040ea84eb1152 0x21ea0cbcf35032e 0x39720eac87107d6 0x5340ec44eb8d4e))) (q (q (w 0xddc6ef45438296 0x2b862e289889303 0x244421487470869 0x1b9c4bb893713fa) (w 0x99c20b82a90dc2 0x16ec1418c8e8e8f 0x3bdc07842838b7e 0x323e06986850e7a)) (q (w 0xc0cb864d114d 0x10a41b68da2994b 0x33a43424cbf882e 0x124c31f88d09a2b) (w 0x34c60018197194a 0x368a6acc3670505 0x32fc39c867118f2 0x1d647588aae997f))))))))) (q (q (q (q (q (q (q (q (w 0x2e5c397893711d6 0x37cc00188d1197e 0x329469881970c7e 0x37cc0698d590082) (w 0x65c20b863f11a2 0x356600180411a62 0x3d455783990989 0x24dc34688eb0eb2)) (q (w 0xb1a6d1c7390e5e 0x3c546ee85cd0332 0x10a41af8eeb09f2 0x14c42aa88d11b46) (w 0x200c41884170c7e 0x21dc06588b308f2 0x32946ac8df301aa 0x329600181971a62))) (q (q (w 0xc9c6d785cd16c9 0xddc1be82c5117a 0x267448684311e1a 0xd9c214872f11d6) (w 0x3b4a5b2c8d1082e 0xcbc3a34d318652 0x17147954747892e 0xd1431b4d599dc2)) (q (w 0x17ec41886150626 0x18442b0899a9b9b 0x39fa6e6c5fb1b9a 0x51a6efc42b0916) (w 0xc4538ca50856 0x102c22984dc828f 0x36f425287d11c8f 0x28da6e7c42b1b9e)))) (q (q (q (w 0xbfc1b38a1d00ce 0x373c09e87e7146f 0x1044538ca5032e 0x373e00181471006) (w 0x1cd465f8a891ca5 0x105c1b384290506 0xa0e2498df301a6 0x173413c8b3503f5)) (q (w 0x10265fcf15058e 0x242a141cdcf0506 0x2ed44cd890b8ab6 0x32940cb828311a2) (w 0x2d82141c00310ee 0x3afc2fe84050816 0xa047708d590fee 0x229c0cb88b3194a))) (q (q (w 0xc0208283028e 0x124c5da88d0828f 0x368c54e47f78916 0x373446884171d7e) (w 0x51c6e487f71166 0x65c00188770506 0xf8c7994147994a 0x266e6ef88a68507)) (q (w 0x99c48886d511f9 0x200c4cd8e4a953b 0xbf4474499b953a 0xca419689770d86) (w 0x124447a868514ce 0x354725899b01de 0x1046528003028e 0x51c3248196828f))))) (q (q (q (q (w 0x2d8606a87469337 0x39da5dac4010745 0xc4c6344ca5859a 0x14d465688709b47) (w 0x373e29685e49b9b 0x10a41af8ebb14bd 0x346a6efc977126e 0x19c3eb8e53827a)) (q (w 0x33c2178dbb0742 0x1a143898c8f01de 0x14d4656886d1bbe 0x266c0cb8147082e) (w 0x10424b84990916 0x65c304804116c2 0xde4241887c96c3 0x1a1407a80610862))) (q (q (w 0x105c7258ddf0e7a 0x20a46d187f508e2 0x377c39e843106ee 0x3734656886d1026) (w 0x368e72584170a6a 0x1cf471e8ddf10d9 0x392c6d1837d0862 0x65c020841716c2)) (q (w 0x28325b0c99b028e 0x51c4cd842b0a6a 0x17a25b0cb610982 0x26d44504da3859a) (w 0x37926e6c9871182 0x17ec6efcaf91d86 0x21ec409886d10e2 0x1de43548ef49cbb)))) (q (q (q (w 0x313c06780d30cba 0xd9c2708c5d02c2 0x1aa61be841719ea 0x21ec43684b11cb9) (w 0x379457b4dcd9b9a 0x21b42fd8e5d9a56 0x3adc524887b1026 0x1040d98dcd0d52)) (q (w 0x2d844cd8197028e 0xb3429688709b9b 0x10ac22885e90bca 0x14cc2f245e98982) (w 0x11446d186a910de 0x10ac6e684c10bd2 0x266c0a380410366 0x13f41af89d88bd3))) (q (q (w 0x256c30a81530b8a 0x22dc66382f30a66 0x368e06a8e6b1b62 0x10a422c82831a0d) (w 0x1b84373893713fa 0x368c57c83271cc6 0x392c54e848b091a 0x10420b8b610bd2)) (q (w 0x266c0a381970c12 0x3bd41fe84ea832f 0x1cf43bc839d11aa 0x3caa141cce90e26) (w 0x141b844eb8296 0x266e51784328bd3 0x28be0ad836712fd 0x2d861f683e909b1)))))) (q (q (q (q (q (w 0x3736294852f1159 0x17ec31a83f315f1 0x2a243be8d649cef 0x138439e87410eda) (w 0x216442d8a5913c2 0x35961be84171076 0xb0a73dcc7517d5 0x260a73fc1af015e)) (q (w 0x3c2517ca2f0b7e 0x1d144ad868d036e 0x99c4708cc71336 0x23824cdc41701aa) (w 0x60c5744eb1820a 0x187c3414eb386ee 0x5540db86c301e2 0xccc19a82ab12b6))) (q (q (w 0x99c4b08c7b198e 0x28ba30fc41701aa 0x266a4b0c15b06ce 0x41470f461f8c3e) (w 0x62c06a8f249337 0xa2a663c85d10a6 0x3cdc4574eb78ce2 0x3b4e2fe86149d87)) (q (w 0x16ca77bca9503f5 0x13428e4f0d8af2 0x3c962c2851a9e23 0x1b94334877d1721) (w 0x140445946e582b6 0x256c78b88e89723 0x1eaa799c6991e4f 0x1b541454f359d6e)))) (q (q (q (w 0x3d0e13085b49e6f 0x3c927a2c0cb026d 0x16d2792c1fb00d2 0xf0c0fd4f478ab6) (w 0x17fc66d857b0af2 0x156c2ae85c50bfa 0x3d2e2ae81fa9e93 0x17142ff8c3d0c32)) (q (w 0x3d2430a4f4d8c2a 0x8442d64f498c32 0x96456e4f4f8aba 0x32fc071828c95bb) (w 0x4ec0d38dbd0a3e 0x8fc5164f518626 0x28b60fd8f15058e 0x1b9619786e51ce9))) (q (q (w 0xc4c18d857f1bc1 0x3d564a785669ea7 0x25561978955069e 0x16d26f0c58d1bc1) (w 0x3d5e6e984fb041e 0x3d666e9820f09f5 0x37824c0c1831301 0x17ec3088de18aba)) (q (w 0x105c4b08823116e 0x117c2134f5b8c92 0x38a4009814f0ba2 0x17ec324858d1bc2) (w 0x13047ad8a0c8b1b 0x29ea7adc42b0c92 0x3d7631386230656 0x16dc2fb8a7b1bad))))) (q (q (q (q (w 0x1df43e58ea71eba 0x27f423a84690ce2 0x373446a87450e82 0x3d6c249841712c2) (w 0x10ac32484c1141a 0x219c2c689169baf 0x139c6eb885d1aca 0x18242158a0d0a52)) (q (w 0x3bc2273c4c10c92 0x105c4b0458d867a 0x22bc246886e922f 0x14a47a44961922e) (w 0x24bc4338d6510ba 0x1482497c4c10c92 0x35961fc854b06ee 0x8ec56d85ad181e))) (q (q (w 0x3d3c17181fb046a 0x1ddc2bb880909be 0x331a6ebc6490a52 0x219a663c85b082e) (w 0x24bc6638dd71e72 0x203c42d8a5910a6 0x7ea273c4e712c2 0x17142ff892f987a)) (q (w 0x28b4065899a92c3 0x17244118961115a 0x6941c94a2d8bfe 0x167c26982470a52) (w 0x160404683f7145a 0x7ec78a8405095e 0x17fc2ae855b17f6 0x1ac30a86190bfa)))) (q (q (q (w 0x105c48b8823113e 0x15ec7a8408d8c92 0x3c6a1c9c3130636 0x105c21a843101a6) (w 0xa1c135859f9c9e 0x1a14341897711d6 0x35c2516c47101ea 0x2fec2ad81490816)) (q (w 0xf043a6848908ae 0x10ac1c988ad1336 0x36f441183130c12 0x331e44f87fd0276) (w 0x395c26e85e30581 0x115c5fd855b0816 0x32c1e0874d0912 0x36f46638dcd1336))) (q (q (w 0x1ff4189813b067e 0x10a41e58369145a 0x385445b806b1466 0x245c4578823113e) (w 0x182420b808d05e6 0x192470a408d8c92 0x1d3430f88b68e9b 0x245c457886f113e)) (q (w 0x2c2a046c4e7011a 0x236046806b1466 0x13e427d8d870285 0x15543248b230b8a) (w 0x3c5409a44e78a5e 0x2364b4808c8c3f 0xdf462e84e10505 0x13045068529108e))))))) (q (q (q (q (q (q (w 0x212432484170856 0x18aa141c29f06ce 0x21d4245834b044a 0x19740a0813d1a36) (w 0x16ec13581610fa6 0x1fc4688828b146e 0x10ac7a6839305e6 0x2434382880b1092)) (q (w 0x323c3388e8f0e5e 0x182439c8ebd10a2 0xd9c2148937053e 0x1aa44238529082e) (w 0x192414f82831086 0xa0c735883c8507 0x25a442242839076 0x2572046c08d0506))) (q (q (w 0x374c141c4fb042a 0xe4e2aa852309ca 0x18ae48b895d1165 0x1cf2354c72310c5) (w 0xd7c354474d943a 0x23543a286710e9a 0x22f445384170fee 0x22cc1c9862b05e6)) (q (w 0x234431884d122e 0x1d366d888768d53 0x213431582f30d52 0x1f1a354c08d10c6) (w 0x16bc2b586ef189e 0xd7c0198371079e 0x13e427d8f590636 0x105c29184e51ba6)))) (q (q (q (w 0x28f23fbc4930aaa 0x124c753847508d2 0x1bbc2b6856f145b 0x1f2c3a286710aaa) (w 0x1fdc45e88d513fa 0x245c45984791006 0x124c4618863109a 0x229c354863f11a2)) (q (w 0x255a51bc417011a 0x87c51682870b76 0x1f2c51b82f30626 0x23543a289fd0ce2) (w 0x11e440187f7117a 0x1aa431f88d10926 0x20c44618417114e 0x218c42689171166))) (q (q (w 0x193431546a9811a 0x116424c874a8c57 0x3aec36988eb0862 0x182420b835f06c2) (w 0x19c444547f78982 0x10a45a4873900b6 0x22f41be84170fee 0x23442e28dd30a46)) (q (w 0xc4c4918cc1043e 0x20c446181090636 0x193448b88b30aaa 0x2134354862b05e6) (w 0x337202dc08d10c6 0x18c0c647f78a46 0x9ac134850b1692 0x34441be87790b7e))))) (q (q (q (q (w 0x1fdc1af88bd143a 0xc740fe821516de 0x230c20b8cc10bfe 0x193448b88b30aaa) (w 0x16c431862b05e6 0x16e046884d0d52 0x302a031cd2b1e0d 0x197477e408d80ca)) (q (w 0x18ae2b08610863b 0x247a354c26912bd 0x1ac520488b834e 0x248e0c18a38922f) (w 0x24f2141c5630505 0x118c2134a2d9eaa 0x27e41788463817e 0xd7c50e4a3784f2))) (q (q (w 0x290649f8286947b 0x116a5b7c4b31c41 0xb24039445b8c16 0x30863208c2080e7) (w 0x2ee20a4c64d0291 0x5442754bb9827a 0x309e25e8c2689d7 0x3b2a5f6c20517d9)) (q (w 0xb343174c4f8c12 0x323e7738f308c5f 0x3782663c63f1ea5 0x3b9c4fb459b8b36) (w 0x33760c78dd093ef 0x296a609c5c91825 0xc644b14a5b97de 0x346e1658db29a23)))) (q (q (q (w 0x1ac6fa4d2b80b6 0x10a439c868d1ae3 0x21ec6c3c41710fe 0x14645e484e69ba3) (w 0x23ac683837715d2 0x13942928d710d06 0x2f2620b887b1ba2 0x249a6e8c4511a91)) (q (w 0x204c4378a5f1bae 0x122c68e49278c7a 0x17ec03580d51d62 0x1dda493c63d124e) (w 0x2f244938dd789ca 0x11444ea8950924f 0x13946a68cb10b0a 0x18f473588450a4a))) (q (q (w 0x249c41e88511016 0x161602d842b1a56 0x33aa493c0cb167d 0xb2c31e8b3d0686) (w 0x6dc6734b3d84e6 0x169c67a8b490e5e 0xdf420b88b710fe 0x6dc1658ce4836f)) (q (w 0x16c59e88c110a2 0x370c43d41b78b0a 0x2cf620b88c110a2 0x38a457c82431bc9) (w 0x17ec4138e4b0916 0x23c45584bc98c7a 0x3bc245868315f2 0x18f40c580d51c96)))))) (q (q (q (q (q (w 0xcf463e4ab19792 0x310c72e886c867b 0x2ac4409863d0bf6 0x105c39885a69563) (w 0x2ac65588b3c8e63 0x211c41e837d0dbd 0x16c2c281b71562 0x16160bc8f14836f)) (q (w 0x39fa558c3191601 0x31cc06381ed001a 0x9cc1658975052e 0x27544938ba4967b) (w 0x28946e6882706ce 0x249e1658db30c92 0x2cfc161814d13a9 0x2cf4493899b0196))) (q (q (w 0x9cc6d98ce51562 0x249e32484170596 0x1ac4378a330b4d 0x139c14787f69467) (w 0x36cc5198ba58aaa 0x2d2652f8b489467 0x2f2627d85c50c21 0x1554273852f051e)) (q (w 0x21c41be8b4919ca 0x105c32489271466 0x2ba445c492780d6 0x10a41bb8e4f115e) (w 0xab406b8d070306 0x24dc47888eb0b4e 0x3ac43428683092e 0xcbc06a8d711b86)))) (q (q (q (w 0x35e20b806b124e 0x249e06b8d1b1079 0x24dc67285a71089 0x105c24988d50e7a) (w 0xc5c78a82be9467 0x2ac43988b3d0306 0x9cc165880b108a 0x210c672864b108e)) (q (w 0xb2c49388471466 0x2112493c0d7107a 0x35c6d98e6b174a 0x1b7c4934a33924e) (w 0x35c519884706fa 0x123206bc05b036e 0x219a0dbc2671d4a 0x123445546df9b46))) (q (q (w 0x123631e88cb10ce 0x1020dbc417036d 0x1a0c0db892790be 0x37920dbc0d501de) (w 0x122c519caf9068a 0x22ac40f8e4b0bf6 0x3d2a0dbc48d036e 0xc4c30a86190bfe)) (q (w 0x2ac61b88500891b 0x1ba42a0853f0e3d 0x99c7258e630e8e 0x3546df832f082e) (w 0x2cf643981968e8f 0x36a45a4c8cb032d 0x14fc7614ba5859a 0x2924621c1970a76))))) (q (q (q (q (w 0x2cf45d284510c96 0x65a59ec4170856 0x169c39a8771183a 0x20023b8c41706ce) (w 0x20ac42f8a9d00c6 0x6dc32586df032e 0x22bc0cb4063967a 0x18e03180d6836f)) (q (w 0x334a36fc4111e85 0x65c4398cad0526 0x14cc6214a9d8856 0x1d1c4934b3d882e) (w 0x18c59e8609153a 0xa4c2f5406381ae 0x6da149c2cf0d66 0x2cf421582930ee2))) (q (q (w 0xb1a031c0d700c6 0x12946dc40d78b92 0xa4e2e28616836f 0x18c461814700b5) (w 0x1cbc0658cd680b7 0x1d1e20b85a716ca 0x258478a8a3703f5 0x13944458e0313aa)) (q (w 0x22f4291877184e6 0x169c46a88b3153b 0x1a14341893711d6 0x105c215806b01ea) (w 0x124c43b805b1062 0x124c6f980cb00c6 0x2cf603188d1114e 0x22cc76883191b91)))) (q (q (q (w 0x18c46884930e8e 0x2cf4426805b0592 0x1d1e0318877114e 0x51a59eca4b1099) (w 0x2cf403181479186 0x105c2d387390d1a 0x32c54e4b6580c6 0x105c215843311aa)) (q (w 0x167c1d04a9d9062 0x2e96035837d1b96 0x5f42918e8b0ee1 0x125c5d288bd0fee) (w 0x1a244758a89153a 0x10ac4268b3d0d06 0x234402d88311186 0x2d94459855510ee))) (q (q (w 0x5cc6ac477180c6 0x16c5b288b30ee2 0x293a3a3c74700c6 0x221a3b8cf15166e) (w 0x1d1c46880d5065e 0x167c4ec488780c6 0x1a0c47888eb171e 0x230c443849711fa)) (q (w 0x18c4688747065e 0x1d1e644850a8b3f 0x17ec2a7833d1011 0x369c459433d8c7e) (w 0x23543a0877d16b2 0x105c19e88bd0316 0x167c61b88771062 0x22ca2a7c06300b6)))))))) (q (q (q (q (q (q (w 0x22f40c587311dde 0x20c42a7848b1a3a 0x30dc43b863f0bf6 0x16e031805b0b3e) (w 0x18c02d81471099 0x18e4d9868280b7 0xd3a0a3c0ff0261 0x16fc332454f945a)) (q (w 0x2a4a2cfc0d519e6 0x3abc37a473180ca 0x14942c18cb08e83 0x2734156477d89ca) (w 0x26ce20384d8910f 0xcbc2b78b7f1889 0x28b63248d4893b3 0xcec2ae8f4f0c25))) (q (q (w 0x17ec31f88090aee 0x2a761e783709527 0x1fda02dc00300b5 0x3c9259bc4e51baa) (w 0x119a59ecf0f1426 0xc9c3144b65820e 0x147c2e6856b058e 0x10cc1bb80cb0a3a)) (q (w 0x124c475890d13c2 0x3d41cb89e08867 0x1eac3cf868d11d6 0x266620b85d91332) (w 0x27864ea8b9903f5 0x54441c85770a35 0x2c1ae4b7f829a 0x18525ccc011002a)))) (q (q (q (w 0x56c5594ba58b8a 0x2fe452d4ab380d6 0x107c0678dfa986f 0xa2c0b081409887) (w 0x25dc3d64cad9d1e 0x32c643a834e8f5b 0x265a66bc24b12bd 0x22c09a4ce78662)) (q (w 0x3c4c4ac4ceb895e 0x25660d08503059a 0x1a22679c23503f5 0x3aa41a749039206) (w 0xbfc143826501de 0x147c47d871699eb 0x238c31183270ad6 0x23ac24984330b72))) (q (q (w 0x5446f24433921a 0xd643ec47178b8a 0xc0c3604d1b86ba 0x12c46ef4d2b85ee) (w 0x3a626acc5fb0c82 0x342c2ec856b1cfa 0x23c445280d5121a 0x3a9433748a581aa)) (q (w 0x65471f86a5083e 0x6c2a3820705b6 0xaac6fa88e9044e 0x1a3433888eb1cc6) (w 0x17643d5879f0dd2 0xb6e06a826712d6 0xbf414581ff06a9 0x368e24687f48a8f))))) (q (q (q (q (w 0x36a62e285ef1d29 0x10ca6dcc1a70919 0x5346dc4dc38342 0x370e2958dc29b73) (w 0x34c02c837f11cd 0x343c4e689ae86ff 0x26be249832f1abe 0xd541a7832b1871)) (q (w 0x343e0808014939b 0x2f926eaccc712f1 0x2f9671c84c508da 0x30c26efc0870139) (w 0x24fc3574c318d86 0x1abe13386ae927f 0x1a0c4bb88eb1211 0x2cda484c0ef0d0a))) (q (q (w 0x37862aa8b378a46 0x3d2481c90301e9 0x37ee17f8df59e6e 0xe8a70ac0670fad) (w 0x16f43a34a8b9516 0x14723a3c6650556 0x1a0c0774e219e7a 0x5443bb88269c53)) (q (w 0x167c2e08746904f 0x1d1e697828a8b3f 0x7ea71fc4a31a39 0x17fc4c48f0f1b2a) (w 0x365629885550b8a 0x62c1be80d50b3d 0x392e0ad8dfa8b3f 0x25744b485c51ac1)))) (q (q (q (w 0x14bc2aa8cc119ca 0x397614f82d09ac3 0x278273ec3c306b5 0x286419d49e19c0e) (w 0x39466958e509c0f 0xcb473fc24b06a5 0x300a728ce511d2b 0xcc473f4eb189c2)) (q (w 0x3aee1be8a569cff 0x3af61fc82490b61 0x3aea12cc25903f5 0xaec2624ec386be) (w 0x232a15dc90d11d6 0xfec2624ecb97de 0xc0c12783549dcf 0x188c11785729ddf))) (q (q (w 0x3c1e1e080f29de3 0x3c4e46588091171 0x3cc629e8de91171 0x2d64367822b1941) (w 0x38825accf311bd2 0x141a650c377085e 0x13e2216c5bd085a 0x16b2710c3d1079e)) (q (w 0xbfc79a4f318b16 0x38c1634f358bb2 0x317e0308c5e9e6f 0x386279ecca70fa9) (w 0x372c0f8441f883e 0x1841d041f186fa 0x386c3a7865506ca 0x107429e83e7093a)))))) (q (q (q (q (q (w 0x3646838aa3086e 0x372c1be899d01aa 0x2ad432a40d991d6 0x34c65643658d4a) (w 0x1464563851a883b 0x13ce27986f4893b 0x82452c32f1149 0x6a479b4aa382ba)) (q (w 0x2b1e193883e956b 0x7c270cc0d5135d 0x1b1a0f8c8eb133a 0xaa279bc2550cd6) (w 0x10b62e0842d1912 0x20f2644c32b12bd 0x231a7a1c851065e 0x3c4e7898f4988ee))) (q (q (w 0x22bc76382b514c9 0xc1c42f88011daa 0x231c5d7833b1586 0x15dc3238c850c72) (w 0x22e42a0882b0a76 0x1362763c8cb0952 0x23dc7634f4b827e 0x3b1e2ee87a10eda)) (q (w 0x3b1c45183431e25 0x3b1e43988951196 0x14b4166862f0bcd 0x3c4e2948c988c5f) (w 0x260e36c85c11305 0x22ba7a6c15b06ce 0x18bc4248f4d1bae 0x18be46588730a7e)))) (q (q (q (w 0x18ba6a8c44f1aa1 0xfaa317c87301ce 0x21cc317885f0596 0x230a317c8cb112a) (w 0x18be45c862f1d8e 0x2d1a3d1c7a30bad 0x10ec4d14ec781ce 0xddc0c186ac8877)) (q (w 0x1e7c4ce85070a12 0x21cc29f853d0bb6 0x39c43949a38952 0x231a7a8c8951e9f) (w 0x2004501847f062e 0x20ac5a88a6502f2 0x1e8447b8ac296a3 0x150429d88c70bb2))) (q (q (w 0x158c18986129ea7 0xcec1a088010c62 0x10ec1628cf5089a 0x141c28483770306) (w 0x1c143468671133a 0x17ec2ec87ab0f3e 0x20ac5a8885f1ea6 0x10ee465853f0a7a)) (q (w 0x26744248f1f1261 0x176c5ec879f02b6 0x30925a8c8730a76 0x217c13982c30306) (w 0x3d4421d88af16a2 0x268c45188730a7a 0x10ee44a88cb0c5e 0x14241bb81831999))))) (q (q (q (q (w 0x17643cf899d0a0e 0x10ec073853f0a7a 0x10ee317889510e6 0x21cc23b8e3d118d) (w 0x3d3467088ae9347 0x232c29f89a31092 0x2d742cd89449347 0x28ec42f459b944a)) (q (w 0x230c65d88a31346 0x232c44a88730876 0x158c18d89448877 0x2c00a872c928b) (w 0x39dc25989a38022 0x18ac4a2833b1a72 0x3d3445784791002 0x17ec321853f1056))) (q (q (w 0x212442f8477118e 0x217a4a2c2cd0596 0xbcc6164b519586 0x22ba5ecc8cb1e92) (w 0x13141ca8cc117c6 0xc9c31f8bc70916 0x14ec2838bd9107e 0x3d242fd853f0a7a)) (q (w 0x1e7c4ce87a10eda 0x230c2ec87a90ebe 0x21cc44a88cb128a 0x37921cac43b0c5e) (w 0x12a457c85fb1056 0x60c6d08e2a928b 0x2674283850906ee 0x113c46185db0f3e)))) (q (q (q (w 0x228c439853f0a7a 0x2be41a0894497b3 0x230a4a2c4a90c82 0x14fc29e82cb1a52) (w 0x217c4a98ac2984b 0xddc4a288c7184a 0x150429d8bd9165a 0x21cc451853f0a7a)) (q (w 0x225421d83951e9e 0x217a1cac62f1196 0x14f4611443b8602 0x329c3f1462f8a7e) (w 0x17643d5868d027a 0x2254269844f1186 0x251677f84050c9a 0xb1a3d2c5790f49))) (q (q (w 0x9cc07388491246 0x2b0c1a4885f1da2 0x183c1798ed5115e 0x1894193853b0a82) (w 0x1adc3b688f7121a 0x17543d587a10f3e 0x231c491c53d0a82 0x3b545778bae92a7)) (w 0x101432784d295df 0x254c461844f165b 0x21cc44a8395128a 0x128b))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,991319),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(16,15975186632399147565061),(17,7674638256168252850309),(21,98967322140813),(26,59243416400319521383055493),(30,1612345298024325127),(32,92915846799412),(43,153937466695687),(45,2072663),(49,1265541735216627734),(52,1040433780048076967),(57,1040432131384615062),(61,62871706577752443080212613),(70,26391030824977),(71,210015244632123),(73,43985028694024),(74,1121523314164293729),(84,1270064574820999191),(88,1153061707238965410),(94,100067639189659),(96,63475284052849770200481939),(107,1130507972356915350),(108,124833692506833000094949431),(118,28789882888),(123,1026920227353051177),(128,1126021967331434643),(130,23018520584),(139,1004406081533935756),(142,8560118009301034123397),(143,7674638251220450508936),(160,762603102947862041928107343876),(161,13691822245),(162,140754468438189),(163,8191340761509778399382),(164,1139538264174731440),(177,180326417145864),(178,10773348927599370633253),(179,10773348923201055662084),(180,10773348927599370608644),(191,810742502202318980),(192,1026915284316102788),(198,262474420308376188456381071364),(201,66526762426423),(202,10847144907794660253702),(203,11342266455),(213,819750800968704134),(214,1823980390281453574),(215,1035923583082487942),(216,1035927981531652230),(219,1117016417612955768),(221,6493974569610130817159),(222,75264413966151874183225470),(225,10920963408737201324040),(227,130307497435268),(229,126457663250575),(231,1711437685778645052),(233,262474420123940274566078980100),(234,9187307311102807556150),(235,9224173766658688598148),(244,1711436586065633325),(245,38085074311363111413989420),(248,1022569605905532865072076996612),(250,102762605831893554693193732),(251,180326417072145),(252,463918594536169510),(253,102266259734690),(260,1612420073472712742),(265,8449626707038779580580),(276,1396146124410445839),(278,1585447395251576900),(280,128452426897000134244352014),(283,4564057206446336809721012212007047),(288,67102983767830900373586054),(296,175925887344657),(300,837766849014022289),(312,17531416866987303042596868),(315,118209647976595),(319,71333560125763489279221905),(321,9445872504003733766317),(326,117661570228358),(329,139104060465340),(343,1139534415682314385),(344,2810165),(349,124834577955048839111696463),(350,123157382930484),(362,136351858475049),(365,4464571480832150511656),(366,1396149423549374502),(368,126941712344346214680379418),(370,1135011022027194523),(374,8781695141208258961583),(375,124258908332187),(389,1387177408264028189),(393,1139514621251829917),(398,32038784961280735921094660),(399,140203706269883),(400,138551150149788),(401,76169374120719644240347284),(402,1720444885033271351),(411,56825896815999337094086789),(413,1148522920622260386),(414,1148557008704020642),(424,175934544527408),(427,887298196832829572),(428,896305396087570564),(429,950348591616016516),(430,124804368744580),(433,195719848542285),(434,162196755726342),(440,13691822212),(441,1026940575633998021),(442,15302434948),(447,6308945927),(455,1652879341253935148),(456,126457663250566),(457,9445872503453977575592),(458,69276413902902),(471,1837526928123871308),(473,923326993851793540),(475,180325276221481),(476,932334193106534532),(478,2150079035656061487387155575750660),(479,986377388634980484),(480,224855966539780),(481,119860593524899),(484,8412548563055132721192),(501,140204444541112),(521,140754468831293),(526,762603104460648186056806875159),(527,188022797295635),(531,119861130453138),(534,272377941987911969985345806358),(537,1022608598670481767612419940439),(541,98964435984445),(544,569517405619501529370367164550),(545,14966907031),(557,224308828790845),(561,14363025563),(582,1153060604506030237),(583,9408965499558397796542),(590,8781695141208057888974),(591,38085074455495893823635532),(613,229254952878133),(614,218271849046020),(616,32947139744644019507281964),(621,572025878461734967),(625,208924121587765),(627,139104932896956),(629,139103590228131),(630,1531279405287620645),(633,59153161093693426472634461220579426332),(648,131407277514886),(650,8560320698774472663204),(656,3984951637365066612804),(668,117661570228375),(673,1044936280432255139),(674,69827109027895),(675,175942530408493),(676,262474118076930293647676858374),(679,572008833883799605),(680,1639370194458083372),(681,1639378441399271468),(691,1720444882952634419),(692,1121523865598214328),(697,1648378493358686254),(698,38085258972476226283339822),(706,8449469073905264402594),(709,1144045712428351662),(710,140200551743650),(717,633902378470289132129839653026),(719,56630687752233),(722,1121520016770400425),(723,22817841234),(724,14811038588914363713847305),(737,1927607717301207090),(756,13691822215),(761,1711436585125773371),(764,6936846556150277352343544537473028),(771,1144052860663316666),(782,126035202667773253900558386),(783,67102135271651103980306574),(789,1153060609606852813),(790,9482775003198496850098),(791,66527634972710),(808,213856219611140),(809,9187523506980571766965),(810,216055242866692),(811,68727597301805),(812,162730472685604),(813,15827612679809471152133),(814,222652312633348),(815,224851335888900),(816,7748447747163028619411),(817,2793513),(818,26297162157928486757777430),(819,1724939137335443543),(820,3481897),(821,1751958533056086060),(822,828762948495523990),(823,1769972931565568044),(824,3547445),(825,1265559329550417942),(826,3219725),(827,100066028134454),(828,3318029),(829,3350797),(830,3252503),(831,3173083187703512612868),(832,1256562576193077324),(835,3449113),(837,3514649),(838,3547417),(839,3186971),(841,3350811),(842,3514653),(843,21476401329),(845,3219749),(846,3252517),(848,3350821),(849,3186983),(851,3252519),(852,262470492037476325645896499244),(853,3350823),(854,8191322751510926254246),(855,11363649245956488470569),(856,34088082022438),(857,1153058409173917865),(859,3547433),(860,631418941572030871145016434838),(861,124826092160020613624643610),(862,1783483730447679532),(863,126035017979635242799349786),(864,1819512527466643500),(865,1842030525603495980),(866,1751958535203831884),(870,3350833),(871,1769972933713313868),(872,9408654724793481052317),(874,2531609),(875,3121461),(876,3726683693039764258852),(878,13909417040410885677094),(879,9445795942809799565457),(881,1044961022799618212),(882,4685936921012873895977),(884,3547447),(885,1824016129241759820),(886,123709085491332),(887,115461750888651257893732446),(888,1860056472475123774),(889,1139547608681193629),(890,307041168527758110209454997532),(892,4685936895723636596744),(893,25993897608793307228454916),(898,3547457),(899,3219805),(901,3252551),(902,3285319),(903,1148536114828992690),(906,3449161),(907,1153060608063037614),(908,3514697),(910,1878068121400131634),(911,1945622115810689074),(912,1148555359906676919),(913,11364347410013281091637),(914,1333121018059104264),(915,70124486754712069675851909),(916,32040076400018327283007504),(918,80273342496875),(920,279249567927681041),(921,9371765713854255521845),(923,3514709),(925,4612163442872735350828),(927,3449175),(928,63473212971790566438557358302467293212),(929,3449189),(931,196266852524068),(932,756685010740740136),(933,37480611550192178326765596),(934,9150404781668655661109),(937,1026900988382969956),(943,3514721),(944,1134987379439861884),(946,1143994578694602878),(947,963850593599782998),(948,819735405523927094),(950,3416421),(951,2924825),(952,549700692145365843807141281937),(955,140204444541154),(957,3449191),(958,1148554809681158351),(966,1035908187637710950),(969,1008886589873487968),(970,1860053722890649650),(971,810728206269186100),(972,657604719426961424),(973,77682671420237203461447816),(974,169331434889252),(977,3121273),(978,1044962122512588998),(982,1878060425019826217),(983,8120664112),(984,999917878962077879),(985,138548934582325),(987,25568968752),(988,309517049934598040052715339820),(990,22542538801174),(993,3137893),(994,762603102947862041928107630598),(1000,1117012568181407864),(1004,8560329705973257527465),(1010,981897982156013608),(1014,1121500773102297223),(1015,1603336999258103813),(1019,129757876101284),(1028,140204712976574),(1030,9187307307257403064453),(1032,8560320698773935521924),(1034,9445804950009323200717),(1035,66524480446514),(1036,1040449722765156487),(1038,1040432680737775752),(1040,8301958157414907936913),(1042,224307687710798),(1043,140204443983974),(1044,127006881996969),(1046,66524480462901),(1047,1035946675980648595),(1049,9408974512256620175567),(1051,12619104324228106305558),(1055,8120680508),(1061,11806744970122809753660),(1066,981897982156128310),(1072,881501563282706316697627066372),(1076,1035926876180766772),(1082,1819524075560099884),(1086,846783026873813153361980653572),(1087,139653278580805),(1088,77380587570814081209483421),(1089,98966516506685),(1090,1153045214564909263),(1091,1724912745834659862),(1092,1116972980930379896),(1093,1040432131183337622),(1094,1148544913740587177),(1099,1612380483202375750),(1106,124830151204862004552196151),(1112,1612356293946564646),(1117,792375319181330021054232731685),(1122,1612345298024652847),(1124,7220844858558730357709732093394993),(1126,13691822217),(1130,1540287703718486098),(1131,12618036870511105556559),(1132,828761848849604741),(1133,855785096552554646),(1134,6936804533563372576901),(1135,1720444885033271358),(1136,188022797295638),(1137,1720444882952806462),(1138,1720444882952609847),(1139,423386198426435592),(1140,169328817659957),(1141,3383639),(1142,2810185),(1143,108210298300744259275636758),(1144,3383607),(1145,2547993),(1146,34088551882774),(1147,3416445),(1148,7564052382712138514580),(1149,1071984270166614182),(1150,18791194679),(1151,1153061708313116883),(1152,2810137),(1153,5369282568),(1154,1396149973305188390),(1155,1013432525396541492),(1156,423386197755600918),(1157,140754603188429),(1158,3383679),(1159,3137917),(1160,169328347856925),(1161,169330361147421),(1162,140204713124076),(1163,4026925097),(1164,633897237842002364171157274676),(1165,1612349146651205702),(1166,3137657),(1167,824256600089084054),(1168,4026925078),(1169,7932924180254293958763),(1170,1580821749363753036),(1171,98967388610612),(1172,210562987049040),(1173,9445881510652762488994),(1174,4058747622509366665298),(1175,70126220951326328595251362),(1176,1148519072331514006),(1177,195735887585316),(1178,1148519072331612310),(1179,3416405),(1180,1139538264443338948),(1181,1319612968828518444),(1182,34088887427122),(1183,30527664611779644701933609),(1184,1121520016703504534),(1185,2892085),(1186,8302034746093209305142),(1187,139648446742625),(1188,175933739753527),(1189,1720444884831944759),(1190,136904701649111),(1191,3137857),(1192,140204712927420),(1194,572008833749540902),(1195,14093884496543895789647),(1196,9187518997881305768086),(1197,169328482099236),(1198,140754468774076),(1199,32039854985043497118449708),(1200,76473819401112416920371362),(1201,846777897163399315),(1202,138550545489972),(1203,3088693),(1204,1139547610291798184),(1205,66524144902180),(1206,1013428677844189207),(1207,1153061709319880919),(1208,1153060609606459549),(1209,1044961022799544357),(1210,1121499673590669445),(1211,3416373),(1212,140754468577468),(1213,32988906012694),(1214,187470759501860),(1215,369332556396904484),(1216,1044962114592628775),(1217,454917442998018084),(1218,8781695141206178586793),(1219,1153058409308151977),(1220,9335097462319832473769),(1221,25703202864),(1222,1153058409375244457),(1223,140754468438125),(1224,3449209),(1225,846777897163571333),(1226,3911083585281550499844),(1227,8120680496),(1228,69827109331031),(1229,463918595878076424),(1230,3383655),(1231,13209309965288424849455),(1232,9445872507302470000848),(1233,119860593524843),(1234,1139532766213980314),(1235,22817570867),(1236,70126220762169645747732615),(1237,8191340745016902598798),(1238,1144045712428294318),(1239,4685909891718528278550),(1240,101166009729078),(1241,9445746397715132317841),(1242,140204712927415),(1243,10847144917140509089798),(1244,1396185707164614694),(1245,1148557008301703358),(1246,1017933926403367090),(1247,1652879343401680972),(1248,33551602663466231273193518),(1249,1724930340168548374),(1250,1724930340168548422),(1251,436900845464985608),(1252,123625283092460846325055492),(1253,1153061709319880926),(1254,14906410433264178659369),(1255,138553766740065),(1256,180324604641285),(1257,75264155684703895750516887),(1258,1139514621721690274),(1259,15302434981),(1260,4685936917164583174191),(1261,1387141674270367780),(1262,7564052382712339865754),(1263,828762948898160788),(1264,1153060604975890594),(1265,22079488068),(1266,1126021967331868829),(1267,175930383720496),(1268,108210298332287599078989862),(1269,1396149973036736550),(1270,13134545706772720951337),(1271,76774980719648480066453646),(1272,136349106503689),(1273,968389381894357087),(1274,1603340847750471748),(1275,828762948898046100),(1276,1126024165750956215),(1277,1017933926738911415),(1278,3514711),(1279,1400667318371532822),(1280,238047824592932),(1281,846777897297813668),(1282,9334881264245931221125),(1283,1837526928593731662),(1284,1139534965237235890),(1285,2293897),(1286,1153058409375596758),(1287,169335864074290),(1288,169333179736117),(1289,77380034150470326601253037),(1290,15034163287),(1291,9445804950007913750701),(1292,1153052362061512877),(1293,14093884498192559104071),(1294,229252738285621),(1295,77380550686333686760734924),(1296,113260906021007),(1297,833265998501306502),(1298,1153058409375260853),(1299,1148555905367113890),(1300,563017030878871612),(1301,563017030878797872),(1302,139104932913368),(1303,3726611635445726257188),(1304,1153052362061488304),(1305,9445881522749269852322),(1306,1040454673789214919),(1307,75566202618110426616389815),(1308,162730942472230),(1309,1148536114828992693),(1310,229261395329077),(1311,4161085457),(1312,279256165802983472),(1313,120411020517526),(1314,180325276237865),(1315,218254266122244),(1316,1153058409173934249),(1317,2293801),(1318,3407913),(1319,549700692219197857197966205078),(1320,1531393202660483108),(1321,1017933926738911410),(1322,108202661326193491427246103),(1323,180324605132841),(1324,125356405727284),(1325,115457101795687044351639596),(1326,18858262596),(1327,125356539945014),(1328,1017928977325973682),(1329,89618654216292),(1330,8449437548707872874653),(1331,224307486400590),(1332,1121496924677243028),(1333,1783483732595425356),(1334,851279847053607069),(1335,141303955308668),(1336,13909417045359224873001),(1337,2695176),(1338,140202431103133),(1339,1144034165945630846),(1340,1139538264443338916),(1341,38387490413869084560539692),(1342,1153061707440652445),(1343,216195324652470280),(1344,153935319212039),(1345,14094843766013774299198),(1346,100066027905078),(1347,98966516277300),(1348,3481929),(1349,43985162911752),(1350,1585320401457160201),(1351,1139548159779184797),(1352,1121499673590669476),(1353,9408979015856448528546),(1354,9224227824150620029085),(1355,11275468809),(1356,1121500773102297238),(1357,1153061709319774398),(1358,14027366532),(1359,139104932921528),(1360,139104932921560),(1361,130869946521853812946305029),(1362,115465033918169381509677135),(1363,20871036936),(1364,279253416017051656),(1365,680077632284704776),(1366,1153061709319880894),(1367,1540300898059345990),(1368,8707908163812231250052),(1369,55528894382121),(1370,1040435979809603719),(1371,14564376673),(1372,1396146124611698710),(1373,103374594950228148538884118),(1374,18790817814),(1375,572025878663061559),(1376,3468379737510635552785),(1377,1711436586065690677),(1378,175925887311889),(1379,12818784316),(1380,62870636653085369849487502),(1381,162730942472228),(1382,7674624745369370738828),(1383,2629673),(1384,1333121018595975206),(1385,9371909852130196578344),(1386,53332622835720),(1387,138548935098465),(1388,828762948695810071),(1389,9335174028461703037104),(1390,936844940499099784),(1391,3137895),(1392,9335183032362221281449),(1393,1153061709118554337),(1394,136904701649080),(1395,1044962122512515238),(1396,1121523316177813670),(1397,136349911851128),(1398,228703787843592),(1399,138545646575676),(1400,1013430327178879174),(1401,972895730301067411),(1402,9150553435095270719608),(1403,1153061709118447806),(1404,1153061709319749822),(1405,1531349229711802420),(1406,896317493198864519),(1407,3984951637364395507720),(1408,77380587534761645697310888),(1409,68727597342768),(1410,98965710602249),(1411,960756323050454903268911308844),(1412,569516195697485668369336287366),(1413,1531349229711843380),(1414,9445746394417134698656),(1415,9445746394417134690464),(1416,1121523316177961144),(1417,1121523315909525688),(1418,1044962122310148135),(1419,1040432681274720431),(1420,66526292525078),(1421,936861431831044165),(1422,76473819401112416182149282),(1423,572025880273731646),(1424,5172633490890096238072543470485671),(1425,1153060609606852796),(1426,1044962122310688903),(1427,1153061708313157822),(1428,1022420481855627428),(1429,1022418282630906004),(1430,1121520017173315791),(1431,127008962560166),(1432,8523224525002509566087),(1433,1932231175909859350),(1434,1044962122311000230),(1435,8707903660211597377704),(1436,7674638261117061832839),(1437,8449437547608159715461),(1438,348491517697194590451075377167460298203298),(1439,828762948898250902),(1440,572017632124321840),(1441,626473526762809314453939830934),(1442,1612349146651205670),(1443,9408852906269715611798),(1444,139649319157847),(1445,1017928977191755954),(1446,828762948696850495),(1447,8191183131675536392342),(1448,14020336212679850819691),(1449,8301827554674377588872),(1450,6936718953624775065733),(1451,1612345298226036774),(1452,7261672128610333088752618955194444),(1453,139104060145787),(1454,633902378470018916152197423266),(1455,10470203527),(1456,1153045213558136992),(1457,186922480230409),(1458,1126021967331868859),(1459,1720444885033402430),(1460,9445881505702812680354),(1461,1135033560404377661),(1462,1130533264211607716),(1463,1148538315932745878),(1464,9445881505701738938530),(1465,138553766936645),(1466,218256749289476),(1467,139104060145843),(1468,93702081476068455144038422),(1469,13208364209366676987945),(1470,33249260460539738191224854),(1471,127558852305022),(1472,139102919516317),(1473,968371786755506323),(1474,18790932499),(1475,66525017374773),(1476,999917328869679127),(1477,1116994424695840936),(1478,56630687858710),(1479,170428463505427),(1480,74962108724252676436459620),(1481,1603350193599430733),(1482,1396161518378606614),(1483,22817841239),(1484,124809201172684),(1485,1720497661725851710),(1486,70126220933327874010955926),(1487,27985223767),(1488,62870636594536924620849285),(1489,14094708658021262041135),(1490,140754468757692),(1491,180326685605929),(1492,4685743240939995267094),(1493,999917328870719511),(1494,3137817),(1495,208924121587772),(1496,1117010915222388856),(1497,1720444884831576111),(1498,1477234008789229576),(1499,4575283472122610548780),(1500,17114603665),(1501,4575283472122610548785),(1502,1333156202162733064),(1503,1639378441399271473),(1504,140204713033950),(1505,3547177),(1506,991273),(1507,140204712902846),(1508,9445872506202958373028),(1509,309517049676330112222100930606),(1510,18790817809),(1511,140203236565158),(1512,991254),(1513,99143944944950097314693188),(1514,18790817797),(1515,2924665),(1517,1612345298024915023),(1518,8120352776),(1519,1135029716073300092),(1520,9445881511203122577584),(1521,1603340847884836932),(1522,14611406631727425896477),(1523,195719848370212),(1524,9445872479811256221844),(1525,70126220951332925597876358),(1526,4575283464424686755886),(1527,210015244607582),(1528,210015244501051),(1529,1603336999258398788),(1530,1612345298225651719),(1531,21476384830),(1532,14094897809210108289103),(1533,1026940575633997924),(1534,175930384293947),(1535,1004420926618452022),(1536,108312969494662),(1537,13209454080476299665487),(1538,1148555359436914878),(1539,1333121018260430853),(1540,1265537886321950728),(1541,26391030824968),(1542,3088713),(1543,1148545463832068262),(1544,14094897809208564785231),(1545,115461676867485035196833886),(1546,968378385771675814),(1547,3088392),(1548,991240),(1549,14093884496543492988990),(1550,195720251220036),(1551,1720444884026376251),(1552,140204712927439),(1555,1148557007630278818),(1556,932341890627543180),(1557,127008023109777),(1558,17114833084),(1559,32947139744651717431099436),(1560,33551602663459632861003820),(1561,76471494859125663271723153),(1562,1860091657988292718),(1563,945892580172179107348673708076),(1564,1819512527466668073),(1565,175930383663151),(1566,1044962122311065775),(1567,981902380337037398),(1568,572024229194088508),(1569,6308945939),(1570,1396172513025081391),(1571,3137544),(1572,11437445226701466550279),(1573,1148548762098712766),(1574,25703202876),(1575,9334935305786890158132),(1576,69823657410009289765077124),(1577,139104060145851),(1578,4161241096),(1579,140754468946125),(1580,4161241110),(1581,1720444885033402462),(1582,56631627538454),(1583,180326685523973),(1584,31133566403654604560826376),(1585,10920936392636995239944),(1586,13208332683068297371689),(1587,999917878961037335),(1588,77380587552799684646371490),(1589,14094753694022032130095),(1590,1153060608197230779),(1591,53332622835753),(1592,2924552),(1593,75264044833085625088704680),(1594,131406002446470),(1595,77380661366798129219485894),(1596,1387164214124494853),(1597,20871569430),(1598,77380587633839737786450082),(1599,999917328065020051),(1600,180333127974920),(1601,138550679707702),(1602,1148557009174143198),(1603,1148554809681100897),(1604,314468809833471633321831546924),(1605,1148541614937079953),(1606,2433065),(1607,6789217066326523355284),(1608,77380661294716892325626013),(1609,14942434715138039472204),(1610,14610393321811267543116),(1611,51509735027116656698627264127892078596),(1612,140204444549336),(1613,1612345298024800335),(1614,9445854485206170788021),(1615,936844940499099788),(1616,6288121451134050686827150770102322),(1617,9408902454111483855017),(1618,75264155630643656852258966),(1619,2293777),(1620,1148538315999994054),(1621,140203236532407),(1622,93091199274966624147718150),(1623,1139534415279685777),(1624,14906410433264178659372),(1625,193520556818449),(1626,175930383761463),(1627,92369446740008),(1628,1139547610023649464),(1629,1148554809278390456),(1630,139105000063201),(1631,70126220757663846895992982),(1632,140754468946149),(1633,180326685523976),(1634,1878034033519403013),(1635,9408978992213727133853),(1636,1603338098971156521),(1637,1603411766250586180),(1639,1153060607526084765),(1640,62870636653085369849487496),(1641,1121523865061089449),(1642,1044961022799421613),(1643,262470492037476328394541334569),(1644,140754200355000),(1645,9187550532977523703905),(1646,13209264929289064030255),(1647,140754200338616),(1648,140204444524728),(1649,1121526065091354820),(1650,139104932896952),(1651,69827108929583),(1652,27985223762),(1653,8301967182756507205777),(1654,1121527164602982497),(1655,1153058409308528824),(1656,4575283472122610548773),(1657,860289795288826018),(1658,96725430024628251178475549),(1659,1715941285204705342),(1660,1035925232349929606),(1661,38387896273771052065603622),(1662,8449437547608159789189),(1663,1603468391569203268),(1664,572024231006421054),(1665,572025880273862718),(1666,8560329705974331129990),(1667,1540278906820018231),(1668,139104932528297),(1669,115457101791187840623108118),(1670,1126026915805282482),(1671,9224371949235441213587),(1672,1139511872942481555),(1673,140754602934447),(1674,18858418258),(1675,1013431976446263441),(1676,1153045214564450449),(1677,574474000446768720772995268740),(1678,1153061709118496990),(1679,66525151657992),(1680,9445881514501254799550),(1681,1153061707440578750),(1682,70126147164355531113824388),(1683,140754602811582),(1685,1819512527667970077),(1686,9335178538108174377117),(1687,2924853),(1688,1819512527802261548),(1689,972895731106570390),(1690,47834259308566),(1691,4501446951832616607794),(1693,279256165937201174),(1694,4611965271844411818006),(1695,9445804950007712161961),(1696,175926021529617),(1697,136354475253880),(1698,233650919079944),(1699,197367035363369),(1700,140754200355032),(1701,1720444884832075831),(1702,1153058409308528856),(1703,29058646064),(1704,1148554809748234455),(1705,999917878962176135),(1706,136904768757975),(1707,8560320698774405283972),(1708,1148557008704381090),(1709,1153045214564909213),(1710,1396185707164614678),(1711,1396185707164639254),(1712,1153060609539743912),(1713,1126026365982359730),(1714,8744698052668633661508),(1715,18790662161),(1716,1616862088905768998),(1717,572025880273731639),(1718,1130525566757953671),(1719,15385134050509878386741),(1720,153937466810409),(1721,1040457421158785193),(1722,1139534415481462938),(1723,1441221703773904944),(1724,169328482099229),(1725,1400686560898859058),(1726,1013431976446263453),(1727,1396185709312139317),(1728,9445881507353825247377),(1729,999919528296767623),(1730,1121523315305283753),(1731,9371972879434564165673),(1732,4685968444013859700798),(1733,7563957791726800871560),(1734,136354475253847),(1735,1139536614907093149),(1736,1153058408301519029),(1737,12684566590),(1738,77380587638366978658607266),(1739,1117020816129425449),(1740,9445881511201579065520),(1741,69521425955105635693084806),(1742,999919528296767638),(1743,1148518522240155798),(1745,77380587327588364779438108),(1746,139103590686908),(1747,17114833125),(1748,115461677083684206663426110),(1749,140204444549304),(1750,126457663250599),(1751,8523224525002509721750),(1752,47832782790709),(1753,139104932913336),(1754,1860038328989442086),(1755,1842030525804879918),(1756,9445872503450890461341),(1757,3911115110478472429574),(1758,139103322103968),(1759,572010484828921878),(1760,175930249560117),(1761,124830114095224165166227543),(1762,9408654726442077364369),(1763,188022327394323),(1764,136349911810145),(1765,188023401275411),(1766,136904834859108),(1767,1153058409308422313),(1768,1153058409308487894),(1769,71335183677961894102401192),(1770,77380661434337277001351325),(1771,140204444541157),(1772,886453927976544622506294968326),(1773,1040457421293019305),(1774,9335115446478148223133),(1775,7674566190327542120583),(1776,9335092958717722132648),(1777,1860038328989499447),(1778,9445872513896787853474),(1779,8560068465856640852101),(1780,1612349146651205719),(1781,195719848542244),(1782,93695846661227923003334678),(1783,136904298913976),(1784,14093884498193632993367),(1785,6308945942),(1786,32988905897992),(1787,1044961022799282325),(1788,1237113),(1789,29139474292744),(1790,1148557008368713906),(1791,1122425),(1792,572023676820930598),(1793,9335097462319832539309),(1794,1044961022799282308),(1795,633902377916810261919564226722),(1796,1031436478075805861),(1797,1400689311288770615),(1798,1720444885033271343),(1799,77077802650529023699435670),(1800,1130525566757953686),(1801,1148554809748234424),(1802,100065222246409),(1803,10846928735012546469897),(1804,572010484828921909),(1805,38085074460002242498510924),(1806,22817685581),(1807,1540287703248683030),(1808,1044961022799651021),(1809,1134992877668802576),(1810,1148555359436914863),(1811,110025384225213620800815172),(1812,3375126),(1814,1153045214564819104),(1815,999917878961823879),(1816,1720444884026613847),(1817,314468810017979606455237853228),(1818,169328817692725),(1819,37480611550192178528108572),(1820,193520556818509),(1821,1121522215793647785),(1822,139104932520105),(1823,9445881521098727366875),(1824,1387177412022149156),(1825,1071983720276615337),(1826,628944875140655635248625090734),(1827,9445849982156299411616),(1828,262460819745340580137078677510),(1829,454892702174257160),(1830,1008926177124515936),(1831,3911115115426409390098),(1832,14906410421715883859997),(1833,139103322226833),(1834,999917878961954963),(1835,140754468831411),(1836,8707908163811694452869),(1837,8560329705974398263431),(1838,101716906541111),(1839,1648378493358686257),(1840,1008906931979452512),(1841,1396163717401862197),(1842,1148554259522568349),(1843,208915598762037),(1844,1071984270166999079),(1845,6778708023),(1846,1157564204535513140),(1847,1071984270166999175),(1848,67103352950426848959185046),(1849,180325074911300),(1850,11437445230550093045801),(1852,1387164214124421149),(1853,591805464999363113123472277638),(1854,65894242622850078675615876),(1855,175930383654953),(1856,1837537374558175310),(1857,13691822229),(1858,69824827285557),(1859,1153061709118447799),(1860,7748194936498224836865985079623724),(1861,1116993323036344440),(1862,841836707325608779109999689756),(1863,169331569106989),(1864,4686017981958345646118),(1865,76774980796214072717869191),(1866,175925551816745),(1867,103374594950228149008785430),(1868,1697904892972613687),(1869,208915598770235),(1870,8560329705973257527431),(1871,8120885303),(1872,9187491977934352736390),(1873,8120541221),(1874,227056332455986),(1875,169328347815977),(1876,824256599484260375),(1877,7305658333200229924999),(1878,1153045214564843665),(1879,1720444882952626235),(1880,13209454080476500992079),(1881,1121523316176773159),(1882,140203236565190),(1883,238048294379556),(1884,217711691776078),(1885,1477237308465381417),(1886,1153052362328907825),(1887,1153060608197296297),(1888,1157564204669730870),(1889,1477288986585784361),(1890,129757876101316),(1891,9408852906269715611831),(1892,180326282944580),(1893,210023767433310),(1894,981897982156111924),(1895,855785096552431751),(1896,1031427681043259561),(1897,140754468692156),(1898,23891632229),(1899,229255087431757),(1900,1135026966690889852),(1901,1035947774888738918),(1902,1153061708313157854),(1903,1148544911861424294),(1904,139105000005857),(1905,1044961022799356068),(1906,125909249401001),(1907,193520556818511),(1908,1044961020786090148),(1909,125907236135081),(1910,7748786737422446591969367220011068),(1911,175924880678941),(1912,945896811412547758550583722047),(1913,1153060609606688973),(1914,886453927976544622506294968343),(1915,619027450555899340452879679645),(1916,1387176309222187044),(1917,1153045214564835488),(1918,1819512527668027438),(1919,1139534415682724000),(1920,1139538264443093156),(1921,1603338098971279396),(1922,1153045214564843677),(1923,1842126185060958212),(1924,77078356061845239093788700),(1925,3984960646213588795460),(1926,9445777927860393730224),(1927,102266461036706),(1928,8560329705973257265287),(1929,140204444541144),(1930,105015642783906),(1931,10773348932546904498180),(1932,93098061459254595981475844),(1933,314468810017993123302171885574),(1934,1860056473280561207),(1935,1612389283255345259),(1936,195720318328930),(1937,1148518522240155671),(1938,631419546256495266526410383522),(1939,93098061459255695694430212),(1940,228703116754952),(1941,1139536614974103716),(1942,1121522215793655977),(1943,139653010145405),(1944,633902075611568394063066824878),(1945,117277168147358637894205444),(1946,66524010545181),(1947,32038674262801896899411984),(1948,69825498636343),(1949,1153045214162165920),(1950,153943708663860),(1951,1135007721545826428),(1952,67405289149334536252956812),(1953,1144014372185038888),(1954,999903581216817175),(1955,9445872504002324308144),(1956,16912310369),(1957,9445746397715199402129),(1958,55531914305577),(1963,633896635297792662644333117608)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753263 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d0e3dd87431da9 0x2bbc17989750875 0x1d0c5a8443b918e 0x3a47178e710596) (w 0x150429d843b0e5a 0x10ee463844f1caa 0xc9c312890f1585 0x173c16582c710be)) (q (w 0x3a47178d531ce2 0x14f42a0853b0e5a 0x177c26947439caa 0x54c27f84fd07a2) (w 0xf46165885f0516 0x112c7388b111b59 0x19c41e845df889e 0x217c56183010f82))) (q (q (w 0x268c1b785df0596 0x39c4a08d9d0b96 0x113c21d88af0e86 0xf4646385410a76) (w 0x212427e806b1779 0x143c45c81a10a26 0xddc2e782c70306 0x14fc29e844b088e)) (q (w 0x21cc49188948877 0xf4446188c7072a 0x25144398895072a 0x143e1c8844c87a3) (w 0xb1c0d3864d13c1 0x1e7c4868625064e 0x14f42a0882b0bb2 0x30d4163451384e6)))) (q (q (q (w 0x18bc2ec81830f3e 0x14f42a085131172 0xb02289c0e704e6 0xb5c32685551cae) (w 0x14ec0d987ad115e 0x12222efc85f0ba6 0x18241d482651222 0x126c3a787070ce2)) (q (w 0x3b2c1d583ad0f56 0x217c2ec879f121a 0xe5430d83d10a26 0xea62608873112a) (w 0x21241d48f1f058d 0x243431283270bbe 0x17643d0879f133a 0x14f42a0851301ce))) (q (q (w 0xf444398895072a 0xeae77989a28753 0xeb62238d9d0b8e 0xeae2e384210755) (w 0x11141bb806b1515 0xfe41d680cb0756 0x192c16684d31092 0xea44618cb9089e)) (q (w 0x2254439894507a2 0x1cb21d4c8950956 0xb021d5c0e101d2 0x1504312832701ce) (w 0x320421d43ad8a7a 0x21242e5837700d6 0xc9c16484470896 0x3b2c31283ad0916))))) (q (q (q (q (w 0x1adc4ce890d0e32 0x17643d5879f0f52 0x14f42a088c308aa 0x2a421e8c2730c36) (w 0x2a6459f89d50b0a 0x39c41583d10596 0x281423c880087a3 0xeb21d5c2c90756)) (q (w 0x22e40c18b4515be 0xb241d58daf0586 0xf4445780f71092 0x225445182730a7a) (w 0x141a1d5c8a31e92 0x111a1d6c53f0a7a 0x3c7c16385cf08aa 0x1894193899d0ba6))) (q (q (w 0x39c245853d0a82 0x17643cf890d1d96 0x115422543d18c36 0xf445e288488877) (w 0x21cc1ca88950752 0x3d344b488ae87a3 0x217c29f8e3d1092 0x12264618477118e)) (q (w 0x1222283c48b0f61 0xea445183ab07a2 0xef21cac873072a 0x152c56143a9830a) (w 0xef632788a88757 0xa321e8c4670029 0xb0c2bc843f15fa 0x33ea244c51b0a3a)))) (q (q (q (w 0x6aa289c335031e 0x161628d851900a2 0x177e34587371665 0x22646ba811b1b39) (w 0x2a82317c4d700b6 0x18bc2fe86110b3a 0x19c60c459d89a6 0x3674383c7db0c5f)) (q (w 0x4f42ce805b0236 0x35d4383411b89ae 0x4f42ce805b0236 0x2f5c5f1411b89ae) (w 0x3cc5c483a28b3b 0x1eac3d4868d0e32 0x18413386fa8e0f 0x2f4460c8817006e))) (q (q (w 0x1d0e01b80f48df7 0x1d3e52c8cff10b5 0xb1a1a3c243068d 0x16c42b47ad80a2) (w 0x20ae02d881a8f63 0x374a487c36717c5 0x70210bc4fb042e 0x152c4fa418d831a)) (q (w 0x24dc3b686190852 0x251654b8c189247 0x11124a9c05b187d 0x441c849a38b96) (w 0x128408d4a8b87d2 0x160c1c485188237 0x3a407083569543 0xc1417c8e3295bf)))))) (q (q (q (q (q (w 0x26ee25489ba95df 0x5d427e802903b5 0x139429285189667 0x3ad40288bce96a3) (w 0x17bc5cd84469713 0x14ac58e4b9b8b8e 0x2ef648e8ba2963b 0x2f5e1ac835b0889)) (q (w 0x21aa5ecc64f1a91 0x149427e4be380b6 0x30963228e869847 0x30d62b5848b18b5) (w 0x320608e825d1e29 0x3bd43bf871918bd 0x169622785a48eff 0x54c2dd83ab0a01))) (q (q (w 0xeae180828b050e 0x33361d883cf1c89 0x234a67dc0f71081 0xedc41d4d29990e) (w 0x16f42d34d3994b2 0x1472715cf4d1b43 0x3492717c14d02a2 0x34bc6f54d258a5e)) (q (w 0x39162aa87f69a5f 0x34126bec40d1af9 0x34160a8814d001e 0x126a1e5c3cb1ce5) (w 0x12a46424925924a 0x39561978d0a990b 0x326e64d837b0739 0x2c8e2fd863f1645)))) (q (q (q (w 0x5440a5855509fd 0x39ce2b689249ce3 0x4d41f883f51c1d 0x171c2be850e9c1f) (w 0xe4273bc6370c72 0x52c3714ef387d2 0x30543b44ef582a2 0x240a78013065e)) (q (w 0x3c7e193814d001e 0x205a60fc333183d 0x37027a4c5bb0c16 0xac46834f4f864e) (w 0x367e0738d9e8563 0xa324d8c0e71361 0x263c2784b6196c2 0x3d4e07387709ea3))) (q (q (w 0x34f27aac44f0889 0x9cc6fe4d3d84ce 0x3d662548f549bfb 0x35c27adc07d021d) (w 0x84a68ac4171a2a 0x3545ee420f841e 0x12846a9421380d6 0x180c59e85189aa7)) (q (w 0x15dc29585c50c02 0x244259ec6471a3a 0x3d7649b8977134e 0x231627088c5133d) (w 0xac620b82b111d1 0x16c4cfc47711a5 0x3d86243895e9ebf 0x7c6030805903e1))))) (q (q (q (q (w 0x239a4d4c06d1351 0x1e92248c49106f2 0x167c46048e78712 0x14bc2ab84f89ec7) (w 0x64403180f29ecb 0xfcc22240f380b2 0x1ac6314f678a32 0x3c467888bea98c7)) (q (w 0x27e04f81230149 0x48e10682050f5d 0x83602c80d117b9 0xb9608882e50231) (w 0x10a417985bd1ea1 0x3d4649b876d143a 0x3da6214835f0e45 0x2d42611c4e51845))) (q (q (w 0x24f20dec4e5037a 0x2f827b5c32f04ce 0x171c7634be18c8e 0x3b1e3228e87089e) (w 0x1b027b6c5d910c5 0x10da7b7ce7f1926 0x3544758db5162a 0x3dc616885e6962b)) (q (w 0x1ec27b9c24303f5 0x3b327bac8650856 0x3dde2d98a310812 0x3b3403f840f193d) (w 0x329a7bcc1390b02 0xe9438d8f7b8d1a 0x2962200c40100ce 0x3dda75fc35f1d7e)))) (q (q (q (w 0x10043ea4f779ef2 0x123475f82571eee 0x19245c08535101e 0x10067ba885710ca) (w 0x3d1a7bbcc290b15 0x10045434f47881e 0x36be0738dae8803 0x314407280df17ad)) (q (w 0x203c2bd848c97af 0x19246dc851e9ef3 0x2fdc3094db98a52 0x1c6c2a583270e0a) (w 0x25452b8aff058e 0x29646dc8377087e 0x20ec0358f7110b6 0x17342e28a2d0802))) (q (q (w 0x19247bc8cdb09be 0x3dd442b8a870a52 0x19247bc8ced10ca 0x27a204ac865150e) (w 0x25a2309c6e90ef6 0x2eda4b4c8650802 0x11a44878eb106c6 0x1db44ce875d0e4a)) (q (w 0x1c4c3888a890d6e 0x169a3aec4e10e36 0x24dc3b689e99c4e 0x1bac3c380f50d0a) (w 0x34e41fd83fd08d2 0x217c52c806b0eba 0x100441d809510ba 0x142a04ac96910b6))))))) (q (q (q (q (q (q (w 0x3b32200c4e11a8e 0x134a3aec4050816 0x113c08d875d0956 0x2164432864b0f62) (w 0x8041a74095812a 0x179629785e492d3 0x35526adc4ab1ab5 0x121404a4db98a6a)) (q (w 0x3ac66ad8e278fe6 0x16d42d9821b1ee5 0xe041d04f7385c6 0x3de65938cda9eeb) (w 0x18a7bec46305dd 0x170454080d10312 0x626632899480c7 0x18943e686130f91))) (q (q (w 0x31962078ecc8c27 0x2d4428d805116c1 0x288a7bfc52509ca 0x3e0628c851b00a2) (w 0xbbc2e884650c0d 0x3e162ab8ec49f07 0x32a66548d830721 0x291a6c1c0e70899)) (q (w 0x36727c3c06100b2 0x15dc3904f8988aa 0x3ad45c4828c9f17 0x3e3e02e80f49f1b) (w 0x31227c8c8d712bd 0x163c30a4c49807a 0x12ec7664f938c2e 0x12e45e04f95896a)))) (q (q (q (w 0x3b5c6784f978afa 0x3b5e3b68deb121e 0x239a744cbf11d11 0xcc436148e78a46) (w 0xf9431486230bee 0x12541fd8789073a 0x182442f8bb70aa6 0x3bc677886269f33)) (q (w 0xfec31183e50739 0x37945e34f9b892a 0x17ec5e0857f101e 0xfc5ee4f9d8c7e) (w 0x1db47cc874e97bb 0x1ea438c879f121a 0x17543d0893708d2 0x2964304809510c6))) (q (q (w 0x1db43a74f9f88ea 0x218c2ea87a1126e 0x48c3a7c609012a 0x218c7ce88671f3e) (w 0x3d4a7cec609012a 0x3a8c27b4f538272 0x17543d0876d0246 0x3ec05c812c9d47)) (q (w 0x2b74011806d0f2e 0x1bc5d040b98112 0x2e8459c87969743 0x203c05c81fb04fa) (w 0x13942938e5a8173 0x2e8662f8b749673 0x3e7e13d80e10585 0x2e0a7d0c5310b5d))))) (q (q (q (q (w 0x3abc5e541038206 0x17c43138c5b045e 0x14ac6f38cbe9707 0x32545f24bcb8342) (w 0x28ce2fd8a3297cb 0x3e1c5354de78c7e 0x139429389889d5f 0xb41ea83708a4f)) (q (w 0xaee24982ba805b 0x846171821119e5 0xb24296872714d1 0x25aa393c1710342) (w 0xb1a4c4c0f50036 0x68447d851f0886 0x28840964cf38a56 0x3e8e13c80fd058e))) (q (q (w 0x2d627d2ca9701e1 0x225c60a4b598a06 0x111c22585cf06ee 0xfb4247489781ce) (w 0x16f436c448f851a 0x26f621289bc9f4f 0x9cc14b82b90cc1 0xbb412182c68cc3)) (q (w 0x31d428e4243834e 0x31d6211800d09ca 0x9cc17182b5052d 0x236c1478e04852f) (w 0x171c00384e5146e 0x146a05dc0bb0846 0x2d405d829718ea 0x38414640bb89ca)))) (q (q (q (w 0x147428d82c707de 0x2ec2e882eb001a 0x37da14bc4e504e6 0x2bc46d8c758522) (w 0xb9c17582970cc2 0x139405d85d105de 0x37dc14d40bb84e6 0xa5e0bc84fb0436)) (q (w 0x9cc27281a703f6 0x3b8a330c0bb0026 0x90c16181fb0522 0x2ec0098273015e) (w 0xa6a330c4e50cc2 0x38160bc84fb0436 0x38140fd80dd0485 0x139400980bb0cc2))) (q (q (w 0x37dc59d40bb84e6 0x109c5a5466182fa 0x15641dd829b03f6 0x5f427d828d1bee) (w 0x25847c94b3b800a 0x146c027824313aa 0x380c13981a90a3a 0x16c3b3496189ca)) (q (w 0x39124b0c0bb12c2 0x11dc4474b4b8296 0x23426c6cd8d1c07 0x2d2c41a4e058006) (w 0x161c146851c9697 0xa6c4ea81a705da 0x2584002817d1bee 0x22a24b0c27309ca)))))) (q (q (q (q (q (w 0x233c469889b1332 0x25866c68b4b12c2 0x5340d48b3b06b1 0x139428d851905da) (w 0x15dc59dc0bb04e6 0x9cc27282969b1b 0x163c2c884d2852f 0x117c1da837109f2)) (q (w 0x258417585d1084e 0x13c16582c708a6 0x13940d4851d15fa 0x6a659d80bb04e6) (w 0x163c51280031111 0x6a43b3835709f2 0x7ec59d80bb09ca 0x134a0d4c2971b1a))) (q (q (w 0x16442e8800b08be 0x114c17385790b1e 0xb2c1b7829b12c2 0x198427e84fb1bee) (w 0x7ec6c681a902fa 0xa5c59d827309ca 0x90c29c851c8353 0x13940d481a70b0e)) (q (w 0x2c620d4cb3b04e6 0x28944188d031d52 0x2d2c27d858f06ee 0x534531881b1c5e) (w 0x2cec2b581a90296 0x9cc272850309d2 0x1eac35b86588353 0x90e3a488890bb6)))) (q (q (q (w 0x3a721dac06b1a3d 0x15e40054539871a 0x90a32cc35706de 0x54c0be858f144a) (w 0x294c32c84fd09f2 0x60c0d3829703f6 0x14746ed85191c5e 0x6a429c80bb04e6)) (q (w 0x294c497424389ca 0x5f427e836f0016 0x2ec139829706b2 0x90c1c484e50a72) (w 0x3bd46ab40bb8352 0x139405d80090296 0x6a62108a088177 0x90e0bc83170535))) (q (q (w 0x210214bc98b0c49 0x148c05d465980b6 0x218c00188568177 0x1d2602d88988cc3) (w 0xf561eb83d519c5 0xf5e1638b8b0589 0x8941f384591381 0x1c141a686270c4a)) (q (w 0x2ebc3cf890d0f56 0x17c456183cd0c12 0x24be3d088f70602 0x25865ea8057148d) (w 0x35324c5c5bb1c01 0xf344df4a098c9e 0x11642f8860f1dda 0x1e8447b87ab0e0a))))) (q (q (q (q (w 0xf9c2eb879f121a 0x3c924dfcd03163e 0x6f2301c5c50c06 0x315c1e141bd8a4a) (w 0x5440a781a914c7 0x24007805b0ece 0x18fc3b38f970026 0x2400985fb00b6)) (q (w 0x10447a54151801e 0x2cee09f8c8a9633 0x5c23b881f0952 0x4c65384850f32) (w 0x1eac346800f0012 0x2e2e0a888350bba 0x2e2e5c580031035 0x1ee671c87b90989))) (q (q (w 0x26de15489b70555 0x1a64328841b0b4d 0x28ca62bc05900c2 0x2ef41c74c8b8c82) (w 0x814307438f9cbe 0x10a268fc305069a 0x27fc156497d92fa 0x4ca4ffc41701aa)) (q (w 0x9f40814d5781fa 0x33ae09e8cea8207 0x354a3d2c5230f49 0x13ac6ca4d538842) (w 0x166e31e859a89d7 0x3d9a6c6c4bf1c1d 0x8447b94d958712 0x30c629e8c309bb7)))) (q (q (q (w 0x33323b8c1390ee1 0x245e543d387a6 0x236129808c9797 0x31a2398c2530e61) (w 0x3440794c699c5e 0x7c603581f081e7 0x4625c1cbef1705 0x85601582e5042a)) (q (w 0x16bc28d82330b09 0x191c3008e3e999b 0x383e2528f049c03 0x1b1453d8aef160d) (w 0x2da2583c56f0a7a 0xc141284e2f8676 0x2e2e5c5833a84a3 0xf041388ea5075d))) (q (q (w 0x9c606980cf01aa 0x146a59ec4b11679 0x289e2e28a270466 0xa34008804b1355) (w 0x35cc0b98810851b 0x10145fd481189ca 0x16c44849ab8816 0x32547c380f49c7f)) (q (w 0x3d403084cc9d3b 0x11d423484cd94d6 0x1645c2865e9d53 0xf625c2c0f500c2) (w 0x143a771c0850abe 0x1e92287c00d01c2 0x13947b280110716 0x1e9619786128717)))))))) (q (q (q (q (q (q (q (w 0x31361978c4d1a95 0x5f40b98a9d1999 0x148c76287f709ca 0x3c962978d549ddb) (w 0x8d412f8c6d03f5 0x193420885b10422 0x36161678d849e97 0xea27b3c05f01e1)) (q (w 0x9b42dd82a11a3e 0x116449242a184de 0x3dce25582ae8753 0x224a7c9c05b1126) (w 0x192c6ad4fa980b6 0x35b46cd4d5b889e 0x3b6a6cdc5c70762 0x1a127d5c40b1dfe))) (q (q (w 0x329c1b38fad9ea2 0x217477088ad1f5f 0x13647d585fd199e 0x12ac7c987e10c9a) (w 0x286a7c9cfa90276 0xa841564a1b87c6 0x316a150c32f0552 0x7ea1f0c3e107be)) (q (w 0x173413c8fab9dca 0x89c117850c9f63 0x3ece00188ce845f 0x18da7dac37507b1) (w 0x112c7ac85c70242 0x3d662548645089e 0x113c6a8859509a5 0x165632284a90c66)))) (q (q (q (w 0x2d1c28881210c71 0x16542e38d6d1aa2 0x12a4322844f1eb2 0x113c32284a909ae) (w 0x26547c38f748a23 0x106420d8c9b14d6 0x2d1e46381968b2b 0x10b6197842d16f9)) (q (w 0x226a5becdb9109d 0x231c4278b7d032e 0x3b606a80ec96fb 0x60c28d856b1a95) (w 0x1f2c15482ad0b76 0x139429280ed0dce 0x22d2076c0d5065e 0x1ac45f80ed1a2a))) (q (q (w 0x2df2076cb7d0b3e 0x1df47c646e79a2a 0x2df42cf88bf0efb 0x22d407688d30856) (w 0x12ac7aa40ed8dce 0x12ac555844a8dcf 0x2dcc0c5840106ee 0x352479288bf116a)) (q (w 0xcbc2278b7d00d6 0x3b444d851111a6 0x22fa076c4c1077a 0x1cd45448ebb15ca) (w 0x2df445a8b73172e 0x254165844f1136 0x2d7a555c0ed10f2 0x6bc4fb8f1514ca))))) (q (q (q (q (w 0x32c46d8b3f0586 0x266c05d8273106a 0xb2c55580bb117e 0x3b443c81b3012a) (w 0x226c20b8b7d00d6 0x240455e499b889e 0x36ea480c4171c3e 0x2354522845907be)) (q (w 0x24dc4758a890852 0x105c34286830d12 0x172449a4aab86fa 0x278c75d4d519d0e) (w 0x125c78d49e3882e 0x34c55580f49e37 0x231c45f8901019e 0x113c44d8b7d00d6))) (q (q (w 0xbc09d82149557 0x8646fd817f100a 0xd7c6118ce302a6 0x3d434289370852) (w 0x2df403581b31556 0xa04227889b082e 0x56c51742159336 0x266c10a88b516e6)) (q (w 0x2df4227889b082e 0x1ce42df8a00842b 0x266e0ad8e2b1e9a 0x24ce49b876d1265) (w 0x266c04a83bd1b21 0x2df407688790982 0x1102076c8b5042a 0xef42f2444195fa)))) (q (q (q (w 0x3b6260821501da 0x1e7c374899d11dd 0x1c1445d42158f56 0x68424445e58dd2) (w 0x1a343b182ba8913 0x124c77348bb8d06 0x23ac5b18aae91df 0x23bc3ac8757126e)) (q (w 0x3b47d94757882e 0x22ec3ab80f491df 0x29b23abc8ef1152 0x124c69448bb962e) (w 0x3ecc47788a90916 0x22a479c8a6e9403 0x10ac6e88fb311de 0x28be7d988bf11de))) (q (q (w 0x213a555ca89174d 0x3272517ca2f0b3e 0x21e404a88ef0856 0x3b5a557cfb3145e) (w 0x24b439e856d08d2 0x22fc45a84e111aa 0x3ecc20b85290a5e 0x24b647788a90926)) (q (w 0x254165842b0ad2 0x2abc5378a2f10f2 0x3de2517c8ef1f66 0x18da557c6430aee) (w 0x22fa57ec601096e 0x213c4808df31402 0x1d5c2348dba9403 0x24dc64c842911a6)))))) (q (q (q (q (q (w 0x3d406780d30d0a 0x231c2288a0100d6 0x23bc45484170856 0x2d623abc84f1f66) (w 0x11d4475899d11ae 0x22d4664876b08d2 0x14a4297892d117e 0x22a420b8a2f0eae)) (q (w 0x2d1c4278fb311de 0x11346c18f108eaf 0xb0a46bc421096a 0x2f3c45f48ef84e6) (w 0x2f42496c1830316 0x1c14728865d019a 0x17743d5868d17aa 0x306402e82549403))) (q (q (w 0x34ac335865d0d8e 0x1c1437489e7177a 0xbdc18180d1019a 0x17742a28bd10f56) (w 0xc0e4c4831c80bb 0x2f440688a0100b9 0x1aac3c88e5e80bb 0xb740478c1b032a)) (q (w 0xe3a16fc6f505be 0x17c468182f91836 0x1e7c48687ab0dd2 0xb7c100832f0bba) (w 0xc0c100879f121a 0x279c5de8bd101a2 0xcbc3748b8f0e0a 0x15142ee87ab0d1a)))) (q (q (q (w 0x3af41d242df80ba 0xf1c2ca43038382 0x1c6439b8ba70b4e 0x13843b58773133a) (w 0xf344ca431d86ce 0x2a2418145458b4e 0x151439c87350d6e 0x57418e890f0a96)) (q (w 0x1004630838106f6 0x62c44a836700d6 0xc0e67088910c86 0x1db43c8c545121d) (w 0xe045bd8779126e 0x62c18184010ad6 0x178c0ae8367112a 0x6cc27485030a6e))) (q (q (w 0xd043f687668607 0x1fe453680c50186 0x2a442cd889b090a 0x206c181886b14d2) (w 0x178c0ad885702a6 0x6cc27485030a6e 0x2ac5238eb88607 0x1cbc346879501e2)) (q (w 0x22542a289950e72 0x246a055c5f109c2 0x14de2b6837b1a8e 0xc744878b930155) (w 0x14dc270806b112a 0x2edc27840ab86ce 0x2e9c52b85bd07ba 0x19a454485a70e4a))))) (q (q (q (q (w 0x120c23889370eda 0xd9c07a86850d12 0x384a29bc48500d6 0x1fbc055889d0606) (w 0x138422984511e06 0x295c1c08ba707ba 0x19ec03a40ab86ce 0x1adc603808d0406)) (q (w 0x11bc0108481075e 0x2ac3ba831d02ba 0xd9c5d38a5707ba 0x2b94449810900d6) (w 0x862298451112a 0x106c01e81890cfd 0x267407885a70fde 0x1a3449b876d0902))) (q (q (w 0x8438d87130e22 0x2254572889309c2 0x86229845100d6 0x226c18c864b1601) (w 0x215c22984e90042 0x860d984511336 0x2ae01085370ff1 0x18c1ee87ef1329)) (q (w 0x169c5d38a570b7a 0x120c49b876d1512 0xd9c07a86850d12 0xddc755406380d6) (w 0x2c940c180cb0fb6 0x26e41548bcd14ae 0x1ba43468a890ece 0x1ce439a80c50186)))) (q (q (q (w 0x16f40a985a717d2 0x13c427b88930b7e 0x152c5d28367121e 0x18c3fc83190c32) (w 0xcbc4cd8857112a 0xf1c20c874a82bb 0x2e9c52b85a707ba 0x5743b987190e6e)) (q (w 0x1fe418c8951113a 0x178c165886b00c6 0x225444d864b0156 0x266c42b84c106ce) (w 0x1ca2055c45308a2 0x11bc1ee815d8902 0x1c645e68ba714ae 0xd9c3ba87730d1a))) (q (q (w 0x34c439884028313 0x1b3c3758b750e56 0x2e9c52b83dd1d72 0x82c539848106ce) (w 0x16f427887ef1bd6 0x1ac1b385a708de 0xc0e44a84c10312 0x2a8a0aec46f02b9)) (q (w 0x1cac33a865500ea 0x8218ec3c70806 0x121443587f90596 0x215c22986630606) (w 0x8605584511336 0x2e9c1ee8bcd0e51 0x1ea4240871908de 0x2ae1b385dd076a))))))) (q (q (q (q (q (q (w 0x10641ee83ff0e95 0x2a242d38ba714ae 0x3d43428689126e 0x2254260806b06ce) (w 0x4fc65743038212 0x226c01083030fb6 0x22643258d908607 0x18c3d5886b0bb6)) (q (w 0x223c18187f91786 0x225444d802101ee 0x864cd885709d2 0x94c306803f1241) (w 0x5743f784f10cbe 0xf1c2de841b075e 0x295c2d3846f07ba 0x1c6c39c8775174e))) (q (q (w 0x841b388951786 0x266c42b84e901ee 0xc0e5e288628043 0x18d21ffc4931c19) (w 0x38042e2875d1c0e 0x193c40787770aee 0x100c4f1885c8807 0x13a452c8ec710ae)) (q (w 0x113c2cf885689ef 0xb441f585ed10ba 0x193c0d984f710a6 0x32ec42b44f790c6) (w 0x6cc42982d10b3e 0x29644f1453790c6 0x215c2cdc4e90a8b 0x14a442e85371d8e)))) (q (q (q (w 0x245a27bc86309ee 0x113c758453784a6 0x193c2cd88570bc7 0x193c2f1466390c6) (w 0x1c942378cd68bc7 0x1ac3e686b71472 0x177c35a87248ceb 0x38c4217833112be)) (q (w 0x60c33a8c5b0c4a 0x1ac28c851d0ad6 0x3c1a217c3770be2 0x62439c87ef0d1a) (w 0x1ac274885f1616 0x19d623783ae8313 0x217c21784df0312 0x24dc585418990ba))) (q (q (w 0x29640c48a570e26 0x10c20c4c48109d2 0xde424c8a5711da 0x178c42b84170312) (w 0x198c42e852914b2 0x13a443184f710ce 0x217c05541898982 0x176c3d5868d0982)) (q (w 0x17c46a540ab8312 0x193c68c41898ad6 0x122c42c87d5027a 0xcbc26d84930e62) (w 0x167c42e83eb10ce 0xb4442980d5012a 0x9b469d442f8366 0x23ac74b44f785f2))))) (q (q (q (q (w 0x220c48b466391e2 0x1724612467b812a 0x1cae1958a3e8d6b 0x17ca12cc25f04b1) (w 0x16cc2a5856b19ee 0x1f5420882590b6a 0xb6417c832b0e56 0x249c41d864f101e)) (q (w 0x13622f9c0950be2 0x193c09e8557120e 0x193c2088f570822 0x1cae2728529124e) (w 0x155c1318f0d1d99 0x13947078f570ab2 0x85c741811884c7 0x3dfc2c88ec5166e))) (q (q (w 0x19ec09d82630816 0x30f439587d504a6 0x17cc055885b09ca 0x254294840310ce) (w 0x249c41d864f0856 0x1c6c3468bcc8157 0xfe42088a450faa 0x241c782421790d2)) (q (w 0x100e24287f284c7 0x1adc1288bd50319 0x33c2f987050d1a 0x235456088670e8a) (w 0x98c716848b0962 0x21a4327885f0276 0x94c10b841710ba 0x249c41d806b0806)))) (q (q (q (w 0x205442d418d812a 0x1fc64f859b0b16 0x193c2588907095e 0x6343ea813d042e) (w 0x249c41d8e2710ba 0x6343ea813d09b2 0x249c41d864f042e 0x151441d418d8156)) (q (w 0x14bc055885d124e 0x249c41d842f031a 0x63609d84dc8157 0x2ae05585e310ad) (w 0x2ac42c84770129 0x93c3db81e8812b 0x253c73f40ab860a 0x39fc4a783fe842f))) (q (q (w 0x1af45ea8a4684c7 0x10be2978c988807 0x2f623180bd0ba1 0x3db226ec123039d) (w 0x2541814545812a 0x166e03e8acc8607 0x218a181c3031075 0x28a2f1c0950006)) (q (w 0x115422445f3827a 0x2e742e5867b8956 0x25466183770a3a 0x368452c88608e57) (w 0x39c395806118ae 0x1ea449b876d0e32 0x6cc27485d90f42 0x254431852b0342)))))) (q (q (q (q (q (w 0x9ec53082c68e57 0x1e5c0fd842301c2 0x1e56407817502de 0x340c1938fb11829) (w 0x15ac3ca8e4510ca 0x13947218b39166a 0x684295872b10b6 0x219c2f18857101e)) (q (w 0xf5a395c09510c6 0x340c193809501ce 0xe841af8c4f10ca 0x176c03587a90e32) (w 0x218c2818ae706ee 0x216c29180951076 0x374c0bd87f68f2b 0x3b3421185570f2e))) (q (q (w 0x14e447388d71b06 0x316c24584e50a46 0x218c2ec879f121a 0x115457947b7812a) (w 0x39146f08c011b4a 0x14e42818095189e 0x1fb642d84e50a46 0x145c3f687b710c9)) (q (w 0x215c2b5885b0f2a 0x1e5639588670bc6 0x219435083e10ce9 0xd841b48e4502d2) (w 0x29141d0815303fe 0x60c1bb81bf0382 0x1c64291851b0a32 0x1e7c3d486b7121a)))) (q (q (q (w 0x1e542ed806b0f56 0x219c42f885b09ca 0x254395883b10c6 0x1c2c5ee83868f2b) (w 0xf1c1ee846914d6 0x17d422c8a5a8e17 0x1ca443a8d408f6f 0x1c2c39287b70dd6)) (q (w 0x1ac52b83dd078e 0x243438c8a591a72 0x1e7c3d487050d6e 0x1e5427485db0f56) (w 0x217c2f1872b1076 0x25443188670a06 0x1c2e0148e588bc7 0x18462b85bd10c1))) (q (q (w 0x18ea395c0f50b4e 0x15dc2e2834319e6 0x178e18185e3111a 0x16723cac02d0439) (w 0x186442d854b14b2 0x218c2608e6d1b4a 0x2f1c4b2459d812a 0x198443384bd0686)) (q (w 0x36b422647b7812a 0x2bdc69385c701ae 0x12f43db88590c8e 0x39c2f188670686) (w 0x218a3dbc0950cc2 0x3b323f6c0950c5e 0x1f54675813d00f6 0x7240e687970fda))))) (q (q (q (q (w 0xb043ae82d7033e 0x173c2118421058e 0x1ee04a866101ce 0x3cf20e6cceb1e79) (w 0xe440258135027a 0x1a3403d844d039a 0x218c2f185d90f56 0x25433084ab01ce)) (q (w 0x2964775883a8097 0x265c1d0825306be 0x17643d4871900ce 0x3e8203dc09510c6) (w 0x315c43041cd8ab2 0x29642708c5f1986 0x7360d981cd10b6 0x3d2c43283e102b9))) (q (q (w 0x29141da8a590ab2 0x104412f81cd1076 0xddc4d6807b0faa 0x24dc42f880f089a) (w 0x1e7c48687a10eda 0x21742ec87a90e32 0x186c04a866110c6 0x110203dc32710b2)) (q (w 0x7321dac5cf05ae 0xddc4d683b51e1e 0x1d742f1885d101e 0xed604a86610842) (w 0x1f52220cee515f5 0x28e412482530be6 0x1ab402280490306 0x110441d82d71612)))) (q (q (q (w 0x172c210875d076a 0xcfc78a807b082a 0x2164255804b0672 0x24dc3d586b7101e) (w 0x1ea438c87a10eda 0x39c43185e30bb2 0x1edc30d80950cc2 0x111c2458e888097)) (q (w 0x1e7c486845508ea 0x218c2ec84690982 0x2e6c30b407b812a 0x11dc432855d08aa) (w 0xc9c78a883f05e6 0x39c3cf890d101e 0x176402584c10cc2 0xce63db809510c6))) (q (q (w 0xfbc0cc81cd03f5 0xb5c54a83771de6 0x2a1c28380511b5a 0x173c74482c70582) (w 0x115403d84751736 0x20fc12482f30402 0x1db449b880f132e 0x1c643cf890d0f42)) (q (w 0x11a4260866101ce 0x21742ec87a90096 0x1edc04a88630bc6 0x714795407b8672) (w 0x172c16382c105ae 0x3b9405c41cd8b9e 0xfe43f985cd0272 0x11e41eb82c70faa))))))))) (q (q (q (q (q (q (q (q (w 0x122c6d68cb3098a 0x73422384491a66 0x2fb422a890f10b6 0x1db4124847710ca) (w 0x17643d4875f0f42 0x39c43185e310ba 0x12c26080950cc2 0x1ec198832b0672)) (q (w 0x35c30b40b98f6e 0x34cc7ca8dad0ab6 0x39c2f184470892 0x42427084f2867f) (w 0xcfc0e68a8710b6 0x1db442f886508aa 0x178c42e85d90f42 0x25433080e710c6))) (q (q (w 0xcac19c804b0982 0xbcc3db807b0662 0x218c05c87af08ee 0x12c23a804b012a) (w 0x347c24b8b068097 0x1ee2b685f111be 0x2e611082250a19 0x1e7c4ce822f132e)) (q (w 0x8be33581cd8bba 0x35aa19cc32d0cd5 0x4d219fc8650926 0x32c09b8617021a) (w 0x1894685848b0bde 0x15ac1a382450c52 0xcbc04a88630c36 0x4360f9804b10a6)))) (q (q (q (w 0x3aa2122c40918c9 0x9143ea8cb3092a 0x95c08685af1702 0x24343d5868d10be) (w 0x17543d4875f0f3e 0x12c429809510c6 0x11dc43284790fe6 0x185a086c30310b2)) (q (w 0x4341898ddd15c2 0x11dc4328303101e 0x43642c84790fe6 0x43452c822d1d51) (w 0x1c643d5868d10be 0x21642ea87a90ebe 0x254431804b10a6 0x152c2aa874e821b))) (q (q (w 0x3e62122c47710ca 0x216c52c890f1d46 0x434295853110ba 0x21942348475048a) (w 0x1e7c48687a10eda 0x11dc2ea87a90e32 0x25443188590606 0x91623589c0821b)) (q (w 0x43442b87b1067d 0x218c42c804b10a6 0xfec754410d812a 0x1ea4346875f098a) (w 0x214c42f85d90f56 0x216404a88630096 0x219c6d38f9c867f 0x216419f848b021a))))) (q (q (q (q (w 0xab2086c2bd10ca 0xcbc0c58a7118ce 0x219215ec7ab0dd2 0x434254880f1bce) (w 0x329c59d87d4867f 0x43425484850fe6 0x151419f87ab0d1a 0x43426080d8867f)) (q (w 0x1ea438c879f10ba 0x12c42b88530bb2 0x186c19f809510c6 0x104458283a481b3) (w 0x152c2d8833f87f2 0x43442d8a59121e 0x15b474d873a876b 0x340c2a58d1f0ade))) (q (q (w 0x14c448c85ad0be2 0xc0c42f83b509d2 0x1eac382832f10ba 0x1c643d088f70eda) (w 0x219c42985d90f52 0x254431804b01b2 0x12c4a48852876b 0x126c1d386748883)) (q (w 0xbe46bb43a78eaa 0xe9c36686c304aa 0x347c2b7856d0c5e 0x21942f88d0311be) (w 0x130442f83b50c9a 0x217418181b3021a 0x1e8447b842b065e 0x1c14220879f121a)))) (q (q (q (w 0x12c42985d90f56 0x364433809510c6 0x3a643748dec874f 0x21942ec8d030f56) (w 0x218c42b87b101aa 0xed60258853012a 0x340c4328d930b39 0xcbc1da83a70ad6)) (q (w 0x214c42e80d910ce 0x254431804b021a 0xe9e1978a8281b3 0xe9c2b5833f0b65) (w 0x24dc48687190882 0x1e843cf87a90e0a 0x19342ec8ebf0f56 0x14ac025810d10a6))) (q (q (w 0x254431830301b2 0xf9c1c789e6867f 0x120423789c0871f 0x237c1f3838f03ce) (w 0x1ba447b890d1a3e 0x1eac3d0879f0e0a 0x21942f885d91a06 0x214c42f832f067e)) (q (w 0x140c04a88630096 0x2cf4433404b81b2 0x203c18180d90096 0x2f6c746404b821a) (w 0x3664ca8428812b 0x2682086c3f10395 0x12b477d41cb8c9a 0x99c17f8a408607)))))) (q (q (q (q (q (w 0x128c2568c3e867f 0x62c4c58612871f 0x148c66a43a7865e 0xccc35f43b589ca) (w 0x134a199c5f704da 0x12bc5fd44418c9a 0x12d45fd44ad894a 0x25c1fb44f38976)) (q (w 0x8de2038236812f 0x1624123809907ed 0x11c04b4099916e 0x224402d89ce812f) (w 0x1fc256889f09e6 0x1d4c3028100848f 0x2240438bfb03f6 0x1fc03e88230116))) (q (q (w 0x262080c24700ee 0x224411b889f1b7e 0x10c027804d10de 0x2fec3a980e301ca) (w 0x3fc07d81fb0196 0x4040998d57026a 0x1fc03e81391046 0x224204cc24700ee)) (q (w 0x14c44f80e51e72 0x25c05183e9080e 0x7ec1a3823b046a 0x163445b8f1510de) (w 0x177c3e540539046 0x101c1fb856b0c4a 0x3ce445a889f0be2 0x32c072889100b6)))) (q (q (q (w 0x14c0f98e9313de 0x22dc78a886f064e 0x383a029c8230b1a 0x227c00188b30c9e) (w 0x227c20888b71e72 0x22dc78a886f1e72 0x208c03e80990b1a 0x394448807f17f6)) (q (w 0x14c5fd80ff025e 0x264123807f0272 0x104422405380fa 0x30c2020c8af0b3e) (w 0x1f2c68f86250456 0x1042ef87030f7e 0x398c15482ad04da 0x17c426d849918f6))) (q (q (w 0x37c448805b116a 0x1d4c07d812f0196 0x91c03b813900a6 0x22dc78a886f064e) (w 0x208c03e80990b1a 0x109417584668083 0x49c5fd81fb0ea6 0x1040458089010e)) (q (w 0x1fc03b82470132 0x452020c82300fa 0x4e441181fb05c6 0x872029c0890082) (w 0xf9c39d409782a6 0xd3446f86251766 0x1f043da8705121a 0x37e1f38c2e8133))))) (q (q (q (q (w 0x2382080c8df0c4a 0x224461784990bf2 0x7c2ec88b31282 0x1f2450e89910e7e) (w 0x26456181010f8e 0x22bc71a82870b82 0x7e2408477113e 0x237c31280df1585)) (q (w 0x1b4c338890d0f82 0x26400f828a8133 0xbcc00fc8af0902 0x45445b88b50bde) (w 0x7f453a89a51a1e 0x4e45fd845700a6 0x22c19380fb0082 0x30c02580b50256))) (q (q (w 0x7ec10d8fb480a7 0x2d6206811505c6 0x11dc45a83130229 0x208c02980b5113e) (w 0x22407d80410272 0x19c42f289da80a7 0x4e40298110816b 0x12b2029c0fb0082)) (q (w 0xfe456a889f081a 0x84404d80a100aa 0x14c097848b022a 0x3ec02081391046) (w 0x286057811080a7 0x3ec020813900a6 0x10409c80a080a7 0x5544be40a181f6)))) (q (q (q (w 0x237c72786eb10ea 0x23ac4868431154a 0x2c6c21440af882e 0x2bc3da872f1586) (w 0x21bc16082cd108a 0x17c426d88b308de 0xf1420684170006 0x12c42568891116e)) (q (w 0x2cc23b889f0956 0xc4c02588b50222 0x4b4245808914da 0x208c45780a10262) (w 0x3ec05380410272 0x3ec08a82f300a6 0xb92029c0410272 0x10441ba8ee30192))) (q (q (w 0x4e423b889f095a 0x182414080530082 0x103c2ad83d880a7 0x16c44884f306ea) (w 0x14e0208053116a 0x226a050c59f1159 0x15dc0de40b38eae 0x40625289e481bf)) (q (w 0x15bc0c78cdd0461 0x2dd2088c3350452 0x1ba45ca41279312 0x4b62548e2e8257) (w 0x305a098c7a3039d 0x21043ed85d900ca 0x8a6001889c83e7 0xb12118c0030ff1))))))) (q (q (q (q (q (q (w 0x224a11ac0450086 0x31f402542378006 0xcd6105828a848f 0x223a0e7c309039e) (w 0xc44843e980b6 0x2b0c36b828a87ef 0x21e423b886c880f 0x3534324864f081b)) (q (w 0x149c58e8cc0884b 0x204c2928f7108af 0x26346b044678c92 0x119e29284670c92) (w 0x9c4577824f1241 0xda4237887d0e76 0x10a45528e7f17fa 0x1204475890d0e06))) (q (q (w 0x1a14341868b126e 0x21cc035841701ea 0x2b941688281107a 0x21e4272877710f6) (w 0x21b4227886b08ce 0x3e042d94271884a 0x141e01986ec89e7 0x9c2279c4cf09e5)) (q (w 0x21b4227886b032e 0x320a138c42510e6 0x31ba138c27108ce 0x3dbc4af842587f6) (w 0xbd471a44679cfe 0x11d423484670a4f 0x1a2c4bb87031d4e 0x119e03580f50d0a)))) (q (q (q (w 0x151673f8efd1399 0x1ddc46988c708cd 0x213c05d804b09ca 0x12267d884888b13) (w 0x2d2c2c482cd1c76 0x16262728525187a 0x29242cc85430911 0x13942928c3d059a)) (q (w 0x16764de80148913 0x181a2c4c4770b11 0x274c4ac446188c2 0x192471e8d608bc7) (w 0x162613885890bcb 0x300413d84231a19 0x17ce29284e50a72 0x51a244c4891c75))) (q (q (w 0x17c420345f7896e 0x192c227811a880f 0x181e1b7800a8bf3 0x152c330c5bb1585) (w 0x19c43df84fb050e 0x25f439c873702a6 0x1afe18084170852 0x1b3602d864b111d)) (q (w 0x3a8236bc0ed1151 0xc0420346ed87de 0x28da3a7c04b1156 0x101c40347558c0a) (w 0xb92203c04b0602 0x1214203475d8276 0xac017874f0eba 0x34942a5855902a6))))) (q (q (q (q (w 0x1ddc05d8ce31846 0xae2f286d709ca 0xbe27d85071ead 0x113c26785911efd) (w 0xad43aa44078c9e 0xc841f9851d0016 0xb9426c8f7f16c2 0x1405d852509ca)) (q (w 0x141e09d8320899f 0x15e42d982491455 0x14942f786050c0e 0x2ba22c8c0bb0096) (w 0x109c15a83bb1d42 0x141c2c88d0d05e2 0xb457285e5099e 0x1c13c8e830a96))) (q (q (w 0x101c2ab8371000a 0xbc2ac81fb1efa 0x341461e80bb0c9e 0xbe272844f0a4a) (w 0x210c1808a1d1499 0x12c015835f005e 0xae2f286d70176 0x17cc56f846118a1)) (q (w 0x156427c84fb0066 0x13943bb852503de 0x9e45298e4c805f 0xbc6e981fb0aae) (w 0x149461e80bb11ce 0x2f6440f85e509ca 0x1dc4190402f8056 0x18144fc82f108be)))) (q (q (q (w 0x41e13c8f15020e 0xfb41f88f7d026d 0x2b143ee81071c9a 0x14643e082b90e0a) (w 0x155c2c78ac30a36 0x374c0fd8f150a96 0x210c40f84e5187a 0x41e05d804b0602)) (q (w 0x156427c835f0d7d 0x17c46a68b11020e 0x1ddc455802f111e 0x14942f286d709ca) (w 0xac5ec80bb0096 0x390a015c58904e2 0xae138802b0912 0x17343ec843f0bc5))) (q (q (w 0x68416682bf058a 0x3ba017c52d19a6 0x297c2144107883a 0x7be4378a5f13ea) (w 0x1a12138c41f12c1 0xb4215ac0f51246 0xc1436142f18502 0x101e33082868643)) (q (w 0x224220ec05b0ff1 0x117e32c841f9336 0x1132230c9770515 0x1ff2244c3890976) (w 0x3dc02544cf9336 0x227a2c4c99b0a0f 0x178e42185919336 0x346a2f2c02b0b21)))))) (q (q (q (q (q (w 0x1f7440c80e71796 0x207c2658685194e 0xc040d085291f3e 0x17ce71e86d7059a) (w 0x32940178c811cc1 0x227c40f85290be6 0x210c16681a10056 0x1ca2f2c86d0bca)) (q (w 0x21b2039c7271cc2 0x12143fd45f39cc2 0x1ef235fc0c50cc3 0xc8c15f81830196) (w 0xb2c03988431b66 0x22ec534815304e6 0x207c2f989750d7e 0x14a451283bd04e6))) (q (q (w 0x179402582cb1b66 0x30c330407390da 0x27dc59886bf0f26 0xef403982730596) (w 0x12c1658a251b66 0x1ce294886d0bca 0x3a841d88405143d 0xec624284ce8647)) (q (w 0x38b424589c318b5 0x17142e581010016 0x147c28e856b0af2 0x1bb419143bd8276) (w 0x2d841de43238c9e 0x32c09d841f082e 0x12c57282b9000a 0xac294864f144a)))) (q (q (q (w 0xac1d845e581ce 0x14a43278a250096 0x355407545e58bca 0x17ce002800701d7) (w 0x14003852901d5 0x12a2f2c5e501d7 0x3ac165805b083e 0x17940768a9f1aaa)) (q (w 0x19622f2c5290056 0x2a7c6aa80eb059a 0xef43f846bf8a52 0xc8c4208485082e) (w 0x32c0158d491aaa 0x14a432782b9000a 0x179435f80ed059a 0xef629485f315ca))) (q (q (w 0xae41918c0f10a1 0x1afc66c8d49130e 0x1432785290056 0x22da2f2c0eb077a) (w 0xc8c60785f39336 0x355415c841f00b6 0x140158cd91a92 0x3ac512804b077a)) (q (w 0x3ae2f285290c9e 0x2c9a1dec5f310a1 0x2b8a2f2c7770aee 0x1afe3bb85770b8a) (w 0x16cc28f804d1445 0xf42221c4c70886 0x2dc2d98a31080a 0x2de02687691446))))) (q (q (q (q (w 0x147a191c04f0645 0x19da05bc443016e 0x65c16843d18276 0x4a477b444390e6) (w 0x21542058e2d1dc6 0x12143fa8a6d0202 0x15e42bd83d10886 0x35241ba8323016e)) (q (w 0x17142e685cb19b2 0x21ac015881301d6 0x14a43278be301da 0xb3c78840b780e6) (w 0xac6a483230886 0x3c42094c5290c9e 0x4a45898323032e 0x2dc294802b10e6))) (q (q (w 0x3554039886b17c6 0xd7205bc0730a52 0x1824191851d156a 0xae415b82b301d6) (w 0xac294864f1a92 0x12c02d845e81d7 0x3b406e80ea8253 0xac1668d550252)) (q (w 0x2b94294864f144a 0x1ca05bc073016e 0x32ac1de40eb95ca 0x41c14385bb18d6) (w 0x1bfc34287c70ce2 0x21145cb84cb0e72 0x65e18088411092 0x2fec4d58a170675)))) (q (q (q (w 0x20cc4cd85c50c6a 0xef43bb85771c02 0x193c512804b0056 0x376c08a42b38a52) (w 0x7c208807d08c6 0x3c5451f81fd0fbe 0x11bc2f88301064e 0x28f43e3401f8276)) (q (w 0x122c2568c5b1dc6 0x4ec50c84d90ad6 0x26ac2568146856f 0x2ba0a3c13b0816) (w 0x2b0c69b87b504d6 0xf644fc854b09be 0x1c01882e7084e 0x1040298821022a))) (q (q (w 0x69c0fd80fd1f46 0x122c25784ad197e 0x51c26c8e0f056e 0xc04457813b003e) (w 0x11bc2f883b1082e 0x65c20f82b30902 0xb3409480ed0096 0x193c51280b701d6)) (q (w 0x266c039802b0a52 0xac09480ed032e 0x1cc3278a250096 0x355407582cd0a52) (w 0x208a003c52900e6 0xb34003880b1336 0xac512804b01d6 0x1e03985290c9e)))))))) (q (q (q (q (q (q (w 0x14a46aa844310d5 0x41a00fc00700e6 0x12c439830118d6 0x1a34338890d0be2) (w 0x2e5c39c872f0e0a 0x7542d280ed10d6 0x266c41e801f1b66 0xac43785030096)) (q (w 0xc7200fc073000e 0x295c5d380cf06f2 0x15c65380f10e4a 0x1cd434686b71512) (w 0x1ac2428b970e72 0x20f44358be301da 0x297c00f898d1aaa 0x193c003802b10de))) (q (q (w 0x21ba003c0730a52 0x11dc003401f8b12 0x32b44a187b88083 0xc042a783310656) (w 0x912029c49306fe 0x37c41ff82bb08f6 0x1efc3af87b5121a 0x21e2029c05303d2)) (q (w 0x2be020807380b6 0x21ac0038b811509 0x2de0208879015e 0x204c12e8b1d0c21) (w 0x3f623c8da281d7 0x20f440983891052 0x2bc435802b003e 0x1c02088790c92)))) (q (q (q (w 0x28c42bd80fc820f 0x41c42a855b01d6 0x2bc00f883d016e 0x204c02088790c92) (w 0x7e00385290056 0x266c42740af930e 0x12343f840b7916a 0x3ae4cd880b08f2)) (q (w 0x173428f843f1115 0x3ac61e857b034e 0x2a4c23383bc81d7 0xe540758823108a) (w 0x2bc6a480070856 0x14a400f8a250096 0x12c05780b70056 0xac294801f144a))) (q (q (w 0x352400384c108a2 0x1f1c61b40af8082 0xc0405584610eb2 0x12c0ad84930be2) (w 0x15144a78df0816f 0x109413186eb1382 0x2dc457847b08d6 0x211205bc4930096)) (q (w 0x147a029c84900a6 0xd62075c5790712 0x1f6429c8599023a 0x2bc003852919b6) (w 0x173400f82cd1f3e 0x162445a40fd9b5e 0x1c05786490056 0xb340d080fc820f))))) (q (q (q (q (w 0x20d444d8107109e 0x2bc324801f0082 0x2bc32487570083 0x14e2f8805281fb) (w 0x370c01786fd1e9d 0x3f4020801f000e 0xac28180b700a6 0x1c020828101fa)) (q (w 0xac329804a8057 0x130429480410856 0x29ba00fc01f000e 0x7c003802b88ee) (w 0x2d2444e4007815e 0x3df447c8e08803f 0x7ec53684f909f6 0x139466a857b0b1e))) (q (q (w 0x32841378e4e805f 0x23ac58a84291a0e 0x1a14341846f126e 0x361c2728d7118f6) (w 0x16c3ab84171196 0x227406a801f10a2 0x4ca00fc529000e 0x13a41de40418276)) (q (w 0x3c9479740538366 0x14e02988b7003e 0xef4057c6491ac1 0x14e0d9805311a6) (w 0x2e9405bc19d1669 0xbcc17f8807091a 0x2e0453b40fd9072 0x201c1308f4707b6)))) (q (q (q (w 0x2e1423c87eb14ce 0x3f42658685194e 0x234c5378457116e 0x7c465883908ee) (w 0x1c02988510a5a 0x3f46dc88aa81fb 0x14e00f805310a2 0x267a07ec94d003d)) (q (w 0x20e42bd8a6d09ce 0x7c21580f7037a 0x3f445580530096 0x12c015898c803f) (w 0x7c428852d00a6 0x1e6a00fc0fd1156 0x26344088d730052 0x251a015c52509ca))) (q (q (w 0x7e07e88ab003e 0x1d5a029c58f09f5 0x25dc50880fd80b6 0x41e06a80ef0d0a) (w 0xca427b411d800e 0x12c16783ea8253 0x2f5a08ec01f023a 0x160c6904147897a)) (q (w 0x92c49f8550832f 0x1bac4e0878703c6 0x189422c83cd07ce 0x1f345d7860f064a) (w 0x99c2f880b50f82 0x117435d40b58602 0x7561f38c311382 0x308a05ac32f0169)))))) (q (q (q (q (w 0x12dc64341e38a2a 0x2d630480b4848b 0x28ca131c63d1465 0xd14099426f897a) (w 0x29b47ad41338112 0x180407f8e250da2 0x43c03e86d08567 0x3d9c150410f8266)) (q (w 0x1ed434186e90543 0x341c33187450dfa 0xade20b832f01aa 0x313215dcf1d0d05) (w 0x2c73e431d860e 0x17c418e87f88647 0xd161c6851e863b 0x22443ef80d50e61))) (q (q (w 0xef667d888e8763 0xffe44f80f71089 0x112a20fc0211121 0x181c61144259e22) (w 0xfec6c4442782fa 0x11a45c28e9d075e 0xd4c1278f6e8887 0x24343818c1f0c52)) (q (w 0x115e19786830d16 0x115c55e80cd0885 0x34544214457865e 0x2cc1de8abf113e) (w 0x268c212445d8096 0x11861f38924884b 0x1204486846f1a96 0x10941bb8a570e22)))) (q (q (w 0x17c4215829f0916 0xf74266442586ce 0x1c542378a57174e 0x1f343e4868d0902) (w 0x210c1b38425064a 0x109600386d71146 0x3dc231c477109d 0x10ac1ff8425095b)) (w 0x14a45168bd908ba 0x3524321801f1b0a 0x1ffc0070096 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,991319),(3,16711999542),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(15,139654688727166),(16,117654522871849),(17,7674638256168252850309),(21,1121523316177674409),(22,1613965),(23,42706297434959697310337973188503511188),(26,59243416400319521383055493),(30,1612345298024325127),(32,8302034736750716469390),(37,1474612),(41,9482702941756369682596),(43,153937466695687),(45,2072663),(46,572023680243523613),(49,477437089529798685),(52,1040433780048076967),(57,100063880339510),(61,520014601475679303397539857311318202220606),(70,2751758353),(71,210015244632123),(73,43985028694024),(74,487340844135886003878742332143037158408220),(75,8707709976289488240677),(76,420610109544316316246481772471396363313196),(79,8228184702363708260488),(80,8486529149602854527017),(84,1270064574820999191),(85,563017030408970281),(87,139104932896936),(88,1153061707238965410),(89,16913186940),(90,4686036000754431860777),(91,1044962122311000233),(92,1612345296145489967),(93,127008962437301),(94,9224389968030521000091),(96,63475284052849770200481939),(107,1130507972356915350),(108,102762605728309663215173636),(111,1148554809681158270),(117,1044962121573064870),(118,138555177050236),(121,56628540227591),(123,1026920227353051177),(126,1015895),(128,1126023616599310493),(129,118210050556051),(130,23018520584),(131,5838921781),(134,15436669071),(135,42373645526096368761749253812720402577),(136,1052357243690982082456530075695),(139,1004406081533935756),(141,9445872500154771898583),(142,1121523312150691927),(143,7674638251220450508936),(145,8121065517),(147,14647975868945192624151),(148,68723436609558),(149,1950104272545177622),(150,77380661308241984993198242),(152,572025880273846332),(153,9408839372927153684625),(160,762603102947862041928107343876),(161,13691822245),(162,140754468438189),(163,9408879927867479441540),(164,1139538264174731440),(168,17114833059),(174,4612163452769883766800),(177,180326417145864),(178,10773348927599370633253),(179,10773348923201055662084),(180,10773348927599370608644),(191,810742502202318980),(192,1026915284316102788),(196,1720506457818898487),(198,1153045214162190493),(201,66526762426423),(202,10847144907794660253702),(203,9445881510652964102334),(212,1139534965237276850),(213,819750800968704134),(214,1823980390281453574),(215,1035923583082487942),(216,1035927981531652230),(219,1117016417612955768),(221,6493974569610130817159),(222,1121527164602982526),(225,10920963408737201324040),(227,130307497435268),(229,9335124485567065891024),(230,66527366266927),(231,14020912674531866746925),(233,262474420123940274566078980100),(234,4605269959736819726199473570333353615672328236),(235,9224173766658688598148),(241,75264192600718290529656996),(244,1711436586065633325),(245,38085074311363111413989420),(247,13135613129711046983734),(248,15237474529527617470473),(249,963862688898687062),(250,102762605831893554693193732),(251,180326417072145),(252,463918594536169510),(253,102266259734690),(260,1612420073472712742),(262,8120623111),(263,1031448572636569773),(264,105016045478050),(265,66526292402217),(266,13909308940825219350550),(267,210564999929897),(276,139652339056761),(278,1585447395251576900),(279,117572500547026714999865388),(280,117658214146076),(282,855785096552194183),(283,126458199482470),(288,67102983767830900373586054),(289,9335083925129450070164),(290,1148554809681076321),(291,77380587633839737316589620),(296,175930249420817),(300,102266460979345),(305,1148557009912316066),(311,1153061709319692450),(312,14648255179535881527337),(315,118209647976595),(319,71333560125763489279221905),(321,9445872504003733766317),(326,549710062575035626820522451094),(329,139104060465340),(331,572024230267830320),(336,63144820938464126347811295916869361686),(343,1139534415682314385),(344,391851654515187765),(345,42373828151974209794460550657968603281),(346,9445872479805886726152),(347,38388006936212297639977001),(349,1265581322467655735),(350,933473892974127122781447839785),(362,136351858475049),(365,4464571480832150511656),(366,1396149423549374502),(367,38387859362267956112711720),(368,126941712344346214680379418),(370,76168968238295280820322444),(374,8781695141208258961583),(375,124258908332187),(376,101717040758837),(385,1153061707440578720),(389,1387177408264028189),(393,1139514621251829917),(398,64683287305559537762353207),(399,140203706269883),(400,15089999660526044921902),(401,8043730788922128744582),(402,1720444885033271351),(409,15385156547615750807578),(410,1387168612640792621),(411,56825896815999337094086789),(412,14352044305545041469484),(413,1148522920622260386),(414,1148557008704020642),(415,279253417023897629),(418,8781695141207319298183),(419,1144045709810942134),(424,175934544527408),(427,887298196832829572),(428,896305396087570564),(429,950348591616016516),(430,124804368744580),(433,195719848542285),(434,162196755726342),(440,13691822212),(441,1026940575633998021),(442,15302434948),(447,6308945927),(453,9187519006129992007815),(455,9408852910117939150934),(456,126457663250566),(457,9445872503453977575592),(458,7181353014),(467,4686017990757190131753),(468,3911142141423226830924),(469,114859317102700197466578997),(470,196819762864198),(471,1837526928123871308),(472,68916667573070736730284073),(473,923326993851793540),(474,127008962420909),(475,180325276221481),(476,932334193106534532),(478,8412724221587978780758),(479,986377388634980484),(480,224855966539780),(481,119860593524899),(484,8412548563055132721192),(485,22012338246),(488,1013409982522040374),(489,76775349870719781284741294),(490,1121523316177870989),(491,9150440845105727586454),(496,1720444885033164879),(500,139103255052384),(501,140204444541112),(507,125358687854692),(511,1121523316110852148),(512,3800484181234002763814),(513,693278460674062243941813731334),(515,14020912673431214325813),(518,138553498976310),(521,140754468831293),(526,139102583488540),(527,125358687567913),(531,75264155698216895199486085),(534,38387453520383686658678806),(535,140204444524760),(537,1022608598670481767612419940439),(541,9150593988936689303702),(544,1139534415682797776),(545,5679389159041817391331932924993554),(555,38387453533895584314220585),(557,224308828790845),(559,9335079439671092756533),(560,33551602636447383093428300),(561,138549740183592),(563,572015433302319145),(580,1040449725517127830),(582,1153060604506030237),(583,9408965495159814340742),(584,436896997912526856),(590,8781695141208057888974),(591,38085074455495893823635532),(598,9298185933381731885142),(613,229254952878133),(614,10330654112321108541495),(615,1026906480504545308),(616,32947139744644019507281964),(621,572025878461734967),(622,14020097521899532681261),(625,208924121587765),(627,139104932896956),(629,9445872514449094074537),(630,1531279405287620645),(633,42540123653076979063923668305113956513),(643,1026874047126208553),(647,69521425950599287018021011),(648,140204444491991),(649,38387896273771052065546287),(656,3984951637365066612804),(659,20670013493),(667,4026867729),(673,1044936280432255139),(675,175942530408493),(676,262474118076930293647676858374),(679,572008833883799605),(680,1639370194458083372),(681,1639378441399271468),(691,1720444882952634419),(692,1121523865598214328),(697,1648378493358686254),(698,38085258972476226283339822),(706,71939646596776408078729384),(709,1144045712428351662),(710,140200551743650),(712,1026943866785669161),(714,7261914758813403911698705398923268),(717,7674624745370176069774),(718,8338856175002692501651),(719,56630687752233),(723,22817841234),(724,14811038588914363713847305),(737,1927607717301207090),(751,28790415382),(753,1026943871617859637),(754,1153061709051388094),(756,13691822215),(761,1144039658133823529),(763,9408825870374608806038),(764,1139547610023682263),(769,77078282310919730769502370),(777,38387896273771049448300582),(782,126035202667773253900558386),(783,67102135271651103980306574),(789,1153060609606852813),(790,9482775003198496850098),(791,991249),(808,213856219611140),(810,216055242866692),(811,68727597301805),(812,139102583586856),(813,15827612679809471152133),(814,222652312633348),(815,224851335888900),(816,123155772317792),(817,15237402456538739040278),(818,26297162157928486757777430),(819,1724939137335443543),(820,3481897),(821,1751958533056086060),(822,828762948495523990),(823,1769972931565568044),(824,3547445),(825,1265559329550417942),(826,1837537374558077004),(827,100066028134454),(828,3318029),(829,9150589481488435691670),(830,3252503),(831,3173083187703512612868),(832,1256562576193077324),(835,3449113),(837,3514649),(838,3547417),(839,3186971),(841,3350811),(842,3514653),(843,21476401329),(845,3219749),(846,3252517),(848,3350821),(849,3186983),(851,3252519),(852,262470492037476325645896499244),(853,3350823),(854,8191322751510926254246),(855,11363649245956488470569),(856,34088082022438),(857,1153058409173917865),(858,1148554809278128307),(859,3547433),(860,631418941572030871145016434838),(862,1783483730447679532),(863,1153061709051388129),(864,1819512527466643500),(865,1842030525603495980),(866,1751958535203831884),(870,1157564209166991456),(871,1769972933713313868),(872,9408654724793481052317),(874,2531609),(875,138555176222816),(876,3726683693039764258852),(878,13909417040410885677094),(879,9445795942809799565457),(881,1044961022799618212),(882,4685936921012873895977),(883,1121520016703504582),(884,3547447),(885,1824016129241759820),(887,115461750888651257893732446),(888,1860056472475123774),(889,1139547608681193629),(890,307041168527758110209454997532),(892,4685936895723636596744),(893,66526225334325),(898,3547457),(899,13909844948905871671304),(901,8707908163810150654085),(902,3285319),(903,1148536114828992690),(906,3449161),(907,1153060608063037614),(908,3514697),(910,1878068121400131634),(911,1945622115810689074),(912,1148555359906676919),(913,11364347410013281091637),(914,1333121018059104264),(916,32040076400018327283007504),(917,107606942992735544608718888),(918,80273342496875),(920,34087612104721),(921,9371765713854255521845),(923,3514709),(925,4612163442872735350828),(927,3449175),(928,63473212971790566438557358302467293212),(929,18790670343),(931,196266852524068),(932,139104865665144),(933,37480611550192178326765596),(934,9150404781668655661109),(937,1026900988382969956),(939,16912449623),(943,3514721),(944,1134987379439861884),(946,1143994578694602878),(947,963850593599782998),(948,819735405523927094),(950,3416421),(951,2924825),(952,67102135271651103778979985),(955,140204444541154),(957,3449191),(958,1148554809681158358),(959,5963283469650676715366618245554181),(966,1035908187637710950),(968,881516070577031669126642319364),(969,1008886589873487968),(970,8707750515283405938852),(972,657604719426961424),(974,169331434889252),(978,4686022494356817502246),(982,7342659925882862485639),(983,8120664112),(985,138548934582325),(993,3137893),(994,762603102947862041928107630598),(1000,1117012568181407864),(1010,981897982156013608),(1019,129757876101284),(1028,140204712976574),(1030,9187307307257403064453),(1034,9445804950009323200717),(1035,66524480446514),(1036,1040449722765156487),(1038,1040432680737775752),(1042,224307687710798),(1043,140204443983974),(1044,127006881996969),(1045,16980295843),(1046,66524480462901),(1047,1035946675980648595),(1049,9408974512256620175567),(1051,12619104324228106305558),(1055,8120680508),(1061,11806744970122809753660),(1082,1819524075560099884),(1087,139653278580805),(1088,77380587570814081209483421),(1090,1153045214564909263),(1091,1724912745834659862),(1092,1116972980930379896),(1093,1040432131183337622),(1094,1148544913740587177),(1099,886432171481282706975266553959),(1106,124830151204862004552196151),(1112,1612356293946564646),(1122,1612464595372122159),(1124,7220844858558730357709732093394993),(1126,13691822217),(1130,1540287703718486098),(1132,828761848849604741),(1133,855785096552554646),(1134,6936804533563372576901),(1135,1720444885033271358),(1136,188022797295638),(1137,1720444882952806462),(1138,1720444882952609847),(1139,127008962699471),(1140,169328817659957),(1141,3383639),(1143,828762948898177174),(1144,3383607),(1145,2547993),(1146,34088551882774),(1147,3416445),(1149,1071984270166614182),(1150,18791194679),(1151,1153061708313116883),(1152,56630687637526),(1153,5369282568),(1154,1396149973305188390),(1156,423386197755600918),(1157,140754603188429),(1158,3383679),(1159,195720318345317),(1160,169328347856925),(1161,169330361147421),(1162,140204713124076),(1165,1612349146651205702),(1166,3137657),(1167,824256600089084054),(1170,32040076422541273759072332),(1172,210562987049040),(1173,9445881510652762488994),(1174,77078319190838247581622311),(1175,13909417057456000319541),(1176,1148519072331514006),(1177,27985223716),(1178,1148519072331612310),(1179,3416405),(1180,1139538264443338948),(1181,1319612968828518444),(1182,34088887427122),(1186,11275468921),(1187,139648446742625),(1189,1720444884831944759),(1190,136904701649111),(1193,1139530566855147724),(1194,572008833749540902),(1195,14093884496543895789647),(1197,169328482099236),(1198,140754468774076),(1199,32039854985043497118449708),(1201,846777897163399315),(1203,3088693),(1204,175926021595181),(1205,66524144902180),(1206,1013428677844189207),(1207,1153061709319880919),(1208,1153060609606459549),(1209,1044961022799544357),(1211,3416373),(1212,140754468577468),(1213,32988906012694),(1215,369332556396904484),(1216,1044962114592628775),(1217,454917442998018084),(1218,8781695141206178586793),(1220,1261074419808641029),(1222,1153058409375244457),(1223,140754468438125),(1224,3449209),(1225,846777897163571333),(1226,3911083585281550499844),(1227,8120680496),(1228,69827109331031),(1229,6778429481),(1230,3383655),(1231,139654889193569),(1235,22817570867),(1236,70126220762169645747806343),(1237,1026944424730042468),(1239,4685909891718528278550),(1240,968375087236669494),(1241,9445746397715132317841),(1242,140204712927415),(1243,767611684168060962188527058950),(1244,1396185707164614694),(1245,1148557008301646014),(1247,38388007003776739558539324),(1248,33551602663466231273193518),(1250,1724930340168548422),(1251,436900845464985608),(1252,123625283092460846325055492),(1253,1153061709319880926),(1255,138553766740065),(1256,180324604641285),(1258,1139514621721690274),(1259,15302434981),(1260,4685936917164583174191),(1262,7564052382712339865754),(1263,828762948898160788),(1264,1153060604975890594),(1265,56630687858729),(1267,175930383720496),(1268,110025385198003785904521284),(1269,1396149973036736550),(1270,13134545706772720951337),(1271,76774980719648480066453646),(1272,136349106503689),(1273,968389381894357087),(1275,828762948898046100),(1277,1017933926738911415),(1278,3514711),(1279,391851654649405478),(1281,846777897297813668),(1282,9334881264245931221125),(1283,1837526928593731662),(1284,1121523316178034904),(1285,2293897),(1286,1153058409375596758),(1287,169335864074290),(1288,169333179736117),(1289,77380034150470326601253037),(1290,15034163287),(1292,1153052362061512877),(1293,1720444885033148487),(1294,229252738285621),(1296,113260906021007),(1298,1153058409375260853),(1299,631425288912419899384035377314),(1300,563017030878871612),(1302,139104932913368),(1304,1153052362061488304),(1305,1153061709319749794),(1306,1040454673789214919),(1308,162730942472230),(1309,1148536114828992693),(1311,4161085457),(1313,120411020517526),(1315,218254266122244),(1317,2293801),(1319,549700692219197857197966205078),(1320,1531393202660483108),(1321,1017933926738911410),(1322,108202661326193491427246103),(1323,180324605132841),(1325,115457101795687044351639596),(1326,18858262596),(1327,125356539945014),(1329,9445872513898600054947),(1330,8449437548707872874653),(1331,224307486400590),(1332,1121496924677243028),(1333,1783483732595425356),(1334,851279847053607069),(1335,141303955308668),(1336,13909417045359224873001),(1340,1139538264443338916),(1341,38387490413869084560539692),(1342,1153061707440652445),(1343,216195324652470280),(1344,153935319212039),(1346,100066027905078),(1348,3481929),(1349,1035947775090065607),(1350,1585320401457160201),(1351,1139548159779184797),(1352,1121499673590669476),(1354,9224227824150620029085),(1355,11275468809),(1356,1121500773102297238),(1357,1153061709319774398),(1358,14027366532),(1359,139104932921528),(1360,9408884439714182652111),(1362,115465033918169381509677135),(1363,20871036936),(1364,279253416017051656),(1365,233652999553065),(1366,1153061709319880894),(1367,9408961001457939103841),(1368,8707908163812231250052),(1369,55528894382121),(1370,1040435979809603719),(1371,14564376673),(1372,1396146124611698710),(1373,103374594950228148538884118),(1374,18790817814),(1375,572025878663061559),(1377,1711436586065690677),(1379,12818784316),(1380,62870636653085369849487502),(1381,162730942472228),(1383,2629673),(1384,1333121018595975206),(1385,9371909852130196578344),(1386,53332622835720),(1387,138548935098465),(1388,828762948695810071),(1389,9335174028461703037104),(1390,936844940499099784),(1394,136904701649080),(1396,1121523316177813670),(1397,136349911851128),(1398,228703787843592),(1399,314474552821487180410968842286),(1400,1013430327178879174),(1402,9150553435095270719608),(1404,1153061709319749822),(1406,140754602909886),(1407,3984951637364395507720),(1409,68727597342768),(1414,9445746394417134698656),(1415,9445746394417134690464),(1416,1121523316177961144),(1420,1153045214564425873),(1422,9335183031808640229538),(1423,572025880273731646),(1424,5172633490890096238072543470485671),(1425,140204712960188),(1426,1044962122310688903),(1428,1022420481855627428),(1429,1022418282630906004),(1430,1121520017173315791),(1431,127008962560166),(1433,70126147164344535259332741),(1434,1044962122311000230),(1436,1040457422433755271),(1437,1148541614937055377),(1439,828762948898250902),(1440,572017632124321840),(1441,626473526762809314453939830934),(1442,1612349146651205670),(1446,828762948696850495),(1447,8191183131675536392342),(1448,1121527164602982598),(1449,8301827554674377588872),(1450,6936718953624775065733),(1451,1612345298226036774),(1453,139104060145787),(1454,633902378470018916152197423266),(1455,10470203527),(1458,1126021967331868859),(1459,1720444885033402430),(1460,9445881505702812680354),(1461,1135033560404377661),(1462,1130533264211607716),(1463,1148538315932745878),(1464,9445881505701738938530),(1465,138553766936645),(1466,218256749289476),(1467,139104060145843),(1468,93702081476068455144038422),(1471,127558852305022),(1472,139102919516317),(1473,945824578020912700774846922813),(1474,27449819191),(1475,66525017374773),(1476,140203236565127),(1477,1148522920622260345),(1478,56630687858710),(1479,170428463505427),(1480,74962108724252676436459620),(1481,1603350193599430733),(1483,22817841239),(1484,124809201172684),(1486,70126220933327874010955926),(1487,27985223767),(1488,14648192030733196779543),(1489,14094708658021262041135),(1490,140754468757692),(1491,180326685605929),(1492,4685743240939995267094),(1493,999917328870719511),(1494,3137817),(1496,1117010915222388856),(1497,1720444884831576111),(1498,1477234008789229576),(1499,4575283472122610548780),(1500,17114603665),(1501,4575283472122610548785),(1502,11437553349376742924335),(1503,1639378441399271473),(1504,140204713033950),(1506,991273),(1508,9445872506202958373028),(1510,18790817809),(1511,140203236565158),(1512,991254),(1513,99143944944950097314693188),(1514,18790817797),(1515,8523395679932774629508),(1516,136904701649112),(1517,1612345298024915023),(1519,1135029716073300092),(1520,9408884439714115485872),(1521,139102583701558),(1522,119696643221691613122756637),(1523,195719848370212),(1525,70126220951332925597876358),(1527,210015244607582),(1528,210015244501051),(1529,1603336999258398788),(1530,1612345298225651719),(1531,21476384830),(1532,14094897809210108289103),(1534,175930384293947),(1535,1004420926618452022),(1536,108312969494662),(1537,13209454080476299665487),(1538,1148555359436914878),(1540,1265537886321950728),(1541,26391030824968),(1542,3088713),(1543,1148545463832068262),(1544,14094897809208564785231),(1545,115461676867485035196833886),(1546,968378385771675814),(1548,991240),(1549,14093884496543492988990),(1550,195720251220036),(1551,1720444884026351671),(1552,140204712927439),(1553,1121523316177797284),(1554,1148555360644898999),(1555,1148557007630278818),(1556,932341890627543180),(1557,127008023109777),(1558,17114833084),(1559,32947139744651717431099436),(1560,4095636594410358423596),(1561,76471494859125663271723153),(1562,1720506464261365885),(1564,1819512527466668073),(1565,175930383663151),(1567,981902380337037398),(1568,572024229194088508),(1569,6308945939),(1570,1396172513025081391),(1571,3137544),(1572,108210298300759652438523911),(1573,1148548762098712766),(1576,69823657410009289765077124),(1577,139104060145851),(1578,4161241096),(1580,4161241110),(1581,1720444885033402462),(1582,56631627538454),(1583,180326685523973),(1584,31133566403654604560826376),(1585,1333122118241820708),(1588,9445872504003867754684),(1589,14094753694022032130095),(1590,1153060608197230779),(1592,2924552),(1593,75264044833085625088704680),(1594,8560320698773130354837),(1595,77380661366798129219485894),(1596,1387164214124494853),(1599,999917328065020051),(1601,138550679707702),(1602,1148557009174143191),(1603,1148554809681100897),(1604,314468809833471633321831546924),(1605,1148557008301703330),(1606,2433065),(1607,6789217066326523355284),(1608,77380661294716892325626013),(1609,14942434715138039472204),(1610,14610393321811267543116),(1611,51509735027116656698627264127892078596),(1613,13209345994085242626116),(1615,936844940499099788),(1617,9408902454111483855017),(1619,2293777),(1620,77077507502626044578029774),(1621,140203236532407),(1622,93091199274966624147718150),(1624,14906410433264178659372),(1625,193520556818449),(1626,175930383761463),(1627,92369446740008),(1628,1139547610023649464),(1630,139105000063201),(1631,70126220757663846895992982),(1632,140754468946149),(1633,180326685523976),(1634,1878034033519403013),(1635,9408978992213727133853),(1636,1603338098971156521),(1637,1603411766250586180),(1638,589330793883527979947219402920),(1639,1153060607526084765),(1640,62870636653085369849487496),(1642,1044961022799421613),(1645,9187550532977523703905),(1647,140754200338616),(1648,140204444524728),(1649,1121526065091354820),(1650,139104932896952),(1651,69827108929583),(1652,27985223762),(1653,1013423728363749521),(1654,1121527164602982497),(1655,1153058409308528824),(1656,4575283472122610548773),(1657,8781690633207967834281),(1658,96725430024628251178475549),(1660,1035925232349929606),(1662,8449437547608159789189),(1663,1603468391569203268),(1664,572024231006421054),(1665,572025880273862718),(1666,127558852722851),(1667,1540278906820018231),(1668,139104932528297),(1670,1126026915805282482),(1672,1139511872942481555),(1673,140754602934447),(1674,55531176124457),(1675,1013431976446263441),(1676,1153045214564450449),(1678,1153061709118496990),(1679,14020966716627682312237),(1681,1153061707440578750),(1682,75264081897717705106325636),(1683,140754602811582),(1685,1819512527667970077),(1686,9335178538108174377117),(1687,169881325289508),(1688,1819512527802261548),(1690,47834259308566),(1694,562984041973194774),(1695,9445804950007712161961),(1697,136354475253880),(1698,233650919079944),(1700,140754200355032),(1701,1720444884832075831),(1702,1153058409308528856),(1703,29058646064),(1704,9445881507351677558934),(1705,1013430327178879111),(1706,136904768757975),(1707,8191210155471317213326),(1708,1148557008704381090),(1709,1139547610023649437),(1710,1396185707164614678),(1711,1396185707164639254),(1712,1153060609539743912),(1713,1126026365982359730),(1714,8744698052668633661508),(1715,18790662161),(1716,1616862088905768998),(1718,1130525566757953671),(1719,15385134050509878386741),(1722,1139534415481462938),(1724,169328482099229),(1725,1400686560898859058),(1726,8302034751047588880529),(1727,1396185709312139317),(1728,9445881507353825247377),(1729,999917328870719671),(1730,1121523315305259177),(1732,4685968444013859700798),(1733,7563957791726800871560),(1734,9408807865323961450646),(1735,1139536614907093149),(1736,1153058408301519029),(1737,12684566590),(1738,70126220951342823417462991),(1739,1117020816129425449),(1740,9445881511201579065520),(1741,9261301474976778084557),(1742,999919528296767638),(1743,1148536114761842854),(1746,139103590686908),(1747,17114833125),(1748,115461677083684206663426110),(1749,140204444549304),(1750,126457663250599),(1752,47832782790709),(1753,139104932913336),(1754,1860038328989442086),(1755,1842030525804879918),(1756,136904298913961),(1757,3911115110478472429574),(1758,139103322103968),(1760,175930249560117),(1762,9408654726442077364369),(1763,188022327394323),(1764,136349911810145),(1765,188023401275411),(1766,136904834859108),(1767,1153058409308422313),(1769,71335183677961894102401192),(1770,77380661434337277001351325),(1771,140204444541157),(1772,886453927976544622506294968326),(1774,9335115446478148223133),(1775,7674566190327542120583),(1776,9335092958717722132648),(1777,1860038328989499447),(1778,9445872513896787853474),(1780,1612349146651205719),(1781,195719848542244),(1782,93695846661227923003334678),(1783,136904298913976),(1785,6308945942),(1786,32988905897992),(1787,1044961022799282325),(1788,1237113),(1789,29139474292744),(1790,9408979012556504359093),(1791,1122425),(1792,140203236532443),(1793,123159664631894),(1794,139654620758103),(1797,1400689311288770615),(1798,1720444885033271343),(1799,1153045214363517085),(1800,1130525566757953686),(1802,100065222246409),(1803,10846928735012546469897),(1804,572010484828921909),(1805,38085074460002242498510924),(1806,22817685581),(1807,1540287703248683030),(1808,1044961022799651021),(1809,1134992877668802576),(1810,1148555359436914863),(1812,3375126),(1814,1153045214564819104),(1815,9445881505702342918306),(1817,314468810017979606455237853228),(1818,169328817692725),(1819,37480611550192178528108572),(1820,193520556818509),(1822,139104932520105),(1823,139103523487844),(1824,1387177412022149156),(1826,139103724937380),(1827,9445849982156299411616),(1828,262460819745340580137078677510),(1829,454892702174257160),(1830,1008926177124515936),(1832,14906410421715883859997),(1833,139103322226833),(1834,14093884495994609393686),(1835,140754468831411),(1837,8560329705974398263431),(1838,101716906541111),(1840,1008906931979452512),(1842,1148554259522568349),(1843,208915598762037),(1844,1071984270166999079),(1845,6778708023),(1847,1071984270166999175),(1848,139103590449315),(1849,2576140874392818179726982886637644),(1850,11437445230550093045801),(1851,633902377621617324592161013894),(1852,1387164214124421149),(1853,591805464999363113123472277638),(1855,175930383654953),(1856,1837537374558175310),(1857,13691822229),(1858,69824827285557),(1859,1153061709118447799),(1861,1116993323036344440),(1863,169331569106989),(1864,4686017981958345646118),(1866,175925551816745),(1868,1697904892972613687),(1869,208915598770235),(1871,8120885303),(1874,227056332455986),(1875,169328347815977),(1876,1261066176290209847),(1877,7305658333200229924999),(1878,1153045214564843665),(1879,3911115110478942191625),(1881,1121523316176773159),(1882,140203236565190),(1883,238048294379556),(1885,1477237308465381417),(1888,1157564204669730870),(1889,1477288986585784361),(1890,129757876101316),(1892,180326282944580),(1893,210023767433310),(1895,855785096552431751),(1896,1031427681043259561),(1897,140754468692156),(1898,23891632229),(1900,1135026966690889852),(1901,1035947774888738918),(1902,1153061708313157854),(1903,1148544911861424294),(1904,139105000005857),(1905,936861435589664925),(1906,125909249401001),(1907,193520556818511),(1908,1044961020786090148),(1910,8781713155606768435381),(1911,175924880678941),(1912,115465919361883271307444302),(1913,126457864577158),(1914,127558718431395),(1916,1387176309222187044),(1918,1819512527668027438),(1919,1139534415682724000),(1920,1139538264443093156),(1921,1603338098971279396),(1924,77078356061845239093788700),(1925,3984960646213588795460),(1927,102266461036706),(1928,70126220951332925597876375),(1929,140204444541144),(1930,105015642783906),(1931,10773348932546904498180),(1932,93098061459254595981475844),(1933,38387305910397900708528134),(1935,118208439771199),(1936,195720318328930),(1937,1148518522240155671),(1938,136904567431383),(1939,93098061459255695694430212),(1940,228703116754952),(1942,1121522215793655977),(1944,633902075611568394063066824878),(1945,117277168147358637894205444),(1946,66524010545181),(1947,32038674262801896899411984),(1949,1153045214162165920),(1951,1135007721545826428),(1952,67405289149334536252956812),(1953,1144014372185038888),(1954,999903581216817175),(1955,9445872504002122743953),(1956,68727732117557),(1960,15385737618073372360757),(1961,67103315912816914985099409),(1966,229252738228253),(1967,139646433239127),(1968,309517049676330102325489532957),(1969,9371981886633818906665),(1970,1121522216464916676),(1972,102770059014653493130182709),(1973,69823015346229),(1977,1139534415212552337),(1979,628945781760990156851004973196),(1981,3547153),(1982,124259176767643),(1983,633900564528076347923328843936),(1985,9372081020809457844379),(1986,127008962617540),(1987,26642366473),(1988,9150593988936957878422),(1989,1148555359436914871),(1990,1148544913942167758),(1991,18790621189),(1992,465523892308116344900996899985041612193836),(1993,1139537164662710374),(1995,140204712845519),(1997,115464517409333669045854276),(1999,968375087236694163),(2002,153942903357462),(2003,3726616139045353701412),(2004,139103657705574),(2005,8449626701541020082338),(2006,10368223230024374321205),(2007,1153060599606190097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753263 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fdc0a5817d17ad 0x122c6a48ced0b1e 0x47c39887dc884b 0x168c01680290196) (w 0x13ec6118d9d0b42 0x13945eb817d084e 0x210c40f848b11ce 0x14a45ec8425065e)) (q (w 0x190c00f80071b0a 0x45c3fd411f9a92 0x1fdc148828f090a 0x39345eb855707aa) (w 0xa840658a43084e 0x1c14374868d11ee 0x210c19287cd0f8e 0x2f6440f86d71146))) (q (q (w 0x361429485eb145a 0x3524321801f000e 0x27a150c11f11ce 0x45c1ab8e23164a) (w 0x32c5bc409f8206 0x1ba4346809f18a2 0x18a45a087cd04a6 0x7ec231802d065e)) (q (w 0x52c0be8291051e 0x165c2c78ce30fee 0x33b42b585990af6 0x17ac516811f0542) (w 0x190c00f8d850a52 0xed427280071a92 0x1fdc148802e813f 0x33b42b5858f063a)))) (q (q (q (w 0x7c00385eb157e 0x14a46828d490c86 0x12c1ff809f0166 0x31d40174103945a) (w 0x12141bb87fb16a2 0x223c4518843056e 0x27c68280b30206 0x17ac00f83ff09ca)) (q (w 0x2f645168d490c86 0x12c0038d850a52 0xab47598d06805f 0x1f343e486e90e7e) (w 0x1c06a832f1a96 0x27c09587cc813f 0x1c06a832f1a96 0x40e09d8112813f))) (q (q (w 0x3df4081809f0639 0x1c2b5857b03f6 0x7c2f883b51a0a 0x11445728c750eee) (w 0x12c2728525005e 0xa7c2798f7e813f 0x193c29284e5000e 0x13ec0e38c228207)) (q (w 0x39ec04f8005051e 0xb3c6b086d70206 0x1c14f8ae50c9e 0x114429284e50096) (w 0x13940f1409f805e 0x3fc3fd41038a4a 0x155c5148e4d060e 0x8f409b8eed0a96))))) (q (q (q (q (w 0x10f42f8832f0476 0x146c2c28a35087e 0x1c14f8b51037a 0x12c015852509ca) (w 0x352a08bc02f089e 0x1ddc00f85f1188e 0x1c36b81170ad6 0xac421806b09ca)) (q (w 0x2bc017844f0096 0xae025809f0056 0x393404fca3518d1 0x1fec18c86f3199e) (w 0x1924167884300c6 0x228c02585291b66 0xbc227802b113e 0x12f476e4117800e))) (q (q (w 0x47e32187770aee 0x60c2e58bab1551 0x100a095c51f0a32 0x2ff473f8b8f1502) (w 0xcbc38286e90d1a 0x122c2b5812a826f 0x295c1928d4b06ee 0x2ac09b871b0f9a)) (q (w 0x47c00f85f1065e 0xd9c451884300d6 0x1c017844f113e 0x249208fc5290dae) (w 0xc946a583e70902 0x17c43e6817d88de 0x71e65387dc837b 0x258c46e87931352)))) (q (q (q (w 0x92417983070ff6 0x1c143468353069e 0xcbc451842b037a 0x47c16783eb003e) (w 0x113c02580070a52 0xac08b86d7005e 0x47e228802e822f 0x39ac00341bd822e)) (q (w 0xa461678ae483c7 0x12c0f180211082 0xa46148804a83c7 0x3462150c64f0d7d) (w 0x136c09d83b10916 0x193c150801f065e 0x1d5c00384850ffa 0x2244148884500b6))) (q (q (w 0x45c01581bd03c6 0xcbc2f2801e8057 0xba08bc007064e 0x6f601584c1142a) (w 0x2a5c07a8bad0c45 0x17bc4ee848b0272 0x15ac2e882ef089a 0x239c008838b14da)) (q (w 0xed40fd827514a6 0x3c44676857b0096 0x13040178451071a 0x14a4003829f0056) (w 0x171c54a41e389ca 0x7ec13a8a6d03c6 0x33b42bd804b076a 0xbbc06041e38056)))))) (q (q (q (q (q (w 0x2fac21c843f06b2 0x9d4529842703c6 0x14a4003829f03f6 0x239c02583b509ca) (w 0x15ec260802f08a2 0x308a060c02b19da 0x240a58ef506e2 0x12c25685290182)) (q (w 0x1f92060c1bd0056 0x1bcc66780f7013e 0x30405786490632 0x1304017804b0a52) (w 0x2aba04fc1bd0056 0xac04f801f0a52 0x114413b835c813f 0x2dc40e880d008e))) (q (q (w 0x1304017819d1052 0x27c296804b059e 0x68c1a240c18056 0x6f62968cdb06ba) (w 0x2e74341848b0de1 0x77c02a804301ea 0x1d82021c1a3071a 0x15ac2cc804308ee)) (q (w 0x3140618451037a 0x130401780c1191e 0x12c1678d09131a 0x2abc00f8007065e) (w 0x27e015809f0a5a 0x31406181bd08a1 0xac260802f0096 0x114413b81bc8183)))) (q (q (q (w 0x336c0608b2b02e2 0x14b401584c1005e 0x75a060c04b059e 0x31406184510086) (w 0x323c2a1827505d6 0x15ac2bd8599068e 0xa7c321801f0182 0x27c19384c1005e)) (q (w 0x14b4025898d059e 0x38a2021c02b000e 0xef2060c0d51bc6 0x130402580c1097a) (w 0x1c021809f064e 0x321c245861b01be 0x108422840c18056 0x1674008832281bf))) (q (q (w 0x75e23b802a837b 0x294c1e281bd1a19 0xd1c22b827505d6 0x239c2728ced0ad6) (w 0x213c463889b01ee 0xa7c021809f0096 0xac060801f000e 0x2a5c09540c183ae)) (q (w 0x28d42bc8c2b0976 0x333c22880f70fca 0x30432486f31ac2 0xac260802f0096) (w 0x10c0038529064e 0x13040178a15013e 0x130408f402f8056 0x11dc56b40438056))))) (q (q (q (q (w 0x2bc015802f013f 0x12c021842b01ee 0x11e43f840438056 0x10c015802f0183) (w 0xbc684809e8087 0x10c02582cf0056 0xaac1938f448057 0x1522017c26713d6)) (q (w 0x3d417e8ba30372 0x26e41a782f513ce 0x652021c267065e 0x3d74110868506ca) (w 0x129414640f7867e 0x36f42ad8829187e 0x107409d8881091a 0x2e3c06580d101ee))) (q (q (w 0xd9c1978d5f1372 0x1b34447845f083e 0x206c1338503156e 0x1c015805b1122) (w 0x47e1b38f5081ef 0xac02d88910d9a 0x3de07b86e1156e 0x3dc00f8d5908a1)) (q (w 0xe3a07bc05b1036 0x206c48a8a330ac2 0x17f477041958c96 0x3dfc1f981b992a6) (w 0x3dc228864b0992 0x3dc0dc8450837b 0xfbc734802e8373 0xfd401741d787e2)))) (q (q (q (w 0x75c57485190306 0xbcc47486d311e2 0x1c14f80bd0c2a 0xac140852509ca) (w 0x146c0ce82d0805f 0xbc2ff81fb0b0e 0x1c14f81bd0372 0x192c1418cef1036)) (q (w 0x3dc228852509ca 0xbe015828100b6 0x287419787c71b51 0x18440e2835f05e6) (w 0x40c6e98ce30c32 0x65400f802f0ac2 0x149427280070506 0x33bc015828100b6))) (q (q (w 0xbe07b84510c96 0x156c51a83c31639 0x186463485fd0aba 0xcbc49e82f30c2a) (w 0x14a4017844f04ce 0x1c14f82d10c92 0x2f66d9802b0502 0x18407a86d518f1)) (q (w 0x106c67486e081ef 0x1a9c5ba8a47136e 0x6e67d3897e832b 0x6f61fd85711b11) (w 0x71664a8a6b0d7a 0x6546af8059154d 0x6564cd826716ea 0x18f4281882704dd))))))) (q (q (q (q (q (q (w 0xbe01780bd003e 0x28b205ec2f51279 0x1bfc021402f805e 0x1672021c90d0d16) (w 0x12d472641d784fa 0x17c47058d5e83bf 0x9be158884083c7 0xbc23c84850dad)) (q (w 0xa0472e8006851b 0xcbc22142918056 0x18b42f7801f0576 0x75c13e83c51a1a) (w 0x33b42b584e5000e 0x1d8405b8fab014e 0x20d46ca82911cb6 0x1494272802f118e))) (q (q (w 0xa42053cb111a9a 0x29c211835b1672 0x29e588802f106a 0x14a05bc2911621) (w 0x353405380b702ea 0x14e272852519da 0x11d417a82fd0389 0xcbc0ca893d08d2)) (q (w 0x99c2818a6f014f 0xbc003802b118e 0x266c4278dcf0032 0x29a05bc02f0056) (w 0x7a053c26701ee 0x1c28180a7028e 0xac01788c7106a 0x14c01788b5016e)))) (q (q (q (w 0x2f7c537863280a7 0x213c2968cdb0b8a 0x22d4053801f1336 0x1c015802f118e) (w 0x29c00f85770a06 0xac46380070a06 0x10a053c02f116a 0x1b4c36d897711e2)) (q (w 0x2ccc28b844c8087 0x3b642c980df096a 0x308c08184fb06e2 0x213c021895b02a6) (w 0x23d423380cb01a2 0x1ddc2bc801f065e 0x231c26080070a06 0x1394029802b005e))) (q (q (w 0x11dc0538ced0a4a 0x14e1338ab28087 0x31ac0f481d51a95 0x1f1c3e083250902) (w 0x132c36986710dfe 0x7c2f8832f11d2 0x228c00382670a06 0x1b5c0158301113e)) (q (w 0x60c60740a7805e 0x34744f5843d016f 0x1ddc32185c5022e 0x132c29686e11e26) (w 0xc0444f80070bc6 0x29c01786d70056 0x37e6eb80a7929a 0x26437f87c11a3d))))) (q (q (q (q (w 0x120423789770ce2 0xcbc2f8830111d2 0x228c06f801f0133 0xac01786d7000e) (w 0x282206fc0a709d2 0x10c05380df089e 0x3dfc0c4801e8087 0x1b4c486864f0efa)) (q (w 0x1a2c65387db027e 0x226c18088e90db6 0x1fe40158007005e 0x7a053c28d0086) (w 0x16cc5f0856b0c4a 0x193c1308411022e 0x169c42085b90a5a 0x1f6c0538891083e))) (q (q (w 0x24343458737194e 0x1c47486d30db6 0x10c44d802b0602 0x34fc5cc40a7805e) (w 0x91425f858d05a2 0x15dc6438aaf0c86 0x1c14f877707d6 0x223c40d802b0502)) (q (w 0x29e2948043014e 0x29c00f83011ed5 0xbc44d80070056 0x89c2a440438086) (w 0x3bc34188f10556 0x6133800111ea 0x186c1f5811d05a1 0x1c0158281053e)))) (q (q (q (w 0x7a06fc043014f 0xac36b80df135e 0x1c02180d5005e 0x1cf439b8836805f) (w 0x1c7c38e85c30d1a 0x354133853f082e 0x37e021802b000e 0x23dc4e083cd1585)) (q (w 0x1b8424b8499044a 0x2ea46bf84db03c6 0x140c2f880d50602 0x17c406f80070056) (w 0x29c021802f003e 0xb3c02540078086 0xae2558890803f 0xbe50e835f0755))) (q (q (w 0xce2021c32f1a79 0x1ad435c40a78652 0x3e9206fc0070196 0x10d43a2868d1772) (w 0x211c1be841701be 0x2a5c5da40df800e 0x12d45b241038fa6 0x309c02541178842)) (q (w 0x62620887d2823b 0xda436d866b1e65 0x2e342ef818f06ce 0x1d5c17d83090cca) (w 0x212432c826f082e 0x21041be80d504ce 0x183430c884e832b 0x132c48782f30a96)))))) (q (q (q (q (q (w 0x2c3c3f241d58eda 0xdb40b086d883af 0x89e4c9804a83c7 0x16fc2de84ed0511) (w 0x1e8449b87ab0ce2 0x103c7c487e4848b 0x1f412f8c29014a 0x2dd409c883d1ea6)) (q (w 0x1540308a970196 0x130440580f501de 0x186c56985d30916 0x1c2137c849192a) (w 0x3bca011c0a30046 0x1f4564809b008e 0xc4204047821a 0xfec1fe81f48137))) (q (q (w 0x317c661839d00b2 0x1e2c778427d86ce 0xa361fd84c30d9e 0x1bea148c4dd10e9) (w 0x8b406c42a185fe 0x18402c8f8506be 0x213c5c087e501ea 0x11e423b88450fe2)) (q (w 0x1a34424838904fa 0x1d7c3d089370f56 0x1ea438c83770796 0x26c003884d0bba) (w 0x127a155c007109a 0x1a34424847504de 0x11a15bc5dd0f56 0x163426f835f041e)))) (q (q (q (w 0x214409a8bdb1d92 0x116413780cb056e 0x1a34086880b17a2 0xc3cf899d0f56) (w 0x211c23a81030272 0x122c13e88450556 0x1e8449b87a90e32 0x30442483770bba)) (q (w 0xc9c1f68d56841f 0x96403f83530fca 0x2e04051809d0492 0x15423c87f10272) (w 0x1c14155810d1016 0xddc38c81030f56 0xfe40018841109e 0x1ea43af820f098a))) (q (q (w 0x1eac34680f50bba 0x34c40f5409d8bba 0xd4c16c83051706 0x28c12482590f5e) (w 0xfec3f886eb0272 0x38e423f846b07f2 0x306402a820f098a 0x1d7c081809d039a)) (q (w 0x1ea4382890d0e32 0x21242ee87ab0f3e 0x43442383771016 0x3cec3f2409d8556) (w 0x129c5964103961e 0x7ae09e8a96839b 0x38b403e8c290fc9 0x344c3688dc51c1e))))) (q (q (q (q (w 0x1fc4208813f0962 0x1a346b384850fa6 0x354683804b0e8a 0x211c1be880b032a) (w 0x6564208417000e 0x2c2107c40b0881 0x372c75740b1897a 0x9a41118f9084b3)) (q (w 0x11ac6e083550b82 0x23ac38182870a8e 0x1a14341868b12ee 0x2a64025426f8602) (w 0x9be23d826e84fb 0xaae1dd84b31951 0x88c2a386a9050d 0x349a15bc34f06aa))) (q (q (w 0xd0c57e42bb8c86 0x2b0c0ff8ef8859f 0x48e17e812306aa 0x12a0ffc3150095) (w 0x5ac025417782ee 0xa5614a804a82d7 0x12a14cc2990095 0x236c02542d191b2)) (q (w 0xb2e165804a85d7 0x12a14dc29b0095 0xa04064429d853a 0x316062804a8193) (w 0x12a061c0c30095 0xb24025417182e2 0x9ce139804a8593 0x12a13ac2750095)))) (q (q (q (w 0xc4402542ef861e 0x5ce0b9804a85f7 0xb5a0bcc1790095 0xa0416942d78502) (w 0x5fe140817e85a7 0x12a147c28f0095 0xc5c02543098632 0xc464c6804a861f)) (q (w 0x12a18aca030095 0x27dc02543179522 0xc76502804a8633 0x12a191ca6d0095) (w 0x2894025433994d2 0xd1e4ea804a868b 0x12a1b2cb5d0095 0x2ca4025438b967e))) (q (q (w 0xeae595804a873b 0x12a13bc2770095 0x1bcc02543b198e6 0xf56648804a877b) (w 0x12a1f5c9710095 0x28ec02543c98792 0xfc6532804a87db 0x12a1f9cd2d0095)) (q (w 0x277c02543f599fa 0xffe6e2804a87fb 0x12a201cd8f0095 0x2d0c025441b999e) (w 0x1096547804a883b 0x12a213c6d10095 0x1acc02544359da2 0x10f6688804a8873)))))))) (q (q (q (q (q (q (q (w 0x378219ec33d0095 0x2784025443f8502 0x110e6c8804a8883 0xb9222bc2811a49) (w 0x37f402542e58502 0x119e66a804a88bb 0x12a121c2430095 0xa041c940bb8176)) (q (w 0xe4e776804a8503 0x12a23fc8ef0095 0xacc02543b5876a 0x12e087804a8567) (w 0x43e1b689a718f1 0x7600e801b14a1 0x17c4312846111bd 0xf8450d83a288c3))) (q (q (w 0x1e84662828a87c3 0x1d9a256c7ab0ce2 0x140225fc0e301ba 0xf3e2ab85b5079e) (w 0x17142e58b210a3d 0x12e45508583130a 0x247462d44b98712 0x9d4177829a898f)) (q (w 0xeae1d584fc8993 0xc8a190c2f90641 0x2cea025c04b0266 0x23dc20341338946) (w 0x94c37c440792ee 0x11ce2398e728947 0x200a26ec13b1c59 0x5540e144ed8462)))) (q (q (q (w 0x13ce7c782548387 0x13de56183cd0aa1 0xbcc18086191135 0x145e54d889c8a2b) (w 0x184c2dd8d691161 0x1e92294c32f0a4b 0x8442d6452d8316 0x3bbc6444539955a)) (q (w 0x1eb22a1c34f1cfe 0x5e4280404f809e 0xcec31a45458ab2 0x158648984308a93) (w 0x7f412887710fa5 0x23dc14845719016 0x1eac382834f0f42 0x191c69142918bb2))) (q (q (w 0x7fc0bb829a8af3 0x160e0bc829a82ef 0x16162ee8c0d03ed 0x3c942c3c4631085) (w 0x210420b88d48b13 0x176442680af0b12 0x16aa2c9c9910e7e 0x1cec2a582510312)) (q (w 0x210c32783451586 0x14bc231856b0ada 0x17c462d8f430656 0x3f470688df109a) (w 0x212442086590006 0x104475641898c36 0x213c424873a8b2f 0x16642b88cb68b33))))) (q (q (q (q (w 0xcac198884f0956 0x15c630d8f4301ce 0x15b42b884771085 0x62442788df18b6) (w 0x164c38087bb0f92 0x1f4c09c80228ae3 0x8cc11e81a51966 0x202c53d81fd1bba)) (q (w 0x38e42348bf10aaa 0x13141fc84790fe2 0xc9c07383d70eb6 0x1f240c4861b1e86) (w 0x2bc2c987010f76 0xa1c18440238ae2 0x188c37785bb05e6 0xf5e4b489968467))) (q (q (w 0x1fc41198a7b0046 0x1c0423c84691c72 0x1f245f885550eb6 0x17643d586710b26) (w 0x8e2b880af109a 0x1447798cf90b61 0x12ac07382c7089a 0x188c1938f430ad6)) (q (w 0x395c2e385ef0c4e 0x8c421864d197a 0x1f240c485710aaa 0x140c2c987010f76) (w 0x369c23140238c36 0x28ca028c02310a2 0x19640c4c6410952 0x4ec65b45719016)))) (q (q (q (w 0x15c4427840b09b2 0x32dc42745938952 0x1f9421087068b33 0x2a5c26c830307f2) (w 0x17542cc8b3b0276 0x3c9442685930952 0x210c2c9c6470ae2 0x1666011885100a2)) (q (w 0xba2c9c59310a1 0x20f2017c8f70602 0x12143f880df032a 0xc42681958c8a) (w 0x15c442785991082 0x8c42880511086 0x180421081008047 0x1666180882c80a3))) (q (q (w 0x46603b80c50231 0x327c146831316b5 0x11a43e984c50182 0x202c42488431966) (w 0x1ea43af879f121a 0x1c42688510bb2 0x8e4220459d908e 0x19340a481cb0502)) (q (w 0x72e27285231c42 0x1f4c06081390b39 0x38840e588431966 0x1ea41b8875f078a) (w 0x3b142ec802d0066 0x202c6d385551c8a 0x148c003884d09ca 0x3d0a060c023108e)))))) (q (q (q (q (q (w 0x243401788df0176 0x1eac3d0879f0ce2 0x1c426861b0bb2 0x191c40a87e48397) (w 0x239c29185771c02 0x1c42680031082 0x8e40e588508473 0x30442784771086)) (q (w 0x8e01188470a46 0x3064288f431a05 0x2f5a0e5c57710a1 0x13e427d803308aa) (w 0x8c272848b1016 0x118c2aa80070982 0xbb44fd81fa8473 0x1724080428189ca))) (q (q (w 0x174423280408203 0x6ac11d823d0202 0x108424287f10502 0x15642ab884f0fca) (w 0x8c245880b0aaa 0xe2473782391086 0x106272851b0a32 0x1e84338893714a1)) (q (w 0x333405d85d50f56 0xd7c0a98033153a 0x213402084f909f6 0x3902020c4e5000e) (w 0xba080c7ab0ce2 0xa063d587a10ce2 0x186c06042ed8bb2 0x1c176884c8183)))) (q (q (q (w 0x10fe21f8da48883 0x13ec1af815314a1 0x10fc427446589f2 0x10fe11c88430882) (w 0x352c220c5ef1dc1 0x1e7c486857110a2 0x1c426883d0bb2 0x1042b582391086)) (q (w 0x213211cc43f0176 0x1042b580070182 0x8e4427843f0176 0x10629180410396) (w 0xe42060c70917a5 0x72e2278af11aa6 0x340c3128441109d 0x17543cf890d0662))) (q (q (w 0x211c2b78f25109a 0x8841a842398082 0x17bc45885550c2e 0xcc46818625109e) (w 0x1e7c382899d121a 0x15bc42685d90f56 0x118a1a8c041108e 0x8e44218351015e)) (q (w 0xd4605785888473 0x17bc21fcbf70c2d 0x115444b44418c4a 0x186c22083271e86) (w 0x24344ce87ab0e0a 0x211c42685d50f3e 0x27422244418982 0x171c260884d08aa))))) (q (q (q (q (w 0x364c30b409d8916 0x122c2208621013a 0x1041a88023109a 0x17047b4409d8aaa) (w 0x366c54544419222 0x11162e3844509a6 0x2744218e531289 0xd4442680230916)) (q (w 0x143470b83a2813b 0x29ec1f183df1a96 0x1a9424084590e76 0x267417c83050cde) (w 0x1ea438c879f121a 0x30522b8c5f10baa 0x3d0c28682730306 0x73c68f83270c42))) (q (q (w 0x23a286c5f10c36 0x23e61784d107ce 0x23c49283e30a19 0x15c409884590902) (w 0x243404e884f08ee 0x1c1433888f7133a 0x1eac3d0879f0472 0x21241a8884d0baa)) (q (w 0x211c215802309d2 0x88445840418082 0x369c428409d9766 0x164a110c4630082) (w 0x10611088430082 0x32dc07e409b8136 0x21040ca80fc8443 0x26c42684631086)))) (q (q (q (w 0x1ea0cac0410cb2 0x1bf43da84810f96 0x10b470f866313fa 0x3f4197841706fa) (w 0x13a4003884701aa 0x654428809b109a 0x1ee01180411082 0x329c3428977005d)) (q (w 0x193c58c83450fa6 0x122c03d883d0a5e 0x2134231884301fa 0x10442086590136) (w 0x210407e8cb70046 0xeec0e540238082 0x1b3c060402f800e 0x1ee18d80b08083))) (q (q (w 0x1f9204dc63f1016 0x3e5c04d89791702 0x185a04dc4630c7e 0x3062f785b71996) (w 0x3e6c362878313d1 0x11a430484750182 0x6563b6893705e6 0x1c242db828d17a5)) (q (w 0x2edc367890f09e2 0x3047cd41cb88ea 0x11a43b686090396 0x3e6c14680408397) (w 0x13c42db84750083 0x1e7c486876d121e 0x1e8423487a90e32 0x82c0e542398bba))))))) (q (q (q (q (q (q (w 0x2f9c2db80408397 0x8e40e584f51e06 0x11a40ca8b870612 0x1ea43b6890d0e32) (w 0x21242ee87a10f3e 0x8c42283670856 0x10604d885108c6 0x186204dc4750b29)) (q (w 0x118c32481958612 0x260a0e5c041109a 0x2114003884709c2 0x133441e42398046) (w 0x72c2ae83b108ea 0x326c23482390612 0x1dd43b5868d133a 0x118c1b3884909ea))) (q (q (w 0x211c011884509c2 0x72e020884d000e 0x1dd43468b85140d 0x8e44c7890e8473) (w 0xc5c1ed883d08d2 0xef4184841b0fca 0x211423186491092 0x213400388470046)) (q (w 0x2eda11cc1530082 0x1de4601846908ea 0x211427081d50eb2 0x211c32486090046) (w 0x26c214428d800e 0x1dac3b9899d0e6e 0x5840af828d121e 0xd9c42481cb0472)))) (q (q (q (w 0x8c42284e108c6 0x1044268007108e 0x3c0c0ea82388137 0x211c04d87130eda) (w 0x10442680070c92 0x8c422836708c6 0x113c0e687e48083 0x26e0208843005e)) (q (w 0x33fa081c11b0205 0x1e8449b876d079a 0xd9c04d884d0bba 0x26e1e28023108a) (w 0x12ac09d84dd03ad 0x210c227802f0c9e 0x1a3439541cb8082 0x1e843b689370f56))) (q (q (w 0x21340eac3670bba 0x75e01188450396 0x75c08785950851 0x138404d83671092) (w 0x1eac3388023108a 0x1e7c4ce87a1126e 0x21342ee87a90e32 0x19340ca409b8396)) (q (w 0xd9c1808a1c832b 0x17743d08023108a 0x26c4238007109a 0x19347a841cb83ae) (w 0x75c0e5884f0473 0x1c42685dd0f42 0x21141b3809b108e 0x10602088430046))))) (q (q (q (q (w 0x272204dcb9f0e79 0x12041d786ab0efe 0x37c42884970932 0x10c470f8dc7107a) (w 0x21241be809b1a0e 0x211c270841701fa 0x2104001884d000e 0x161c01188450082)) (q (w 0x3f2020c0410cb2 0x104110409b890a 0x326c5dd835481bf 0x26745448703121e) (w 0x1a0c344868b0eda 0xad407a82f30d0a 0x21141b381eb09c2 0x40c24184710046))) (q (q (w 0x1fc4242884f0c9e 0x37c420844f0082 0x210a06fc007108e 0x1043f880df08f2) (w 0x1db47ae872a81bf 0x1eac3d0868d126e 0x8c42283670bba 0x37c42680410fe2)) (q (w 0x10625789b28047 0x58460e8bf303e9 0x1db449b8367048a 0x1c76d40df8f42) (w 0x3b5445741038fa2 0xc9c197851682c3 0x75e00f8d088397 0x1d220f5c3670e55)))) (q (q (q (w 0x6cc0eb8e3f03aa 0x184241859483ab 0x1c6439b80f50b4e 0x1dac3b9868d133a) (w 0x8861b384e10eea 0x30fa146c48b0b2d 0x165c7a38dbd094a 0xb643ed8f0f027a)) (q (w 0x31145c78c97194e 0x22547a886e10d0a 0x57c27081e31036 0x72c13383670372) (w 0x192c7d4853500b6 0x75471f8749000e 0x256c64d80de8397 0x1ea438c867106ce))) (q (q (w 0x13843d586e91892 0x37e3cf899d04ce 0x176c3d083670471 0x72e0ea81cb07ee) (w 0x107c003859f1f51 0x7560e580230e92 0x84c0e5841f0045 0x78e0e5802303aa)) (q (w 0x8c037806d1111 0x3a40d2891e8427 0x8e621a8022834b 0x26e216cc2f91c69) (w 0x34432843518306 0xe44db43b1819a 0x1a8c1d88ab901e2 0x1a343388f270d32)))))) (q (q (q (q (q (w 0xec62ec87ab0dd2 0x223a1ddc00310d5 0x99c1d8441b8006 0x174c29781d48763) (w 0x2bc2e981d4885b 0x1b7c3ed41d58366 0x23a436d868b194e 0x72c2aa84390a2a)) (q (w 0x192421681d50046 0xd14057845e8397 0x72c4358e3d0c92 0x2bc297841e815f) (w 0x72c4358e3d0046 0x14bc22f8506815f 0x72e0d980af111e 0x283202fc05f1be9))) (q (q (w 0x72c057c0af0c92 0x139c1478ce48397 0x1845ba8be483ab 0x1d7c07a80ef08fa) (w 0x14d4057428f8d16 0xd2a057c1cb0046 0x391c61f41cb9a62 0x193466085fd1b7a)) (q (w 0x52461f442d815e 0x7cc27585311e1e 0x33042fe85ff027a 0x2264326881b085a) (w 0x15ac68041f3815e 0x2ecc61d442d8b62 0x1bac1d782910642 0x1c142f8847b08d6)))) (q (q (q (w 0x17643cf890d0f56 0x7860f080228523 0x3f20b9c1730045 0x3344213443188ee) (w 0x8a21acadd07fe 0x77401144399e5a 0x60c1bb8ede83bb 0x23ac06a8db5086e)) (q (w 0x12f444785d90f3e 0x117e2458007114e 0x1f72231c6711421 0x317c2078b751ace) (w 0x227c2a586bd1946 0x183c0fe83771c9a 0x180c28c8aa11dca 0x301462585ef0c02))) (q (q (w 0x228c193832d0652 0x1e8447b87ab0d1a 0x229c2ec87a90e32 0x22a418f8f0f000e) (w 0x15dc22f852b1782 0x362c1b944af903e 0x31403780350566 0x12bc1a7403582e2)) (q (w 0x229c2ec87ab0e0a 0xd43c942b3800e 0x3c3c61581391032 0x9dc40f8577063e) (w 0xddc5d086bc806b 0x359c4cb812b049a 0x227c01a87dd00ce 0x1c643d5868d1146))))) (q (q (q (q (w 0x1c45385d90f52 0x1fec18282f90a56 0x2f0445482b3060e 0x1a201ac45f0aee) (w 0xc7c01a8bcf076a 0xa6a01ac57708be 0x39bc0b58793018a 0x301462585c90c06)) (q (w 0x1fec13b8035064e 0x166415982f3060e 0x15dc40f8bc11152 0x117c2958007114e) (w 0x60c55d403590da 0x35428c851b06ee 0xab41bb80b680d3 0x1a462583271d32))) (q (q (w 0x1eac374857701aa 0x1764034c79f11d6 0x14ac22f8035111e 0xd600388a710da) (w 0x39343188d3f1715 0x1c45384b319e6 0xd429584b90aee 0x22342e285770e42)) (q (w 0x17147c540b7806a 0x10da095c035111a 0x17643cf88eb1e46 0x2dc447812b0916) (w 0x6844c288fb06ee 0x229c2bb852b006a 0x1a5c5184035800e 0x2f1445340b78c6a)))) (q (q (q (w 0xd600380350046 0x1b0a095c4bb03bd 0xd3c1aa832b049e 0x30c20efce7f1b6e) (w 0x159c6a5824d87ce 0x88c0a042b38b76 0x1c14338834f0a8e 0x2f443d787ab006e)) (q (w 0xdce17f85d91832 0x118221bc0071125 0x2bf4005445f921a 0x12c4323857909ba) (w 0x12e60018766895f 0x8d40db807f1bbd 0x21c2cd8f150ee2 0xbaa275c4111062))) (q (q (w 0x15740ca44f581ce 0x14361ac8d82832b 0x24e228bc64d12f1 0x129c1e145718a62) (w 0x3bd41b843c38942 0x1ca22c3c3570943 0xf7465384290832 0x24dc38c83b70742)) (q (w 0x1eac3d087a90d1a 0x1ac1b885db078a 0x22242c385310046 0x13041af872d1e4a) (w 0x14bc25043b786ea 0x1d9c00188310943 0xede1ba8357076e 0x12861ba84a106ad))))))))) (q (q (q (q (q (q (q (q (w 0x14c41308dff03b5 0x1e640a68bc50046 0xd5c600835f03ee 0x22241db879306ea) (w 0x17543d487190942 0x11120fbc4a11112 0x5c1f983bd0786 0x17e4165876900c6)) (q (w 0x20c40038cb9089e 0x141c3c9864d178a 0x39c43a9872d1336 0x8c07e876703ee) (w 0x267446240178ec2 0x152c21640638e0a 0x1e64278841104c2 0x169c65385b90b7a))) (q (q (w 0x1a343268f1f06ce 0x1e843b689370f56 0x1d4c0a887650bb2 0x1e420a8c1f71ce2) (w 0x14ac3c684e11806 0x154030826103b6 0x2f4460c8799006e 0x1a340a6814b194e)) (q (w 0x1e843b689370f56 0x1ea43af879f133a 0x1cb40a887930bb2 0x7dc7388753002e) (w 0x11d40e2414d8ec2 0x11a447a82f516ea 0x57c07b8f1f1ed6 0x5461b382670372)))) (q (q (q (w 0x20e42fd8f9714c5 0xc443b4879302a2 0x14d471e8db90352 0x1cb40a688310c92) (w 0x39c43a9814f06ba 0x20ac00b876103ee 0x4743b240178ec2 0xd646fc8448829b)) (q (w 0x1d841df895306b6 0x115400b83b90766 0x1d4a0a7c5d30982 0x19340fb8723023e) (w 0x176c3d586710f42 0x53e3b0814f0f26 0x5461b38fad01dd 0x1d947b589d91df9))) (q (q (w 0x113432e848b097a 0x3cc0a880cb019a 0x38f43b4826701ee 0xd64396899b0046) (w 0x1f44324810306b6 0x1d841df8953029e 0x54600b83b90766 0x1d4a0afc57108ad)) (q (w 0x53c3e8815f02a2 0x1d841df81f706ba 0x53e00b83b90766 0x1e4a0a8c5070f25) (w 0x75c01185070dce 0xefc4a9835b06b2 0x5c1dc83b30ec2 0x5a0afc14f01fa))))) (q (q (q (q (w 0x12a41c740178026 0x45e30281168353 0x4aa0dcc0e7097d 0x1c417412b8956) (w 0x75e3238302838b 0x3f2020c13d0081 0x108c28743038902 0xd5e18d8c328623)) (q (w 0x1342096c6470259 0x15bc289438f8a76 0xef629e89c0876f 0x101a04ec2250139) (w 0x11dc0ae43c38602 0xfce2f88c6a82bb 0x14e2025c1390095 0x14d401144078c7e))) (q (q (w 0x96e12d8022885b 0x8a12ec25d0045 0x5ac011416d82da 0x1116299802282d7) (w 0x8a224c5310045 0xb3401144578a56 0x9861308022859b 0x8a12bc2570045)) (q (w 0x1bc01141c98392 0x1b6036802280df 0x8a0b8c1710045 0x66401142c98592) (w 0x66e0cd80228333 0x8a0cec19d0045 0x68401141a38346 0x5be0b780228343)))) (q (q (q (w 0x8a0bac1750045 0x67c01141d183a2 0x7e00f8022833f 0x8a0ecc1d90045) (w 0x6cc0d5402383b6 0x6be0d981ae8357 0x5fa0c0c1b30301 0x6cc038417f8366)) (q (w 0x76e0d982d680e3 0x20d9c1b305e1 0x27cc5f84001819a 0x2e8c5e886f50196) (w 0xcbc4f3834f07ae 0xefc4a9835b06b2 0x1d8400b83b30772 0x1c143968479029e))) (q (q (w 0x1e7c48687ab0dd2 0x5340af88890bb2 0xee41df8953029e 0x5363b080170766) (w 0x12ac1ad83591755 0xefc4a9814d0f26 0x1d8400b83b30772 0x5360af888917a2)) (q (w 0xee41df850d12a5 0x1d8400b835b0766 0x304a16bc14d0ed2 0x4ac0dc85070592) (w 0x1e7c48682d70916 0x254c2e8805b0bb2 0x9cc1d983b9077e 0x5343b4845d0eca)))))) (q (q (q (q (q (w 0x53c00b835b06ba 0x5360af88890ec2 0x1adc27f815318c5 0x1e3422485db0f56) (w 0x13e429788891d8a 0x1d841ae81f70aaa 0x19ec6c1414f829a 0x53c0afc7690372)) (q (w 0x5342aa84f90a5e 0xd6c1ac81f706ba 0xee41df895300b6 0x5363b080170766) (w 0x14bc4448bc50891 0xd744b98c62829f 0x176c3d586b703ee 0x10ac1ad835902be))) (q (q (w 0x131a0afc5d3029e 0x8fc0d58d830916 0x147428c87650ad6 0xd640a6835d1d6a) (w 0x1e3211fc14f06b6 0x13f20afc23f02be 0x11dc0a6423f82e6 0x360c2cc876885af)) (q (w 0x57c11f82d70256 0xd640a681f706ba 0x53e0a783b306b6 0xefc79282d71c99) (w 0x53c44483b30772 0x13f410c817e829f 0xc040a6415f89f2 0x6ae11d81aa8433)))) (q (q (q (w 0x57a178c449047d 0x76c4d8415f8a5e 0x86440b82670ed2 0x1d4c0a7815f1112) (w 0x8661ae81f71336 0x53c0a5c14b09f9 0x8641ae81f70892 0x2dfc1ac851886b7)) (q (w 0xd663b2835d0aee 0x1db4487860d0995 0x13bc3068b868767 0x9143b68f210202) (w 0x1d4c0a685db0f42 0x35543c9410186b6 0x86416bc42d05ae 0xd62080c1011112))) (q (q (w 0x944658421988ae 0x1e341be82b086b3 0xc040808767000e 0x7c4794435b829a) (w 0xd9c1d9837d0e5e 0x337c3a98b9709c2 0x193c1ad8769059a 0x1c3c684770f26)) (q (w 0xd6e0808767029a 0x1d4a1dcc1010971 0x22241ad815f1336 0x57e1ae81f70772) (w 0xd9c62e8ad90801 0x9cc1658cdf0ea6 0x193c0af859f0ed2 0xd6e003878d06fa))))) (q (q (q (q (w 0x1da41dcc0d518b9 0x10b417883450ea6 0xd740fb864f06b6 0xd6e003878d02be) (w 0xd6c1dfc4770f25 0x1d9a1adc889029a 0xb5e444835b05ae 0x7dc0a7852f0295)) (q (w 0xd6c3b3888906ba 0xb2c6f781508297 0xd6c3b3815f1112 0x25b20a7c14b05ae) (w 0xd9c2008377089e 0xd6c3b385070f26 0x62c0a5875302be 0x1c3c6814f0ed2))) (q (q (w 0x5720a8c2d71112 0x5440498a7f04a6 0x1ac1b3840106f6 0x1d4c0a787690316) (w 0x1c3c682d70296 0x24e0a6872d1112 0x1774049414b9832 0x5465d98f36829f)) (q (w 0x5444cb832709e9 0x1cb42f88bfd03d2 0xd741788753029a 0x57c164809303ee) (w 0xb5c387876485af 0x57c03382730592 0x1eac382814b00d6 0x1e7c48687a111ee)))) (q (q (q (w 0x2ee43cc42d7829e 0x5421adc14b00ce 0x17c44f38bfd03d2 0xb5c3b4835b0eca) (w 0x1d4c033814d0e5a 0x57c0a5806b05e2 0x1eac38281f706ba 0x1e7c48687a111ee)) (q (w 0x8ac159414b829e 0x53e15482ad04da 0x5360a6814b077d 0x5343b380030125) (w 0x352c0f4814e82a3 0x2d4a0a7c5f1065e 0x1dc13081f7827e 0x68422b80228567))) (q (q (w 0x9740b7802285af 0x7447cf814c86b7 0xe40784027804e 0xbd4656403997ea) (w 0x246c11580391c92 0x1e7c4ce868d16ae 0x176c3d586711d1e 0x20141cb8f5c8073)) (q (w 0x1fa43d0813f1832 0x176c3d5868d194e 0x10a41cb8c18827f 0x24dc1e2874b0832) (w 0xdec46385db0f42 0x81c1178698829b 0x16fc3ce88171e32 0x19541358f1883a3))))))) (q (q (q (q (q (q (w 0x7446ec422b8d36 0x149c01c822b0d4a 0x231c60c806100b2 0x26743d58671053e) (w 0xe643c85db0f3e 0x1eac338801d13a1 0x1ea438c87a1126e 0x311449d8f1883a3)) (q (w 0x23a413380df05fa 0x1ba446385270072 0x176c0e887ab0ce2 0x96c03780a48073) (w 0x3064467407980f2 0x4f4052805501da 0x1eac00d8eb681db 0xbfc2ec83731832))) (q (q (w 0x5da0e8c8c70037 0xcda0bbc5c9018a 0x4842c6812503fe 0x11242d74121818a) (w 0x230c00388b8824b 0x131424a8a668457 0x97412b81fa845f 0xd7631f8dd4866f)) (q (w 0x135a1b9c42d1aa9 0x7321dfc44f0c9e 0x21c0d741cd889e 0x106616c866e878b) (w 0x11760cf80e90589 0x3c2144c26b0511 0x1b7201dc03b007e 0x53a01fc2bd0916)))) (q (q (q (w 0x1e7c37488f7121a 0x33220a7c7ab0f42 0x6ba15ec15b0e8e 0x3847cf82c10476) (w 0x6640fd423b84f6 0x10b412e81e08943 0x9ec0cf80928973 0x36aa049c9351262)) (q (w 0x138469744bf885a 0xc04133889f050a 0xa160a9816b02de 0x24121fec17307f9) (w 0x131e1278c391a62 0xbaa268c3cd071d 0x5c40b58e611e2a 0x10b454f44d7903e))) (q (q (w 0x6ee03681ba89e3 0x13d615f821103b1 0x13f6198856f16cd 0x34c1c2867300ad) (w 0xfa440f811c80af 0x39e444f43859152 0x11042ed87ab0ce2 0x24dc73a886d1e12)) (q (w 0x1eac3d086e90ce2 0x347419388a10bb6 0x17ec1f484b315f2 0x24dc220889e8a1b) (w 0x1eac3d0815b0ce2 0x1aba287c5db1e6a 0x21b444f85d712ce 0x25e41ae862b05e6))))) (q (q (q (q (w 0x1434726850f0ff6 0x3e5c2fd881f070a 0x2be21c2c8a907d2 0xd7472684b31e12) (w 0x14363fd8f97103e 0x39344bc82f311d1 0x1fec286886d1702 0x176c3d586711f2e)) (q (w 0x3d721f4c8a907d2 0x1e8444f83e906ce 0x15fc18943e98bb6 0x110422484070ff6) (w 0x24dc1f485551646 0x176c3d587a10ce2 0xe164548385103e 0x5e004800f002d))) (q (q (w 0x33c21f4c3910875 0x13844878f031936 0x7ec0b581e0880f 0x2cd2022c19b008a) (w 0x3d4221dc457033a 0x50a286c86f14be 0xcdc27c8a790292 0x257466082e70b8a)) (q (w 0x11242aa8609002e 0x52625388848287 0x137c2d68d650b65 0x15ec21d82570a3e) (w 0x38ba173c457033a 0xd7c5c344a7828a 0x143e4ae872305e6 0x21bc2a584130995)))) (q (q (q (w 0x24dc3b6850f03de 0x176c3d587a10ce2 0xce019817e83df 0x5fe2aa80bb0725) (w 0x11242ac825d0b69 0x11240b985008827 0x144e00b80b08a1f 0x15dc5f08a19144d)) (q (w 0x22d406f85da8a33 0x2db206fc8bf10f2 0x5ee2b2817b06de 0x542022c04503b1) (w 0x2e00a80110016 0x157c2d84011880a 0x3c0af40158816 0x4ba0afc0130012))) (q (q (w 0x2241e2451d821a 0x1f412d821c8113 0xc5228fc16f078b 0x13c1f4452b82d6) (w 0x1c8422585cf07de 0xfa625e8343088e 0xb240cf80e908fd 0xb24187852a81d3)) (q (w 0x14ae16483ec87df 0x151c35e80cd148d 0x8344c480ef188a 0x11a420345318a4e) (w 0xd961b28c2c8a67 0x14ca03dc07b12f1 0x17dc005453586ce 0x242c00545399b1a)))))) (q (q (q (q (q (w 0x18fc7cb82ab0a77 0x18fc16483648acb 0xfda1b2c609002e 0x224c6d384750a6a) (w 0x174c22a86090aca 0x26743d0876d0006 0x17743d487190f3e 0x12f470883e88a6b)) (q (w 0x22fa1f4c5d301ce 0x1ba438284770a62 0x17743d586710d1a 0x11dc059453184ce) (w 0x14c464183e90ae3 0x23dc2e9845509c6 0xfa629a85dd0f42 0x14c623b852b10f1))) (q (q (w 0x300c1af84df047d 0x26742248a67045a 0x1a345c287190f3e 0x17743d4875f0f56) (w 0x2dcc2994587918e 0x22fc23a8587116a 0x1e7c4ce87a10eda 0x14ce2ee87a90e32)) (q (w 0x2c42c6858f0c75 0x8fc28785450b8a 0x14ca11fc449097a 0xfa42b8853108ee) (w 0x106436443e98a6a 0x2c0c091822304aa 0x1eac33887051b82 0x48e2ee87a111ee)))) (q (q (q (w 0x88e454863f0709 0xecc44f84490501 0xa062ea87a10446 0xe16001852b111d) (w 0x326c72684df0dc5 0x2e14740441987b6 0x175423787ab0d1a 0x5cc11f835f0832)) (q (w 0x1e7c4ce881f0892 0x21b42ea87a90e32 0xc44788a3070a 0xe140f5889e870b) (w 0xaac14085651152 0x1a3449b876d08aa 0xc3d587a1111e 0x174c1f488a10baa))) (q (q (w 0x322c31581a883d7 0x1434140c5fb0c82 0xaae00188790c82 0x53407383430a71) (w 0x13041408039027e 0x17743d082ab0006 0x43c3c8413f8212 0xe445a838106f6)) (q (w 0x1db449b87ab0ce2 0x201201cc5dd0f42 0x26d445f410f83a2 0x7467c987fe829b) (w 0x1e2427b4281917e 0xaaa1c0c1670d42 0xaae2ee87a102be 0x194402c803d01e1))))) (q (q (q (q (w 0x16fc13581670d32 0x12b426582870516 0x26743d586710d1a 0x7f42ee87a10f3e) (w 0x5360a6815f025a 0x59e5c0855b0015 0x7ac0a6882d0555 0x1e8426583f6829b)) (q (w 0x53405985d903e6 0x5120a6c1eb0006 0x4fc01c41458c8e 0x4b40a288bf0f66) (w 0x7ac00183950556 0xe60a682f302be 0x2c0fd82e91ae9 0x3e5c28b81450afe))) (q (q (w 0x1fa209fc9bb190a 0x144c2ac816f078a 0xe414f80df194e 0x191c2ee87ab0d1a) (w 0x534179813f0f66 0xeea01cc1eb02be 0x15740f181a91c5e 0x2cc28a81f30a2e)) (q (w 0x191c0a682f30072 0xe60af81eb0006 0x132c1458f490701 0x1eac3388301095a) (w 0x37e2ee87a111ee 0x19c406f83350785 0xc042ec87ab0f42 0x2bf400540398072)))) (q (q (q (w 0x1fa206fc6470af2 0x1eac3468bb9194e 0x7ac00b811d0bba 0x22c00540178072) (w 0x157c042821c827f 0x18dc0b586010016 0x12a4323857916d2 0x2c2028d98828b)) (q (w 0x191c2248173079e 0x15643ca823e829b 0x243a0afc16b04ba 0x2b1c0a242ab8c1a) (w 0x2c412e84a907aa 0x5160f586470072 0x12145dc8ca70f9d 0x1eac34681eb028a))) (q (q (w 0x2a0a2c0170bb2 0x4ec26e805103ae 0x1ff2174c4a90c8e 0x57c1748b6b0556) (w 0x51417983070162 0x182401c81eb0c8e 0x5c2ec87a10eda 0x24007814a802f)) (q (w 0x5e0f580170026 0xbcc11c82ab1121 0xbac25781b8828b 0x121441f8231064e) (w 0xb241b280b3028a 0x17643d0876d0776 0x7cc0f141458006 0x57e3238a7c8297)))))))) (q (q (q (q (q (q (w 0x57c118c48509d9 0x114c0a2814b0166 0xc01c8017046e 0x2ac200bc1eb0ba6) (w 0x24dc22040398ab2 0x2c25984a6828b 0x18fc7cb835d198e 0x1a340938bd082bf)) (q (w 0x147a093c5d90f56 0x17ec1f541eb8ac6 0x240078150846f 0x2b5c45440098026) (w 0x111c20a8d6e801f 0x32c068865f08b6 0x186c29380ef0002 0x4e00c81468003))) (q (q (w 0x25ba00cc1270d79 0x2ffc4e541278c7e 0xaae30d88790c7e 0xaac0d088fb1b3d) (w 0x2155c4570aee 0x91409384e317be 0xec4346867111ee 0x25ac10387ab0f42)) (q (w 0xaac41680130bb2 0x62bb85030c36 0x115400084770069 0x600b80090ba6) (w 0x16cc20487170939 0x1d7c65987db04c2 0x17541b382e70f52 0x272c6d3848b1122)))) (q (q (q (w 0x2cc447863f1012 0x5c22b857701fa 0x4c23b841a8027 0x102c00540018002) (w 0x34742e285191542 0x4e70086470952 0x15240d4825d0029 0x68428d85c50c66)) (q (w 0x5632384570aee 0x52c3d584630165 0x2400980030bb2 0x4c001801510d6) (w 0x2400b84570002 0x7ec13a82988003 0xed40b9843b1bee 0x4e22b800909ca))) (q (q (w 0x8640b884f50629 0xb240d08f9f01d2 0x115c093840d04e6 0x5c004861b0aee) (w 0x9d414a40158002 0x1f412d80a4806b 0x10ec21341a98272 0xeba10cc4e5076a)) (q (w 0x11d45b98469045a 0x1eac34688c7170a 0x17643d4875f0e32 0x15dc093800f0432) (w 0x10ec2e28e24801f 0x2423b800e8433 0x3e00b80150002 0x112c6ce83890015))))) (q (q (q (q (w 0x874602855f0242 0x5ac12e808302ee 0x86421381470646 0x174c22a8661097a) (w 0x42bb81271152 0x3e0078009002e 0xb240d08343057d 0xcf4059401584e6)) (q (w 0x5c00780010012 0x122c034408388ee 0x176400a886d0326 0x3c22b8083111e) (w 0x3aaa007c001002e 0xe340d1806d01ca 0x191c610853a802b 0x5340e4801280d3))) (q (q (w 0x2da009ce01179e 0x176432387ab0e0a 0x20cc005840b0a32 0x380432380690026) (w 0x5c004857708ae 0x284a000c00f0002 0xc7c4958c77066e 0x380422b85770962)) (q (w 0x35e4140400f8c8e 0x8f40d740179422 0x3145aa829a80d3 0x2de0ff85828107) (w 0x294a090c39d1bed 0x190411b414784ea 0x5e42b1827e82ef 0x3fc02541938612)))) (q (q (q (w 0x124034404b896e 0x65e280008093 0x1a63078481071d 0x6aa0d1c34310f1) (w 0x2a0d5cbcf1712 0x191c2bc86370c02 0x15fc1a341c98952 0x195a093cb23024e)) (q (w 0x19c2d44219849e 0x36b4026844c845b 0x5cc2248022809b 0x8f600d87f4846f) (w 0x360a122c3db0015 0x684607425b808e 0x3e1c78b82888503 0x125464a81f50d3a))) (q (q (w 0x36200ec059003a 0x36626283fb0736 0x234a051c13f0145 0xf6c00584771702) (w 0x10a424f8a8c827f 0x362c09f899508d2 0x232c3f582610272 0x1e8449b80010856)) (q (w 0x1543d4875f08ea 0x4fe02c806700c2 0xeb41ca8ed50761 0x112c37d8377003a) (w 0x1db4338842b0916 0x1e8449b879f133a 0x1a3407780cb08ea 0x306403085dd0f56)))))) (q (q (q (w 0x7d476580d883eb 0x18402c813f01b3 0x24dc00084751832 0x1d7c3cf890d0f42) (w 0x28a09fc5dd0f52 0x4fa051c1391b16 0x4fe26085d308aa 0x150429e8d4b0729)) (q (w 0x11d406c894683eb 0x16449b890d0ebe 0x1e843cf87a900c2 0x174c22a85dd1832) (w 0x36609f84c10002 0x28c09fc4090015 0x362051c2611b16 0x12ec30f429b978a))) (q (q (w 0x39c204808b0b36 0x299a045c0090272 0xaae24a81df83be 0x128205ec2690179) (w 0xb0416281fd04f2 0x3d41cc80b884d3 0x1f244af868d0ef6 0x2d0431483fb0f9a)) (q (w 0x153c17e8a7b1b12 0x12f413140b9817a 0x23cc62242638012 0x324c5338efd170a) (w 0xc5605c8f6b092a 0xcbc133847508d2 0x63f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2089081),(1,991319),(3,2040039),(4,163),(5,14631420108),(7,1148544913673306152),(8,123709689569484),(9,9408879935014975209512),(10,1040449721154461736),(11,11364230301021282689077),(12,36573917014325177474203692),(13,66527567454237),(14,462835196866442521843343256474477731840009),(15,136901613223976),(16,117654522871849),(17,8560081975006121230376),(19,64986515060305552884154408),(21,1026944425064693846),(22,1613965),(23,136904298946775),(25,887303695665373225),(26,846779546632224820),(28,8560320686677697003652),(29,18791063559),(30,1612345298024325127),(31,7647003275658099775292760694005798),(32,140752589545617),(33,572025875844210710),(34,4705979597358883394684320961953832),(35,69520577224711166858862737),(36,126455045546025),(37,77077101404006355901227060),(38,69521425950599287017889927),(39,896320791733747847),(40,1148541614736203933),(41,55529028624425),(43,463918595878232071),(45,2072663),(46,572023680243523613),(47,270245117452124165),(49,1950285694715600943),(52,940872213290207913022153146412),(54,79723788034088),(55,79723788017704),(56,75325540171817),(57,100063880339510),(60,7674624745369370665000),(61,77380661434342776035885213),(65,6936777500419930759220),(68,1035919733248090153),(69,968387731620339857),(70,2751758353),(71,63473212934652365481510022220072992812),(73,77075810226492939042750504),(74,487340844135886003878742332143037158408220),(75,8707709976289488240677),(76,4686036002956475031605),(77,712733),(78,14094924830806597050415),(79,16912711777),(80,8486529149602854527017),(81,8043501078399138463784),(83,1751958533391704108),(84,1270064574820999191),(85,563017030408970281),(87,139104932773974),(88,1153061706769203362),(89,16913186940),(90,4686036000754431860777),(91,8449410521610939695156),(92,2576128494085509591274428526215221),(93,127008962437172),(94,4161232949),(96,13135221294549273714756),(97,86321663205428),(98,86321663090740),(100,81923415244853),(107,1130507972356915350),(108,968340446848131112),(111,140202833707198),(116,968374534258720808),(117,1044962121573064870),(118,76170628607400296552956028),(121,56628540227591),(123,55528894382085),(126,1015895),(128,968354193227153461),(129,981897982155620454),(130,23018520584),(131,5838921781),(134,15436669071),(135,1134992876326821941),(136,1052357243690982082456530075695),(139,14698602683),(140,6936696433976565342260),(141,9445872500154771898583),(142,1148557007630123060),(143,1878141799081222197),(144,70126146993212147130081332),(145,4612231012259973103632),(146,8781713154505847472168),(147,9408979014206107172916),(148,68723436609558),(149,122609976574048),(150,9408852905717812002978),(152,572025880273846332),(153,1148541614735728785),(155,130870906009286561616986153),(159,119860794851473),(160,762603102947862041928107343876),(161,1153060608197533736),(162,126041881042235104743039005),(163,1017933926738911284),(164,1153045214162247887),(165,1139534415144861751),(166,77077470622648143599534120),(167,113945944534679557234941974),(168,9798992004),(174,563008232974041104),(175,9408979006507378294941),(176,23892623467),(177,180326417145864),(178,10773348927599370633253),(179,1139541012282720413),(180,10773348927599370608644),(181,95118829191208),(182,95118829854760),(183,125905692565544),(184,90718635196456),(185,125905154768936),(186,125905155432488),(187,1148557008301170740),(188,125905692565556),(189,1130529414310109317),(190,945824578021038810361714360375),(191,1139541563112464436),(192,1026915284114505769),(196,1148557008301645986),(198,1153045214162190493),(201,76473007492139706985095220),(202,1139534412393979956),(203,9445881510652964102334),(204,100617059360808),(205,96218475716648),(206,127005338427432),(207,100616522227752),(208,127005875298344),(209,1148556456263385142),(210,968374537145409671),(212,7674624743720103247912),(213,9408879935012694573097),(214,1823980390281453574),(215,1035923583015108649),(216,1035927981531652230),(217,101717039816745),(219,1117016417612955768),(220,100615448461398),(221,6493974569610130808872),(222,4685909895568429662255),(225,10920963413135516311560),(226,1121515068900688019),(227,153946661453920),(228,1148541614467678398),(229,122113314174699270299844652),(230,136904298913999),(231,14020912674531866746925),(232,1139537164662259740),(233,262474420123940274566078980100),(234,1139547610291675188),(235,140202833731744),(236,8560118009300832780328),(237,136351857418281),(238,8560118003803140194344),(239,96718751519599948252749865),(240,8560118009300698333224),(241,1139536065151549495),(244,1711436586065633325),(245,76473007546182902513541160),(247,9445872476508693905461),(248,15237474529527617470473),(249,1139536614907363414),(250,210015244607574),(251,8301827553025110147208),(252,463918594536169510),(253,102266259734690),(255,103915459944500),(260,1612420073472712742),(262,8120623111),(263,1139534415682797773),(264,105016045478050),(265,9150242665829321605160),(266,13909308940825219350550),(267,210564999929897),(268,68727597277225),(272,1607843348000579613),(273,9408848352086244196405),(275,846777896961876020),(276,139652339056761),(277,8053940326),(278,1807988108998335414281),(279,15054128501041931231312),(280,136353804419197),(281,945879286637256293598662344798),(282,855785096552194183),(283,8449401510561984184360),(284,1031427681042202664),(285,69521167556555819269013545),(286,6715317470899714048053),(287,77077470577600051758399528),(288,67102983767830900373586054),(289,9335083923479846879284),(290,14631403599),(291,77380587633839737316589620),(294,4095636603756207259692),(296,175930249420817),(299,11879702568),(300,846783027205854546688752582665),(301,38219808106126034267362915141748498577),(302,11879686184),(304,11879456808),(305,140204713124055),(308,57430765657761813230886952),(311,84931650991384318771388469),(312,14648255179535881527337),(313,12282388532),(314,12550823988),(315,118208037281844),(318,1121500773102043188),(319,71333560125763489279221905),(320,9408884439712303341608),(321,9445872504003733766317),(322,554649429729537246775478771752),(324,169328347742227),(326,140752589037663),(327,15827878430676097622045),(328,4686036011203215237198),(329,139104060465340),(330,846777896962129972),(331,572024230267830320),(332,828760198978109492),(333,118205620953141),(334,846777896022474804),(336,66526225276957),(341,96718751519599949393600553),(343,1139534415682314385),(344,391851654515187765),(345,8301741978034516303912),(346,9445872479805886726152),(347,792374716341868812860834414645),(349,140204444344510),(350,463926290983329833),(356,101717106917416),(357,136901614297140),(358,136901614297128),(359,140754602909879),(360,828757449729155124),(361,136351858475061),(362,136351858475049),(363,8523220017553651859496),(364,169333179768885),(365,4464571480832150511656),(366,1396149423549374502),(367,38387859362267956112711720),(368,126941712344346214680379418),(370,76168673036345256067563573),(371,9445773393467258994728),(372,140202833797277),(373,855785096552300596),(374,1044961016020934709),(375,103916399468596),(376,1031448572635545640),(381,139100906020916),(385,712781),(388,139100905775156),(389,1387177408264028189),(391,139100905906228),(392,8486502191234995904659),(393,1139514621251829917),(394,21103644623548494424083107805244334130),(395,1121499673590530100),(396,828762946817654836),(398,9334881264244320411700),(399,4685950432914086223925),(400,1842040974185308206),(401,851275997957562420),(402,1720444885033271351),(409,15385156547615750807578),(411,102266460979240),(412,1121496923536261172),(413,1148522920622260386),(415,279253417023897629),(418,1153058409375260724),(419,1139514621251829812),(424,1396207702229049394),(427,9334845229950213267601),(428,122113314269310600025178129),(429,8560320669634796781608),(433,195719848542285),(440,13691822212),(441,136904298913832),(442,15302434948),(447,6308945927),(448,7707625171273383191944584199708676),(453,828762948495392820),(455,4021840609816753848364),(456,126457663250566),(457,8781713155606768435252),(458,7181353014),(462,1022420481855488052),(467,4686017990757190131753),(468,3911142141423226830924),(469,70126147029240944149037108),(471,1837526928123871308),(473,1878069771003273269),(474,127008962355252),(475,4686022490508392587311),(476,56631627538487),(477,117659958976566),(478,4095636601008770613294),(479,1121520017173307552),(480,224855966539780),(481,229256563884085),(484,8412548518521824772136),(485,22012338246),(487,9445777926760680521892),(488,1013409982522040374),(489,76775349870719781284741294),(490,77380661294716891050516532),(491,175929981124653),(496,14094789722819252576264),(502,1148536114828992564),(503,1139511322648936488),(504,8449437548707335872564),(505,14094753694022233456687),(506,8449437545957482864692),(510,8449437548705657290792),(511,9408636703796895031348),(512,3800484181234002763814),(513,1139536614906896436),(515,7261984150551761667385009428332612),(518,138553498976310),(521,1153047412648288296),(525,123159664599136),(526,626473526762809309505466318900),(527,125358687567913),(530,1139548159778988084),(531,9408623198495906701364),(534,16712015912),(535,140204444524760),(536,794711),(537,1022608598670481767612419940439),(538,631412290155629643059306758196),(539,136903559790678),(540,1121522215793655848),(541,127008761045032),(542,1139511871331786804),(543,1441290985758621758),(545,1153058408301518900),(546,136904835899432),(548,15638241320),(555,15638257704),(558,7932955736791659372584),(559,8376949640860961376775875315990590),(560,7748194943147759593633510526124094),(562,102770058924569955711860789),(563,1044961022799355956),(569,21104030009140724997186816170066018333),(575,828762947891413044),(580,1040449725517127830),(582,1153060604506030237),(583,9408965495159814340742),(584,436896997912526856),(593,4685936895723166638088),(604,9187307306157555646504),(607,140204444155944),(611,122112945239815046927032358),(612,842263300809064500),(613,229254952878133),(614,10330654112321108541495),(615,1026906480504545308),(616,490947338857463852),(619,67706635124487806859509800),(621,572025878461734967),(622,1153045214564819101),(627,139104932896956),(629,41210631867110462402795968649508216952),(630,136353804419100),(632,139104932528168),(633,91888692688094768088285189),(634,4705987024999377424435598043922472),(638,1720444885033345071),(643,1026874047126208553),(647,1062975419294580776),(648,140204444491991),(651,139103322087612),(654,8486502182435815637142),(656,3984951637365066612804),(658,4685968447310246895654),(659,20670013493),(660,572017632728244262),(662,4686022494356817502249),(667,4026867729),(673,6490685541978368007296442041704477),(674,1044961020786090036),(675,175942530408493),(680,1639370194458083372),(681,1639378441399271468),(688,103374521194786397947863069),(691,1720444882952634419),(692,1121523865598214328),(696,16913186913),(697,1648378493358686254),(698,38085258972476226283339822),(700,140202833731774),(706,66526963597329),(709,1144045712428351662),(712,1026943866785669161),(717,7674624745370176069774),(719,56630687752233),(723,22817841234),(756,13691822215),(761,1144039658133823529),(764,1139547610023682263),(777,38387896273771049448300582),(782,126035202667773253900558386),(791,991249),(813,15827612679809471152133),(814,222652312633348),(815,224851335888900),(816,123155772317792),(817,15237402456538739040278),(819,1724939137335443543),(820,3481897),(821,1751958533056086060),(822,828762948495523990),(823,1769972931565568044),(824,3547445),(826,1837537374558077004),(827,100066028134454),(828,3318029),(830,3252503),(831,3173083187703512612868),(832,1256562576193077324),(835,3449113),(837,3514649),(838,3547417),(839,3186971),(841,3350811),(842,3514653),(846,3252517),(854,8191322751510926254246),(856,34088082022438),(859,3547433),(862,1783483730447679532),(864,1819512527466643500),(865,1842030525603495980),(871,1769972933713313868),(874,2531609),(875,138555176222816),(878,13909417040410885677094),(882,4685936921012873895977),(884,3547447),(885,1824016129241759820),(890,307041168527758110209454997532),(898,3547457),(901,8707908163810150654085),(902,3285319),(906,3449161),(908,3514697),(914,1333121018059104264),(916,32040076400018327283007504),(917,107606942992735544608718888),(920,34087612104721),(921,9371765713854255521845),(925,4612163442872735350828),(927,3449175),(928,63473212971790566438557358302467293212),(929,18790670343),(932,139104865665144),(933,37480611550192178326765596),(934,9150404781668655661109),(943,3514721),(950,3416421),(951,2924825),(957,3449191),(970,8707750515283405938852),(993,3137893),(994,762603102947862041928107630598),(1000,1117012568181407864),(1019,129757876101284),(1042,224307687710798),(1049,9408974512256620175567),(1055,8120680508),(1061,11806744970122809753660),(1082,1819524075560099884),(1087,139653278580805),(1091,1724912745834659862),(1093,1040432131183337622),(1106,124830151204862004552196151),(1112,1612356293946564646),(1124,7220844858558730357709732093394993),(1126,13691822217),(1130,1540287703718486098),(1135,1720444885033271358),(1136,188022797295638),(1137,1720444882952806462),(1138,1720444882952609847),(1139,127008962699471),(1140,169328817659957),(1141,3383639),(1144,3383607),(1145,2547993),(1146,34088551882774),(1147,3416445),(1149,1071984270166614182),(1150,18791194679),(1151,1153061708313116883),(1152,56630687637526),(1153,5369282568),(1156,423386197755600918),(1158,3383679),(1159,195720318345317),(1161,169330361147421),(1162,140204713124076),(1170,32040076422541273759072332),(1172,210562987049040),(1174,77078319190838247581622311),(1175,13909417057456000319541),(1177,27985223716),(1179,3416405),(1182,34088887427122),(1187,139648446742625),(1189,1720444884831944759),(1194,572008833749540902),(1195,14093884496543895789647),(1197,169328482099236),(1199,32039854985043497118449708),(1211,3416373),(1212,140754468577468),(1213,32988906012694),(1216,1044962114592628775),(1224,3449209),(1227,8120680496),(1228,69827109331031),(1229,6778429481),(1230,3383655),(1231,139654889193569),(1237,1026944424730042468),(1242,140204712927415),(1244,1396185707164614694),(1247,38388007003776739558539324),(1250,1724930340168548422),(1251,436900845464985608),(1255,138553766740065),(1256,180324604641285),(1259,15302434981),(1265,56630687858729),(1267,175930383720496),(1270,13134545706772720951337),(1271,76774980719648480066453646),(1272,136349106503689),(1278,3514711),(1279,391851654649405478),(1285,2293897),(1287,169335864074290),(1288,169333179736117),(1292,1153052362061512877),(1293,1720444885033148487),(1294,229252738285621),(1296,113260906021007),(1300,563017030878871612),(1308,162730942472230),(1311,4161085457),(1313,120411020517526),(1315,218254266122244),(1317,2293801),(1319,549700692219197857197966205078),(1322,108202661326193491427246103),(1323,180324605132841),(1325,115457101795687044351639596),(1326,18858262596),(1327,125356539945014),(1331,224307486400590),(1333,1783483732595425356),(1335,141303955308668),(1336,13909417045359224873001),(1340,1139538264443338916),(1341,38387490413869084560539692),(1346,100066027905078),(1348,3481929),(1359,139104932921528),(1362,115465033918169381509677135),(1365,233652999553065),(1369,55528894382121),(1370,1040435979809603719),(1374,18790817814),(1377,1711436586065690677),(1381,162730942472228),(1383,2629673),(1384,1333121018595975206),(1386,53332622835720),(1389,9335174028461703037104),(1390,936844940499099784),(1397,136349911851128),(1398,228703787843592),(1399,314474552821487180410968842286),(1402,9150553435095270719608),(1406,140754602909886),(1407,3984951637364395507720),(1414,9445746394417134698656),(1420,1153045214564425873),(1423,572025880273731646),(1431,127008962560166),(1434,1044962122311000230),(1442,1612349146651205670),(1446,828762948696850495),(1447,8191183131675536392342),(1451,1612345298226036774),(1453,139104060145787),(1455,10470203527),(1459,1720444885033402430),(1462,1130533264211607716),(1463,1148538315932745878),(1464,9445881505701738938530),(1465,138553766936645),(1466,218256749289476),(1467,139104060145843),(1472,139102919516317),(1474,27449819191),(1475,66525017374773),(1479,170428463505427),(1480,74962108724252676436459620),(1481,1603350193599430733),(1483,22817841239),(1486,70126220933327874010955926),(1489,14094708658021262041135),(1490,140754468757692),(1491,180326685605929),(1496,1117010915222388856),(1499,4575283472122610548780),(1500,17114603665),(1502,11437553349376742924335),(1503,1639378441399271473),(1506,991273),(1508,9445872506202958373028),(1510,18790817809),(1512,991254),(1513,99143944944950097314693188),(1514,18790817797),(1517,1612345298024915023),(1519,1135029716073300092),(1521,139102583701558),(1527,210015244607582),(1532,14094897809210108289103),(1534,175930384293947),(1537,13209454080476299665487),(1540,1265537886321950728),(1541,26391030824968),(1544,14094897809208564785231),(1546,968378385771675814),(1548,991240),(1549,14093884496543492988990),(1551,1720444884026351671),(1554,1148555360644898999),(1556,932341890627543180),(1562,1720506464261365885),(1568,572024229194088508),(1569,6308945939),(1570,1396172513025081391),(1577,139104060145851),(1578,4161241096),(1580,4161241110),(1581,1720444885033402462),(1582,56631627538454),(1584,31133566403654604560826376),(1590,1153060608197230779),(1592,2924552),(1599,999917328065020051),(1601,138550679707702),(1606,2433065),(1609,14942434715138039472204),(1610,14610393321811267543116),(1611,51509735027116656698627264127892078596),(1613,13209345994085242626116),(1615,936844940499099788),(1619,2293777),(1621,140203236532407),(1622,93091199274966624147718150),(1626,175930383761463),(1628,1139547610023649464),(1631,70126220757663846895992982),(1632,140754468946149),(1633,180326685523976),(1647,140754200338616),(1648,140204444524728),(1650,139104932896952),(1651,69827108929583),(1653,1013423728363749521),(1658,96725430024628251178475549),(1665,572025880273862718),(1673,140754602934447),(1674,55531176124457),(1675,1013431976446263441),(1679,14020966716627682312237),(1685,1819512527667970077),(1690,47834259308566),(1697,136354475253880),(1698,233650919079944),(1701,1720444884832075831),(1703,29058646064),(1704,9445881507351677558934),(1709,1139547610023649437),(1710,1396185707164614678),(1713,1126026365982359730),(1715,18790662161),(1718,1130525566757953671),(1725,1400686560898859058),(1726,8302034751047588880529),(1727,1396185709312139317),(1728,9445881507353825247377),(1729,999917328870719671),(1732,4685968444013859700798),(1733,7563957791726800871560),(1739,1117020816129425449),(1746,139103590686908),(1747,17114833125),(1752,47832782790709),(1757,3911115110478472429574),(1764,136349911810145),(1765,188023401275411),(1766,136904834859108),(1774,9335115446478148223133),(1778,9445872513896787853474),(1780,1612349146651205719),(1781,195719848542244),(1782,93695846661227923003334678),(1783,136904298913976),(1785,6308945942),(1786,32988905897992),(1787,1044961022799282325),(1789,29139474292744),(1793,123159664631894),(1794,139654620758103),(1798,1720444885033271343),(1799,1153045214363517085),(1802,100065222246409),(1804,572010484828921909),(1805,38085074460002242498510924),(1806,22817685581),(1807,1540287703248683030),(1808,1044961022799651021),(1815,9445881505702342918306),(1817,314468810017979606455237853228),(1819,37480611550192178528108572),(1828,262460819745340580137078677510),(1829,454892702174257160),(1832,14906410421715883859997),(1833,139103322226833),(1834,14093884495994609393686),(1840,1008906931979452512),(1842,1148554259522568349),(1843,208915598762037),(1851,633902377621617324592161013894),(1855,175930383654953),(1857,13691822229),(1858,69824827285557),(1859,1153061709118447799),(1861,1116993323036344440),(1864,4686017981958345646118),(1866,175925551816745),(1869,208915598770235),(1871,8120885303),(1874,227056332455986),(1875,169328347815977),(1876,1261066176290209847),(1885,1477237308465381417),(1888,1157564204669730870),(1889,1477288986585784361),(1892,180326282944580),(1895,855785096552431751),(1897,140754468692156),(1900,1135026966690889852),(1902,1153061708313157854),(1905,936861435589664925),(1907,193520556818511),(1908,1044961020786090148),(1913,126457864577158),(1918,1819512527668027438),(1919,1139534415682724000),(1920,1139538264443093156),(1921,1603338098971279396),(1925,3984960646213588795460),(1930,105015642783906),(1932,93098061459254595981475844),(1933,38387305910397900708528134),(1938,136904567431383),(1944,633902075611568394063066824878),(1951,1135007721545826428),(1952,67405289149334536252956812),(1955,9445872504002122743953),(1961,67103315912816914985099409),(1967,139646433239127),(1968,309517049676330102325489532957),(1969,9371981886633818906665),(1970,1121522216464916676),(1977,1139534415212552337),(1979,628945781760990156851004973196),(1981,3547153),(1985,9372081020809457844379),(1987,26642366473),(1990,1148544913942167758),(1993,1139537164662710374),(1995,140204712845519),(1999,968375087236694163),(2004,139103657705574),(2006,10368223230024374321205),(2007,1153060599606190097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753263 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x59e7cb81671229 0x9ac4ce803d01b5 0x24f462c86fd0b7e 0x325477e867d069e) (w 0xf61ca80b91926 0xbf44bc824512bd 0x3d1c70a424585e6 0x12541fd800b15aa)) (q (w 0x19c42a3433587b6 0x4e4051433d8e0a 0x1f5c1b2c05506bb 0xada1c2cca701ea) (w 0x1a1434589770e06 0x2e041228335070a 0x21c443d803d0656 0x58201ec42b072a))) (q (q (w 0x17f412281f50f86 0x2f417984e70c2a 0x1924246821f127a 0x3b4c12241618012) (w 0x123410f82f305ea 0xcbc0b042458012 0x1faa0b0c2670856 0x1a2c65380f506ca)) (q (w 0x91414386db1702 0xf413381611196 0xb3410f825702ce 0x10b43248a9f091a) (w 0x2b5201ec009000e 0x1af464983fb1f0e 0x58617e8efd12be 0x3e1c34483871a89)))) (q (q (q (w 0x29ac6dd8b850e12 0x11d42348a670d9e 0x59c24a81bc82cf 0x11d4234831f02c2) (w 0x33405e8267127a 0x58619788f501a2 0x11d401e88c30856 0x1ec3e8416788d2)) (q (w 0x234431f8f971702 0x11d401e887702ce 0x1f9a03dc00908d2 0x59e65380f506ca) (w 0xd7c0a984491e01 0x132c50e828b1166 0xfec11741bd92ee 0x1d8c2a3895f0d86))) (q (q (w 0x1a2c34689770e06 0xcac5c081670d0a 0x6f437f422f9186 0x9546a74245869e) (w 0x2b5426280670ec6 0x19bc64983fb0d92 0x91417e8efd12be 0x8be461822f017a)) (q (w 0x24dc544801d0745 0x1a14344837712ee 0x130c07381670896 0x7646184750916) (w 0x243410e8567141d 0x1a0c12e808512ee 0x39c0b38cbf0d0a 0x115c0d080eb0fa2))))) (q (q (q (q (w 0x3ac3e8855b0012 0x2e445e84570342 0x91410f8313003a 0x57c468822f0662) (w 0x11d401e88c300f6 0x11545c0800908d2 0x11a423a803d0982 0xfec2b68d88803b)) (q (w 0x3044601403d892a 0x1ee3b187810f9a 0x1c0406d86870e85 0x24f41a78c5904d6) (w 0x243447185a6810b 0x1a0404240b9926e 0x1c0a042c395007a 0x33d206dccb5051e))) (q (q (w 0x57e382868d0ce2 0x251a0b3c01d1b91 0x11e4400826302c2 0x13c41668a850856) (w 0x233a00ec167003a 0x179a0b0c01d08ee 0xb3425f4167888a 0xc9c1348874845f)) (q (w 0x8bc46942458012 0x22d45b98f0a84d3 0x154c2af85b51c42 0x171400583fb06f6) (w 0x18dc57e895f0f06 0xc9c19680a70576 0x7f400388bf118e 0xfec1bd8520814f)))) (q (q (q (w 0x2dd43c28a6b0aa6 0x22d45b984e101ee 0x140207bc267118e 0x9742ac816f0f2a) (w 0x3dc05388f4851f 0x10b417982f5051e 0x9740fe8007117e 0x8b432e81ca814f)) (q (w 0x1bfc62280f500c2 0x25dc06688f10d16 0x23a44bd86d30db6 0x2f7c05881fd014e) (w 0x9a4641826701e6 0x234c00388bf118e 0x24537847508d2 0x5b402a84b8814f))) (q (q (w 0xfec08081fb15aa 0x1bac13d82790332 0x117416082c51926 0x241668327048a) (w 0x1dd4031876a81e7 0x9e41604063921e 0x3de0048f1503f6 0x3dc14780631169)) (q (w 0xbf45db895f043e 0x21401e80bd05e6 0x21e416680e701e6 0x22fc463842d0856) (w 0xcbc18a4063800e 0x11a423a806304ce 0x29c00388bf118e 0x7600e816108ee)))))) (q (q (q (q (q (w 0x39dc2e3804d01ad 0xd0c07382bb0c6e 0x1192026c643000e 0x24dc27285230aaa) (w 0x266c34288b312ee 0x11dc46788bd1496 0xaac1194063803a 0x149c75388d114f6)) (q (w 0x24343818da70aaa 0x1a0c34588b312ee 0x230c525899b0d0a 0x11e4401847508d2) (w 0x18c23b88cf003a 0x29e401984f880c7 0xce2aa8cc10b8a 0x7b44cd88ad1b9a))) (q (q (w 0x192423c87ff091a 0x1c23b801d117e 0x77a042c00900c6 0x1a2c346870300f6) (w 0xca05eca4b014f 0x22da019c6490a5e 0x22bc03580f5014e 0x98c24681ed0066)) (q (w 0x2f2053c0090c92 0x13206bc0a7118e 0x3ce0d9804d897a 0x35c53788d319be) (w 0x29e4cd80a7116a 0x251c23c88010179 0x214053809f04c6 0x7600e847700c6)))) (q (q (q (w 0x227a031cf931141 0x632042c8ab085e 0xbc053c00b0816 0x164205ec1cd0c9e) (w 0x1b5465340338066 0x3d1c17987dd11d2 0x3ebc44f40d792f2 0x16b420485550fba)) (q (w 0x35c005858115b6 0x95c166886d1702 0x7b401984f1085a 0x35e0048649091a) (w 0x113c0e685f9014d 0x7aa053c64901ae 0x5d401140d78636 0x29e00e80a682c3))) (q (q (w 0xdbc12f80c905c9 0x1fc64f83d907a6 0x4e40058557081e 0x71452180c98116) (w 0x1f74297800701ce 0x227c04c886d0a6e 0x186c45183011336 0x1b9404c416d8dae)) (q (w 0x5b415e808482eb 0x1c45086d70602 0x327c2c585aa810b 0x4e4207807f0aae) (w 0x97c2ac8f3082db 0x5b40958f5303da 0x8ea095c0090116 0x360a006c007001a))))) (q (q (q (q (w 0x108425a80ff0a3a 0x4ac2f0800d0192 0x14bc003813901ce 0x5d429b886d0fba) (w 0x228c36b83010c36 0x266c44f80071142 0x3cc670400d810a 0x266c44f800d1156)) (q (w 0x1fc7a082c0801b 0x2c188827b081e 0x4e407380070192 0x96c7a940858116) (w 0x2409c8421096a 0xdd477180f68193 0x103c03f806f193e 0x32400580a3010a))) (q (q (w 0x1c13081390116 0x21607382cd085a 0x151c051c3690701 0xecc50e80c98e06) (w 0x1a14345897711ee 0x1f740338ca71bea 0x1c4508301010a 0x21636b85f10c36)) (q (w 0x2844197845f0da5 0x10ac042886d01e7 0x120423786d71146 0x31fa042c00d0dae) (w 0x1bc07881010196 0x11c142802300aa 0x1b6c34580071142 0x1f40dd81b11422)))) (q (q (q (w 0x97421680070272 0x1b6c34581c710da 0x344c117886d1422 0x2432184bd0162) (w 0x1b5c00680851156 0x2f2006c01d014e 0xa0a006c00d089e 0x227c308852f0b8a)) (q (w 0x1924019899b0aba 0x1a4407c810a8047 0x8b47c381e50406 0x1a2c34a8c4501ea) (w 0x1b6c19f80cd11e2 0x23a4197897b0da6 0x13c4166886d04ce 0x8c17f80071142))) (q (q (w 0x121436b82631156 0x3792011c7fb08e2 0x173c779804f034a 0x134c223844b0b8e) (w 0x113c00384ab01ce 0x32e40d980090c96 0x133a019c0230dae 0x8c01984851e4a)) (q (w 0x3400e802306e6 0x137477f800a801b 0x8e32684ab0276 0x266c4598cc10bfa) (w 0x3dcc3f340338c9a 0x22cc1b38fad194e 0xce32680330286 0x229a042cacf06a5))))))) (q (q (q (q (q (q (w 0xce006801d0066 0x22c0d783910d59 0x12ac0738b4f09d6 0x1c2c03840a78276) (w 0x156404381f70a46 0x166c12f807d014e 0x1f9c43b84111ea6 0x266c29b88b30132)) (q (w 0x7445384ab0276 0xcc46783011186 0x1c6004800d03b6 0x1e4053c06d02a1) (w 0x22c7a983110352 0x11bc07940bd8012 0x104405e40f38902 0x32205ec13b0956))) (q (q (w 0x25dc47b8a1d0996 0x329c6fa86850d16 0x32618087e713e2 0x10ac05e80f310ed) (w 0x7445380c91186 0xcc46785f100e2 0xf7c0ae40bd801a 0x1c4c3e3839f0c52)) (q (w 0x2e42079c301143a 0x15ac079835f06ce 0x454193821b0b5e 0xddc13d80fb182a) (w 0x2e74013805502a2 0x6840d4807900fa 0x12ac46180e71ea6 0x115c13084110122)))) (q (q (q (w 0x4ec06480bd002a 0x233c2f8801d114e 0x24038800d0066 0x132c3e3846080e3) (w 0x1c443b8099065e 0xc04461801d0856 0xcc467848108de 0x13740054033801a)) (q (w 0x1c609d81d70c8e 0x234400e82e9114d 0x512019c00d0066 0x1a14459864d12ee) (w 0x1214525899b119e 0xcc401801d114e 0x5240054079801a 0x246326820f0236))) (q (q (w 0x1a146538e530fcd 0x1e424288cf037a 0xcc255880305fe 0x36006801d114e) (w 0x31c200ec477117d 0x255a019c9ed00d6 0x113203cc3fb1252 0x108407f812f021a)) (q (w 0xd9c1d98aec8133 0x3260cf82c2817b 0x22e0458a430015 0x360c2e78049058d) (w 0x240fd4049821a 0x3de004832281e7 0xd1a07cc0090675 0x245b840fb8012))))) (q (q (q (q (w 0x42e004811c8203 0xf52086c009048d 0x241ff41158012 0x4760048ddc8237) (w 0x3c52095c0090839 0x2421341458012 0x5d60048a4e8293 0x12320c6c009197d)) (q (w 0x247a941a58012 0x6f600482108377 0x4b20e2c0091c5d 0x24058412d8012) (w 0x71e00484348163 0xcda0c4c0090311 0x2402241cb8012 0x736004823e808b))) (q (q (w 0x3a0efc00909e9 0x24025400f8012 0x2600481268097 0x6ea093c1d30381) (w 0x19340a141e58956 0x39c024813483d7 0x61c04e81c08093 0x14041e988cc830f)) (q (w 0x9742ac816f03c2 0x266c45641f783da 0x74c3348ad083f7 0x2acc1b582010d12) (w 0xcc6fa8c0b01ea 0x1ffa019c06b02b6 0x56e45680631c96 0x2d643880b5117d)))) (q (q (q (w 0x22615c80890269 0x23820dbc1b71a2d 0x1b4c1c188eb1c36 0x3f41808a110562) (w 0x80e037815083a7 0x3d2107c749119d 0x24241e0806104de 0x124c03c847b075e)) (q (w 0x27c203cc3010be2 0xd72108c05506ba 0x11dc10742138426 0x83a10dc00d114e) (w 0x23ac2b0420f801a 0x3d4342868312ee 0x8ce00688991006 0x12641f985471ec1))) (q (q (w 0x1a0c4868301092e 0x25dc16c868b0e06 0x37a4459423b8d0a 0x18e4205856b0826) (w 0x7141a188bd01be 0x8ec468800f0c8e 0x86c4618683133a 0x200c6d888770916)) (q (w 0x83c180800d1132 0x12642438a6a8477 0x20406f423f892e 0x234432381c50686) (w 0x9847c380a5047e 0x33c02a813d0822 0x329c07780f50fce 0x122c10d88c30476)))))) (q (q (q (q (q (w 0x22644018db110ee 0x2061078301001a 0xc04006874d1131 0x81436140a5841e) (w 0x2ff41f98355104a 0x23dc48687030c1e 0x3d434286830d16 0x226446185f10932)) (q (w 0x8161078301001a 0x191c1a184dd01bd 0x2b74745817481bf 0x27c415984110352) (w 0x37c468820500aa 0x20409d848b014a 0x114c6c040818436 0x204035820482eb))) (q (q (w 0x22f47618b6c840b 0x32ac7438a890ab2 0x54c43b8689038a 0x37ec6d880f51166) (w 0x3444c88031c96 0x1ac245820f0602 0x81446886470102 0x37c05240818436)) (q (w 0x8144688081014b 0x296a040c48b0436 0xde40c688d103fa 0x8cc22b81a11956) (w 0xc2c46a85bb117a 0x25dc475890d1226 0x21dc06586850d06 0x200c6d8890901ea)))) (q (q (q (w 0xc0410d800d1132 0x13420e2c081041e 0xf0c3818547195a 0x3d4342868b12ee) (w 0x3104198832b0602 0xc0446181fd86fe 0x226410780810be2 0x82c0514205801a)) (q (w 0xf0c50e84cb0516 0x28e180897711ee 0x292105c3bd18b5 0x86c10288d10962) (w 0xc040fe40a5838a 0x32c6a841c58be2 0x22646d8890910ee 0x2041078301001a))) (q (q (w 0x234432380a503b6 0x492052c21b040a 0x316c2a588b30ad6 0x1f043e6860f03d2) (w 0x310432e8875067a 0x20418088c31886 0x86c208806100b2 0x29403589f104c2)) (q (w 0x83c2f8800d1132 0x104400681748103 0x234432380a513e2 0x632040c21b0102) (w 0x271431140a58342 0x586224816082eb 0x15640d885e90a01 0x5be224835b02de))))) (q (q (q (q (w 0xe20c6c19f0589 0x12c406f4039879e 0x17e0ac805e81bf 0x10a0acc0af1135) (w 0x74450404381aa 0x24c06e81508363 0x74a049c09301c6 0x284406a86d31d4a)) (q (w 0x11bc240841704ce 0x2c6461a85b281bb 0x329c3ed841104c2 0x28c3fc86850f8e) (w 0x193c21685f1090a 0x20400681591c06 0x74e5dc87da81c7 0x284436d868b194e))) (q (q (w 0x3444e81591c06 0x21aa0edc08101c6 0x38c44e81db045e 0x2a071c081001a) (w 0x104252816d82da 0x1fe43ed80419632 0x1c30d84850a6e 0x564701864f0602)) (q (w 0x34071841f0a5e 0x49c14341db8102 0x1a240aa89770cd2 0x329c046805f0d0a) (w 0x74c02fc06b04a6 0x224c44a81db113a 0x380c18080e3000e 0x236006808102b2)))) (q (q (q (w 0x29a071c2cd0bcd 0xd743f440a780de 0x372093c05500ce 0x16c43681b10086) (w 0x1c04680fd08ee 0x2a9412c40438102 0x1a1439e87c701ea 0x12042f884170146)) (q (w 0x21c443980fd08de 0x23404080071d0a 0x21bc0a980388147 0x90405e8df5000a) (w 0x1f5c07f83f900ce 0x2ee403881d709b2 0x26c3fa813b0962 0x12c4689810104ba))) (q (q (w 0x34d406580fd0602 0x10c20b842d06fa 0x1c083887b10e2 0x38c04080a3011a) (w 0x1e2021c081085a 0x1ccc537407188d6 0x20402186430146 0x342b44079811a)) (q (w 0xb34021864f085a 0x3f2021c08100f2 0x21c4439807180e2 0x33940ad40799c32) (w 0x1e403581b3016a 0x204003808d0086 0x71424c815c80f3 0xdf4035805f1206)))))))) (q (q (q (q (q (q (q (w 0x167c039830110e6 0x1ce046804300f2 0x21c467080531159 0x1cc04080071182) (w 0x21ba029c0430366 0x21cc43d8ce10066 0x1cc04080530b3e 0xce02181b3011a)) (q (w 0x14f429f866717dd 0x1c6249807100a7 0x156403e8f770b59 0x1f12039c1ed04be) (w 0xf0c3e581c307e6 0x27f438286b70ce2 0x1e618087450e7a 0x340388fa90361))) (q (q (w 0x13040468081000e 0x1f84327804080e3 0x6c40fd87ff1b9a 0x16c30d8081000e) (w 0xc0429b899b090a 0x106021808d01fa 0x3f478d807911a9 0x193c1464079882e)) (q (w 0x1e445180530fc6 0x24044f18057019e 0x105c18085370082 0x234040806b01fa) (w 0x5d2020c0710086 0x14e24c856d0706 0x2284038c0df0ffd 0xcc04080071182)))) (q (q (q (w 0x3f424284770082 0x33ac0b64079811a 0x10440398e0f028a 0x14bc327813b0fd6) (w 0x17cc455880700be 0xcc04080071196 0x3f423b83010082 0x10c04689010196)) (q (w 0x11442e28c248083 0xaec005842f1eca 0x17e32182cf0686 0x17c2c880df099d) (w 0xcc0218081001a 0x3604680fd08ee 0x15e42be8a1901f1 0xd7c00680408067))) (q (q (w 0x3f4242807913c6 0xb02006c043011a 0xb6c0064041828a 0x16401d83a28087) (w 0x1ea438c87ab0d1a 0x1ce5e2800c80bf 0x232a03ccfa9117d 0x150429e83951a96)) (q (w 0x16403081408103 0x236338868d01ea 0x32051c199057d 0x6c00640b5847a) (w 0x3416f88a08037 0x37616f87dc817b 0x374130835103b1 0x1ba44ad81531ef6))))) (q (q (q (q (w 0x342ee87ab0ce2 0x2f4169845704ce 0x224a05ec00d0ba6 0x37600688a101b2) (w 0x343ee80d90fb5 0x2d45c0838481c7 0x21ac43c87ab0d1a 0x2d600685dd017a)) (q (w 0x3445f82a103a1 0x3e60a5889a817b 0x76400581170395 0x145c4dc818301d6) (w 0xbcc374845704ce 0x19c44ad815311d2 0x3ae00685dd0f56 0x1fa40c1826103b1))) (q (q (w 0x54c0758ca71372 0x99c338868d12b6 0x17743d586e908ae 0x2e0401140eb801a) (w 0x5c16980ea8047 0x1eac33885d301f2 0x5e05a800d0bba 0x5c43c8ec103dd)) (q (w 0x5e00680b50982 0x227205ac0011181 0x3400088ab0536 0x406000887a81d7) (w 0x41e3f58f73100d 0x44698ca70036 0x3e6346800d01f2 0x1eac00b80eb0202)))) (q (q (q (w 0x29200bc00d0bba 0xa240a982d704ba 0x16403080cb0cfe 0x1a3407a8bd100aa) (w 0x342ee87ab0ce2 0x3b8a08bc457053e 0x35c1ab840f13ae 0x115c07380a50116)) (q (w 0xa8407187fb04c2 0x37406c88a9194e 0x1eac34685d308aa 0x35e00680170bba) (w 0x5c06b811700f1 0xac15787de81af 0x17743d0811f0ffa 0x1a34653864d001a))) (q (q (w 0x50c00685dd0f56 0x17743d5815f0c9a 0x3ba2015c1a1001a 0x330c1d088b506be) (w 0x2e7402a802706ee 0x39c0dd80150352 0x10440d084570956 0xac0878ca70fd2)) (q (w 0x1ea438c87ab0d1a 0x35c05e800d0bba 0x17c6564027802e 0x16cc5d283f905e6) (w 0x87c12b857b0876 0x193444887f9034a 0x9c44d81f302be 0x35c05e84570342)))))) (q (q (q (q (q (w 0x342ee87ab0ce2 0x40404017802e 0x17743cf890d002e 0x44694017801a) (w 0x21e40d08432804f 0x1e7c21580790086 0x21e2015c00d0bb2 0x17643d586e91afe)) (q (w 0x3cfc052405f801a 0x984076807700fa 0x3203bc4570822 0x1dc3f440818c5e) (w 0x22a402f810f0102 0x1e422b805b0056 0xae00680170856 0x17140d1804f091d))) (q (q (w 0x684140851b11f6 0x234c2bb804310f2 0xac215807908ae 0x345e2801700b6) (w 0x32b401d83a0802f 0xe3c13584ef1f0e 0x73c143828b0d7a 0x1ea438c86710d1a)) (q (w 0x24343d5870507e6 0x17c456183cd0f3e 0xc042ec87a111ee 0x399c497832b001a) (w 0x342ec87a111ee 0x4455402b802e 0x10e00684770077 0x2e1a027c2ed0019)))) (q (q (q (w 0x10c007804f10fe 0x3405a84570602 0x5e015801700e6 0x62008c40b0021) (w 0x256c474820705ea 0x1ba43d382670222 0x24340fa899d0ce2 0x342ea87ab0f3e)) (q (w 0x2d1430e89968033 0x1b2478c825509c2 0x1af43378e490d3a 0x274673402b801a) (w 0x2b40154043801a 0x23433f82f504d6 0x329c0fa86710f42 0xcf434680ef0032))) (q (q (w 0x306403080590f56 0x1e7c4ce890d0086 0x6600b800d0baa 0x22aa015c4c101d5) (w 0x2272021c00d0446 0x3e408089b5020e 0x1a34653802b0086 0x6c01385d50f56)) (q (w 0x232a00dc019001a 0x48c00d402b8002 0x1a3465380190056 0x6600685d50f56) (w 0x16fc270869f1e31 0x34c03081f10cba 0x1a3447e80ef1832 0x23ac6e587ab0ce2))))) (q (q (q (q (w 0x6400685d50f3e 0x12ac024400d802e 0x36039800c802f 0x11b46498ee70dd5) (w 0xcc0d5401988fa 0x3e342918405032e 0x18c3ff401b8c8e 0xdc60c4033917e)) (q (w 0x17743d5868d01de 0x10e00088b6806f 0x201a027c1451829 0x3840a840598002) (w 0x1862828d4a80bf 0x18e240846f08c1 0x1c643cf890d07c1 0xfc2ee40738f52))) (q (q (w 0x150a01fc32f0316 0x51a00cc0191a56 0x1b411b4077801a 0x1e600682570336) (w 0x206006801f0871 0x61c236847d0031 0x19a4381876300f6 0x1a2c346899d121a)) (q (w 0x200c07a86830d12 0x3417d8c6c8033 0x3400f816680f7 0xcbc60d8290811b) (w 0x17c42ec879f121a 0x27c41308236813b 0x28e2052c00d00aa 0x6f411a40ad830a)))) (q (q (q (w 0x67c16481d903ba 0x171421f40bd801a 0x173405b40d794f2 0x8da05bc00d08ce) (w 0x1bd416e81831416 0x2ef41008479013a 0x279c0fa834f0492 0x1a343748705065e)) (q (w 0x17643cf890d0f56 0xc24149409d801a 0x5cc06cc55514f2 0x267c06ec00d0892) (w 0x404e847900b2 0x2a1406e8c82813b 0x266443d409d813a 0x27206ec0011d3e))) (q (q (w 0x13ca04ec0dd178a 0x32546498a470d96 0x11dc23a86f511ca 0x2ef4068800d0402) (w 0x2f441a78b8f08f2 0x1c1419781f513ce 0x24343d5868d0dd2 0x233a06ec5d90f3e)) (q (w 0x11240b9847701b2 0x4e40e340d9801a 0x24343a040e3801a 0x1a0c1278c550916) (w 0x292c042806b1ada 0x54408e821f08aa 0xcbc14a83f502f2 0x10f4468861716ee))))))) (q (q (q (q (q (q (w 0x226400485550612 0x130423b80fd119e 0xb5400681091186 0x36604e887701b2) (w 0x3f446780091131 0x3646e440eb801a 0x168c0f0409d813a 0x3b62ac827e81b3)) (q (w 0x7644af818305b9 0xd3c1248ba30402 0x23c4486870306a6 0x299c5c286830d16) (w 0xd207cc32f08ea 0xeaa01ac00d05de 0x7840a880c50052 0x9dc01a81cb008a))) (q (q (w 0xa72022c00d02e6 0x201406d82f30242 0x339453788c7008a 0x14bc0b9801f011a) (w 0x36e00680fd02b2 0x1bac5c288f3098d 0xf4358847514ce 0x11a445f88c70316)) (q (w 0xbcc62a4107865e 0x1c197810709ce 0x7545e4410780d6 0x14bc469810f8aaa) (w 0x92410e4111801a 0x201419381150d62 0xb42e284790c6e 0x5e42ac854508ce)))) (q (q (q (w 0x244968bdf0162 0x14bc0838a6f0222 0x3406d80fd02b2 0x21e4324810e81b7) (w 0x3404e852f01b6 0x1a1c754409d88ee 0x3f40ac40db8e02 0x43e00681fe820f)) (q (w 0xa62088c00d0529 0x341684117801a 0x48600682ea823f 0xc32091c00d0539) (w 0x341394141801a 0x51e00682748287 0x5a20a5c00d05f5 0x340b24155801a))) (q (q (w 0x576006817882b7 0xc3a0afc00d0611 0x3418b4165801a 0x5a6006827c82cf) (w 0xc720b6c00d0631 0x3407b4175801a 0x5e6006833881ef 0x3ea0c2c00d0689)) (q (w 0x341c540fb801a 0x65e006839c830f 0x42a0cdc00d04ed 0x34086410b801a) (w 0x4560068114821b 0xf220d1c00d0a0d 0x3411341a5801a 0x6ae00683ec8353))))) (q (q (q (q (w 0xfd20d8c00d07e1 0x3408d41b3801a 0x6f600684028237 0x1092095c00d0255) (w 0x340a441c3801a 0x716006843c8293 0x119a0e3c00d0885 0x3412141cf801a)) (q (w 0x2ee00680ba83a3 0x11fa0e9c00d0725 0x341da41d7801a 0x30e00680c283b7) (w 0x3120eec00d0595 0x3408c40c5801a 0x78600684c88233 0x7520f7c00d0a89))) (q (q (w 0x3400f41d5801a 0x5ce0068172803f 0x5c20cac00d0329 0x341644171801a) (w 0x5ae006816a83e3 0x5320fdc00d0e55 0x340bf414d801a 0x7f6006823882ff)) (q (w 0xfba0ffc00d07f9 0x3426b4205801a 0x73600681cc840f 0x143a107c00d05e1) (w 0x34074421b801a 0x26006800881d3 0x20a0c9c00d0325 0x340254083801a)))) (q (q (q (w 0x88e00682368097 0x5da009c00d0025 0xfc453400d801a 0x236327808c807f) (w 0x286c68f826d0e75 0x29c419789b909fa 0x1ba438285f10316 0x24343d088f70f56)) (q (w 0x23a0bbc5d70f3e 0x19d4190813108de 0x23e2eb879f121a 0x15ec31280fb16b5) (w 0x4c62aa817f0ad6 0x5fe03b821f01e5 0x76c0e9857b01e5 0xbe4182824c843f))) (q (q (w 0x89e4df8b1f1a06 0x44c0a880bf1f05 0x3cc07b81470106 0x13945978b35071a) (w 0x257a041c52303b6 0x3a6c005848102fe 0x152c2ab83e708de 0x24340e98d1f064a)) (q (w 0x1e7c2b5870511ee 0x176468187ab0f42 0x17c40ed84e5065e 0x112406b40bf91ce) (w 0x17643d5870502e6 0x4455832f0aaa 0x170470e83a881af 0x26e474883e30227)))))) (q (q (q (q (q (w 0xcbc06b818b14e2 0x24dc3d586e91146 0x445585d90f42 0x11bc49240d7813a) (w 0x228c0be41478902 0x17c42ec879f121a 0x22ac21580d71152 0x27420d809d0002)) (q (w 0x87c0a58c5281af 0x52e04e88a90aaa 0x22840a588a3017d 0x27400088ab01ae) (w 0x2fc452888e817f 0x1e7c06b88a10a46 0x27400088ab0bb2 0x19240ea8bc8817f))) (q (q (w 0x198206bc52f0aaa 0x35c454801f008a 0xd32022c09d0a5e 0x1f3438286e9098e) (w 0x1bac1d7832108c2 0xcbc0c5856f0ada 0x14b40a5c48108de 0x11421588a302fb)) (q (w 0x22a42f880071142 0x27405f88a701ae 0x12f476e81ce82ff 0x92451c41d38162) (w 0x1e0408786b7043a 0x137c24285090ff6 0x7bc0e7856b005a 0x2c40e9815d0ab2)))) (q (q (q (w 0x62c0bf88ab0c86 0x14bc06b88a9008a 0x2fc45380071142 0x60c0fc402d813a) (w 0x22ac0e5832f03b2 0x5cc00f84bf006a 0x167c00388a10a5e 0x1c450809b0ff6)) (q (w 0x229c016888f013a 0x189a016c09d017e 0x1d2a01ac5f508b2 0x1162b685050796) (w 0x18a42db85b90129 0x7d401a80450c4a 0x26743d08937013a 0x1e7c4868109065e))) (q (q (w 0x17643d487190856 0xe9422c8e36808b 0x11342e5820f06be 0x142c5ed812706ee) (w 0x26e406585bf0132 0x4ec02282ad0dba 0x27408481bd0956 0x1eac374832f0a06)) (q (w 0x7d43d48719133a 0xb42ec879f121a 0x17440240458856 0x233c01388c7008a) (w 0x9e0168f2503d6 0x3cc2ab80771db1 0x76c473843b0fee 0x5cc01388bf09ca))))) (q (q (q (q (w 0x18a013c02d03d6 0x1e7c681890d0a7a 0x116197809d0bb2 0x1f1c04ac8f71a3d) (w 0xd641a6846104aa 0x1bac1d786c90642 0xcbc2b7856d0d9e 0x1a3c3c140998be2)) (q (w 0xccc05fc5510152 0x35e47b82f91d36 0xda403a815b0cb5 0x325c33c8ca70d3a) (w 0xa8c06b86c10d7a 0x3c40c7832f171e 0x230c2748183014a 0x1a3447b8d1f0c26))) (q (q (w 0x1f343e387cb0dd2 0x1204237809916ce 0x42446185f1013a 0x10ac0138045065e) (w 0x18a03ac02d1e4a 0x1d437e8099921a 0x114461832f013a 0xb4792842b004e)) (q (w 0x3c94215804515d6 0x88a03ac027005a 0x182c41f40a5814e 0x19747c389d0814f) (w 0x1cec36086bd06f6 0xaa405f82e081af 0x2fe13682f91d36 0x3c60c7819101ad)))) (q (q (q (w 0x35c2848225132d 0xab415380d10b7e 0x29c68f80bf01e2 0xac274848108de) (w 0x1e8447b87051322 0x1ea438c879f133a 0x17643d586e9171e 0x1fac13080a4814f)) (q (w 0x2960c182a51ace 0x22c428583e50ae9 0x33406b40d18b6e 0x1cec1bd8215041a) (w 0xcb42ec87a90e32 0x82409240cd8652 0x152c208826109f6 0xc14128860f0fd6))) (q (q (w 0x120423780d1019a 0x1c14000844902e6 0x26743d088f70f56 0x29419685d90f3e) (w 0x1a34084819b014e 0x401585d90f56 0x2942428058814b 0xf3c014816e814b)) (q (w 0x734689825d0072 0x12a422481730162 0x1d405288d10c8e 0x9c0168f250a06) (w 0x155c03b81028073 0x239c21d87f701e6 0x5cc45e84e503b6 0x12140f0805880eb))))))))) (q (q (q (q (q (q (q (q (w 0x76c21d8df701e6 0x1d402280b509ca 0x5cc22480270072 0x9e0168f250856) (w 0x1ba449b81131371 0x3a442ee87ab0f42 0x2741d3853d0ada 0xe60c5832f0856)) (q (w 0x1424238848314f5 0x7042df826d049e 0x23c44ce86691372 0x292c03586830d12) (w 0xe446781bd1006 0x54201ccf250316 0x20c1c68075818a 0x37dc08b4077965e))) (q (q (w 0x26e40df826502a6 0x66c09d80770306 0xcc272852300d6 0x1ba430d8109037a) (w 0x1de2ec87ab0d6e 0x2012019c05d0065 0xcc098805d00ee 0x17643cf890d03ea)) (q (w 0xe4197842b013a 0x87a019cf2505aa 0x233c2aa864d00f6 0x3c9401c8033117a) (w 0x2f1407588d08067 0x2b2019cf250066 0x14f40bb82270496 0x17643d58d030d6e)))) (q (q (q (w 0xb40138033065e 0x1c1404a81368073 0xcbc23087cd0f8e 0x1de23784810be2) (w 0xcc461842b013a 0xb401380391e4a 0x20e5e280268073 0x47c1b8819709fd)) (q (w 0x45426e815d0ab2 0x2bac25486470162 0xcc01c808311a2 0xb4792802705aa) (w 0xce02d81f2804f 0xcc05980030089 0x9c01680010452 0xce01980b28073))) (q (q (w 0xc0c68f80bf1c65 0x63c37e87b50dd2 0x27fc33187450e7e 0x17c4197837d1c3e) (w 0x125c04d841701aa 0x6740b0404589b6 0xdc40e580f30052 0x83c6fb855703c2)) (q (w 0xa627281db0fee 0x22645758045117a 0x5cc224808d1186 0x9c01c803309d2) (w 0x35f40db4083805a 0x136c3f3848b0822 0x114c57580d50e62 0x5f204ac32f1132))))) (q (q (q (q (w 0x167c2f8809d112a 0x1f842458b18814b 0x26c39884db0ffe 0x193c052889301aa) (w 0xcbc0418095000e 0xb401380390066 0x25668981488107 0x1f9c13081330299)) (q (w 0x387c3a2868d1ace 0x4c04d88bd09da 0x226446880d5082e 0x6c45e4013811a) (w 0x6e44c88d10b3e 0x2540f78e83016d 0x1fe204ac4b109ba 0x227404a80a5890a))) (q (q (w 0x1ffa053c64f0a5e 0x3d8c2cf809b012a 0x1c297864f014e 0xcc04180130036) (w 0x4e01680270072 0x82a00dc44f0101 0x9e240846f124a 0x19c128807312bd)) (q (w 0x27ba016c7ab0e0a 0xce03c80e5010e 0x54401cc06f0565 0xcac01687d70066) (w 0x1184255813b0336 0x186c215887309fa 0x1204237879f121a 0x21dc2ec84850fea)))) (q (q (q (w 0x21b40f588791e4a 0x21c2016c013013a 0x12143fa802d0052 0x5cc22481eb10f2) (w 0xa6009809d10da 0x17c468f808f11bd 0x21dc5e28028805b 0x4c04e886d1e4a)) (q (w 0xf040828dca8053 0xda41b086750cbe 0x17c4029805713c6 0x21cc019c06b082e) (w 0x21dc046800710e2 0x2f8c43583bb10f2 0x274009886d0052 0x41c04a86768053))) (q (q (w 0x191c43b852f1e4a 0x21b4014887b0002 0x202009c09d0026 0x7c65c402988a2) (w 0x1a4c0548d5c80af 0xebc13682f90666 0x1b5c467406792be 0x2cc083874880df)) (q (w 0x20621b889880f3 0x227201dc03b114d 0x77a041c8990002 0x233c22480fb0332) (w 0x7f40f881730286 0x1c14425408f8026 0x17645e887ab0196 0x7c40fe82f30286)))))) (q (q (q (q (q (w 0x39c0b440958026 0x6640fb80f305c6 0x11140c281df0c86 0x2ec0a18095011e) (w 0x4c0fe81f102e6 0x23c04a8078811f 0x27604a8d43011f 0xc401280d90435)) (q (w 0xb8c0b480e1018e 0x61467081f701e6 0x77c0cc80f7013a 0x5cc05d81430892) (w 0x4c0f881ff03fa 0x66407b8aea804b 0x7c40b9844903be 0x6c00981fd0286))) (q (q (w 0x6e04a808f004a 0x25400d80291a85 0x30c0a84025811e 0x7c40ff81430366) (w 0x112405e82310026 0x23c00981fd02e6 0x6e012808d0036 0x4f40444025978a)) (q (w 0x1946048bcc8053 0x1fc64f811c8063 0x22c09c8193081e 0x19600980e70aaa) (w 0x1f9a00cc06b0031 0x6c124825300ca 0x1fe042801a80cb 0x30540c18c8d1471)))) (q (q (q (w 0x64032807f064e 0xe5400d814308aa 0x2ec45e829f0856 0x9446788a70026) (w 0x233c00488d08033 0x5a004c019004a 0x3a0c5b64017828a 0x59409e80168033)) (q (w 0x2ec1298da50fce 0x6200bc0130036 0x5940e8810d0a2e 0x60c0a9804f03da) (w 0x19a400b8a391596 0x155403d8a4b0d12 0x50c01288cf0c9a 0x2600d80090026))) (q (q (w 0x3b200bc349044d 0x94c3f381bb02ba 0x9400d80130492 0x946a180088033) (w 0x7940878018809f 0x4c24288030956 0x94c3f3804f0012 0x237a00cc0250036)) (q (w 0x1bf42b6890d028e 0xe5400c8353052e 0x242f8829f0856 0x130400980bb117a) (w 0xa2004c025009e 0xa600d80130176 0x1f9c018c2530061 0x305416081830052))))) (q (q (q (q (w 0x2419380e70956 0x6c0098143009e 0x640424009804a 0x2bd416340298036) (w 0x18dc51c817b0306 0x1a2419386690392 0x4b400c8a4b0052 0x50c02784a90c8e)) (q (w 0x2446880130036 0x6c40a24009804a 0x61c0d7801316be 0x660b4816d03ae) (w 0x77400d80bb01ce 0x2262004c0130012 0x62012c009004a 0x4c0ee801b0176))) (q (q (w 0x337c3278e028033 0x4c01281dd02b2 0xcc00d40098012 0x4c05d88bd01fa) (w 0x6e00480031186 0x38140008d4301f9 0x200a012c0090036 0x9406f80298136)) (q (w 0x4c00d8e050002 0x6cc3fd401b8012 0x10c400c8e610136 0x7740a18cdf0c9e) (w 0x2600480130036 0x1b409780ff06b9 0x4e09c80e5010e 0x13ca00cc22d1831)))) (q (q (q (w 0x1af43358b750d8e 0x7d410082f717a2 0x24344f3834f1746 0x1e7c38286e90d1a) (w 0xa4200dc32f0f56 0x1e7c48685f117f2 0x962ec87a90ebe 0x2f4a027c171022d)) (q (w 0x1d2c3a883c70e1a 0x252c6a583e70936 0x1db419780350182 0x80c1ae403586ce) (w 0x21e44388b81002a 0x11d401287d7080e 0x1fd40cd8a5f0b0a 0x374234886f08f2))) (q (q (w 0x26743d0876d0346 0x24340fa87a90e32 0x5600485d90f3e 0x279c1eb8bbd0031) (w 0x1eac3748b8f0e0a 0xd200cc5d9065e 0x22a40af8019007e 0x115402e80630ff6)) (q (w 0x5444f886d065e 0x7d43d487190f42 0x242ec879f121a 0x661b389c6802b) (w 0x84400c82130fcd 0x24459819b1702 0x307c48785728033 0x5043b6890d03ce))))))) (q (q (q (q (q (q (w 0x2efc10086850d06 0x1e3c1a9834f170a 0x36c53386f70f0e 0x233c00c84951926) (w 0x22cc461847708ea 0x21dc0048109065e 0x229c0d18dc9114e 0x51200ac009002a)) (q (w 0x66c1608151023e 0x3a40f8814301ce 0x514102809e8033 0x7c407380190582) (w 0x2400a81430346 0x7140ba8150804b 0x2d5c1cb81fa806b 0x75c0c181a11142))) (q (q (w 0x7c45e880f50196 0x24dc3d5868d113e 0x1e7c4ce87a10eda 0x945e280090bb2) (w 0x646e44025802a 0x5401288a70346 0x68c06e40158012 0x2400a8899111e)) (q (w 0x5140dc818c804b 0x7c41028175006a 0x68c23c87f90ae2 0x54447802510d6) (w 0x30c03a40158012 0x26745448406804b 0xfe00489ce806b 0x54c5c2876f1bd5)))) (q (q (q (w 0x138401e80f914ce 0x11a423b801d118e 0x7c003832f007e 0x21ba00ec015085a) (w 0x5c402f403d8032 0x3a4012817902da 0x74641403f803e 0x56200ec015007e)) (q (w 0x27c00e801508ee 0x7a464d8066803b 0x1ba447b87150ef6 0x11843e687c70f92) (w 0xd9c270846f0902 0x1762f883b7065e 0x228c084803f10da 0x1c450889f111e))) (q (q (w 0x1b5c3308009002a 0x7c2788015003a 0x240d1801d802a 0x2415a889e807f) (w 0x57c324806b06ce 0x52c292405f9152 0x22840c5832f1146 0x7400a8007007e)) (q (w 0xfc44f801500be 0x26202fc009003a 0x3d40b48683064e 0x1ac00a88a301ce) (w 0x192415a4063803a 0xd9c03188a902be 0x227c02f886d00d6 0x2401f801d002a))))) (q (q (q (q (w 0x25542a6847280bf 0x17c41838a290a4a 0x2eda032c18b065e 0x55c238848306f6) (w 0x8846308401121e 0x1fec451889f06ce 0x194004806b0316 0x1c45088a3113e)) (q (w 0xfc02f87fb002a 0xd2032c009003a 0x1a0c34484710906 0x884035806301ea) (w 0x1fec032886d06ce 0x228c44f801d00be 0x54003803f1142 0x62c29440158012))) (q (q (w 0x540d1888e807f 0x19b200ac009003a 0x3b3a00ec1f10332 0x5202fc1f1033e) (w 0x85c70640638862 0x198c6f6814e80cb 0x227c06a832f1caa 0x1e7c48687ab0dd2)) (q (w 0x2400a80630bb2 0x198c03082ac80cf 0x5406a88f1121a 0x295446f4061865e) (w 0x5a416183270306 0x26740ee81430196 0x19c07e406d921a 0x228c39d4067802a)))) (q (q (q (w 0x1d6031801501fa 0x17c420b8d7b1ab9 0x1ee00a80d501fa 0x1d427e818f110d) (w 0x1ed468f807b04da 0x18419780530dfa 0x229c00388a109c2 0x227c20b80d500ce)) (q (w 0x5403180fd0be2 0xc00a40618012 0x121401287fa80cf 0x81c0bc8167017a) (w 0x19c45381dd085a 0x5407e806110da 0x1b462e407580c6 0x3f4030886d09c2))) (q (q (w 0x229c00388a1002a 0x24031889f00ce 0x2ff473f873a80c3 0x1d405580610dfa) (w 0x227c20b88a300a6 0x228400a80fd0be2 0x18c03388a7000e 0x8c3fe40158012)) (q (w 0x6b472840538012 0x14c01b8c190036 0x1eac38286e9171e 0xcbc457801b8bba) (w 0xde0048891002a 0x2c3409e80310fbd 0x17e4227818b1356 0x193401b88b300ae)))))) (q (q (q (q (q (w 0xde00480151122 0x22b4003801b1165 0x22bc00a832f006e 0x10200dc0091122) (w 0x6941028bd10196 0x22d400d886f0286 0x37ba01bcbc50012 0xdc020c8b303ba)) (q (w 0x54448801b10de 0x22d402d8009116a 0x1204016401b8012 0xc946a584fd07ce) (w 0x1c142f888af065e 0x24343d088f70f56 0x2400d85d90f3e 0x1ba45de8996805b))) (q (q (w 0x9c2ec832f0f56 0xf9c457802d0982 0x1e7c4868d4b064a 0x6c2f880150bb2) (w 0x52c01f40278012 0x1c6f788ad003e 0x5426080271166 0x24448801b115e)) (q (w 0x1ff401e8890804f 0x2400d8027090a 0x1cc2408674805b 0xb410c806b0d86) (w 0x1c144868bfd09fa 0x22bc2ec87ab0f3e 0x2b2a01bc0090036 0x1af434e8155002e)))) (q (q (q (w 0x2f5410c8e7f00d2 0x17c44578bfd005a 0x1adc3468705006e 0x17643d088f70f56) (w 0x21bc02080090036 0x2400a8891004e 0x17b2013c003002f 0x112016c01f085a)) (q (w 0x22cc00388ad115e 0x2400d8017004e 0x614019842c806f 0x193c457803710de) (w 0x22cc00388ad002a 0x2400d8017004e 0xe40098150802f 0x4ac0d08d628027))) (q (q (w 0x54421180e11f3e 0x7c407482050352 0x7ea00dc0090286 0x24dc3d5868d06ce) (w 0x9e2eb87a10eda 0x27c2019cbc5002e 0xde25580571ca6 0xe842de83dd1191)) (q (w 0x1c0c1a585a7074a 0x11c449b876d1512 0x1a14344868b05e6 0xd9c01b80f5056a) (w 0x193402b80231006 0x44201bc4c100de 0x172416a81a90302 0x57c0ca81c31ab6))))) (q (q (q (q (w 0x1ca201cc009053e 0x2e9c1a583dd04a6 0xbcc23884830742 0x1a2c15a8a890e06) (w 0x292c03583670d12 0x24201ec8c31006 0x12ac01e803f889e 0x5c19780370072)) (q (w 0x1304019806f0c9a 0x88401a4037802a 0x1a0c34484710906 0x32c17380ef117a) (w 0x57c0c3880306ce 0x21dc00d81f101f6 0x1bc326801700ae 0x257a01ac0150982))) (q (q (w 0x55c1d088bd06f6 0x3ec4998a891116 0x11c424183310656 0xf415a86850d12) (w 0x50c073836701ea 0x130443b880300d6 0x8c01f8017002a 0x1bc32680350956)) (q (w 0xdc1ca80150982 0x2bc44c40238066 0x54260806f0046 0x117c34140238066) (w 0x130407a846f0902 0x230c4f8832f002a 0x66c2558012806b 0xcc5758015006a)))) (q (q (q (w 0x130403b40138046 0x8c00988c3002a 0x128c3e740138066 0x4f403584850ffe) (w 0xb425583bf0276 0x4c003844f0c9e 0x1a0a009c023002a 0xb652586850172)) (q (w 0x249476480990e21 0xd9c00a84c1005a 0x2882016c48108de 0x5441ed80f70232) (w 0x12455a895f034e 0xcc41958c15026a 0x11bc240802d064e 0x66c07381430956))) (q (q (w 0x17c400c80ab0276 0x2bac43b8395002a 0xefc0e383d0805b 0x12ac016844f0c9e) (w 0x8c01980150026 0x107c2164013802e 0xb6004864f030a 0x5c44a84c100b9)) (q (w 0x42400a802d10d6 0xcc44c80810046 0x4c01180a50026 0x7c40f188768027) (w 0x26045b340238012 0x23c44868663055a 0xab42828b66805b 0xd6478890d0cc6)))))))) (q (q (q (q (q (w 0xd34365835904a9 0x7a41b18aef0dd6 0xd437e87b50ed6 0x35400b84e1076e) (w 0x125c24c85f1065e 0x2e5a01ac01309b6 0x22f422b802d0e5e 0xcbc06a88c3006a)) (q (w 0x8c467802d802e 0x21dc00a80130856 0x1ba011c03303e2 0x10ac00a84c10e92) (w 0x4c019802d006b 0x4840b88e8a805b 0xde02f80250246 0x3dc00e804f1d15))) (q (q (w 0x50c02f8037004a 0x3a2c0648024803b 0x5ac087811f0246 0x21dc0a1801d028a) (w 0x8c01a8aeb005a 0x2f1400ec0130066 0x1cfc13886bc8047 0x1f343e482f90d1a)) (q (w 0x17c403288df1882 0x29745ea402d81fa 0x34c067865d06da 0x126439d4033882e) (w 0xcac43a80331be6 0x3f42f880ab0662 0x1352019c0170026 0x1f9c24584530822)))) (q (q (q (w 0x4ec0198a3f005a 0x3f42f88aeb0156 0x5400e80231186 0x76009842b002e) (w 0x193c216801f0bcd 0x5a011c015003a 0xd600980231a2a 0xd44388a5f13c5)) (q (w 0x8c00e80070026 0x1b438840358012 0x3f42708c5d1d76 0xde00b83670026) (w 0x125c34487291555 0xb407a8a3f0932 0x120401b822b0066 0x5c26080ab00d6))) (q (q (w 0x3f42f880230ba6 0x4c01a801d002a 0x193c21681848027 0x4c0048042802b) (w 0x9c00bc0091166 0x23440858898803b 0x16c009801d119e 0x1332011c01d119e)) (q (w 0x2e4c1b3846f1936 0x1a343b6899d0e32 0x1eac3d0879f0f52 0x1384080802b0bae) (w 0x9e0098023002e 0x2262015c4770045 0xec01388d105d2 0x9c57580130056))))) (q (q (q (w 0xee443b40238046 0x5e01380170046 0x7c40a183410145 0xd3c0cc8b4c8047) (w 0x50c00d82f301f6 0x6402c401b83e2 0x1c1400d88d3090a 0x176400187ab113a)) (q (w 0xe00980170002 0x6601280f70245 0x23440f881ab0105 0x6e0098003002e) (w 0xc46881f10125 0xa2013c013002e 0x9c00281710032 0xc46880230036))) (q (w 0xe009801703e2 0x2344001800f1179 0x4c00e802b114e 0x234c00f84f08007) (w 0x7c25f80130006 0x22da002c4770006 0x4c004801f097e 0x1f))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,2089081),(1,2031656),(2,794664),(3,2040039),(4,229),(5,14631420108),(6,140204712927389),(7,16710926376),(8,15101280465),(9,127),(10,136904298651688),(15,16711622696),(16,117654522871849),(18,10537312390),(23,136904298946775),(24,2751774737),(29,136354475262048),(35,69520577224711166858862737),(37,1148538312040022161),(38,140204444410039),(40,1148541614736203933),(55,138546787582048),(56,9408875429213506420764),(60,14362312824),(75,8707709976289488240677),(80,8486529149602854527017),(88,140754602877100),(111,140202833535133),(113,1148532264726044808),(131,16711860348),(133,17114833111),(138,1153061707239104669),(141,140199612096657),(143,101166680875141),(148,68723436609558),(159,119860794851473),(177,180326417145864),(196,140204712927447),(209,125350835830825),(227,140754200232119),(277,8053940326),(280,136353804419197),(362,136351858475049),(476,56631627538487),(512,3800484181234002763814),(518,138553498976310),(527,125358687567913),(536,794711),(580,1040449725517127830),(584,436896997912526856),(607,140204444155944),(622,1153045214564819101),(648,140204444491991),(719,56630687752233),(820,3481897),(837,3514649),(898,3547457),(914,1333121018059104264),(950,3416421),(1049,9408974512256620175567),(1151,1153061708313116883),(1199,32039854985043497118449708),(1323,180324605132841),(1348,3481929),(1374,18790817814),(1397,136349911851128),(1407,3984951637364395507720),(1463,1148538315932745878),(1496,1117010915222388856),(1506,991273),(1556,932341890627543180),(1584,31133566403654604560826376),(1674,55531176124457),(1733,7563957791726800871560),(1739,1117020816129425449),(1783,136904298913976),(1842,1148554259522568349),(1866,175925551816745),(1921,1603338098971279396),(1967,139646433239127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2753263 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x22ac6f783b91139 0x12fc00980071182 0x21ea007c00f003e 0x4c00f800f097e) (w 0x12fa007c003000a 0x540014017803e 0x4c00288ab001e 0x1ff2001c003002e)) (q (w 0x4fa002c009090a 0x4e408d80e31b16 0x257c74a8002801f 0x2a24381872502c6) (w 0x22b4344868b0cd2 0x1244094846b0456 0x1ac06a859f157a 0x5600480030346))) (q (q (w 0xea00bc42b0345 0xc00480130346 0xc5e288d08033 0x10c400c401b8026) (w 0x6600d8001114e 0x2ec447f84891b2d 0x2c08f857d1066 0xb5402880b109ba)) (q (w 0x6432384a9001a 0x24001801b0002 0x40c488ce801b 0x40068aea803b) (w 0x3600d8019003a 0x7400680df15d5 0x3600d80190002 0x6c0068e650031)))) (q (q (q (w 0x400680790462 0x5c00140018036 0x113c269400d8012 0x12ac01780110c9e) (w 0x4009800d1156 0x157c04b8c60801b 0x30a4007800b00aa 0xc09c811b00fa)) (q (w 0x2dbc07280248017 0x46c023800b0096 0x2e05881150272 0x1fec00580310fb9) (w 0x1bc1b3818b090a 0x68c44f88a110da 0x10ac32185d3000e 0x13425e80090006))) (q (q (w 0x144400680010216 0x22aa005c001001a 0x4c005889d1ebe 0x41c23b889e801b) (w 0x3e00480010016 0x2c007859f0041 0x54450400f8006 0x41c2e98007001e)) (q (w 0x1032007c0010016 0x41c3048451038e 0x400686430016 0x2c20f400d801e) (w 0x282007c0090006 0x240078001000e 0xc0078d150006 0x22dc06f80048023))))) (q (q (w 0x4005810710de 0x4c0048011001a 0xd540da8f02800b 0x1c4c30687050eda) (w 0x295c2008aff0e36 0x41c1be836700d6 0x1427080010016 0x1c2001c003001e)) (w 0xc4608871090a 0x2c08380070022 0x9800d0002 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h10 h12 h16 h28 h32 h33 h36 h42 h44 h46 h52 h56 h58 h59 h64 h79 h100 h106 h120 h122 h123
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753263 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3955,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1078 21),(R u36 Z2029 36),(R u121 Z3143 121)⟩,⟨⟨Z289,Z4088,Z289,Z289⟩,Z1288,(R u46 (R u42 Z2346 42) 46),Z3430⟩,⟨Z651,(R u32 Z1513 32),(R Z2593 u122 122),Z3616⟩,⟨Z932,(R u36 Z1775 36),(R u120 Z2842 120),Z3792⟩⟩,⟨⟨⟨(R Z61 u10 10),Z4001,(R Z61 u10 10),(R Z61 u10 10)⟩,(R u21 Z1130 21),(R u121 Z2102 121),Z3231⟩,⟨⟨Z403,Z4134,Z403,Z403⟩,Z1352,Z2409,Z3496⟩,⟨(R u79 Z756 79),(R Z1549 u96 96),(R Z2646 u123 123),Z3665⟩,⟨Z971,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u120 Z2899 120),Z3859⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4024,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1169 85),Z2211,Z3293⟩,⟨⟨Z455,Z4153,Z455,Z455⟩,(R Z1390 u123 123),Z2435,Z3524⟩,⟨Z830,Z1597,(R u37 (R u21 Z2720 21) 37),Z3721⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1901 101),(R u57 Z2928 57),Z3879⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4045,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u120 Z1227 120),(R u101 Z2316 101),Z3328⟩,⟨Z554,Z1470,(R u57 Z2490 57),Z3574⟩,⟨Z903,(R u42 (R u36 Z1723 36) 42),Z2796,Z3763⟩,⟨Z1041,(R u37 Z1961 37),Z3097,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3981,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1082 21),(R u120 Z2047 120),Z3158⟩,⟨⟨(R u79 Z334 79),Z4098,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R u46 Z2353 46),Z3436⟩,⟨Z671,Z1518,(R (R Z2616 u52 52) u59 59),Z3644⟩,⟨Z944,Z1808,Z2852,Z3817⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4006,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1141 21),(R (R (R u42 (R Z2141 u10 10) 42) u44 44) u58 58),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4139,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1364 u28 28) u59 59),Z2414,Z3505⟩,⟨(R u79 Z769 79),(R u32 Z1554 32),(R u120 Z2678 120),Z3689⟩,⟨Z982,(R u37 Z1876 37),(R u120 Z2904 120),Z3863⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4028,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1182,(R Z2220 u123 123),(R u120 Z3301 120)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4159,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,Z1422,Z2468,Z3546⟩,⟨(R u21 (R u1 Z849 1) 21),(R u32 Z1608 32),(R u101 (R u85 Z2746 85) 101),Z3743⟩,⟨Z1020,(R u37 Z1908 37),(R u121 Z2941 121),Z3883⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4052,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u57 Z1242 57),(R u46 (R u42 Z2330 42) 46),Z3335⟩,⟨Z558,(R u85 Z1487 85),Z2541,Z3579⟩,⟨Z908,(R u42 (R u36 Z1727 36) 42),Z2804,Z3774⟩,⟨(R u21 Z1057 21),(R u101 Z1985 101),(R (R Z3101 u122 122) u123 123),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3985,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1104 85),(R u120 Z2057 120),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z353,Z4125,Z353,Z353⟩,Z1328,Z2387,Z3445⟩,⟨(R Z719 u110 110),Z1533,Z2626,Z3652⟩,⟨Z956,(R Z1814 u100 100),(R u120 Z2888 120),Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4012,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1154,(R (R Z2191 u44 44) u59 59),Z3247⟩,⟨⟨(R u65 Z437 65),Z4143,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1369,(R u79 Z2418 79),Z3510⟩,⟨(R u79 Z773 79),(R u32 Z1562 32),(R u120 Z2686 120),Z3708⟩,⟨Z988,(R u101 Z1889 101),(R u120 Z2909 120),Z3871⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4033,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1196 32),(R (R (R Z2271 u76 76) u100 100) u106 106),Z3317⟩,⟨⟨(R u12 Z520 12),Z4166,(R u12 Z520 12),(R u12 Z520 12)⟩,(R (R Z1441 u76 76) u96 96),Z2481,Z3560⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z2776 u56 56),Z3754⟩,⟨Z1029,(R u101 Z1934 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3899⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4058,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1256,(R u46 (R u42 Z2336 42) 46),Z3339⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),Z1496,(R (R Z2562 u52 52) u58 58),Z3598⟩,⟨Z923,(R (R Z1760 u100 100) u106 106),Z2826,Z3780⟩,⟨(R u85 Z1064 85),(R u101 Z1997 101),(R u57 Z3106 57),Z3943⟩⟩⟩,⟨⟨⟨⟨Z35,Z3997,Z35,Z35⟩,(R u85 Z1109 85),(R u57 (R u42 Z2070 42) 57),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z395,Z4130,Z395,Z395⟩,(R Z1338 u122 122),Z2399,Z3488⟩,⟨(R Z723 u110 110),Z1545,(R Z2641 u123 123),Z3658⟩,⟨Z967,(R u36 Z1825 36),(R u120 Z2894 120),Z3840⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4016,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1159 85),Z2198,(R Z3262 u123 123)⟩,⟨⟨(R u65 Z446 65),Z4148,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1375,Z2425,Z3517⟩,⟨(R u79 Z805 79),(R u79 Z1591 79),Z2700,Z3715⟩,⟨Z995,(R u101 Z1894 101),(R u57 Z2924 57),Z3875⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4041,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u120 Z1218 120),(R u46 (R u37 Z2278 37) 46),Z3322⟩,⟨Z532,Z1447,(R Z2485 u110 110),Z3568⟩,⟨Z897,(R u101 (R u65 Z1698 65) 101),(R u120 Z2792 120),Z3759⟩,⟨Z1037,(R Z1957 u110 110),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3905⟩⟩,⟨⟨⟨Z285,Z4063,Z285,Z285⟩,(R u121 Z1274 121),(R u46 (R u42 Z2342 42) 46),Z3378⟩,⟨(R (R Z644 u5 5) u15 15),(R u32 Z1504 32),(R Z2588 u122 122),Z3610⟩,⟨Z927,(R u36 Z1770 36),(R u120 Z2838 120),Z3786⟩,⟨(R u85 Z1073 85),Z2011,Z3129,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3958,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u21 Z1079 21),(R Z2035 u56 56),(R u121 Z3144 121)⟩,⟨⟨Z290,Z4090,Z290,Z290⟩,Z1293,(R u46 (R u42 Z2347 42) 46),Z3432⟩,⟨(R u79 Z656 79),(R u32 Z1514 32),Z2594,Z3618⟩,⟨Z936,Z1782,Z2849,Z3810⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4002,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1131 21),(R u121 Z2106 121),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z404,Z4135,Z404,Z404⟩,Z1355,Z2411,Z3498⟩,⟨(R u79 Z759 79),(R Z1550 u96 96),(R u120 Z2674 120),Z3666⟩,⟨Z972,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u120 Z2900 120),Z3860⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4025,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1170 85),Z2214,(R u120 Z3295 120)⟩,⟨⟨Z491,Z4156,Z491,Z491⟩,(R Z1391 u123 123),(R u46 Z2437 46),Z3525⟩,⟨(R u21 (R u1 Z836 1) 21),(R u79 Z1598 79),(R u101 (R u85 Z2736 85) 101),Z3722⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 (R Z1904 u69 69) 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3880⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4047,(R u36 Z157 36),(R u36 Z157 36)⟩,(R Z1229 u96 96),(R u101 Z2320 101),Z3331⟩,⟨(R u79 Z555 79),(R u85 Z1475 85),(R Z2511 u33 33),Z3575⟩,⟨Z904,(R u36 Z1724 36),Z2797,Z3764⟩,⟨(R u21 Z1044 21),(R u37 Z1969 37),Z3098,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3982,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1083 21),(R u120 Z2051 120),(R u46 Z3168 46)⟩,⟨⟨(R u79 Z335 79),Z4100,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2382,Z3437⟩,⟨(R (R Z692 u10 10) u16 16),Z1519,(R (R Z2618 u52 52) u59 59),Z3645⟩,⟨Z945,Z1810,Z2858,Z3820⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4007,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1142 21),Z2170,(R Z3237 u59 59)⟩,⟨⟨(R u1 Z420 1),Z4140,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1365 u28 28) u59 59),(R u79 Z2415 79),Z3506⟩,⟨(R u79 Z770 79),(R u32 Z1557 32),(R u120 Z2680 120),Z3690⟩,⟨Z983,(R u37 Z1880 37),(R u120 Z2906 120),Z3864⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4029,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1187 32),(R Z2221 u123 123),Z3302⟩,⟨⟨Z512,Z4160,Z512,Z512⟩,Z1424,Z2469,Z3550⟩,⟨(R u85 (R u65 Z862 65) 85),(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2753,Z3746⟩,⟨Z1022,(R u46 (R u37 Z1910 37) 46),(R u121 Z2942 121),Z3885⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4055,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R u57 Z1245 57),(R u46 Z2332 46),Z3336⟩,⟨(R Z562 u76 76),(R u85 Z1488 85),Z2548,Z3589⟩,⟨Z920,(R u36 Z1728 36),Z2806,Z3775⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1986 101),(R (R Z3102 u122 122) u123 123),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3986,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1106 85),(R Z2059 u100 100),(R Z3206 u122 122)⟩,⟨⟨Z365,Z4126,Z365,Z365⟩,Z1331,Z2388,Z3449⟩,⟨(R Z720 u110 110),Z1536,Z2630,Z3653⟩,⟨Z957,(R Z1815 u100 100),(R u120 Z2889 120),Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4013,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1156 85),(R (R Z2193 u44 44) u59 59),(R Z3258 u123 123)⟩,⟨⟨(R u65 Z440 65),Z4145,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1370,Z2420,Z3512⟩,⟨(R u79 Z774 79),Z1566,Z2688,Z3710⟩,⟨Z989,(R u101 Z1890 101),(R u120 Z2910 120),Z3872⟩⟩,⟨⟨⟨Z139,Z4034,Z139,Z139⟩,(R u32 Z1199 32),(R (R (R Z2273 u76 76) u100 100) u106 106),Z3318⟩,⟨⟨(R u12 Z521 12),Z4167,(R u12 Z521 12),(R u12 Z521 12)⟩,(R (R Z1443 u76 76) u96 96),(R Z2482 u110 110),Z3563⟩,⟨Z883,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z2777 u56 56),Z3756⟩,⟨Z1032,(R u101 Z1937 101),Z3052,Z3900⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4059,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1265 121),(R u46 Z2339 46),Z3341⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1500,(R (R Z2563 u52 52) u58 58),Z3601⟩,⟨Z924,(R Z1761 u100 100),(R Z2829 u56 56),Z3782⟩,⟨(R u85 Z1066 85),(R u101 Z1998 101),(R u57 Z3112 57),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3998,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1111 85),(R u57 (R u42 Z2074 42) 57),Z3211⟩,⟨⟨Z400,Z4131,Z400,Z400⟩,(R Z1339 u122 122),(R Z2404 u15 15),Z3489⟩,⟨(R u79 Z751 79),Z1546,(R Z2642 u123 123),Z3660⟩,⟨Z968,(R u36 Z1831 36),(R u120 Z2896 120),Z3841⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4017,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1166 85),Z2200,(R Z3263 u123 123)⟩,⟨⟨(R u65 Z447 65),Z4149,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1378,(R u79 Z2426 79),Z3519⟩,⟨(R u79 Z807 79),Z1592,(R u37 (R u21 Z2710 21) 37),Z3716⟩,⟨Z1001,(R u101 Z1895 101),(R u57 Z2925 57),Z3876⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4042,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1220,(R u46 (R u37 Z2284 37) 46),Z3323⟩,⟨(R Z538 u15 15),(R u21 Z1449 21),Z2486,Z3569⟩,⟨Z898,(R u101 (R u65 Z1703 65) 101),(R u120 Z2793 120),Z3760⟩,⟨Z1038,Z1958,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3908⟩⟩,⟨⟨⟨Z286,Z4064,Z286,Z286⟩,(R u121 Z1277 121),(R u46 Z2343 46),Z3380⟩,⟨(R u79 Z645 79),Z1507,(R Z2589 u122 122),Z3613⟩,⟨Z928,(R u36 Z1771 36),(R u120 Z2839 120),Z3787⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u36 Z2016 36),(R u121 Z3132 121),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3959,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),(R u120 Z2045 120),(R u121 Z3150 121)⟩,⟨⟨Z293,Z4093,Z293,Z293⟩,(R (R Z1310 u28 28) u58 58),(R u46 (R u42 Z2348 42) 46),Z3433⟩,⟨(R u79 Z657 79),(R u32 Z1515 32),Z2613,Z3619⟩,⟨Z941,Z1785,Z2850,Z3813⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4003,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1133 21),(R u121 Z2109 121),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z405,Z4136,Z405,Z405⟩,Z1358,(R u79 Z2412 79),Z3500⟩,⟨(R u79 Z762 79),(R Z1552 u96 96),Z2675,Z3668⟩,⟨Z979,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u120 Z2902 120),Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4026,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1171 85),(R Z2217 u123 123),Z3296⟩,⟨⟨Z502,Z4157,Z502,Z502⟩,(R Z1392 u123 123),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3540⟩,⟨(R u21 (R u1 Z842 1) 21),(R u79 Z1599 79),(R u101 (R u85 Z2742 85) 101),Z3724⟩,⟨Z1017,Z1905,(R u121 Z2939 121),Z3881⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4048,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1235,(R u101 Z2322 101),Z3333⟩,⟨(R u79 Z556 79),(R u85 Z1481 85),(R u121 Z2516 121),Z3577⟩,⟨Z905,(R u36 Z1725 36),Z2798,Z3769⟩,⟨(R u21 Z1046 21),(R u37 Z1970 37),(R (R Z3099 u122 122) u123 123),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3983,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1085 21),Z2052,(R u46 Z3178 46)⟩,⟨⟨(R u79 Z346 79),Z4102,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1315,Z2383,Z3439⟩,⟨Z700,Z1525,(R (R Z2619 u52 52) u59 59),Z3647⟩,⟨Z946,Z1811,(R u120 Z2886 120),Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4008,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1143 21),Z2181,Z3239⟩,⟨⟨(R u1 Z421 1),Z4141,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1366 u28 28) u59 59),Z2416,Z3508⟩,⟨(R u79 Z771 79),(R u32 Z1558 32),Z2682,Z3694⟩,⟨Z984,(R u37 Z1885 37),(R u120 Z2907 120),Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4031,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1190 32),(R Z2222 u123 123),(R u120 Z3304 120)⟩,⟨⟨(R u12 Z515 12),Z4161,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1429,Z2478,Z3551⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2770,Z3749⟩,⟨Z1023,(R u46 (R u37 Z1913 37) 46),(R u121 Z2943 121),Z3886⟩⟩,⟨⟨⟨Z173,Z4056,Z173,Z173⟩,(R u57 Z1248 57),(R u46 Z2333 46),Z3337⟩,⟨(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R u85 Z1490 85),Z2551,Z3591⟩,⟨Z921,(R u42 Z1732 42),Z2823,Z3776⟩,⟨(R u85 Z1060 85),(R u101 Z1995 101),(R Z3104 u122 122),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3990,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1107 85),Z2064,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z383,Z4127,Z383,Z383⟩,(R Z1336 u122 122),Z2390,Z3456⟩,⟨(R Z721 u110 110),Z1543,Z2636,Z3654⟩,⟨Z959,(R u36 Z1819 36),(R u120 Z2891 120),Z3833⟩⟩,⟨⟨⟨Z87,Z4014,Z87,Z87⟩,(R u85 Z1157 85),(R (R Z2194 u44 44) u59 59),(R Z3259 u123 123)⟩,⟨⟨(R u65 Z441 65),Z4146,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1372,(R u79 Z2421 79),Z3514⟩,⟨(R u79 Z775 79),Z1571,(R u120 Z2691 120),Z3712⟩,⟨Z990,(R u101 Z1891 101),(R u120 Z2911 120),Z3873⟩⟩,⟨⟨⟨Z141,Z4037,Z141,Z141⟩,(R Z1205 u56 56),(R (R (R Z2275 u76 76) u100 100) u106 106),Z3319⟩,⟨(R u12 Z522 12),(R (R Z1445 u76 76) u96 96),(R Z2483 u110 110),Z3564⟩,⟨Z894,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u120 Z2790 120),Z3757⟩,⟨Z1033,(R u101 Z1938 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3901⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4060,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u121 Z1268 121),(R u46 (R u42 Z2340 42) 46),Z3373⟩,⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),(R u32 Z1501 32),(R (R Z2565 u52 52) u58 58),Z3602⟩,⟨Z925,(R (R Z1762 u100 100) u106 106),(R Z2830 u56 56),Z3783⟩,⟨(R u85 Z1068 85),(R u101 Z2000 101),(R u57 Z3117 57),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3999,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1128,(R u57 Z2076 57),Z3226⟩,⟨⟨Z401,Z4132,Z401,Z401⟩,(R Z1340 u122 122),(R Z2406 u15 15),Z3491⟩,⟨(R u79 Z754 79),(R Z1547 u96 96),(R Z2644 u123 123),Z3661⟩,⟨Z969,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u120 Z2897 120),Z3854⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4018,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1167 85),Z2201,Z3291⟩,⟨⟨(R u65 Z449 65),Z4151,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1384,(R u79 Z2427 79),Z3521⟩,⟨(R u79 Z812 79),(R u79 Z1595 79),(R u37 (R u21 Z2716 21) 37),Z3718⟩,⟨(R Z1010 u28 28),(R u101 Z1896 101),(R u57 Z2926 57),Z3877⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4043,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u120 Z1221 120),(R u37 Z2291 37),Z3325⟩,⟨(R u79 Z550 79),(R u21 Z1452 21),(R Z2487 u110 110),Z3570⟩,⟨Z899,(R u101 (R u65 Z1704 65) 101),(R u120 Z2794 120),Z3761⟩,⟨Z1039,(R u37 Z1959 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3909⟩⟩,⟨⟨⟨Z287,Z4084,Z287,Z287⟩,(R u121 Z1280 121),(R u46 Z2344 46),Z3425⟩,⟨(R u79 Z647 79),(R u32 Z1511 32),(R Z2591 u122 122),Z3614⟩,⟨Z929,(R u36 Z1773 36),(R u120 Z2840 120),Z3789⟩,⟨Z1076,(R u36 Z2022 36),(R u121 Z3137 121),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3960,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1081 21),Z2046,Z3155⟩,⟨⟨(R u79 Z331 79),Z4094,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R u46 Z2349 46),Z3434⟩,⟨(R u79 Z660 79),(R u32 Z1516 32),(R (R Z2615 u52 52) u59 59),Z3620⟩,⟨Z943,(R Z1791 u33 33),Z2851,Z3816⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4004,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1140 21),(R Z2112 u106 106),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z406,Z4138,Z406,Z406⟩,(R (R Z1363 u28 28) u59 59),Z2413,Z3501⟩,⟨(R u79 Z764 79),Z1553,Z2677,Z3670⟩,⟨Z980,(R u37 Z1875 37),(R u120 Z2903 120),Z3862⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4027,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1180,(R Z2219 u123 123),(R u120 Z3298 120)⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4158,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,(R Z1393 u123 123),Z2466,Z3545⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1601 u96 96),(R u101 (R u85 Z2745 85) 101),Z3742⟩,⟨Z1019,(R u46 (R u37 Z1907 37) 46),(R u121 Z2940 121),Z3882⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4049,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u57 Z1239 57),(R Z2325 u110 110),Z3334⟩,⟨(R u79 Z557 79),(R u85 Z1482 85),Z2537,Z3578⟩,⟨Z906,(R u42 (R u36 Z1726 36) 42),Z2799,Z3773⟩,⟨(R u21 Z1050 21),(R u37 Z1972 37),(R (R Z3100 u122 122) u123 123),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3984,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1103 85),(R u120 Z2053 120),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z349 u69 69),Z4124,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1325,Z2385,Z3441⟩,⟨Z718,Z1532,(R Z2620 u59 59),Z3649⟩,⟨Z954,(R Z1813 u100 100),(R u120 Z2887 120),Z3824⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4011,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1144 21),Z2188,Z3246⟩,⟨⟨(R u65 Z434 65),Z4142,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1367 u59 59),(R u79 Z2417 79),Z3509⟩,⟨(R u79 Z772 79),(R u32 Z1560 32),(R u120 Z2684 120),Z3707⟩,⟨Z985,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z2908 120),Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4032,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1193 32),Z2255,(R u120 Z3307 120)⟩,⟨⟨(R u12 Z516 12),Z4165,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1435,Z2479,Z3559⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2771,Z3752⟩,⟨Z1026,(R u101 Z1932 101),(R u121 Z2944 121),Z3896⟩⟩,⟨⟨⟨Z179,Z4057,Z179,Z179⟩,(R u57 Z1251 57),(R u46 (R u42 Z2335 42) 46),Z3338⟩,⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),(R u85 Z1493 85),Z2560,Z3593⟩,⟨Z922,Z1757,Z2824,Z3778⟩,⟨(R u85 Z1062 85),(R u101 Z1996 101),Z3105,Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3992,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1108 85),(R u57 (R u42 Z2067 42) 57),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z392,Z4128,Z392,Z392⟩,(R Z1337 u122 122),Z2394,Z3458⟩,⟨(R Z722 u110 110),Z1544,Z2639,Z3656⟩,⟨Z962,(R u36 Z1822 36),(R u120 Z2893 120),Z3835⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4015,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1158 85),(R (R Z2195 u44 44) u59 59),(R Z3260 u123 123)⟩,⟨⟨(R u65 Z443 65),Z4147,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1373,(R u79 Z2424 79),Z3515⟩,⟨(R u79 Z776 79),(R Z1579 u15 15),(R Z2697 u100 100),Z3713⟩,⟨Z992,(R u101 Z1892 101),(R u57 Z2923 57),Z3874⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4040,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u120 Z1215 120),Z2276,Z3321⟩,⟨Z528,(R (R Z1446 u76 76) u96 96),(R Z2484 u110 110),Z3566⟩,⟨Z896,(R u101 (R u65 Z1692 65) 101),(R u120 Z2791 120),Z3758⟩,⟨Z1036,(R u101 Z1941 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3902⟩⟩,⟨⟨⟨Z284,Z4062,Z284,Z284⟩,(R u121 Z1271 121),(R u46 (R u42 Z2341 42) 46),Z3375⟩,⟨(R (R Z640 u5 5) u15 15),(R u32 Z1503 32),(R (R Z2567 u52 52) u58 58),Z3603⟩,⟨Z926,Z1765,(R u120 Z2837 120),Z3784⟩,⟨(R u85 Z1069 85),Z2009,(R u57 Z3118 57),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4000,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1129,(R u57 Z2080 57),Z3227⟩,⟨⟨Z402,Z4133,Z402,Z402⟩,Z1341,(R Z2408 u15 15),Z3495⟩,⟨(R u79 Z755 79),(R Z1548 u96 96),(R Z2645 u123 123),Z3663⟩,⟨Z970,(R (R u36 Z1840 36) u44 44),(R u120 Z2898 120),Z3858⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4021,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1168 85),Z2205,(R u120 Z3292 120)⟩,⟨⟨(R u65 Z450 65),Z4152,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1389 u123 123),(R u79 Z2428 79),Z3522⟩,⟨Z818,(R u79 Z1596 79),(R u37 (R u21 Z2719 21) 37),Z3719⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1898 101),(R u57 Z2927 57),Z3878⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4044,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u120 Z1224 120),(R u101 Z2313 101),Z3327⟩,⟨(R u79 Z551 79),(R u21 Z1456 21),Z2488,Z3572⟩,⟨Z901,Z1712,(R u120 Z2795 120),Z3762⟩,⟨Z1040,(R u37 Z1960 37),Z3096,Z3910⟩⟩,⟨⟨⟨Z288,Z4086,Z288,Z288⟩,Z1282,(R u46 Z2345 46),Z3427⟩,⟨(R u79 Z648 79),(R u32 Z1512 32),(R Z2592 u122 122),Z3615⟩,⟨Z930,(R u36 Z1774 36),(R u120 Z2841 120),Z3791⟩,⟨(R u21 Z1077 21),(R u36 Z2024 36),(R u121 Z3138 121),Z3954⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
