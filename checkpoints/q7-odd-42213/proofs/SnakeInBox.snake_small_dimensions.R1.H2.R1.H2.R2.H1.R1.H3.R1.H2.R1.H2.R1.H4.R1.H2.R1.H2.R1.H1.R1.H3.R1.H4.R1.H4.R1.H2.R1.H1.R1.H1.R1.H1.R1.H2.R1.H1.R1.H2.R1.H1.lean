import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s1959225 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11274838056) (lf 57349) (lf 57349)) (lf 55528088969221) (lf 117111747289221) (lf 1958123)) (node (node (lf 9887797121270329483268) (lf 15301697636) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4094009381) (lf 15906513101) (lf 2056411)) (node (lf 30238650343447) (lf 29140480991253) (lf 123709622509721) (lf 3260709)) (node (lf 837756402579759250) (lf 68723570810909) (lf 123709555343520) (lf 3244399))) (node (node (node (lf 4630683653) (lf 125356405981236) (lf 4630683653) (lf 4630683653)) (lf 1368103) (lf 118210990497927) (lf 13503516619794991923246)) (node (lf 2951623176328392572936) (lf 3288719399) (lf 16040714383) (lf 1139544861982818492)) (node (lf 118208171548823) (lf 30239992635415) (lf 549490837760466970) (lf 3309875)) (node (lf 8117414157133615939732) (lf 35738356244511) (lf 9003074085041039229092) (lf 9664552976))) (node (node (node (lf 10134560903) (lf 13422362688) (lf 10134560903) (lf 10134560903)) (lf 127005875364007) (lf 114912455614661) (lf 2007219)) (node (lf 15944596496403) (lf 16040583343) (lf 14295916691) (lf 3195139)) (node (lf 18143619768341) (lf 101717107974297) (lf 123709890977949) (lf 3211591)) (node (lf 35736342749213) (lf 35738356260897) (lf 9076870068535266394278) (lf 86871887822876))) (node (node (node (lf 40134926082057) (lf 16913031292) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034123400) (lf 876635) (lf 16443547829)) (node (lf 117110136283283) (lf 97318457409680) (lf 1761367) (lf 3178773)) (node (lf 7969822190145161576596) (lf 4501284810151336230938) (lf 53332690001951) (lf 3293533)) (node (lf 88521357598865) (lf 1613893) (lf 57731139051561) (lf 100066161770526)))) (node (node (node (node (lf 1106053) (lf 125355600674856) (lf 1106053) (lf 1106053)) (lf 88255274414894044026257412) (lf 8412670172895966150788) (lf 62129722662957)) (node (node (lf 25840603766799) (lf 138553901154406) (lf 25840603766799) (lf 25840603766799)) (lf 7315365933) (lf 8707854109071898083468) (lf 8389615709)) (node (lf 47832447000599) (lf 29140413874196) (lf 119311307448473) (lf 3211559)) (node (lf 51131384569883) (lf 139100906021045) (lf 106993846205060452603936802) (lf 3252619))) (node (node (node (lf 13221568645) (lf 138550545711156) (lf 13221568645) (lf 13221568645)) (lf 56628540153895) (lf 127008023044231) (lf 1076488969238724782)) (node (lf 7674638256168252833928) (lf 3154436111) (lf 62127843418185) (lf 16779165886)) (node (lf 100615985488019) (lf 30239925518358) (lf 68725718605909) (lf 3309885)) (node (lf 52231030448159) (lf 34638576148511) (lf 9003074085041038983332) (lf 86871619387416))) (node (node (node (lf 11208417415) (lf 15301640256) (lf 11208417415) (lf 11208417415)) (lf 1035927981531652230) (lf 128107132035209) (lf 2023603)) (node (lf 29139004497941) (lf 26941189333009) (lf 8043744303020015894674) (lf 3293443)) (node (lf 17593863946248) (lf 101717040857240) (lf 123709890928845) (lf 3162443)) (node (lf 18143888220177) (lf 35738221944865) (lf 1908841) (lf 10469507100))) (node (node (node (lf 110510650499207) (lf 13422649416) (lf 110510650499207) (lf 110510650499207)) (lf 876589) (lf 1794253) (lf 2023607)) (node (lf 99516071190661) (lf 3557187603) (lf 5839044630) (lf 3227927)) (node (lf 17044376608787) (lf 1548349) (lf 1843297) (lf 3244383)) (node (lf 123705863938193) (lf 55531042086981) (lf 128108608659657) (lf 116558836432926)))) (node (node (node (node (lf 1597575) (lf 138549740404776) (lf 1597575) (lf 1597575)) (lf 99517145063557) (lf 47833655336967) (lf 139104127590573)) (node (node (lf 96216999387271) (lf 16912449648) (lf 96216999387271) (lf 96216999387271)) (lf 15906250925) (lf 6375989319) (lf 8389369917)) (node (lf 47832447049751) (lf 6936804533563976614036) (lf 977398781112287384) (lf 3326247)) (node (lf 51131384569877) (lf 139100905971869) (lf 55531981545509) (lf 3277179))) (node (node (node (lf 13221666949) (lf 123157516910646) (lf 13221666949) (lf 13221666949)) (lf 88859811120682653817520134) (lf 1646665) (lf 1007715)) (node (lf 3422740499) (lf 4058562945784431820814) (lf 123709085573265) (lf 1024097)) (node (lf 118208171532423) (lf 105015642742935) (lf 53332555767837) (lf 3326271)) (node (lf 3468267126628559306766) (lf 105015911309471) (lf 495453140528414790) (lf 10201071640))) (node (node (node (lf 1122313) (lf 917568) (lf 1122313) (lf 1122313)) (lf 26940786647049) (lf 8560262138234951729288) (lf 1859795)) (node (lf 46731190509573) (lf 26941055115281) (lf 6174711828) (lf 3178761)) (node (lf 88520954929289) (lf 4228358203) (lf 123709890863261) (lf 3293515)) (node (lf 53328528744465) (lf 292768064666468384) (lf 57731273498665) (lf 123155772080156))) (node (node (node (lf 110510650499205) (lf 14227996756) (lf 110510650499205) (lf 110510650499205)) (lf 1433773) (lf 1053962173398220994) (lf 2056315)) (node (lf 117108525670533) (lf 12282405043) (lf 972895731106496662) (lf 3244315)) (node (lf 10404369013426501148690) (lf 68723570860085) (lf 6510321697) (lf 3342687)) (node (lf 319523) (lf 97926681079912863791333380) (lf 128108541542568) (lf 10604077086)))) (node (node (node (node (lf 1409359877) (lf 109963242962996) (lf 1409359877) (lf 1409359877)) (lf 125906229502117) (lf 118211393167559) (lf 1957999)) (node (lf 96217938911367) (lf 12684992653) (lf 6375989263) (lf 1139548161054703836)) (node (lf 100615582834835) (lf 9002857884217955877012) (lf 6241869851) (lf 3260715)) (node (lf 103914654638235) (lf 1135011022429847708) (lf 468429893160960036) (lf 86871082516496))) (node (node (node (lf 4764803079) (lf 12214730806) (lf 4764803079) (lf 4764803079)) (lf 127005338443943) (lf 468418346611163204) (lf 2023669)) (node (lf 14161191059) (lf 12819226791) (lf 123709085524113) (lf 794689)) (node (lf 7895918115861830975622) (lf 9076626847213796245654) (lf 105181121531399715726917660) (lf 3260741)) (node (lf 855771900802187414) (lf 12819292335) (lf 131407277777095) (lf 126454038577176))) (node (node (node (lf 22541666164741) (lf 15033983072) (lf 22541666164741) (lf 22541666164741)) (lf 468400752277356552) (lf 745549) (lf 16980549861)) (node (lf 99516071190675) (lf 62126769446953) (lf 8117540287063797563540) (lf 3178765)) (node (lf 119307817394325) (lf 4228341787) (lf 139103053717661) (lf 3178845)) (node (lf 87046201075363972919787536) (lf 1614019) (lf 7584161893) (lf 10469900316))) (node (node (node (lf 110511187435657) (lf 15033262176) (lf 110511187435657) (lf 110511187435657)) (lf 1417261) (lf 6241755205) (lf 13946297033705294348346)) (node (lf 1237015) (lf 12282388627) (lf 1108003719927611542) (lf 3326241)) (node (lf 120407060603027) (lf 68723839311925) (lf 123709823844560) (lf 3178861)) (node (lf 29140078370853) (lf 125908377215173) (lf 909419) (lf 917539))))) (node (node (node (node (node (lf 155653) (lf 13087604776) (lf 155653) (lf 155653)) (lf 55528894341157) (lf 125907840311429) (lf 2056427)) (node (node (lf 9887797121271134789636) (lf 15301738596) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3020201997) (lf 15906480325) (lf 2056379)) (node (lf 47830836387863) (lf 33538661720085) (lf 119311441666201) (lf 3309861)) (node (lf 1286173) (lf 95507501207548606221221916) (lf 1013430876934635680) (lf 3260783))) (node (node (node (lf 4630814725) (lf 126455917625396) (lf 4630814725) (lf 4630814725)) (lf 30239724216359) (lf 127007083520135) (lf 16040911055)) (node (lf 2951695233922430500872) (lf 4228259887) (lf 1071971074416623758) (lf 16779231470)) (node (lf 100615582834823) (lf 34638307581975) (lf 1126020867820241050) (lf 3178813)) (node (lf 8117414157133615890572) (lf 35738356211759) (lf 8707908163813707907236) (lf 9664593936))) (node (node (node (lf 11208302727) (lf 14227767360) (lf 11208302727) (lf 11208302727)) (lf 127005875298439) (lf 119310502125765) (lf 2056439)) (node (lf 46730922074131) (lf 16040452239) (lf 14698602707) (lf 3227907)) (node (lf 13745439023113) (lf 101717107875993) (lf 139103053766869) (lf 3227975)) (node (lf 18144022437905) (lf 4362592317) (lf 9076843046387410583718) (lf 92369446043676))) (node (node (node (lf 79791760533807327459983364) (lf 123158724870216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560118009301034107016) (lf 12175328519692063703106) (lf 16443416757)) (node (lf 86321931657349) (lf 1466419) (lf 52232641372183) (lf 3195157)) (node (lf 7969822186296669536392) (lf 12819341499) (lf 52232909938719) (lf 3342685)) (node (lf 123705863954585) (lf 46734412161093) (lf 7584161865) (lf 10603724830)))) (node (node (node (node (lf 1204357) (lf 126455112319016) (lf 1204357) (lf 1204357)) (lf 99517413531813) (lf 1630279) (lf 110016824881924623630434348)) (node (node (lf 9961593105863934074886) (lf 917611) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3984766962290204639244) (lf 1695823) (lf 8389615677)) (node (lf 47830836371475) (lf 32988905898004) (lf 123709622395033) (lf 3227943)) (node (lf 51129505521685) (lf 139100906021021) (lf 15504023779) (lf 3162491))) (node (node (node (lf 10000375941) (lf 12214337590) (lf 10000375941) (lf 10000375941)) (lf 56627600613383) (lf 8486466157489772093634) (lf 7584210993)) (node (lf 1204243) (lf 7449468967) (lf 62127843385361) (lf 16510730430)) (node (lf 118208171532435) (lf 34088551759894) (lf 51133398294557) (lf 3326269)) (node (lf 34636696870935) (lf 34638307647519) (lf 1892455) (lf 92369177608216))) (node (node (node (lf 13355901063) (lf 15435874368) (lf 13355901063) (lf 13355901063)) (lf 1384489) (lf 8560262142083443769540) (lf 2056419)) (node (lf 46731190542357) (lf 62125695688745) (lf 1744981) (lf 3318163)) (node (lf 17593863929864) (lf 101717040758936) (lf 139103322218709) (lf 3195211)) (node (lf 35736342732825) (lf 4362575921) (lf 62129454243941) (lf 13087506460))) (node (node (node (lf 92919001325703) (lf 13422690376) (lf 92919001325703) (lf 92919001325703)) (lf 483375) (lf 1695939) (lf 16577781975)) (node (lf 117108257235077) (lf 3959873587) (lf 119311441649815) (lf 3277079)) (node (lf 32437673631771) (lf 35738222026805) (lf 53332690051153) (lf 3277151)) (node (lf 123705863905425) (lf 46734412128261) (lf 128108608659625) (lf 123155906297886)))) (node (node (node (node (lf 1597587) (lf 100067638165556) (lf 1597587) (lf 1597587)) (lf 125906229469349) (lf 56630687948871) (lf 130307497500845)) (node (lf 96217938927759) (lf 12684992677) (lf 7449731143) (lf 68726792364093)) (node (lf 47832446984199) (lf 9002857885867424759972) (lf 1794139) (lf 3162411)) (node (lf 2213753419977885646860) (lf 139100905906333) (lf 59930162274341) (lf 3309947))) (node (node (node (lf 7231862348606289805445) (lf 125356540198966) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88859811120685952352403462) (lf 44535120453701) (lf 1007667)) (node (lf 225194276496244755) (lf 11879702695) (lf 123709085556937) (lf 1024065)) (node (lf 118209782210711) (lf 7010591510958326464662) (lf 68725718556749) (lf 3350935)) (node (lf 88521357615255) (lf 12819325111) (lf 495453140528414758) (lf 116558433779736))) (node (node (node (lf 22541666164743) (lf 16912449600) (lf 22541666164743) (lf 22541666164743)) (lf 468400752277372964) (lf 8560262142083443769480) (lf 1859763)) (node (lf 46732801187861) (lf 62125695672361) (lf 5704810516) (lf 3211529)) (node (lf 101715631349911) (lf 4094124083) (lf 139103322218653) (lf 3342667)) (node (lf 53330676293657) (lf 565315) (lf 7584161895) (lf 125354795368476))) (node (node (node (lf 92919001325701) (lf 14362214486) (lf 92919001325701) (lf 92919001325701)) (lf 1532077) (lf 1679437) (lf 8389615707)) (node (lf 117110136283269) (lf 12550840499) (lf 1108004270019068054) (lf 3326235)) (node (lf 87421711769747) (lf 68723570860061) (lf 436900847076114464) (lf 3162467)) (node (lf 417827) (lf 117111747322053) (lf 128108541313192) (lf 10604118046)))) (node (node (node (node (lf 4630585349) (lf 116560312827956) (lf 4630585349) (lf 4630585349)) (lf 125906229436549) (lf 127007486189767) (lf 62129856897071)) (node (lf 927837190414786694) (lf 15906349229) (lf 14027448519) (lf 1139548161054703804)) (node (lf 118207768879251) (lf 9002857885867424645268) (lf 8255168603) (lf 3309867)) (node (lf 86322065875085) (lf 1135011022027194524) (lf 486445941139210276) (lf 92368640737296))) (node (node (node (lf 2617434119) (lf 138550679928886) (lf 2617434119) (lf 2617434119)) (lf 100616656707719) (lf 468414498119122952) (lf 2056437)) (node (lf 10403111059) (lf 11745419407) (lf 941365585509941392) (lf 1729450434148171840)) (node (lf 7896026205551489900690) (lf 9076653869361651826838) (lf 105181121517887267174711324) (lf 3293509)) (node (lf 855771900802154638) (lf 12819292319) (lf 131407277777063) (lf 10201423896))) (node (node (node (lf 22541666230281) (lf 15436636262) (lf 22541666230281) (lf 22541666230281)) (lf 6789194545579406164104) (lf 876621) (lf 16980549845)) (node (lf 117108257235091) (lf 62125695639569) (lf 9003002018649834406036) (lf 3244301)) (node (lf 119307280490633) (lf 8254906427) (lf 139103053652125) (lf 3195229)) (node (lf 88521357631641) (lf 1630403) (lf 62129454227497) (lf 138548935098396))) (node (node (node (lf 110512261177481) (lf 15033303136) (lf 110512261177481) (lf 110512261177481)) (lf 3288703013) (lf 7315497029) (lf 2072827)) (node (lf 17044108140563) (lf 12550824083) (lf 123709622509781) (lf 3178789)) (node (lf 120409073885339) (lf 35738221912093) (lf 1013430876934635680) (lf 3309933)) (node (lf 55528357437477) (lf 117111478853765) (lf 876643) (lf 98967321215016))))) (node (node (node (node (node (lf 155655) (lf 109962437656616) (lf 155655) (lf 155655)) (lf 55528894275589) (lf 125908377182341) (lf 1941613)) (node (node (lf 86321394720901) (lf 138553766936676) (lf 86321394720901) (lf 86321394720901)) (lf 7315234853) (lf 15906611405) (lf 16846119099)) (node (lf 30238247673863) (lf 32988906012708) (lf 123709622493385) (lf 3326245)) (node (lf 33537051025429) (lf 95509714830349899919622172) (lf 1859683) (lf 3285391))) (node (node (node (lf 9463472261) (lf 12080472116) (lf 9463472261) (lf 9463472261)) (lf 56628003282983) (lf 127008023109831) (lf 16040911023)) (node (lf 2951695242168969052172) (lf 7449485359) (lf 1712209) (lf 137455464202430)) (node (lf 118207768879239) (lf 34088551858214) (lf 1810525) (lf 3244349)) (node (lf 1302559) (lf 35738356211743) (lf 9003056068993060733092) (lf 138548129792016))) (node (node (node (lf 13355786375) (lf 14362001472) (lf 13355786375) (lf 13355786375)) (lf 819750800968704134) (lf 128107132035271) (lf 2023651)) (node (lf 46731190509587) (lf 1450033) (lf 14430134419) (lf 3252619)) (node (lf 17593863946260) (lf 101716973658265) (lf 121510733455517) (lf 3260743)) (node (lf 35736342749209) (lf 35738356162593) (lf 9076870068535266164902) (lf 98966515908636))) (node (node (node (lf 79791760605864921497911300) (lf 125357748158536) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 385069) (lf 1695949) (lf 2023655)) (node (lf 99516339658901) (lf 3691421747) (lf 6308945990) (lf 3227925)) (node (lf 7969822190145161576584) (lf 12685107355) (lf 52232641437727) (lf 3162463)) (node (lf 123705863954577) (lf 55531042054213) (lf 7584161833) (lf 13087522846)))) (node (node (node (node (lf 1597573) (lf 11275165736) (lf 1597573) (lf 1597573)) (lf 95119098552453) (lf 47834058006599) (lf 110016824868412175078228012)) (node (node (lf 9961593105864873598982) (lf 1925232) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11879686309) (lf 5436465223) (lf 68727731888189)) (node (lf 47832446984211) (lf 103916265447589) (lf 1008925627905638600) (lf 3260711)) (node (lf 51131384602653) (lf 103915996946589) (lf 1876069) (lf 3187075))) (node (node (node (lf 11074117765) (lf 13087719478) (lf 11074117765) (lf 11074117765)) (lf 56628540203047) (lf 8486430125394151096454) (lf 7584194609)) (node (lf 1543675923) (lf 4228243471) (lf 101553901350691461298487312) (lf 137455464202430)) (node (lf 118209782145171) (lf 105015777091751) (lf 53332555767885) (lf 3162431)) (node (lf 34636696838159) (lf 11732417495893935505438) (lf 56631493189671) (lf 98966247473176))) (node (node (node (lf 13356032135) (lf 876608) (lf 13356032135) (lf 13356032135)) (lf 26940786663461) (lf 7969930299079227113608) (lf 2056403)) (node (lf 46730922074117) (lf 35737416622097) (lf 51132995510293) (lf 3326211)) (node (lf 88520954929301) (lf 101716906541208) (lf 123709890928797) (lf 3244363)) (node (lf 35736342732817) (lf 4362575905) (lf 7047274597) (lf 109961632350236))) (node (node (node (lf 110511187370119) (lf 138551887888456) (lf 110511187370119) (lf 110511187370119)) (lf 876603) (lf 1794255) (lf 16577781943)) (node (lf 117110136316053) (lf 3691405331) (lf 118211661586583) (lf 3293463)) (node (lf 50029859676187) (lf 35738222026781) (lf 6510338141) (lf 3293535)) (node (lf 725166411895472272) (lf 55531042021381) (lf 128108608430249) (lf 125354929586206)))) (node (node (node (node (lf 106662426886276) (lf 12080119860) (lf 106662426886276) (lf 106662426886276)) (lf 125905424130181) (lf 56630687883271) (lf 1135037413930598572)) (node (lf 113810124972175) (lf 11611185293) (lf 5302181903) (lf 563017030879117372)) (node (lf 84022336846697872777953286) (lf 9002857885867424759956) (lf 6376104027) (lf 3195179)) (node (lf 3394471143134332141580) (lf 851282596235411612) (lf 486445941139456068) (lf 3342715))) (node (node (node (lf 1105927) (lf 126456051843126) (lf 1105927) (lf 1105927)) (lf 100617059377319) (lf 40136939708425) (lf 811059)) (node (lf 10134659219) (lf 12819243183) (lf 114912724066449) (lf 925793)) (node (lf 118209782145159) (lf 9076653869361651925158) (lf 51132995575837) (lf 3178821)) (node (lf 105014166282391) (lf 12819325087) (lf 468430992672604198) (lf 123155503644696))) (node (node (node (lf 40133852209159) (lf 13423370312) (lf 40133852209159) (lf 40133852209159)) (lf 468396903785332744) (lf 8560262142083443753096) (lf 1728691)) (node (lf 46732801122309) (lf 35737416605713) (lf 50583239688212) (lf 3227913)) (node (lf 88520954912905) (lf 8254890043) (lf 139103053717709) (lf 3178833)) (node (lf 87046201075363972919820312) (lf 581699) (lf 7047274569) (lf 126454307012636))) (node (node (node (lf 110511187370117) (lf 125359358771296) (lf 110511187370117) (lf 110511187370117)) (lf 1532079) (lf 5436448837) (lf 8389615675)) (node (lf 6641530511650192507012) (lf 12148170899) (lf 9076770979996205891734) (lf 3211553)) (node (lf 102815008792731) (lf 35738221977645) (lf 123709890961569) (lf 3309923)) (node (lf 811043) (lf 125907840344261) (lf 128108407095464) (lf 138549069316126)))) (node (node (node (node (lf 4630618117) (lf 117659824472116) (lf 4630618117) (lf 4630618117)) (lf 1026915284316102788) (lf 113812943986823) (lf 13503521126143666995278)) (node (lf 927837191354310790) (lf 15906218125) (lf 16040730831) (lf 1139548161054572732)) (node (lf 87421443301511) (lf 1499191) (lf 6376087579) (lf 3162419)) (node (lf 103914386186389) (lf 1564735) (lf 130307766132933) (lf 9664200720))) (node (node (node (lf 4764917767) (lf 548928) (lf 4764917767) (lf 4764917767)) (lf 127005875314855) (lf 468418346611163144) (lf 2007267)) (node (lf 14161207443) (lf 16040452263) (lf 14430150867) (lf 3162371)) (node (lf 7896026205551489900678) (lf 9076653868811560468630) (lf 123709890978005) (lf 3342661)) (node (lf 1318945) (lf 12819226783) (lf 131407143297191) (lf 10201464856))) (node (node (node (lf 40133852274697) (lf 917571) (lf 40133852274697) (lf 40133852274697)) (lf 8560081976655523119240) (lf 745551) (lf 16980549813)) (node (lf 99516339626131) (lf 97318524493969) (lf 9003002017000365523092) (lf 3244303)) (node (lf 6789122479188201341064) (lf 3959840795) (lf 53332690034775) (lf 3244381)) (node (lf 88521357631633) (lf 1728707) (lf 7047258185) (lf 92369580261406))) (node (node (node (lf 110512261243017) (lf 138553498501216) (lf 110512261243017) (lf 110512261243017)) (lf 4094042157) (lf 5167947789) (lf 16980599003)) (node (lf 30238247673875) (lf 1482805) (lf 119311441764553) (lf 3195173)) (node (lf 120407194820755) (lf 33538661785629) (lf 123709823844512) (lf 3342701)) (node (lf 29139809902597) (lf 125907571875973) (lf 1007723) (lf 100066832859176))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123156577386536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88255274378863047984037892) (lf 8412634141899923931268) (lf 68727060930661)) (node (node (lf 112710479126669) (lf 15435956326) (lf 112710479126669) (lf 112710479126669)) (lf 4094009357) (lf 15906480269) (lf 2072701)) (node (lf 47830433718279) (lf 32988906012692) (lf 123709622493337) (lf 3162407)) (node (lf 51129237069845) (lf 103916399665309) (lf 6913040483) (lf 3342703))) (node (node (node (lf 10000343173) (lf 12080513076) (lf 10000343173) (lf 10000343173)) (lf 30239321546759) (lf 118211393151111) (lf 16040714415)) (node (lf 7674566190327676371080) (lf 4228243495) (lf 62127843434569) (lf 16779231422)) (node (lf 118209782161559) (lf 34088551858198) (lf 53332555817045) (lf 3277117)) (node (lf 18144022454295) (lf 35738356146207) (lf 9003074083391570215076) (lf 85772107743256))) (node (node (node (lf 11208351879) (lf 15033172032) (lf 11208351879) (lf 11208351879)) (lf 1035923583082487942) (lf 114912455614601) (lf 2023635)) (node (lf 46732801122323) (lf 35737416622121) (lf 14698569875) (lf 3260675)) (node (lf 13745371906056) (lf 101717040857256) (lf 139103053766813) (lf 3342663)) (node (lf 35736342749201) (lf 4362592289) (lf 9076870067985174806694) (lf 100066027552796))) (node (node (node (lf 92918464454791) (lf 126457259802696) (lf 92918464454791) (lf 92918464454791)) (lf 483373) (lf 1679555) (lf 2023639)) (node (lf 117108525703317) (lf 3959857203) (lf 6308945942) (lf 3211543)) (node (lf 7969822190145161560200) (lf 9224227824150620029082) (lf 12913153249393756454942) (lf 3211615)) (node (lf 123705863938201) (lf 46734143692805) (lf 7047028777) (lf 109961766567966)))) (node (node (node (node (lf 1204359) (lf 11275206696) (lf 1204359) (lf 1204359)) (lf 125905692598437) (lf 56630687899719) (lf 139104127590605)) (node (node (lf 87420906365063) (lf 16912449643) (lf 87420906365063) (lf 87420906365063)) (lf 12685025453) (lf 6376005711) (lf 8389500989)) (node (lf 47830836371463) (lf 103915996881045) (lf 1008925627905638552) (lf 3309863)) (node (lf 51129237020685) (lf 139100905971885) (lf 59930162520133) (lf 3219847))) (node (node (node (lf 11074183301) (lf 109963377180726) (lf 11074183301) (lf 11074183301)) (lf 88859811084653856798556166) (lf 8486466157489704943750) (lf 4169459615997977296944)) (node (lf 3422724115) (lf 7449600047) (lf 123709085573321) (lf 1024113)) (node (lf 100615985488007) (lf 105015777091735) (lf 68725987057749) (lf 3211583)) (node (lf 52231030431759) (lf 11732412989545260630046) (lf 61029808136231) (lf 100065759117336))) (node (node (node (lf 7305658333200028598407) (lf 1925184) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 22542605918217) (lf 8560226109437932765320) (lf 2056371)) (node (lf 46732801155093) (lf 35737416605737) (lf 6174711876) (lf 3350935)) (node (lf 119307280507029) (lf 1531963) (lf 139103322218701) (lf 3260747)) (node (lf 35736342700049) (lf 4362477601) (lf 57731273498697) (lf 116558702215196))) (node (node (node (lf 92918464454789) (lf 117661971955796) (lf 92918464454789) (lf 92918464454789)) (lf 10994736881380318609442) (lf 1794243) (lf 16577650871)) (node (lf 99516339626117) (lf 92484965266054652776169490) (lf 1108004270019068102) (lf 3326231)) (node (lf 10404369013426501156891) (lf 33539064504349) (lf 53332690051105) (lf 3318163)) (node (lf 303139) (lf 97926090784102505085681668) (lf 128108474212521) (lf 126454441230366)))) (node (node (node (node (lf 1089541) (lf 13087703092) (lf 1089541) (lf 1089541)) (lf 99517413499013) (lf 98531217785703672605851654) (lf 1067481769849749676)) (node (lf 113811198713999) (lf 15906218149) (lf 7449862223) (lf 139104127525053)) (node (lf 87421443301523) (lf 9002839869819446395028) (lf 8255152219) (lf 3244331)) (node (lf 88521223397525) (lf 1135011022429913244) (lf 486445941139456036) (lf 3342721))) (node (node (node (lf 1543577607) (lf 12214689846) (lf 1543577607) (lf 1543577607)) (lf 96218610196615) (lf 44535120453641) (lf 8188084274)) (node (lf 10403094675) (lf 11879702671) (lf 123709085556881) (lf 925761)) (node (lf 6715326495144419672198) (lf 9076653869361651925142) (lf 68725718556701) (lf 3227973)) (node (lf 720663361889681550) (lf 105015642808479) (lf 495453140528185382) (lf 125354526933016))) (node (node (node (lf 40134925950983) (lf 15033172035) (lf 40134925950983) (lf 40134925950983)) (lf 468400752277372936) (lf 647245) (lf 9224480056518695862450)) (node (lf 83417800140907063963435012) (lf 35737416572945) (lf 9003002018649834406084) (lf 3326217)) (node (lf 101715631349909) (lf 4228341811) (lf 121510330736797) (lf 3211601)) (node (lf 87046201075363972919820304) (lf 811075) (lf 7047274537) (lf 10469859356))) (node (node (node (lf 92919001391241) (lf 126458870415456) (lf 92919001391241) (lf 92919001391241)) (lf 128655344124076) (lf 6241787981) (lf 8255135803)) (node (lf 7822230220957683957892) (lf 12550856883) (lf 1108004270018969750) (lf 3244321)) (node (lf 120407194837147) (lf 35738221977629) (lf 123709890896033) (lf 3342691)) (node (lf 1351717) (lf 112713432342661) (lf 893035) (lf 524323)))) (node (node (node (node (lf 2483200005) (lf 123157382692916) (lf 2483200005) (lf 2483200005)) (lf 1026919682631049348) (lf 127008023060679) (lf 13503521126143666798638)) (node (lf 26940249612297) (lf 1433647) (lf 16040714439) (lf 1139548160517701820)) (node (lf 100615985504407) (lf 34638307680279) (lf 8255135771) (lf 3277107)) (node (lf 8117288054694580748428) (lf 35738356244535) (lf 9003074085041039229124) (lf 123154966773776))) (node (node (node (lf 4765048839) (lf 1597504) (lf 4765048839) (lf 4765048839)) (lf 127004935774343) (lf 468418346611146760) (lf 2007251)) (node (lf 1220629) (lf 12819226767) (lf 14698586323) (lf 3187075)) (node (lf 1253401) (lf 101717107974313) (lf 139103322218715) (lf 3162439)) (node (lf 18144022470681) (lf 860289795624386718) (lf 9076870068535266394310) (lf 138548666662936))) (node (node (node (lf 40134926016521) (lf 1597552) (lf 40134926016521) (lf 40134926016521)) (lf 8560118005452542083208) (lf 876623) (lf 16443547861)) (node (lf 117108525670547) (lf 97318390276241) (lf 9003002018649834291348) (lf 3326223)) (node (lf 7969714099905612644488) (lf 8254873627) (lf 53332690001999) (lf 3277149)) (node (lf 123705863954589) (lf 1859779) (lf 7047258153) (lf 98966650126366))) (node (node (node (lf 24740957921293) (lf 126459138850916) (lf 24740957921293) (lf 24740957921293)) (lf 7315267629) (lf 7315628109) (lf 16980598971)) (node (lf 47830433718291) (lf 33538661834773) (lf 123709622509769) (lf 3227941)) (node (lf 120409073901723) (lf 68723570810925) (lf 123709823778976) (lf 3211631)) (node (lf 55528894308389) (lf 125908377247941) (lf 1941739) (lf 11274813480))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20e233cc5fd0cf1 0xcea449c8350ba6 0xc6a199c3330c92 0xcda188c3110c82) (w 0x844188431b85e2 0x18ec34f433b81de 0x33c183469f8d42 0x199c27746a185ca)) (q (w 0x225e0678144912b 0xee435282bd0679 0x1a7c1c5839304ee 0x168c31e85a89133) (w 0x16a6161809a8b47 0x1a8a44dc1090289 0x60244ec6470c9a 0x13620cbc197016e))) (q (q (w 0x136a26cc4df0c7e 0x137e32d86990c9a 0x44444fc2e5064d 0x196c33d86989143) (w 0x229633384f29147 0x13c6278864709ed 0x1e1438644f78832 0x229e0f181648e1b)) (q (w 0x16c2454c3450ffd 0x19ec34e48ab8b0e 0x22be07684da915b 0x1a72458c65d1159) (w 0x13a459c67b071e 0xeec19948b58842 0x19a41dd8336916f 0x21042f788489173)))) (q (q (q (w 0xd0c41548bb8ffe 0xd7c0b848bd8ffe 0x22e4415435f8a3e 0x22fe20f84f48a3f) (w 0x211a460c3f309ad 0x1faa461c8410a16 0x1a6a462c7e70a16 0x198c45748c78cf6)) (q (w 0x232621084f0915f 0xc92373c6e70229 0x1362156c2ad0552 0x76c0db48cb87e6) (w 0x1f3428587d0919b 0x23461728308919f 0x2052365c6cb0dd9 0x196c40d46ed9152))) (q (q (w 0x3b4438481b8cba 0x1dbc3a848a9904e 0x234e13784630e36 0xcda46ac20b0621) (w 0x8ec19948d78cd2 0x236e31a859891b3 0x23761c8865d0d39 0x204a374c7890dd1)) (q (w 0x1ff246fc7fb0686 0x237e46f83450682 0x23863e183430f8d 0x1eda377c6cf0ddd) (w 0x2372471c7bd0bb2 0x239e2ac88e58cf6 0x23a611e866d0b89 0x9da475c3910629))))) (q (q (q (q (w 0x79c42348ed8766 0x79c0ed87ea91df 0x23ce302869e91e3 0xce247ac67d0a45) (w 0x1c6c13748f78cd2 0x23e60f185808e37 0xb8247dc55311b9 0x98412f83b9051a)) (q (w 0x190434c48fd8666 0x148a44cc89911ff 0x1ef20bcc4c702f2 0x1f9400a49018d6e) (w 0xbc432e88ea8fcb 0x1e603c815e91d7 0x1a8a481c0e302cd 0x1e2436149058cf6))) (q (q (w 0x24260038717120f 0x242e1c4838f04ed 0x118c00389070e99 0x24363c4874c920f) (w 0xc92487c60f0b3d 0xe4c13b491185ca 0x1b3c36649138716 0x1b3e17b86568d9b)) (q (w 0x176e2ed81ff04a5 0x134248ac2f704ed 0x2466298891781a6 0x246e42483e51081) (w 0x133a48ec68304ed 0x1b0c003491f87ca 0xf9441046c38d8a 0xf9441746c59032)))) (q (q (q (w 0xbc418949219066 0x249611c82769247 0x9ba493c0cf11a1 0x1c5c13749099212) (w 0x24a631a83248e2f 0x9da3a6c74d08c5 0x1f241c3c38d070e 0x5dc291492b909e)) (q (w 0x176a497c681125b 0xa4c18a493185b2 0x24ce06783088527 0xcaa49ac6110b41) (w 0x1af400349378202 0x42427446bd8d7e 0x180e301891c8d7f 0xcaa48ec1050291))) (q (q (w 0x19ec3524939874a 0x24f61ce832a9277 0x24fe415823d0ffd 0x13424a0c55909b5) (w 0x12f42794943817e 0x251e15d809a928b 0xe6a4a4c07d02cd 0x165a1cbc39704e6)) (q (w 0x252e184839b8c6a 0x234a4a6c53709a1 0x9da0b6c16b02da 0x130c277494f8c4a) (w 0x254e1f284d292a3 0x1f8a4aac91b09a5 0x147e07c81030a3e 0x255e2a784b30b05)))))) (q (q (q (q (q (w 0x2512481c0751205 0x1abc3de494589f6 0xcc4024824492b3 0x103c435495b8572) (w 0x103c274495d90e6 0x258601485a492bf 0x258e31e86530625 0x10fa4b2c6650b85)) (q (w 0x194c18b49678956 0x1b3400349698c7a 0x17942ef88828d9b 0x25ae12183388bbf) (w 0x25b641c81110fe5 0x23b24b7c0930375 0x86c18b48ed8772 0xaf419a49718cc2))) (q (q (w 0x19ec1dc86a512e7 0xae419c49758cd2 0x214215cc2f10636 0x161c2d949778d5e) (w 0xa4e149831692f3 0x25ee16c82d70f45 0x16d24bec8ed0635 0x2606207897f8b0e)) (q (w 0x242a4bec66912f9 0x4ea4c1c2f112ea 0x136a09dc13d001e 0x1abc413413d8a96) (w 0x261e069894c930b 0x1cda2d0c2910b41 0x24361f88463121a 0x1acc4c4c6b71121)))) (q (q (q (w 0x179c2f2886a9317 0xbc408f88b8931b 0x1fd4088883a931f 0x1a6432585a69323) (w 0x26561da86a69327 0x1aaa4cbc60304ee 0x20d2354c6a90c86 0x2212355c7ef0222)) (q (w 0x8724ccc86d07ca 0x16a2016c02d052a 0x11c4a345a98942 0x10be1ed842e928f) (w 0x10aa300c6010c51 0xf6c216442b87b6 0x13261ee84c8885b 0x101a204c3d90811))) (q (q (w 0x13fc27b440787b2 0x185e2ff861689ef 0x263a2ffc5ff0c29 0x17dc30646158682) (w 0x182e2fb860a8c1b 0x8ca118c1f10461 0x7c4117423383e2 0x7ce0f982ee83e3)) (q (w 0x105a117c3d307e1 0x17e430f42ef87aa 0xfbe1e983ee87e3 0x187220bc5f90c41) (w 0x17ec2c4461d8bf2 0x81e0f782068b13 0x22ca0f7c1ef0411 0x13fc46442098cba))))) (q (q (q (q (w 0x188632c89348c3f 0x24e2314c5cf1301 0x19644c948b38222 0x147e084851e926b) (w 0x1a44cc67b1131 0x1b0400346c98d92 0x1e36380068d83 0x9ba363c71304dd)) (q (w 0x1c6413747138e2a 0x1c5638f81f284df 0x7ca38cc72103e5 0x1d2423141f38e3a) (w 0x1c7e3a584628e3b 0x118a390c74f08c5 0x1d4c23147498ea2 0x1d2e3bb858888c7))) (q (q (w 0x16223a7c7750b11 0x1e4433c45898ee6 0x1d4e3ca86788ea3 0x19e23b9c7930cf1) (w 0x1e3439646798f16 0x1c1e3c687068e5b 0x1d9239fc78d0e7d 0x1e3436347658f1a)) (q (w 0x7ce3c681f28d8f 0x162238ec78d0e39 0x1e3433c45898f1a 0x1b8e3c786e28cf3) (w 0x1d6a37ec78f0df9 0x1e3c360475b8f1e 0x1c4e3c787128d83 0x1b5238fc78f0e3d)))) (q (q (q (w 0x1e2437246d58f12 0x1bfe3c486fe8dcb 0x1cda385c7890e15 0x1e243a147378f12) (w 0x1c063c287008e87 0x1ce23bac7850f05 0x1e143a247398f0a 0x1e3c280068e8b)) (q (w 0x1c82137c78504dd 0x1dbc39d47218f0a 0x1d863b787608e77 0x1b223b6c76f0ed9) (w 0x1dbc3a446c98ede 0x1cc639987308e93 0x1c1236fc7330dbd 0x1ccc37947058e66))) (q (q (w 0x1c4639987108de7 0x1caa36bc7330dad 0x1ccc37c472b8e66 0x11ae23580148df3) (w 0x521eec3dd0029 0xf6c00a43d987b2 0xf7e1ef801487b7 0x52233c4670029)) (q (w 0x200c00a446f88de 0x1dbe42a80148e67 0x523bbc83f0029 0x217c00a478390c2) (w 0x1e2641680148f0b 0x523c5c85b0029 0x205c00a478d90b2 0x563e580148f1f))))))) (q (q (q (q (q (q (w 0x11c2009c01308e1 0x44238400d801a 0x11c60fa874a8023 0x16223a5c1f50e9d) (w 0x19a444c41f583ea 0x1d3e0ff894a8b13 0x1e4609181190eed 0xc123c9c1ff0b35)) (q (w 0xc9a3cac1ff11b6 0x170a3e5c3a50222 0x1a72401c23d0cda 0x20b630b88178536) (w 0x136c26c84830c9a 0x152c26fc4df0cb6 0xb8615a82e0907f 0x1a0c14983990629))) (q (q (w 0x23b446b43998c9e 0x215606984d28d07 0x241435382c1077d 0xb943e548598cf6) (w 0x217e413883910b7 0x19741788211062d 0x209c2ec882090c3 0x20cc2ec88389133)) (q (w 0x17642f1886491b7 0xe6631d83989273 0x252e2e685d9110d 0x120c416c82d0d31) (w 0x228c33d898189ae 0x24224c7c54b0cb6 0x1a9a4c9c2250456 0xa5c10e499b8cf6)))) (q (q (q (w 0x193c1898315005e 0x25e210ec69f0d3a 0x32c268499d8452 0x26861768326933f) (w 0x8cc12949a381fa 0x269e333899a934b 0x512479c52511e5 0x185a07dc0c301f6)) (q (w 0x19fc34e4485890a 0x113e2dd844e8cff 0x7763ce81dd0f91 0x23022ddc4191129) (w 0x4c3bb45558aaa 0x10fa4d4c00d0022 0xca24d5c06107ca 0x1c405449ad844e))) (q (q (w 0x4cc3f149af810a 0x232609888c89363 0xe0a303c6070b29 0x85c01943838e46) (w 0x7bc3648702842f 0x26d61e984ce9367 0xc4418c82f10695 0x1c743bc860a936f)) (q (w 0x1c743aa47798bee 0x26e613f860a8eab 0x841f786cd0e79 0xeec4cd43ef87a6) (w 0x26f62fd85969377 0x16d24dfc3e9099d 0xa844bc49c1807a 0x3340a542a5854a))))) (q (q (q (q (w 0x161c2cb49c380b2 0x271e24b85b0938b 0xc924e0c03b1381 0x161c2ca49c9873a) (w 0x11e423f859a9397 0x30c060853a939b 0x1d3439086c30ebe 0x14ee23f85948183)) (q (w 0x10f24e7c36d0325 0x17dc4de49d180c2 0x274e2c38636937b 0x22fa48ec0531239) (w 0x214a45fc4bd09fa 0x6524eac7c911ca 0x213c4d449d78102 0x276623a84ce9353))) (q (q (w 0x1ac635c86b110a5 0x276e2fb85fb0b29 0xcf24eec6b510a1 0x4c1ed49df8442) (w 0x1ab44ad84f893c3 0xb1c167871a93c7 0x108409a84f493cb 0x88412a49e78cde)) (q (w 0x165c318869493d3 0x9fe13f827b04fa 0x16d24f5c5870b31 0x161c2e8899d0926) (w 0x4c3b749ed8452 0x101a4f7c00d0022 0x19442e149f1801a 0x10844f049f389f2)))) (q (q (q (w 0x443c249e18832 0xf6a4fac88d0026 0xaf412249f781c2 0x26ba122c5c30b7e) (w 0xa422542c5858a 0x1024225402988a6 0x27e61608600935f 0x11324fdc9a7120a)) (q (w 0x12d422649fd8082 0xf7225ac07107ee 0xbd418c49ff898a 0x101e24184069403) (w 0x280e1d1822d0649 0x1be033806f0eed 0x1352502c2350669 0x132226ac3ed019a))) (q (q (w 0x1bac08a40bd817a 0x12bc2c044c9800e 0x1d40748166940f 0x282e334893a9413) (w 0x25aa506c6b31021 0xf9421d496b8cda 0x140409084f2941f 0x284600687328243)) (q (w 0x10e19c804302c5 0x203a509c12709e5 0x91a50ac8090bb2 0x285e02682bd0b7a) (w 0x139a50cc06d07b9 0x1040b34a1b8222 0x1cd41174a1d82c2 0x16a43564a1f8d7a)))))) (q (q (q (q (q (w 0x178c40745a98c9e 0x25ce16089729443 0x1cca511c4bd09e9 0x41c36640dd81ba) (w 0x289623184e701fe 0x180a513c4bd09ad 0x23b435486a712e6 0x14141fc84d68c07)) (q (w 0x259e02e89669453 0x172e2c385cb0b2d 0x15e206ec0ef01b9 0x14542684a2b895e) (w 0x135c01884da945b 0x28c60648144945f 0x28ce35482c30375 0x134a457c507115d))) (q (q (w 0xfec26c4a35819e 0x1adc42e4a3781e2 0x3e428084f290bb 0x217642e883c9473) (w 0x16fa51dc21b0631 0x106e33286230836 0x28f61a282130621 0xc1a51fc3fd0899)) (q (w 0x7fc4f54a4181a6 0x290e252857e93d7 0x23ea014c029135d 0x196c09e49af8cf6) (w 0x68c012815e827b 0xf54274402581c6 0x1e60f08078948b 0x1de0f0807702b9)))) (q (q (q (w 0x13ca523c4251129 0x13c2025c4ef0096 0x27e43534427884e 0x196c2aa49f98d46) (w 0x25022aac4bd09fa 0x25924a0c65b01ce 0x8fe211858b047e 0xc1a211c6590c2d)) (q (w 0x130426d4a4985ca 0x109e09284269497 0x1692526c0bf02bd 0x2e44524a4f8b16) (w 0x1440af40b9816a 0x294e2a9857c94a3 0x1aa252ac6810a45 0x3940b04a57893a))) (q (q (w 0x296e21684ee94b3 0x13ca513c3f9144d 0x13144524a5d8986 0x297e11e825e914b) (w 0x2986091806d02c9 0x135a021c1230085 0x228a531c54b0cb6 0x8f419c4a658a96)) (q (w 0x29a61b1869e94cf 0xc5a535c2e3060d 0xc5a536c2f10cc2 0x29be330821301b2) (w 0x142c0b2c07d02c9 0x19a41dd833c94e3 0x29d619f831494e7 0x29b619f821314d9))))) (q (q (q (q (w 0x27fa53bc0cf1135 0x19ac27884f30852 0xe7c056890893ff 0x280e1928a030652) (w 0xc4e10982f30625 0x118a2dfc6650b7d 0x22fa53cc47f0a2a 0x19b436748bf8cd6)) (q (w 0x171633285c48d9f 0x33c3e488dd1029 0xe443e44a7b8196 0x29fe2c5880294fb) (w 0x2a0606380d50d99 0x23d629f84c311e9 0x2a0e32686470d4d 0x2a1625784b30021))) (q (q (w 0x17562ea85e3110d 0x139a505c8ed1415 0xd8c13b4a878212 0x1a7434c829b1513) (w 0x223400689f49517 0x2a360df8a3093eb 0x2a3e017802704b5 0x289a548c88d1415)) (q (w 0x8c2644a278cbe 0xc1c18582e505d2 0x140427844c9899a 0x17ac53f4127824e) (w 0x23062a488c094ff 0x1bfc08989ad040d 0x26b638d87170d92 0x2a4e16184a10c01)))) (q (q (q (w 0x44c194803f09d1 0x2a5e24682ee952b 0x1fe254cc28f04b5 0x21823fbc7f70d6e) (w 0x4e23fcc33f01d2 0x1342430c23b0176 0x19943534a9b8a4a 0x2a7e30c86a8953b)) (q (w 0x2a86091806b02b9 0x121e243829d0c2d 0x14324a4c50b1291 0x5860b0815d00fa) (w 0x57a551c1e30af9 0x23b44cd4aa580fa 0x2aa61db81ba954f 0x23ca555c1e70af9))) (q (q (w 0xf5c3a548f386d2 0x11c61eb84708e97 0x23220fac3d703e9 0x13f451343d789fe) (w 0x25fe2e6897e9193 0x29e2513c65f1451 0x19841894a298bee 0x29be1a28a6e8627)) (q (w 0xe6253cc3431541 0x17344e243998cf6 0x271627f8a2a8b9b 0x27ea2f0c5e11355) (w 0x197410e49ab8cce 0x278e33389e2843b 0x29ba301c6690c05 0x17444ce42f585ea)))))))) (q (q (q (q (q (q (q (w 0x27ee29989be933b 0x1e6a4ecc47713b1 0x118a034c0dd00d2 0x20aa537c5270a5a) (w 0x23cc3c949b19362 0x2a862ee8795123e 0x121e34f84870345 0xd4405689c11211)) (q (w 0x94c18483050546 0x8a417289110652 0x9f418249098fee 0x8a4172890904a6) (w 0x242400c83089213 0x26742fc885d05ca 0x161c11485d104aa 0x1c5c30483f08ba3))) (q (q (w 0x1e063fb87810bf2 0x287a102c2050611 0x2a6c34c49098fee 0x287e2a987c89383) (w 0x1e424ddc6691375 0xd4c1924aad81d2 0x24a42d9435186a2 0x161c20785b09253)) (q (w 0x2ac60848146955f 0x1fd2559c6b71091 0x20a43df883b0c2a 0x2ade31a8308956b) (w 0x3de007800901ed 0x139407f8413120d 0x159a483c7f709ce 0x2aee38f8ab98ece)))) (q (q (q (w 0x136a079c0f313ed 0x3ce07984dd0886 0x110e33384c309f1 0x118c4fbc529099d) (w 0x1fdc3668909157b 0x4341768328957f 0x2b0e15584169583 0x1fdc35e86e101ad)) (q (w 0x5861a281608dc3 0x1034272848f0879 0x2b1e13d81ee958b 0x33406780c31365) (w 0x95c12a814704f6 0x21aa13dc7f700c2 0x24e649c88830bba 0x1ab24d9c6250b89))) (q (q (w 0x1abc43d4ac98c4a 0x299a566c87d1597 0x2b3e32086390686 0x42408681130dc1) (w 0x2b4e33384f895a3 0x1d3a531c4fb14c5 0xbc453a4ad5819e 0xafc14c8a8894eb)) (q (w 0x6e4466819f0342 0x12402684f0833f 0x10402284f08093 0x19ac20f8950808b) (w 0x40c2b184e6809b 0xafe3a382ee8533 0x51401c80cd0d9a 0x23363fb80fb0292))))) (q (q (q (q (w 0x1b0406683eb09a5 0xfc17787410e3e 0x23340d4832b1346 0x40c27385630d7e) (w 0x12c400643eb8fee 0x184434c48cd896e 0x52256bc82d1513 0x5b256cc103038a)) (q (w 0x1fdc4c9416d8fee 0x1af63fb86bc9327 0x1b02003c7f7000d 0x1fdc36646c18fee) (w 0x1b0e3fb86c28d9b 0x1c6a364c7f70d91 0x1fdc38b471b8fee 0x1b1e3fb86c68e2f))) (q (q (w 0x9ba389c7f70e25 0x1fdc469426f8fee 0x27963fb89e491a7 0xfba060c7f70181) (w 0x1fdc51243ef8fee 0x280e3fb8a02944b 0x2a02264c7f70991 0x1fdc4d64a818fee)) (q (w 0x1efc1a1883a8fef 0x2b6e364871a935b 0x162c11e85eb0b81 0x165c23d860a95bb) (w 0x27ae0ff858713d6 0x1c0a368c6bd0da1 0x118a56fc2070d92 0x18d42d94ae18d9a)))) (q (q (q (w 0x199c4824ae38652 0x2b9e4ce87b895cb 0x1314337812d09e5 0x23fe32788fe95d3) (w 0x2bae14e829b0345 0x49402480451169 0x104454084708093 0x1b0437348b5881e)) (q (w 0x71408181448dcf 0x9c413a839495db 0x2bbe19f892284eb 0x1ae434e855310f5) (w 0x2bce05686e095e3 0x2bd62af855d0e99 0xccc34182351229 0x245647686ac8667))) (q (q (w 0x214a520c3771481 0x2b8257bc6b70d5e 0x3440628af987c6 0x1044206894d099e) (w 0x299e3368a6695f7 0xfec075850909b1 0x1364013844c81d7 0x424193450987f6)) (q (w 0x19b456e4afd85ca 0x1d343a182ee95bb 0x2c06114891095ff 0x52249bc229126d) (w 0x33c0a34b038386 0x2c1e1148256960b 0xc5a15fc6cd057d 0x2c26178865d0682)))))) (q (q (q (q (q (w 0xc601880b707b5 0x28ba531c4bd14c5 0x2c2e2a5865b097a 0xcaa446c6b71119) (w 0x165a586c97f09c6 0x213a587c2810512 0x12c52d484f911a 0x296e0fe8258911b)) (q (w 0x13a2368c6d100c5 0x1c5a588c4150226 0xe7435446ff8dfe 0x8a45868a869627) (w 0x134407c8a4c962b 0x264c1294a4d89ce 0x2c660ff8304962f 0xc124a9c0cf12a5))) (q (q (w 0xf944fb4b1b85ce 0x7ec167825893ef 0x1d563aa84ac963b 0x2c7e07f80c3028d) (w 0x166610083ed0b31 0x8ae115841512fd 0x2c8607f81070d99 0x1afa591c33f0635)) (q (w 0xfc3664b258072 0x5be1ac816e964f 0x10f2594c6310b65 0xb8c4ef4b2b80be) (w 0x51a4efc30504a6 0x95a596c053020e 0xbbc01c8b2f807e 0x139401e8af29663)))) (q (q (q (w 0xd9a599c85d09ce 0x4c0b986850762 0x254399838704ee 0x213c178808f0126) (w 0x25648484ce8127 0x2c84366841509d1 0x8bc28a84ce8763 0x91a342c73d08c6)) (q (w 0xeec0dd80470576 0x148259ac1df14e6 0x14ec2674b3786ba 0x29cc3e0453b87d2) (w 0x1c5431b4b398f8e 0x262a136c5fd04da 0x1c5643d87d9135e 0x25e44bf849307e1))) (q (q (w 0x1e1c4dc85cd049a 0x2af2152c2a50efa 0x16ca4bfc73d045e 0xe4445649b987e2) (w 0x2cee28b8636957b 0x26f44bcc24f12f1 0x104c4e34b3d8bf2 0x73c03249c7920e)) (q (w 0x9b44e3874c967f 0x14e24e3c0070d86 0x14e25a0c7210ebe 0x13945908a2d0ec6) (w 0x134c23c83d309d2 0x117429c4b4389a2 0x1c525a3cb31168b 0x1d8c5a347158d6e))))) (q (q (q (q (w 0x26ec3f94b478e8e 0x1adc4c58b499072 0x159a5a6caed1697 0x14e23b2c4910eca) (w 0x2bb43b287590d66 0x1ae426984d108f2 0x1b5c0324765945a 0x26ec3ed4b4f88c6)) (q (w 0x2d4e065871496a3 0x14c5974b4d969a 0x2cbe59086cd09d2 0x3025aac5fb04d9) (w 0x10444ec89db0a2a 0x3342f083e5123e 0x1ae45a640c18922 0x118c4fb82ee969b))) (q (q (w 0x28324fbc6cd0e8e 0x2b82506c807135e 0x8a44ce8ac10bf2 0x93c4de871e96af) (w 0xafc1778ac10e82 0xf941f68b2516ae 0x134c5588a2d08f2 0x1afc248885d09a2)) (q (w 0x17325acc10909ce 0x17e43c0871703f6 0x2674361839f0746 0x27da3c0c22b162a) (w 0xf9406089d913b6 0x33424882bf0bc2 0xf1412b40c18186 0x247411380530656)))) (q (q (q (w 0x33406187810182 0x1afc248885d16b2 0x2d3a1e2c10909ce 0xf941f681cf164a) (w 0x226c5588a2d08f2 0x124442e84d109a6 0x178608484e70d7e 0x14ec3618af51419)) (q (w 0x1afc42e8587082a 0x30c066810909ce 0x20342f080cb0f86 0x20423c0cb4d078a) (w 0x118c40389fb135e 0xafc48f851514de 0x1afc248885d0d9a 0x30c066810909ce))) (q (q (w 0x20342f080cb0f86 0xf163c08b4d078a 0xfc0a483c70655 0x42435f83c5164a) (w 0x14a44ea43c5969a 0xf1426885250a56 0x18cc59b8718878f 0x1e064f48a728bc3)) (q (w 0x1f8c4db82f103ee 0x19744ecca7d1056 0x283605f84e701f2 0x14a433985e10c6d) (w 0x32c0a18a0d10a6 0x14ec36489c7078e 0xbf409f85870b32 0x40c08380ff078a))))))) (q (q (q (q (q (q (w 0x26ec3f143c789ce 0x40c1e285e19056 0x12e42bf4a0d89ce 0x90c120809b166f) (w 0x77c1dd8a730376 0x212c178852f108e 0x1f2441587e310a6 0x2534292858d1236)) (q (w 0xafc2458a0d10a6 0x134426983e507da 0x3fc07c84e5078a 0xf1c2738103020e) (w 0x96415082328137 0x29f44db4a0d84aa 0xf1409f8b4d8cba 0x28340fb80cb017e))) (q (q (w 0x3fc06686c10e12 0x41c1e3809b0286 0x21c4d44b4f89ce 0x26a25adc1a3125e) (w 0x211c5aec5410aa2 0x18fc5ad85250ae6 0x29cc1208387136e 0x212c3ce82f103ba)) (q (w 0x213c3e4882b0fc6 0x122c24684950142 0x214c4fd89f70106 0x28340fb81fb169e) (w 0x1c38486d916aa 0x5040a186c10d7a 0x26c05f80cb019a 0x3fc0838103078e)))) (q (q (q (w 0x4fc27384e501f2 0x211a04dc3c505fa 0x14944aa879d166e 0x16c2b781bd09a2) (w 0x271c07f8b1f028a 0x163417e84d1145a 0x1664115809b078a 0x20c2050c5870a76)) (q (w 0x21420eec7c7135e 0xa642f083c795ee 0x14ec05080c3138e 0xbf42c3822b0b32) (w 0x124438e40a1878a 0x28b429c8b430eb2 0x1b6626884d308f2 0x157c0a28b2114dd))) (q (q (w 0x51a4dbc4d10ade 0x271e59086cd00a6 0xbba4fbc5650bc1 0x271c3a084e9000a) (w 0x2c7e231871f1642 0x11e4516884d13ee 0xfb41f284d109a6 0x1c410b4b4f89a6)) (q (w 0x1ddc13b808501de 0xaec4a3817302ea 0x6ec0dc833d008e 0x1f8c07c83bb03be) (w 0x12442b287c909d2 0x253433688470916 0x212c4db8b1f05e2 0x21344aa882b10a6))))) (q (q (q (q (w 0x134c23c83e1145a 0xfb45a7884f09a2 0x3be2c684d307ca 0x13a410bc03f04a9) (w 0x283215dc10700a6 0x1b0427487090286 0x30c06682bb0182 0xd4c0f98382963f)) (q (w 0x164c2c886950c6e 0x7ce28a851b099e 0x18f42e3832d0d49 0xbc418883190c76) (w 0x128c04b83870cda 0x15442a089a90c46 0x70c3ce84b90afe 0x1f240fb80bf0ace))) (q (q (w 0x13a420588470196 0x213c1288149037a 0x1dac27484111082 0x1c845908b2f0d9a) (w 0x20ac42680cd08c6 0x7ec0f989fb1096 0x3bc06580c3163e 0xb143bb409785fa)) (q (w 0x251c0b982570972 0x6ec0dc82210486 0x21040ef83bb067a 0x27443f180f90286) (w 0x1244247856509d2 0x1f2442380970916 0x19b417880ef0196 0x214c358882b1096)))) (q (q (q (w 0x32c05f813f169a 0xf140778b1f03ee 0x222a04bc09b0142 0xa641d6409b8d5e) (w 0xabc23182eb0e5e 0xec429d83290d82 0x8a41158b15133a 0x139c35f84910b0e)) (q (w 0x2d6406180cd0212 0x1c4c39783ac8143 0x95c0fd83eb0546 0xaec208832b05d6) (w 0x3041138a9500a6 0x1afc2488b590142 0x25c426810909ce 0x2ca029c3c510ba))) (q (q (w 0xbb40e481c302de 0x1b5c36680651346 0xfb459284630de6 0x2ac4516847907ca) (w 0x124426884d31136 0x25e08484e70d7e 0x14e1e280530ffd 0x2860f782670e31)) (q (w 0x1c0c28b8a0d0c6e 0x1842068a250e12 0x242436086c908e2 0x41c07f81091642) (w 0x30623c84e507aa 0x17a4077c2210b85 0x6c011884104aa 0x19b42c580c107ce)))))) (q (q (q (q (q (w 0x2124272840b1096 0x726084882b109a 0x242400d80230f01 0x1f8c17881c9081e) (w 0x42407c82fd1056 0x139c081810701fe 0x134c23c84e507aa 0xf3c12c41c989a2)) (q (w 0x7ce00d80231386 0xb161ea840f1212 0x4240038b550181 0x13941ea810701fe) (w 0xcb61788a728183 0xb121c1c83b0fea 0x7cc06042c588f2 0x134426981c9058a))) (q (q (w 0x41c07f84e505fa 0x3e44ec40c189ce 0x726424866109ce 0x11d42b98b35108d) (w 0x104c55f8533099e 0x13941ea85ab081e 0x95c132823283e7 0xb165068ac703de)) (q (w 0x72417881f310a5 0x3e441587e30f92 0xb140038b5509ce 0x1b0438486c90e06) (w 0x72617e84e507aa 0x99414083af07a1 0x7ce56381ef04ce 0x22c453985530fd5)))) (q (q (q (w 0x20e41788b390722 0xebc3598382875f 0x1adc0f982550442 0x1cbc38181c90d72) (w 0x5040a186c10d92 0x30405f80cb019a 0x3e402982fd027e 0x40c08380ff0212)) (q (w 0x30627283d509ce 0x118a0e4c7111419 0x24245aa89d1091e 0x4241e98b21000e) (w 0x2cd21c1c4e301fe 0x1f8c42387c905e2 0xcb43f143af9056 0x3e41e7832d9056))) (q (q (w 0x8844e181030212 0x6c011825904aa 0x2cb426884790706 0xbf402980c1145a) (w 0x2cdc3d043c589a6 0x15bc486886910f2 0x18402c805b037a 0x13a40a381450922)) (q (w 0x14941e98479078a 0x14c26884d3145a 0x1acc19643c58182 0x14e424b85b70442) (w 0x3e40658af50d0a 0x1d6436186cd0206 0xb140038b550d7a 0x1b0438486c90e06))))) (q (q (q (q (w 0x42408380cd0186 0x133421d851505fa 0x159a196c4e30286 0x145419684570a5a) (w 0x1b043b381030182 0x41c1e280cd0186 0xb64256432d80a6 0xebc0f9825905ae)) (q (w 0x2bd4484845d13a2 0x138c08180f90706 0x2d543ab872f0d86 0x1c0c16285ab000e) (w 0x41c36087090d92 0x159a1d7c2fd0212 0x41c36087670206 0x1ae42f086b087d7))) (q (q (w 0xebc22b845907d6 0x304029832d099e 0x42406180cd0196 0xf140a181410206) (w 0x116422b85668283 0x50642e81408287 0x2cbc3668ac70575 0x7bc15d432d8e0a)) (q (w 0x9a45aa8701000e 0x124428a85668577 0xcb43b880c109d2 0x3340618141148a) (w 0x15b417e8053078a 0x198455e43af8182 0xfae42487c910a6 0xfaa251c7730c6d)))) (q (q (q (w 0xaec23185330e2a 0x30c522832d0196 0x12b629282fd019a 0x21341f5853308c5) (w 0x24dc15f45738a4a 0x2b641d2891d00c2 0x15842568573038a 0x12440658515075e)) (q (w 0x291419680c109d2 0xf1406680c30282 0xb121d7c2fd00a6 0x1b0436487090e06) (w 0x1842078411095b 0x15ce2b384590d0a 0x1dc406084e90922 0x30c0a08a45065a))) (q (q (w 0x14c17e83c5019a 0x18941c346a5909a 0x88417185c7062a 0x9ec2c586650c6e) (w 0x103c208884b08e2 0x159c22c851b0d0a 0x1984352831d0696 0x4fc424884d0f92)) (q (w 0x124420580cb017e 0xcb43b880c109d2 0x3340618141148a 0x213c17e8053078a) (w 0x124415d85728d4b 0x2914196877109d2 0x266215dc0cd0186 0xc5c34a865d0cc2))))))))) (q (q (q (q (q (q (q (q (w 0x9640fb82850502 0xb8c175871b13ca 0x1b2413d86370446 0x184207841108e2) (w 0x116428d86850862 0xc741a5856708c2 0x2fc09f86a50576 0x1dc406084e90922)) (q (w 0x30c0a08a45065a 0xbf402983c5019a 0x95213dc3af099e 0x1c0c1148b07158e) (w 0x9ea15dc6c9057e 0x9ee13d86b913ba 0x12e42bf8553078d 0x6f40e1879d0697))) (q (q (w 0xf8c42087c90292 0x7a41a54573899e 0x21042b9805b0f3a 0x1f24423846307c6) (w 0xbf4522832d109a 0x15845a98299099e 0x32c02983af04f6 0x12441e280c3019a)) (q (w 0x16e060814109d2 0x95a060c57b10f1 0x29a0a0c255158e 0x1a404781b70336) (w 0x2aa2034c79b01ba 0x5d404382770126 0xc640d081a30432 0xe1c51d87328127)))) (q (q (q (w 0x90c120817301ba 0xeec5398b350372 0x202433087c303be 0x3e457687dd00a6) (w 0x139c08487fd05e2 0x376427805b100e 0x5d600d84351211 0x52c0e981cb01b9)) (q (w 0x139407f810702ea 0x11e4400805309ce 0x37602d84d109a6 0x12dc0bb81731421) (w 0x2cd43cd81b90486 0x160402e83bb14e6 0x122c2478511087a 0x2c8448484630862))) (q (q (w 0x14c09f84e10996 0x134c23c880d1002 0x1f740ef8a2d09a2 0x41c07f80f915da) (w 0x1ff417880dd09c6 0x66e427805b0212 0x213c17886610125 0xe1c1db896e8127)) (q (w 0x1e6c25c80690126 0x6c402814b039e 0x1ff40cd801707ce 0x14c40480f90212) (w 0x77c268852509a6 0x213c02d8aed0fba 0x6c21a890c80d3 0x24e27481470922))))) (q (q (q (q (w 0x26dc2b7801b0295 0x20420cdc4d309a2 0x1a43e1894d1376 0x4243fe819b100e) (w 0x1f7406e8a2d0126 0x2034400805315da 0x16c26884d308f2 0x139c516809280a7)) (q (w 0x1a626884d308f2 0x14e02d80530ffd 0x37624886c11571 0x16c3ff8b5300a5) (w 0x14e02d87ff0d72 0xc2c1738b0f0709 0x27aa02dc81503fe 0x6de0ff830b06ea))) (q (q (w 0x24c20e9c8b90fbd 0xb9c0db83751326 0x204a0dbc1ff0616 0xb8c02d81b703a6) (w 0x145c15f85870c6e 0x1ca429c845d08c2 0xc2a02dc3d50d92 0x6de56a81ff0d26)) (q (w 0x3e41f2805b130a 0x11e408181070212 0x1df43b184d109a6 0x3fc27283d5138e) (w 0x139a10cc18309ce 0x18dc1718b4b0a3e 0x1d8c08185390a2e 0x1b243a58183138e)))) (q (q (q (w 0x41c07f8909081e 0x42423c84e507aa 0x90e27384d309a2 0x90c294809b1449) (w 0x3fc10c8909081a 0x13941ea84e7020e 0x26e26884d308f2 0x118a10cc5e110a5)) (q (w 0x90e1ea82bf167a 0x204c3ef89bb1051 0xa661bb830a84f7 0x16c10c827b03fe) (w 0x11e4081810901f2 0x1df43b1810709a2 0x3fc27283d5138e 0x16e26983e509ce))) (q (q (w 0x16c4a681b70f89 0x1f0202dc09b09a2 0x2892196c7c716a2 0xf5429581cb109a) (w 0x118a1a5c4e5081a 0xd2c3eb832d0a52 0x5d4484814b081a 0x4244e3809b00b6)) (q (w 0x139c081810701fe 0x134c23c84e507aa 0x9bc393405b89a2 0xc2c173827d070a) (w 0x26e42688151266 0x205404d818d0615 0x26e15084d1079e 0xcb640a86910615)))))) (q (q (q (q (q (w 0xb641e4830b104d 0x95412c809b065a 0x16c00d80231386 0x9ea02dc4d109a6) (w 0x33c40a809b8d66 0x40c084834d00b6 0x16e09f805309ce 0x9ea196c4610a71)) (q (w 0x147c0a2434b96b2 0xb8c36c818d06ee 0x7fc499830b0bee 0x134426983d315aa) (w 0x2054576834a875f 0xe0c049434b875e 0x24e1e98b2d104a 0x123c0e5884d08c5))) (q (q (w 0x2d0c03089d10296 0x3fc2718b211212 0x11e41e98a2d165a 0x18da1c1c4d109a6) (w 0x5d42fe85fb05d2 0xebe274814700d2 0x2cb41a580930706 0x134c23c83d3145a)) (q (w 0x1c4227434b89a2 0x285c3c782470972 0x6ec15e8047128e 0x22dc32782f90d5a) (w 0x122c0e986690776 0x209407c8b2108c6 0x1d9427440478fbe 0x2bb43ef81df008e)))) (q (q (q (w 0x207c36287c51026 0x16340db8b59102a 0x11e41e983e1145a 0xd2c4a684d109a6) (w 0x4fc029805b069a 0x6f40608462808f 0x14440a584a5091e 0x2424218806113a2)) (q (w 0x138407f84e31642 0xebc1e98b2d027e 0x28b459684cb0126 0x134c23c83d30a4a) (w 0x16c029804709a2 0x16e35b8826808f 0x14c0678815019e 0xf3c40a4047808e))) (q (q (w 0x134c01182591386 0x11c02c8053019a 0x4fc1a6851e80e3 0x24cc18582e30792) (w 0x51c011825900e2 0x33402c89c309a6 0x209a023c053008e 0x1ae41c240598d6a)) (q (w 0xc2c39482e7161e 0x7fc364858f1266 0x41c07f83ed15aa 0x246427283d509ce) (w 0x33c268852f09a6 0x5d42b8814a80e3 0x1344269852d00e2 0x41c1ea8059019e))))) (q (q (q (q (w 0x1c627384e501fe 0x24e023805300b1 0x3e4171834d1171 0x29dc0a28637106e) (w 0x15bc2fe85fb0fe2 0x217406784d10336 0x11c03885610126 0xc2a023c13f00a6)) (q (w 0xc1a038c3750406 0x22e440882e306f2 0x1ffc1a680939376 0x1ff407c87fb019e) (w 0x139c08187dd0212 0x306023813f00a6 0x51c0a28039167d 0x3fe36b8b2109d2))) (q (q (w 0x124427480f90125 0xf943fe80ff08c6 0x203440083ed012e 0x28b426884d308f2) (w 0x2bb43ee834d0182 0x1fec067813f0ffe 0x1ff2060c04700a6 0x1a407c81090126)) (q (w 0xd3457687dd0182 0x33c40688010ffe 0x4fc02980470ff6 0xb4500877680a7) (w 0x940af81a300da 0x79c072865d14fa 0x21043e488531186 0x29843bb4025908e)))) (q (q (q (w 0x1f8c1a081e31412 0x2ac086810b1056 0x1e9c4d787be805b 0x92036c7ad0f6a) (w 0x163429280f90e2a 0x142c555402580da 0x207c049c6c50f8a 0x14ac294806d004a)) (q (w 0x163429284e700a6 0x26ec3d4402587ca 0x43408580c18f5e 0x1ebc50d87a881ff) (w 0x189449d8a0b077a 0x118c20987b90cca 0x22b448580ff0d9a 0xf442e865d0412))) (q (q (w 0x1efa083c84f09ca 0x1eb43d881070d66 0x11e429284e700a6 0x1344269802507da) (w 0x20bc4dd87e6836f 0x20c430a87ea83a7 0xaf65a585e0848f 0x1b34086810b156a)) (q (w 0x134423c885d08c6 0xd2e26983ed007a 0x20ac1a0820912f9 0x25f21c1c84f10a6) (w 0x20e41d7c84f0682 0x29621dbc6b70412 0xebc3e343c58682 0x3e433d820911f6))))))) (q (q (q (q (q (q (w 0x27941e843af8a4a 0x7040d8816b0312 0x1af41ce87590a72 0xd04085831b0d92) (w 0x222441d8ab50cca 0x14c42e8383076e 0xf423c852501f2 0x941f684e709ca)) (q (w 0x230c55187e2876f 0x20b424088f8889f 0x19ec34c850b12da 0x197422786b710d6) (w 0x2a8a288c3e50b1a 0x14444cc89910a16 0x14941db831d1436 0xd2c20984950b1a))) (q (q (w 0x13442698025036e 0xd2e272805309ce 0x211c1dbc6b710f5 0x20521a5c34b0a5b) (w 0xd2e1a5856f80b6 0x1f2441581e70789 0xf9407c86b31186 0x15c63438af6878b)) (q (w 0x15ec0bb84b313e9 0x78c072850b033e 0x15c44b687d910d6 0x43436684630916) (w 0x3e442e83c5063a 0x139401e84790a4a 0x213c1f283ed09ce 0x942c685250126)))) (q (q (q (w 0x6dc1a5894d1596 0x15f2012c4d309a2 0x2d5c15f40938a16 0x18dc058800704da) (w 0x17f422f84610bf6 0x21741f683e5004a 0xf426884d308f2 0xb12012c4e709ca)) (q (w 0x1c743a686fb0e16 0x8c16c825882ef 0x14ac0ba81070f7a 0x21743df806d01fe) (w 0x139401e84790a4a 0xb1207fc7ad09ce 0x1c1438886cd021a 0x1acc07f41b788c6))) (q (q (w 0x3fe3d884d109a6 0x242442088c30059 0x3941a088ea805b 0x18dc190814084db) (w 0x1b2423887030697 0x9b4415810d0d9a 0x205428b852b0f92 0x103421a840f036e)) (q (w 0x11e440a8853005a 0x1c44162402d807a 0x6de0fa84710df6 0x229a016c02d108d) (w 0x1443e387c10682 0x16b445681410722 0x243428b852b0c6e 0x1cf438285250826))))) (q (q (q (q (w 0x142c32e8479045e 0x9ac4d243c583a6 0xb5c0e6867903e6 0x11740318637075e) (w 0xf1417782c50e96 0x9ec39d80b101f2 0x2424086810b156a 0x1c1c396885d007a)) (q (w 0x1b5c38287350e7e 0x91c23c822f0e7a 0x2424086810b04f6 0x7ce01e847910ba) (w 0x6dc31b851702ed 0xd2a0bbc4ad0162 0x118c23887030a2e 0x5dc08686cd0d92))) (q (q (w 0x7cc2068435081e 0xf423c885d005a 0x113c0888382805b 0x5de07c8815108e) (w 0x20e40dbc34111ed 0x7ce28b863705c6 0x7040b683a10361 0x1b7c29c81150116)) (q (w 0x118c46987590dd2 0x22e42e871d0e9a 0x9542d681c908e1 0xe840b581b08393) (w 0x1b2c29c81150382 0x1c24387875b0e26 0x22c24a8413141a 0xf407c81c903e6)))) (q (q (q (w 0xb5c12a82210542 0x22e12c82d9059e 0x25b428584b911f1 0x21ec16c886b12f6) (w 0xb64413808b063a 0x6c011825902ee 0x139c016800307ce 0xb627284790a4a)) (q (w 0x8a4484802304a9 0x2b82045c175081e 0x1e20bbc3e7081a 0x1acc1e340798a16) (w 0x134c01681f38d0e 0x14c01280ff09a2 0x17a42c58964804b 0x3fe35b888a805b))) (q (q (w 0x96012827b909a 0x214c3e4826d1055 0x104c11288d284db 0xebe1aa86368697) (w 0x14bc29286b913a9 0x45202cc0590a62 0x29bc48686ef0006 0xf16293847910ba)) (q (w 0x220c435802d110d 0x134402c8024805b 0x16613687b0804b 0x344295853515c1) (w 0x6400f825884db 0x1efc1a0883a895b 0x6400f89e88a4f 0x14dc1788b33036e)))))) (q (q (q (q (q (w 0x3e429283831056 0x29f2298c7b109ce 0x113c456840d04da 0x211c42685250cba) (w 0x129421f88c28ae3 0x15ce423857f0afa 0x214c29b8b330032 0x286c3f181e30ae2)) (q (w 0x217442387b10a62 0xf405684cd0a4a 0x6da298c4e709ca 0x1b40ee857185e2) (w 0x15c441d458f8d0e 0x10fa2fbc6b30ae3 0x1ef230ac40d0eaa 0xb64110858f0bee))) (q (q (w 0x6400f84ad04aa 0x163e27380f91666 0x279412b80a500c5 0x6c41d383a10466) (w 0x123424a840d0826 0x1b4c3848b5504da 0x1b9c36086c9000e 0x3440c5818f030e)) (q (w 0xf4056885d0b1e 0x1f62031c4e709ca 0x17ec31b418791ca 0x1e4435458f8bfa) (w 0x21ec07c87a312da 0x14cc294858f0c2a 0xc840c387bd1122 0x12b412a82d705b2)))) (q (q (q (w 0x21745998019003e 0x139c2668525017e 0x12b6031831d09ca 0x1e62083c7bb020d) (w 0x25ba2fbc1e303d6 0x1e8c4b6890b077a 0x3e416b82d90bee 0x213c292865d115a)) (q (w 0x7ec20984708bf7 0x94c31b826d0e2e 0xc7c19187730b1e 0x62c1e8839f0746) (w 0x1b3429b852b0322 0x2b406886c90d86 0x17ec1db4191807a 0x286c18e8525020e))) (q (q (w 0x64406885350a56 0x224442e84e709ca 0x12b429b819105b2 0x14c42e853100c6) (w 0x18e27284e7004a 0x2932083c50b10d9 0x133c02884351186 0xf8c23144ad89ca)) (q (w 0xb2616487168bf7 0x17f60fc83750615 0x18560fc827d0615 0x166c3ca82890709) (w 0x1a96144860a8cf3 0x1b2e0ff874f0616 0x133c3c988f30f29 0x10d42078a0c8da7))))) (q (q (q (q (w 0x1b7e05286d08daf 0x217413e828704b2 0x1ba62958384850f 0x283202cc0591029) (w 0x95438b834b0e16 0x1f6448988ac8697 0x213c377c8830cb2 0x95c155862e8e03)) (q (w 0x1c044c542ab8596 0x1c6c14f82ab0d76 0x14a431b860d05ce 0x10cc3a585170a56) (w 0x5d4484840f02ee 0x11e429281ff03f2 0x1b343cb877d0d92 0x6340c481b08e23))) (q (q (w 0x1c6c1c282a9054e 0x2c3c35b862d0bb6 0x1a44484874f0d96 0xc2c36b863505ce) (w 0x1c9438487110612 0x1b0c36086c90efa 0x11e442e86e70d9a 0x139401e84d109a6)) (q (w 0x26ec3f6418d89ce 0x196445645db9066 0x214a388c5db0d97 0x1a4438887139316) (w 0xc2418381ff06d2 0x1c4629282e90216 0x1b1c1a587230dd1 0x1a4430a82a10796)))) (q (q (q (w 0xc2c12a825905ce 0x6340fe801b0612 0x1c4401e847910ba 0x139c26884d309ca) (w 0x1034117418d84f6 0x1d643af871d0e72 0x1d2a1a5c4790a72 0x1856206840f0e92)) (q (w 0x243439a841303e9 0x1a3431b8615045e 0x128a0fac4790696 0x1ba620686150e92) (w 0x636029818d0049 0xe9c36881c707a1 0x1b0c4f2871704ae 0xd82388c85d0d92))) (q (q (w 0x1d2c2d687110742 0x145c28c8637116a 0x35442e80c70d92 0xc0c18081f903fe) (w 0x2a444a788868a33 0x220c32c8ad71072 0xd3c4c5884f0d6e 0x22d431b86710ea6)) (q (w 0x1c421a7c6b3081e 0x160a388c85d1326 0x1ef443d84b90a16 0x71c391c7a310d6) (w 0x16cc12683d1037a 0x21ec0f587228e4f 0xf4416b897b0f7a 0x1c9c3188361034e)))))))) (q (q (q (q (q (q (q (w 0x9ac1d083f1034f 0x11cc1a782bf0e22 0xc0c28c853908ae 0x34c0ff81f90602) (w 0x1d8c06380d50dce 0x217401e8a810f0e 0xd3e35b86b30a4a 0x262c42786b70ddd)) (q (w 0x27941298233053e 0x145c3a9436185ce 0xd84182863706d6 0x2a04069840f116a) (w 0x35436087090d92 0xd863598525018e 0x1adc41c866913bd 0x1b440e383d1073a))) (q (q (w 0xb9c17f89e504b2 0x2d1a28cc85d0d92 0x94c4c982bf08ae 0xc141e5837506d6) (w 0x35406983610a32 0x1acc42e8a81018e 0x166c352879486c3 0x3e41a78361139a)) (q (w 0x1df406380d50dce 0x133442e803d1502 0xcb21a7c6b70d66 0x34c359834f08b6) (w 0x217401e8a810ec6 0x105c128862e865b 0x11fc23b826b087e 0x145c35d85390ea6)))) (q (q (q (w 0x103c45a86370d12 0x1e1c3b180d3081a 0x94618084cd0f2e 0x25fc31b84130e95) (w 0xcf21a7c5330d12 0x19a4353433d8cd2 0x18ba1b0c67b1056 0x282a28cc24d0b5e)) (q (w 0x213c47645af909e 0x20ac14d83610d13 0x196433d869d0d32 0xd3c35d8ab315ee) (w 0x31c364830104a2 0x2174540879701aa 0xb2c38b43618a4a 0x11fc30646a585a6))) (q (q (w 0x8cc56182650c5e 0x1bbe35d86a504a6 0x1c9e29985290e99 0xb9c394c3af0609) (w 0x283421b87270dde 0x1b0c206840f116a 0x2a043cb87870efa 0x31c06a86c10e12)) (q (w 0x1bbe344833c886f 0x1a64110882b0536 0x196433d82530d3a 0x1aec5598af70d4a) (w 0x94c110802c8e5b 0xb2616882c88e5f 0x104c50686d10e5e 0x1cb429986af12fe))))) (q (q (q (q (w 0x1b0c20582e305ce 0x1b043848a810f2e 0x10dc29280c701aa 0x2bda168c85d06c2) (w 0xda435d8ab30d96 0x10dc1688305069e 0x35406386c906c2 0x149442e8a810f2e)) (q (w 0xd3e57b86ba85a3 0x181434983690d3e 0xb440ff859b0f2a 0x1494266832d109a) (w 0xf4540879701f2 0x154c3e942d190ba 0x244c578432d90ea 0x1c0419686590fb2))) (q (q (w 0xa7c4c5884f0d6e 0x18dc33886770e2e 0x103445a83e30e9a 0xd8618081f901a6) (w 0x1f320d3c3a1034d 0x1f6221bc8630aa6 0x69c2cdc87b0aa6 0x1c4413583f11316)) (q (w 0xd844848457057e 0x34c0fc83010606 0x35406386c30dce 0x217401e8a810f0e) (w 0x69e35b82d1099e 0xbfc4f2828b0e21 0xa2e42e86c905ce 0xf2c1ba836b162d)))) (q (q (q (w 0x11f415f828b060a 0x1b5c484845708f6 0x1b0438486e7034e 0x217406380d5007a) (w 0x1adc44582d1099e 0x90c0d58520834f 0x8cc0e3841307a2 0x96412982650da2)) (q (w 0xbfc2cb89e50c16 0x1b9c319863505ce 0x1b04384877d0d92 0x7fc4de885d007a) (w 0x2a5c15480a4838f 0x27ac04187170da2 0xdd41b5825904a6 0x71c18283cb079a))) (q (q (w 0x7fc1f283e9137a 0x34c35986b7034e 0x1b6c540877d0e8e 0x354063803d0d86) (w 0x139416884cf10ba 0xaac38b41a789ce 0x19cc33b86bb0c1a 0x22d41f1874d0c6e)) (q (w 0x7e420684350866 0x16bc41541c78602 0x211a121c67b15ae 0x1964121828b943e) (w 0x19a4344899a8487 0x18441b0c82b0603 0x18642d985850b4e 0x2bdc28c86590486)))))) (q (q (q (q (q (w 0x11ec15f88511566 0x242422b847308ea 0x31c36181f7038e 0x2a043cb877d01aa) (w 0x133c1f0885d007a 0x213427384e505a2 0x1ca228cc0d3034e 0x1a9436882e70392)) (q (w 0x90c30c862f05b6 0x11ec424885115ee 0x1b5c484847308ea 0x1b0438486c30a32) (w 0x217406380d5007a 0x139c27282d1099e 0x72606981a7109a 0x19a419c84ad0699))) (q (q (w 0x1ec447787c88487 0x14c18282e30486 0x96427380f905fa 0x1ec2121c2530442) (w 0x14660de84ad895a 0x20c38b82a9014a 0x173454b837f0db6 0x20ac121868f06e2)) (q (w 0x1b0c12c82530da2 0x21343a380d5018e 0xf941f481ff01a6 0x1aec16884cf0392) (w 0xf45408797034e 0x14c42e84e709ca 0x1b4412a4083831a 0x1b0c38b82c90542)))) (q (q (q (w 0xdc458d42a190ba 0x1aec041827f0542 0x2a043cb80c701aa 0x69c426885d007a) (w 0x133c0e483e503fe 0x63427384e505a2 0x274c119408380a6 0x8ca13fc26b06aa)) (q (w 0xe1413282890b96 0x20ac12182ff04fe 0x1b0c39280d304a6 0x139401e86c10e12) (w 0x7fc42e80c701aa 0x2832119c18d09ce 0xb6c2e582438da2 0x20c35782330c5a))) (q (q (w 0x69c0e481ff07ca 0x1b0438482d1099e 0x31c27384e5007a 0x634029885d01aa) (w 0x18e03188268107 0x69e1e881ab0329 0x7bc563837b0506 0xdb44c941ab8382)) (q (w 0x2940d683d106f6 0x217412c82530da2 0x5ac0ca41ad8382 0xafc0d683cb13ca) (w 0x242422b847508fa 0x1c0c5aa81ab0dae 0x1b2400381c10e12 0x8457986e70d82))))) (q (q (q (q (w 0x14c42e8063099e 0x63405686b70106 0x6ae27384e5007a 0x6b61d083a70e2d) (w 0x22415486d104ad 0xdb40c287170362 0x1b0c0d681c107a2 0x5ac4eb408990ba)) (q (w 0x2241e589e505ae 0x18c267891f07d2 0x1c0e086db16aa 0x2bcc37386c30d92) (w 0x14c42e801f03f6 0x63405686b70106 0x6ac27384e5007a 0x1adc041806282d7))) (q (q (w 0xdec03f81a68363 0x217412c80890da2 0x90a03fc1c1015a 0x1c2403f82d7054a) (w 0x2bcc37386cd0d82 0x133c48f802107d2 0x6ac0b589bd0362 0x139c05684e5007a)) (q (w 0x14c42e86b30d6e 0x205203fc083031a 0xdcc34a40898a62 0x260c18a416b8cea) (w 0x19741a082f1034f 0x6ae40a882b0f62 0x63405f807f0106 0xd3a0d8c84f00a6)))) (q (q (q (w 0x1b343cb81b112ee 0xf404484cf0042 0x217427380ad09ca 0x1fc041818d00a6) (w 0x20e22b8b4480ff 0x94a0c6c6df04ad 0x6c642e89930542 0x18da0c6c85d0319)) (q (w 0x1d2c59d41c98cee 0x134c0ff847902ee 0xb942c788d109a2 0x93c21f4233881e) (w 0xe7c23b82439222 0x18dc28b87530a72 0x1d8c17281ff116a 0x88c38b427f899a))) (q (q (w 0xdd41b5828984a6 0xa9617283050796 0xe8c11182ad0561 0x5dc33b87f713ca) (w 0x22d4267863707c6 0x103c30e823304fe 0x1e1c364858f081a 0x7fc1728a410d9a)) (q (w 0x11e4484427f83f2 0x280a154c4d109a6 0x20c04a42ad8452 0xb4615f809588ae) (w 0x7e413f82a9055a 0x1adc52082a503fe 0x1b0c172858f0d66 0x94213fc6cd0ec6))))))) (q (q (q (q (q (w 0xd543a9425183fe 0x3ba17fc517054b 0x17d444483510cca 0x22d42c68aa10cf2) (w 0xc1417f86370b0a 0x2174266872704a2 0x1c94172858f0816 0x34c207840d0862)) (q (w 0x9f41aa871681df 0x96418286370446 0x10d40e3874b04aa 0x8cc07784cf123e) (w 0x1b0c172858f081e 0x1b343cb877d0d92 0xaa2077c85d04fe 0x1ec20e3c8d103fe))) (q (q (w 0x1494128c847089e 0x14c42e80ef04fe 0x214c2a98250869f 0x169a1b9c8470f92) (w 0x1fda1d0c6590d2e 0x18c433a85b3055e 0x8a458083730d2a 0x242422b847b057e)) (q (w 0x7e4181834f099e 0xb942c7811103fe 0x3bc0e380d304fe 0x14c42e810d0226) (w 0xd4435282528607 0xd3c11482d0869f 0x1e5c3b186c30d76 0x6c43a542d18d9a)))) (q (q (q (w 0x1a2c1b8837f0c6e 0x1b24172858f05a2 0xa8414442d190ba 0x1254143837306e2) (w 0xb442e882bf152e 0x34c0ea8303060a 0x1bdc13f80ef038e 0x217436686c30e8e)) (q (w 0x44c088810d00a6 0x2342077c2e50b1e 0xa220e3c0d503fa 0xc141ba836b13ca) (w 0x93c48841d585ca 0x11dc1ad824284ff 0x133428b85390ea6 0x95a121c0d30ec6))) (q (q (w 0x1fdc11189110546 0x10d41f184630cee 0xb940fc8243099e 0x10d412c4243881a) (w 0xbfc1c284cf04fa 0xb94121830506aa 0x17ec267424381a6 0x18dc12187270ce6)) (q (w 0x1c94172858f116a 0x1d8c04a4243881a 0x71c07740958d9a 0x183c25889f481df) (w 0x15fc44889350f46 0x2412143c87b1106 0x19944fa89970c4e 0x22444b688870a9e))))) (q (q (w 0x162c1d04289909e 0xa1c144887a8543 0x1aec28983d1037a 0x95c31784630646) (w 0x10d421983e30146 0x105c13684cf07c2 0xa041428283011a 0x2b1c13c826504d2)) (w 0x44418e81f703de 0x1b7436687970f0e 0x1b2420687030d86 0x9e62078113021a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(18,415979288739577498482359214100),(20,574473094970082798742581878982),(22,7305658312306623021128),(24,896324638145159302),(33,609131788111892360949530787975),(34,118761685328007),(35,6198574430962116272153),(36,7969961824273598365831),(37,1108004270019068039),(38,1040451924943102153),(41,756661917842055193),(44,4575080790346424352792),(45,12080128052),(49,27916059798879388177504047094443704361),(52,262473514684107295087332081684),(54,5608368697541545656344),(55,761188611106349120),(56,454899300049461268),(59,55616823417926319323906193),(60,68009493660596985775947921),(63,415979288813396001076315340841),(65,12839492374438441771036),(68,141573417281836605679075594328193177419797),(69,1159778963275878535142117317764359790344159238),(73,1013430875927609497),(74,168796671290054584962425544008589664894980),(75,2150185508172285532132468093820948),(77,810683670678896670),(80,8194816467083355486296141260275716),(92,118761685426323),(94,981902380739747991),(96,1139494272232570904),(110,1947346557761475259192859433156612),(117,990909029500002437),(119,27915897519792797920339948089496641559),(121,604181237950603220591672991878),(123,954862087519248519),(125,382823562593116179),(127,876609),(131,9298172442373052661832),(144,9076811512392851906713),(147,1013428126947401881),(157,963870386419859607),(158,9335065929974743187604),(160,722988418703555085364703068164),(161,1576312652513779742),(176,4543789653634535239848178455068820),(178,65289410679062857581273238),(181,563009333223710749),(182,2150128559605231334346751075393563),(183,10404369016175280226331),(186,247610980067397176060280905734),(187,144294679154210597108698960016868626284550),(188,1126020867819806867),(195,1139531664151412764),(198,9500652770468108066127486679072313332726499426308),(200,9500797745734988818456342431487681190542119723029),(203,837758051981418645),(205,262472608284899506942170570772),(207,4746628589234676002875033202638996),(211,626471412987303900923582365844),(213,76473191833419724217548824),(214,14610298723676822274079),(216,1182081070102033059738792870109124513931247620),(219,6752323580377926148246),(227,382836208453361669),(228,53882177151026),(233,1139520661719793694),(234,8195073960426760307771630248337444),(238,9334872255941459755036),(247,10773348927599370608644),(248,10847144907794660253702),(249,125),(250,9683563515261041362980145776082603870209303609348),(258,454892702778163205),(259,10773348923201055662084),(260,139102986346669),(267,3837242545447534395399),(268,68174016331806),(270,76472970796818191319736488),(277,463926292795170823),(279,11953940561512800755716),(280,10847144912192706764806),(281,4504868962491402608098732950910455291058470918),(287,8560329707622726180999),(289,167861351342653703958487817817915855477298988859611846622849417220),(290,609136625549358428175966994566),(291,8264956580673515601950),(296,8116999777583144091672),(310,2150165700526935801809428260470790),(311,1806001728584532012),(314,103915929854108),(316,51015864438671289047896221951623880177841321663726143701375950852),(317,107),(319,2287643992259299680265),(325,1139532208202579996),(329,9002839869819446468756),(332,292763115253374996),(336,76473081517833172970610852),(338,1837536825943212093),(340,247613700187371261035693522948),(341,34156139369251540314693640),(342,144296838723723621971026709772673411497988),(348,9076626847213997645974),(349,9500875786090858470990399611101419866932400668676),(350,16978984990),(351,252563344724350999821138575364),(354,400220582430492951235215441899464352120836),(356,14610298719827592028177),(368,105015240130704),(375,12027736546106405347334),(378,1031423831812808851),(383,1837536825943236669),(384,16980041900),(392,846777897163456660),(393,8449455565305607004329),(397,9076653869361651949718),(406,9335079443514820132892),(409,70729171038966764644147350),(413,6936804533563372576901),(414,855784546461073558),(421,1382790498649770401601173323471359296974061572),(424,33539064520742),(431,1270082716897075218),(432,139099764162614),(441,37480242507210016206061592),(449,66497598489292502148317238),(451,1053946228801650845),(459,138551150149788),(460,1130504673687732372),(461,486445941139071012),(471,53880163885106),(472,123616465476724470424158212),(475,15033172033),(482,9683563516622170729229568993202014178669525917702),(483,2064448),(491,1013428127148531847),(492,108311694327940),(493,109411205955716),(494,116008275722372),(495,124804368744580),(501,8117382612141189103644),(503,25390246441303524251942918),(504,1648379043718479918),(515,1067478469435760772),(516,1026937276964839556),(523,1648378493358686254),(525,1044962122311262409),(529,1139545411805610156),(531,972895730904801415),(533,1035945575865450695),(534,1035941177416278150),(535,1035945575865442438),(539,9335047906772287815708),(545,120410953269398),(561,15053020595190753755202),(563,112709740839044),(565,113809252466820),(567,120406322233476),(568,224307217989731),(578,130307430523052),(579,76472970796818189708927124),(593,14905527711793221681202),(598,3245423249484961414557590121283593),(602,7969916788280344584325),(612,15453999626671632325746908029262159878),(618,454914145603756037),(620,990910679573102740),(623,9335079442972849905812),(632,118761685827734),(635,1013428127551529110),(644,66498890031625530464845957),(648,23112503773608463588024122311402899429568226246679),(652,1947344082486449979637068552405001),(655,6789203507691837923351),(659,9297992278594801811480),(662,1835104),(669,468429893161099341),(682,1139528917520589001),(695,1474612),(696,76169005104757981714546742),(697,544741979963524019820094291976),(708,76473266007791357574488214),(711,876594),(716,3837377684775725506565),(717,1139532209276583964),(720,73753035317191152250495140),(721,1062977070777794724),(724,9076653866610255323270),(727,139104194322604),(733,972895731106570441),(735,1071984270166999238),(738,1071984270166769830),(741,508966138433806372),(742,59380540940324),(746,15435898953),(749,1139536056761630750),(751,15301681193),(752,139092516323358),(763,1013398437112299536),(766,292763115857453076),(767,138554371768492),(768,131407076245678),(769,1053943480156831916),(771,4612194982366664212548),(773,13429788193594314162220),(774,13429788191944442740780),(778,2150183035919168982243682177048642),(779,130307430383788),(783,1013428127148458119),(784,9335097462319832473764),(788,463926292795432998),(831,1139544860908814523),(833,8633904989444767056022),(834,67792777968065419576748815993490915332),(836,12819292332),(847,139104060407996),(848,382838957366747161),(850,14610330271413866733609),(852,1949886),(853,8486322015906839584791),(856,2064481),(862,1751936540138848260),(863,47833453879321),(864,1769950938648330244),(865,1787965337157812228),(866,8412616116498780954676),(867,1751958533056086060),(868,1823994134176776196),(869,139103590645948),(870,1842008532686258180),(871,75566866777478066511241399),(872,178283313818643190094904737796),(873,76468395468302923059339305),(874,3252489),(876,168797668211076184868447184044558125268996),(879,892127820230002756060854147757501539451715588),(880,163423802254450952530827460612),(881,3219733),(882,3252501),(883,163424406791147737239764647940),(884,168797668292193443882329002093111010607154),(886,833250047998459944),(887,824256599887757462),(889,3350811),(892,3350817),(894,3219749),(895,1319612968828518444),(898,3350821),(899,3186983),(901,3252519),(902,3285287),(905,2064508),(906,99512245297180),(907,1783483730447679532),(908,14905230450026009223186),(909,1819512527466643500),(910,14352044320389790793794),(911,14499618272979467206722),(912,14794766178158820032578),(913,66496823541364131321020432),(915,119688268305299409180672066),(917,3350845),(920,3350847),(921,756685010740740136),(923,3252549),(925,3318085),(927,3187015),(929,3252551),(930,3285319),(932,14942340130748496445506),(933,222108194734179),(934,14610298737421724516418),(935,3984965149811403989012),(936,1801508028924248122),(937,1837536825943212090),(944,3318109),(950,3318111),(951,900800198816596040),(953,1819522427433730106),(954,3285359),(955,80273342496832),(956,307042983687519092713074475052),(961,1134987379439861884),(962,80273342496880),(964,819735405523927094),(965,1035908187637710950),(966,1008886589873487968),(967,810728206269186100),(968,824242854582845504),(997,391848905400533023),(1010,711649014467035166),(1019,1182075622925584638699248678375628351238979588),(1020,9334876759545986883717),(1025,8560329705973257527465),(1035,9335178535360200933549),(1037,139104663273524),(1046,9335178535359596953804),(1055,9335079445721628975252),(1063,235),(1066,46733808017437),(1068,1139545958138691742),(1069,391848905400557599),(1070,67),(1071,6715425552341693636639),(1072,529893651406141811864989008023),(1094,74357424381469331744735432),(1097,126456051867702),(1098,118761685926086),(1099,382835107532316694),(1100,125356406022196),(1101,391843406298685460),(1102,1949907),(1103,34088551882774),(1104,391847256133115935),(1105,139104060408021),(1106,118761685434515),(1107,68010047175512486482985096),(1108,689132664120836148),(1109,495453140528439366),(1110,139104597278908),(1111,8302025742199402438809),(1113,391848905400434719),(1114,2028486098790218399601680219283477),(1116,828762948696793238),(1117,1049393693591076904),(1118,833250047998476328),(1119,1040449725718405270),(1120,73752777004220180550230217),(1121,977365238221963328),(1122,8006598580850152505374),(1123,139104597409980),(1124,1031445275377049801),(1125,8117540287063462060180),(1126,8634089656273022886021),(1127,8006589573650897764380),(1128,30240126828564),(1129,262470492037476332793191841836),(1130,6936804533563641110676),(1131,855785096552530070),(1132,7010591510957722353799),(1133,125356540239926),(1134,1139548159443640477),(1135,833250047327371304),(1136,6825997952930667626524),(1137,125354526973976),(1138,139102986346653),(1139,139102516584605),(1140,8781695141206178586793),(1141,9334881264245931221140),(1143,725165861937872960),(1144,725165861937872926),(1146,1139534415481462938),(1147,828762948696850582),(1148,1013428677374107801),(1149,1139548159779184797),(1150,574459795568388251079484244104),(1151,139104060407987),(1152,10201079832),(1153,65289410679057909577621637),(1154,16980558062),(1155,17614360265099242864697709635766894596),(1156,247610980104290664207699984388),(1157,1139539361270243502),(1158,2150183033198643116711202311913476),(1159,76473561146694288360972484),(1160,34088551882790),(1161,1139539361270186141),(1162,9224480053220697628844),(1163,50583239565341),(1164,53332018634781),(1165,1026930671908069440),(1167,55531511914569),(1168,8412616117598292582454),(1169,9002857885867559002276),(1170,8634116660276118233255),(1171,382836208453320729),(1172,4058752127206357917734),(1173,851279847052804124),(1174,9224362949183414722717),(1175,990912328638914717),(1180,15302459497),(1182,105007051751446),(1183,1040423327438913576),(1184,9335025395928627650713),(1185,9999974485),(1186,1108009217821417622),(1188,68009493773195773224362132),(1189,15435898981),(1192,1108005919353659590),(1193,454910296507981849),(1194,1026930671908028436),(1195,9335065929974206242976),(1196,10201571352),(1197,105014636109975),(1198,963880278937100359),(1199,56630687899670),(1200,73753035317191151377784965),(1201,1022420481855627428),(1203,4169432575156343218193),(1204,1022418282630906004),(1205,8523224525002509566087),(1206,819742001116930071),(1208,8449437547608159715461),(1209,9076874545743393079471),(1210,1139511873076871343),(1211,1024064),(1212,33249297426095923599286281),(1214,8633904989444968382614),(1216,5132068673496735087521097938804946),(1217,9335106447526036168885),(1219,68725181423645),(1220,16912449601),(1221,2064449),(1222,13422633001),(1223,9335079445721628975314),(1224,9297978755151536250903),(1226,137455463784607),(1227,1108014162871943327),(1228,9298185943824139460677),(1229,16980558014),(1230,495452590638030889),(1231,50583239368729),(1232,34088551628819),(1235,16980304062),(1236,119860593524800),(1237,139103657713870),(1238,9297992271997732044824),(1240,968356937307963422),(1241,1044962120431952038),(1242,6174711875),(1244,906205962517234262817561231398),(1245,16980041887),(1246,58830852235300),(1247,55531511914573),(1248,9335178535360132718612),(1250,1013430876867518665),(1252,105007051849766),(1253,486445941273698372),(1254,468429892825489444),(1255,19647221428669554555518988),(1256,3837283095438648746009),(1258,990891432145846300),(1261,58830852235332),(1262,794688),(1264,70730204196258027646017668),(1265,75566645344482791060209831),(1266,14905446628855839596585),(1267,7969961829224622252167),(1270,463926292258414633),(1271,8634058124478226432072),(1272,70730573144651400432124101),(1273,74357498235999620187865238),(1274,119860593524848),(1275,9334480391095691247670),(1276,137455464136910),(1278,65289669010057028514799751),(1279,1040450275608019076),(1282,74355948497810652570968233),(1283,1013428677307343008),(1286,727940178934492589958258294790),(1287,3837377677628094857224),(1289,9076770979996205768857),(1290,125355600715816),(1292,7785431306752970793092),(1294,7969822190145161560199),(1296,92366023761960),(1297,9076770979996407218326),(1299,8449622216635707965641),(1300,15053034108739421585474),(1301,1013430876934627529),(1302,52232909922324),(1303,9003002018649834406021),(1304,238708374383042582),(1305,855780147206545558),(1306,46733808017433),(1307,8117540287063193264261),(1308,9076811512392851857431),(1310,8449455562006065258644),(1311,69218973103236599478550661),(1312,382841706011574301),(1313,123709823385681),(1314,5839020054),(1315,1040450275608510671),(1316,32989040254996),(1317,9003002018649833898131),(1319,9003056070092773687460),(1320,7969714099905612644361),(1321,1139534415279685789),(1322,120960977617050),(1323,14027448510),(1325,3837161484502867968005),(1326,1108005919353659542),(1327,70126220762173494038659208),(1329,1139534415213011140),(1330,139104060448981),(1331,8523224525002509721750),(1332,1139540462862327995),(1333,98410317651988),(1334,1031424932129874068),(1335,123314344747336099095494722),(1336,68009493773195773224362134),(1337,824256599485046934),(1338,9002857885317668872340),(1340,6752269527285920596103),(1341,76473782453500801636835349),(1342,1139514621720789020),(1343,1040457421293019305),(1344,15089819494550180372486),(1345,1728702),(1346,8634089656273023344775),(1347,51682885427225),(1348,9335178535359664062637),(1349,76473782561669116780339374),(1350,238707824627228694),(1351,6789194545579406041221),(1353,16040902799),(1354,47832447205383),(1355,12027736547755672788998),(1356,57128534157826009028919432),(1357,14831755284),(1358,16779108542),(1359,1556591),(1362,65289410611503914898604180),(1363,1139545961359925420),(1366,6752323566633024135232),(1367,4058752127208975425609),(1370,9297717489193711812632),(1371,54429382639636),(1373,262472306053458110236139733022),(1376,47832447107091),(1377,1648378493358686247),(1378,468422195304538120),(1379,10773348927599706152964),(1380,1126035162276544687),(1381,15033409632),(1382,16913268832),(1383,9039945028248259469462),(1384,215421516141055859897210675204),(1385,118211594469526),(1387,9335178535359059951789),(1388,391848903789715464),(1389,262463237744553761983627837444),(1390,1071983720276615337),(1391,247607956756593339174915981316),(1392,262470492037476332790507159556),(1393,4058752127205888016406),(1394,16980492503),(1395,69518842933491073288577048),(1396,118761685704851),(1397,8744747577974843482260),(1398,391848903789715476),(1399,9002857885317668872356),(1402,119687567288493311217205314),(1403,2064497),(1404,17614096571487847391846150224063021060),(1405,20771337597365468860754538394114605085),(1406,391847256133115929),(1407,2150187984958800258232302042628102),(1408,463904850171043881),(1409,139625333820366856),(1410,382835107062530056),(1411,3837386668332997222408),(1412,9334876759545651339412),(1413,9335065929974877429893),(1414,31133566525269388095316006),(1416,56630687752199),(1417,1949759),(1420,454896551270432809),(1422,3837377666631099293704),(1425,9076653868811761819798),(1426,391843405828792327),(1427,15089756444154457636868),(1428,554003234286264358),(1429,3837283095438648746001),(1432,807168341448865030987638505513),(1433,28412966728615186464415748),(1440,2515281263158786803703400460992540),(1444,139095737548830),(1445,4362518558),(1451,140213118500505720982149428001397092171780),(1454,1013431426018943040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1959225,get4 s1959225 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1959225 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc84267858f04d9 0xa1e12c8253086a 0xc840ca835f0c6d 0x10d41f182550102) (w 0xb5c1e78063099e 0x1b6c08886b70796 0x1b243a586c30de2 0x103413c8287081e)) (q (w 0x139407780251666 0x1fc273810d0226 0x118a040c05310ba 0xbac1f186370cee) (w 0x21341368717099e 0x1b0c04086bb0596 0x1b243a586cd0f2e 0x103413c8287081e))) (q (q (w 0x139407780251666 0x1fc273810d0226 0x1aea040c05310ba 0xa1c04082cf05a6) (w 0x3bc0128b3304f2 0x217408986cd0f2e 0x1034273810d00a6 0x2bea040c07f09ca)) (q (w 0xc842c786370ce6 0x14dc26784350282 0x94599874b0102 0x434364870301de) (w 0x139c089805310ba 0x20603f84e5081e 0xf9448f89db04d9 0x43442e840d0102)))) (q (q (q (w 0x940298b330226 0x1fc27384e501de 0x18bc0c886ba8103 0x124c484860d099e) (w 0x8a415f8a9708ae 0x1df43a381ef04a6 0x1b2438186cd0f2e 0x65213cc113021a)) (q (w 0xaec0b886d1039a 0x133c484845708b2 0x1b0c37881110322 0x5c642e8113021a) (w 0x242423a85190319 0x2341368229099e 0x139408882bf0576 0x43436186dd1666))) (q (q (w 0x23642e84e70226 0x23424684930c5d 0xa1414181710d76 0x44c36687970502) (w 0x9a41328267021a 0x139c2728b3304f2 0x1d4c31b408d90ba 0xc8415f874b08ba)) (q (w 0x99c04682530452 0x1b3459984e504f2 0x44c42e810d0d92 0xb6c35d408d89ce) (w 0x1adc031417185ae 0x1fc27384e501de 0x242426780638112 0x5c436882bb08ae))))) (q (q (q (q (w 0x13940778025011a 0x217408686cd0f2e 0x1fc273811300a6 0xfc4594408d8102) (w 0x7bc14082650d2a 0x8a436882c904a6 0x11ec15f82bb02d6 0x133c484845708b6)) (q (w 0x2ccc04686af0a6e 0x1b0c27280ef004a 0x1b2438186cd0f0e 0x44c029885d021a) (w 0x236040807f09ce 0xc7c290818507a1 0x5ae15681cd0c66 0x186c38b82eb0391))) (q (q (w 0x9b4231816b0d76 0x17e429d86d103f6 0x26742c38b0704a6 0x1e5c36182bf0452) (w 0x1c5a0b5c85d0d9a 0xbac18f83210562 0x1efc03c87a4830b 0x1e607c899110da)) (q (w 0x1c8c29f854f13e9 0x21ec03c818d8916 0xd541e881bd039a 0x1b3418e875306b6) (w 0x1174086885d0226 0x1c5c1b683d08393 0x1b441118323039a 0x18dc2c8825904a6)))) (q (q (q (w 0x1b0c05f81850392 0x5ac24a849308be 0x4340898081011a 0x2ccc0c884cf0d6e) (w 0x139c27280ef004a 0x61603f805310ba 0x1b4419181cd07a1 0x7ec1bd8b1d04a6)) (q (w 0x44c086885d030a 0x3bc01280531666 0x20403f84e709ca 0x2242674185811a) (w 0x217436882590b26 0x63c0c580a48113 0x62e02984ac814b 0x139c088805304a1))) (q (q (w 0x11344f7418f80fe 0x15dc2ba853f0a9e 0x214c0c78847109e 0x164c12c80510316) (w 0x22405284cf07c2 0x12540c286bb0c5e 0x5ac245848d0926 0x3bc0128b330816)) (q (w 0x44c366879709ca 0x139c086805310ba 0x226046808100fe 0x1e1c15f83f11339) (w 0x17dc3de40a58d9a 0x29443d8079031a 0x44418e86b7058e 0x13940778025017e)))))) (q (q (q (q (q (w 0x2240b8808d0102 0x217408986cd0f2e 0x1fc273810d00a6 0xc941ad8636814b) (w 0x14fc2a789a882d7 0xc740298079030b 0x13940778025017e 0x211c0c7807f09ce)) (q (w 0x18ac4ce82bf0916 0x2240b880a50d76 0x44c366879709ca 0x1fc273810d10ba) (w 0x1e60f9808d0102 0xd4419283590329 0x1b4404f82c905d6 0x11f415f82bb0452))) (q (q (w 0x1b0c266890908ae 0x14c031408190ba 0x9403c8021099e 0x1fc27384e501de) (w 0x18e35c89dc804b 0xba437483af060d 0x296a03cc61502ee 0x9203fc90902ea)) (q (w 0xa6429c402580c6 0x1c84366875f03fa 0x1594085810f08c6 0x2a9a044c8810bb6) (w 0x1a6441c86110cd2 0x23642786590cf6 0x217444885250112 0x27e17389e48113)))) (q (q (q (w 0xddc52081c107a2 0x1d7c4cd8539073a 0x20cc3a487210cd2 0x149404688810bb6) (w 0x1e62088078814b 0x13a424880a51121 0x11e4516885d0112 0x176a044c4d309a2)) (q (w 0x2cac3d240a5811a 0x223c01a808f078a 0x143452840358fea 0x38c1178431087a) (w 0x5cc01a8783002e 0x76c39b81b90376 0x1fd43ed874d0776 0x29444787bf1076))) (q (q (w 0x138426580f909c6 0x15a423c852510ba 0xd62b5855f0ac2 0x7f403f809f0611) (w 0x1e448680030002 0x13a4052888f0e92 0x15842af8919006a 0x1494516885d0112)) (q (w 0xd626984d108f2 0x1fe1f1841102ed 0x34c441859b0119 0x6ec25086ac8113) (w 0x47c1dd81db13ea 0x1fcc33485470ab6 0x2943de88390fb2 0x34c33d80890ac2))))) (q (q (q (q (w 0x13a40878a808113 0x31c1f1807f08c6 0x2242047c5650ac6 0x14c01280350112) (w 0x157c3b08082806b 0x182c3bc83770ef6 0x28b42fe830b139a 0x2260ff84d10e9e)) (q (w 0x85a04fc1e30f81 0x43c27480a58072 0x15942b184631502 0x1b4c1f48b4901df) (w 0x5c60ff89bd10ba 0x22420bac03704a9 0x2174012808902e2 0x13a401d81748113))) (q (q (w 0x22401a40a5814a 0x22635b803590a2 0x1b3403c810f09d1 0xc1c0fe82e9121a) (w 0x1a720b8c4630616 0x214c33d88490cb2 0x21742b2817106d2 0x28b410c84790a4a)) (q (w 0x5c642684d109a6 0x266c344828b15ad 0x11cc415867b0cd2 0x158c047890d02eb) (w 0x217432c85e10aca 0x2d020c5c0d501a6 0x15942b184cf02ea 0x212432c85e10316)))) (q (q (q (w 0x21340b880d310a6 0xd401286b510ba 0x15c21e40898112 0x5d617486cc82e3) (w 0x1d3c18483ed1452 0x62e0ff84d109a6 0x12442b286e709d1 0xc240c583ed05d2)) (q (w 0x62e0ff885d09a6 0x18dc30482e70361 0x118c2c385cd0a36 0x1b9c2748491057e) (w 0x26f41f283e901de 0x62c54080c701aa 0x3be0ff80a510ba 0x273428a8af50a71))) (q (q (w 0x1b0c3b180ef099e 0x34c06a80c71502 0x7fc4de80a50316 0x14c42e80350112) (w 0x43435e4035804a 0x14e41a5875909d2 0x434059408988f2 0x125c2db874a81df)) (q (w 0x8cc23182230c6e 0xaa436687f70ea2 0x62407780070d92 0x2a542c781c706de) (w 0x11e41728307145a 0x23440fc84d109a6 0x1e408684e88317 0x157c57a890d0d86))))))) (q (q (q (q (q (q (w 0x28b423c818b0112 0x163c0e384d109a6 0x10f203cc2e5152a 0x123c04a839f04fe) (w 0x1dc42b387530922 0xab423886370a36 0x163c3e581d503f2 0x1b0c3648a8101a6)) (q (w 0xb9454a8079018e 0xafa044c1c710ba 0x636194818b8452 0x4442b2808f09d2) (w 0x1d4a0c7c0c705ca 0x16dc238863706b6 0x18da0c8c2e51222 0x93c2388305054a))) (q (q (w 0x25421e81910452 0x159c248848f092e 0x2a7a04ac77105ca 0x8a458085b7073a) (w 0x1a1431b88b50e96 0x25422e84590a36 0x31c3648a8101a6 0x2174172858f031e)) (q (w 0xca4121818a8323 0xb9404a811109d2 0x31c3618a8101a6 0x64426785150106) (w 0x2a043b180d30112 0x2a540e3802500f2 0x22642e803505ca 0x214204ac4e30319)))) (q (q (q (w 0xc14488824d0c5e 0x9ac1aa835b082e 0xb9423886370ea6 0x1ad41f8418b8f0e) (w 0x8a458085b7055e 0x11ec35c80950316 0x29bc26783e308ea 0x2242af855d15ea)) (q (w 0x31c54086c30f0e 0x71c012885d00f2 0xd41728a950b1e 0x1f542a9887680f3) (w 0x1a9c31c86650d3a 0xf941b940898cf6 0x34c172858f031e 0x145429c409590ba))) (q (q (w 0x254267418b939a 0x1d8c06981ff0316 0x26fa04ac85d1502 0x2542af8af514de) (w 0x2a0436486c303aa 0x1e40ff88d1018e 0xb940e3858f152a 0x94029885d006a)) (q (w 0x454274403583e6 0x118c37584910aca 0x35442e8a81000e 0x15c21d4007818e) (w 0x8a42db40798822 0x257c21a82c4812b 0x8bc36680b109d2 0xd043c888f68317))))) (q (q (q (q (w 0x63640a882b0f62 0x1d7c29c8193079e 0x88442e82590e42 0xd741a9856d04aa) (w 0x8c00d801d0e32 0x1cd40c580170006 0x1c7423187030e1e 0x28b4171885d0e92)) (q (w 0x62e26884d308f2 0x8c00d870d1419 0x2c408a86e70dd6 0x125c2b284e90b62) (w 0x18d442e818b0922 0x1c0c05040b189a6 0x124424781708143 0x28439d8749045e))) (q (q (w 0x2c40028001014a 0x13442698a2d08f2 0x48c3c640a190ba 0x9402980a08163) (w 0x2ca050c27b006a 0x273a059c1690216 0x89416789e502da 0x74506825504b2)) (q (w 0x2cc36680230036 0x1c3c3b385670382 0x1d2438f84631682 0x1adc046411588f2) (w 0x4542b28ab50bb6 0x96208ac52510ba 0x14c08a4169850a 0x28b4050858f006a)))) (q (q (q (w 0x45626884d3004a 0x504117873b0e05 0x13a401b803b087a 0xde0008491091e) (w 0x15c0a0803b09d1 0x1d2448687030822 0x20aa01dc001006e 0x8840c6881505e2)) (q (w 0x5c011801b04aa 0x21742b380b30d9a 0x1c7c2318b410ece 0x134423c803b022a) (w 0x2842c784d3145a 0x14c42e8025006a 0x15944fb8ab4802f 0x11e401d8115002e))) (q (q (w 0x163c26884d3145a 0xd4012805310ba 0x15b426840178142 0x2cc200bc025002e) (w 0x43c56384e9082a 0x34413680a500f2 0x2d043818741018a 0x15e26687490e3e)) (q (w 0x25f408c81230f05 0x198417889710526 0x1efc442883b0a4e 0x2b8203cc84f1052) (w 0x2862b185650076 0xbc43de8341034d 0x1e441c884f0cba 0x45602d86b7017e)))))) (q (q (q (q (q (w 0x6aa0b6c2470f69 0x213c05f8079022a 0x5c6062826c822b 0x5c01a80530229) (w 0xbb40bb8afe802f 0x22cc3e584e90452 0x2ca08ac1110aca 0x452059c0a105da)) (q (w 0x28b4459822701fe 0x62e26884d308f2 0xc1f3808b05dd 0x2d0438f80b30e82) (w 0x13a40c5884d0076 0x11e451681110aca 0x2412001c4d109a6 0x242c01dc6650c4a))) (q (q (w 0x19ec34e88870117 0x1adc059c84f0cba 0x63624b80950317 0x3fc55d418f8922) (w 0x4344d040ff831e 0x22b4045884a8323 0x254045c84f0cba 0x213455d8491092e)) (q (w 0x6c12a419390ba 0x69e56086cd0046 0x28b42b780ff0325 0x134426984790a4a) (w 0xe389885d0006 0x3fe010807f057d 0x1b840168019087d 0x133c02b817108ee)))) (q (q (q (w 0x8a435b888b01fe 0x22cc0c88221044e 0x13a4205885d074a 0x6bc36f402d8222) (w 0xcac15d80810352 0x8a420a847508fa 0x31404580a100fe 0xb440a885d07d6)) (q (w 0x15942b1811109d2 0x1ba2040c0030042 0x243405781910752 0x13a42b185650142) (w 0x2c1a050c0210222 0x1443ce884b05b6 0x112c22681eb0bd2 0x210446184af0b02))) (q (q (w 0x14fc3d888491352 0x2842a783e310a2 0x211c205885d0102 0x158c016811109d2) (w 0x2061f080030aca 0x149402b853507d5 0x20544268081099e 0x1594001885d005a)) (q (w 0x502016c7130ac6 0x20611380578072 0x44c113805709d1 0x16a02bc6fd0d82) (w 0x257c0c540a1806a 0x1cfc11482ee8327 0x1c1439a8081034e 0x11642308685045e))))) (q (q (q (q (w 0xc6415088868103 0x1adc12c888303ee 0x18dc17182eb13ca 0x217436686c908e2) (w 0x841f0865d017e 0x1f541ce8a9c834f 0x64c0d380c50322 0x257c208867b11f6)) (q (w 0x138c04083b7086a 0x146c230802110ba 0x18d44e486a88327 0x8a404a85b50c32) (w 0x168c2c585f2812b 0xc6434b88830b4e 0x279435b825303ee 0x18dc17182eb0642))) (q (q (w 0x2fc04a84710316 0x1b2436683e10cba 0x44c010885d015a 0x44c484843109d2) (w 0x146c0c984e9015a 0x9442e846108b2 0xbba0c5c021006a 0x163c1148abb07c6)) (q (w 0x4340578ac109d2 0x1dac02b8745000a 0x21740c585670ece 0x62e0108035004a) (w 0x153c29f86b713e9 0x1e7c0f0815e8327 0x57e3da87eb0a1a 0x2b14028805f0326)))) (q (q (q (w 0x3e405689090862 0x124401b818f09d2 0x840c5848b08ae 0x2fc42e84e10996) (w 0xd400b802d0006 0x62e0508053004a 0xcac31a83a31371 0x1adc05982290652)) (q (w 0x138c2b3876b0eea 0x63e28a85250922 0x1d9c02b80d1030d 0x145429285670d6e) (w 0x133c0c784e9015a 0x634001885d005a 0x62c2678525031e 0x9401a8017005a))) (q (q (w 0x372050c0a100a6 0x10544af8ac10102 0x2844c440dd8452 0x241431189f48143) (w 0x153c42581878cca 0x2ce41380b3108e 0x2cc35281690c5d 0xbac1118ac30e2e)) (q (w 0x11c437d86370282 0x10d436686c30d7a 0x146c04084110866 0x1dfc2b384610a26) (w 0x20642e80570ece 0x2243328a7d1045 0x6441ce80899336 0x3740108081018a)))))))) (q (q (q (q (q (q (q (w 0x206010885d09c6 0x7bc14182810329 0x76442886a504a6 0xbac190814100be) (w 0x146c28e89090c6e 0x1bec2b3846108b2 0x1af437a876708e2 0x2b4402b86cd0d86)) (q (w 0x13a404a80ad0226 0x84266885d0102 0x20540c2808a8103 0x14402f815f0167) (w 0x2b44848431158a 0xdc274809501f2 0x20424584570922 0x2fc42e84e10996))) (q (q (w 0x213c13b40378042 0x206427858880bf 0xe1a056c84f1225 0x213c48540dd909e) (w 0x5a6427899682bf 0x25f20c5c84f1305 0x213c341418d909e 0x36427800c831f)) (q (w 0x4a008c84f0021 0x213c4f84013909e 0x65642789e08327 0x2a2a0d3c84f0c05) (w 0x213c54241ab909e 0x6c642788cc835f 0x24520cfc84f033d 0x213c49241b9909e)))) (q (q (q (w 0x7264278332838f 0x15c00c843f06e5 0x1d9c044839d0322 0x2aec2b3853508ee) (w 0x133c426851510ba 0x94001802d006e 0x1a1c0508017008e 0x94202bc24b006a)) (q (w 0x15c248848f0872 0x28401b84cf0a4a 0x9401a8003005a 0x92c3438017008e) (w 0x1cc415583ac80af 0x11dc3b882eb0032 0xcac19486e108fe 0x138c1368abb0ace))) (q (q (w 0x2545608b110922 0x213442880570452 0x217401b84cf0a2a 0x5c00180a1005a) (w 0x11c01280350d0e 0xbac0b540038496 0x1ae44ee8002802f 0x46405840038006)) (q (w 0xde17784e8805b 0x6ea02bc003078d 0x207a044c6a91526 0x343c7409582da) (w 0x5ae35980568163 0x15c0b586b10141 0x2832001c24b0006 0x6400f85990b0e))))) (q (q (q (q (w 0x6e200fc0d70002 0xe3406e805792e6 0x39418b83110c76 0x1f4433482f10682) (w 0x2863da881f1062 0x7e372870b003d 0x5ae46983a91575 0xd426880c500b1)) (q (w 0x1660f9824b008e 0x20aa0b6c5e11569 0x20543d888531612 0x1d3436180a503ee) (w 0x21740b685650ac6 0x941f683e900b2 0xc1258047006a 0x133c26880bf03e6))) (q (q (w 0x4345ab803680b3 0xa8c38d4037800a 0xbac19581fb1662 0x89c052822b09d2) (w 0xdc3618113152a 0x157457a87490e86 0x158c1b940378abe 0x13a4114849115fe)) (q (w 0x140868ac1018a 0x281c4d4416d90ba 0x230c29f854f03c6 0x94448d88470fc6) (w 0x6e62c687b110a6 0x6e42b285630e99 0x6e20e6c3e910ba 0x2cc4151816b0ac6)))) (q (q (q (w 0x13a419581fb0922 0x44c11380a50456 0x5b40e687430d86 0xfa442e83ed006e) (w 0xc268891f099e 0x11c01281f300b2 0x62c10e40378496 0x1ec4429882b0682)) (q (w 0x7cc01b8525102a 0x11c01a80030b1a 0x5c426940598496 0x14ec2cc8b56814b) (w 0x21742c389ed0456 0x22c429416b8006 0x14940f98035102a 0xdc28a805902d6))) (q (q (w 0x1ae401bc24b004a 0x79c481878280b3 0x149c00f87db0156 0x7e3df850b1052) (w 0x13a459882d91121 0x314366822b021e 0x118c0218743003e 0xbc4334850b0e9a)) (q (w 0x149c43685650ac6 0x1efc55a883b10fa 0x217401a80251052 0x247c02c81f3008e) (w 0xfa41f684d1017e 0xc1258037099e 0x1a642598616803f 0x197433d82090af2)))))) (q (q (q (q (q (w 0x3400987888087 0x78c47c8a07035e 0xc52055c50b0fc2 0x5b617883410316) (w 0x10c29f854f0156 0x2540e980c10a16 0x5b441840958cba 0xb6459840ab8cba)) (q (w 0x153c41a84e9030e 0x10c115810f0a7e 0x20bc062850b0d86 0x134402c858d03ba) (w 0x1d343a183ed123e 0xdc26783e90aca 0x217401285630006 0xa4c0d340c58496))) (q (q (w 0x314178834102db 0x2ac32e84d1017e 0x11c01a80951202 0x2fc48f80590b1a) (w 0xc125803709a2 0xdc01a805b003e 0x1a24353401f8496 0x19ec10480958cd2)) (q (w 0x2ae3d687bf0f5e 0x20e2062c98b006d 0x8240d341b98d6e 0x7361a081a785e2) (w 0x2ac01b80c50372 0xd40f9801f0a4a 0xd402d824b008e 0x22ca00fc24b006e)))) (q (q (q (w 0x5ac55d8aff044e 0x247c00f805910ba 0xc01b84cf07d2 0x74e12580250922) (w 0xe8c1cf826f0ed5 0x2b443e583270ace 0x8040fd84d30c6a 0x2d044e683e90a76)) (q (w 0x7cc001885d006a 0x145400f8059006e 0xda0eac24b004a 0x76612580471202) (w 0x1aa4332861915cd 0xedc01b41e19336 0x188c48241ef80b2 0x1f620fec66503f3))) (q (q (w 0x142c52942178d6e 0x88e285886a843b 0x13a400f831d0a21 0x16400184cf03a6) (w 0x8960f781d9018a 0x3400980110f15 0x8ce29f854f030e 0x5ac0f780c5044a)) (q (w 0x2aec35b848b003e 0x16400184cf07d2 0x92c01b802510ba 0x92c01b803500b6) (w 0x18645898b0c844b 0x219a121c99d0452 0x15fc2858481030e 0x91e33d86990afa))))) (q (q (q (q (w 0x91c2a78187110d 0x61a123c1e30d6e 0x1fbc021854f0d6e 0x90c12388c50fce) (w 0x912126c65d0b1a 0x59c50e8449088e 0x142c33285810c7a 0x206441181e3048e)) (q (w 0x93412183470fbe 0x9401a82250a26 0x31400f831d00b2 0x76400180bf123e) (w 0x92c01b84d103de 0x158c0e984e882cf 0x92c01281670222 0x4542694167803e))) (q (q (w 0x644113853504da 0x15941d288b303aa 0x145400f803710ba 0x456125802502ce) (w 0x19940f083bd02d1 0x1eb43dc87a90412 0x756240882c83a7 0x197434c81e30afe)) (q (w 0x199442c41d98cf6 0x22b41c481d90fde 0x74c18e81d98cba 0x4542c68059076e) (w 0x59c292851502d6 0xc01b801f018a 0x92c0238035004a 0x92c01b803500b6)))) (q (q (q (w 0x14c3d5400384f6 0xec4231401f8006 0x133c4da80c307d2 0x1342012c4d509a2) (w 0xd640a87b1019e 0x10e201bc2e51529 0x2a02023c491091e 0x16a40dd4053806e)) (q (w 0x47c1dd88b900ee 0x1cca02cc66914f2 0x1de0d7800d0026 0x1b0c26783e915e9) (w 0xb8c1098849152a 0x23ac18a83111056 0x33406187c914fa 0x1ffc41e80bf0196))) (q (q (w 0xd432e87b10006 0x45641e819a818b 0x114407f80251175 0x102c1f08051164a) (w 0x133c35f807f1082 0x212a07fc83d0186 0x11442f688bb004a 0x5240e8879d00f6)) (q (w 0x102c03f884101fe 0x42426786bf07c2 0x30c062833f1056 0x157c2ae850f022a) (w 0x20f427084cb0ad2 0xd43d880030ffe 0x1ee4cf87c8804b 0xd4012884711f6))))))) (q (q (q (q (q (q (w 0x961e3867b0f62 0xd632e818b14e9 0x31632482f310b1 0x1024226840b09d1) (w 0x1f4021854f0aee 0x212c4af88411186 0x8441c488590cca 0x31418b83150426)) (q (w 0x132c0f187e30222 0xd4415865d108e 0x121207fc0030ffe 0xc44463869d0416) (w 0x45632e867b147a 0x212c0dd80f912bd 0x266c35486650586 0x257c4254167877a))) (q (q (w 0x5ae42c81110cca 0xe240af81670fc6 0x3fc4a48841022a 0xc3ff80351056) (w 0x121a07fc0bf108e 0x59e33d869d0cb2 0x18e44d484810d31 0x2a0c4cd8a57125e)) (q (w 0x20aa0cdc67b077a 0x2540b5c7e302d6 0xe2c1c980ad0336 0x15fc2be88c302ce) (w 0x34c3e4828b11de 0x19ec05f80ff102a 0x299c30040ff908e 0x15fc2be849d029e)))) (q (q (q (w 0x9407f84d0829f 0x5aa07fc9dd078e 0x230c1c580ad0336 0x23bc2bf857d02ce) (w 0x2fc06987c90516 0x3fc376834309a2 0x1ffc01289dd108e 0x2182012c003078e)) (q (w 0xbdc1b383350366 0x3fe33481c900be 0x5ae366803909d1 0x66e1a0833f003d) (w 0x2b620e8c6b90049 0x5ae061810302d6 0x22cc0c88b2709d1 0x2aec23183a50222))) (q (q (w 0x144562886c83a7 0x3e40f1815d1292 0x12442b284e90fea 0x293a0f0c0031022) (w 0x262c01241ef8bd6 0x90e2858aa4844b 0xe8c122c5ad03e1 0x91e27183270652)) (q (w 0x5ae55d816b08c5 0x8d43c180dd0675 0x22e419a812f0252 0x4a617886690776) (w 0x1a9a097c9010049 0xafc332803f127a 0x1ae438a424d8faa 0x4bc26880cb049f))))) (q (q (q (q (w 0x2fc0b6412f804a 0xe7c251416d89a2 0x2bc0c884e9048e 0x217406b8ad1000a) (w 0x2be20884e8800b 0x78c47c8a0700ed 0x158c0e940778a16 0x1dc3ee80d78aca)) (q (w 0x142c021853f0a9e 0xc40387fd100a 0x4bc42e8225004a 0x78c4a4425183a2) (w 0x4c3b787e504a7 0x14fc2a78011001a 0x22ac1db834503b2 0x122c24884970aca))) (q (q (w 0x1f320ecc58d07ca 0x21aa129c7c104a6 0x1fcc1a281e31292 0x74c2b186b710f6) (w 0x9405f81b903b2 0x9440e8885d044a 0x16341f283e907da 0x74e26784d1025e)) (q (w 0x192406283bd1335 0x197451e831702be 0xed404441d98426 0x2260b4805f0cca) (w 0x1a6a128c3bd1465 0x9440af80890c22 0x95633d865d03c6 0x21fa12cc34503b1)))) (q (q (q (w 0x964441426592be 0x134405f86b7101e 0x894012800303a6 0x19a402b412f825e) (w 0x19740b641d38cf6 0x4bc0b6c19b05e2 0x33c413412f844a 0x134435b82678f7a)) (q (w 0x9b6012812f04d3 0x9be33283bd1591 0x87213bc1b90049 0x207c362821d83ce) (w 0x201c10e880484f3 0x3e4121887a84ff 0xa16248828389d2 0x146c31b82470505))) (q (q (w 0x91e3e582851576 0x124424b88ab03e1 0x1dcc55d826b002e 0x5e38786370a36) (w 0x1adc123843702cd 0x5c2c8830506d2 0x1a1c001891f04fe 0x50c0c180bf044a)) (q (w 0x1b2438780530ee2 0x21742678021006e 0x1f2c47884d1018e 0x744012827705ca) (w 0x3e4132401784da 0x59c056825104de 0x5c19687ed045e 0x1dc43e5814311e2)))))) (q (q (q (q (q (w 0x9e402982e50e7a 0x8405f885d0306 0x9409784d1099e 0x744112867b04da) (w 0x474058401784ee 0x90c4ab853f022e 0x1f7c0f18a070afa 0x208428583e901ae)) (q (w 0x2c63fd881f0d8a 0x5c05880d3042d 0x2fc42e82250006 0x4bc26884cf0042) (w 0x9dc0e8826d004a 0x861288088802f 0x16a044c113015d 0x1f42058c025025e))) (q (q (w 0x203a04fc8f1013e 0x47600181178d6e 0x2a0c52b892f13e9 0xe4c307805f077a) (w 0x15fc34c87f30716 0x196433d855302ce 0x27c35b887b0fb2 0x2c417280d30f96)) (q (w 0x8940e88277002e 0x9b401284d1017e 0x2c60f387d8802f 0x25220a1c0d310f6) (w 0x746407886b0686 0x50c43d87f3011e 0x209c26884cf017e 0x9a442e80031376)))) (q (q (q (w 0x89409780170d72 0x2b40b34017804a 0x4be13f87c2811f 0x5e01286b7002d) (w 0x4a43ed40258ada 0x74c0af41438fea 0x74e35f882a82cf 0x2aec24886b30f62)) (q (w 0x5c299885d0a2a 0x2bb4066816a844b 0x159442e80170a2a 0x8be3d7882b02d7) (w 0x3ec0668b250d99 0x3ee088889b0292 0x1b0c066809700d1 0x6a40c8832b007e))) (q (q (w 0x44400186bf01f6 0x1d341178959012f 0x14cc42e856508c6 0x1c4c11280170a2a) (w 0x23720d4c2bd01f7 0x89633d80170a4a 0x1b0c1d880890499 0x1da426980cd0186)) (q (w 0x2d042b384790ee2 0x1b435f81090922 0x19ec34380170a2a 0x8be48087b08113) (w 0x14d455d84910d7e 0x14540d482250112 0x9407d885d002e 0x20ac29a816a8113))))) (q (q (q (q (w 0x5c07d87af03ba 0x134c38a8a7a82d7 0x14540368b4108f2 0x149433d8687004a) (w 0x134a036c565002e 0x25c11741a987da 0x1b429a874d08c6 0x3ec044856502d6)) (q (w 0x217401280170a2a 0x2ad4359882a80db 0x94036813f03ba 0x14dc15e883a8113) (w 0x2522044c0170112 0x204443e886d068a 0xd1412987d081f7 0x10fc07d812f11ca))) (q (q (w 0x134c05f80050032 0x1db4371870d13aa 0x11dc23c87670ed6 0xc55d85670a66) (w 0x217400b85150a4a 0x9404f8089027e 0x584403400580da 0x5864728810825f)) (q (w 0x5841a288e503c1 0x138426580e5025e 0x124427480f90006 0x233c1f38438825f) (w 0x1af409787d10afa 0x1d642748113021a 0x124424781f30106 0x5c292809f000a)))) (q (q (q (w 0x224036885d004a 0x22635b87f2800b 0x57a097c1e30fc6 0x1a743f1816184a2) (w 0x3e4429867b0cba 0x824010416b89d2 0x1f9a112c8110fba 0x22b4562815f04a2)) (q (w 0x7840ae865d00a2 0x3e411283451292 0x786001849109d2 0x2164008864714a9) (w 0x57c12887e50302 0x1a742bf84810712 0x262433d865d0d32 0x3e40f080d901d2))) (q (q (w 0x14b4097816b09d2 0x14d455d848b0922 0x149400281830a6e 0x217401280170a2a) (w 0x2394566400580da 0x97a097c5250fa2 0x21d403e82130bde 0x134c03f83ed10c6)) (q (w 0x644274822101a2 0x211c1d288b301ae 0xd14088812f0a6a 0x145400188071062) (w 0x1b442e8025002e 0x84c0f7412f800a 0xad452b416b8cc2 0x91e0dc882a83c3))))))))) (q (q (q (q (q (q (q (q (w 0xc126c1170ffd 0x9a610b87c884cb 0x257c42088c30085 0x766045834503b2) (w 0x7864d481e104b5 0x15e452a82370902 0x5540ac81970eee 0x76406c80e9061e)) (q (w 0xe240af88590c8e 0x19ec32e88ad0d32 0x1e8a0aac34510a6 0xdec1e886b705aa) (w 0x1fc57f822d11a6 0xfc17580d109a6 0x1f2c0c880d709d2 0x14d40aa83a51166))) (q (q (w 0x6f40f381eb04d2 0x69400b85150a4a 0x217413281110aca 0x21b412c886482ab) (w 0x6429d8949087e 0xfc31a86e1017e 0x1f2c0c884d309d2 0x11e44ea83a51166)) (q (w 0x21742928b4108ee 0x661a28111027e 0x1ddc52a823703c1 0xc3c0ad86470302) (w 0x76442c80d901d2 0x15f4240838902be 0x197434c88ad0afe 0x5661a288530cf6)))) (q (q (q (w 0xf4435b82d50e45 0x2bfc11688d306f6 0xbac06884d300fe 0x35c0c884e9007e) (w 0xe940e088b30f96 0x640c1853502b2 0x91c088826502aa 0x6942b2812f03e6)) (q (w 0x2174036813f000a 0x9400b85150a4a 0x8f42db8876800b 0x124424b83350442) (w 0x19a43f58abb0776 0x94565401990ae 0x2bb429a8018807f 0xd447280bf0fa2))) (q (q (w 0x1ed401f887d108e 0xbc400b85150a4a 0xc40380050336 0xb40c64019804a) (w 0x59a016c20b0422 0x21f432e8aef071e 0x4fc01680a10a6e 0x5c00188070032)) (q (w 0x66c178831d004a 0x15c07f4019800a 0xc4431d820b0d12 0xb633482f114ea) (w 0x24ac01fc6891409 0x15e33482f1071a 0xb41c6803f01b9 0x1dda016c66905e2))))) (q (q (q (q (w 0x1a2405d83350476 0x6841888295031a 0xcec33482f10346 0x1a2406e88d4807f) (w 0x2ec0d0406d8772 0x8ec11a813901ba 0x19a40368b23066a 0x15c01f406d85e2)) (q (w 0x15e54c8310807f 0xcd40a886890416 0x28633482f1036e 0x15a068c23b036d) (w 0x34202bc20b00e6 0x73400f40d78246 0x1b206ec0031022 0x214c57680bf005a))) (q (q (w 0x60c47281290286 0x69c3ed402d89c2 0x51407c88b880db 0x72c4298aed0fea) (w 0x1b406581a710a6 0xbc418e80ab005a 0x1a9a016c0dd0336 0x58a036c6690662)) (q (w 0x21b2055c07d0a16 0x222403680ab0c52 0xe640508221047a 0xc7403c81e70336) (w 0x3443c1406d827e 0x1b406c80e9029a 0xb40e680dd05e2 0x5c292801903e6)))) (q (q (q (w 0x15c3c14019800a 0x6dc19a81190d12 0x222202bc66905e2 0x1b6110823d0c52) (w 0x1e453c80fb00ae 0x66c09f831d0006 0x3a406b878280af 0x73400c805701b2)) (q (w 0xbc40f980dd005a 0x5c2928025000a 0x118c04b8aba800b 0x145429785330e4e) (w 0x6635f8491002e 0x23a002c0050add 0x6ac3208905029e 0x19a433d86a70772))) (q (q (w 0x10440b8402d8686 0x19202bc4d30872 0x70c1f283ed0072 0x51403484e9028e) (w 0x1c9c55d86d50206 0x134c299852f0a2a 0x25e09188d880cb 0x1b0c0c8816f01dd)) (q (w 0x14c18484d30046 0x286379803705ca 0x26b440880590fe9 0x1e0a068c13f1022) (w 0x34404b82f901c6 0x47c0ed83bb1172 0x4fc40887f5135a 0x96012852c812f)))))) (q (q (q (q (q (w 0x11e43b88a8109a5 0x34628a8abb0ace 0x20c3b180a10eb9 0x28601b851501a2) (w 0x81a06bc1df0fc5 0x9f41c240dd8df6 0x1be40eb82e70146 0x52c184830b0e56)) (q (w 0x6c011801d0ec6 0x134c24784990106 0x33c36c800101a2 0x942b48005002e) (w 0x20e06087be803b 0x1c1c36382310561 0x16c41e483c106ea 0x126424b875905ce))) (q (q (w 0xc2455b830b0922 0x45a085390296 0x1b6423c801b0046 0x33c42e84d3003a) (w 0x145400181f30106 0x942b48005002e 0x1940d486d88003 0x33c0818a4500d2)) (q (w 0x15a400280170006 0x41178565004a 0x14dc5a582188003 0x51200ec0170002) (w 0x741178103037e 0x6002800101a6 0x212a00ec1e70f91 0x594420406594fe)))) (q (q (q (w 0xb43e440699186 0x744bb88530107 0x1494001882b0ffe 0x28e0008025002e) (w 0x28a060c1e7042d 0xe406840e38d66 0xe6023843f0872 0x2ba023c1b90145)) (q (w 0xf9c0ba40af821e 0x2bc00384d3060e 0x1e42e856508c6 0x25c4dd802d0fb9) (w 0x266c1dc808e812f 0x262a057c6691022 0x134c05f80af005a 0x25c2b28b4108f2))) (q (q (w 0x1494001804701c6 0x30442e85690a2a 0x5c01280010146 0x22e405f8a6a808f) (w 0x12ea02cc11f00b2 0x1f5411e825b05be 0x2734557805103ee 0x11cc23c87d3087e)) (q (w 0x15940d58b410cb2 0x1a2428588cf094a 0x1f0430c849d0772 0x24144cd857d0afe) (w 0x1acc3ed867b1376 0x1f1c3e188e10cd2 0xc05180c1008e 0x15a400b85150a4a))))) (q (q (q (q (w 0x11e000885d004a 0x2b3c29181190301 0x12bc25986011352 0x15a446188410af2) (w 0x255204bc63f03c6 0x6ac32c80970862 0x1a8c35383b90766 0x1ffc415867b0cd2)) (q (w 0x60c292800310a6 0x11c29b800501a6 0x25e0008025002e 0x1e8a044c1e30111) (w 0xe9c1e880a3859a 0x1adc486807111a6 0x8c0448565000e 0x2154520830b05ce))) (q (q (w 0x6f40f5809706ee 0x4fc42e80250a2a 0x14d400280d30002 0x15a044c017008e) (w 0x12940d586591236 0x15fc1dc850b1186 0x214c33d899b0afa 0x8642b2882b0cd2)) (q (w 0x217401285690a4a 0x5c02385370002 0x299c3f740578112 0x125c27485b101f2) (w 0x15f204bcabb0922 0x25c00386b70446 0x4740dc834300b2 0xddc52082e30c6a)))) (q (q (q (w 0x11c29a808900ae 0x1494000813f10ba 0x15a400280170a2a 0xdfc06e4001804a) (w 0xf9c26488d10d7a 0x123c01c84cd07ca 0x14cc28a885d1576 0x13a408680931082)) (q (w 0x14940018abb0922 0x14cc01b85690a2a 0x217400c8959003a 0x9400b80050002) (w 0x1a440298306800f 0xb9428a856508c6 0x1a00cc53310ba 0x400b80190d66))) (q (q (w 0x91431b4007800a 0x14c36087530e12 0x11e426980d5018e 0xca427483ab0752) (w 0x159408888a11682 0x145400180070142 0xdc0128569002e 0x14000885d05ca)) (q (w 0x18dc2c88206800f 0x1b3435e87530df6 0xdbc0c4837d01de 0x234418384d30046) (w 0x217400380d30a6e 0x14000803705ca 0x600b85150006 0x20aa002c0f909cd))))))) (q (q (q (q (q (q (w 0x1ffa003c8150336 0xd440a40178006 0x1a8a00cc8531056 0xe62178025893e) (w 0x18da023c6890391 0x814366859105fe 0x14e2698309060e 0x15e11b8099009d)) (q (w 0x147a02cc00109cd 0x20ac40a87b105e2 0x1ec2003c00700b2 0x40038089950e) (w 0x2ac48d84ce800f 0x3a43bb409794da 0x8ec423809701b2 0xbc427380f9036e))) (q (q (w 0xc37680171056 0x23bc072803e812f 0x2ab41c1403f8306 0xfc3e485370032) (w 0x205404b85251056 0x6600186ed002e 0x1ddc17a891f1091 0x78c0ae807300d6)) (q (w 0x1f8c0f180691286 0x139c07c8111108e 0x25e0b9819e807f 0x1ddc17a891b0ae5) (w 0x574028807300d6 0x211c0f180690862 0x19740af869c8133 0x14dc429867b0143)))) (q (q (q (w 0x94404c80e50f92 0x3e408887e303c6 0xfc292884700b2 0x6400b80030dda) (w 0x20540008063000e 0x1fd408187be800f 0xbc445c8035002f 0x139c4a180f91072)) (q (w 0x1c00f86b30d6e 0x241c41a40198002 0x52c0af801b0076 0x32c0e5869d09a6) (w 0x77432e85350a56 0x14943d7883b0cf6 0x6e272803d07aa 0x11c45c8209002d))) (q (q (w 0x139c07c801b05e2 0x400c85250d66 0x5e00f800700c6 0x139c00cc1030135) (w 0x1c00080170f5a 0x6c4cf81dc802f 0x66c35987af1076 0x643d6401b89ce)) (q (w 0x400b84e70036 0x1a00bc00700c6 0x400b8a871202 0x1dbc04b87e6802f) (w 0x6e521843e8033 0x1cc02880ab0032 0x6607c815d00d6 0x14400c801b04a5))))) (q (q (q (q (w 0x204200cc0f902ba 0x6e00187fd02da 0x25a400fc5eb0b49 0x20e401a898a807f) (w 0x16600188df0d6e 0xbc419c823b0f09 0x3a435b88390cd2 0x237c00d805901b2)) (q (w 0x6e27380f90006 0x201448f82551011 0x89429f854f00ee 0x16640887dd03c6) (w 0x1de3f3891f0fd9 0x103c4b4801f1111 0x266443686610426 0x58408a401f87c2))) (q (q (w 0x1aaa04bc34503c6 0x1dc2078213007e 0x7c32e80970fce 0xf8402c83450156) (w 0x134426784e5017e 0x3e400d831d0222 0x1acc00183b709ce 0x40318007002e)) (q (w 0xc6a00dc00700b6 0x197407c82b90356 0x204427386690cf6 0x1e0a01fc0030ffa) (w 0x1b443640598476 0x4fc41d80790ae2 0xfc01a883880db 0xfc055806d0d6e)))) (q (q (q (w 0xedc27380f90a4a 0x18c00386b30036 0xc00b88df0002 0x20ec02c8570806b) (w 0x22b40c581b880b3 0x36407480590cba 0xfc27380f9006a 0x6c292800311be)) (q (w 0x400380170d66 0x8240f18020806b 0x62010c8110fba 0x3ec269840d02e2) (w 0xd1442e80ab003e 0xc29280f90042 0x229a00cc99103c6 0x14ac0358177020e))) (q (q (w 0x134c3ed878308f2 0x2fc07280d901d2 0xd1442e89910032 0xc29280f90042) (w 0x10340bb80a48033 0x1f043f385350a56 0xd1442e80ab012e 0x15a00fc67b11f6)) (q (w 0x1e144b6815f00d6 0x36407486b701f2 0x6432e88ad003e 0x44c272840b0042) (w 0x139c07c8111021a 0xc1db8035063a 0x18c00380170d66 0x16c00d85250002)))))) (q (q (q (q (q (w 0x18c2964007800e 0xdd41018304802f 0x6e06787b08033 0xc2434685910c6d) (w 0x8c0fa401f860e 0xf541838309003e 0x24fc54986a8803f 0x35c1dd8a730376)) (q (w 0xb8c41587c90fc6 0x14a43d88103003e 0x13440318003130e 0x427380f909a6) (w 0x6e00380170036 0x6c3d881030431 0x4272800109ce 0x240200dc0010112))) (q (q (w 0x7e003801b019e 0x14c1b486cb0f6d 0x1344292885d060e 0x240400d40218f7e) (w 0x139c0818b4a806b 0x266453f8888807f 0x6c01f803480af 0x94404740358002)) (q (w 0x8202cc553007f 0x43400f830706f2 0xf401a8a8705ca 0x400d84e709ca) (w 0x194424401b800e 0x10443618727123e 0x2174205840f081a 0x1ffc4a4884109ca)))) (q (q (q (w 0x400188bd1056 0x7406a80c7017e 0x5c00d800701a6 0x22d43398636803f) (w 0x1c9c267891f00fe 0x1ffc1218841081a 0x139c36180f909ca 0xc00f82e5006e)) (q (w 0x31c05f885d0002 0x1c069801d01aa 0x20a00fc0170036 0x1ffc41588530516) (w 0xec0474021803a 0x74429884b0516 0x90c420840f0f92 0x139c07c87ff09ca))) (q (q (w 0x2fc069801d003e 0x1c03180010006 0x241200ec01b002e 0x11342f684af0c02) (w 0xf84269401f88a2 0x11c1388669003e 0x23f200fc50b00fa 0x7c01c893f0bda)) (q (w 0x132c03e80ab01ee 0x7ac00188bd09c2 0x7e33d882b0cd2 0x255429286591511) (w 0x11c00f803589a2 0x20ac429867b000a 0x1600187ff117a 0x1a433d84310069))))) (q (q (q (q (w 0x139c07c804710a6 0x60c3ff80051056 0x1600188bd0042 0x8c140805315bd) (w 0x234418384d109a6 0xb9401b84e7021a 0xc00e8977000a 0x1c17e80630002)) (q (w 0x1600d885d002e 0x22b42e182390159 0x154c32c85eb0b16 0x2bac040401d8cca) (w 0x299c3ea401f8aa6 0x1f3400a840f05f2 0x574039898b003e 0x6e41a18a79008e))) (q (q (w 0xc08b80c10486 0x5606980bf01f2 0x20443ee80590f85 0x154c01f87e6803f) (w 0xd605684868043 0x7c438d839f1221 0xdc14f8034806f 0x1fbc00e87ed0032)) (q (w 0x103c2a982e500b2 0x1b24205898b0042 0xf406a86c10e12 0x7c12180c710ba) (w 0x2fc07c80030d66 0x139400a8111013e 0x400284e7002e 0x6c031800701a6)))) (q (q (q (w 0x1c00280d3042e 0xf4435b80a2802b 0xaa4038871b035a 0x1fc01186c90d86) (w 0xba4173830b0992 0x30452083770a56 0x4fc42e81bd03d6 0x6626984d1007a)) (q (w 0x21b200fc11d0009 0x8609f89ad14e2 0x84049802d105d 0x1f3407c84d10a4a) (w 0x8626885250126 0x1b2a016c0571075 0x217426485db06d2 0x7441a40358a4a))) (q (q (w 0x196443f401d9242 0xcdc4ba8a670356 0xde33d86690686 0xb8c01b801d0f8d) (w 0x42c364874b0c6e 0x2d0428b802d006a 0x103c20683e507ce 0x4fc42e80210862)) (q (w 0x149401e840b01f2 0x7626984d108f2 0x104c1a18a6710cd 0x1b0c049874d105e) (w 0xba4185807f0046 0x29041bb852b05c6 0x217400c801f003a 0x1394359803d01f2)))))))) (q (q (q (w 0x5c00d800109ce 0x134423c852500c6 0x1c002801509a6 0x8c1ba8ade8033) (w 0x434468830700a6 0x1344269801905ca 0x139401e86b3002a 0x1c42e800509ce)) (q (w 0x299a000c0010006 0xa9c0f8400385e2 0x1e2c2f68802800b 0x561f38af8800f) (w 0x6606180cd0d99 0x1e1ef80070edd 0x200dc281040d 0xa3c344400184f6))) (q (q (w 0x76334833504b6 0x7e25983f70899 0x15fa010c20f0c41 0x19ec41686990902) (w 0x258c310805e8047 0x98c159815f0626 0x84c03e85ef04be 0xd61248a8e805b)) (w 0x16ca01bc0cb09a5 0x4a01cc61b045a 0x1ec5410aa2 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,8523224525002711048342),(2,10847144917140509089798),(3,490279570148915054280358805576),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,2150158272886700121074969509773318),(11,224),(12,15089819494548301324294),(13,10773348932546904498180),(14,467996952189886081485147242632),(15,68010047270111171421732997),(16,9335097462319832473769),(17,9335151504965538381984),(18,137455463948487),(20,574473094970082798742581878982),(22,76473007604735746594119833),(24,896324638145159302),(26,4665409825786960047547857780129925),(27,46733807820825),(28,4169432591651031146543),(29,16980435119),(30,1013431426018943123),(33,76472970819353783790280885),(34,118761685328007),(36,7969961824273598365831),(37,1108004270019068039),(38,1040451924943102153),(47,12483674284),(50,8449500599101850173504),(55,761188611106349120),(61,702612125109452825),(69,1139531664151330880),(70,1139536614570983478),(74,16778715308),(80,1139548159443640494),(86,139100905914525),(88,1013398437112971292),(89,9335065924469734768692),(92,118761685426323),(94,981902380739747991),(98,1139510773431034014),(117,990909029500002437),(121,604181237950603220591672991878),(144,9076811512392851906713),(147,1013428126947401881),(157,963870386419859607),(158,9335065929974743187604),(160,722988418703555085364703068164),(175,139100905971886),(180,135251608567967),(181,1040457421158785193),(188,1126020867819806867),(194,1139534415615606848),(195,1139537713949147248),(197,1139514621923090613),(199,828762948696899734),(201,8412697195593711812805),(202,8043748802220925706372),(203,837758051981418645),(213,9335178535359059845294),(215,1013429776953188487),(216,1013429776952729733),(227,1040433780048076967),(232,557128331938315728690770149416),(233,819702965635383321),(234,76473782561670766584889553),(247,9003051565391419875492),(252,139104731586767),(254,16980435151),(270,1139534414273028249),(277,463926292795170823),(279,1245208),(281,9335065932723051692134),(287,8560329707622726180999),(291,1490998),(294,1376296),(295,12147236892),(307,810731503327289365),(314,103915929854108),(325,1139532208202579996),(368,105015240130704),(384,16980041900),(392,846777897163456660),(393,8449455565305607004329),(414,855784546461073558),(432,139099764162614),(459,138551150149788),(461,486445941139071012),(491,1013428127148531847),(492,108311694327940),(493,109411205955716),(494,116008275722372),(503,25390246441303524251942918),(515,1067478469435760772),(516,1026937276964839556),(525,1044962122311262409),(529,1139545411805610156),(531,972895730904801415),(533,1035945575865450695),(534,1035941177416278150),(545,120410953269398),(561,15053020595190753755202),(563,112709740839044),(565,113809252466820),(567,120406322233476),(578,130307430523052),(602,7969916788280344584325),(620,990910679573102740),(623,9335079442972849905812),(632,118761685827734),(635,1013428127551529110),(644,66498890031625530464845957),(682,1139528917520589001),(695,1474612),(720,73753035317191152250495140),(727,139104194322604),(733,972895731106570441),(735,1071984270166999238),(738,1071984270166769830),(741,508966138433806372),(742,59380540940324),(746,15435898953),(751,15301681193),(752,139092516323358),(767,138554371768492),(771,4612194982366664212548),(779,130307430383788),(783,1013428127148458119),(788,463926292795432998),(831,1139544860908814523),(836,12819292332),(847,139104060407996),(848,382838957366747161),(862,1751936540138848260),(863,47833453879321),(865,1787965337157812228),(871,75566866777478066511241399),(887,824256599887757462),(895,1319612968828518444),(899,3186983),(915,119688268305299409180672066),(955,80273342496832),(962,80273342496880),(1020,9334876759545986883717),(1035,9335178535360200933549),(1037,139104663273524),(1046,9335178535359596953804),(1055,9335079445721628975252),(1066,46733808017437),(1068,1139545958138691742),(1069,391848905400557599),(1071,6715425552341693636639),(1094,74357424381469331744735432),(1097,126456051867702),(1098,118761685926086),(1099,382835107532316694),(1100,125356406022196),(1101,391843406298685460),(1102,1949907),(1103,34088551882774),(1105,139104060408021),(1106,118761685434515),(1108,689132664120836148),(1110,139104597278908),(1111,8302025742199402438809),(1119,1040449725718405270),(1120,73752777004220180550230217),(1123,139104597409980),(1124,1031445275377049801),(1125,8117540287063462060180),(1131,855785096552530070),(1133,125356540239926),(1137,125354526973976),(1139,139102516584605),(1140,8781695141206178586793),(1146,1139534415481462938),(1148,1013428677374107801),(1151,139104060407987),(1154,16980558062),(1159,76473561146694288360972484),(1163,50583239565341),(1165,1026930671908069440),(1169,9002857885867559002276),(1171,382836208453320729),(1172,4058752127206357917734),(1173,851279847052804124),(1174,9224362949183414722717),(1175,990912328638914717),(1180,15302459497),(1183,1040423327438913576),(1184,9335025395928627650713),(1186,1108009217821417622),(1188,68009493773195773224362132),(1189,15435898981),(1192,1108005919353659590),(1193,454910296507981849),(1194,1026930671908028436),(1195,9335065929974206242976),(1197,105014636109975),(1198,963880278937100359),(1199,56630687899670),(1200,73753035317191151377784965),(1203,4169432575156343218193),(1205,8523224525002509566087),(1206,819742001116930071),(1208,8449437547608159715461),(1212,33249297426095923599286281),(1216,5132068673496735087521097938804946),(1221,2064449),(1222,13422633001),(1223,9335079445721628975314),(1226,137455463784607),(1229,16980558014),(1235,16980304062),(1236,119860593524800),(1237,139103657713870),(1240,968356937307963422),(1241,1044962120431952038),(1245,16980041887),(1248,9335178535360132718612),(1250,1013430876867518665),(1253,486445941273698372),(1256,3837283095438648746009),(1265,75566645344482791060209831),(1267,7969961829224622252167),(1273,74357498235999620187865238),(1274,119860593524848),(1276,137455464136910),(1278,65289669010057028514799751),(1279,1040450275608019076),(1283,1013428677307343008),(1287,3837377677628094857224),(1289,9076770979996205768857),(1290,125355600715816),(1292,7785431306752970793092),(1296,92366023761960),(1297,9076770979996407218326),(1299,8449622216635707965641),(1301,1013430876934627529),(1303,9003002018649834406021),(1304,238708374383042582),(1306,46733808017433),(1307,8117540287063193264261),(1308,9076811512392851857431),(1311,69218973103236599478550661),(1312,382841706011574301),(1315,1040450275608510671),(1316,32989040254996),(1317,9003002018649833898131),(1322,120960977617050),(1323,14027448510),(1326,1108005919353659542),(1327,70126220762173494038659208),(1329,1139534415213011140),(1330,139104060448981),(1332,1139540462862327995),(1342,1139514621720789020),(1343,1040457421293019305),(1350,238707824627228694),(1353,16040902799),(1357,14831755284),(1376,47832447107091),(1385,118211594469526),(1387,9335178535359059951789),(1388,391848903789715464),(1389,262463237744553761983627837444),(1390,1071983720276615337),(1393,4058752127205888016406),(1394,16980492503),(1396,118761685704851),(1398,391848903789715476),(1403,2064497),(1406,391847256133115929),(1409,139625333820366856),(1410,382835107062530056),(1413,9335065929974877429893),(1416,56630687752199),(1420,454896551270432809),(1445,4362518558),(1454,1013431426018943040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1959225 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x51a01fc2c10159 0x2c40e8404780aa 0x972029c0bf04ce 0x169202bc20f0b42) (w 0x8fa02cc6390c8a 0xb7402f405b8bde 0xe9444f406385be 0x154c05688ac80d3)) (q (w 0x1b630888c680d7 0x5a200ac3d30029 0x266c1de815f00da 0x1c62ef8a1480db) (w 0x21d2039c98d1009 0x170203bc87b0bb2 0x179444340798c4a 0x8540f7407f9016))) (q (q (w 0x6c350408187fa 0x174c43f401b924e 0x179442840839106 0x23e2f188508113) (w 0x199402f81c700f1 0x24e1fa890e80f3 0xbec32b84c71352 0x1ddc010841b00f2)) (q (w 0x16c332858b0102 0x174c424884b0cb2 0x210433d88510bb2 0x172404487ff011e) (w 0x183c4e0405b8002 0x2261b183948103 0x2902047c1d50d31 0x13fc026409785ca)))) (q (q (q (w 0x26627d8b0a809b 0x122001c33f0005 0x19ac4f940498a06 0xb61a2802c8137) (w 0x31204fc66301e5 0xec0d540a385e2 0x134429280a59336 0x78c50340ab8cf6)) (q (w 0x2be23480bc815b 0x9d44cd8363077d 0x2f601d815e8163 0x3062e985d7101d) (w 0x31640385e510f5 0x1ce4c68a2100e5 0x31e4fa853f0119 0x15f2068c6b900b5))) (q (q (w 0x14fc05240d58a7e 0x34406286b713ea 0x16c33d86650836 0x30403f858b0126) (w 0x1c432c85c900e6 0xf3444b40738002 0xf0c193407f8d42 0x57c33f805e8127)) (q (w 0x252c04140a58cba 0x176457687f28107 0x1adc44140c18002 0x447189bb0182) (w 0x1fc44c40c180b6 0x2aa03fc1090002 0x236c03f865d0cca 0x20c02d88e30182))))) (q (q (q (q (w 0x93c44c407f8002 0x238c03f80cf0196 0x266a03fc00100b6 0x1dc4a481eb05c2) (w 0x16c10f802f0d72 0x297c130828d0cda 0x8f449c807d0b92 0x403f83430106)) (q (w 0xf6c003402f80e6 0xc3fc81190246 0x24e42188073005e 0x1fc00080830b56) (w 0x2b4119857c800f 0x1fca017c50b03c6 0x1dc35b802f10be 0x24e404185ab0d72))) (q (q (w 0x16c000800700fe 0x7f41198042800f 0x34403b850b0d6e 0x20c2d5805b000e) (w 0x1e000893900fe 0xbe32982f700f1 0x10e35b86b910f5 0x2bc19e407780b6)) (q (w 0x1a2417b86cf018e 0x8f40108079093e 0x19642c58a7f15ba 0x6aa03ec67b063a) (w 0x19644cd83b91536 0x1fe00386690cf6 0x175403f80d300a5 0x138435b882700fa)))) (q (q (q (w 0x42e4805b0996 0x1dc00380730496 0x216c4ca87f280a7 0x162c332802100f2) (w 0x1c03980010b92 0x1adc41c88270cf6 0x24a03ec05300b6 0x20e17286a10212)) (q (w 0x78c05680d513e9 0x1a43f940938a16 0x20c3de809312da 0x1dc00386590102) (w 0x14c41c88270cf6 0x403e85d510d6 0x1f62029c05b0d6e 0x14c0698267043a))) (q (q (w 0x209c03e85d510d6 0x16c00080770d6e 0xc4c1a287bc80a7 0xf8403c80370712) (w 0x17242c5816b0042 0x93c00380730002 0xde02d86b700a6 0x72c03f889b1125)) (q (w 0x21ac01687bd0196 0x1adc12780370baa 0x16c039800700a6 0x205c45140018002) (w 0x23fa003c65b0cf6 0xb632786551302 0xffc008801307b1 0x12fc4964037880a)))))) (q (q (q (q (q (w 0xe52029c5590cfa 0xe6c58c405b86ca 0x8a4194406983fe 0xefa039c10905ca) (w 0x18a203bc27104e6 0x32452440798452 0xe41758ada80fb 0x8041948ac11622)) (q (w 0x42411485870b9a 0x18644bc81488073 0x1fe2d78103037e 0x20640780691105) (w 0x1adc3ff80691091 0x137a034c0710102 0x2062a585071152 0x1e40a28ac107dd))) (q (q (w 0x1e611581090452 0x16bc56c861912f1 0x165403c88391696 0x1e600085870b9a) (w 0x1e4041c03b110d 0x93c04087bd0396 0x203c4288883014a 0x1c40038001104e)) (q (w 0x1a433d882d08e6 0x196c2a588ad06d2 0x1e600b8a650c0a 0x152c28380ed09bd) (w 0x20ac03f85e08103 0x21342e581fb0072 0x2043d8808b107a 0x1ffc424881514fa)))) (q (q (q (w 0x1c03480790d6e 0x22b41b48a650c0a 0x5c038865b0a96 0x22bc4a0805a8073) (w 0x152c45684bf14aa 0x26a202dc5070cb6 0x1c64fa80698d6e 0x221c03cc40f0d7d)) (q (w 0x1ef4435805f0076 0x2540e9407f818e 0x17c01d884b081e 0x1fc35b87b11082) (w 0x16c51383650cf6 0x183c03884bf14aa 0x299445680070072 0xee00b854b0cb6))) (q (q (w 0x2344438073104d 0x222039c80f0f7a 0x127452b889d115e 0x141c2be857903ce) (w 0x257444e8a2680ff 0x1cc0af86bf0c4e 0x13843de808d110e 0x22b4003807f03fa)) (q (w 0x2102039c54b0cb6 0x1864207889d144e 0x8a40848ae30d7e 0x1ffc3d8882b0ba6) (w 0x1cc35b80951096 0x22b400381fd00fe 0x5c2a5865b0cf6 0x2c201cc0390076))))) (q (q (q (q (w 0x137c4c780e70c8e 0x23c456850711f2 0x235c2a5865b0cf6 0x39c0a681570112) (w 0x20401684df0b06 0x23c00388ad0a0e 0xb62a5865b0cf6 0x2fc26e86471335)) (q (w 0x196c57e8a49073a 0x22b41b4856f0077 0x19ec2a5882d0906 0xb41178a650cb6) (w 0x25740414073802e 0x2fc41f86bf0a0a 0x21443ec81cb028a 0x22a040c10909c2))) (q (q (w 0x20fc282884112be 0x6f401140838a96 0x196c04180bf028a 0x2040af40238a96) (w 0x1cc47380230d6e 0x196c2a588ad0212 0x8e00b802d045e 0x152c00383011071)) (q (w 0xd82016c0170046 0x1adc0164073800e 0x8c00b854b00e6 0x19c048804e8047) (w 0x10ac02f846f046e 0x15fc33284050976 0x66409d885909ba 0x19ec0298179033a)))) (q (q (q (w 0x1c02d8a650c1e 0x12fc52a8365144e 0xb632d854b115a 0x1384443895d0d7d) (w 0x22c03c8840809f 0x1adc05e804e80a7 0xc74016839500a6 0x29541b2803909c2)) (q (w 0x289c117865b115a 0x183c038805b097e 0x152c0038a650046 0x254123402d802e) (w 0x1c33d802d0073 0xea016c0170a96 0x16e413804f07f2 0x1afc1fc840f1081))) (q (q (w 0x1adc40a884b0076 0x7f4011836900b6 0x22b4016807f045e 0x5c2a580070cb6) (w 0xee2828a2a8047 0x8c02786b700a5 0x22b403f822f03fa 0xb401d80070cb6)) (q (w 0x19ec01c80170a96 0x1e00b854b000e 0x51a011c0b501e9 0x1adc438402d817e) (w 0x400380399086 0xee12089b2800f 0x3d2027c0651055 0x13fc2774053816e))))))) (q (q (q (q (q (q (w 0xcfc00e831080b7 0x76178823d0422 0x17e25e84fb09dd 0x602032c63f09dd) (w 0x6cc05d83650332 0xa5c0cb803280cf 0x111c1ed8273053a 0x13bc02586170882)) (q (w 0x1a7434f86390cb2 0xce05d81b300ce 0x1ce234846d0975 0x19f40398a27011d) (w 0x1ce32d84bf0a7e 0x11ba03cc6b710e5 0x111452e80590436 0x1661eb84f10882))) (q (q (w 0x16403fc0791089 0x5f42bc8007011e 0x77c0bf83950366 0x1a7434c829b0afa) (w 0x11b425d867d0a7e 0x15e42be81e508d2 0x23d403f40598a7e 0x1fa02cc00700b2)) (q (w 0x18fc29181b309e6 0x19f400380590c72 0x297202cc53f0afa 0x18fc29180790066) (w 0x4234882d0c72 0x23d403c40818cfa 0x20432c869d0332 0x12e40f680010cfa)))) (q (q (q (w 0x16429f857d0af2 0xe5418681628103 0x2b5c1b285a5032e 0x1114223869d011e) (w 0x13c431c86450882 0x130c47a803309e6 0x15e402c867d08d2 0x1e429f857d03ce)) (q (w 0x2112019c0010102 0x1344d540798002 0xce236803300f2 0x604278800f0859) (w 0x10b203cc36500ce 0x18e444640818096 0x1fa03cc0790d3a 0x9cc21140018002))) (q (q (w 0x19c0c0869d0d3e 0x1e43358a5d0176 0x426188f500cf 0x11b401984bb03d2) (w 0x15f42bc867d08d2 0x19a000c0590a7e 0x15f433e846908da 0x23d426180590a7e)) (q (w 0xcc0f484ba8067 0x15e42be846908da 0x1c43740338a7e 0x7ac03cc07300cf) (w 0x429f85790afa 0xe240cb40838066 0x12fc09e881d0a46 0x19c29f867d000e))))) (q (q (q (q (w 0x16433e881b0d3a 0x4019853f0afa 0x1f3c0818a3080cf 0x2263f487b310de) (w 0x4f451780530a45 0xbf4044865b097e 0x20c03c81e900ce 0x15f40de85790cfa)) (q (w 0xcc00080590a7e 0x12e403980388067 0x429f85790066 0x73c0e287988003) (w 0x1f8c0e1879c8067 0x106427740338066 0x14e1f289ca8073 0x281a01cc4ff0071))) (q (q (w 0x19442e3405989fe 0x13ba033c66b09de 0x192039c3db07ba 0x199c02d40658c72) (w 0x188c21285be80b7 0x1f61c0807c80f3 0x20e324865509dd 0x2c12044c20d04b5)) (q (w 0x198c26b408b80c2 0x11ac2378068811b 0x127c278406988ce 0x155c2a2800c811f) (w 0x24e030814a8123 0x198c26080e109b5 0x65420c800c814b 0x2b60da85808157)))) (q (q (q (w 0x1ca057c0ab09e9 0x2de4ff81310256 0x2f633781331289 0x2252060c66f1425) (w 0x31624e849b113a 0x148a03ac0751431 0x148a018c4d70062 0x1a044fc40c78c76)) (q (w 0x6ac16089048193 0x15ea068c67b0d4e 0x17ac01040d383d2 0x131409b40218b16) (w 0x35633384ef09e2 0x2142034c0690f09 0x6aa06bcaf71316 0x2b940c289a70c4a))) (q (q (w 0x1adc35a884703fa 0x8cc06840d98cf6 0x364428804303fa 0x19b4003807f0b56) (w 0x2512021c0d70cc2 0x1419440dd8cce 0x19640684005864e 0x141446040e18aa6)) (q (w 0x3962ee8a0e81c7 0x1b205bc66b016d 0x2c41cb406d8cba 0x29c15b809c8163) (w 0x34034409d8152 0x154c1c881a2814f 0x39e06f8a4a8153 0x192076c0c50b01)))))) (q (q (q (q (q (w 0x153451b40818102 0x140408d88a481df 0x3de20e845281e7 0x136207dc1bd0af9) (w 0x18fc04040ff8802 0x40e2f389d08103 0x2c0a023c105008d 0x11b4064405d80ba)) (q (w 0x1f6406587bc8193 0x36606c8af6820f 0x4262b780431091 0x1dda085c54901fd) (w 0x43633180a5145e 0x512087c5491195 0x17c422a4111820e 0x42c2848027083e))) (q (q (w 0xfec27f84b30a92 0x4d40968068804f 0x43e282810e8217 0x2102089c4030019) (w 0x1ec4424884312a6 0x3404880fe822b 0x27fc09280688123 0x3fc08d89fe81ff)) (q (w 0x14945ae807a81ff 0x150400880a6822f 0x34a01ec551007a 0x12cc03840a7896e) (w 0x314056808e81a7 0x202047c9ab15ca 0x9631d8065004a 0x3da040c54d01cd)))) (q (q (q (w 0x322056c071035e 0xc426d40c98cce 0x39e33e85430cb6 0x18fc31d85bb13f1) (w 0x225424f890481ef 0xc642b741198cce 0x3d617e80f48237 0x15ba074c0e90add)) (q (w 0x19842b7411d8cba 0x48e109856e823f 0xd22094c2fd0699 0x248c2b7412b85fa) (w 0x4c6495856e825f 0x15ba09cc15f0add 0x25c42b7413b8316 0x27e04f856e827b))) (q (q (w 0x15ba051c0a30add 0x5ac2b740038006 0x1b6036856e8287 0x15ba058c2fd0161) (w 0x742b740a18142 0x8e17e8022803b 0x15ba052c0a50add 0x10c2b7408d811a)) (q (w 0x2a6054856e8087 0x1712086c10d0add 0x23a4325865113c6 0x1e621280790c46) (w 0x269c4d5832f09ed 0x231c0588138829b 0x2b422684090b3a 0x406a8009008a))))) (q (q (q (q (w 0x127c2578465011e 0x13fc07b806b1356 0x269c57282c10cce 0x11625780d28013) (w 0x1604022804d0191 0x19c4ad86ac80d7 0x13c420d86230bda 0x19ac27786510c9a)) (q (w 0x13f42dd4067883e 0x2544022408f897a 0x2ba2056c4ff0a12 0x7b42be40b189fe) (w 0x3bc07585790972 0x279c03484ff017a 0x2c605884ff097a 0x39c44486af110d))) (q (q (w 0x12f427f804b12a2 0x3da05ec667009a 0x12f427f80e30c72 0x271405e80708193) (w 0x1a2064c0c9017b 0x2b405a844d0082 0x18e406488bf083e 0x12cc1f9810f01c6)) (q (w 0x10625e84ff017a 0x2b621089fd1445 0x9c4148812b0069 0xac01384890bfe) (w 0x232405a806901d6 0x155402085ab0162 0x18e4056808d021e 0x12cc1f984bd01c6)))) (q (q (q (w 0x32013c0dd09fe 0x8c0d98a2f018e 0x12f427f8039128a 0xc4009402b804e) (w 0x8c07a84f709e2 0x13fc31c8643145e 0x15f2011c027097a 0x2974057402b8056)) (q (w 0x199c27f804b026e 0xc601380b1097a 0x13dc009802314b9 0x13fc00780a5016a) (w 0x28bc034400f804e 0xf5c25e84ff0c72 0x27a011c00f0062 0xac02f84bd07ae))) (q (q (w 0x13fc00780310046 0x8e0258068801f 0x36c07584bd09fe 0xf64092861e8057) (w 0x36c015863909ae 0xae25e84ff01d6 0x28dc06f86670045 0x12f427f802b001e)) (q (w 0x13641fd83d8801f 0x3c26d86390096 0x148a011c4ff097a 0x8c0098a5d0176) (w 0x136c31c863b0072 0x12f427f8027001e 0x14f40478012801f 0x16a009c00f0a92)))))))) (q (q (q (q (q (q (w 0x23c008800d07b6 0x3c29e85490026 0x153c055400f897a 0x403840118a7e) (w 0x4e27f805912ae 0x181a011c09901ad 0x42a013c8491236 0x8e33589450046)) (q (w 0x3c409b892f0121 0x29c0c9400b8016 0x136452a865f0f3a 0x2e405d808100ba) (w 0x2c05b80730fc6 0x214c03e87c90a9a 0x20ac44f839d134e 0x12f40258a470046))) (q (q (w 0x19ac4a280f909f6 0x2e0078841027e 0x8e2a4853d1351 0x12c011800b0219) (w 0x19ac25e84fb148e 0x33c07d81448017 0x13cc07c800b1086 0x29fc09440238cd6)) (q (w 0x13141ee895512d6 0x19ac08584f90caa 0x14401981488057 0x42c099801f096a) (w 0x19c27889a901f2 0x210420f84ff009a 0x2d7409881a2803f 0x10c2fa80790076)))) (q (q (q (w 0x1f24582802d010a 0x5243ce81bd037e 0x210c125806100ba 0x3e400f84310016) (w 0xb618e89b10216 0x254031832f0111 0x1a0452a817b0d4e 0x2d7404e81b10986)) (q (w 0x6f40df87c9010a 0xc744d88133026a 0x72018c12d00de 0xc40a280bf019e) (w 0x19ac02e879d00de 0x4b407c800b1086 0x9a018c31d1362 0x7f42e388530b0a))) (q (q (w 0x24fc02780310c46 0x19ac2d5802d0ffe 0x178c218800b1086 0xc740858851003e) (w 0x8c05f801c804f 0x2c421811712aa 0xf43e4401d8862 0x740218a8d0046)) (q (w 0x7c02e879d00de 0x26c4085812d01f2 0x13b42758425063a 0x42200ec7ff004e) (w 0x74030808b01ca 0x210c07c80270816 0x2bda00ec01f0016 0x4542fa80790166))))) (q (q (q (q (w 0x10c4005813f0b56 0x8e1258851003e 0x44c0c786130b3d 0xac31f86551352) (w 0x7c2188ad30886 0x210c067858b003a 0x8c02181290016 0x362013c24b027e)) (q (w 0x2bda015c8510c82 0xce42de802d95ca 0x214433580270056 0x4fc0218129003a) (w 0x362011c0230496 0x744288ad30c7e 0x9c2dc802c804f 0x1e4011402790a2))) (q (q (w 0x258402b4023804e 0xbe401783db041e 0x2bda013c58b0c82 0x255401386ef0042) (w 0x33c218809b0852 0x8600588430006 0x33c01085eb12a9 0x8c3ff893f0006)) (q (w 0xc7400f8431003a 0xe428800b1086 0x1c1c35e80fd0009 0x50c172801b0df6) (w 0x1ffc26983e107ce 0x163402385ab107a 0x14ac37b81d6800b 0xf9c26880150d86)))) (q (q (q (w 0x129c255810101fa 0x40c0a581470876 0x11c4aa800500c2 0x21042f1884d107a) (w 0x246c08f80d8800b 0x56067841f10a2 0x214c4d480870151 0x133c23187270a26)) (q (w 0x1e7425384a903d2 0x1b0c00a89670872 0x1094426883d0032 0x33c05f88410bc6) (w 0x32c3e480c3019a 0x107c4288569000a 0x2c421882b0816 0xd5c16986fe802b))) (q (q (w 0xca412b81410546 0x50c3ff82270656 0x39421d884907c2 0x33400a810500aa) (w 0x2c4218005019e 0x178c205882b109a 0x15a420f884110a2 0x2e0228578800b)) (q (w 0x46a00ac5010181 0xfc34f4019817e 0x6e2a98ae5134e 0x2e27f80010015) (w 0x1a7200ec66b03f1 0x14a00fc69b090a 0x1442340218b9e 0x8e091824c800b)))))) (q (q (q (q (q (w 0x4ec4638297025d 0x9e08e89a70d12 0x92015c4ff00d5 0x92c2f840258c72) (w 0xbe074813c805b 0x62018c0f9113d 0x4e403684d10146 0x34429280970046)) (q (w 0x41c54d40198cb2 0xb0400c8839024e 0x127c07087d9134e 0x14fc2a78ae500e2) (w 0x1fc333865901a2 0x6635b8017000e 0x215408e8139118d 0x84302801b0fb2))) (q (q (w 0x1adc4d38ae50582 0xf9400b800700fe 0x227c51c822e8037 0x2841f2839d146a) (w 0x19ec4d38ae50582 0x7411980d10c7e 0x1adc333801b110e 0x8600b800700fe)) (q (w 0x20e400a8a35045d 0x344050863f0042 0x6c443801d0466 0x19ec435801b87ca) (w 0x269c57282c10cce 0x220c00b800700fe 0x7a010c6b70032 0x7e1df807706c6)))) (q (q (q (w 0x49c0138a31045d 0x3e40da801f029a 0x13c403287d9030e 0x6f42a785530a7e) (w 0x4c00584ff0022 0x19ec43880190042 0x1adc4d38ae50582 0x6600b800700fe)) (q (w 0x24a010c2291251 0x49c0e0822f020e 0x5c01088391696 0x862eb86b70fb2) (w 0x12403a8a3f00d1 0x4441174023898a 0x13dc0de80f90046 0x21ac00984ff00b6))) (q (q (w 0x2a4c24f849d0042 0x14fc0c38071110e 0x196407080d10a9e 0x18644d3839d0cce) (w 0x1c03f86b715ca 0x19ec00d4021802e 0x269c57282c10cce 0x220c00b800700fe)) (q (w 0xb200dc0210d6e 0x153c29f8029030e 0x2c27f80110aee 0x8400d886b0026) (w 0x1fc00b88710032 0x1c2009c6b7000e 0x210a00cc54f0a7e 0x3e41178145019e))))) (q (q (q (q (w 0x18fc28081bd09f2 0x3442bc857f0142 0xb04333867b0026 0x1c03f89a715ca) (w 0x245c017401b802e 0x20c3bb801f02a6 0x1f24076802509e2 0x49c47c84271086)) (q (w 0xb0433d80f30a02 0x6c2a98525134e 0x26ac24e849f0026 0x5c003807f15ca) (w 0x149403d822e8043 0x127c009801b0aa6 0x8457289ab093a 0x6e00b800700fe))) (q (q (w 0x3442c848114d1 0x48400a80010af2 0x18fc4d3850101fe 0x199c00e801901a2) (w 0x20ac01884f8801b 0x8bc2b48003000a 0x344050863f001a 0x210c00d801d0032)) (q (w 0xe74333867b0026 0x1fc4d38ae50582 0x7a001c017000e 0xb0433d81270046) (w 0x642508119018a 0x13c40da806515ca 0x269c005801109fe 0x28c401340058056)))) (q (q (w 0x24117814d0516 0x6f40fe80f9000a 0xac00c801109e2 0x15a4001800b09fe) (w 0x5c003807f0026 0x12f408c89aa8007 0x1c03f800309f6 0x101c5324005802e)) (q (w 0x12f40028a47006e 0x298c04c800f0002 0x1c03f800309f6 0xd7002e) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h41 h44 h58 h59 h60 h64 h81 h96 h111 h120 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1959225 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4020,(R u1 Z3 1),(R u1 Z3 1)⟩,Z899,Z1756,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z270 u5 5),Z4142,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1081 21),(R u101 Z1934 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨Z518,Z1296,Z2256,Z3493⟩,⟨(R Z665 u69 69),Z1519,(R (R Z2486 u111 111) u128 128),Z3821⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4042,(R u1 Z44 1),(R u1 Z44 1)⟩,Z936,Z1800,(R Z2832 u63 63)⟩,⟨(R Z375 u136 136),(R u21 Z1130 21),(R u101 Z2000 101),(R Z3210 u128 128)⟩,⟨Z545,Z1355,(R (R Z2299 u41 41) u173 173),Z3560⟩,⟨Z720,Z1556,Z2589,Z3912⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4067 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,Z980,Z1845,(R u121 Z2934 121)⟩,⟨Z460,(R u85 Z1170 85),(R u121 Z2100 121),Z3319⟩,⟨Z566,Z1423,Z2359,Z3644⟩,⟨Z780,Z1609,Z2642,Z3940⟩⟩,⟨⟨⟨Z161,Z4100,Z161,Z161⟩,Z1040,(R u37 Z1885 37),(R u121 Z2981 121)⟩,⟨Z495,(R (R Z1232 u96 96) u120 120),Z2170,Z3412⟩,⟨Z614,(R Z1470 u157 157),Z2389,Z3747⟩,⟨Z808,Z1712,Z2663,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4026,(R u65 Z19 65),(R u65 Z19 65)⟩,Z908,Z1763,Z2766⟩,⟨⟨Z308,Z4152,Z308,Z308⟩,(R u21 Z1085 21),Z1957,(R u64 Z3161 64)⟩,⟨Z522,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2264,Z3500⟩,⟨Z681,Z1533,Z2511,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4048,(R u65 Z65 65),(R u65 Z65 65)⟩,Z945,Z1811,(R Z2855 u120 120)⟩,⟨Z405,(R u21 Z1141 21),Z2023,(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩,⟨Z550,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2335,Z3603⟩,⟨Z734,Z1565,Z2593,Z3919⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4071 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z988 u81 81),Z1863,(R u121 Z2938 121)⟩,⟨Z471,Z1188,Z2112,Z3325⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1443 u96 96) u124 124),Z2366,Z3661⟩,⟨Z788,Z1620,Z2647,(R Z3946 u96 96)⟩⟩,⟨⟨⟨Z174,Z4108,Z174,Z174⟩,(R u21 Z1048 21),(R u101 Z1891 101),(R u127 (R u121 Z3038 121) 127)⟩,⟨Z499,(R u57 Z1245 57),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3425⟩,⟨Z619,Z1500,Z2435,Z3753⟩,⟨Z818,Z1729,Z2676,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4032,(R u65 Z27 65),(R u65 Z27 65)⟩,Z923,Z1774,Z2797⟩,⟨⟨Z332,(R Z4163 u120 120),Z332,Z332⟩,(R u85 Z1106 85),(R u37 Z1969 37),(R u64 Z3174 64)⟩,⟨Z531,Z1335,(R Z2273 u124 124),Z3506⟩,⟨Z690,Z1545,Z2551,Z3870⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4056,(R u65 Z70 65),(R u65 Z70 65)⟩,Z960,Z1818,(R u57 Z2923 57)⟩,⟨(R u1 Z420 1),(R Z1154 u151 151),Z2046,(R u64 (R u60 Z3276 60) 64)⟩,⟨Z556,Z1384,Z2342,Z3612⟩,⟨(R Z748 u143 143),Z1591,(R (R Z2615 u59 59) u179 179),(R Z3925 u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z4075 u96 96) u120 120),Z141,Z141⟩,Z1001,Z1868,(R u121 Z2942 121)⟩,⟨Z477,Z1194,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3351⟩,⟨Z596,(R u21 Z1449 21),Z2370,Z3668⟩,⟨Z795,(R (R Z1627 u28 28) u160 160),Z2651,Z3952⟩⟩,⟨⟨⟨Z180,(R Z4120 u120 120),Z180,Z180⟩,(R u85 Z1060 85),(R u101 (R Z1904 u69 69) 101),Z3105⟩,⟨Z503,(R u121 Z1265 121),(R Z2218 u111 111),Z3445⟩,⟨(R Z644 u5 5),Z1507,(R u64 Z2451 64),Z3757⟩,⟨(R u21 (R u1 Z842 1) 21),Z1735,(R (R Z2695 u120 120) u124 124),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4038,(R u1 Z37 1),(R u1 Z37 1)⟩,Z927,Z1796,Z2806⟩,⟨Z343,(R u85 Z1110 85),(R u37 Z1973 37),(R Z3205 u128 128)⟩,⟨Z541,Z1339,(R u37 Z2285 37),Z3522⟩,⟨Z700,(R Z1550 u96 96),(R (R Z2565 u58 58) u178 178),Z3897⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4061 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,Z969,(R (R Z1839 u44 44) u164 164),(R u121 Z2930 121)⟩,⟨(R u65 Z441 65),(R u85 Z1166 85),Z2055,(R u64 (R u60 Z3283 60) 64)⟩,⟨Z560,Z1391,Z2353,Z3637⟩,⟨(R Z773 u111 111),(R u127 Z1597 127),Z2626,Z3933⟩⟩,⟨⟨⟨Z155,Z4086,Z155,Z155⟩,(R (R Z1015 u28 28) u148 148),(R u37 Z1875 37),(R u121 Z2977 121)⟩,⟨Z488,Z1200,Z2165,Z3372⟩,⟨Z604,(R u21 Z1461 21),Z2374,Z3742⟩,⟨Z802,(R u101 (R u65 Z1692 65) 101),(R u60 Z2658 60),(R Z3957 u120 120)⟩⟩,⟨⟨⟨Z185,Z4135,Z185,Z185⟩,Z1076,(R u37 Z1910 37),(R Z3129 u63 63)⟩,⟨Z512,(R u121 Z1277 121),(R Z2222 u111 111),Z3475⟩,⟨Z651,Z1513,(R (R Z2482 u111 111) u128 128),Z3810⟩,⟨Z894,Z1752,(R u37 (R u21 Z2716 21) 37),(R Z4009 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4021,(R u1 Z5 1),(R u1 Z5 1)⟩,Z901,Z1757,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z272 u5 5),(R Z4144 u120 120),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1082 21),(R u101 Z1937 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z519,Z1305,Z2258,Z3495⟩,⟨Z671,Z1521,(R Z2487 u128 128),Z3822⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4043,(R u1 Z45 1),(R u1 Z45 1)⟩,Z941,Z1801,(R u127 Z2849 127)⟩,⟨(R Z376 u136 136),(R u21 Z1131 21),(R Z2009 u111 111),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩,⟨Z546,Z1358,(R Z2325 u111 111),Z3598⟩,⟨Z723,Z1558,Z2590,(R Z3914 u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4068 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,Z982,Z1846,(R u121 Z2935 121)⟩,⟨Z463,(R u85 Z1171 85),(R u121 Z2102 121),Z3321⟩,⟨Z567,Z1428,Z2361,Z3645⟩,⟨Z782,(R u64 Z1610 64),Z2644,Z3943⟩⟩,⟨⟨⟨Z163,Z4105,Z163,Z163⟩,Z1041,(R u37 (R Z1888 u5 5) 37),(R u121 Z2982 121)⟩,⟨Z496,Z1235,Z2188,Z3413⟩,⟨Z615,(R u85 Z1475 85),Z2395,Z3749⟩,⟨Z810,Z1723,(R u60 Z2664 60),(R Z3966 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4027,(R u65 Z21 65),(R u65 Z21 65)⟩,Z920,Z1765,Z2777⟩,⟨⟨(R Z323 u5 5),(R Z4154 u120 120),(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1102 u150 150),Z1958,(R u64 Z3162 64)⟩,⟨Z525,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2267,Z3501⟩,⟨Z684,Z1536,(R u121 Z2516 121),Z3865⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4050 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,Z946,Z1812,(R u64 Z2868 64)⟩,⟨Z406,(R u21 Z1142 21),Z2030,(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨Z551,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2336,Z3604⟩,⟨Z736,Z1570,Z2594,Z3922⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4072 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,Z989,Z1865,(R u121 Z2939 121)⟩,⟨Z472,Z1189,Z2117,Z3326⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R Z1445 u96 96) u124 124),Z2367,Z3663⟩,⟨Z789,(R u64 Z1621 64),Z2648,Z3948⟩⟩,⟨⟨⟨Z175,(R Z4110 u120 120),Z175,Z175⟩,(R u21 Z1050 21),(R u101 Z1894 101),(R u121 Z3039 121)⟩,⟨Z500,(R u57 Z1248 57),Z2205,Z3427⟩,⟨Z621,Z1501,Z2437,Z3754⟩,⟨Z821,Z1730,Z2677,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4034,(R u65 Z32 65),(R u65 Z32 65)⟩,Z924,Z1782,Z2798⟩,⟨Z334,(R u85 Z1107 85),(R u37 Z1970 37),Z3178⟩,⟨Z532,Z1336,Z2276,Z3517⟩,⟨(R Z692 u142 142),Z1546,Z2560,Z3871⟩⟩,⟨⟨⟨Z87,Z4057,Z87,Z87⟩,Z962,Z1819,(R u57 Z2925 57)⟩,⟨(R (R Z429 u41 41) u137 137),(R u85 Z1156 85),Z2048,(R u64 (R u60 Z3277 60) 64)⟩,⟨Z557,Z1388,Z2346,Z3613⟩,⟨Z751,(R u127 Z1592 127),(R (R Z2616 u59 59) u179 179),Z3929⟩⟩,⟨⟨⟨Z149,(R Z4077 u96 96),Z149,Z149⟩,(R (R Z1011 u28 28) u148 148),Z1869,(R u121 Z2943 121)⟩,⟨Z478,Z1195,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3352⟩,⟨Z597,(R u21 Z1452 21),Z2371,Z3670⟩,⟨Z796,(R u37 (R u1 Z1666 1) 37),(R u60 Z2652 60),Z3953⟩⟩,⟨⟨⟨Z181,(R Z4129 u120 120),Z181,Z181⟩,(R u85 Z1062 85),Z1905,(R u57 Z3111 57)⟩,⟨Z505,(R u121 Z1268 121),(R Z2219 u111 111),Z3449⟩,⟨Z645,Z1510,(R (R Z2457 u44 44) u176 176),Z3765⟩,⟨(R u21 (R u1 Z847 1) 21),Z1749,(R (R Z2698 u120 120) u124 124),(R Z3977 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4039,(R u1 Z39 1),(R u1 Z39 1)⟩,Z929,Z1797,Z2813⟩,⟨(R Z349 u69 69),(R u85 Z1111 85),(R u101 Z1985 101),(R Z3206 u128 128)⟩,⟨Z542,Z1340,(R u37 Z2290 37),Z3524⟩,⟨Z702,(R Z1552 u96 96),(R (R Z2567 u58 58) u178 178),Z3900⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4063,(R u1 Z102 1),(R u1 Z102 1)⟩,Z970,(R (R Z1842 u44 44) u164 164),(R u121 Z2931 121)⟩,⟨(R u65 Z443 65),(R u85 Z1167 85),(R Z2060 u120 120),(R u64 (R Z3288 u63 63) 64)⟩,⟨Z561,Z1392,Z2354,Z3639⟩,⟨(R Z775 u111 111),(R u127 Z1598 127),Z2627,Z3934⟩⟩,⟨⟨⟨Z158,Z4090,Z158,Z158⟩,Z1036,(R u37 Z1876 37),(R u121 Z2978 121)⟩,⟨Z489,Z1201,Z2166,Z3375⟩,⟨Z606,(R u21 Z1462 21),Z2375,Z3743⟩,⟨Z804,(R u101 (R u65 Z1698 65) 101),Z2660,Z3959⟩⟩,⟨⟨⟨Z186,(R Z4137 u120 120),Z186,Z186⟩,(R u21 Z1077 21),(R u37 Z1911 37),(R u127 (R u121 Z3132 121) 127)⟩,⟨Z513,(R u121 Z1280 121),Z2250,Z3488⟩,⟨Z654,Z1514,(R Z2483 u111 111),Z3816⟩,⟨Z896,Z1753,(R u37 (R u21 Z2719 21) 37),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4022,(R u1 Z9 1),(R u1 Z9 1)⟩,Z903,Z1758,Z2753⟩,⟨⟨Z284,Z4146,Z284,Z284⟩,(R u21 Z1083 21),(R u101 Z1939 101),(R u121 Z3150 121)⟩,⟨Z520,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2260,Z3496⟩,⟨Z677,Z1524,Z2488,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4044,(R u65 Z62 65),(R u65 Z62 65)⟩,Z943,Z1808,(R u127 Z2850 127)⟩,⟨(R Z377 u136 136),(R u21 Z1133 21),Z2011,(R (R u127 Z3259 127) u128 128)⟩,⟨Z547,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2329,Z3601⟩,⟨Z724,Z1559,Z2591,Z3916⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4069 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z983 u81 81),Z1850,(R u121 Z2936 121)⟩,⟨Z466,Z1182,(R u121 Z2106 121),Z3322⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1434,Z2362,Z3647⟩,⟨Z783,Z1614,Z2645,Z3944⟩⟩,⟨⟨⟨Z164,Z4106,Z164,Z164⟩,(R u21 Z1044 21),(R u101 Z1889 101),(R u127 (R u121 Z3036 121) 127)⟩,⟨Z497,(R u57 Z1239 57),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3415⟩,⟨Z616,(R u85 Z1481 85),Z2400,Z3750⟩,⟨Z812,Z1726,(R u60 Z2665 60),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4028,(R u65 Z23 65),(R u65 Z23 65)⟩,Z921,Z1770,Z2778⟩,⟨⟨(R Z326 u5 5),(R Z4155 u120 120),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1103 85),(R u37 Z1959 37),Z3168⟩,⟨Z528,Z1325,(R Z2270 u124 124),Z3503⟩,⟨Z687,Z1543,Z2541,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4052,(R u65 Z67 65),(R u65 Z67 65)⟩,Z954,Z1814,(R u64 Z2874 64)⟩,⟨(R u1 Z408 1),(R u21 Z1143 21),Z2035,(R u127 (R Z3263 u111 111) 127)⟩,⟨Z554,Z1372,Z2340,Z3606⟩,⟨Z741,(R Z1577 u63 63),Z2610,Z3923⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4073 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,Z990,Z1866,(R u121 Z2940 121)⟩,⟨Z474,Z1190,Z2135,Z3327⟩,⟨Z592,(R (R Z1446 u96 96) u124 124),Z2368,Z3665⟩,⟨Z791,(R u64 Z1622 64),(R u60 Z2649 60),Z3949⟩⟩,⟨⟨⟨Z176,Z4112,Z176,Z176⟩,(R u21 Z1057 21),(R u101 Z1895 101),(R u121 Z3040 121)⟩,⟨Z501,(R u57 Z1251 57),Z2211,Z3428⟩,⟨Z622,Z1503,(R u64 Z2438 64),Z3755⟩,⟨(R Z824 u96 96),Z1732,Z2683,Z3973⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4035 u96 96),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z925,Z1785,(R Z2801 u120 120)⟩,⟨Z335,(R u85 Z1108 85),(R u37 Z1971 37),(R (R Z3183 u58 58) u190 190)⟩,⟨Z533,Z1337,(R u37 Z2278 37),Z3519⟩,⟨(R Z695 u142 142),(R Z1547 u96 96),(R (R Z2562 u58 58) u178 178),Z3872⟩⟩,⟨⟨⟨Z88,Z4058,Z88,Z88⟩,Z967,Z1822,(R u57 Z2927 57)⟩,⟨(R u65 Z434 65),(R u85 Z1157 85),Z2050,(R u64 (R u60 Z3281 60) 64)⟩,⟨Z558,Z1389,Z2347,Z3632⟩,⟨Z756,(R u127 Z1595 127),(R (R Z2618 u59 59) u179 179),Z3931⟩⟩,⟨⟨⟨Z150,Z4080,Z150,Z150⟩,(R (R Z1013 u28 28) u148 148),Z1870,(R u121 Z2944 121)⟩,⟨Z479,Z1196,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3353⟩,⟨Z602,(R u21 Z1456 21),Z2372,Z3689⟩,⟨Z800,(R u37 (R u1 Z1672 1) 37),(R u60 Z2655 60),Z3954⟩⟩,⟨⟨⟨Z182,Z4133,Z182,Z182⟩,(R u85 Z1066 85),(R u37 Z1906 37),(R u57 Z3112 57)⟩,⟨Z506,(R u121 Z1271 121),Z2220,Z3470⟩,⟨Z647,Z1511,Z2474,Z3773⟩,⟨(R u21 (R u1 Z849 1) 21),Z1750,(R (R Z2699 u120 120) u124 124),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4040,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z932 u81 81),Z1798,(R Z2827 u63 63)⟩,⟨(R Z352 u69 69),(R u85 Z1112 85),(R u101 Z1987 101),(R Z3207 u128 128)⟩,⟨Z543,Z1341,(R u37 Z2291 37),Z3553⟩,⟨Z703,Z1553,Z2579,(R Z3903 u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4065 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,Z971,(R (R Z1843 u44 44) u164 164),(R u121 Z2932 121)⟩,⟨(R u65 Z447 65),(R u85 Z1168 85),(R u121 Z2093 121),Z3317⟩,⟨Z563,Z1393,Z2356,Z3641⟩,⟨Z777,(R u127 Z1599 127),Z2639,(R Z3936 u120 120)⟩⟩,⟨⟨⟨Z159,(R Z4095 u120 120),Z159,Z159⟩,Z1038,(R u37 Z1879 37),(R u121 Z2979 121)⟩,⟨Z491,Z1214,Z2168,Z3385⟩,⟨Z612,(R u21 Z1464 21),Z2383,Z3745⟩,⟨Z805,(R u101 (R u65 Z1703 65) 101),(R u60 Z2661 60),Z3963⟩⟩,⟨⟨⟨Z187,Z4139,Z187,Z187⟩,(R u21 Z1078 21),(R u37 Z1912 37),(R u121 Z3137 121)⟩,⟨Z515,Z1288,Z2251,Z3489⟩,⟨Z657,Z1517,(R (R Z2484 u111 111) u128 128),Z3817⟩,⟨Z897,Z1754,(R u37 (R u21 Z2720 21) 37),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4025,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z906,Z1761,Z2764⟩,⟨⟨Z288,(R Z4150 u120 120),Z288,Z288⟩,(R u21 Z1084 21),(R u101 Z1941 101),Z3158⟩,⟨Z521,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2262,Z3498⟩,⟨Z678,Z1532,(R u57 Z2490 57),Z3825⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4046 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,Z944,Z1809,(R u127 Z2852 127)⟩,⟨Z401,(R u21 Z1140 21),Z2017,(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩,⟨Z548,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2330,Z3602⟩,⟨Z725,Z1561,Z2592,Z3918⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4070 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z985 u81 81),Z1851,(R u121 Z2937 121)⟩,⟨Z469,Z1187,(R u121 Z2109 121),Z3323⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z1442 u96 96) u124 124),Z2365,Z3651⟩,⟨Z785,(R u64 Z1616 64),Z2646,Z3945⟩⟩,⟨⟨⟨Z173,Z4107,Z173,Z173⟩,(R u21 Z1046 21),(R u101 Z1890 101),(R u127 (R u121 Z3037 121) 127)⟩,⟨Z498,(R u57 Z1242 57),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3424⟩,⟨Z617,Z1496,(R Z2406 u63 63),Z3752⟩,⟨Z816,Z1727,(R u60 Z2667 60),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4030 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,Z922,Z1773,Z2796⟩,⟨⟨Z331,Z4158,Z331,Z331⟩,(R u85 Z1104 85),(R u37 Z1960 37),(R u64 Z3173 64)⟩,⟨Z530,Z1331,(R Z2272 u124 124),Z3505⟩,⟨Z689,Z1544,Z2547,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4053,(R u65 Z69 65),(R u65 Z69 65)⟩,Z959,Z1817,(R Z2882 u184 184)⟩,⟨(R u1 Z414 1),(R u21 Z1144 21),Z2042,(R u64 (R u60 Z3275 60) 64)⟩,⟨Z555,Z1373,Z2341,Z3608⟩,⟨Z744,(R Z1579 u63 63),Z2613,Z3924⟩⟩,⟨⟨⟨Z139,(R Z4074 u96 96),Z139,Z139⟩,Z992,Z1867,(R u121 Z2941 121)⟩,⟨Z475,Z1193,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3328⟩,⟨Z595,Z1447,Z2369,Z3666⟩,⟨Z794,(R u64 Z1626 64),Z2650,Z3950⟩⟩,⟨⟨⟨Z179,Z4114,Z179,Z179⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1898 101),(R u121 Z3041 121)⟩,⟨Z502,Z1256,(R Z2217 u111 111),Z3430⟩,⟨(R Z642 u5 5),Z1506,Z2439,Z3756⟩,⟨(R u21 (R u1 Z836 1) 21),Z1734,Z2689,Z3974⟩⟩⟩,⟨⟨⟨⟨Z35,Z4037,Z35,Z35⟩,Z926,Z1788,(R Z2802 u120 120)⟩,⟨Z336,(R u85 Z1109 85),(R u37 Z1972 37),Z3204⟩,⟨Z539,Z1338,(R u37 Z2284 37),Z3521⟩,⟨Z698,(R Z1549 u96 96),(R (R Z2563 u58 58) u178 178),Z3892⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4059,(R u1 Z90 1),(R u1 Z90 1)⟩,Z968,Z1825,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨(R u65 Z437 65),(R u85 Z1158 85),Z2052,(R u64 (R u60 Z3282 60) 64)⟩,⟨Z559,Z1390,Z2348,Z3635⟩,⟨(R Z772 u111 111),Z1596,(R (R Z2619 u59 59) u179 179),Z3932⟩⟩,⟨⟨⟨Z151,Z4085,Z151,Z151⟩,(R (R Z1014 u28 28) u148 148),(R u37 Z1873 37),(R u121 Z2945 121)⟩,⟨Z480,Z1199,Z2164,Z3359⟩,⟨Z603,(R u21 Z1458 21),Z2373,Z3690⟩,⟨Z801,(R u37 (R u1 Z1678 1) 37),(R u60 Z2656 60),Z3955⟩⟩,⟨⟨⟨Z184,Z4134,Z184,Z184⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1907 37),(R u57 Z3124 57)⟩,⟨Z510,(R u121 Z1274 121),(R Z2221 u111 111),Z3471⟩,⟨Z648,Z1512,Z2476,Z3774⟩,⟨Z883,Z1751,(R u37 (R u21 Z2710 21) 37),(R Z3987 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4041,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z934 u81 81),Z1799,(R Z2830 u63 63)⟩,⟨Z370,Z1129,(R u101 Z1996 101),(R Z3208 u128 128)⟩,⟨Z544,Z1353,(R u37 Z2296 37),Z3559⟩,⟨Z719,Z1554,Z2588,Z3909⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4066 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,Z972,(R (R Z1844 u44 44) u164 164),(R u121 Z2933 121)⟩,⟨Z459,(R u85 Z1169 85),(R u121 Z2096 121),Z3318⟩,⟨Z565,Z1422,Z2358,Z3642⟩,⟨Z778,(R Z1600 u96 96),Z2641,Z3938⟩⟩,⟨⟨⟨Z160,(R Z4096 u120 120),Z160,Z160⟩,Z1039,(R u37 Z1880 37),(R u121 Z2980 121)⟩,⟨Z492,Z1220,Z2169,Z3390⟩,⟨Z613,(R u21 Z1467 21),Z2387,Z3746⟩,⟨Z807,(R u101 (R u65 Z1704 65) 101),(R u60 Z2662 60),Z3964⟩⟩,⟨⟨⟨Z261,Z4141,Z261,Z261⟩,(R u21 Z1080 21),(R u37 Z1913 37),(R u121 Z3138 121)⟩,⟨Z516,Z1294,Z2254,Z3491⟩,⟨Z660,Z1518,(R (R Z2485 u111 111) u128 128),Z3820⟩,⟨Z898,Z1755,(R u101 (R u85 Z2736 85) 101),(R Z4019 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
