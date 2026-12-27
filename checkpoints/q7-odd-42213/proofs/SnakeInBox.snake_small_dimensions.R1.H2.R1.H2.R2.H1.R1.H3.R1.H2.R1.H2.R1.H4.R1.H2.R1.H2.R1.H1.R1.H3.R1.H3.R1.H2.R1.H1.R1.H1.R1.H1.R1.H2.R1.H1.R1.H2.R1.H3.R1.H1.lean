import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2613815 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 11611185293) (lf 14967070875) (lf 3490135)) (node (lf 7674566190327676371080) (lf 12685107355) (lf 141302345441441) (lf 105563585773596)) (node (lf 1253401) (lf 106115691421857) (lf 696373) (lf 139654620758136)) (node (lf 123705863938201) (lf 16040730831) (lf 3482023) (lf 123705863938201))) (node (node (lf 13221798021) (lf 12819226767) (lf 139103053766869) (lf 3178861)) (node (lf 29139004497941) (lf 106115557187741) (lf 1612349146718330950) (lf 138549740404776)) (node (lf 972865490711117960) (lf 116561924366468) (lf 141304224768237) (lf 972865490711117960)) (node (lf 12148121765) (lf 123159329751184) (lf 3309863) (lf 12148121765))) (node (node (lf 1677795335) (lf 106114751766673) (lf 53332690001999) (lf 3441023)) (node (lf 117110136316053) (lf 9298023808194401632412) (lf 8121032745) (lf 139650191573046)) (node (lf 12819112091) (lf 1477224662940811272) (lf 141304358887615) (lf 12819112091)) (node (lf 127004935774343) (lf 990910679573102740) (lf 3359031) (lf 127004935774343))) (node (node (lf 86321394720901) (lf 99517749035156) (lf 14967070935) (lf 85772107743256)) (node (lf 100615582834835) (lf 140200686117039) (lf 131407143362735) (lf 123159664394326)) (node (lf 35736342700049) (lf 14832771277) (lf 141303956119745) (lf 35736342700049)) (node (lf 8560081976655523119240) (lf 136903762043093) (lf 3424585) (lf 8560081976655523119240)))) (node (node (node (lf 9798992004) (lf 15906218125) (lf 1810525) (lf 3318163)) (node (lf 1543675923) (lf 9224227824150620029082) (lf 9445746396616225063072) (lf 126454307012636)) (node (lf 1261021641035644936) (lf 869299194305052832) (lf 140754200363224) (lf 1261021641035644936)) (node (lf 123708011454617) (lf 16040845519) (lf 3277077) (lf 123708011454617))) (node (node (lf 2617434119) (lf 1450033) (lf 139103322218709) (lf 3482023)) (node (lf 46732801155093) (lf 139100906021021) (lf 128108608413863) (lf 116560312827956)) (node (lf 12550627475) (lf 5839052807) (lf 141304224653501) (lf 12550627475)) (node (lf 1368103) (lf 14295916691) (lf 3506473) (lf 1368103))) (node (node (lf 1677860873) (lf 12550840499) (lf 69825364418639) (lf 85771570872336)) (node (lf 117110136283269) (lf 35738356211759) (lf 16712016041) (lf 126456722931776)) (node (lf 999887088542466190) (lf 647245) (lf 1153061709118554302) (lf 999887088542466190)) (node (lf 819750800968704134) (lf 188022797295638) (lf 3522871) (lf 819750800968704134))) (node (node (lf 918828891648401540) (lf 170428463505446) (lf 17114587351) (lf 105563317338136)) (node (lf 14429659287) (lf 17114325179) (lf 2056419) (lf 1835104)) (node (lf 10805813401) (lf 13758931085) (lf 1157563659344150720) (lf 10805813401)) (node (lf 163831125229612) (lf 136903762043033) (lf 3195211) (lf 163831125229612)))) (node (node (node (lf 9463472261) (lf 7449485359) (lf 53332555767885) (lf 3490145)) (node (lf 14161207443) (lf 68723839311931) (lf 15637979301) (lf 139648446742556)) (node (lf 88520954929289) (lf 1153027620231053472) (lf 140754200363224) (lf 88520954929289)) (node (lf 24741763391493) (lf 6510223439) (lf 3424537) (lf 24741763391493))) (node (node (lf 13355786375) (lf 35737416572945) (lf 139103053717709) (lf 3449251)) (node (lf 117108257235091) (lf 106115557073053) (lf 1071984270166999206) (lf 136351522422836)) (node (lf 121506572230797) (lf 118211393151111) (lf 1153060609606779068) (lf 121506572230797)) (node (lf 56628540137479) (lf 1744981) (lf 3260715) (lf 56628540137479))) (node (node (lf 92918464454791) (lf 12550824083) (lf 15101321435) (lf 105562780467216)) (node (lf 30238247673875) (lf 69823216672815) (lf 15906480301) (lf 139650862661696)) (node (lf 999903581216882830) (lf 1794255) (lf 141304359002361) (lf 999903581216882830)) (node (lf 26940786663433) (lf 119311441748167) (lf 3440961) (lf 26940786663433))) (node (node (lf 113809185431687) (lf 104465887019174) (lf 53332689952801) (lf 126454038577176)) (node (lf 12282159251) (lf 17114325167) (lf 1859763) (lf 1884262)) (node (lf 10805780625) (lf 8707854109071898083468) (lf 3227907) (lf 10805780625)) (node (lf 12483674284) (lf 136904298930329) (lf 3342667) (lf 12483674284)))) (node (node (node (lf 11074117765) (lf 16040468655) (lf 68725987057693) (lf 3408231)) (node (lf 15944596496403) (lf 68723839311917) (lf 127558517031076) (lf 116559507521576)) (node (lf 720660063086346376) (lf 5704818693) (lf 17114816731) (lf 720660063086346376)) (node (lf 11611218085) (lf 123709085573265) (lf 3178789) (lf 11611218085))) (node (node (lf 13356032135) (lf 97318524493969) (lf 9298167940976811278492) (lf 3219847)) (node (lf 99516339658901) (lf 139100905971885) (lf 1908841) (lf 126456051843126)) (node (lf 8117414157133615939732) (lf 117661570228358) (lf 210015244632158) (lf 8117414157133615939732)) (node (lf 96218610196615) (lf 990910679573217476) (lf 3309873) (lf 96218610196615))) (node (node (lf 92919001325701) (lf 1387141674136010772) (lf 140202833862863) (lf 1179664)) (node (lf 47832447000599) (lf 106115691372719) (lf 69826438291503) (lf 1736788)) (node (lf 53328528777241) (lf 6241787981) (lf 141304358969537) (lf 53328528777241)) (node (lf 10920940892388331913224) (lf 972895731106496662) (lf 3227973) (lf 10920940892388331913224))) (node (node (lf 13892706439) (lf 855784546461073558) (lf 1585320401323032608) (lf 139648178307096)) (node (lf 14429642887) (lf 1441187619047702560) (lf 991317) (lf 2031736)) (node (lf 15100813457) (lf 7449731143) (lf 3326211) (lf 15100813457)) (node (lf 11879686309) (lf 1794139) (lf 3391829) (lf 11879686309))))) (node (node (node (node (lf 1106053) (lf 15906218149) (lf 14698569883) (lf 3539287)) (node (lf 7674638247921714299016) (lf 16845873339) (lf 9445746397716005191888) (lf 116558702215196)) (node (lf 18143619768341) (lf 106115557105825) (lf 2039929) (lf 139654889193596)) (node (lf 106113677893777) (lf 14966972615) (lf 3514795) (lf 106113677893777))) (node (node (lf 7231862348606289805445) (lf 16040583343) (lf 121510733455517) (lf 3244399)) (node (lf 46731190542357) (lf 139101174472891) (lf 1612349146718330918) (lf 139649252048936)) (node (lf 10537361555) (lf 1630279) (lf 141304224768189) (lf 10537361555)) (node (lf 11611185285) (lf 123159329734800) (lf 3375401) (lf 11611185285))) (node (node (lf 22541666164741) (lf 106114751733905) (lf 69825498701911) (lf 3506559)) (node (lf 99516339626117) (lf 1564735) (lf 16712016103) (lf 116561118134336)) (node (lf 14966595735) (lf 1477237857080344584) (lf 141304358756543) (lf 14966595735)) (node (lf 127005875364007) (lf 1761367) (lf 3424567) (lf 127005875364007))) (node (node (lf 95118293082253) (lf 846776247694688404) (lf 17114587355) (lf 92369177608216)) (node (lf 118207768879251) (lf 17114341567) (lf 140203773255855) (lf 1753174)) (node (lf 53328528744465) (lf 15906513101) (lf 1157564759124410592) (lf 53328528744465)) (node (lf 1044928033423917192) (lf 119311441764505) (lf 3457353) (lf 1044928033423917192)))) (node (node (node (lf 1409359877) (lf 8707709976289488437388) (lf 53332555817045) (lf 3375457)) (node (lf 10134659219) (lf 1548349) (lf 1892579) (lf 1277980)) (node (lf 1261025489527685128) (lf 1153027620231151792) (lf 17181909224) (lf 1261025489527685128)) (node (lf 8265006124671490523280) (lf 16040714383) (lf 3277079) (lf 8265006124671490523280))) (node (node (lf 9597689991) (lf 35737416622121) (lf 123709890928797) (lf 3252619)) (node (lf 83418980840616371454885892) (lf 106115557138605) (lf 127008828350631) (lf 123157382692916)) (node (lf 981886983818403986) (lf 6912794631) (lf 141304224522429) (lf 981886983818403986)) (node (lf 56628003282983) (lf 14698602707) (lf 3522857) (lf 56628003282983))) (node (node (lf 2751602697) (lf 12148170899) (lf 12913288357382577635406) (lf 92368640737296)) (node (lf 7822122132367603810436) (lf 69823350956087) (lf 200119438647340) (lf 1572928)) (node (lf 999903581619568790) (lf 181425459019852) (lf 1153061709118423230) (lf 999903581619568790)) (node (lf 1035923583082487942) (lf 188022327394326) (lf 3277117) (lf 1035923583082487942))) (node (node (lf 918828892453707908) (lf 170428463505430) (lf 17114587343) (lf 116558433779736)) (node (lf 100615582834823) (lf 12819292335) (lf 2056403) (lf 136354475212896)) (node (lf 10805813393) (lf 15906611405) (lf 3162371) (lf 10805813393)) (node (lf 1433773) (lf 136904298930389) (lf 3244363) (lf 1433773)))) (node (node (node (lf 10000343173) (lf 11879702695) (lf 53332555767837) (lf 3514795)) (node (lf 14161240211) (lf 35738221977645) (lf 15906414757) (lf 98967321215016)) (node (lf 119307280507017) (lf 1153027620096835744) (lf 17114833147) (lf 119307280507017)) (node (lf 29139809902597) (lf 6510223437) (lf 3473689) (lf 29139809902597))) (node (node (lf 13355835527) (lf 11215841098488869093392) (lf 121510330736797) (lf 3506553)) (node (lf 99516339626131) (lf 139101174472877) (lf 1044962122311188646) (lf 139650057355316)) (node (lf 103914654638229) (lf 127007486173319) (lf 1139548160517701820) (lf 103914654638229)) (node (lf 10847144907794660253702) (lf 1531274456545656852) (lf 3309867) (lf 10847144907794660253702))) (node (node (lf 92919001325703) (lf 837769598330101906) (lf 123710025162959) (lf 116557896908816)) (node (lf 47830433718291) (lf 106115691405495) (lf 138554371571884) (lf 117661971955796)) (node (lf 1318945) (lf 14631420108) (lf 141304359002337) (lf 1318945)) (node (lf 10920688686960707141640) (lf 119311441649815) (lf 3506497) (lf 10920688686960707141640))) (node (node (lf 11745239183) (lf 104465887019158) (lf 1585320401457348688) (lf 1245208)) (node (lf 14429642899) (lf 9371810785588751548590) (lf 1728691) (lf 136354877866086)) (node (lf 12953329817) (lf 5436465223) (lf 3252619) (lf 12953329817)) (node (lf 1417261) (lf 1117015867454570708) (lf 3391821) (lf 1417261)))) (node (node (node (lf 13221601413) (lf 12819226791) (lf 105181121517887267174711324) (lf 3457383)) (node (lf 29138736029715) (lf 68723839311901) (lf 129757540286628) (lf 117659019165736)) (node (lf 972865490711134356) (lf 1459212463857246212) (lf 17114816699) (lf 972865490711134356)) (node (lf 99517145063557) (lf 123709085556881) (lf 3309861) (lf 99517145063557))) (node (node (lf 7305658333200028598407) (lf 106114751783057) (lf 1826911) (lf 3416479)) (node (lf 117108525703317) (lf 139100905971869) (lf 8121032807) (lf 1490998)) (node (lf 8117414155484147122316) (lf 126457663250566) (lf 210015244632126) (lf 8117414155484147122316)) (node (lf 127005338443943) (lf 990910679573217428) (lf 3375413) (lf 127005338443943))) (node (node (lf 92919001391241) (lf 103915996995749) (lf 15101321423) (lf 136349106503696)) (node (lf 47832446984211) (lf 12953575607) (lf 1648378493358686254) (lf 136353669906516)) (node (lf 35736342732817) (lf 6241755205) (lf 141304224751841) (lf 35736342732817)) (node (lf 128104447402121) (lf 999917878962077846) (lf 3342661) (lf 128104447402121))) (node (node (lf 13892968591) (lf 1531963) (lf 123710025179345) (lf 92369446043676)) (node (lf 14429905047) (lf 1441187619047604256) (lf 991285) (lf 2064508)) (node (lf 15101075617) (lf 7449862223) (lf 3350935) (lf 15101075617)) (node (lf 12685025453) (lf 6376104027) (lf 3359063) (lf 12685025453))))) (node (node (node (node (lf 1204357) (lf 12684992653) (lf 16846119067) (lf 3277149)) (node (lf 7674638256168252850316) (lf 12819325083) (lf 9445746397716005191840) (lf 117658213859356)) (node (lf 13745439023113) (lf 141300197728433) (lf 25233924200) (lf 13745439023113)) (node (lf 123708011454621) (lf 16040714439) (lf 3547567) (lf 123708011454621))) (node (node (lf 1105927) (lf 16040452239) (lf 139103053766813) (lf 3285391)) (node (lf 29138736029701) (lf 103916399665309) (lf 1612345848116068390) (lf 100067638165556)) (node (lf 12550643867) (lf 5839118407) (lf 139105067180221) (lf 12550643867)) (node (lf 12148056197) (lf 14430150867) (lf 3424553) (lf 12148056197))) (node (node (lf 1677795333) (lf 797232803100295312) (lf 69825498701903) (lf 3539327)) (node (lf 117108525670533) (lf 35738356244535) (lf 15638257833) (lf 117660629778496)) (node (lf 10403111055) (lf 1477237857751449608) (lf 140204578824383) (lf 10403111055)) (node (lf 127005338427527) (lf 52232641372183) (lf 3473719) (lf 127005338427527))) (node (node (lf 112710479126669) (lf 103366241058964) (lf 140202699579599) (lf 98966247473176)) (node (lf 10268893319) (lf 12819325111) (lf 131407076245678) (lf 136353804124246)) (node (lf 53330676293657) (lf 14832738501) (lf 1157564759124213952) (lf 53330676293657)) (node (lf 1044931881915957384) (lf 136904298930391) (lf 3490121) (lf 1044931881915957384)))) (node (node (node (lf 2483200005) (lf 3288719399) (lf 68725987057755) (lf 3408225)) (node (lf 14161191059) (lf 35738222026805) (lf 15906709701) (lf 136349911810076)) (node (lf 1261025489527668744) (lf 1153027620231151776) (lf 17181909208) (lf 1261025489527668744)) (node (lf 1351717) (lf 8781650092566125265038) (lf 3375385) (lf 1351717))) (node (node (lf 10134560903) (lf 35737416605737) (lf 139103322218701) (lf 3375481)) (node (lf 86321931657363) (lf 106115557138589) (lf 131407143297191) (lf 126455917625396)) (node (lf 1286173) (lf 12027736550504854511622) (lf 1153060609606910172) (lf 1286173)) (node (lf 56628540153895) (lf 14430134419) (lf 3162411) (lf 56628540153895))) (node (node (lf 2751668233) (lf 12550856883) (lf 123710025195735) (lf 98965710602256)) (node (lf 7822230220957683957892) (lf 69823350956079) (lf 16980484301) (lf 136352327729216)) (node (lf 999903581619568782) (lf 1695949) (lf 1153061708313116862) (lf 999903581619568782)) (node (lf 1035927981531652230) (lf 1540282755446259734) (lf 3375425) (lf 1035927981531652230))) (node (node (lf 9731956871) (lf 170427993604118) (lf 9371954918371161194702) (lf 117657945423896)) (node (lf 118207768879239) (lf 140200551833775) (lf 2056371) (lf 138553498501216)) (node (lf 12953329821) (lf 14832738445) (lf 3187075) (lf 12953329821)) (node (lf 1532077) (lf 123709622493337) (lf 3260747) (lf 1532077)))) (node (node (node (lf 11074084997) (lf 12819243183) (lf 68725987057741) (lf 3539297)) (node (lf 7748434236364146507923) (lf 35738221977629) (lf 129757943185604) (lf 100066832859176)) (node (lf 119307817394325) (lf 1613893) (lf 16980599003) (lf 119307817394325)) (node (lf 1315079681447600132) (lf 6510223377) (lf 3490073) (lf 1315079681447600132))) (node (node (lf 11208417415) (lf 11215908654132681342992) (lf 139103053717661) (lf 3539321)) (node (lf 117108525670547) (lf 139101174472861) (lf 1071984270166769830) (lf 105565330604086)) (node (lf 6936696433977169445004) (lf 127008023044231) (lf 1153060608667254972) (lf 6936696433977169445004)) (node (lf 10847144912193109417990) (lf 117112149942421) (lf 3326251) (lf 10847144912193109417990))) (node (node (lf 84122371432581) (lf 1482805) (lf 140202833862871) (lf 123154966773776)) (node (lf 30238247673863) (lf 12953575611) (lf 1957999) (lf 123159530176596)) (node (lf 18143888220177) (lf 1679437) (lf 141304359002305) (lf 18143888220177)) (node (lf 10920940888539839889416) (lf 999917878962176198) (lf 3522881) (lf 10920940888539839889416))) (node (node (lf 13892722831) (lf 100617260679318) (lf 1585320401457348640) (lf 136349643374616)) (node (lf 118209782145171) (lf 1581121) (lf 137454121795762) (lf 138553901154406)) (node (lf 15100813465) (lf 7449747535) (lf 3260675) (lf 15100813465)) (node (lf 3288703013) (lf 1008925627905638552) (lf 3178833) (lf 3288703013)))) (node (node (node (lf 11074183301) (lf 11745419407) (lf 123709890978005) (lf 3506535)) (node (lf 46730922074131) (lf 95509714816837451367415836) (lf 1892455) (lf 123156577386536)) (node (lf 972861642219094152) (lf 14295867589) (lf 1144052860663316666) (lf 972861642219094152)) (node (lf 12148088997) (lf 123159329751244) (lf 3211559) (lf 12148088997))) (node (node (lf 1122313) (lf 106114751766697) (lf 53332690034775) (lf 3359103)) (node (lf 99516071190661) (lf 139100905906333) (lf 66527500754985) (lf 136351656640566)) (node (lf 8117414157133615890572) (lf 5436399625) (lf 210015244501054) (lf 8117414157133615890572)) (node (lf 100616656707719) (lf 972894631594852500) (lf 3391797) (lf 100616656707719))) (node (node (lf 756683911430455428) (lf 103366241173668) (lf 17114603743) (lf 138548129792016)) (node (lf 10256777044238822162438) (lf 140200686117047) (lf 140203773452495) (lf 138552693194836)) (node (lf 53328528777233) (lf 100344827939109294114897932) (lf 141304224751809) (lf 53328528777233)) (node (lf 792726454291169416) (lf 999917328870719638) (lf 3342663) (lf 792726454291169416))) (node (node (lf 44533509398537) (lf 4228358203) (lf 141302345490649) (lf 98966515908636)) (node (lf 118209782145159) (lf 1441187618913386528) (lf 1024085) (lf 2080894)) (node (lf 88521223381137) (lf 14027448519) (lf 3416479) (lf 88521223381137)) (node (lf 15906250925) (lf 14967087323) (lf 3424599) (lf 15906250925))))) (node (node (node (node (lf 1204359) (lf 15906349229) (lf 9224371956933029675162) (lf 3211615)) (node (lf 7674638256168252850312) (lf 16845889723) (lf 9445746397715736690848) (lf 123155772080156)) (node (lf 1261025489527685140) (lf 141300197728417) (lf 141303956185305) (lf 1261025489527685140)) (node (lf 106113677861009) (lf 13893165199) (lf 3383707) (lf 106113677861009))) (node (node (lf 2617319431) (lf 8781505959783715618958) (lf 123709890928845) (lf 3309935)) (node (lf 46730922074117) (lf 139100906021045) (lf 13208364209916567142438) (lf 105565196386356)) (node (lf 14698127515) (lf 6912925767) (lf 141304224653533) (lf 14698127515)) (node (lf 810742502202318980) (lf 14698586323) (lf 3457321) (lf 810742502202318980))) (node (node (lf 22541666230281) (lf 12282405043) (lf 69825364451415) (lf 83572547584016)) (node (lf 117110136348821) (lf 69823350956091) (lf 136904835915945) (lf 123158187999296)) (node (lf 855771900466610318) (lf 1477237857751433224) (lf 1153061709118554334) (lf 855771900466610318)) (node (lf 127005875298439) (lf 188022797295686) (lf 3506487) (lf 127005875298439))) (node (node (lf 112711552966797) (lf 1499191) (lf 14967038159) (lf 100065759117336)) (node (lf 12282175639) (lf 140200551866551) (lf 139654017433774) (lf 126458870415456)) (node (lf 53330676293649) (lf 15906480325) (lf 1157564758855778496) (lf 53330676293649)) (node (lf 1044931881915941000) (lf 123709622509721) (lf 3162443) (lf 1044931881915941000)))) (node (node (node (lf 4630683653) (lf 4228259887) (lf 53332555816989) (lf 3440993)) (node (lf 10403111059) (lf 35738222026781) (lf 15906709669) (lf 138548935098396)) (node (lf 119307280507029) (lf 9445602264933595480224) (lf 16712007896) (lf 119307280507029)) (node (lf 29140078370853) (lf 1712209) (lf 3408153) (lf 29140078370853))) (node (node (lf 11208302727) (lf 35737416605713) (lf 139103322218653) (lf 3424633)) (node (lf 99516071190675) (lf 139101174472885) (lf 1071984270166999238) (lf 1474612)) (node (lf 33537050976269) (lf 127008023109831) (lf 1153060609606910140) (lf 33537050976269)) (node (lf 56628540203047) (lf 981902380739747986) (lf 3244331) (lf 56628540203047))) (node (node (lf 84122371432583) (lf 12282388627) (lf 140202833862875) (lf 100065222246416)) (node (lf 1237015) (lf 69823216705591) (lf 16980484269) (lf 138551351017536)) (node (lf 999903581619536014) (lf 1794253) (lf 1148555359906676926) (lf 999903581619536014)) (node (lf 1384489) (lf 1540282755446259734) (lf 3408193) (lf 1384489))) (node (node (lf 96216999387271) (lf 1396149973036613654) (lf 1843297) (lf 123155503644696)) (node (lf 118209782161559) (lf 17114325175) (lf 1859795) (lf 139653010145376)) (node (lf 15100813469) (lf 15906480269) (lf 3195139) (lf 15100813469)) (node (lf 1532079) (lf 136903762026649) (lf 3293515) (lf 1532079)))) (node (node (node (lf 13221568645) (lf 11879702671) (lf 53332555702301) (lf 3359079)) (node (lf 1220629) (lf 35738221912093) (lf 129757943185572) (lf 105564391079976)) (node (lf 119307280490633) (lf 5704884293) (lf 16980598971) (lf 119307280490633)) (node (lf 99517413531813) (lf 12396644407632502292496) (lf 3522841) (lf 99517413531813))) (node (node (lf 13355901063) (lf 106114751783081) (lf 139103053652125) (lf 3187075)) (node (lf 117110136283283) (lf 103915996946589) (lf 1071983720075411622) (lf 123157516910646)) (node (lf 8117288054694580748428) (lf 126458200178887) (lf 2089087) (lf 8117288054694580748428)) (node (lf 100617059377319) (lf 119311307415701) (lf 3211569) (lf 100617059377319))) (node (node (lf 92918464454789) (lf 33538661720085) (lf 15101321431) (lf 126453501706256)) (node (lf 47830433718279) (lf 140200686117051) (lf 69826438291535) (lf 126458065109076)) (node (lf 35736342732825) (lf 5436448837) (lf 141304358969569) (lf 35736342732825)) (node (lf 10920940892388331929608) (lf 999917878962176150) (lf 3547567) (lf 10920940892388331929608))) (node (node (lf 11745222791) (lf 104465886920854) (lf 1585320401457250336) (lf 138548666662936)) (node (lf 12282159239) (lf 1441187619047702576) (lf 1024121) (lf 139653412798566)) (node (lf 12953329809) (lf 6375989319) (lf 3293443) (lf 12953329809)) (node (lf 4094042157) (lf 1117015867454570648) (lf 3211601) (lf 4094042157)))) (node (node (node (lf 13221666949) (lf 16040452263) (lf 139103322218715) (lf 3539303)) (node (lf 15944596496389) (lf 106115557187765) (lf 61029808136231) (lf 1376296)) (node (lf 972865490711134344) (lf 14295801989) (lf 2072701) (lf 972865490711134344)) (node (lf 11342749829) (lf 114912791199888) (lf 3227943) (lf 11342749829))) (node (node (lf 22541666164743) (lf 97318390276241) (lf 69825498701915) (lf 3383707)) (node (lf 117108257235077) (lf 7084401006900703232156) (lf 7047274537) (lf 138550679928886)) (node (lf 10805797015) (lf 1477237857751449668) (lf 1720444884026638398) (lf 10805797015)) (node (lf 127005875314855) (lf 990909030104334484) (lf 3506485) (lf 127005875314855))) (node (node (lf 756688309476966532) (lf 103366241173652) (lf 140202699612375) (lf 139647641436176)) (node (lf 10268893331) (lf 12953575599) (lf 140203773452463) (lf 139652204838996)) (node (lf 53330676293661) (lf 14027432133) (lf 141304224555201) (lf 53330676293661)) (node (lf 1044931881915957412) (lf 123709622509781) (lf 3408201) (lf 1044931881915957412))) (node (node (lf 6493974569610265067656) (lf 12819341499) (lf 123709890961569) (lf 100066027552796)) (node (lf 7896026202252887867526) (lf 106115691421873) (lf 1024053) (lf 138555109113976)) (node (lf 106113677893785) (lf 14966989007) (lf 3449251) (lf 106113677893785)) (node (lf 12684992677) (lf 16846135515) (lf 3473751) (lf 12684992677))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x183a382c327078d 0x1c262c887078c62 0x91c139470b88ea 0x30c0cd82648e1b) (w 0xb5c17081f08e1f 0x161c2fd83cc85af 0xf52388c10b0b1a 0x18fc2fd471388ca)) (q (w 0x160430d84a48e2b 0x18fc2e045818bfe 0x9ac38cc58d0e2f 0x12c238ec1070e37) (w 0x364083471f89e2 0xed40ce82628e43 0x1c542c6472389e6 0x14f2393c3c90e4b))) (q (q (w 0x1ca62fe857f0c82 0x14b4395c4eb0775 0x1cbe289852c8e5b 0x22398c0e907ad) (w 0x18f2399c0af017a 0x39400447358c7e 0xf2239cc0df0e6f 0x934095473b8e52)) (q (w 0x1544397473d849e 0x15742ad86c68e7f 0x1bb42b086ce8e83 0xb7c0f847418e82) (w 0x5cc08f42d585aa 0x144c2aa85308e87 0x1d1e06083ba8e8b 0x1d26375817b0d99)))) (q (q (q (w 0x1d2e2ac85510d9d 0x1d2c381855d0da1 0x1d2e31c85e88e07 0x1d123a6c5130a61) (w 0x18fc305474f855e 0x11dc3a9c63d0ea3 0x1c042aa86cc8eab 0x17fa381c7030dfe)) (q (w 0x9ca3abc61b0c52 0x18ec2fc475985de 0x1d463a885fa8eb7 0x6fc259475d878e) (w 0x184630986108ebf 0x160c32147618ba6 0x1d96289852e8ec7 0x17323b3c2cb0a79))) (q (q (w 0x154c3a647698c7e 0x1db638b85cc8ed7 0x7c23b7c169028d 0x3043414771832e) (w 0x8f40f847738cfa 0x1dde0b481488eeb 0x1de635880c10db5 0x1dee35780c10db1)) (q (w 0xd2c2d986090bdd 0x92c12f477d83d2 0x223c0c0b70eff 0x65c1324783816e) (w 0x1e1e15785308f0b 0x16d60f4857b0b69 0x9da3c4c3a50775 0x1e3616d878b837a))))) (q (q (q (q (w 0xabc0cb82d70615 0x1e460de803a8f1f 0x7c23c9c2bb0a61 0x11a439847958a2e) (w 0x2e405d86a88e63 0x10d41dd47738ee6 0x1e66123825e8f2f 0x16f23cdc1f903e1)) (q (w 0x144c3c945bd8c76 0xaec12f479d886a 0x1e860db82768f3f 0x18f2173c2e703e1) (w 0x1544285463d8ed2 0x1744318862e8ed3 0x1e8e22b83da8c5f 0x7a230bc63f0c2d))) (q (q (w 0x10bc3c945b38b66 0x161c2fd83c88f4b 0x4823d4c60b0f4f 0x1e7a3d5c17f0172) (w 0x384004479f848e 0xad418940e181d6 0x7bc12947ad82fe 0x1db63b682f884a7)) (q (w 0xef23d7c0c90f05 0xb2c13447b1863e 0x86c10983088f67 0xb2c3b682688f6b) (w 0x169431885d08f6f 0x1eee1b384d28f73 0x51c1c1840108d9 0xc5419f4401829e)))) (q (q (q (w 0x160c30083c68f7b 0xb2c22182690b8e 0x1f0631885fc8f7f 0xf1a3e1c4a90a1d) (w 0x17823e2c5870bf6 0xd1430785e18c62 0x151a3e4c4770f8f 0x18c42e147cb8a26)) (q (w 0x14f413486410b87 0x1f3e02586468f9b 0x125424c820309a5 0x14a41db82648fa3) (w 0x1f4e0ce84970932 0xefa3eac2b903e1 0x98413284f30a56 0x1f5615387d48faf))) (q (q (w 0x1dc413047d984be 0x161c2e0826c8fb7 0x1f7e12382608fbb 0x19da3f0c443078d) (w 0x1f9633587e389fa 0x177e2fc863b0bbd 0x101a3f3c3f50a1d 0x7c23f4c127084a)) (q (w 0x133424b47eb8492 0x94428b84f48fdb 0x1fc60d0825c8fdf 0xaa615482bd03e1) (w 0x53c0a4828505e5 0x15e62bd85788fe7 0x9922bdc24b0129 0x7f43dd47f58516)))))) (q (q (q (q (q (w 0x67424b81e70932 0xb940ff81f08fef 0x91c386826104be 0x1fee05980088ff3) (w 0x18023fec24d09e9 0x2cc3bf47ff8c26 0x9cc161853c8eff 0x200e12681f09003)) (q (w 0xbe2402c4a90a15 0x11d23b0c4750ec2 0x1d4423a475d8eba 0x20261f08508900f) (w 0x9b2405c16b010d 0x160e30085830b8e 0x146c0f8480d879a 0x203606c880c8a37))) (q (q (w 0x203e35d87bf0d95 0x1792408c22905f9 0xd142d485e58c26 0x203435a481383ae) (w 0x205614d87b6901b 0xb522cbc5850b2d 0x5b418983110562 0x2066067810a902f)) (q (w 0x15c62b985710001 0x15ce10d82130615 0x52a385c70b0219 0x11c085481b824a) (w 0x207e0678106903b 0x70c410c80304e5 0x2096123825c9047 0x169623c87070b49)))) (q (q (q (w 0x208c126828709e9 0x16aa383c1c303e2 0x16142e445ab8b0a 0x222e4c2690b0b) (w 0x97c38788278496 0x20ae0dd81f09053 0x209a416c2430611 0x20be132825f034a)) (q (w 0xc82418c1a11049 0x20d600b883386ce 0x8c41ca85a503a5 0x74e0b2804d0cb2) (w 0x153a2d2c5af03d1 0x1341a145af8586 0x17ae2f5834a906f 0x7c241cc29f03e1))) (q (q (w 0x20a4152c2b7054a 0x97c0cd88269053 0xa0c3ed482784ca 0x13434f47db89da) (w 0x1bf42a886fa9077 0x118c0938406907b 0x20f428544078a32 0x1fba420c4a9107f)) (q (w 0x66400481f1075a 0x140435747ef833e 0xda402f80829087 0x1eca422c02106be) (w 0x97a2e1c5d10b86 0x5402f4847803a 0x21260ff825e80bf 0x14840e4825309e9))))) (q (q (q (q (w 0x68c24a81a50e0e 0x74a0d1c0050042 0x2cc422868b0826 0x97c1a9821d0426) (w 0x148c28a81c9092a 0x68427a87070a42 0x68c00488430496 0xe40d486cb0d3e)) (q (w 0x63419786730956 0xf441e988050aba 0x1fba0d1c4a90a1e 0x68c0dd84ab0072) (w 0x74e2ae850a8347 0x16342c385c10f65 0x209c15d868a84a7 0x13d2291c0970146))) (q (q (w 0x8fc0f885170492 0xf402481e70cb2 0x5941298523021a 0x143c36586bb07a2) (w 0x12ac01c81a91086 0x68c33984fd1082 0x12a40e981bb037e 0x178e31485e28a47)) (q (w 0x1fb41a947ef8b26 0x15f42fc83b2908b 0x134024864a8afb 0x212e26784968bf3) (w 0x1c1e25584a90e0e 0x1c1a422c3ab1089 0x12a4422850f07a6 0x432383c32f0956)))) (q (q (q (w 0x211605482690e32 0x43404b87f50f6d 0x13442286af04a6 0x1aec34f81650596) (w 0x6a4285855d0d96 0x5940ac868084a7 0x148c38382528f6f 0x19cc27e88410346)) (q (w 0x1c6408541a38952 0x1d6c2c7425384de 0x15b42b580008a47 0x15b616d83088ad7) (w 0x68e27e81a30df5 0x1fea383c5830795 0xa94412825f003a 0x11bc3f347f5848e))) (q (q (w 0x68e0d183b10952 0x14e22d3c6290b4d 0x11d2300c6010ec6 0x56423a47638826) (w 0x1fd60e187f48ff7 0x42a414c8290391 0x18c42c8484181aa 0xa22318c5d10b23)) (q (w 0x201c3f04845849a 0x144c2a448078886 0x213e06c86ba909b 0x203636284431019) (w 0x1f82428c0450219 0x1b62429c5870bf6 0x110c37148558346 0x2166210835290af))))))) (q (q (q (q (q (q (w 0x216e1de83bb06ca 0xee442cc43110b1 0x216c0458009003e 0xcbc1f083a507ae) (w 0x217621d88570072 0x1b8a42fc3a507ad 0x14843fe486187c2 0x157436547fd83e2)) (q (w 0x1f84392810a90c7 0x7c41728823019e 0x5ac09e48658386 0x1a2c32c82a900c6) (w 0x25c05083950812 0x182c086847708ea 0x13443288530b1a 0x218c0b2869f0d5e))) (q (q (w 0x217419183e10dc6 0x6fc339880510aa 0x214e254850f0386 0xc8c35d87bf0dc5) (w 0x1f0c1f0880d10bb 0x19cc0d4832310a6 0x20f442a88050aba 0x209a3e1c8050a3e)) (q (w 0x20f2406c1bb0faa 0xe9442d48538a3e 0x203a42dc33907c2 0x203e0d483230386) (w 0x1f660e482470fb1 0x216c19786e3101e 0x214c01c87af0aba 0x73c40288550f86)))) (q (q (q (w 0x203c406869e901f 0xe442a87c30f5e 0xefc00b80088f87 0x9840f384f30496) (w 0x1ebc413819703f6 0x214e1d48008901f 0x1ebc13084f50336 0x20a421c880f0fd6)) (q (w 0xf8419c834d06a2 0x6ec413850f0fb6 0x1ebc25584a9037e 0x201c35147db8072) (w 0x7c4141827f0a9e 0x19ec0ff81590832 0x91c3fa87df04be 0x12b401c83230392))) (q (q (w 0xea40d280088fd7 0x202c32547f589ea 0x161c2c6810b0092 0x5941e580d90bf6) (w 0x14742ac82c10d2e 0xc8c130805f0fea 0x201e34a80d90f5e 0x1d9c34b8307029d)) (q (w 0xf342fe857f0c82 0x153c07f86a30886 0xc8c40384ed0496 0xe0c1be838706a2) (w 0x1a6c34a80d90672 0x161c305847481ff 0x102432585fb02c6 0x110c1df8083079a))))) (q (q (q (q (w 0x2435180210032 0x13cc125805f0a9e 0x3fc12f826509da 0x84c0e1869501b2) (w 0x1fac0f581ef0436 0xce41c3837d0706 0xc8c28783e10d36 0x19cc25584ad0952)) (q (w 0x1a8440280390f5e 0x17e3e1846f0fb6 0x2407fc31f0931 0x1ebc130824b070f) (w 0x15fc12d87f48aff 0x96e01c84a90956 0x42a2bfc5fb0795 0x161c2c685fb809a))) (q (q (w 0x1b8c0b280d90afe 0x96c28e85590d96 0x19cc25483230a16 0xd440f7805f0f86) (w 0x70c35d80390672 0x96e1f0850e80bf 0x20ba02fc4a900be 0x17e01c805f0f5e)) (q (w 0x7fc0f882830fe9 0x72412387df04be 0x11bc3d787db00be 0x1b643e184ab0072) (w 0x294086405f8346 0x15fe09181388347 0x161e1e6875108ed 0x1bea2fec7ef0215)))) (q (q (q (w 0x1f0e3e1875189fe 0x13d23edc31f0781 0x2523f5c3a9049e 0x93c3f7c0b50246) (w 0x1f0c35747f58752 0x6fc34b405f80be 0xfbc28747c38d6a 0x21c032839c900f)) (q (w 0x1aea405c17d00fe 0xfa4371883d0f7e 0x20343ec81c30d96 0x143c19181a90aba) (w 0x17c01c87330952 0x12a428586af0df6 0x203628086dc8fb3 0x12a4407c3e90a1d))) (q (q (w 0x14043ec482780be 0x20be02a80809053 0x125c42583af0ff9 0x1ff61908021000a) (w 0x93400283af09e9 0x148426781f1034e 0x1b743fe84950932 0xce41a683511052)) (q (w 0x70c12a8039104e 0x12a425587d9037e 0x12a440384a90a16 0x18fc2d143af80be) (w 0x6a442e44ab8b82 0x1b0a1d7c827075e 0x1e5a2d1c55d0a02 0x201c2d145c18752)))))) (q (q (q (q (q (w 0x17c25483af0a16 0x140436f43af8fb2 0x1f6402f84a9100e 0x12a41d7850b0aa2) (w 0x168e28086d2875f 0x12a402f88071019 0x181a1d7c3af0fb2 0x112e225834b0e96)) (q (w 0x20e2303c061105d 0x694130463f8556 0x1d2e40386d88dbb 0xebc27e84a900be) (w 0xebe1b3849680bf 0xef23ecc3f10a1d 0x155c37447fd874a 0x201602f88050dfa))) (q (q (w 0x18fa406c0e704e5 0x209e188830d0476 0x20a6297848f04b9 0x1432417c08b0195) (w 0x7e412e483987ca 0x21560fe852f09da 0x143242dc073010d 0x122c259485d87d6)) (q (w 0x18c09e48658986 0x21a626f81f090cf 0xf5241cc5611071 0x211c412486b88a6) (w 0x11341ea4847848e 0x3d4004486d8756 0x21c6261850a90df 0xa8615082b103e1)))) (q (q (q (w 0x9d2158c45d0a95 0x139a439c0370072 0x122c2584875870a 0x21e6017811e90ef) (w 0x2f4090801504c1 0xc4c16c82a090f7 0x18a430d487d8622 0x18a622b84868c37)) (q (w 0x46a43fc4910779 0x143a440c11f0026 0x2e413248838986 0x221e1f88882910b) (w 0xb54444c2130621 0xb52445c2ab0c7e 0x223618683130482 0xb5411d8073044d))) (q (q (w 0x2234155863f1116 0x223e276825e9117 0x18b2448c1c304e1 0x22561e488938e2a) (w 0xa2244bc2d303e1 0xf7c42f4899824a 0x4c00a82649137 0x227e0928138913b)) (q (w 0x1e6a450c3270dc5 0xc4259479b842a 0x994124879a9147 0xef2452c31304be) (w 0x13c412e48a78182 0x22ae27882609153 0x1522453c3a5114d 0xd8c24448ad8432))))) (q (q (q (q (w 0x15e62bc8000915f 0x22c616c888904e1 0x9d2459c02f04e9 0x1cc0a748b5838e) (w 0xb9e17682e6916f 0x9c2160c1ef0581 0xbb42a488b9843e 0x86c13a48bb8a26)) (q (w 0x14fa45ec2470e1a 0x2124130463d8c7a 0x22fe11886589093 0x1752460c0bd0db9) (w 0x84c13b45d58bae 0x1fe645e87f88baf 0x230e12388bb0fa9 0x23160bd82d50621))) (q (q (w 0x231e00380030195 0xeea464c03504e1 0xa8c0f848cb8852 0x86442648cd8566) (w 0x175c18848cf919a 0x5c1de45d785b2 0x234e16d827691a3 0x1a2246ac48d0a59)) (q (w 0x1d6214dc6f50536 0x152a46bc24701ce 0x236628d81f105d2 0x229615788a50619) (w 0x1e32453c3e3114d 0x5f4303478d81ee 0x215615c88548c0f 0x233a446c1771119)))) (q (q (q (w 0x5dc44548cf860a 0x15de2bb80009117 0x22b7c56f0001 0x16b40f440018aea) (w 0x7a62d881e88aeb 0xd2a2d6c5e70695 0x17b41a545b18bd2 0x17a62f7834a8bcf)) (q (w 0xd721a5c5f10695 0x16521aec63b0be6 0x18dc2ba45958c26 0x16b631b85ac8aeb) (w 0x16c22b7c6390add 0x18ac2cf45b18c72 0x176631585d88b3f 0x7a2000c6250001))) (q (q (w 0x18942f341e98c4a 0x15de30485768bcf 0x9da2f4c6090bd1 0xbfc46745ed9046) (w 0x17be26487f685ff 0x19142f8c58504d5 0x113c22c83528be7 0x11661738272889f)) (q (w 0x982304c62f05f1 0x189612386138336 0xc42315c8530e8d 0xb8646682ff05c2) (w 0xc3411d8241112d 0xb6418842ff8626 0xb86170830c8c6f 0x18e610a822100fd)))))))) (q (q (q (q (q (q (q (w 0xeca31dc01d04b9 0x104c051810d0a46 0x14c40fe87948a47 0xf8428641fd8a6a) (w 0x1fde289854a8f2b 0x906120823b03e1 0x14f2411c0d10ae1 0x27c0864897887e)) (q (w 0x236e1248898919f 0x145423083ab0fd1 0xeb407980948fd3 0x2cc091824b012b) (w 0x374000858a91bb 0x225c3a9847481bb 0x9aa2c5c40b087e 0xb6c13948df81a2))) (q (q (w 0x91c471c0fb11c3 0x239e21f847491cb 0xb8c36048e98816 0x117c1a948eb85b6) (w 0x21343fb838911db 0xa740f485ca91df 0x6000858883d3 0x129214ec40f11cd)) (q (w 0x31c1dd4589835a 0x14c2473c4350b97 0x1d9447788f186d6 0x11841a948ef8a26) (w 0x2642bb48f388ce 0x23de2aa87f691eb 0x23e6036806300fd 0x42a411c0d51045)))) (q (q (q (w 0x1cd429e41d183a2 0x23f623383da91f7 0x23fe07980f90011 0x14ea437c0fd10dd) (w 0x1d92107c20f0422 0x16b42fa49018aaa 0x17d617787f68b5b 0x1b42000c0010155)) (q (w 0x63413240ab88d2 0xddc1bd84a09207 0xabc156868e86ef 0x2416157879886f7) (w 0x17aa483c5970c69 0xabc41249098722 0x98c27685309217 0x1b2a487c2af121b))) (q (q (w 0x1bec488c6fd0aaa 0x241e48385049227 0xd1248ac3a5077d 0xdd429c4917809a) (w 0xbe248cc44508ee 0x224000491b858e 0x247e0108008923b 0x75201fc03f1081)) (q (w 0x1794319400d801a 0x24860e382789083 0x248e1d280c7077d 0x18be17e862f0a09) (w 0x24961de83650871 0x197632484350cb9 0x16ca48dc2911235 0x75a493c22b045a))))) (q (q (q (q (w 0xf72494c2fb0f72 0x1f1c23c492b874a 0x24b6318810c8f8f 0x14ca31ec63d05f5) (w 0x1c5c135492f8a2e 0xab406387989263 0x24d60d681d49267 0xd0a49bc4d50a71)) (q (w 0x10fc2f44939862a 0x10fc2f5493b888a 0xf841dd493d888a 0x15443b2493f874a) (w 0x209c111863e9283 0x209e0bb888d1116 0x222e067832307b9 0x434384c70908ed))) (q (q (w 0x251615682649287 0x1732413c8270cb1 0x87c0e449319262 0x97a4a3c4b3095e) (w 0x88c272463b8c76 0x252e47889409293 0x14e24a6c3ad0011 0x22424a7c4750ea6)) (q (w 0x1594286489185d6 0xcb62ee832c92a3 0x11da2eec32307a9 0xdcc250437786ee) (w 0xdde1bb837586ea 0x15e02880570011 0x9c2117c22f05f9 0x117c1ea4953836e)))) (q (q (q (w 0x12bc40284b092ab 0xe1419d48058a6e 0x25661f4850c92af 0x1aa4adc6110c65) (w 0x4604280870022 0x14323b1c15f0ec5 0x155c286495d8ab6 0x25862af88a492bf)) (q (w 0xf024b1c3f112b9 0xb7417049658852 0x259e018833a85c3 0x25a61eb83d908a6) (w 0x257a451c02f1145 0x1564286496b87e2 0x9d4017811c92db 0x1ea63d4847492df))) (q (q (w 0xee24b8c3270eb9 0x3bc1eb4973891a 0xb862aa82e092eb 0x4824bbc5551099) (w 0x1574286497980aa 0x25f638a870492f7 0xf641eb83830675 0x39408f497f875a)) (q (w 0x47a4c0c04f02e2 0x4824c1c04f01da 0x1a4a4c2c11b005a 0x684132498789f6) (w 0x262e24983be9313 0x97c27684f30a66 0x263e247852e931b 0x17e257805f0961)))))) (q (q (q (q (q (w 0x2192406c2eb1019 0x88c45c49918646 0x264e07b80089173 0x32436e499581e2) (w 0xf624ccc247132f 0x71c432499b874a 0x91c464870c933b 0x267e01a81ca9193)) (q (w 0x268615a84350e89 0x9c404580350011 0x122c02f49a384e6 0x3641e449a58986) (w 0x1e562ae8794934f 0x26a606980d70af1 0x1b724d5c34b0792 0xaac3f849ad8186))) (q (q (w 0x5dc12083088fe3 0x26c62ac854a935f 0xf2a4d9c3df0f11 0x10a429a49b58e2a) (w 0x26e621d83c8936f 0x266a15bc2b71061 0x10f43d449bb81fa 0x3641e549bd881a)) (q (w 0x270624584f4937f 0x270e1dc801f0775 0x247a291c1590a45 0x2716132825f0496) (w 0xefa4e3c165020d 0xb2c39449c9938a 0x110c3b149cb8886 0x17c62f886028ec7)))) (q (q (q (w 0x14123a3c3ed0e8d 0x153a449c9bf1126 0x67413249cd8a26 0xe941f18730939f) (w 0x210642083428e63 0xa0614082ad0255 0x46a4e8c2b50a69 0x262c4db49d382e6)) (q (w 0x10d429949d58852 0x18b438a89be93af 0x144c159852e93b3 0x156c3d2452f899e) (w 0x276e39281068f4b 0xf624eec1730619 0xf5a1c1c3d70706 0x276c1e549df87c2))) (q (q (w 0x278e266853493c3 0x1fda4edc9db079d 0xd941de49e58aa2 0x24941dd49e78776) (w 0x27a61978712924b 0xbe24f5c5590a15 0x8c417d49319262 0x27be261850893db)) (q (w 0xf5a1e7c0d9079d 0xf6a4f8c3d5006e 0x25724f9c0f90662 0xf844f849f587ca) (w 0x3e41ee49f7874a 0x27ee26a84b493f3 0x142a4fec4e91009 0x123428449ff8992))))) (q (q (q (q (w 0x280e39689651403 0x152a502c0490215 0x1efa2a3c5471292 0x110c3b347bf835a) (w 0x281e19883dc9293 0xf8c3cbc0bb0f2d 0xb541844a09874a 0x22be45785349417)) (q (w 0x1262506c20909a5 0x157c3c34a0f8916 0x284e275852c9423 0xd7e1af83630772) (w 0x134a50ac2cb04d5 0xeac4f84a17840e 0x286e263850e9433 0x14ea50ec6170949))) (q (q (w 0x7c1324a1f8596 0x125c3f683210a52 0x1fb60ce825b0932 0xbe23aac7550a7d) (w 0xcec1ea4a2182be 0x5fc05c81389447 0x3041f18788944b 0x289e1d583d68f13)) (q (w 0x14324b7c0eb12dd 0xfbc2864a298aa2 0x28b621483b89457 0x1cbe21485530e5d) (w 0x982517c1bf04e9 0x2bc1304a318182 0x91c13a4a33833a 0x28de0ce87de946b)))) (q (q (q (w 0x236a51cc3b70931 0xcd44a648db85d2 0x139a4a6c3db07ae 0x92412e4a3b8432) (w 0x8dc3ba4a3d833a 0x28fe1f585088eeb 0x1a02010c021034d 0x122c3af4a418576)) (q (w 0x7c4154892e9487 0xea405b857a925f 0x2916142812a8af7 0x9aa523c4bb0de1) (w 0x292e38b8a4981b2 0x81c526c27f03e1 0x1b62527c5310a5a 0x284054868b086a))) (q (q (w 0x7400981dc8153 0x25561d589548027 0x2292522ca450291 0x134424d4a518aba) (w 0x290e2628a4294a7 0x2956112838b09c9 0x46a52bc4430791 0x3243094a5982ea)) (q (w 0x296e0ce890a8c27 0x22e443bc1c310ed 0x297e221853894bb 0x1eca023c0470219) (w 0x186c25144ab8956 0x13cc13045c58b8a 0x160e2c183c894c3 0x273a531c1a11095))))))) (q (q (q (q (q (q (w 0xfa44414a658182 0x29a6264850e94cf 0x155c2854a6b87d2 0x282e0b98a0a8aaf) (w 0x432536c29f1479 0xe1419c415582aa 0x13244f54a6f8962 0x29ce217853094e3)) (q (w 0x295a51fc55b147d 0x29de06c8a759396 0x122242dc23910b5 0xd6420d4a7986fe) (w 0x2266126889894f7 0x12ba53ec0590241 0x22ba53fc32f09c2 0xf7c46548af885a))) (q (q (w 0xdbc5064a81874a 0x277e1d289de86df 0xd7a297c5550a5d 0xab4512435f86c2) (w 0x25fe003897e941b 0x1e3a4a5c5131295 0x13243f6478f8aaa 0xe8c1a683a08fdb)) (q (w 0xe8e1258a328743 0xd2a4a5c5511295 0x23d2205c40b0822 0x13ac4c548f5813e) (w 0x10d42988535121a 0x1f3a486c0c70576 0x3ec35a47cf809a 0x28962a987ca9317)))) (q (q (q (w 0x1e4e28a84250f25 0xc9c0848725137d 0xf2a392c0d9009a 0x41a519c32701a6) (w 0x9f413447278e4e 0x128e10884a284fb 0x4223e2c7c50c59 0x38c0044a8381b2)) (q (w 0xf2a543c0ed150b 0x5a40954a89864e 0x6520a8c14f02a2 0x2f44bc419583ea) (w 0x38c057811a92f3 0x126c1b780229517 0x99445582af063e 0xdbe06080590336))) (q (q (w 0x772546c4df0a9d 0x14c3ba81f10372 0x674130824b0012 0x30453282ab053e) (w 0x21a425b436f86de 0x299653c848490d3 0x8ba53cc3df1459 0x814526422f82c2)) (q (w 0x1ddc09b81390442 0xe41ed414b8296 0xc41ed4a4d806a 0x111c29c4a8f805a) (w 0xe6c1cc83529523 0x2a4e2a985f48733 0x2a5623b835908e9 0x2a5e33a83e30dc9))))) (q (q (q (q (w 0x2a5c1f083ef0cd9 0x1b4c1f4866a952f 0x2a6e1f786d89533 0x179c3024a9d8ce6) (w 0x188a302ca7b0bcf 0xde419484db0ae2 0x2a621bcc7050fc2 0x9d2311c503152e)) (q (w 0x13142584a7b8e3e 0x2a6624581bf152f 0xbe417e82c5124d 0xff41c48352953f) (w 0xdac2aa89770fee 0x240615789010e9e 0x2404297c52f05ad 0x79400a81de9203))) (q (q (w 0x2a8e276852c9543 0x2a960c483e70911 0x82610482070279 0x24e04984030255) (w 0xf6a201c0ef10bd 0xafa42fc94d0676 0x12ca553c1eb03de 0x17aa554c1c1066a)) (q (w 0x136a555c441087a 0x6dc40142118422 0xce226dc27708b2 0x131424b48038062) (w 0x27e619a89f8955b 0x4822e4c5c90c69 0x422557c11f0116 0xe945114ab18b2e)))) (q (q (q (w 0x267c1394a2393ee 0x1d5c382499f84e2 0x125c01084948eaf 0x2ace06d83c88043) (w 0x1c01b803302a1 0x21e601a887882a3 0x272e22189cb0799 0xce255ac8fb0b99)) (q (w 0xe9453c4ab787ca 0x10a41d289c294f3 0x26d619389b49573 0x2aee14682930b69) (w 0x18d42c281ad0f65 0xa4414c877c957b 0x64e0c981d8957f 0x18b2560c16505f5))) (q (q (w 0xe419d4a1d943a 0x1db63b68a489587 0x14fa562c0c104bd 0x110c06c82cb0be6) (w 0x272c24f87cc958f 0x3641658ac70886 0x19043e087048f9b 0xbf2320c44314be)) (q (w 0x1ee40ec47c1925a 0x3c00047b985fa 0x69e00e81a6925b 0x41a1e7c443079d) (w 0x135c29c49cb81a2 0x16b41cb4539888a 0x93c07887ee8b5b 0xd6c23c47ef8752)))))) (q (q (q (q (q (w 0x16da52fc393068e 0x8cc02280410ade 0xdce1b983c68467 0x1fea2dbc8950a09) (w 0x104423c47fb8832 0x364013826c912b 0xb3416385b2804f 0x157c21789d0958f)) (q (w 0x2b2e06287da9593 0x18b2566c7350ecd 0x1412567c50512fa 0x59c4f646098c12) (w 0x2a4e22e8a9293db 0x6d2520c2af1481 0x6d60ea81d9041a 0x75a568c2e311ed))) (q (q (w 0x9ba0cac1d5032a 0x1e7a569c53b093e 0x157c1894ad58172 0x235c35d4ad7855e) (w 0x19dc480867891af 0x71c25946778cca 0xb4c16c81f09203 0x3256dc27315b3)) (q (w 0x166c0ca400d8016 0x2b7e0c48ad695bb 0x2b860c7829304b1 0xea571c4cf0935) (w 0xad435a4ae580da 0xb9c3fb4ae78cfe 0x144c29686bb099e 0x23de16e88f695d3)))) (q (q (q (w 0x129a575c2dd0a95 0x242c3554aed835a 0x2bbe37686b70d8e 0x1aca512c4df1449) (w 0x22578c6a715a2 0x9045054af381be 0x49400c820100d2 0xdec506813d04ca)) (q (w 0x5cc0bd866e86f7 0x2bd60678a88941b 0x16ca57bc0f704ed 0x5b43454af98592) (w 0x33c08d4afb8d96 0xb543ba830895fb 0x1e3c124877495ff 0x1e3e157826504be))) (q (q (w 0x2b5c580ca6d0ee9 0xc3416987749607 0x1dd431b42d38626 0xb4e16982a3119a) (w 0x53a31bc2f103e1 0x1e60728079148a 0xa22522c4cf0ec9 0x136c0f8824d027e)) (q (w 0x8e0308022827f 0x16ca144c4c5141d 0x273a146c28d0526 0xbc43fb44db8576) (w 0xbc42a64b058faa 0x2a361788a8c960f 0x2c260b481710c91 0xa22585c19d1049))))) (q (q (q (q (w 0xb9c4a94289833a 0xaa411c807e92a7 0x18409b813d028a 0x3ae075878a961b) (w 0x18c3c5c12503e1 0x2c3e154813d0272 0x2c4617582e503e1 0x4fa33bc6770cd1)) (q (w 0xb741858237047a 0x118c2358352827f 0x150c039876e9627 0x5a409c814b0552) (w 0x7fe0ff85348edf 0x220a5c1230295 0xd1a059c0b30186 0xe8c00440c3871e))) (q (q (w 0x28ba58ac05300b2 0x227c0f84b17848e 0x49457f489f8552 0x2209cc13915ff) (w 0x90c0344b198116 0x4e409a830906da 0x22034caff05aa 0x265413b413581e2)) (q (w 0x1e643ea81b705d6 0x6f457b41398c4a 0xabc447878686db 0x1f5458887a08c4b) (w 0xf40ee4af78572 0x157c0bd82d295ff 0x14c07281189637 0x52e06f814a963b)))) (q (q (q (w 0xc4c58fc23d05a9 0x1dd446249dd93ba 0x15e2462c2b30546 0x2c2a04ec09d014e) (w 0x65c58840a795ee 0x13140f14af7904a 0x1f5457b4b218382 0x283e0ce8a0e95ef)) (q (w 0x2c8e52188751531 0x206e588881b03e1 0x2962592c8cd0619 0x29bc2594b2781ce) (w 0x21d42584a6f898e 0x1a1c051866e9653 0x1d362a8874c9657 0x21d2539c55b14e5))) (q (q (w 0x131c38f875f0446 0x2cb613a84f104ee 0x1bea597c4c70a15 0x2cc6264850b0ab6) (w 0x28dc287810f07e9 0x1be41e18b310992 0x43e1d884f909fa 0x13f408780a70df5)) (q (w 0x43e0cc884a814f 0x1a2053c0a70d5d 0x1a6156870f0f0a 0x236a387c39b06a5) (w 0x26fa28dc1f10a36 0x14c00445818b02 0x236e02888f88f0b 0x7c2442c2bb1109))))))))) (q (q (q (q (q (q (q (q (w 0x212c0f848f9899e 0x84c3ea8a3d1152 0x99251ec1e303ce 0x13e437c4b05960a) (w 0x2cce02c87849663 0x126424b82070f75 0x67426489cf1156 0x2cd641984968f77)) (q (w 0xa941324b378932 0x13243ec4b398172 0x36c2b88aaa9677 0x2a241e383170632) (w 0x18743ad87ff0766 0x1bd419384a50c32 0x2f400480251642 0x1a3c3dd8413012e))) (q (q (w 0x6a410986ed1672 0x2ccc0f381e31676 0x1afc264819d0746 0x9659880a709fa) (w 0x9944558529092d 0x18660ce8a3c81b7 0x132430ec3a31666 0x180a012c0251662)) (q (w 0xaec447468f9562 0x20d424b475b8f4a 0x13242458a0f0bde 0x7c41947a5833a) (w 0x1bd200fc499092e 0x13f435f46f589fa 0x78c01e81088d7f 0x165c30d84a50352)))) (q (q (q (w 0x3644df86030bfe 0x19cc37a83270d7e 0x13243dd8097033a 0xfd42ad83b10f4a) (w 0xec4264850f0a16 0x9459880a70786 0x9941248770804b 0x17fe15280a784be)) (q (w 0x1bb211fc23f11b5 0x13f4367461b89fa 0x1bb617189b08d7f 0x1a9a012c0250d5d) (w 0x153a37ac67d056a 0xc843e8477189c6 0xac628982b08f77 0x1f52419c5e30689))) (q (q (w 0x163241ac0cf117a 0x25ac37e488f936a 0x17c454448db8dd2 0x53c52a854e8be3) (w 0x26d60df8a6e92d7 0x26fe52180370916 0x1c7a012c5010049 0x6fc51782770a82)) (q (w 0x283e43980088a83 0x182a2a0c4c70a81 0x93c0044a2f92fa 0x29561758278947b) (w 0x15b24fdc32313f5 0x10b41a9456d8486 0xce425b4ab1883e 0x2be61628af89643))))) (q (q (q (q (w 0x2cee26f82f11099 0x10ec22185f50e01 0xb4c289813e967b 0x2c7e58f830c827f) (w 0xc4a49bc93700bd 0x23160bd88c5163e 0x27ba58fc21503f9 0xc8c3834b3f87ea)) (q (w 0x1c1e25884af0352 0x13841c4838b0fe5 0x89420088648fe7 0x2d06273821f0446) (w 0x144c2a483890fed 0x2d1626187689687 0x99412f84ed131d 0x2d1e28586af131f))) (q (q (w 0x2d1c5a4c2af0d5d 0xc3442a82d4968f 0xabc5068b4b95ae 0xf0c4bd83f508de) (w 0x9244144a0d8cca 0x20a642a81f10a2e 0xc3418982150d5e 0x25ec08a8b490a16)) (q (w 0x14041d88b47141a 0x10ec3ab8aec822b 0x144c2a487f709aa 0x4543654757864e) (w 0x28363f98b40822b 0x133c425891f0929 0xe243bb881b0246 0x122c26184e10716)))) (q (q (q (w 0x87c432449581ce 0x125624a84e70672 0x267413b82eb10e9 0x12560738495038e) (w 0x207208ac8630229 0x58c023477782c6 0xec41fa850c808f 0x157423781010786)) (q (w 0x1a3c544481d822a 0xc4415182408d1f 0xbfe16d817705fe 0x25ea2ebc5d71649) (w 0x1574438486387ea 0x189423f850c933b 0x157404b86af14a2 0x1ab439286a488ff))) (q (q (w 0xc3416f88288c4b 0x142c157817b15ae 0x267423f86250e4b 0x4041e183b110c6) (w 0x1a7223fc5010aba 0x157423f86930e4a 0x22c40fe447f8a02 0x10bc0c2887d09da)) (q (w 0x241433e82b514e6 0x6162ae80970146 0xb6c0bd80cf0bad 0x20ba2ebc6ad0d1e) (w 0x6842478adb1592 0x91c482890b108e 0x1344ce85d7055e 0x157428581010762)))))) (q (q (q (q (q (w 0x68456c4185830a 0x241448588471346 0x61434982af048e 0x2074280847f10c6) (w 0x40401283c30762 0x15cc4cf4025822a 0x94365411584e2 0x1f5452288d8804b)) (q (w 0x13920c2c7f705e2 0xfc44bd447f843e 0x9425c81d28baf 0xff41a940258d96) (w 0x960128b3087fb 0x79201ac0350965 0x137c4bb46258eea 0x12c2349c52f119a))) (q (q (w 0x20ac0ef46ad89be 0x29b40ce810f0eea 0x145c42247258916 0x2ca4259481d824a) (w 0x51c228873c9053 0x13343b2473d829e 0x17162e2826c905f 0x1ab60f8882b0d59)) (q (w 0x7c2422c4250a61 0x2c4c2fa48639132 0x22660ab868690fb 0x22c628a84250a65) (w 0x18da46cc1a913f5 0xc9c3df42e985d2 0x1efe27489368c6f 0x17b2426c4e51099)))) (q (q (q (w 0x39c08f490b9622 0x17d621d85f4926f 0x218a47cc51711f1 0x218e29984cf1622) (w 0x25de26684370a59 0x26924d1c5e9158d 0x1344a149fb941a 0x2cec154494382ca)) (q (w 0x23e429a4a0d8a62 0x213247cc2a90a62 0x70c52a484d9686 0x1340ab87c0948b) (w 0x133c0ff884a8f83 0x12560b4849483ff 0x27ec35d80cf14e9 0xbd41e18169092a))) (q (q (w 0x125637489a5004a 0x21da52ac55b10e1 0xccc2594a7389be 0x1dc1128b209593) (w 0x91c309422580f6 0x100e1f184028c27 0x2ae2460c2471181 0xf845114ab987be)) (q (w 0x146e152851a9447 0x277203cc00700f1 0x13743f949dd82e6 0x1c9626287248fe7) (w 0x128a10ec21d0449 0x13b440041af835e 0x4fe2aa813e844b 0x1dfa1bdc16906f5))))) (q (q (q (q (w 0x10d44c644a38576 0x1dfe15d80c704ca 0x8fa400c55b10b9 0xd4403c423f82d6) (w 0x52e056814a80f3 0x2312034c16d00d1 0xaa443148c58abe 0xdee05c837a8553)) (q (w 0x20fa431c16b1619 0x293a41fc51f0986 0x2a0a512c7f7144a 0x22c1394ad7809a) (w 0x97c0d080cb1622 0x32e1238825108e 0x154445d82ef133d 0x20fc42186fd048e))) (q (q (w 0x22ee3ee858c908f 0xbc41a987d51295 0x15440c2846b08c6 0x1bc425f85510eae) (w 0x211c34f86fd0d76 0x14d241fc843107e 0xaec2178825091e 0x267e10c81f0908f)) (q (w 0x1bc2390c71b0e41 0x594086858d12fa 0x143c26186e90886 0x4041e183b107ea) (w 0x295456dc025009a 0x1a3c41a80ca95db 0x2bb442381010de2 0x156c02683b10a16)))) (q (q (q (w 0x2b5a065c6bb15b6 0x32c16580d90e36 0x13544a740cb804a 0x110c4d2815f0826) (w 0x2b54347c6e90d16 0xf0c1d8888307ea 0x104c4b8471b804a 0x1a2c378844302be)) (q (w 0x1c6c3398ad50dd2 0x1c6e35d80250196 0x32c41ac9630ce5 0x14dc24a471b8e36) (w 0x9406586730d1e 0x1a3e31b86f0892b 0x253e01288478dd2 0x9438d8495108d))) (q (q (w 0x1bc2065c0cb106a 0x32c34f4495897e 0xfd2065c843107e 0x11ec0a7471b8ab6) (w 0x228c01b822310b6 0x1cc53788650962 0x11ee0bc848b0376 0x1c6a41acb0913f5)) (q (w 0x27fc06d850f022e 0x210c06dc619033a 0xf0c1d880cb0992 0x45e27682788197) (w 0x1c6e58888b71035 0x1d92065c0cb0df1 0x1d96289887d11e2 0x1a2a40dc157020d))))))) (q (q (q (q (q (q (w 0x25c3cf883f8146 0x110c20987a8908f 0x1e7c42386790cc2 0x59433047a9812e) (w 0x2cac3d4884782be 0x25c3cf87f9019e 0x29d437e479f804a 0x19cc01286bb01b2)) (q (w 0x32c42186e90f3e 0x25c07387f88f3f 0x1ea63cf80cb1086 0x18444f687631069) (w 0x14fc32286430baa 0x33c4a789a509aa 0xf0c35d82cb0e76 0x1a7c012844305ea))) (q (q (w 0x1e7c3d486e90dfa 0x6b437840258df2 0x1d8e2a881848e77 0xbc42a887570de1) (w 0x130c3ea88c30d76 0x25c28584b9131e 0x942a888430196 0x1dc2012c6f90d3e)) (q (w 0x20123abc46b05e2 0x1dc624584c309ba 0x25c3ad883f0ce5 0x6b419385808eb7) (w 0x943ad80ca8f3f 0x1be401289631086 0xf0c1d880da804b 0x9426480251086)))) (q (q (q (w 0x29e3ea80a6804b 0x1a7a012c0250df1 0x130434f40cb897a 0x172446c853e81b7) (w 0x1cd438a84430fc2 0x1144242475b8c5a 0x13e40124451883e 0x1d6e165875a804b)) (q (w 0x14fa3d4c4f104e5 0x13c426a82790586 0xc8c06784b3096a 0x1c5439a87e10792) (w 0x13a429848058886 0x20fe12686ac906b 0x1c9a45bc2231645 0x2b1c17c472781a6))) (q (q (w 0x1b6451f86e891b3 0xd7c1a948f18df2 0x11444a7c48914ca 0x144c2a88a0c88a3) (w 0x2a541c889a292e3 0x110c54889430a7e 0x165c30a858d0e6a 0x263e0b2804d021a)) (q (w 0x1f0413d822b0ef9 0x1a2c14581f1081e 0x102447c853103fe 0x250c23a8a950722) (w 0x1bf42898a730bea 0x1854570898f107a 0x4342c785970b7a 0x122c28f86bb009a))))) (q (q (q (q (w 0x269426a81650986 0x1be4261802511e2 0x7fe33986af0d3e 0x2d0a13dc0b50b81) (w 0xbfc32e45c185ba 0x110c57845f58a3e 0x200436c465d8876 0x130c0e986ca8f83)) (q (w 0x10d44e841ff83fe 0x1a4e34987449287 0xc7c07f801d0781 0x7fe0ff86f8803b) (w 0x8ee187823b03f9 0x432112c4430449 0x1342608745920e 0x263e27d86a4920f))) (q (q (w 0x268e0ff8907130d 0x1f824e8c4fb0d4d 0x59436547e1867a 0xc3c40e824093f7) (w 0xb6c3298683056a 0x8ea2fac0250bea 0xb6c32c868b056a 0x283627d867c903b)) (q (w 0x2072539c04d0211 0x58c0a989fb0bea 0x2b9c44645f582b2 0x5642fa86b50c9e) (w 0x17d64d1816502c6 0x193e01284fb0d51 0x1aca40ec4ed0551 0x5944e8488d89f6)))) (q (q (q (w 0x2b56260850493a3 0x49409882410109 0x1d42398147071e 0x194c36f83530886) (w 0x102421a8437084a 0x9436c4075804a 0x14cc4b984b2810b 0x9e408b840109e6)) (q (w 0x2b2c00481c700da 0xfdc32c87f50916 0xf0c0678075010a 0x15540b1815308de) (w 0x140c56a86330c22 0x268c4e882b505b6 0x165c53981ff0bea 0x1d60ff8ad50c6a))) (q (q (w 0x7fc03a81591419 0x263c0ff89871346 0x207413a407583fe 0x70c0f84125838e) (w 0x109627d86648263 0x7fa03ac1ff00ea 0x2b544c3443789f6 0x31409280088beb)) (q (w 0x1fd415e8063027a 0x193433e806383d6 0x5840ab84291216 0x10dc35486a70d56) (w 0x54c0128075019e 0x31409e41259346 0x49453942bd80c2 0x7fc2fa86350b2e)))))) (q (q (q (q (q (w 0x10a4031890a824b 0x5141cc808080c7 0x31401e8137024e 0x33c4ca810900c2) (w 0x10a4325867b00c6 0x1a5c34e816102ae 0x165c03a81250d32 0x7fc01285f50c6a)) (q (w 0x7fc4c789a302a6 0x133418e849a80c3 0x7f40e1811680c7 0x1aaa040c30f0a62) (w 0x1d60ff807509f6 0x2914278821d0e79 0xb6c04082b5119a 0x157c21483c3019e))) (q (q (w 0x18d42cb898714e6 0x193c03a817b0bea 0xc4a030c06103fe 0x263a03ac30d163e) (w 0x7fc21281ff00c2 0x1b6c26387e680c3 0x2cb2040c0250786 0x2cf2092c1bf0a82)) (q (w 0xdc3af4127965e 0x49209bc4c7136a 0x1c020a2c3c3137e 0x13543b283c70c02) (w 0x2cbc5218a990646 0x20fc2b34161824e 0x6fc0678b1104f2 0x290c087832313c2)))) (q (q (q (w 0x1b340b2848b098a 0x5160308161028a 0x200c43e8a3b03c1 0x290c54c8063070a) (w 0x6fc1e1848b098a 0x7c20fec259031a 0x122c55641ff842a 0x9640c681fd0a52)) (q (w 0x18404081450516 0xafc0b5885a8103 0x934551820703e2 0x1f4161865b04f2) (w 0x58414582fd05f2 0xf40678409071e 0x434083847508ee 0x49c59786cd02ca))) (q (q (w 0x2014381407d837e 0x494067810702ca 0x1f437c81bf098e 0x16f42ca86110b9e) (w 0x147c04085bb0b7e 0x26fc596407d80c2 0x1f437584c70ed2 0x1abc03081bf0786)) (q (w 0x156c597407d8d76 0x20cc2c940818df2 0x5160628862824f 0x1f20b0c4c7147d) (w 0x2cba03ec0610102 0x247c0ee40818aba 0x4c1fb83bd002e 0x2654279824d0eea))))) (q (q (q (q (w 0xb6c469827101e2 0x1b6c1e181bf0f1a 0x21d20fec0250102 0x13b4258875f1172) (w 0xe660df8531106a 0x9c4550802d1479 0xc0418186250f42 0x6fc1cc82a3119a)) (q (w 0x157c16984290d26 0x20436d81fd098a 0x20435e402d804a 0xb6030807d005a) (w 0x3fa030c4fb0d5d 0xb203ec48b033e 0x15c0a2402d80c2 0x15e07b80f10012))) (q (q (w 0x516214842f0d05 0x16ca0fec8b71531 0x2892169c28f052e 0xc06289855308ba) (w 0x22016c02d0ce5 0x2d42bf4303816a 0x704181889e816b 0x43c03e84b50376)) (q (w 0xf2c26a83230916 0x1a3421481530a76 0x1ffc32284c5147e 0x206c16585c70b0a) (w 0x3640838061142a 0x5843664303805a 0x23e2181c0610606 0x14240a2868308f6)))) (q (q (q (w 0x194c263855b1036 0x12418186db0d86 0x18406c83c30212 0x1b0a181c02d004a) (w 0x28541ccc6cd02c2 0x94181858d0e2e 0xc0e030802d01b2 0x14ec26a848b0e0d)) (q (w 0x16143758645098e 0x36450a89c70596 0x10de06c87a6877b 0x29bc01b80330801) (w 0x6a424588650586 0x110c1e485830e52 0xf0c1de86cd0d8e 0x36408381530a6e))) (q (q (w 0x285452b86c6877b 0xef42c687170e2a 0xb403080d90606 0xef618087008607) (w 0xef451f83010dbd 0x9440d8145098a 0x10a40b083bc828b 0x1b7c2ad82b082c3)) (q (w 0x292416181610db6 0xe640a2858d0e2e 0x25c20a2c02501b2 0x1bac36a86ef086a) (w 0x36440d89c70d0e 0x18437c4161804a 0x1bbc4dc89e48563 0xca41ad83408733)))))))) (q (q (q (q (q (q (q (w 0x167c1c981b308f2 0x10f422085a50efa 0x9640fa82fc877b 0xef41e442598526) (w 0x16942cf81b3004e 0x12740b2825901b2 0xb2416280d904da 0xb0c06c83991492)) (q (w 0x174c30a82b11492 0x16f438b87150bc6 0x16342c985950b2e 0x5140e781610b1e) (w 0x1b2c01680610606 0x5862218436828b 0xdfc113878b0299 0x21c032839d0702))) (q (q (w 0x1b416a81b380fe 0x90c00481c1047e 0xad421a82bd016a 0x5640b1868d0cb6) (w 0x424083803d02a6 0x1bac01286db01b2 0x5842c64259918a 0x96646286eb04b2)) (q (w 0x2d0c0ac82c30e41 0x1a3421488590dd6 0x1c0c38089a10d26 0xbd404086db04b2) (w 0x18406c851f028a 0x516357802d004a 0x27ba12ccb4310b1 0x130c478429387d6)))) (q (q (q (w 0x10ec4c883cc8607 0xc0c52b86fd13ca 0x292413682c30352 0x2b5c2c687170e2a) (w 0x9403080d90d3e 0xb6158802d028a 0xa4a0a2c71514ad 0xb433942938ab6)) (q (w 0x12c41c28352805b 0xefc415831d0966 0x122c27585170a2a 0xc741a94303898a) (w 0xe6627d86da86ff 0x18221dec4fb0df1 0xca4388445d82ca 0xc7c00443298082))) (q (q (w 0x225c166837888f7 0x110c1c889ab1522 0xca606b832886f3 0x142a25ac0d914ad) (w 0x26fc092c4c7024a 0x142635d82b10786 0xa4e15882930dd1 0x184452f837908ed)) (q (w 0x23621bcc4430bca 0x16a40da8257031e 0x16742bb83790ba6 0x63e052809b0ade) (w 0x20143df81c30551 0x1a2c054818f0972 0x1c5422180a1093a 0x40c08280d70e6a))))) (q (q (q (q (w 0x5160a2869f0d96 0x5940c7c83b0215 0x95e0a286cb0b1a 0x5ac58781eb1215) (w 0x10241ca868b0cb2 0x33c081847508ee 0x25c0a2860b04ae 0xb435d84430142)) (q (w 0x267414985090562 0x1b2a081c0850562 0x2040a2c0d914ea 0x8ec10482d484af) (w 0x1ddc085865902a6 0x250c02687a70b1a 0x1a2c054869f056a 0x28404b81450aba))) (q (q (w 0xa4c12b844301b2 0xb6081802d0562 0x941588a550da9 0xf0c59f4145805a) (w 0x29d4361855d08de 0x40c06c82b1028a 0x8ea016c025005a 0xb1c493410385be)) (q (w 0x82617e82f9028b 0xdfa016c02d0d5d 0xbc41134257874e 0x137c0dd823900e6) (w 0x1bf2113c16b161e 0x1c24085402d805a 0xef45a2802c8473 0xa4e2148300805b)))) (q (q (q (w 0xd4a1bcc02d0d5d 0x5ac58743bd899a 0x11dc14e89088a13 0xde43394529952a) (w 0x15fe0fe827086f3 0x1d2037c06f00fd 0x130c403407f8abe 0x53a158c3790562)) (q (w 0x86c466458388fa 0xee22c7c3110626 0x2d0a2cfc421074e 0x2c400445a58a5e) (w 0x16f645d81068b77 0xb8c35782590e9d 0x5cc06088a48b7f 0x173e1f7897a8b8f))) (q (q (w 0x293a2fac3a709e9 0x452300c51305e2 0x49c086411595b2 0x17f41a24127864e) (w 0x126c0d383be8bfb 0x2c441b68008834f 0x24027806e877f 0x1454508806080df)) (q (w 0x13ac0d346258852 0x14b415982af09d2 0xd4c1bf84cd136e 0x29920d3c4290c4a) (w 0x4aa312c3ed0312 0x1ec0a7814d011e 0x23340bd845b05aa 0xd4415982b50546)))))) (q (q (q (q (q (w 0x13ac4ea890e80f7 0x12da047c4290a62 0x4ae27081c50666 0x1bc43cf81150d75) (w 0x32405b80090256 0x7c406d8061011e 0x20d426784ed0a2e 0x19cc03d89b70a62)) (q (w 0x1ee21486250d3e 0x1e1c0ce84ed04b9 0x13ac516408f855e 0x22fc3e781d8822b) (w 0xfac2148a02829b 0x145446a859e83b3 0x14c424681148667 0x28b208ac429136e))) (q (q (w 0x10a41bf83bd1426 0xfac08a8a3e891b 0x167e25f879e822b 0x189634481590ce1) (w 0x11e2326c2d3153d 0xbea20bc393082e 0x1934164864f8456 0x1936166864e8593)) (q (w 0x191a327c1870475 0x1a2a33ec66102ba 0x18234bc6af121a 0x1af6365869d855e) (w 0x1b2a36fca410de9 0x16fe37e84fb0b7e 0x193c37ac3950cb1 0x11dc204853d0586)))) (q (q (q (w 0x18cc39a861108ea 0x36c282464f8c5a 0x213c085464f8c9e 0x18d404b8597120a) (w 0x36c282804d120e 0x19cc27d86af0e03 0x1af434f84430c9e 0x71c13845bf8b7e)) (q (w 0x13ec2e386ae8c9f 0x10d408188f88b8f 0x5640b1868b0cb2 0x1af40a985c70ce6) (w 0x235a081c6cb0b7e 0x103c1c885e9153e 0x184423a8477152a 0x141431a86330baa))) (q (q (w 0x1abc486868b01b6 0x1a7c145810309f6 0x144c300854a8b7f 0x1f542718b068b8f) (w 0x10c41a984fb0d5e 0x16fc21d85c70842 0x1e7403044318dfa 0xbf22dfc15f0d16)) (q (w 0x17542cb87dd03a2 0x74606c86350c5a 0x1bc424584df0e0d 0x74428284b90196) (w 0x230c35d41d181b2 0x1a7c03087d503a2 0x1bf42df84310ce6 0x17120e8c1030516))))) (q (q (q (q (w 0x13043044431835a 0x24642f445bf8596 0x1cd43088a95053a 0x8b4563862d0c66) (w 0x110c31786090a0a 0x32c52e86f08b8b 0x91c34585c50972 0x13ec357890d0faa)) (q (w 0x1a7c14585bf0d76 0x1a2c48680608197 0x74406585bf82be 0x61403040cb8206) (w 0x18cc30884750876 0x1a2c0af84090a0a 0x1bf42898531086a 0x33c112418581b6))) (q (q (w 0x14c43b386bb14ae 0x61422184750812 0x18b439a87150196 0x40c28286330c22) (w 0x1ba406d81030b7e 0x1f8446789aa8197 0xa7454a84771232 0x6162f3841a8207)) (q (w 0x40e22181590205 0x90429982031415 0x244c081867283a3 0x80e02188ce8207) (w 0x1aba021c0430345 0x8b417e41a391ae 0x7441324297852e 0xabc56284ed0492)))) (q (q (q (w 0x196427d86af0ef6 0x10243658025072a 0x18cc308847708ea 0x110c48941d18a0a) (w 0x7460e8851f0837 0x18d42cb851f0205 0x184431687350e2a 0x7460e885050c66)) (q (w 0x1a2c27d837b0d5d 0x60c05d813d00ca 0x140c23785370ace 0x1c041bc41838d16) (w 0x1bc415a81830ce6 0xe54382868b0cb2 0x140c29b85670812 0x184423b84751222))) (q (q (w 0x32c34f81d10c66 0x18b438a851f08de 0x32c28f841b0a0a 0x60e34f84c108de) (w 0x27220e8c249135d 0x2b1408c84f3009e 0x1a7427d86af0ef6 0x54c01283c9019e)) (q (w 0x1964282862d0e2a 0xb0c0e8437b82ba 0x13ec357853d158a 0x57432c837b0a56) (w 0x244c282862d0e6a 0x1dfc030415d8a3e 0x32c0c1815d0d16 0x32c28f841b08de))))))) (q (q (q (q (q (q (w 0x1aea0aec6cb08de 0x1bc41bc8933134e 0x19cc221868b0e0a 0x165c28f89130206) (w 0x18b439a87150c6a 0x57428286330c22 0x36c365846f0196 0xb2427d81a28207)) (q (w 0x17540aec69f0bd2 0x11d420784170c6a 0x184423b83910206 0x140c2b385050c66) (w 0x40c17a846f0196 0x17540ae81028307 0x18cc30884170c6a 0x60c21e84410a0a))) (q (q (w 0x11bc06585030ace 0x11d20aec10305ea 0x220c1c43d081e 0x48c4348607038a) (w 0x1dbc0f581ef043a 0x1bc4067848b0a12 0xf1c38283c90646 0x11dc1c783950cb2)) (q (w 0x184431687150786 0x1a2c05d84350c66 0x181c39b814e8347 0x196428482f100e6) (w 0x5a40a5838f072a 0x142454686f08297 0x12c19f8659064e 0x11e40c28a5f06b6)))) (q (q (q (w 0x10ec220843d0296 0x1a2c21a80bb0346 0x9428f85130d3e 0x18442f2846f0196) (w 0x159c0ae85050c66 0xbd423780cb0a06 0x80c4d5414b8206 0x165c34f86730722)) (q (w 0x60c31687150c6a 0x18cc3088a9508ee 0x42a0aec14b0a0a 0x134101834b1352) (w 0x165c34f8673082e 0x18cc30881830c6a 0x14140a5815d0882 0xa2c45f82fc82bb))) (q (q (w 0x13341b889d700ca 0xaa43ab835306fe 0xfe41e480d90d76 0x19cc28983730c0a) (w 0x147c34f85670d16 0x11bc0658503004a 0x52c31a85d505ea 0x18b438a8a9502ba)) (q (w 0xe3c08184750812 0x1414319861108ee 0xf1449c83c080cb 0x134483810b012e) (w 0x11bc28183c307ee 0x18cc2f286350b2e 0x1a2c21a86730a0a 0x52c0ae80650d3e))))) (q (q (q (q (w 0x48c02a800880cb 0x714109876f1016 0x122c43480cf0eae 0xc8c45086f10792) (w 0x7ac0f780730f8a 0x144c21a80bb0a12 0xf0c2b3868b0cb2 0xbd423780cb0a06)) (q (w 0x57c282862d0e2a 0x48e081806502ce 0xd4c382812b0ce1 0xeec18e84ef074e) (w 0x2b2c00485090782 0x10920a5c27b086a 0xf0c1fb814b018e 0x18b438a846f0a06))) (q (q (w 0x19840b386470a0a 0x194091816502be 0x2bd437841238206 0x1cc1788a8d029e) (w 0x52e28986590a12 0x52a0aec4d50b5d 0x1c5434584350176 0x48c2b3843b0c5a)) (q (w 0x1940a9815f02ce 0x140c08182f50a0a 0x594339846f0196 0x19606d810300ca) (w 0xc4c18882211199 0x90c02d8187010e 0x40e05f85ba8197 0x29a091c17110b5)))) (q (q (q (w 0x13ec0a5c6af0ef6 0x196402d817110b6 0x9423b838f072a 0x1414319861100ca) (w 0x1941b780608307 0x60e0c1815f0d96 0x1dcc34584db0d5d 0x194012818309f6)) (q (w 0xc2416188fa8307 0x68e4ad8504830b 0x1bc43eb83270f79 0x52c0ce8a8d160a) (w 0x144c01286af0ef6 0x13ec28286330bca 0x84e03281830876 0x52c32c8b150245))) (q (q (w 0x48e1c783950d5e 0x13ec09182130df9 0x60c2218065004a 0x52e06c8a888247) (w 0x60e052809b0af1 0x2aac23b833d0799 0x2c04c8571082e 0x1a0411386508427)) (q (w 0x11e43c784090d92 0x28cc024833d0cba 0x84c0008ab30796 0x42c04b800b004e) (w 0x606c8025020e 0x268418782430c91 0xf02005c2e30aaa 0x31c21a88e70e46)))))) (q (q (q (q (q (w 0x1a04353822187ee 0x5640b186df0016 0x1c54308800102a6 0x18b431985850b2e) (w 0x13ec33b85050c6a 0x11bc28183c30a3e 0x629b812300ca 0x882005c1230ce5)) (q (w 0x89e33082218576 0x184431687150425 0x18d42cb810b0c66 0x884345427b8a0a) (w 0x140c1e1827b0d5e 0x42c2c2802708de 0x141431a8597138e 0x48c27d800b01b2))) (q (q (w 0x1992110c0650002 0x8840b2815f044e 0x140c1e1800109f6 0x6091806508de) (w 0x22320c2c2430309 0x1b44109869100d2 0x25c01383c90886 0x1c5430881070216)) (q (w 0x18b431985850b2e 0x2c06c85050c6a 0x19f2034c00100ca 0x1994157877f030a) (w 0x194282862d09f6 0x110c334806902a6 0x61609180010cf2 0x61428284370c59)))) (q (q (q (w 0x1b40d481b28443 0x9b41618051047e 0x90c15e8a490012 0x197c15a8435016a) (w 0x88422186d10d22 0x58c28286350b0a 0x54c0c280d902b2 0x4032846f00d2)) (q (w 0x19c4262875a80a3 0x172429f83c7093e 0x19433c84430596 0x18b439a87150002) (w 0x1a609180510a0a 0x13ec35985671219 0x42c01382130d22 0x59406c89c7096a))) (q (q (w 0x165c38a861100d2 0x18d431686330b0a 0x402882f50a0a 0x1f52000c46f0a06) (w 0x9e12382b912a6 0x6fc2bf40519616 0x6161b6878280d3 0x1f520d9c2e10d01)) (q (w 0xa2c22e82c30f42 0x1fda110cb0b0427 0x612113c55511d6 0x1ad4309813905de) (w 0x1e343c14227844e 0x1b0436886130272 0x1aea09cc43b044e 0x207c22c42278002))))) (q (q (q (q (w 0x1e644128097032e 0x89c11fc247004e 0x18428286350b2e 0x882136c00b00ca) (w 0x9b43608613132a 0x19456784430272 0x4e6030800b0002 0x65c110c2e704e1)) (q (w 0x4fc41286c90f86 0x9e12381cf004e 0x18409c8a5b0d91 0x4013806900ca) (w 0x18412380650272 0x18d42cb823e804f 0x89429840698a0a 0x33c58b82130dee))) (q (q (w 0x102403485670b6e 0x18cc39a861108ea 0x9c17a85050c5a 0x4e4005846f0a06) (w 0x9e0328061044e 0x1a437b8995162d 0x89c30980270886 0x4e4030800b00ca)) (q (w 0x197c475882c804f 0x194402b896a80d3 0x6cc47b82ef086a 0x1a202bc1530a26) (w 0x15c34886d1056a 0x15e0a9843b0886 0x1b2432b82b50ad9 0xde402b8acf0c4a)))) (q (q (q (w 0x54c000812300ca 0x9c0b1815902ca 0x1eba000c2270016 0x1dfc3cc87b70f1a) (w 0x56411380011482 0x194005802702ca 0x291c39286ca8003 0x2e030800100ca)) (q (w 0x1862013ca470001 0x15e33983a30f0a 0x1c8c27a40698972 0x144c35682a70492) (w 0x1a453b86fd0247 0xa24245807d14c6 0x425c8065004e 0x2e030800b0d76))) (q (q (w 0xde407582e703f9 0x43c19c8037162e 0x2a64521848b070a 0x425c800b004e) (w 0x1822000c3c300ca 0xc9c41b400b8596 0xc6c1188192804f 0x17ac2fb85d9072e)) (q (w 0xd0c1a283570b62 0x512032c449088e 0x43430482fd11ea 0x18d42cb85d502ae) (w 0x19438240eb8a0a 0x4e600086e880cb 0x4e4365807b034d 0x1ec2af86ca80f7)))))))))) (q (q (q (w 0x5d4228407b8272 0x4fe21283ed0852 0x1aec54980650df9 0x19619380250d5e) (w 0x434f879f009a 0x18b438a86350b56 0x4fc28286330bca 0x4fe06d813900f6)) (q (w 0x259427984931461 0x1dec1f687470e5a 0x95421480250ce6 0xc6c4d485da828b) (w 0x64e0ab82030216 0x9c48b83570d16 0x17940a2869f009a 0x141431a86330b2e))) (w 0x4fc4868025064e 0x4fe03d813901b6 0xfb403080c1164d 0x30c6bb0ce6)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1139527811834060887),(5,38387859353240413409828896),(6,10920940888539839766533),(8,515044718053547161499015979150),(9,792726454291046533),(14,8560307184677793996933),(15,1044959372592316565),(16,8707908162161353261224),(17,59243416400319521383055493),(18,16979255381),(19,99135754595085518851350553),(22,76473081297118850762317849),(26,8560329705973257265287),(31,10330424401798990340103),(33,10330415394599735599109),(35,10330613552982870097937),(40,1148557005482795177),(43,9335097435927727865880),(47,9187550532977523703905),(48,1013427022267334680),(49,1139534964834541732),(50,255944746787610400625005891861411724607182824387452936),(52,9334867745747178954776),(55,435807790236709231395010084996),(58,9445872497404247769248),(60,8191286701821307068551),(61,9335011860384760651840),(62,1044962121438535813),(63,9335065932172424085664),(64,1139547610426122409),(66,16980279383),(71,9445872497404247711913),(73,116010960257179),(74,968371786755506323),(78,1842018978516606982),(83,1139510223205376148),(84,1139532205316579349),(85,1004420927289540672),(89,99516339626118),(90,8117526762517664342163),(97,1477295583722504200),(101,77380587444692400922108049),(109,11275280489),(110,3173083187703512612868),(112,100615582834820),(117,21103948862158756764191021976927666182),(127,1044959372659425413),(129,117108257235078),(135,1139538264241578153),(138,9445872513349314060476),(139,1130507972356915350),(145,42374274389747919354812997440434962601),(146,1121523313090568342),(147,257522661221307948269782073352),(149,1040455772629491847),(152,1040433780786299047),(154,100615448477828),(155,75264155684703895750516887),(156,1139533865322225751),(159,77380587467196651941978199),(165,1540287703248461849),(166,89466119110256491940356132),(168,67103426665348848495566983),(170,10330307299411780313096),(174,1148555358832025663),(176,15237582615368918556697),(193,1842001386330562566),(194,64382310481485262136451204),(199,1261100256788160534),(201,46524744630104471983420133347678167048),(202,732948758678933967724783665156),(209,23690420328),(215,13208337187765825708079),(218,6004321182859828938078344638955526),(232,7121298999747328499857),(233,139104932921537),(236,9445872513349314060436),(244,37478951172067865758367772),(255,105015844151468),(257,10330361346456203501573),(260,122113314269277611589181472),(263,210015244132399),(264,1648378493358686257),(270,1040455773099253903),(272,1148518522240204966),(279,11806208974138261053457),(281,121332028120386471392262094857),(284,29319919473846178935914504),(285,633901772789642017670159401105),(288,106115355779217),(297,18740379517029239962648584),(299,117112150016197),(300,9445881522747323621566),(301,136904768676053),(318,1396149423549374502),(320,8043649714781443809426),(324,127006747828393),(326,1819489987679658030),(329,1148557008704381141),(331,11806208965891655467037),(333,9298194926832661831741),(334,12987079838376621506589),(336,106115557081245),(338,103915996954781),(340,9335178522162437144733),(344,1139537713613406295),(347,100617462063261),(352,9298023808193663434908),(356,122113313990048935858929693),(361,1819489987679600669),(362,12953575596),(363,140200686117036),(368,1148557006153900192),(371,140200551833772),(372,17114325164),(383,1153060605781270673),(384,1148557008704381148),(385,626473528496969908161036492948),(404,423386195876323335),(406,15053002578593220976646),(409,77380587557297238369304789),(421,224306412503116),(430,126034501605920164077404172),(431,9445872495206566863053),(438,104465886945415),(439,959372835650085017),(442,1612345848116158543),(443,108211847831768195266109472),(444,1139537711398584407),(447,119861063303365),(449,972895731106570390),(451,8560307180826013089926),(460,136353669611573),(464,15034097808),(465,99517144965267),(471,1044959372122824868),(478,139104127500494),(479,824253301151383684),(487,103367843486942513972305945),(510,122610379243724),(512,628941247698974383220416757902),(513,999917329071923353),(515,1148538865957093533),(517,1837521980522930254),(523,1585320400316006429),(536,4058752127205888040982),(549,4649007398023202455628),(551,140202833862860),(556,1148518522240204950),(558,36573843402994766265679897),(573,117111210000518),(575,131407076245671),(582,77380587521267341637361870),(586,15435898921),(593,139100368904339),(597,1337638912679927846),(653,1148517422460141725),(657,3579051193653321211912),(660,119696643221686665118744605),(663,140204712665279),(668,1720444883556900943),(672,77682892871240829436764310),(675,9445881521098660233422),(683,140204444549345),(693,213856219611140),(695,216055242866692),(696,218254266122244),(697,1153027620096827559),(698,213858904293420),(699,222652312633348),(700,224851335888900),(701,959366236768223379),(702,1878051627853185044),(704,31435871731111196889497625),(705,77681785922458677255782542),(706,3547447),(707,29319919505397767626555414),(708,13208337187766832390185),(709,4685909893919564873760),(711,9445872482559699771552),(712,3449113),(714,3514649),(715,3547417),(719,463918594066292761),(721,117661971955765),(722,1153061709319626945),(723,3481897),(725,3547433),(726,3542180230654153293840),(729,222105241501740),(730,224854020571180),(734,2029313002487754702868),(736,9445881522746383933623),(737,1445725303736819750),(741,8117540287063797440669),(743,1139547609218162841),(746,3547457),(747,1139547610023469209),(750,999917878962176071),(751,2793801),(752,3449161),(753,3481929),(754,3514697),(756,222657145061452),(758,1040435979809554582),(759,9298280533713791295624),(760,463918594536169494),(761,210560637919254),(762,1126024166355148978),(764,92368640614409),(765,1261030437799796758),(766,31435023104301719850500104),(767,815247201408360596),(770,307037240588872628475169177628),(772,4464580475937247166496),(776,3514721),(777,959367338091946117),(779,3383655),(781,138553498271829),(782,1139538261221646489),(785,1121515609998917656),(788,9445746394417134698656),(789,66498890031610683836121220),(792,2629913),(795,38387195238940657437827113),(796,7047444454062500708488),(797,103366241173637),(798,38387453479834795660148768),(799,106115557138606),(800,572017632728588375),(806,11806488200064071442464),(807,1040435979809603719),(839,69517920537732896744988713),(841,1148557008704340161),(843,1153060607122374684),(863,138551350698048),(878,99517748904069),(879,1139514613868953628),(886,1148555360644874433),(890,9664471121),(897,1157494381789249600),(898,188023401332823),(901,29319919527889374464344072),(902,104465887043734),(903,1013429776953229457),(904,28412966809682178847457288),(905,9408812373322977894598),(906,3383639),(907,3383607),(908,2547993),(909,67102135271650004267352209),(910,2287643980713353723924),(911,1071984270166614182),(915,3468379716618840866835),(917,1130524467246309524),(918,77380587570808037050065044),(919,1148557009039925461),(920,140202162692249),(921,99516071190662),(922,3383679),(924,10268893316),(925,126447528517671),(927,1148557009912430812),(928,1157562001754161216),(929,972883632652992648),(930,4464580457792821952520),(931,8302025742199402438809),(932,1116981226327769152),(933,136904768168020),(934,1148557009912299708),(936,2064437),(937,3137889),(938,38387453493361538668937248),(940,140200014921878),(942,3579091739247999762464),(944,29319919527907518889558048),(945,1148557009912316085),(948,140204713124072),(949,1148557008301686972),(950,26296534932603932728623129),(952,140204444541135),(953,689132662241525788),(954,106115355779241),(956,9150274193224595308596),(957,84122639433780),(958,3320765255823988736044),(959,139102516584605),(960,117110606307475),(964,990910129817165977),(968,59848580340445931772117127),(969,1153060607526084765),(970,1139547609352544449),(971,9335025395928627650713),(972,103366375415956),(973,105015844151461),(976,855784546259771542),(977,1013428677844189334),(978,9298280536464650838185),(980,124807321936022),(981,7969862734086948462728),(982,9445872482559699689625),(983,117110136283270),(984,972894631594459269),(985,1396185707835744294),(986,869298093920936096),(987,864776896871931929),(988,257511175429753319072771342344),(989,9298203972522206658692),(992,139104932864084),(995,31435650392705809076453384),(996,31435650401713008331194376),(997,1153061709319880926),(998,38387195238940657437827097),(999,83572547723273),(1000,1135034664614461636),(1001,636377653311083269621774983337),(1002,139100905971886),(1004,136904768757913),(1005,990910679572709509),(1007,100617461989524),(1009,138548666343448),(1010,138552693424152),(1012,139102919516317),(1013,1126024165952250003),(1014,77682819084261787967070377),(1015,117110270566547),(1016,106115020243117),(1017,72241841050086835198623894),(1019,1153061709319749822),(1020,100617461874836),(1021,12987070831177568067609),(1022,972895731307806868),(1023,3514711),(1024,139104932864213),(1025,117661570228361),(1027,136904768659609),(1028,1153058409375523029),(1030,100617260753049),(1031,136904768675993),(1032,1441249191900184608),(1033,31435023104310517017395208),(1034,38388006751547118584070173),(1035,140750441808029),(1036,1261090910939324424),(1037,10330469431197724491796),(1040,855784546192687254),(1041,1787959290313760772),(1042,103366375415972),(1043,140750441848848),(1044,9371990951566763212966),(1045,1040433780048076967),(1047,1153061709319610556),(1048,103366375415981),(1052,136904298913985),(1054,141303955308668),(1056,1697914238821498888),(1057,1474645),(1058,9445872513898667016349),(1059,702645111263600673),(1060,99517749108884),(1061,1139538264241578148),(1062,9445881522747927412910),(1064,1261025489527668741),(1065,117112149426308),(1066,1153060604975915181),(1067,117656267792479),(1068,139103053717710),(1070,140754200305877),(1071,67103352950438941372235908),(1072,136903762026582),(1074,136904701427878),(1075,66497856833787026402869393),(1077,8302007728900404797638),(1078,1013430327178879174),(1079,118209782145156),(1080,17181909223),(1081,109413689344135),(1082,139654017376430),(1083,1071984270166646959),(1084,972869339471618183),(1085,7969808689242353901701),(1087,8597155632980245651604),(1088,972865490711134341),(1089,16711999704),(1090,1139510222534189209),(1091,136904701649049),(1092,9445602264932722991264),(1093,999917328869679127),(1095,154488296628246),(1096,127005875388591),(1097,4464580488032411901977),(1098,12986944723789992796192),(1099,1720444883154198590),(1100,8264843959344669401113),(1101,1013431976379195542),(1102,103366240837765),(1104,14362140743),(1105,1044962122310688903),(1107,968391031027835033),(1108,124807187701924),(1109,124806717800596),(1110,9445881521095975510191),(1111,77380587521266241387331744),(1112,1139540462795194525),(1113,824256598411124871),(1114,1040432131183132807),(1116,131403921899695),(1118,100617462079638),(1119,79169199677481),(1120,100617461899397),(1121,9445881522745175892149),(1122,139103321989289),(1123,954848893111279751),(1124,104465887043719),(1125,9335065929974743187604),(1126,139101174472878),(1128,7969952822021810364549),(1133,136899466346592),(1134,118209647976595),(1135,1396149973036507155),(1136,106115154460822),(1137,118210453495986),(1138,118210453495989),(1139,9335025395928627847325),(1140,12987079838376621940768),(1142,1148540514956067020),(1143,9445881522746920779964),(1145,14967038156),(1146,1823973793681547270),(1148,1153060607593136285),(1150,972895730905170070),(1151,14429642884),(1152,8560329705973257527431),(1153,103366240927781),(1155,544958097047887892),(1158,1153060607123431581),(1162,990910129817288852),(1163,12101532530699875459097),(1164,14094897809208430420000),(1165,11806488233050628382752),(1166,25389360799404313821626372),(1168,8523251546600273789063),(1169,8117535783463230546077),(1170,623989487689483388551901184148),(1171,1819489987478298665),(1172,257511175503540295367743766536),(1173,999917329072046230),(1174,25389988096791959782440966),(1175,9335115471767049961629),(1176,2398355985748178763798),(1177,959372835784401053),(1178,89464348038150891455676424),(1179,972878135564640392),(1181,1824027674583752780),(1182,1783495277937418316),(1183,1121517267924459668),(1184,1148557009912430780),(1186,869294244891959444),(1187,70126220951332925597876358),(1188,14093884482798926438455),(1189,1148557009912176828),(1190,8523395679932774531204),(1191,633901772974231070992236191904),(1192,9372081033454781399232),(1194,1148538315999994054),(1195,131407076188294),(1196,140754200223897),(1198,139104932864216),(1199,140204444491992),(1200,9335065917328211574932),(1201,139104932864153),(1202,9335065929974743072916),(1203,126457663250569),(1204,69521536635570077949935753),(1206,140204444418241),(1207,7969817696441138839687),(1210,8191327264458147291289),(1211,1153060609606656157),(1212,7969808679346279424133),(1213,139104932790465),(1214,227056064118871),(1215,1035946675980648595),(1216,118757524643975),(1217,7969961801733610020999),(1218,972865490711117959),(1220,103366241132692),(1221,968379483134885942),(1222,76472675617387814373859476),(1225,100615448576132),(1226,12282159236),(1227,117110136520837),(1228,117110270763141),(1229,972895731307823254),(1230,139104932913345),(1231,131404123218092),(1234,136905171460193),(1236,1842020078028251140),(1238,99517748977797),(1240,9408965514402811355326),(1241,1013430876867567764),(1245,7969961830873688367239),(1246,4612122917624860639254),(1248,137454457340082),(1249,990910679573217413),(1250,887312492832915590),(1253,10330424396850718212115),(1254,1148557009174118590),(1255,103366241099924),(1257,972883632652992660),(1259,9335178530960543547549),(1260,1697904892972556313),(1261,28412966809682178847457300),(1262,1153027620096778393),(1263,1121518367436087446),(1265,1153060607593390268),(1266,1148557009912316094),(1267,972894631594926228),(1268,9408879927867479834831),(1269,140204444549313),(1270,11806353092076256960529),(1271,140754200355032),(1272,999917878962176135),(1273,999917878962151559),(1274,139104932864215),(1275,1121518367436087431),(1276,1040453574143393927),(1277,105559626096665),(1278,9408970018003512787175),(1279,17181909161),(1280,1153058409711075525),(1282,1261025489527685137),(1283,8191322758109539254407),(1284,1139528917520195737),(1285,869298093988085913),(1287,896316943107244164),(1291,138554371571901),(1292,999919528296767623),(1293,136904701575337),(1294,1697914241036107814),(1295,1720444884026400823),(1296,11806353092076257116189),(1297,9187514498681872752846),(1299,999919528296767638),(1300,140204713124056),(1301,140754200207513),(1303,194070715285591),(1304,959366238378950809),(1306,100617462005910),(1307,100617462030484),(1308,8560307183028324827285),(1311,1139547610493493461),(1313,127006882062505),(1314,1040432131183337622),(1315,15436030057),(1317,1860034479021023257),(1318,999917878961823879),(1320,9335174003719268466836),(1321,1017926228882333860),(1324,1013428673683046548),(1327,106397573658627413568126984),(1328,116010624778388),(1330,9445746396616225054880),(1331,136904701567129),(1332,16711876777),(1333,136903627448473),(1334,106115422920873),(1336,140204444229801),(1340,1139534415213011140),(1341,8781695141205171814550),(1342,7969754636150751002757),(1343,8560329705974398574767),(1344,1139534415213011092),(1345,10330568524683177787400),(1346,968358042658717828),(1347,118207768879236),(1348,188023401275414),(1349,7969961813278951940243),(1351,999917878961578119),(1355,1071983720075174054),(1357,136903761535060),(1358,136903760969752),(1359,122113313990051685577596960),(1360,1044931881915957381),(1362,77379554481079565961142425),(1363,864795044384989340),(1364,8560329705974398263431),(1367,972865490711109768),(1368,139103322218702),(1370,176480139853886),(1371,9187491977934352736390),(1372,1139534415213011077),(1373,1842007985816510510),(1374,13909417045358889328681),(1375,37782252628212986168188974),(1376,11806353092076257017881),(1377,126457663250599),(1378,959370086871089305),(1379,1819524072808636460),(1380,8560329705973861367943),(1382,1860056471401144375),(1384,140204712902849),(1385,945879886450987568304639893526),(1386,25233924137),(1387,10330568524684251570196),(1388,106115691372716),(1390,1000345016090395721732169203716),(1391,9335065917328211706009),(1393,1139534963693428900),(1394,7305658333200229924999),(1396,9445881522747390787638),(1397,9445881521098123124919),(1399,67705896988974545163960372),(1401,84122774061188),(1403,9334912789443322953897),(1404,1819489987813892140),(1405,10805051420),(1406,972865490711117847),(1407,792726454291169289),(1408,106115020234921),(1409,9335065917328211648672),(1413,103366375415977),(1416,12819292332),(1420,83023128215684),(1421,1139534413736370345),(1422,761196308224704647),(1432,2031701),(1433,92919001399433),(1434,8560307180278472016004),(1435,1044959372592316548),(1436,815247201072816281),(1441,1153061709319626942),(1444,139101174472756),(1445,77380587521253595862704288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613815,get4 s2613815 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613815 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x240a680f70e35 0x80400c818d08fa 0x2d409e826512ca 0x1a2c15d80c702de) (w 0xc541ab80650326 0x4040268027122e 0x401286bb00c2 0x16ac2cb83270852)) (q (w 0x18cc2f287150c6a 0x18b434f86fd157a 0x4fc06d85050aa6 0xb4a00cc07b0272) (w 0x64378402791ea 0x1861d384068033 0x3641658ad313b1 0x18b439a86350b0a))) (q (q (w 0x1e8405b80a680cb 0x184c1b689950012 0x29c1758af6814f 0x3e0078342814f) (w 0x209405b8197077d 0x55c304828b0f32 0x1abc309877f0d16 0x1dec52c413f8d76)) (q (w 0x18b438a8a89019e 0x13ec01283ed0a0a 0x23a0a2c1390976 0x514339408f8abe) (w 0x2a0c0d48afe828b 0x18d419385970b02 0x1dd44e780970a0a 0x67453682af15de)))) (q (q (q (w 0x147c36384fb0d56 0xc9c449416f8002 0x13ec35580510d6e 0x29c35b40518002) (w 0x1aac02886ef00ca 0x40b7850509f6 0x2c6c35240018976 0x29c35a4051811e)) (q (w 0xc9c44980510d4e 0x51427d80010852 0x113a028ca470032 0x1cbc2a98ae9099a) (w 0x52a053c4290dfa 0x23d4428414b8e2a 0x5be2ce85a10ade 0x18b4000814b014d))) (q (q (w 0x61451b40018a0a 0x1aec35782c30c26 0x13ec0008065027e 0x51402880190a0a) (w 0x292a000c6f1148e 0x35c08540198596 0x2912028c15701d6 0x91c4484065932a)) (q (w 0x3ae14986a2814f 0x2a7a09fc3010d21 0x26404f803f0aee 0x3ac09f81571036) (w 0x1dac37e40eb8852 0x175421480eb0516 0x1dfc28286350b2e 0x23d4428857681d7))))) (q (q (q (q (w 0x18d42cb8050827f 0x124c13140518a0a 0x240a0a5c533028b 0x5bc52281b50faa) (w 0x42c04c80cf01ae 0x165c24e8157120e 0x130428286350b56 0x206bc247009a)) (q (w 0x2634132416f8562 0x64e18f849a830b 0x52c004812b0fa9 0xea41d3831f06fe) (w 0x1d1c4b284eb09e6 0x10a424583ed0182 0x36c00580ea8257 0x198c33d815701b2))) (q (q (w 0x5bc000812b0efe 0x1a2a005c13900f6 0x13406c80eb00a2 0x1dfc06d800b0ce6) (w 0x1ec0b780010256 0x10a40c2828b0272 0x19ca005c13902de 0x409c816f0256)) (q (w 0xa4c02886c081d7 0xaec14580010cfe 0x3ac02680a702de 0x2c00080db0d3e) (w 0x4e403d816f0faa 0x29e0d2819280a3 0x19634a824700c9 0x26543f589210011)))) (q (q (q (w 0x91c0f8851705ca 0x4245869500ca 0x9e405a899280cb 0x35c58881790d16) (w 0x7540d486bb048e 0x1940a68673009a 0x69428286350b56 0x99406d818d0342)) (q (w 0x4ac214800b00a2 0x409c807b02de 0x1a7c56b86728017 0x36c28286350b2e) (w 0x2c04b80010256 0x28d2028c13902de 0x33c3d7867f038e 0x134483810902ae))) (q (q (w 0x18d42cb80eb0d3e 0x31c02880db0a0a 0x1ec0b7800b012e 0x704564400b8002) (w 0xea41d3800906fe 0x1f424588cb12ca 0x1461f680c1098a 0x782032c03d0185)) (q (w 0x7c4451871f0432 0x23c365407b9056 0x4e4005816f0852 0x7940328010811f) (w 0xbdc323822900e6 0x17542f2815302b6 0xb2c31a86330c12 0x1a433c86610a0a)))))) (q (q (q (q (q (w 0x1a2a008c2bb0516 0x173417c806582ae 0x4437e82cb0032 0xaec1458289062a) (w 0x131408782a71056 0x463ea86bb0916 0x92c124807b0011 0xc0c008814a80d3)) (q (w 0x1440318429146e 0x1a409c8123011e 0x43c0b7819d0512 0x122c00584c500fa) (w 0x149427a40118002 0x43c0ce8069092e 0x1a2a028c48b098a 0x1bf400c858d1036))) (q (q (w 0x25c262805701b2 0xed40288b0b0d76 0x1f40918011018e 0x13142458289021e) (w 0x23c000800b02de 0x2e163877c8003 0x460af81670c91 0x48408d805515e5)) (q (w 0x660b889810206 0x87c256838509c9 0x1534275811707ba 0x150428540518a96) (w 0x123c4a04057898e 0x1a628588c3104a 0xee2039c3e91451 0x1f61d2807b86fe)))) (q (q (q (w 0x722047c16708ed 0xe625884af0072 0xe7a05ac21b1111 0x5e4241834f06a2) (w 0xd12061c41f090a 0x165c2f2810b1116 0xbca06bc6350c66 0xfac37c40db8446)) (q (w 0xd4c55889e281d7 0x43e27c86e48207 0x48e2458131096d 0x43e4b18025021d) (w 0xe62095c4f90d61 0x4c62af86a912b2 0x2564098812b0a02 0x4e61d8812b8abe))) (q (q (w 0xe7a095c4290255 0x1134387813106be 0x4ac552848514ca 0xf9c0c4855f0272) (w 0x1c4198803a8257 0x240768879009e 0x2f412283e70206 0x1d44b08215083e)) (q (w 0xabc5458855061a 0xf9c0c4812b15be 0x4c035403b8abe 0x32c2c786390736) (w 0x1eb409082b3119a 0x90c02d83130622 0xd4a027c1890abe 0x13c1cf8aa5083e))))) (q (q (q (q (w 0x13e2af803b07ce 0x88c05a84e9152d 0x6242af82370622 0x2abc1d689690a5a) (w 0xd7c1b180cd01c6 0x2c0c027842d154a 0x157c11b87ad07ce 0x2a12027c1890076)) (q (w 0xf9c027811b130a 0x4c53e404f8312 0x157c11b80b5009e 0x4e01d83e70312) (w 0x22ba01dc44d0185 0x6242af83e7119a 0x157c01d801306a6 0x3a41ed401387ce))) (q (q (w 0x114c0c4848706fa 0x4e2af83e70026 0x1ee2027c42300c1 0x16e0b2822d0532) (w 0x1860f681ef0489 0x1c60d288ab01fd 0x9a203ac0c71365 0x13cc1ea40c3841a)) (q (w 0x33655a82f88197 0x29ea081c4c30931 0x7ac0e185ed0446 0x4c622387048257) (w 0x43406780970ff1 0x223c40d41398216 0x2c040ee414b8142 0x5be23288ec829b)))) (q (q (q (w 0x129a0bcc5511099 0x17720c2c1b10656 0x27342b441938876 0xb3c29d41a78a9a) (w 0x6ce21583c08363 0x21720dac4551135 0xd8424241c98ac2 0x78628c854683ab)) (q (w 0x1e8a03ac42b00e9 0x20220f6c3e701d2 0x87c27341fd8aa2 0x14f2106c4b3095e) (w 0x1e6c18942138be6 0xfac4af4215861a 0x48e45c8122843f 0x1e20d9c3ed0365))) (q (q (w 0x27c203cc45b02ea 0x10141a94225889a 0x89e245832f09ea 0x17d211fc4fd0dfd) (w 0x21fc13242438a32 0xf04500872c848b 0x1104192871084db 0xe4c20a847884f7)) (q (w 0x8e602682388527 0x161a153c461144d 0xf52158c4410722 0x24d2159c4af0712) (w 0xa408542bd809a 0x13406b40298082 0xd601a8946859f 0xb22171c32f10d5))))))) (q (q (q (q (q (q (w 0x113451342f391ea 0x40e245810285ef 0x8a180c46106fd 0x2ec0d94023863e) (w 0xc0e22b885e8367 0x4841dd801710a5 0x60421581b3130a 0x193449d85b28303)) (q (w 0xd341a884388367 0x12c0ad89288627 0x7861a881e08637 0xf4c095887514f5) (w 0xcae1f289ee8257 0xcea180c4670601 0x15c2198c9551432 0x11e219fc0450082))) (q (q (w 0x15542d241a38346 0x11141c88472868b 0x816102806a86b7 0xd8612780f504e9) (w 0x1f221b1c0bf11a1 0xf641eb83230876 0xdc61d287b086db 0xdce4fb8b1913bd)) (q (w 0xbea04ac1290129 0x58c502412983ee 0xdee49e852883ef 0x24fa1bec31f1229) (w 0xe941f089c306e6 0xe5e07c8a06871f 0x1aa1ccc2cb13d9 0x1ae041808702fa)))) (q (q (q (w 0xbea043c22309cd 0xda419042fb8596 0x13b4138401b8036 0xe6e074874286d3) (w 0x7ee13f81fb03fd 0x7fe1c1896707b1 0xefe2ba86210995 0xf0624581a1166d)) (q (w 0x70c43b822304f1 0x9fe13f8798878b 0x23413f80910e19 0x1e64045870c811b) (w 0x23427a8283050e 0xf02046c2470916 0x125c1038263016e 0x122c0e181f10342))) (q (q (w 0x160468005048e 0x14123808b04e9 0x125c10382628117 0x13f436d40918342) (w 0x7c2103c4f70387 0x22c048827f9172 0x122c04680050962 0x7c36e4005848e)) (q (w 0x21cc259408b834a 0x24123848b038e 0x91c245808b000a 0x240d283868117) (w 0x122c25881c7011b 0x12621c3c08b000a 0x13d40d08091076a 0x9e443a854505ce))))) (q (q (q (q (w 0x71c2598037078a 0x14123848b011a 0x2b52002c3870116 0x22e02684c11082) (w 0x1bea046c3351201 0xb9c28e409189ee 0xd3c14384d1099a 0x130c59886d8850f)) (q (w 0xdc09a4387800a 0x6940d08b1104f2 0x404843c1848e 0x1426186f9070e) (w 0xdac1a943c58dc6 0x29e1be80a707fe 0xc7414383c10935 0x3d42bd8279044e))) (q (q (w 0x1ebc27a80a70012 0xf1419a832f074a 0x91c24584a9070e 0xae413140a7800a) (w 0x48c0f842278342 0x1e0442482830247 0x1fac05b80a7048e 0x91c09142798916)) (q (w 0x6845294123814e 0x139c173864e8507 0x29c12381c7096e 0xa0c09181ef069a) (w 0x22091c48b063a 0x9e412381230dba 0x7bc11084e68247 0x12dc13f81c7048e)))) (q (q (q (w 0x48c0648009038e 0xd3413c80a7048e 0x48e245831d0506 0x88656c863f1061) (w 0x90e1a98243010d 0x18b439a853b0df9 0x90c26e86f90a0a 0x48c25c82470586)) (q (w 0x122c0e384b709aa 0x9c400284c3014e 0x22002c1c7048e 0x1613c80051332) (w 0x126a053c4f90db1 0x94336401b8036 0x9437141238cd6 0x1a64012869a838f))) (q (q (w 0x1600283868487 0x1b2a13cc1a115c5 0x13f437d427f917e 0x1b92143c6d90507) (w 0x1b6a1b5c6db004a 0x7bc28e43878a02 0x109c1a943c190ea 0xabc2af8b4a878b)) (q (w 0x2840aa42af82f6 0xd341a7846c82ab 0x5d41f88936878f 0xf562aa85c08797) (w 0x2c7204ac2510129 0x156c0ec425182e6 0x4562ad811483b3 0x892038c0c900e1)))))) (q (q (q (q (q (w 0xb6411042258756 0xcce21083328443 0x8a034c55100d1 0xcbc1594023818a) (w 0xac619282b0818b 0x1812159c4bf0579 0xb4406142bd86b2 0x8be14c822e8187)) (q (w 0x122c144819d1669 0x1b5c25e869885a3 0xb060f582c0865f 0x43408580d50139) (w 0x24f41a5833f06b3 0xe4c44a43f7888a 0x15e404e89ca87f3 0x1061ac80450082))) (q (q (w 0x27c204ec0bd14f9 0x754314435988aa 0xc418141d588ae 0xf9c0ba8881023e) (w 0x17c20f6c0e903da 0xdc20043038596 0xe1410e82230672 0xc3dd421d90ea)) (q (w 0x122c1068947069a 0x100619c894687ff 0x10161ff81730439 0x152a203c2311251) (w 0x1aba207c51908c6 0x107e280841b800a 0x21ea1e3c3c7029d 0x2982210c36309e6)))) (q (q (q (w 0xd8e0608363002a 0x22212c2a71249 0x10d44914427802a 0x10b6026870a8857) (w 0xe6221bc2911261 0x16a1ccc6450baa 0x228c4a3405b8322 0xe644a441919006)) (q (w 0x10e61658a208733 0x15e02b83d31485 0xc961c883250f91 0x153a223c43d0eb9) (w 0xe4423b4117822e 0x13540d481168893 0x73208bc4a1094a 0x1141a341cd805e))) (q (q (w 0x92c057825e868f 0x25e439c811a889f 0x115631f86ae88a3 0x1aba22dca6d0d5d) (w 0x18fc4c4446189fe 0xdea239c2df05aa 0x18cc2f2861114be 0x208c2fd44838a0a)) (q (w 0x241c31a809f0b2e 0x1340ac848315aa 0x121622b889a8907 0x121e4548a3904c9) (w 0x44608981110841 0xa0a210c2471461 0x126e36c848f804a 0x31c15681d104bd))))) (q (q (q (q (w 0x78622f81e083a3 0x1a6a24fc5010db1 0x140436a44a59012 0x1b54012861a894f) (w 0x21600080848953 0x1ff2256c9850011 0x13e434144b5938a 0x12ee49986ae896f)) (q (w 0x82265c4f90da9 0x134c1908497034a 0x71419c834d0fa2 0xe425884af03d6) (w 0x177c1d941c58916 0x193414682088643 0xa3600284608413 0x1bea092c1370249))) (q (q (w 0x13f436c4137851a 0xce61c0839c851b 0x290c09280570255 0x130c24581bf14d2) (w 0x1aec20f86d880af 0x1fac00e8008824b 0x7ac01085210a4e 0x2341d280c509ce)) (q (w 0x1402b83e11012 0x1b8a00ec48b0986 0x86002813706f2 0x201c01081fd0039) (w 0x130c245805f024a 0xea00ec6bb026e 0x1ba2010c55b07ca 0x74441805787ca)))) (q (q (q (w 0x23627e869880bf 0x2ada062c4fd0d85 0x4dc35d4125870a 0x1b841f585a28257) (w 0x1b6401286e0826f 0x4da0dfc3f1100e 0x220c09581bf06f2 0x1435784c300be)) (q (w 0x16d2002c6bb003a 0x64c2fe401d8532 0x1341b680cf0472 0x4ae059868280bf) (w 0xa243f680170bdd 0x130c245850b05a2 0x92c05b8262802f 0x64e21e83c8826f))) (q (q (w 0xee20dfc3eb1105 0x25120fec3a507c2 0x285c2434239818e 0x122c24b8103063a) (w 0xb464fe854e8513 0x40412a802d0ea1 0x137423582d086db 0x4f40a0813a85a3)) (q (w 0xa22033c43300ce 0x286c263813b833a 0xb1616284368283 0xfd426387690281) (w 0x4041e186af1436 0x50637e836d08de 0xdb6263874b0ce5 0xdb21cec0810f49)))))))) (q (q (q (q (q (q (q (w 0x187442143b389fa 0xdb41d986fb098e 0xecc09187e28767 0x5a1d9c36d0762) (w 0x5e1d9836d0762 0x5c357850106d9 0xdb60768008802f 0xece33781bf0fc9)) (q (w 0x6fc091855b0655 0x1b820dfc66f0766 0xfa41f7832b8952 0x221d9c1bf1106) (w 0xdb44a643b99306 0x6fc44383b286db 0xece25a86ae837f 0xdb61b680e31299))) (q (q (w 0x1b0c1f4848f0d89 0x51a1e4c88307de 0x2a2c14080090056 0x5cc07488810736) (w 0xe6e07488fc8503 0xab4545889d0959 0x5fe0bf87ab0172 0x107e1e4899d0df5)) (q (w 0x130c4d289eb0809 0x11bc00282670916 0xfbc53380170a3e 0x220c20f83c9037e) (w 0x2a7444143c98ce6 0xebc081440589fa 0xebe12f86ae8207 0xa3220fc17108a1)))) (q (q (q (w 0x1da437d44378e62 0xe6a21ec4050986 0x804425439b87d2 0x8a445f808300d6) (w 0x110c1cd86e280d7 0x1ac3f981530c7a 0xd44a3802f0006 0x1a7c24584c310ca)) (q (w 0xe2c1c283810df6 0x5c17a826709aa 0x1bf400282cb080a 0x19cc0df83c9087a) (w 0x20e0df89a5069a 0x8a6261880f0ce5 0x21c10681ef02a1 0x99c236840109ce))) (q (q (w 0x1421e801708de 0x130c24580830ce6 0x20e11481bf134a 0x8720a8c8570c79) (w 0xcc035815102a6 0x1bec121820d0672 0x644001888307de 0x5c23782670802)) (q (w 0x10f437e82cb080a 0xd4433983c9000a 0x130c2458083069e 0x299c0df89a509aa) (w 0xed40a240178ce6 0x55c40a406b89e6 0x14740f780388107 0x92c1a789c10782))))) (q (q (q (q (w 0xffc24580090f76 0x1d520a2c00504ce 0x1041fb834b0722 0x8b40d941518b16) (w 0x174c0d8853f1582 0xb2c2c685950e6a 0x3440a8419182ca 0x59416581910bf6)) (q (w 0x130c245810282a3 0xcc043814e8207 0x7140928037070a 0x120423e87a507fe) (w 0xfd443885570ab6 0x5c080800504ce 0x15c26188830d5e 0x11943e540339106))) (q (q (w 0xfac374403789ba 0x1f4a019c8830066 0x1ed401c40578916 0x4ec44140398962) (w 0x285c13241258d5e 0x69400f8103092e 0xffc1e88335028a 0x404002826707ea)) (q (w 0xcc2378883002e 0x157426189eb0916 0x2184081c6af10e2 0x40a09dc883039e) (w 0x4ec441869b07c2 0x4941ce86ae8207 0x40c040c4c70102 0x19ec0e8864a8207)))) (q (q (q (w 0x9244cf8038824b 0xc2412f81f909e2 0x1413382ad0472 0x2b5c0a980970d16) (w 0x7dc3fd81250bf6 0x84c2c6860b0586 0x1bf437d844302c2 0x36435789eb03a6)) (q (w 0x40408183c307ea 0x204019846f1106 0xe62618005002e 0x2be456040818d96) (w 0x17a454f89270532 0x16541a985d306aa 0x1a7c2fd82d1009e 0xac44de8081058a))) (q (q (w 0x140b086fd01b2 0x11bc00b810107ea 0x220c43885070066 0x1abc3bf86fb0786) (w 0x5c08083c307ea 0x206019846f1106 0x364040858d031d 0xe44fd8017000a)) (q (w 0x1592040c033002e 0x131c28581410a6e 0xf0c1fa877f0072 0xcc23780170202) (w 0x20604086af1106 0x10401f832d0681 0x185430785970bc2 0xd241fc8393062e)))))) (q (q (q (q (q (w 0x269426a86d902a2 0x12740b2869f009a 0x1b2c0198005002e 0x40e01c86af0efe) (w 0x1b3c36283e10189 0x287a062c0391106 0x1b640a883f90ea6 0x1b8c4d283e109aa)) (q (w 0x3140b280051106 0x232062c0170066 0x31434d86a107c2 0x23604088830206) (w 0x15443c9894b06a5 0xf84092c6d90506 0x1dc426f82a50dc6 0xcc44186af134a))) (q (q (w 0x20604686fd0102 0x31c0598aa907e9 0xcd42518008811b 0x12cc0f288030aca) (w 0x86427084df1542 0x269404685ff0376 0x220c00b81010916 0x142c01c803308de)) (q (w 0x204046c4c70d5e 0x2ce4d280328103 0xba4027806706a5 0x1abc11182a5018e) (w 0x19e059808109ba 0x137411182a50249 0x19c35780b30102 0xffc2b284a480cf)))) (q (q (q (w 0x94c06c8103018a 0x5240a9816b0bf2 0xe2c1c480350352 0x21c43a8829050a) (w 0x122c03386fd01b6 0xcc23780b30446 0x5c04680810586 0x130c00282670072)) (q (w 0x105c0c985e8806b 0x1854365868b0592 0x16542cb87150ba6 0x1342fd827b0b1a) (w 0xcc01c80350f6e 0x1a7c002801701b2 0x1da437e40678dc6 0x148c18b81510103))) (q (q (w 0xd414386d90d16 0x130c026888307c2 0x5c03389a509aa 0xe43658033000a) (w 0x35409f40058d3e 0x1fb41fa403585a6 0x4042b2848b00ae 0xcc2378883002e)) (q (w 0x131c357850b0072 0xa243d24033800a 0x131c3578883033a 0x1426380330ed2) (w 0x252c1fe8530800b 0x1b8a019c5130aa2 0x4040028255005a 0x127c0024017802e))))) (q (q (q (q (w 0x1a4a00bc01707c2 0x5c441402d90b2 0xe60bd81d4802f 0x1427f80170df5) (w 0xeb407983d6800b 0x21641bf81fc802f 0x1c4c1c287ca80af 0x3a44e9406788ca)) (q (w 0x23631d86ae810f 0x1aba03ac0750d5d 0x103422340b3818e 0x2e605c86ae818b) (w 0xcc2063c70d0d5d 0x11ea06dc35108be 0x92c35740e981e6 0x40e0cb86ae81e7))) (q (q (w 0x1aba092c25d0d5d 0xa7c357413b84c2 0x51615586ae8283 0x1aba060c0c10d5d) (w 0x994357414984c6 0x2be05786ae82a3 0x1aba05bc0b70d5d 0x32435740bd817a)) (q (w 0x5860cd86ae8193 0xafa0bdc2470d5d 0x924357418f84aa 0x64e0ce86ae8323) (w 0x1aba0cbc1a10d5d 0xaec357419b834a 0x68615c86ae833b 0x1aba0d2c8250d5d)))) (q (q (q (w 0xa9435741b38ff2 0x6fe3ef86ae8377 0x1aba0e2c89d0d5d 0x1f5435741d1914e) (w 0x79645e86ae83ab 0x1aba0fbc87b0d5d 0x22a435741f98dba 0x87645586ae841b)) (q (w 0x1aba111c8e70d5d 0x18ac357422991ba 0x90e47286ae8473 0x1aba123c7af0d5d) (w 0x209c35742499192 0x97615b86ae8497 0x1aba12fc9ad0d5d 0x1ccc357426194a2))) (q (q (w 0x9963c486ae84c7 0x1aba13dc3a30d5d 0x2a2c357428586de 0xa664bc86ae8513) (w 0x1aba14fc90d0d5d 0x95455342a59182 0xab651a86ae8557 0x1aba158c51b0d5d)) (q (w 0x258435742b79616 0xaee59c86ae8573 0x1aba15fc8850d5d 0x1d8c35742c58efe) (w 0xba656286ae85a3 0x1aba09cc1390d5d 0x534357407180e2 0x1a603486ae829b))))))) (q (q (q (q (q (q (w 0x1aba12ac25506f1 0x8843574245848a 0xabe15786ae8443 0x1aba113c2270d5d) (w 0x9e43574309932e 0x27604e86ae84f3 0x1aba196c42b0d5d 0x1084357433186c6)) (q (w 0xce623986ae866b 0x1aba1a0c4870d5d 0x4443574137826e 0x4ae09586ae8223) (w 0x1aba1a4c44f0d5d 0x5fc35742818502 0xd3620f86ae82ff 0x1aba035c06b0d5d))) (q (q (w 0x1fc4357434f8b96 0x1b6c00286d686ab 0xdbe22d877486c7 0xde6211843306a5) (w 0x9d443c81db0395 0x219c15841db823e 0xf7c03e41bb8376 0xac630b858880fb)) (q (w 0x6021c0c21d0931 0xa4400e418187da 0x2fe05f87da803b 0x1b4a04cc0990e4d) (w 0x1bea042c363010a 0xbdc1bf4291804a 0xe941ef8a790706 0xe1620e835285ef)))) (q (q (q (w 0x6ca1c4c4b70d19 0xa5c005438b8172 0x2e0af8a210c9a 0xd4a1cdc4c10905) (w 0x2dc09d439d874e 0x23e1ca808e8277 0x1ea1d1c38310b1 0x19c02b407b90b2)) (q (w 0x7c40cb81a480af 0xcea1d3c1e503aa 0x8961f2886d044a 0x892094c1290c11) (w 0x522112c00506a2 0x13ec3a441498336 0xbd42378a651002 0x13ec075855f0852))) (q (q (w 0x48c4fa867481d7 0x1b621a8c4fb01d6 0x3ac1a88013021e 0x167c462869e821f) (w 0x43e08786e306a3 0x3ac08789f5070d 0x43c2808362821f 0x1232075c4fb01d6)) (q (w 0x1b9201dc3df0076 0xd44379410f9002 0x13ec08782550cea 0x3ac2af803b1002) (w 0x8401c83528077 0xec1c3855f07ca 0x212010c4fb01d6 0x8409186d306a2))))) (q (q (q (q (w 0x840e340398076 0x62403f40218072 0xe607580211562 0x4c27d85d706d5) (w 0x2c403740138042 0x8141ce82411196 0x122405f835f073e 0xad4466801307da)) (q (w 0x62455880390546 0xabc2af80eb0042 0x3cc5a483ae8027 0xe606c89da8043) (w 0x173201dc0d90605 0xaac298406f959a 0x82203fc513109a 0x1a7a021c0430aee))) (q (q (w 0x12c2034085856e 0x34406a856a8163 0x43e4ff869e81d7 0x105c022882306f5) (w 0x1654308810d020e 0x71e0c9869e808b 0xcc1a98977031d 0x279420781eb03de)) (q (w 0x144c00281791686 0x4d406340338aa2 0xf8c04341358492 0xc44cd41798182) (w 0xf8c06080ed023a 0x5e60bc86e2823b 0x1a7a0c7c55912b1 0x13dc37541eb83ce)))) (q (q (q (w 0x2d2418386fb12b2 0x2f4090819b02a2 0x7145a4828283df 0x1baa0e2c6d503de) (w 0x5420f7c3e909f2 0x2f45a4819b8336 0x82605e819a840b 0xfa437582050121)) (q (w 0x7160bc86e3038a 0x62415c82070df5 0x1b8c05e81c51072 0xa2400441c582f2) (w 0x132c102c18907ce 0x5e60e286e302f2 0x25641a483070511 0x240bc86eb07d2))) (q (q (w 0x5e637181c5040a 0xeba0e2cb490121 0x115c547420589e2 0x6241f380ed023e) (w 0x5e637181790dd2 0x820c4c221018d 0x47436c4021815e 0x22103c6e309f2)) (q (w 0x2d2410382630336 0x8627b86fb0042 0xf8c08ec11d0765 0x6c105419b8182) (w 0x282c08184cf041a 0x6e142836f1692 0x5cc4ee80b508a9 0x29ac2b18b33029a)))))) (q (q (q (q (q (w 0x11bc28f827b0326 0x1bea05ac6e302f2 0x1be200dc0b50036 0x66c0e140b58042) (w 0x5e61f181c2829b 0x61c14482990771 0x184049418787d2 0xb5414081471416)) (q (w 0x7fc27983ab06aa 0x24076811f0056 0xfa40b9817f0512 0x21a030c187000a) (w 0x2d41f48061017a 0x153a00dc6e30036 0x7e427680cb12ae 0x51416b80bd0006))) (q (q (w 0x2a3c183811e8007 0x13ac1d680090a96 0xb5c0018a8707ae 0x7da001c469028a) (w 0x153c2a684ed060e 0xc26f846906da 0x5e40a282d708aa 0x6c5a486fb031e)) (q (w 0x532001c0210dc6 0x8400d86e3031e 0x14bc47740618006 0xbd403086fb0e06) (w 0x8400d80030a6e 0xfcc4c240038dc6 0xc342b180090002 0xc1e181730672)))) (q (q (q (w 0x6e37c82090692 0x1be2010c4ed075d 0x6440a882150ab2 0x22b41854061875e) (w 0x182043c2d703e2 0x1554048406182e6 0xebc0c88021010e 0x860a8819700c2)) (q (w 0x13cc40383ef0489 0x29a434f406185d2 0x1dc2c18984810f 0xce400481f101ca) (w 0x8540798209032e 0x5cc0a883af0322 0x2614213812080ef 0xce41e387ba8127))) (q (q (w 0x2407281190056 0x18404985070412 0x85403b801b0aba 0x5cc1d7819101e6) (w 0x54410280030786 0x860e2801b8042 0x1be2015c48f0005 0xac36c8a2b09ee)) (q (w 0xae00d8b490df6 0x2614090833100b9 0x6c18383ef069a 0x2d24143405d8056) (w 0x6c01086f900ba 0x274c04e8af280bb 0x94400d802b060e 0x240b081e680c3))))) (q (q (q (q (w 0x2203bc0df0226 0x1dc08c805904f6 0x17412880610a0e 0xc1c18280210df2) (w 0x123c3bd801b0056 0x14c34f40038006 0x8628080028037 0x204a015ca710d3d)) (q (w 0x13fc0014053835a 0x14071897e80bb 0x173c37d406187d2 0x8602e80210db2) (w 0x1a7a02ec0bb0301 0x78c34f40778992 0xb1c11685b4813b 0x193455d82f905fa))) (q (q (w 0x26540bd825e816b 0x196c27c86528197 0x211c44c866e81c7 0x39c0bd88b281cb) (w 0x13e41b5823e81db 0x14141938a1c8227 0x1b4c3bc86d7065e 0x2b943c881a90226)) (q (w 0xe240ad80e300da 0x3b408c83cb0182 0x1e445a81ed066e 0x1b6073815302f6) (w 0x39c03682630365 0x38e07381b280db 0x1a1a036c06d0172 0xaec008865502b6)))) (q (q (q (w 0x46402a801503ca 0x39c0368153017a 0x26040f7832a802b 0x30405786d50012) (w 0x1a1c0ad865501c6 0x54073806d0716 0x1b627c877280ab 0x1a341f4848f0d09)) (q (w 0x44004898100da 0x5405c80af0ee6 0x39c02a81b302be 0x31c12e8b108023) (w 0x19433940158196 0x4aa008c011002a 0x119c4f94015848e 0x1960028a2280ab))) (q (q (w 0x69a036c4410649 0x5ac0dd40af800a 0x32e11e869e817b 0x1a7a071c1030d3d) (w 0x131434f40e7846e 0x16602c869e81db 0x1a7a081c1b70d3d 0x70434f41138372)) (q (w 0x4ae0cc869e8233 0x1a7a0a2c19f0d3d 0x77c34f4147837a 0x56e0ee869e829b) (w 0x2ba0b0c1cf0395 0x2112057c2f109be 0x14320b5c515056a 0xf6456182770a86))))))))) (q (q (q (q (q (q (q (q (w 0xe0c00280ef12ea 0x150c526816082e7 0x9d4139807705da 0x14077850d101e) (w 0x3a607487fc82f3 0x220bfc07704b5 0x60627983a912de 0x74202bc3a500ad)) (q (w 0x51407f4187863e 0x21fa07fc0ed0916 0x143c06083350302 0x283c4dd8008831f) (w 0x9cc10d81608327 0x3d612780f506c2 0x7c20c7c2a5031d 0x71c0df41978206))) (q (q (w 0x8b457c82688333 0x9c40fd814c8337 0xb3426c853a833f 0x7c407181ea834f) (w 0xb2017c113005e 0x279c1c2402d806e 0x53201bc2470776 0x4ac24b402f805e)) (q (w 0x1640044113899e 0x38c0d2401b8036 0x51c07e82ac80b3 0x1660d08058834b) (w 0x11a417780fb00a1 0x56e0e3815a80a3 0x6860b280110ccd 0x9c4046810303a9)))) (q (q (q (w 0x16422c82e710de 0x20bc1a9405982f6 0x2d242aa834503c2 0x48406f801a811b) (w 0xf6c19182b081bf 0x57421841a9819e 0x141431a858504de 0x83400f415d835a)) (q (w 0x12f40d4815c803f 0x21bc00a814882bb 0x65200ac17b01fa 0x3407581050b32) (w 0x304295811c801b 0x15a427d83e304ca 0x242075c0a70a06 0x9941b2835300ce))) (q (q (w 0x36c1d284fb03a2 0x19e07580a707c6 0x275c1b384e306a5 0x2cc0ce80bd009e) (w 0x112a027c513065a 0x13c345841706ee 0x10241fd80490cb2 0x14dc23b81a301ae)) (q (w 0x185c05383a50786 0x141431986110c5a 0x24aa027c6f1148e 0x2f6191833d1032) (w 0x153c26a804f0942 0x165c05385130586 0x1bc40b2862d0c2e 0x13e52385050c6a))))) (q (q (q (q (w 0x24b2024c0490465 0x1243a28343004e 0x33c06a83dd0646 0x2b0409481af04d6) (w 0x1bc402788df08ba 0xe941d8867302ca 0x15a435d84fb014e 0x18d42c285d50a06)) (q (w 0x18cc2f2862d0c2e 0x11a452380670a0a 0x19ca013c6cb0dd2 0x6bc169404980ce) (w 0x11745608185027e 0xb0c26a868b11be 0x29c3fb87cb053e 0x18d42cb85850baa))) (q (q (w 0x594282862d0c2e 0x1aec23484fb0122 0x291c01380490de2 0x162013c6cb0dd2) (w 0x9c281856909f6 0x3a013c02700a2 0x1d1406b891d017a 0x29c1d283b10216)) (q (w 0x18cc2f286350b2e 0x2b0c018815a801f 0x91c07440318676 0x6d41ef835909f6) (w 0x9e05383a5004e 0x242011c1450045 0x9e01384fb011a 0xdb44f488591385)))) (q (q (q (w 0xb2024c3a507c6 0x38c0f8402d8aaa 0x13e05b8095026e 0x13c028c0ff0011) (w 0xe9405789f903aa 0x24405384fb004e 0x13c0168090809f 0xda016c0a7004e)) (q (w 0xe941ef835905c6 0x29c01384fb005a 0x1aec0ae86f0804f 0x2b5431680a707c6) (w 0x1bec2898673004e 0x241c39d800c805b 0x16ac2cb84c10bf6 0xde0138ad50c6a))) (q (q (w 0x5943db82c50d9d 0x29c01686bb006e 0x124339402d89f6 0x3a01bc0a70df6) (w 0x594483803f05e6 0x18d42cb85d50982 0x1b2c013804d15aa 0x13ec01680370d76)) (q (w 0x89c1738116801f 0x42c04b80bd019e 0x1bc40088907059e 0x165c30b86fb0d96) (w 0x106c56a86350c5a 0x100c1d28673009a 0x9c260817b014e 0x1bea007c4fb001e)))))) (q (q (q (q (q (w 0x1ba427b800f15a2 0x9e01480dc801f 0x13ec1238a810121 0x3c1ef83a506b2) (w 0x3044f3400f814e 0x3a014c3a507c6 0x2d41a5400f88d2 0xb621f839308e2)) (q (w 0x9dc0f9824d032d 0x135c3aa403784e6 0xdda01fc4450722 0x14e2024c6150c3e) (w 0x111423b860b0e6a 0x5fc24f404f8722 0x1142e940598df2 0x10e2033c15f0872))) (q (q (w 0x125a037c29500de 0xdc563408d81da 0x2c4441040378586 0x17542cb80428123) (w 0xe3c18081fc8087 0x1be436c8409012b 0x5e42798172815f 0x2ba05ac3e901de)) (q (w 0x1c07a40af8a02 0x40c0484007800a 0x2463d482770226 0xbda05bc9f50ea1) (w 0xe3205ecab910de 0xe84233814f07a6 0x8ec1a982170432 0x14d416f84cd061e)))) (q (q (q (w 0xad40b588f902da 0x14c42b9836881af 0x157415a88f905b2 0x13b423f854881bb) (w 0x22071c27304ee 0x27e402840e9872e 0x114c03e4051874a 0xc641a3407d889a)) (q (w 0x13a453f835281d7 0x3d629988b1125e 0x11e207eca870705 0x174c49e86110726) (w 0x24c417c87611046 0x3aa07fc2cb02ca 0x1ea075c3190642 0x1ee1d28383054e))) (q (q (w 0x6a082c2d50619 0x6e08f811b015a 0x412056c55d021d 0x32e40b816d0196) (w 0x140437c83e10db1 0x6ac10781d6820b 0xe44318802c8227 0x24fa016c42d021a)) (q (w 0x22054c0970152 0x154402b405580aa 0x594016805e80af 0xe94026897b0d96) (w 0x15a016c0a90dfa 0x1254016805f81b6 0x19cc3a8849f000a 0x41437c80af00b2))))) (q (q (q (q (w 0x10a403e8372805b 0x1ba446580a99572 0xf1403e40af874a 0x2bc3a8407d88a6) (w 0x2be37c802d020a 0x2bc253895d0df1 0xb63a88105005a 0x1ee515807b0ac9)) (q (w 0x127a057c2950871 0x1734057868b1412 0x6b437d87b30e2e 0x1b2c00286f109fe) (w 0x1ec36c40af8042 0x2bc35d80ef0a02 0x8437e83e90dd2 0x1ec05b86f880f7))) (q (q (w 0x16602c86f9005a 0xfa406d8057093d 0x10dc37d4057800a 0x1be4016805900ae) (w 0x5340e681ea805b 0x166245808c80af 0x14a203dc97d0b19 0x1ec086833f145e)) (q (w 0x34c05081650886 0x60c216407b8296 0x2361c982bd0696 0x23409880430c05) (w 0xca438887c901a6 0x1b419382910886 0x10e0b2804d097e 0x205c06580e70541)))) (q (q (q (w 0xc4407388cc80db 0x12fc3e4408d861a 0x110c03740af864e 0x12c1ca80ae80df) (w 0x12fc1938052816f 0x554057867080a7 0x2be23b86150b2e 0x19e437b80a1024d)) (q (w 0x2b43e780af0886 0x1574345850b0972 0x54c002802d0dc6 0x1ba43a886f50df2) (w 0x1bc2056c6590316 0x1b2c339807b000a 0x2b434581770dfa 0x1ba437c802d0dc6))) (q (q (w 0x1964517808e815b 0x1b2c22186f102e2 0x2b437186e90042 0x1bf437c8005005a) (w 0x23405b8658811f 0xe435d82db05fe 0x28403d86cb0aba 0x1437886731142)) (q (w 0x1be401686e30886 0x1ec0ac867280f7 0x1ba437e868b011e 0x1bd43e4407b8ea2) (w 0x24dc00c84b9007a 0x1b6403786bb100e 0x2a6c36586f11142 0x1be401080050886))))))) (q (q (q (q (q (q (w 0x1bf401686e3004a 0x84365815f0d16 0x1ba43a886f90d16 0xca037c08f00f6) (w 0x26c4365407b8586 0xe40a582c30876 0x1aec05080d90e3a 0x1437886731142)) (q (w 0xb428986f90dc6 0xbbc12c807e8073 0xb840a180e280ff 0x1457582dd07aa) (w 0x1b6403f85130aa2 0x1bc2a880050072 0xb437c86e3004a 0x21641de873e8073))) (q (q (w 0x19a4376846308d6 0xe40ac815f0246 0x1bc28986f9005a 0x2a7451440398d16) (w 0xe4080802500de 0x1ba437c802d0dc6 0xe61f78086804b 0x19ca012c0250ea1)) (q (w 0x1f02010c6cb0042 0x13fc37c86fb0522 0x96012802d0dc6 0x1aea036c55d00d9) (w 0x10d4036859f01ba 0x1b2c01086fb0db2 0xa4401280050de2 0x1b601686f90dc6)))) (q (q (q (w 0x6e0b480df0035 0x602019c2ef0065 0x1ec3b6406f817e 0x1f3437e874d0516) (w 0x1bec00286f105ea 0x8c004407b82ca 0x14f401b87ef01ee 0x1bd43ff85770c86)) (q (w 0xca4052809b007a 0x276c3888587079a 0x1aec14886d90886 0x20f4087402382ca) (w 0x1bec21a807b0046 0xaa2011c2910db2 0xbac095884b09d2 0x33c03b80911622))) (q (q (w 0x1437888a10046 0x1b6421a807b0d76 0x1ba437d80250522 0x1be401686e300da) (w 0x1bc409680428047 0xcc37e4037800a 0x1ec35d8023006e 0x10d4374806d05ea)) (q (w 0x1b8c14886d90df6 0x8e012802d0df2 0x1ba00dc0bb0035 0x18dc35d40338176) (w 0x9b441e801b0066 0x19cc54e80bb0f2e 0x1bec36c84350046 0x1403686f10dd2))))) (q (q (q (q (w 0x1be43718291004a 0x4cc4a7401b805a 0x156c21781150666 0x1bec0ec8a3f07d6) (w 0x1b6437c80250036 0x6e01686e30522 0x1f1a011c02b0df9 0x1b22012c4150726)) (q (w 0x6a015c0050392 0xac373401b89fe 0xb624786e28057 0x6a019c1590089) (w 0xc8c4cd401b89f6 0xc54084808b019e 0xf7c5408a79012e 0x3c3774037809a))) (q (q (w 0xcfc294403d8dc2 0x24ec22485e88087 0x57c022c417053a 0x1b8c00786fc80db) (w 0xdf418080e880df 0x232a03dc3a506fe 0x2a03fc96504ae 0x2162005c06d05a6)) (q (w 0xe94132818701fa 0x22e00d86fb07c6 0x23600d819d13ad 0x6c046819d00d5) (w 0x1bec00086e280d7 0x1be2047c08b011b 0xfbc0c740918072 0x1a3c35d809b8036)))) (q (q (q (w 0x24604886f9000a 0x1be41f78a290df9 0x1e2048c6e30122 0x1cac05f823900d6) (w 0x10a403f89651196 0x30404886e907da 0x84366406b8036 0x1bec045808f00d6)) (q (w 0xe00d81010006 0x30c13588df0069 0x17542c2859705f6 0x55c28286090c6a) (w 0xc33940358596 0x69412381988007 0x4dc29289c080d7 0x1264180805101e6))) (q (q (w 0x159c34b405180b2 0xbd4281846f00b3 0xa7c34340798036 0x1a2a03fc01b0ace) (w 0xd403c807f00ea 0x6c17a800f0a06 0x291c245805080eb 0x6c1d281c70972)) (q (w 0x403a806e80a3 0x1d600186fb00a2 0x54404b80330d15 0x71c3658b49058a) (w 0x6c02885050c66 0x9e407381f08067 0xe5c1ee83b70062 0xe9447980f913e2)))))) (q (q (q (q (q (w 0x4940c8820d00c6 0x4dc0a880c90012 0xc600d81c71692 0x3b408c88a30139) (w 0x54406480090062 0x1b1c5a48137041a 0x1b2a018c01b038e 0x1bec01980310026)) (q (w 0x403780750006 0x6c03540318df6 0xc604680310d76 0x10d4059807b0659) (w 0xce00d81370fd2 0x6c162839b0d01 0xb4c563845c80a3 0x18cc308806d052e))) (q (q (w 0x18d42ea81650c9a 0x162031c4c10a0a 0x1ae00d846f05ea 0xacc0c680330d15) (w 0x18d403586df0b56 0x14141cd8503001e 0x3d203ac01b0982 0xc7424882010926)) (q (w 0x5b4196813d0066 0x1a2c00d84350166 0x14436f80750de2 0x3c281839b00d6) (w 0x18c02c40338036 0x11bc007850305ea 0x12ec35d400f8036 0x540c440518036)))) (q (q (q (w 0x65200ac01b0cfe 0x17ec2cd8089004e 0x5641018045120e 0x1b2c5a48051002a) (w 0x41d88033001e 0x18d42d58597009a 0x130428286330c22 0x1bec000806f0036)) (q (w 0x1a1a007c0310006 0x6c2608035058a 0x141431a8597006e 0x4c37440158982) (w 0xc37d80150d96 0x1ba2009c00f0062 0x3c00986bb017a 0xdc01e40138df6))) (q (q (w 0x18d42cb800f0026 0x426080030a0a 0x604680310df6 0x1be2003c0070325) (w 0x3241b8400f82fe 0x3e000800e8027 0x2a0200ac00500bd 0x105c00540278152)) (q (w 0x18540248113053a 0x165c39a85a70ba6 0x12fc2c685930b2a 0x600086f88017) (w 0x25c06783a3127d 0x1b2c005810d0bf6 0x13434586fd0de2 0x541d282230f6e))))) (q (q (q (q (w 0x5600d800507c2 0x400a80270dd1 0x3e00786fb0006 0x1bec00787950001) (w 0x67c0a38246801f 0x71c0bd80850332 0x67a00ac01b00ee 0x21409a81d50436)) (q (w 0x6c03b81c702f6 0x1c443058042804f 0x1aec1e780d90e2a 0x110c0ac8099064e) (w 0x1442018c68b0de2 0x1b1c3a08b490682 0xc437386b70076 0x1dc1628071004e))) (q (q (w 0x1b8c0018005038e 0x1bec0008801001e 0x238436540278036 0x1c4409c80cf0016) (w 0x5ec162868b02b2 0x134193859f0d76 0x14378801b0886 0x31c17283a68067)) (q (w 0x1adc0bd8309132a 0x9c01986e70b3e 0x3c3718003000a 0x6c37d80011002) (w 0x167c03b8080804f 0x1bf403486ba8067 0x1bec00180270066 0x6c000800f0dc6)))) (q (q (q (w 0x600080050de2 0x6c36880690d69 0x1be427b80008007 0x12c1188052801f) (w 0x3cc09d4027872a 0x4e00d80128067 0x225c17c8293157d 0x1cd42e98615034e)) (q (w 0x13c2c685950b2e 0xde04f80fe806b 0x32019c01b0065 0xd4129810d0956) (w 0x59402681ad097e 0x1fea01ac01b0596 0x16a43088293127a 0x434101800d1046))) (q (q (w 0x12fc0d68159009a 0x16e411a400d8036 0x11e402281f5072a 0x185408982b303ae) (w 0x164c2cb87350b4e 0x6b40ac804d0b1a 0x34085403b897e 0x10640ac804d0076)) (q (w 0xee0d68082801b 0xa4004816f13ed 0x3a014c01b00c2 0xa4339403d8042) (w 0x4c000851f12a2 0xa6007803d05ea 0x1f44fb80170011 0x4c0148017844a)))))))) (q (q (q (q (q (q (w 0x3c1d886230dc6 0x8a402a83788053 0x10e00d83a5069e 0xa6c0338419006d) (w 0x147c01a80430d12 0xec0218686806b 0x109201ac0350dce 0x17ec08680cf012e)) (q (w 0x134021867f0016 0xd435c86b70342 0xe9408080050a3e 0x3c1f0801302fe) (w 0x4c00b801b0002 0x2492005c00f07c2 0x36c234804306e6 0xf841d280050dfa))) (q (q (w 0x4c00580170a3e 0x2e007800107c2 0x1b8a00bc087001d 0x125a005c0290016) (w 0xe0410e831d142e 0xd600d80010a3e 0x50422a80e7005d 0x242878341005f)) (q (w 0x1dc01986c500e2 0x6c00781c702fe 0xee1f08042806f 0x4c01d800d0d15) (w 0x1ba4000800f07c2 0x3600780050de2 0x34021c8ff0909 0x3600783e10026)))) (q (q (q (w 0x194055896d0df9 0x11bc04a803b0626 0x3c1f080130a3e 0x1b1a01dc00d0002) (w 0x10a022c6ef12da 0x4e00783e10026 0x34009803b0089 0xf8400580370052)) (q (w 0x2e37186bb001e 0x3600780390ce5 0xe407280b30069 0x6c0078077038e) (w 0x15c2e988108027 0x2cc08382c10b2a 0x147c06c8035012e 0xa2c00580050002))) (q (q (w 0xd041f58013001a 0x1dc17a8017038e 0x3635d801b001e 0x195c0be8afd0425) (w 0x1405986370ce2 0x6c22183990596 0x1a2414d84388027 0x19142ea80130c6e)) (q (w 0x4e002851f1292 0xa633886370dd1 0xde00780130001 0x6432c827f0635) (w 0x1254339805d0d16 0x140d680370dd2 0x3417a800b001e 0x44439c40198596))))) (q (q (q (q (w 0x1ba40ba811b0242 0x6433880130182 0x2c00780050002 0xa2009c01b001a) (w 0x1400983ef07d6 0x4e006800b001e 0x3c002859f0de1 0x4e006800b0026)) (q (w 0x30400d834d0cb1 0x2c339801b004e 0x236c0074019801a 0x1bc400980190ce6) (w 0xec454e800f000a 0x2c006859f001e 0x1aec00780050de2 0x33402d8ac6801b))) (q (q (w 0x17a41a589a9003a 0x314012871109b2 0x5942218641009e 0x4e25f8327009a) (w 0x1b2a00cc00d0079 0x3400280310046 0xd4059800b0032 0x71c03b80170682)) (q (w 0x6200ec01b001e 0x1bc400e800b0b3e 0x1b1a00cc00f000a 0x1c41f58009005e) (w 0x1dc00b80330682 0x5e00d800f038e 0x5c005859f0079 0x64015800d0032)))) (q (q (q (w 0x1aec006800f000a 0x3600a800e8017 0x1a004c2490011 0x34371801b02f6) (w 0x2c007817b0612 0x5600788610036 0x2200bc9950311 0x5ec177875901e2)) (q (w 0x26c33940098036 0x1bf200cc00b001e 0x1437880130012 0x5ec18480010032) (w 0x3c0058015001a 0x5c36540098036 0x2c0bd83090012 0xf8400340098036))) (q (q (w 0x1df2003c01b02f6 0xdd41ab85ad045e 0x69c48b83431236 0x1cd42f185d30262) (w 0x164c2ca87150c2e 0x87c37e81390b1a 0x1bc437488a1009a 0x4400284950ce6)) (q (w 0xc2400380150036 0x3c04d800902f6 0x6c005800d0002 0x1ba40e486ca8003) (w 0x600780090002 0xb22003c6f9014e 0x15f2004c15f00da 0x242f4860d062e)))))) (q (q (q (q (q (w 0x57c2c584130592 0x25c2e1800b8596 0x3e0b380b0801b 0x4bc18b839306b9) (w 0xa3c2f483bf0c1a 0xa5c004864d0016 0x162c20984390592 0x842004c2cb02be)) (q (w 0x66c0d881ad1232 0x189c0b282fb124e 0x4600086d88017 0x4e47480410695) (w 0x2a00ac01f02a1 0x165438b87350ba6 0xfe4009893b0b1a 0x2e0b2847506b6))) (q (q (w 0x1b6440782910dc5 0x5e00080770ce6 0xafc05c817d0125 0x341a640198036) (w 0x64345815f007e 0x1bf4165800f0cb2 0x1cc03083e9035a 0x8433986f1092a)) (q (w 0x1b8c00b86fb000a 0x6c00380110522 0x36000828d0d76 0x66a007c28b0029) (w 0x102c2f480410e32 0x4a00ac1650822 0x174c2c8861107f2 0xbe2009c1650ba2)))) (q (q (q (w 0xb2c01f8013001e 0x71c03b810f107a 0x3e00d81650002 0x18540f4858504f9) (w 0x4c005800905f2 0xfc115822d002a 0x59416589290b16 0x2600d81ad009a)) (q (w 0x2437e846905a1 0x14378800f092a 0x1b6414886e30df6 0x1a2a004c01b0002) (w 0x11bc204841301ae 0x982005c0010db2 0x1b2c04b80a315f6 0x169c56e400f8036))) (q (q (w 0x164c06880d50aee 0x3c02385bd01d6 0x143412583950016 0x6b402681d30972) (w 0x24365855d021e 0x1b6414886e30df6 0x6c00286f10002 0x140b1824a800b)) (q (w 0x1bec00486cb0aba 0x3435d84fd0036 0x1600086d9000e 0x31a004c01b02f5) (w 0x6c0d9400b8036 0x3e00d81d4801b 0x972009c01b03c9 0x6c15240158036))))) (q (q (q (q (w 0x6600d841a802f 0x90a00ec01b0559 0x6c1d3401f8036 0x8e00d81c68043) (w 0x1be200dc01b0109 0x1ba437184f913ea 0x4414886fb000a 0x126a002c01109fa)) (q (w 0x3c37d40258002 0x1be403b819f0206 0x6c011800909f2 0x42007c011000a) (w 0x3e007801189fa 0x6e05a856512b1 0x1400582e50041 0x231c00a8b108047))) (q (q (w 0x8c00d80050002 0x3400e801302c2 0x3c00c80fb0016 0x6e002800705ea) (w 0x2c440b08015118d 0x34005801d0026 0x3c00c800101f6 0x4437d400d800a)) (q (w 0x1b8c003801b13ea 0x5d40ed400f804a 0xfc43ec80e1101a 0x1400c8009002e) (w 0x1b0c00f86d28023 0x4e00780050002 0x4417280210ac9 0x262c006800b12b2)))) (q (q (w 0x1400382670a6e 0x1afa005c00f0d8a 0x1c133800b0006 0x1400780010d86) (w 0x3c00086c3091e 0x238c01680128003 0x9400280090002 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h44 h56 h58 h59 h64 h79 h92 h100 h114 h120 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2613815 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1108 85),(R u101 Z2317 101),Z3722⟩,⟨Z401,(R u85 Z1481 85),Z2480,Z3946⟩,⟨Z565,Z1635,(R u58 (R u57 Z2956 57) 58),Z4166⟩,⟨Z816,(R u101 Z1987 101),Z3335,Z816⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1169 85),Z2361,Z3810⟩,⟨Z471,Z1529,(R (R Z2615 u49 49) u59 59),Z4032⟩,⟨(R Z617 u92 92),(R (R Z1760 u97 97) u100 100),Z3186,(R Z617 u92 92)⟩,⟨(R u114 Z927 114),(R (R Z2062 u100 100) u120 120),Z3505,(R u114 Z927 114)⟩⟩,⟨⟨(R u36 Z150 36),Z1222,Z2387,Z3883⟩,⟨Z501,Z1550,(R u36 Z2667 36),Z4064⟩,⟨(R u79 Z753 79),(R (R u36 Z1840 36) u44 44),Z3246,(R u79 Z753 79)⟩,⟨Z972,(R Z2169 u122 122),Z3572,Z972⟩⟩,⟨⟨Z284,(R (R Z1338 u92 92) u122 122),(R u79 Z2421 79),Z3918⟩,⟨Z541,Z1588,Z2851,Z4124⟩,⟨Z794,(R u101 Z1933 101),Z3309,Z794⟩,⟨Z1038,Z2252,Z3654,Z1038⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1112 85),Z2329,Z3756⟩,⟨(R u1 Z408 1),Z1496,Z2487,Z3954⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1653 u92 92),(R (R Z3099 u122 122) u123 123),(R (R Z589 u28 28) u44 44)⟩,⟨Z822,(R u101 Z1998 101),Z3417,Z822⟩⟩,⟨⟨(R u1 Z102 1),Z1182,Z2367,Z3830⟩,⟨Z475,Z1536,Z2630,Z4039⟩,⟨(R u79 Z656 79),(R u36 Z1774 36),Z3199,(R u79 Z656 79)⟩,⟨Z936,(R u121 Z2100 121),Z3514,Z936⟩⟩,⟨⟨(R u36 Z159 36),(R u121 Z1268 121),Z2399,Z3896⟩,⟨Z505,Z1558,(R u114 Z2688 114),Z4072⟩,⟨(R u79 Z772 79),(R u37 Z1873 37),(R Z3259 u123 123),(R u79 Z772 79)⟩,⟨(R Z983 u81 81),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3579,(R Z983 u81 81)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1363 u25 25) u28 28) u59 59),(R u79 Z2427 79),Z3925⟩,⟨(R u79 Z545 79),(R u79 Z1595 79),(R u121 Z2939 121),(R (R Z4137 u56 56) u120 120)⟩,⟨(R u79 Z804 79),(R u101 Z1938 101),(R Z3316 u120 120),(R u79 Z804 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2259,Z3663,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1133 21),Z2340,Z3762⟩,⟨(R u65 Z447 65),Z1504,(R u114 Z2583 114),Z3960⟩,⟨Z596,(R Z1657 u92 92),(R (R Z3104 u92 92) u122 122),Z596⟩,⟨Z895,(R u36 Z2016 36),Z3434,Z895⟩⟩,⟨⟨(R u65 Z118 65),Z1199,Z2372,Z3861⟩,⟨Z489,Z1540,(R Z2642 u123 123),Z4047⟩,⟨Z706,Z1809,(R Z3207 u122 122),Z706⟩,⟨Z956,Z2117,Z3522,Z956⟩⟩,⟨⟨Z173,(R u121 Z1280 121),(R u79 Z2412 79),Z3903⟩,⟨Z515,Z1571,(R u114 Z2798 114),Z4078⟩,⟨(R u79 Z776 79),(R u101 Z1895 101),Z3291,(R u79 Z776 79)⟩,⟨Z995,Z2198,Z3616,Z995⟩⟩,⟨⟨Z333,(R (R Z1389 u92 92) u123 123),Z2444,Z3933⟩,⟨(R u79 Z550 79),(R u79 Z1599 79),(R u121 Z2943 121),(R (R Z4150 u56 56) u120 120)⟩,⟨(R u79 Z808 79),Z1957,Z3321,(R u79 Z808 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2268,Z3670,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u85 Z1159 85),Z2345,Z3786⟩,⟨Z460,Z1515,(R (R u114 Z2591 114) u122 122),Z4023⟩,⟨(R Z612 u92 92),(R u36 Z1727 36),(R u121 Z3143 121),(R Z612 u92 92)⟩,⟨(R u114 Z922 114),Z2046,Z3488,(R u114 Z922 114)⟩⟩,⟨⟨(R u65 Z130 65),Z1214,Z2379,Z3868⟩,⟨Z497,Z1544,Z2647,Z4058⟩,⟨Z720,(R (R Z1813 u97 97) u100 100),(R (R (R Z3232 u59 59) u61 61) u64 64),Z720⟩,⟨Z968,(R Z2164 u122 122),Z3550,Z968⟩⟩,⟨⟨Z181,(R (R Z1309 u25 25) u28 28),Z2416,(R (R Z3914 u56 56) u120 120)⟩,⟨Z522,Z1584,Z2824,(R (R Z4120 u56 56) u120 120)⟩,⟨Z790,(R u37 Z1907 37),Z3297,Z790⟩,⟨(R Z1015 u28 28),(R Z2220 u123 123),Z3635,(R Z1015 u28 28)⟩⟩,⟨⟨(R u79 Z344 79),(R Z1393 u123 123),(R (R Z2461 u44 44) u64 64),Z3939⟩,⟨(R u79 Z556 79),(R (R Z1629 u28 28) u64 64),(R u58 (R u57 Z2949 57) 58),(R (R Z4162 u56 56) u120 120)⟩,⟨(R u79 Z812 79),(R u37 Z1970 37),Z3327,(R u79 Z812 79)⟩,⟨(R u85 Z1103 85),Z2276,Z3708,(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1109 85),(R u101 Z2320 101),Z3724⟩,⟨Z402,(R u85 Z1482 85),Z2482,Z3950⟩,⟨Z566,Z1646,Z3052,Z4167⟩,⟨Z817,(R u101 Z1995 101),Z3337,Z817⟩⟩,⟨⟨Z87,(R u85 Z1170 85),Z2362,Z3821⟩,⟨Z472,Z1530,(R (R Z2616 u49 49) u59 59),Z4033⟩,⟨(R u79 Z645 79),Z1765,Z3188,(R u79 Z645 79)⟩,⟨(R u114 Z928 114),(R (R Z2063 u100 100) u120 120),Z3508,(R u114 Z928 114)⟩⟩,⟨⟨Z155,Z1225,Z2388,Z3885⟩,⟨Z502,Z1553,(R u114 Z2675 114),Z4068⟩,⟨(R u79 Z757 79),(R (R u36 Z1842 36) u44 44),Z3247,(R u79 Z757 79)⟩,⟨Z980,Z2170,Z3575,Z980⟩⟩,⟨⟨Z287,(R Z1339 u122 122),(R u79 Z2424 79),Z3922⟩,⟨Z542,(R u79 Z1589 79),Z2852,(R (R Z4129 u56 56) u120 120)⟩,⟨Z795,(R u101 Z1934 101),(R Z3311 u120 120),Z795⟩,⟨(R Z1039 u92 92),Z2253,Z3656,(R Z1039 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1128,Z2330,Z3758⟩,⟨(R u65 Z434 65),Z1500,(R u121 (R u114 Z2516 114) 121),(R (R Z3957 u56 56) u120 120)⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1654 u92 92),(R (R (R Z3100 u92 92) u122 122) u123 123),(R (R Z590 u28 28) u44 44)⟩,⟨Z829,(R u101 Z2000 101),Z3427,Z829⟩⟩,⟨⟨(R u65 Z115 65),Z1187,Z2368,Z3854⟩,⟨Z484,Z1537,Z2636,Z4041⟩,⟨(R Z669 u69 69),(R u36 Z1775 36),Z3200,(R Z669 u69 69)⟩,⟨Z943,(R u121 Z2102 121),Z3515,Z943⟩⟩,⟨⟨(R u36 Z160 36),(R u121 Z1271 121),(R Z2408 u15 15),Z3900⟩,⟨Z507,Z1560,(R (R (R Z2775 u50 50) u53 53) u56 56),(R (R Z4075 u56 56) u120 120)⟩,⟨(R u79 Z773 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z3260 u123 123),(R u79 Z773 79)⟩,⟨(R Z985 u81 81),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3602,(R Z985 u81 81)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z1364 u25 25) u28 28) u59 59),(R u79 Z2428 79),Z3929⟩,⟨Z546,(R u79 Z1596 79),(R u121 Z2940 121),Z4138⟩,⟨(R u79 Z805 79),(R u101 Z1939 101),Z3317,(R u79 Z805 79)⟩,⟨(R u85 Z1060 85),Z2261,Z3665,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1156 85),Z2342,Z3763⟩,⟨(R u65 Z450 65),Z1511,(R u114 Z2586 114),Z4017⟩,⟨Z600,(R Z1658 u92 92),(R u121 Z3132 121),Z600⟩,⟨Z897,(R u36 Z2022 36),Z3436,Z897⟩⟩,⟨⟨(R u65 Z127 65),(R Z1205 u56 56),Z2373,Z3863⟩,⟨Z491,Z1541,(R Z2644 u123 123),Z4049⟩,⟨Z709,Z1810,(R Z3209 u122 122),Z709⟩,⟨(R Z959 u17 17),(R (R Z2139 u41 41) u44 44),Z3524,(R Z959 u17 17)⟩⟩,⟨⟨Z175,(R Z1282 u81 81),Z2413,Z3907⟩,⟨Z516,Z1580,(R (R Z2803 u117 117) u120 120),Z4114⟩,⟨Z777,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3293,Z777⟩,⟨(R Z1010 u28 28),Z2205,Z3618,(R Z1010 u28 28)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1390 u92 92) u123 123),(R (R Z2456 u44 44) u64 64),(R (R Z3936 u56 56) u120 120)⟩,⟨(R u79 Z551 79),Z1601,(R u121 Z2944 121),Z4151⟩,⟨(R u79 Z809 79),(R u37 Z1959 37),Z3322,(R u79 Z809 79)⟩,⟨Z1076,(R Z2270 u100 100),Z3672,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u85 Z1166 85),Z2354,Z3789⟩,⟨Z462,Z1516,(R (R u114 Z2592 114) u122 122),Z4024⟩,⟨(R Z614 u92 92),(R (R Z1737 u33 33) u50 50),(R u121 Z3144 121),(R Z614 u92 92)⟩,⟨Z923,Z2052,Z3495,Z923⟩⟩,⟨⟨Z139,Z1216,Z2382,Z3875⟩,⟨Z498,Z1545,(R u36 Z2655 36),(R (R Z4061 u56 56) u120 120)⟩,⟨Z722,(R (R Z1814 u97 97) u100 100),(R (R (R Z3233 u59 59) u61 61) u64 64),Z722⟩,⟨Z969,(R Z2166 u122 122),Z3563,Z969⟩⟩,⟨⟨Z184,Z1319,(R u79 Z2417 79),Z3915⟩,⟨Z528,(R u79 Z1585 79),(R (R Z2829 u53 53) u56 56),Z4121⟩,⟨Z791,(R u37 Z1910 37),Z3302,Z791⟩,⟨Z1025,(R Z2221 u123 123),Z3641,Z1025⟩⟩,⟨⟨(R u79 Z346 79),Z1447,Z2466,Z3943⟩,⟨(R u79 Z557 79),(R (R Z1631 u28 28) u64 64),(R u58 (R u57 Z2950 57) 58),(R (R Z4163 u56 56) u120 120)⟩,⟨(R u79 Z813 79),(R u37 Z1972 37),Z3328,(R u79 Z813 79)⟩,⟨(R u85 Z1104 85),(R u37 Z2278 37),Z3716,(R u85 Z1104 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1110 85),(R u101 Z2322 101),Z3746⟩,⟨Z403,(R u85 Z1487 85),Z2484,Z3951⟩,⟨Z567,Z1647,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z567⟩,⟨Z819,(R u101 Z1996 101),Z3339,Z819⟩⟩,⟨⟨Z88,(R u85 Z1171 85),Z2365,Z3823⟩,⟨Z473,Z1532,(R (R Z2618 u49 49) u59 59),Z4034⟩,⟨(R u79 Z647 79),(R u36 Z1770 36),Z3193,(R u79 Z647 79)⟩,⟨(R u114 Z929 114),(R u121 Z2093 121),Z3510,(R u114 Z929 114)⟩⟩,⟨⟨(R u36 Z156 36),(R Z1231 u120 120),Z2390,Z3886⟩,⟨Z503,Z1554,(R u114 Z2677 114),Z4069⟩,⟨(R u79 Z761 79),(R (R u36 Z1843 36) u44 44),Z3252,(R u79 Z761 79)⟩,⟨Z981,Z2188,Z3577,Z981⟩⟩,⟨⟨Z288,(R (R Z1340 u92 92) u122 122),Z2425,Z3923⟩,⟨(R u79 Z543 79),(R u79 Z1591 79),(R (R Z2855 u117 117) u120 120),Z4130⟩,⟨Z796,(R u101 Z1936 101),(R Z3314 u120 120),Z796⟩,⟨(R Z1040 u92 92),Z2255,Z3658,(R Z1040 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1130 21),Z2332,Z3759⟩,⟨(R u65 Z441 65),Z1501,(R u114 Z2579 114),Z3958⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1655 u92 92),(R (R (R Z3101 u92 92) u122 122) u123 123),(R (R Z591 u28 28) u44 44)⟩,⟨Z883,Z2009,Z3432,Z883⟩⟩,⟨⟨(R u65 Z116 65),Z1193,Z2369,Z3858⟩,⟨Z486,Z1538,Z2639,Z4043⟩,⟨Z671,(R Z1791 u33 33),(R Z3205 u122 122),Z671⟩,⟨Z945,(R u121 Z2106 121),Z3517,Z945⟩⟩,⟨⟨(R u36 Z161 36),(R u121 Z1274 121),Z2409,Z3901⟩,⟨Z510,Z1562,(R u114 Z2796 114),Z4076⟩,⟨(R u79 Z774 79),(R u101 Z1889 101),(R Z3262 u123 123),(R u79 Z774 79)⟩,⟨(R Z988 u81 81),(R (R Z2195 u44 44) u59 59),Z3614,(R Z988 u81 81)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2429,Z3930⟩,⟨Z547,Z1597,(R u121 Z2941 121),Z4139⟩,⟨(R u79 Z806 79),(R u101 Z1940 101),Z3318,(R u79 Z806 79)⟩,⟨(R u85 Z1062 85),Z2262,Z3666,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1157 85),Z2343,Z3764⟩,⟨Z455,Z1512,(R (R u114 Z2588 114) u122 122),Z4018⟩,⟨Z604,Z1712,(R u121 Z3137 121),Z604⟩,⟨(R (R Z908 u17 17) u50 50),(R u36 Z2029 36),Z3437,(R (R Z908 u17 17) u50 50)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1206 u56 56),Z2374,Z3864⟩,⟨Z492,Z1542,(R Z2645 u123 123),Z4050⟩,⟨Z718,Z1811,(R Z3210 u122 122),Z718⟩,⟨(R Z962 u17 17),Z2152,Z3525,(R Z962 u17 17)⟩⟩,⟨⟨Z178,Z1288,Z2414,Z3909⟩,⟨Z520,(R u79 Z1582 79),Z2806,Z4115⟩,⟨Z788,Z1905,Z3294,Z788⟩,⟨(R Z1013 u28 28),(R Z2217 u123 123),Z3619,(R Z1013 u28 28)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1391 u92 92) u123 123),(R (R Z2458 u44 44) u64 64),Z3937⟩,⟨Z554,Z1606,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4152⟩,⟨(R u79 Z810 79),(R u37 Z1961 37),Z3323,(R u79 Z810 79)⟩,⟨(R u21 Z1077 21),(R Z2271 u100 100),Z3689,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u85 Z1167 85),Z2356,Z3791⟩,⟨Z463,Z1525,Z2594,Z4025⟩,⟨(R Z615 u92 92),(R u114 Z1755 114),(R Z3155 u117 117),(R Z615 u92 92)⟩,⟨(R u114 Z924 114),(R (R Z2058 u100 100) u120 120),Z3500,(R u114 Z924 114)⟩⟩,⟨⟨Z141,Z1219,Z2383,Z3880⟩,⟨Z499,Z1546,Z2656,Z4062⟩,⟨Z723,(R u36 Z1825 36),(R (R (R Z3234 u59 59) u61 61) u64 64),Z723⟩,⟨Z970,(R Z2167 u122 122),Z3564,Z970⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z1336 u92 92) u122 122),(R u79 Z2418 79),Z3916⟩,⟨(R Z538 u15 15),Z1586,Z2849,Z4122⟩,⟨Z792,Z1931,Z3303,Z792⟩,⟨(R Z1036 u92 92),(R Z2222 u123 123),Z3651,(R Z1036 u92 92)⟩⟩,⟨⟨Z372,(R u21 Z1449 21),Z2467,Z3944⟩,⟨Z558,(R (R Z1632 u28 28) u64 64),(R u58 (R u57 Z2952 57) 58),(R (R Z4164 u56 56) u120 120)⟩,⟨Z814,(R u101 Z1985 101),Z3331,Z814⟩,⟨(R u85 Z1106 85),(R u101 Z2304 101),Z3719,(R u85 Z1106 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u85 Z1111 85),Z2325,Z3752⟩,⟨Z404,(R u85 Z1488 85),Z2486,Z3952⟩,⟨(R (R Z588 u28 28) u44 44),Z1648,Z3095,(R (R Z588 u28 28) u44 44)⟩,⟨Z820,(R u101 Z1997 101),Z3341,Z820⟩⟩,⟨⟨(R u1 Z91 1),Z1180,Z2366,Z3824⟩,⟨Z474,Z1533,(R Z2619 u59 59),Z4035⟩,⟨(R u79 Z648 79),(R u36 Z1773 36),Z3198,(R u79 Z648 79)⟩,⟨(R Z930 u81 81),(R u121 Z2096 121),Z3512,(R Z930 u81 81)⟩⟩,⟨⟨Z158,(R u121 Z1265 121),Z2394,Z3895⟩,⟨Z504,Z1557,Z2682,Z4070⟩,⟨(R u79 Z771 79),(R (R u36 Z1844 36) u44 44),(R Z3258 u123 123),(R u79 Z771 79)⟩,⟨Z982,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3578,Z982⟩⟩,⟨⟨Z293,Z1341,(R u79 Z2426 79),Z3924⟩,⟨(R u79 Z544 79),Z1592,(R (R Z2856 u117 117) u120 120),Z4134⟩,⟨Z797,(R u101 Z1937 101),(R Z3315 u120 120),Z797⟩,⟨(R Z1041 u92 92),Z2256,Z3661,(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1131 21),Z2333,Z3760⟩,⟨(R u65 Z443 65),Z1503,(R u114 Z2580 114),Z3959⟩,⟨Z595,Z1656,(R (R (R Z3102 u92 92) u122 122) u123 123),Z595⟩,⟨Z894,Z2011,Z3433,Z894⟩⟩,⟨⟨(R u65 Z117 65),Z1196,Z2371,Z3860⟩,⟨Z488,Z1539,(R Z2641 u123 123),(R (R Z4046 u56 56) u120 120)⟩,⟨Z688,Z1808,(R Z3206 u122 122),Z688⟩,⟨Z954,(R Z2112 u97 97),Z3521,Z954⟩⟩,⟨⟨Z172,(R u121 Z1277 121),Z2411,Z3902⟩,⟨Z512,Z1566,(R u114 Z2797 114),Z4077⟩,⟨(R u79 Z775 79),(R u101 Z1891 101),(R Z3263 u123 123),(R u79 Z775 79)⟩,⟨Z989,(R (R Z2196 u41 41) u59 59),Z3615,Z989⟩⟩,⟨⟨Z332,(R (R Z1366 u28 28) u59 59),Z2435,Z3931⟩,⟨Z548,(R u79 Z1598 79),(R u121 Z2942 121),Z4140⟩,⟨(R u79 Z807 79),(R u101 Z1941 101),Z3319,(R u79 Z807 79)⟩,⟨(R u85 Z1066 85),Z2265,Z3668,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1158 85),Z2344,Z3784⟩,⟨Z459,Z1514,(R (R u114 Z2589 114) u122 122),Z4019⟩,⟨Z606,(R u36 Z1723 36),(R u121 Z3138 121),Z606⟩,⟨Z920,(R Z2035 u56 56),Z3439,Z920⟩⟩,⟨⟨(R u65 Z129 65),Z1213,Z2375,Z3866⟩,⟨Z495,Z1543,(R Z2646 u123 123),Z4056⟩,⟨Z719,(R (R Z1812 u97 97) u100 100),Z3211,Z719⟩,⟨Z967,Z2158,Z3546,Z967⟩⟩,⟨⟨Z179,Z1305,(R u79 Z2415 79),Z3911⟩,⟨Z521,Z1583,Z2823,Z4117⟩,⟨Z789,(R u37 Z1906 37),Z3296,Z789⟩,⟨(R Z1014 u28 28),(R Z2219 u123 123),Z3620,(R Z1014 u28 28)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1392 u92 92) u123 123),(R (R Z2460 u44 44) u64 64),Z3938⟩,⟨(R u79 Z555 79),(R (R Z1628 u28 28) u64 64),(R u58 (R u57 Z2947 57) 58),Z4153⟩,⟨(R u79 Z811 79),(R u37 Z1969 37),Z3325,(R u79 Z811 79)⟩,⟨(R u21 Z1078 21),(R Z2274 u100 100),Z3690,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u85 Z1168 85),Z2358,Z3792⟩,⟨Z470,Z1527,Z2613,(R (R Z4030 u56 56) u120 120)⟩,⟨(R Z616 u92 92),(R u114 Z1758 114),Z3158,(R Z616 u92 92)⟩,⟨(R u114 Z925 114),(R (R Z2060 u100 100) u120 120),Z3501,(R u114 Z925 114)⟩⟩,⟨⟨Z149,Z1220,Z2385,Z3881⟩,⟨Z500,Z1547,(R u36 Z2657 36),Z4063⟩,⟨(R u79 Z751 79),(R (R u36 Z1839 36) u44 44),(R (R Z3236 u59 59) u64 64),(R u79 Z751 79)⟩,⟨Z971,(R Z2168 u122 122),Z3569,Z971⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z1337 u92 92) u122 122),Z2420,Z3917⟩,⟨(R u79 Z539 79),(R u79 Z1587 79),Z2850,Z4123⟩,⟨Z793,(R u101 Z1932 101),Z3306,Z793⟩,⟨(R Z1037 u92 92),Z2250,Z3653,(R Z1037 u92 92)⟩⟩,⟨⟨Z400,(R u85 Z1475 85),Z2474,Z3945⟩,⟨Z562,Z1634,(R u58 (R u57 Z2953 57) 58),Z4165⟩,⟨Z815,(R u101 Z1986 101),Z3333,Z815⟩,⟨(R u85 Z1107 85),(R u101 Z2310 101),Z3721,(R u85 Z1107 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
