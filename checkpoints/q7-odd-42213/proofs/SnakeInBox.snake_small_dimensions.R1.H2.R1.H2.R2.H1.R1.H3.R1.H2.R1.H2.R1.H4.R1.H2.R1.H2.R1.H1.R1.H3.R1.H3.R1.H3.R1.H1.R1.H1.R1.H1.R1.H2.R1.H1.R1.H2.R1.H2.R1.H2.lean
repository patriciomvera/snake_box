import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2714887 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375461) (lf 57349) (lf 57349)) (node (lf 123705863954585) (lf 16913358972) (lf 123705863954585) (lf 123705863954585)) (lf 12101532530700077006856) (lf 7047258185)) (node (node (lf 84122371432581) (lf 86871619387416) (lf 84122371432581) (lf 84122371432581)) (lf 7315365933) (lf 5436416017) (lf 1007715)) (node (node (lf 46731190542357) (lf 14228414548) (lf 46731190542357) (lf 46731190542357)) (lf 30239992635415) (lf 6376087635) (lf 1720444884026638398)) (node (node (lf 87421711769747) (lf 14362001475) (lf 87421711769747) (lf 87421711769747)) (lf 516129) (lf 140202699612319) (lf 3244331))) (node (node (node (lf 2483101701) (lf 3408241) (lf 2483101701) (lf 2483101701)) (lf 55528894275589) (lf 1925339) (lf 876643)) (node (node (lf 112710479126669) (lf 136349643374616) (lf 112710479126669) (lf 112710479126669)) (lf 7449485359) (lf 14698602707) (lf 1728691)) (node (node (lf 99516071190661) (lf 17046683683) (lf 99516071190661) (lf 99516071190661)) (lf 12685107355) (lf 51133398294557) (lf 141304291852512)) (node (node (lf 85837127663781805736280084) (lf 116561655005256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1613893) (lf 17248821469) (lf 3547567))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540137479) (lf 15906611405) (lf 139104127590573)) (node (node (lf 1187857) (lf 126454307012636) (lf 1187857) (lf 1187857)) (lf 401455) (lf 52232641470487) (lf 8389615675)) (node (node (lf 47832447049751) (lf 17047027838) (lf 47832447049751) (lf 47832447049751)) (lf 8389107757) (lf 139103053766813) (lf 3383707)) (node (node (lf 86441664369572614550765582) (lf 136353669906516) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 7822338331541218279556) (lf 13134550210374361710628) (lf 3342667))) (node (node (node (lf 13355901063) (lf 86871082516496) (lf 13355901063) (lf 13355901063)) (lf 1044931881915941000) (lf 16040730831) (lf 131407143362735)) (node (node (lf 3422724115) (lf 15771877406) (lf 3422724115) (lf 3422724115)) (lf 1482805) (lf 16711868617) (lf 1711436585126035516)) (node (node (lf 18143619768341) (lf 1597494) (lf 18143619768341) (lf 18143619768341)) (lf 8523341883) (lf 53332690001951) (lf 3277083)) (node (node (lf 53328528793617) (lf 138553498501216) (lf 53328528793617) (lf 53328528793617)) (lf 127007083520135) (lf 127008828350631) (lf 3490139)))) (node (node (node (node (lf 1106053) (lf 3506533) (lf 1106053) (lf 1106053)) (node (lf 1008894837687255184) (lf 139654620758136) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 13490495625) (lf 128108608659657)) (node (node (lf 92919001391241) (lf 98966247473176) (lf 92919001391241) (lf 92919001391241)) (lf 11879686285) (lf 114912724066449) (lf 811059)) (node (node (lf 46731190509573) (lf 15033720928) (lf 46731190509573) (lf 46731190509573)) (lf 8120623157) (lf 14967087323) (lf 141304358887615)) (node (node (lf 120407194820755) (lf 15301640259) (lf 120407194820755) (lf 120407194820755)) (lf 4094042145) (lf 9371954918371161194702) (lf 3424565))) (node (node (node (lf 4630683653) (lf 3506545) (lf 4630683653) (lf 4630683653)) (lf 95119098552453) (lf 6241787981) (lf 1925347)) (node (node (lf 918828892453732493) (lf 10469269532) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879702695) (lf 1744981) (lf 16712130775)) (node (node (lf 117110136348821) (lf 1376323) (lf 117110136348821) (lf 117110136348821)) (lf 12550824091) (lf 68725987057741) (lf 3195139)) (node (node (lf 121506572230805) (lf 126457259802696) (lf 121506572230805) (lf 121506572230805)) (lf 46734143692805) (lf 1859683) (lf 3227975))) (node (node (node (lf 4764803079) (lf 3441021) (lf 4764803079) (lf 4764803079)) (lf 127005338443943) (lf 1695823) (lf 1135037413930401964)) (node (node (lf 97317584773263) (lf 139648446742556) (lf 97317584773263) (lf 97317584773263)) (lf 97318390276241) (lf 1540278906820018198) (lf 16980599003)) (node (node (lf 87421443301523) (lf 109963242962996) (lf 87421443301523) (lf 87421443301523)) (lf 103916399665309) (lf 139103053717709) (lf 3326217)) (node (node (lf 7010483411371519295630) (lf 125358687682646) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 47834058006599) (lf 1062977070778040516) (lf 3424597))) (node (node (node (lf 40133315338247) (lf 98965710602256) (lf 40133315338247) (lf 40133315338247)) (lf 1433773) (lf 13893165199) (lf 7449976913)) (node (node (lf 10403094675) (lf 1376291) (lf 10403094675) (lf 10403094675)) (lf 11363464594523139899412) (lf 15101239449) (lf 141304224522429)) (node (node (lf 10805780631) (lf 15033172022) (lf 10805780631) (lf 10805780631)) (lf 8523341871) (lf 52232909938719) (lf 3522845)) (node (node (lf 2214830097) (lf 15772450916) (lf 2214830097) (lf 2214830097)) (lf 127008023044231) (lf 8781695141208057757862) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3424615) (lf 1204359) (lf 1204359)) (lf 811043) (lf 1695949) (lf 136904835899593)) (node (node (lf 7379454317793297612932) (lf 109961363914776) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 15906218149) (lf 1728595) (lf 2023651)) (node (node (lf 86321931657363) (lf 15436374118) (lf 86321931657363) (lf 86321931657363)) (lf 434201) (lf 14698569883) (lf 9445881521099197104318)) (node (node (lf 981886983952621714) (lf 1925187) (lf 981886983952621714) (lf 981886983952621714)) (lf 565315) (lf 1585320401457348688) (lf 3506487))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (lf 125905424130181) (lf 7315628109) (lf 7315693645)) (node (node (lf 113809185431687) (lf 10469425180) (lf 113809185431687) (lf 113809185431687)) (lf 12819226791) (lf 1531274456545771540) (lf 2039929)) (node (node (lf 1237015) (lf 14362673238) (lf 1237015) (lf 1237015)) (lf 4094124085) (lf 51132995575837) (lf 3293443)) (node (node (lf 6936696433977169445004) (lf 138551887888456) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 97926681079912863791333380) (lf 8634112179769926238370) (lf 3424585))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (lf 97318121824421) (lf 6375989319) (lf 7449927727)) (node (node (lf 7674566190327676371080) (lf 10603642910) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466419) (lf 14967038151) (lf 9372081034554964132026)) (node (node (lf 118207768879239) (lf 125356405981236) (lf 118207768879239) (lf 118207768879239)) (lf 139100905971885) (lf 9298167940976811344076) (lf 3522833)) (node (node (lf 8191210140627843072142) (lf 136353804124246) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 56629748359175) (lf 1062977070777794724) (lf 3359063))) (node (node (node (lf 40133852274697) (lf 116557896908816) (lf 40133852274697) (lf 40133852274697)) (lf 1532067) (lf 53331750412361) (lf 7315726417)) (node (node (lf 12013756563) (lf 442403) (lf 12013756563) (lf 12013756563)) (lf 103366241173652) (lf 16711950537) (lf 1139548160517701820)) (node (node (lf 720660063086346376) (lf 1925174) (lf 720660063086346376) (lf 720660063086346376)) (lf 69823216672815) (lf 105785658228184424664121374) (lf 3326241)) (node (node (lf 53328528744465) (lf 15435915366) (lf 53328528744465) (lf 53328528744465)) (lf 1646665) (lf 1908841) (lf 3473761)))) (node (node (node (node (lf 1597587) (lf 3211631) (lf 1597587) (lf 1597587)) (lf 1859747) (lf 1695939) (lf 1117020816129425608)) (node (node (lf 9887797121270329483268) (lf 125354526933016) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8707709976289488437388) (lf 6107619411) (lf 2056403)) (node (node (lf 117110136283283) (lf 16643981347) (lf 117110136283283) (lf 117110136283283)) (lf 1531963) (lf 53332555817045) (lf 141304359002337)) (node (node (lf 33537319477269) (lf 16912449603) (lf 33537319477269) (lf 33537319477269)) (lf 1614019) (lf 1585320401323032608) (lf 3408193))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (lf 8412490009117514285188) (lf 14027432077) (lf 68726792429645)) (node (node (lf 113810124955783) (lf 116558702215196) (lf 113810124955783) (lf 113810124955783)) (lf 16040583343) (lf 14832803989) (lf 140754200477928)) (node (node (lf 47832447000599) (lf 1376363) (lf 47832447000599) (lf 47832447000599)) (lf 68723570860061) (lf 139103322218715) (lf 3449251)) (node (node (lf 8117414157133615890572) (lf 125358553464916) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 125907571875973) (lf 59930430971973) (lf 3195211))) (node (node (node (lf 10134610055) (lf 3473791) (lf 10134610055) (lf 10134610055)) (lf 792726454291169416) (lf 7449731087) (lf 69826438291503)) (node (node (lf 7674638256168252833928) (lf 116558836432926) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550840499) (lf 16711868629) (lf 68727731888189)) (node (node (lf 963853893275631750) (lf 136351522422836) (lf 963853893275631750) (lf 963853893275631750)) (lf 1135011022429847708) (lf 53332690034775) (lf 3326229)) (node (node (lf 53328528793629) (lf 126458870415456) (lf 53328528793629) (lf 53328528793629)) (lf 98531217785703672605851654) (lf 13208337187768711561254) (lf 3490135))) (node (node (node (lf 92918464454791) (lf 126453501706256) (lf 92918464454791) (lf 92918464454791)) (lf 7315267629) (lf 5436448841) (lf 1657385143260479536)) (node (node (lf 46730922074131) (lf 1597603) (lf 46730922074131) (lf 46730922074131)) (lf 4228309031) (lf 1117015867253227720) (lf 69827243663423)) (node (node (lf 10404224882845128286226) (lf 13422362691) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015844126878) (lf 140202833862863) (lf 3211559)) (node (node (lf 88521357631641) (lf 139653412798566) (lf 88521357631641) (lf 88521357631641)) (lf 12101532530700077023300) (lf 8121032807) (lf 3195235))))) (node (node (node (node (node (lf 155653) (lf 3391845) (lf 155653) (lf 155653)) (node (lf 88521223381137) (lf 17046683755) (lf 88521223381137) (lf 88521223381137)) (lf 13490512069) (lf 66527500738633)) (node (node (lf 92918464454789) (lf 10200834072) (lf 92918464454789) (lf 92918464454789)) (lf 7315234829) (lf 6510223377) (lf 1007699)) (node (node (lf 46730922074117) (lf 14362001443) (lf 46730922074117) (lf 46730922074117)) (lf 11437260579116744491030) (lf 8255168603) (lf 141304358985967)) (node (node (lf 102815008792731) (lf 14362894422) (lf 102815008792731) (lf 102815008792731)) (lf 4228259873) (lf 140202699579599) (lf 3309867))) (node (node (node (lf 4630585349) (lf 3441009) (lf 4630585349) (lf 4630585349)) (lf 10773132750418740527108) (lf 1053962173398220994) (lf 1007723)) (node (node (lf 95118293049477) (lf 138548666662936) (lf 95118293049477) (lf 95118293049477)) (lf 7449468967) (lf 14430134419) (lf 1126035161941164210)) (node (node (lf 117108257235077) (lf 17046986878) (lf 117108257235077) (lf 117108257235077)) (lf 16845873339) (lf 53332555767885) (lf 141304157634784)) (node (node (lf 85837127663781805736230924) (lf 117661166649416) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 46734412161093) (lf 17248821457) (lf 3178821))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (lf 10846928735012479320070) (lf 14832738445) (lf 130307497500845)) (node (node (lf 82209907429036952849072140) (lf 10469859356) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 401453) (lf 52232641372183) (lf 8523833435)) (node (node (lf 47832446984199) (lf 12080037940) (lf 47832446984199) (lf 47832446984199)) (lf 8389107741) (lf 139103322218709) (lf 3178761)) (node (node (lf 105014166282391) (lf 138552693194836) (lf 105014166282391) (lf 105014166282391)) (lf 8412634141899923931268) (lf 13134568226422339960868) (lf 3359055))) (node (node (node (lf 13356032135) (lf 9663963152) (lf 13356032135) (lf 13356032135)) (lf 385069) (lf 14027448463) (lf 140203773255855)) (node (node (lf 3422740499) (lf 136350046027806) (lf 3422740499) (lf 3422740499)) (lf 33538661834773) (lf 14430052505) (lf 141304224768189)) (node (node (lf 13745439023113) (lf 13422362678) (lf 13745439023113) (lf 13745439023113)) (lf 4228309039) (lf 69825498701903) (lf 3293467)) (node (node (lf 6509830175) (lf 139653010145376) (lf 6509830175) (lf 6509830175)) (lf 127008023109831) (lf 131407143297191) (lf 3178845)))) (node (node (node (node (lf 1204357) (lf 3539301) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 139654889193596) (lf 1335331) (lf 1335331)) (lf 15638077641) (lf 128108608659625)) (node (node (lf 110511187435657) (lf 10200989720) (lf 110511187435657) (lf 110511187435657)) (lf 15906250925) (lf 123709085556881) (lf 679987)) (node (node (lf 46732801187861) (lf 15301640227) (lf 46732801187861) (lf 46732801187861)) (lf 450585) (lf 14832853147) (lf 9445881521099734106334)) (node (node (lf 837756402579759250) (lf 15302418532) (lf 837756402579759250) (lf 837756402579759250)) (lf 401441) (lf 1843297) (lf 3506485))) (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (lf 125905692598437) (lf 7315529805) (lf 2056427)) (node (node (lf 918828892453707908) (lf 10940022812) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819243183) (lf 51132995625029) (lf 17114783975)) (node (node (lf 117110136283269) (lf 1597608) (lf 117110136283269) (lf 117110136283269)) (lf 16845856923) (lf 53332555702301) (lf 3219847)) (node (node (lf 103914386186381) (lf 13422649416) (lf 103914386186381) (lf 103914386186381)) (lf 55530236715013) (lf 6913040483) (lf 3342663))) (node (node (node (lf 1543626759) (lf 3473789) (lf 1543626759) (lf 1543626759)) (lf 127004935774343) (lf 5436465223) (lf 1957999)) (node (node (lf 114910844559503) (lf 10940039198) (lf 114910844559503) (lf 114910844559503)) (lf 97318457409704) (lf 1540282755446259734) (lf 16980598971)) (node (node (lf 118207768879251) (lf 116560312827956) (lf 118207768879251) (lf 118207768879251)) (lf 139100906021045) (lf 121510330736797) (lf 3326221)) (node (node (lf 8191075032088930599054) (lf 126458199326806) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 56630151028807) (lf 1062977070778040484) (lf 3473749))) (node (node (node (lf 40133852209159) (lf 9664118800) (lf 40133852209159) (lf 40133852209159)) (lf 1417379) (lf 16040845519) (lf 7449976881)) (node (node (lf 10403111059) (lf 1376419) (lf 10403111059) (lf 10403111059)) (lf 103915996995733) (lf 16711852233) (lf 1153060609606910172)) (node (node (lf 10268893321) (lf 15301640246) (lf 10268893321) (lf 10268893321)) (lf 8523341855) (lf 69825364418639) (lf 3359007)) (node (node (lf 53328528777233) (lf 136354743648356) (lf 53328528777233) (lf 53328528777233)) (lf 8486466157489772093634) (lf 9076843046387410583718) (lf 3375457)))) (node (node (node (node (lf 1335431) (lf 3457383) (lf 1335431) (lf 1335431)) (lf 1351843) (lf 1679555) (lf 136904835899561)) (node (node (lf 1155085) (lf 116558433779736) (lf 1155085) (lf 1155085)) (lf 12684992653) (lf 5839167571) (lf 2023635)) (node (node (lf 99516071190675) (lf 1925155) (lf 99516071190675) (lf 99516071190675)) (lf 991285) (lf 16846119067) (lf 9445881518900173848766)) (node (node (lf 1286173) (lf 1597547) (lf 1286173) (lf 1286173)) (lf 581699) (lf 1585320401457348640) (lf 3522871))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (lf 99517413499013) (lf 7315496973) (lf 7315693613)) (node (node (lf 96217938927759) (lf 10469531676) (lf 96217938927759) (lf 96217938927759)) (lf 11745419407) (lf 1531270608053633044) (lf 25233924200)) (node (node (lf 47830433718291) (lf 15033761888) (lf 47830433718291) (lf 47830433718291)) (lf 4094124061) (lf 68725718556701) (lf 3326211)) (node (node (lf 8117288054694580748428) (lf 139651399532616) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 97926681115943859833552900) (lf 1876069) (lf 3457353))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (lf 92919941079177) (lf 7449731143) (lf 8523735119)) (node (node (lf 7674638247921714299016) (lf 10603749406) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3691421747) (lf 14430036119) (lf 2072701)) (node (node (lf 118208171532435) (lf 126455917625396) (lf 118208171532435) (lf 118208171532435)) (lf 139100905971869) (lf 8265136760400524181660) (lf 3522835)) (node (node (lf 8191210140077751713934) (lf 138552827412566) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 56630687948871) (lf 1892455) (lf 3408215))) (node (node (node (lf 9739988966106397196292) (lf 117657408552976) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1053944579064430754) (lf 5436465225) (lf 7315726385)) (node (node (lf 14161240211) (lf 1335350) (lf 14161240211) (lf 14161240211)) (lf 99517749035156) (lf 15101141145) (lf 1153060608667254972)) (node (node (lf 1269787) (lf 16643981366) (lf 1269787) (lf 1269787)) (lf 69823216672799) (lf 140202833862875) (lf 3227941)) (node (node (lf 6509830169) (lf 15772467302) (lf 6509830169) (lf 6509830169)) (lf 44535120453701) (lf 7047274597) (lf 3490145)))) (node (node (node (node (lf 873787397950718084) (lf 3285391) (lf 873787397950718084) (lf 873787397950718084)) (lf 1351717) (lf 1794255) (lf 1925227)) (node (node (lf 86321394720901) (lf 126454038577176) (lf 86321394720901) (lf 86321394720901)) (lf 1433647) (lf 5839151123) (lf 2056371)) (node (node (lf 86321931657349) (lf 16644333688) (lf 86321931657349) (lf 86321931657349)) (lf 4228358203) (lf 68725987057755) (lf 141304358969569)) (node (node (lf 51129505521685) (lf 16913031292) (lf 51129505521685) (lf 51129505521685)) (lf 1630403) (lf 15101321437) (lf 3440961))) (node (node (node (lf 11074183301) (lf 3473785) (lf 11074183301) (lf 11074183301)) (lf 8412526040113556504708) (lf 14832738501) (lf 68726792429613)) (node (node (lf 113811198828687) (lf 117658213859356) (lf 113811198828687) (lf 113811198828687)) (lf 16040452239) (lf 14295802005) (lf 2056315)) (node (node (lf 47830836371475) (lf 1925288) (lf 47830836371475) (lf 47830836371475)) (lf 4094074925) (lf 123709890977949) (lf 3482023)) (node (node (lf 1302559) (lf 126458065109076) (lf 1302559) (lf 1302559)) (lf 125908377247941) (lf 59930162274341) (lf 3244363))) (node (node (node (lf 11208351879) (lf 3506559) (lf 11208351879) (lf 11208351879)) (lf 1044931881915957412) (lf 100949364644900102929432590) (lf 110621361574202983892762670)) (node (node (lf 1204243) (lf 117658348077086) (lf 1204243) (lf 1204243)) (lf 12148170899) (lf 14430150809) (lf 1711436586065690716)) (node (node (lf 963857191877664902) (lf 138550545711156) (lf 963857191877664902) (lf 963857191877664902)) (lf 1564735) (lf 69825498701915) (lf 3211543)) (node (node (lf 2214846489) (lf 15033262176) (lf 2214846489) (lf 2214846489)) (lf 98531217821735768159698950) (lf 13208364209916567142438) (lf 3539287))) (node (node (node (lf 92919001325703) (lf 136349106503696) (lf 92919001325703) (lf 92919001325703)) (lf 4094009381) (lf 6510223437) (lf 1657385143260282928)) (node (node (lf 29139004465171) (lf 13422362659) (lf 29139004465171) (lf 29139004465171)) (lf 4228309015) (lf 1008923978503880856) (lf 1720444884832075870)) (node (node (lf 10404369013426501156891) (lf 13423370312) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 139650796044462) (lf 123710025097375) (lf 3227943)) (node (node (lf 88521357631633) (lf 16643981419) (lf 88521357631633) (lf 88521357631633)) (lf 12101424440460528091144) (lf 7047274569) (lf 3228003))))) (node (node (node (node (node (lf 155655) (lf 3424613) (lf 155655) (lf 155655)) (node (lf 123705863938201) (lf 17047576702) (lf 123705863938201) (lf 123705863938201)) (lf 13490512009) (lf 8121032777)) (node (node (lf 92919001325701) (lf 10939990040) (lf 92919001325701) (lf 92919001325701)) (lf 11879686309) (lf 114912858284177) (lf 1007667)) (node (node (lf 46732801155093) (lf 14362632278) (lf 46732801155093) (lf 46732801155093)) (lf 450613) (lf 8255135771) (lf 141304358985919)) (node (node (lf 120407194837147) (lf 15033172035) (lf 120407194837147) (lf 120407194837147)) (lf 499761) (lf 140202699579551) (lf 3326251))) (node (node (node (lf 2483134469) (lf 3457393) (lf 2483134469) (lf 2483134469)) (lf 10773348923200854310916) (lf 1679437) (lf 1941739)) (node (node (lf 112710479093893) (lf 139648178307096) (lf 112710479093893) (lf 112710479093893)) (lf 7449600047) (lf 14698569875) (lf 17114800375)) (node (node (lf 117110136316053) (lf 12080971828) (lf 117110136316053) (lf 117110136316053)) (lf 12819325107) (lf 68725987057749) (lf 3162371)) (node (node (lf 88521223397525) (lf 123158724870216) (lf 88521223397525) (lf 88521223397525)) (lf 55530505183301) (lf 17248821409) (lf 3227973))) (node (node (node (lf 1543577607) (lf 3391869) (lf 1543577607) (lf 1543577607)) (lf 10847144907794593103878) (lf 15906480269) (lf 139104127393965)) (node (node (lf 82209907429036952849072136) (lf 136349911810076) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 401425) (lf 1540282755446358086) (lf 8523833403)) (node (node (lf 84022336846697872777953286) (lf 12080144436) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 68723570810909) (lf 139103322218701) (lf 3211529)) (node (node (lf 87421577519247) (lf 139652204838996) (lf 87421577519247) (lf 87421577519247)) (lf 8412670172895966150788) (lf 130307766132901) (lf 3375445))) (node (node (node (lf 7305658333200028598407) (lf 10939924496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 483373) (lf 14966972615) (lf 1076488969238724782)) (node (node (lf 82814444134824463330082835) (lf 138549069316126) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 29140480991253) (lf 16711868569) (lf 141304224653533)) (node (node (lf 1677893641) (lf 14227767350) (lf 1677893641) (lf 1677893641)) (lf 4228309023) (lf 69825498701855) (lf 3326235)) (node (node (lf 2214830105) (lf 126459138850916) (lf 2214830105) (lf 2214830105)) (lf 118211393151111) (lf 9076870068535266394310) (lf 3277149)))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 1335429) (lf 1335429)) (lf 303139) (lf 8560226109437932765320) (lf 136904835915945)) (node (node (lf 110512261177481) (lf 10201096216) (lf 110512261177481) (lf 110512261177481)) (lf 12684992677) (lf 1008921229322191048) (lf 1666398938913718322)) (node (node (lf 46732801122309) (lf 15302156388) (lf 46732801122309) (lf 46732801122309)) (lf 991287) (lf 14967070931) (lf 9445881521099734106302)) (node (node (lf 981886983952629915) (lf 15435874371) (lf 981886983952629915) (lf 981886983952629915)) (lf 1441185969645944864) (lf 53332690051153) (lf 3359031))) (node (node (node (lf 9463472261) (lf 3391859) (lf 9463472261) (lf 9463472261)) (lf 99517145063557) (lf 6241755205) (lf 1941613)) (node (node (lf 9961593105864873598982) (lf 11275567132) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11879702671) (lf 51132995510293) (lf 17114783959)) (node (node (lf 7822122132367603810436) (lf 13423149128) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 9224227824150620029082) (lf 68725987057693) (lf 3227907)) (node (node (lf 103914386137229) (lf 15772221512) (lf 103914386137229) (lf 103914386137229)) (lf 55531042086981) (lf 106993846205060452603936802) (lf 3375433))) (node (node (node (lf 2617434119) (lf 3506557) (lf 2617434119) (lf 2617434119)) (lf 783718705347707014) (lf 6376005711) (lf 8523735143)) (node (node (lf 97316510998665) (lf 11275583518) (lf 97316510998665) (lf 97316510998665)) (lf 97318457409680) (lf 12617996332616565440534) (lf 17114816731)) (node (node (lf 87421443301511) (lf 117659824472116) (lf 87421443301511) (lf 87421443301511)) (lf 139100906021021) (lf 139103053717661) (lf 3244303)) (node (node (lf 8191210140627843104918) (lf 14362173526) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 56630687899719) (lf 1044961022799544484) (lf 3490133))) (node (node (node (lf 40133315338245) (lf 13087408144) (lf 40133315338245) (lf 40133315338245)) (lf 1532077) (lf 16040714383) (lf 7449944113)) (node (node (lf 12013723795) (lf 12080021539) (lf 12013723795) (lf 12013723795)) (lf 103915996881045) (lf 14295834777) (lf 1153060609606910140)) (node (node (lf 10805780629) (lf 15435874358) (lf 10805780629) (lf 10805780629)) (lf 69823216705591) (lf 52232641437727) (lf 3440927)) (node (node (lf 6509830173) (lf 138553766936676) (lf 6509830173) (lf 6509830173)) (lf 7896134315035445444742) (lf 9076870068535266164902) (lf 3408225)))) (node (node (node (node (lf 1597575) (lf 3506535) (lf 1597575) (lf 1597575)) (lf 1368227) (lf 1794253) (lf 128108474212521)) (node (node (lf 15944059559941) (lf 117657945423896) (lf 15944059559941) (lf 15944059559941)) (lf 15906349229) (lf 6107603027) (lf 2023603)) (node (node (lf 117108257235091) (lf 1335403) (lf 117108257235091) (lf 117108257235091)) (lf 8120606745) (lf 9224371956933029675162) (lf 9408965512754617893054)) (node (node (lf 33537051025429) (lf 16643981379) (lf 33537051025429) (lf 33537051025429)) (lf 680003) (lf 12986944728738600452128) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (lf 125906229502117) (lf 14027432133) (lf 8389501005)) (node (node (lf 113810124972175) (lf 13087506460) (lf 113810124972175) (lf 113810124972175)) (lf 16040452263) (lf 12544200348022960848916) (lf 17249018103)) (node (node (lf 47830836387863) (lf 15302197348) (lf 47830836387863) (lf 47830836387863)) (lf 8389107771) (lf 105181121531399715726917660) (lf 3350935)) (node (node (lf 8117414157133615939732) (lf 117661971955796) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 125907840344261) (lf 59930162520133) (lf 3490121))) (node (node (node (lf 11208302727) (lf 3408255) (lf 11208302727) (lf 11208302727)) (lf 128104447402149) (lf 5302181903) (lf 8523735087)) (node (node (lf 7674638256168252850316) (lf 13087522846) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3959873587) (lf 122609976533143) (lf 68727732019293)) (node (node (lf 118208171532423) (lf 12080472116) (lf 118208171532423) (lf 118208171532423)) (lf 139100905906333) (lf 9298167940976811278492) (lf 3178773)) (node (node (lf 1318945) (lf 139652339056726) (lf 1318945) (lf 1318945)) (lf 56630687883271) (lf 13208364209916567371846) (lf 3424599))) (node (node (node (lf 9740205143286557491204) (lf 123154966773776) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 1417261) (lf 6510223439) (lf 7047094321)) (node (node (lf 7748434236364146507923) (lf 1597475) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846776247694688404) (lf 16711950489) (lf 2089087)) (node (node (lf 32437673631771) (lf 16912449590) (lf 32437673631771) (lf 32437673631771)) (lf 140200551866527) (lf 123710025195679) (lf 3309861)) (node (node (lf 6509830161) (lf 136354877866086) (lf 6509830161) (lf 6509830161)) (lf 57729259987013) (lf 66527500755045) (lf 3514795)))) (node (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (lf 55528894341157) (lf 1925327) (lf 893035)) (node (node (lf 95117487743109) (lf 10201423896) (lf 95117487743109) (lf 95117487743109)) (lf 3288719399) (lf 14698586323) (lf 1859795)) (node (node (lf 99516339658901) (lf 16912449571) (lf 99516339658901) (lf 99516339658901)) (lf 8254873627) (lf 53332555816989) (lf 141304224751841)) (node (node (lf 51131384569877) (lf 17046683715) (lf 51131384569877) (lf 51131384569877)) (lf 1728707) (lf 15101321425) (lf 3506497))) (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (lf 1368103) (lf 15906480325) (lf 110016824868412175078228012)) (node (node (lf 927837190414786694) (lf 123155772080156) (lf 927837190414786694) (lf 927837190414786694)) (lf 8781505959783715618958) (lf 990909030104334484) (lf 8523849851)) (node (node (lf 47832446984211) (lf 16644374648) (lf 47832446984211) (lf 47832446984211)) (lf 8389107765) (lf 139103053766869) (lf 3514795)) (node (node (lf 86441664369572614550798358) (lf 14227955796) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 125907840311429) (lf 13134568226422340206660) (lf 3260747))) (node (node (node (lf 13355835527) (lf 83572547584016) (lf 13355835527) (lf 13355835527)) (lf 1044928033423917192) (lf 14027448519) (lf 140203773452495)) (node (node (lf 1543675923) (lf 123155906297886) (lf 1543675923) (lf 1543675923)) (lf 12550824083) (lf 16711950551) (lf 1711436586065690684)) (node (node (lf 963857191810515078) (lf 139650057355316) (lf 963857191810515078) (lf 963857191810515078)) (lf 4228341815) (lf 53332690001999) (lf 3227927)) (node (node (lf 53328528793625) (lf 15772418144) (lf 53328528793625) (lf 53328528793625)) (lf 127007486189767) (lf 128108608413863) (lf 3391835))) (node (node (node (lf 110511187370119) (lf 139647641436176) (lf 110511187370119) (lf 110511187370119)) (lf 3020201997) (lf 6510223433) (lf 1657385142991847472)) (node (node (lf 46731190509587) (lf 13423108168) (lf 46731190509587) (lf 46731190509587)) (lf 3691307031) (lf 6376104027) (lf 1720444884832075838)) (node (node (lf 10404369013426366930962) (lf 14227767363) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 516157) (lf 140202833862815) (lf 3309863)) (node (node (lf 123705863954589) (lf 16644923512) (lf 123705863954589) (lf 123705863954589)) (lf 12101532526851584983048) (lf 66527500755017) (lf 3309923))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457381) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123705863938193) (lf 138555109113976) (lf 123705863938193) (lf 123705863938193)) (lf 15638012101) (lf 136904835916005)) (node (node (lf 110512261111941) (lf 11275534360) (lf 110512261111941) (lf 110512261111941)) (lf 12685025453) (lf 123709085573265) (lf 811091)) (node (node (lf 29139004465157) (lf 15033172003) (lf 29139004465157) (lf 29139004465157)) (lf 3691421721) (lf 104576584825608357357961242) (lf 141304358887647)) (node (node (lf 120407060603027) (lf 15033983072) (lf 120407060603027) (lf 120407060603027)) (lf 499745) (lf 140202699514015) (lf 3391797))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (lf 99517413531813) (lf 5436448837) (lf 1958123)) (node (node (lf 918828891648401540) (lf 86871887822876) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449468943) (lf 8043744303020015894674) (lf 16712130791)) (node (node (lf 99516339626117) (lf 1376310) (lf 99516339626117) (lf 99516339626117)) (lf 12819325083) (lf 53332555767837) (lf 3187075)) (node (node (lf 103914654638235) (lf 125357748158536) (lf 103914654638235) (lf 103914654638235)) (lf 55531042054213) (lf 9445746397716005126304) (lf 3211591))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (lf 96218610196615) (lf 8707854109071898083468) (lf 1067481769849749676)) (node (node (lf 82209907429036952849055752) (lf 138548935098396) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 97318524493969) (lf 1540282755446358038) (lf 17114833147)) (node (node (lf 84023517438318590189256710) (lf 13087703092) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 68723570745373) (lf 139103322218653) (lf 3227913)) (node (node (lf 105014032031895) (lf 123159664394326) (lf 105014032031895) (lf 105014032031895)) (lf 1630279) (lf 130307497435301) (lf 3391829))) (node (node (node (lf 1122313) (lf 11275468816) (lf 1122313) (lf 1122313)) (lf 10994736881380318609442) (lf 16040714439) (lf 1144045712696787118)) (node (node (lf 10134659219) (lf 139648580960286) (lf 10134659219) (lf 10134659219)) (lf 4094074901) (lf 16711950549) (lf 141304224653501)) (node (node (lf 10268893333) (lf 14362001462) (lf 10268893333) (lf 10268893333)) (lf 8523341879) (lf 69825364451415) (lf 3440925)) (node (node (lf 53328528777241) (lf 15301697636) (lf 53328528777241) (lf 53328528777241)) (lf 127007486173319) (lf 9076870068535266394278) (lf 3211615)))) (node (node (node (node (lf 1597573) (lf 3408231) (lf 1597573) (lf 1597573)) (lf 319523) (lf 12175328519692063703106) (lf 128108608430249)) (node (node (lf 110512261243017) (lf 13087473688) (lf 110512261243017) (lf 110512261243017)) (lf 11611185293) (lf 1008921229322158224) (lf 2056439)) (node (node (lf 83417800140907063963435012) (lf 15435874339) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8120623129) (lf 14967070875) (lf 9445881521099733975230)) (node (node (lf 981886983818403986) (lf 15436636262) (lf 981886983818403986) (lf 981886983818403986)) (lf 1597507) (lf 53332690051105) (lf 3408183))) (node (node (node (lf 10000343173) (lf 3506547) (lf 10000343173) (lf 10000343173)) (lf 125906229469349) (lf 7315497029) (lf 8389501029)) (node (node (lf 87420906365063) (lf 98966515908636) (lf 87420906365063) (lf 87420906365063)) (lf 16040468655) (lf 1531274456545771588) (lf 16577781975)) (node (node (lf 7822230218758660702340) (lf 14228455508) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1548349) (lf 68725718556749) (lf 3252619)) (node (node (lf 121506572181645) (lf 136352864600136) (lf 121506572181645) (lf 121506572181645)) (lf 55531042021381) (lf 15504023779) (lf 3408201))) (node (node (node (lf 4764917767) (lf 3539325) (lf 4764917767) (lf 4764917767)) (lf 1035923583015338118) (lf 7449747535) (lf 7449927759)) (node (node (lf 6493974569610265067656) (lf 98966650126366) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318457376912) (lf 14430134471) (lf 17114816699)) (node (node (lf 118208171548823) (lf 123157382692916) (lf 118208171548823) (lf 118208171548823)) (lf 103915996946589) (lf 139103053652125) (lf 3457297)) (node (node (lf 8191210140627843104910) (lf 15772336214) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 47833655336967) (lf 1062975421309026468) (lf 3539285))) (node (node (node (lf 40133852209157) (lf 109960827043856) (lf 40133852209157) (lf 40133852209157)) (lf 1532079) (lf 1712209) (lf 7449747505)) (node (node (lf 14161207443) (lf 12080930868) (lf 14161207443) (lf 14161207443)) (lf 103366241173668) (lf 16711852185) (lf 1153060609606779068)) (node (node (lf 10268876937) (lf 876598) (lf 10268876937) (lf 10268876937)) (lf 69823216705567) (lf 69825364418591) (lf 3522847)) (node (node (lf 2214797329) (lf 139653278580836) (lf 2214797329) (lf 2214797329)) (lf 8486430125394151096454) (lf 9076870067985174806694) (lf 3440993)))) (node (node (node (node (lf 1335443) (lf 3309933) (lf 1335443) (lf 1335443)) (lf 1466531) (lf 1925325) (lf 136904835670185)) (node (node (lf 42333143965709) (lf 123155503644696) (lf 42333143965709) (lf 42333143965709)) (lf 15906218125) (lf 5704933395) (lf 2056419)) (node (node (lf 99516339626131) (lf 1925283) (lf 99516339626131) (lf 99516339626131)) (lf 991257) (lf 1810525) (lf 141304359002361)) (node (node (lf 51129237069845) (lf 16644595832) (lf 51129237069845) (lf 51129237069845)) (lf 811075) (lf 1585320401457250336) (lf 3375425))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (lf 125906229436549) (lf 15906513101) (lf 8389500973)) (node (node (lf 96217938911367) (lf 109961632350236) (lf 96217938911367) (lf 96217938911367)) (lf 12819226767) (lf 1531274456545656852) (lf 17249018089)) (node (node (lf 47830433718279) (lf 15436415078) (lf 47830433718279) (lf 47830433718279)) (lf 68723570860085) (lf 105181121517887267174711324) (lf 3416479)) (node (node (lf 8117414157133615939724) (lf 123159530176596) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 125908377215173) (lf 59930162520101) (lf 3162443))) (node (node (node (lf 13355786375) (lf 3441023) (lf 13355786375) (lf 13355786375)) (lf 128104447385737) (lf 7449862223) (lf 69826438291535)) (node (node (lf 7674638256168252850312) (lf 109961766567966) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3691405331) (lf 9076798001593970114710) (lf 68727732019261)) (node (node (lf 963857191877664914) (lf 15772057652) (lf 963857191877664914) (lf 963857191877664914)) (lf 1135011022429913260) (lf 1826911) (lf 3227925)) (node (node (lf 2214846493) (lf 125359358771296) (lf 2214846493) (lf 2214846493)) (lf 98530627489893313900199942) (lf 13208364209916567371814) (lf 3473751))) (node (node (node (lf 84122371432583) (lf 125353990062096) (lf 84122371432583) (lf 84122371432583)) (lf 3288703013) (lf 53331750395977) (lf 1657385143260479568)) (node (node (lf 1220629) (lf 1335363) (lf 1220629) (lf 1220629)) (lf 103366241058964) (lf 16711753881) (lf 69827243663455)) (node (node (lf 50029859676187) (lf 17046683702) (lf 50029859676187) (lf 50029859676187)) (lf 140200551768223) (lf 140202833862871) (lf 3326245)) (node (node (lf 87046200935750735069642768) (lf 138553901154406) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 40136939708425) (lf 57731273498697) (lf 3539297)))) (node (node (node (node (lf 1409359877) (lf 3375473) (lf 1409359877) (lf 1409359877)) (lf 55528357404677) (lf 1794243) (lf 909419)) (node (node (lf 95118293082253) (lf 15771828248) (lf 95118293082253) (lf 95118293082253)) (lf 4228259887) (lf 14295916691) (lf 1859763)) (node (node (lf 117108525703317) (lf 16912769148) (lf 117108525703317) (lf 117108525703317)) (lf 12819341499) (lf 68725718605909) (lf 141304291885280)) (node (node (lf 51131384569869) (lf 17047249022) (lf 51131384569869) (lf 51131384569869)) (lf 1859779) (lf 17248821471) (lf 3522881))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (lf 56628540203047) (lf 13758931085) (lf 139104127590605)) (node (node (lf 927837191354310790) (lf 125354795368476) (lf 927837191354310790) (lf 927837191354310790)) (lf 1450033) (lf 1761367) (lf 8389615707)) (node (node (lf 47830836371463) (lf 16912810108) (lf 47830836371463) (lf 47830836371463)) (lf 4094009373) (lf 121510733455517) (lf 3547567)) (node (node (lf 86441664369572614550798350) (lf 15772319828) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 125908377182341) (lf 13134568226422340206628) (lf 3293515))) (node (node (node (lf 11208417415) (lf 85771570872336) (lf 11208417415) (lf 11208417415)) (lf 1044931881915957384) (lf 14966989007) (lf 140203773452463)) (node (node (lf 1812111379) (lf 125354929586206) (lf 1812111379) (lf 1812111379)) (lf 837768498751226002) (lf 15101255833) (lf 1711436586065559612)) (node (node (lf 1253401) (lf 548918) (lf 1253401) (lf 1253401)) (lf 4228341791) (lf 69825498701911) (lf 3326231)) (node (node (lf 2214846481) (lf 136354475212896) (lf 2214846481) (lf 2214846481)) (lf 127008023060679) (lf 131407143526599) (lf 3440987))) (node (node (node (lf 110512261111943) (lf 85772107743256) (lf 110512261111943) (lf 110512261111943)) (lf 7315234853) (lf 53331750363153) (lf 1657384043480219696)) (node (node (lf 46732801122323) (lf 14227767331) (lf 46732801122323) (lf 46732801122323)) (lf 34638307680279) (lf 8255152219) (lf 1720444884831944766)) (node (node (lf 10404369013426501148690) (lf 14228676692) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4228358193) (lf 140202699612375) (lf 3326247)) (node (node (lf 88521357598865) (lf 16912449643) (lf 88521357598865) (lf 88521357598865)) (lf 12101532530700077023240) (lf 8121032805) (lf 3342691))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x249a205c40b0919 0xf342624a0d861a 0xf4c2ae84c4941f 0x284e2fc896c9423) (w 0x285609e8143000d 0x49c119834f05ed 0x49c11682f68467 0x286635e86fe942f)) (q (w 0x124c2634a1b86e6 0x1b6c34184ae943b 0x1cec42487cb143f 0x170c40288070e72) (w 0x288631783a70c02 0x1032511c6830dfd 0x211c4014a258c1e 0x1f42514c821144f))) (q (q (w 0x28b63d68a2b90a6 0x2112517c8530f19 0x28ce3f68a31908e 0x28de2c98a358db6) (w 0x179a51cc2bb0179 0x1bf251dc6950d3e 0x1a2c2634a3d8c9a 0x290636386ea947f)) (q (w 0x6a521c4930961 0x2142522c1130242 0x29264218a4790a6 0x292e0a4814d0035) (w 0x5042644a4d8136 0x28c44104a4f8926 0x294e33b86db14a3 0x97252ac7171481)))) (q (q (q (w 0x16ac2ea4a57845e 0x296e27b89a094b3 0x13b44e04a5d89de 0x224a52eca5d135e) (w 0x2974450889109d6 0x13dc27a89a494bf 0x298e27989ae94c3 0x225a532ca6113be)) (q (w 0x2284533c89109e2 0x214c4194a6994ca 0x214c3e24a6b90a2 0x20ac3464a6d8fa2) (w 0x211c3cc482b8e82 0x29c636386ee94df 0x2144539c8530fd5 0x12ca53bc59714eb))) (q (q (w 0x1fcc2cb4a7994da 0x1f5a53dc79d0e7a 0x1ef253ec813104e 0x29fe20787611036) (w 0x1f1a540c6870b81 0x2a163f68a83908e 0x1662543ca730fa1 0x1f1c39b8a898fda)) (q (w 0x1d043e884c49517 0x2a3e54384c4951b 0x1e74548c7f50fe5 0x29ee53d838c9527) (w 0x5fe282831d02fd 0x1f2218ec6bd0df5 0x12d43b385059072 0x1a0c37d44b58346))))) (q (q (q (q (w 0x173254ac4c50ecf 0x29dc37f4a97845e 0x2a6e36386ec9533 0x1af454ec3670dfd) (w 0x2a861258064953f 0x512551c71914e1 0x7e40e44aa58eb6 0x2aa61138272954f)) (q (w 0x2aae45781251171 0x51a556c69505e1 0x7e40b841478eb6 0x252427b89588eb7) (w 0x2ac60fc81ca955f 0x207a559c4450de1 0x2ade4068ab590a6 0x2ae64a1812512c9))) (q (q (w 0x2aee4ac81251381 0x98255eca290cfd 0x1fa43df4abf845e 0x2b06133840f0f06) (w 0x464561c2db05e1 0x2b1e08c801a958b 0x2a5622a84591529 0x1e1613387350f09)) (q (w 0x9ca564c3530ddd 0x20c43ae4acb8d96 0x47408f894a8ebb 0x19343804aab9556) (w 0x1d7e39a875e959b 0x6a3c3c8470f0d 0x27424cbc91b132e 0x268a567c4e309ee)))) (q (q (q (w 0x2b4656789af09ca 0x2b4e40388270f95 0xbc256ac5c10966 0x18bc44c4ad786a6) (w 0x2b6e54584b695b3 0x1ae256ec7f50f99 0x14944514adf8e2e 0x8140fc88dc95c3)) (q (w 0x84c10a825c95c7 0x2b9e41c883695cb 0x2032574ca831069 0x2bae400880d90a6) (w 0x108a576c6c30dfd 0x1e0c1334aef8a82 0x2ad655a88508f07 0x92c12f4af18dfa))) (q (q (w 0x2b2257ac60f15e7 0x61c28a4af78a8e 0x2ba43594187894a 0x232c46a801a894b) (w 0x235629681a29197 0x25fc4808a4b11b1 0x2bee41c884895f3 0x1b82563c12b158d)) (q (w 0x292436e4afd8c5e 0x46c088801a95ff 0x18bc2e588989603 0x29bc4224b038c5a) (w 0x2c1621e864894df 0x724232850f0b11 0x78c440458983a2 0x2c2641c87d4960f)))))) (q (q (q (q (q (w 0x2c362628b0b90ae 0x1fbc587c8390f61 0x165c589c3ff1623 0x2c5e363870a962b) (w 0x1cb258cc249110d 0x1c3c08b1b9062 0x2c7e2e48ad8963b 0x17242e682910c91)) (q (w 0xa2c14882609643 0x12ec17b4b238c92 0x8bc2e585cd0dce 0x2c9e1a88272964b) (w 0x8b417982f705b2 0x12f2594c4bb0786 0xbcc17b86a10dd2 0x1b2c24f86a28dd3))) (q (q (w 0x8b4139801b05b2 0x2b1c3744b2b844e 0x22245928b291656 0xe6c124888b060a) (w 0x17842ee8063042a 0xd2c5934b25913e 0x1c7c5928886964f 0xfb435c84110b16)) (q (w 0x1a9c03184eb0736 0x2c9626c86f50bba 0x1c58dcb1b0f75 0x18b436e4b29881e) (w 0x28d651a85909657 0x2cb634186350a52 0x22344418a151115 0x1cdc42286de965f)))) (q (q (q (w 0x1fb429683431663 0x7540c0859710fe 0x2cce34181d103a6 0xb6c59ac3051111) (w 0x2ccc3828b378d46 0x6c44581411102 0x1cbc3968b2f003a 0x1304596840f0f76)) (q (w 0x2294446889d0262 0x222a260c4990922 0x28cc36f4b2d966e 0xd0c59bc5991667) (w 0x7540c0887f0a5a 0x2ce634181d103a6 0xc0c2cb8a730f19 0x29ce0f183650ac2))) (q (q (w 0x2cb43828b391102 0x1a2c248823d1116 0x69c1788b34965b 0x7440e9818f034a) (w 0x1c144458a731102 0x1b720d2c69b0d9e 0x1e3419787411086 0xc0c5638b0305ee)) (q (w 0x93444582df045a 0x1a8c1ad82b1064a 0x2cb400d81a50e2a 0x1a0c248823d042a) (w 0x2aa417941a58d16 0x221c4448249034f 0x3b435186cf060a 0x227c10a815901ce))))) (q (q (q (q (w 0x124426081a51116 0x177403182150736 0x229444a85e10bc6 0x2cd20d2c47d1146) (w 0xbdc59a4325845e 0xc942e58649052a 0x12ec4458887113e 0x227c2f085dd1642)) (q (w 0x130641887ba864b 0x15645978b1b081d 0x223444e84c50992 0x1a041c286dc8e0b) (w 0x211441185bd0cfe 0x1ec439b87391006 0x180431783f90f5e 0x2c6e34085be9553))) (q (q (w 0xe1413086dd0436 0xffc33f8067057e 0x1eb4400881f1086 0xeac38287d10e82) (w 0x11f44438aa9074a 0xc9444c86010c5e 0x229438b88a3034a 0x11a423286b9164a)) (q (w 0xfb4208841b0892 0x13ac44884d9112a 0x18c35383c70736 0x157c26241a58bba) (w 0x1c160fa8598864b 0x2aa63e388470f5d 0x6942c584bf09f5 0x2a142574b2587e2)))) (q (q (q (w 0x226428b83a70b32 0xa1c14585cb0de2 0xb3c16681f504a2 0xb3e154847d10ba) (w 0x222c13982d91669 0x1a8c44f82150592 0x178425086a70d92 0xbc17b4b2d8552)) (q (w 0x9cc114835104c2 0x222416d82d90036 0xb3a114c89f060a 0x9244458229165a) (w 0x128436486a3110e 0x854353839b0846 0x227c2f085dd00c6 0x22541f181a51126))) (q (q (w 0xb6413942cf964a 0x226431f85c88943 0x172a596c3a1074e 0x1b2c3514b2f8c7e) (w 0x6c13982dd1673 0x17242e583bd0456 0xcbc1784b3b8c7e 0xc14114838d1112)) (q (w 0x2a7437e858f0cd6 0x9442e085c30d02 0x8a61b382150436 0xc14444835305ed) (w 0x3dc293887f0452 0x200c3cd84b3095e 0x1cdc39c88510f8e 0x1eb43d787b10e82))))))) (q (q (q (q (q (q (w 0x2cec44c860107f2 0xf1c1cd82491116 0x227c03182150d4e 0x2cb423e8717114a) (w 0x17742f081a51126 0x225416784cf110e 0xd9c4454229964a 0xd341aa827284a3)) (q (w 0xd362a78aee859f 0x6c322803d088d 0x60c074842304e6 0xb3c0dc81b7030a) (w 0x1b240c34447869a 0x28404d84230036 0xa620c3c34d088e 0x3a4139801b0076))) (q (q (w 0x1bc40dc81b70d96 0x123421b84390196 0x2f405f82cf030e 0x32e1a682150566) (w 0xec14c82c9110d 0x1b2c07482730036 0x10e437881b9036e 0xfc4247848d086e)) (q (w 0x227c167839b069a 0xa6653a86fe836f 0x78c1a6c5651531 0x227c12881871102) (w 0xd361b5834c891f 0x1cac1b381470605 0x1a400387291116 0x1e343a780c700da)))) (q (q (q (w 0x1fac3f887410e76 0x31e4468883047a 0x7440e5832706f5 0x222c1818131028f) (w 0x1b4034800686f7 0xdec51787ac8b1f 0x222c2c7836707f6 0x103c3dd872f0e5a)) (q (w 0x165c29184ab0ac6 0x111c04980c70b32 0xb140fa834d1102 0xf1c0db848f10ba) (w 0x2274441823d042a 0x1a0c23e88a5111a 0x32c24b84950d16 0x227c1f8889507c6))) (q (q (w 0x2c641cd858b00c6 0x31e39a87328127 0x103c1fd87c10b1e 0x165c29184ab0ac6) (w 0x12543d687eb0b32 0xb6c07a40cb892e 0x285c00d8181022e 0x22240988353110e)) (q (w 0xe6c44583050606 0x944031823d042a 0x217406587410f1a 0x7541a6888103f6) (w 0x227444183c70126 0x1c5c4528b25111a 0x1a2c341849108fa 0x24e0d288930452))))) (q (q (q (q (w 0xe841d38a971131 0x8bc19782f68197 0x19b407b8899071a 0x32c1fc8adb0c02) (w 0xd9c18286fd1112 0x1ec43ce88871116 0x1d0439c873d10a2 0x16643f587ef0fe6)) (q (w 0x24c43f852703da 0x229423e82290d06 0x17842ee83c70e2e 0x2c12049c1a51126) (w 0x172c13085cd0516 0x1b3c38f40cb845e 0x6c26782dd0d46 0x9cc2e68231036f))) (q (q (w 0xe6c5918643087a 0x8a603182150b16 0x8ac11881b704e5 0xe6c11485cb036f) (w 0x227c03182150b16 0x8a430088988453 0x1a0c58186da869b 0x1cdc3e38845095e)) (q (w 0x19c12983fb0f5e 0x228c29283c7069a 0x6dc2e6434d9126 0x6de1d083a71132) (w 0x8542c5839b069a 0xd36449889f00c6 0x8542c5839b036d 0x22620dbc89f00c6)))) (q (q (q (w 0x2c0c31782530452 0x211425786830db6 0xfe43d787370f8e 0x228c29283c7036e) (w 0x1a1c2de41b79126 0x1f1c40184af0453 0xdee3d782538e6e 0x92423e834d036d)) (q (w 0x22542f085dd0d4e 0x45c00d41b7834a 0x12bc1d085c8869b 0x24c0db888687c7) (w 0x28ac4214093964a 0x1b6c33486fa836f 0x1fac42188570b22 0x1f443ea87410e72))) (q (q (w 0x123e3168b1e888f 0x1e44255c7f50fb1 0x123c1c386e08b1f 0x210c25785930742) (w 0x149424987c50fd6 0xf1c2498643951a 0xeb459088988c8b 0x1cbc3dd840f084a)) (q (w 0x222c2648a150e5a 0x12bc25883a10052 0x1d0439c87d10f92 0x17741e388431092) (w 0x2274441889f0bc2 0x228c2928493111a 0x15642ae81a51126 0x1b2644883df112a)))))) (q (q (q (q (q (w 0x89c119834d05ed 0xac41ba824d04e6 0xd0c38a888910fe 0x1b8435d832f067a) (w 0xd3644f82150db6 0x1b241a68403091d 0x149432285611102 0x162c1cd88a30e3e)) (q (w 0x178c2f085dd00c6 0x22441ef88950d4e 0xd360d288930126 0x16240e780eb02b1) (w 0x22040c382b30562 0x7b40f1885d10fe 0x164c237848303aa 0x8542c5839b0b22))) (q (q (w 0x22942af889f00c6 0x45c5614187912a 0x123e50b801b0807 0xc14443888906a6) (w 0x21fc322c88b0736 0x1fac0c385270d93 0x157c26287d10e82 0x8541a68717114a)) (q (w 0x225424983dd00c6 0x224c049889107be 0x1312049c3c7034a 0x149435e8493088e) (w 0xd3635e86da830f 0xe6c1f884d107d9 0xf76049846500c6 0x1fac2c981ed0d91)))) (q (q (q (w 0x85426287d10e82 0x124c049855700c6 0xf7444883df112a 0x111e1e381a51126) (w 0x177422386431145 0x124c04985570bc2 0xf7444883df112a 0x24e1e381a51126)) (q (w 0x149443f86451145 0x18c10a80930a4e 0x12c2049c1a51126 0x1ae20d2c5270216) (w 0x111e2ee83dd8d4e 0x1af436f40938126 0x190e519859889a3 0x164a322c3051115))) (q (q (w 0xc1c4b346c9951e 0x1cce317896a8e57 0x166239ac4930989 0xcf44a8473b88fa) (w 0x1b7c316862f0b92 0x2ccc2c9474f8db6 0x200e54385928f1b 0x1ed250ac6cf04e5)) (q (w 0x120c2cb47b58fea 0x28ce1d384ae945f 0x2a3e3f6846f0b31 0x12dc54bc5051091) (w 0x173431683a10db6 0x1a0c2584a998b96 0x21243e68aef8dbe 0x1e243c587390e7a))))) (q (q (q (q (w 0x1cbc39680068e7b 0x1ce43e484b08e5b 0x1e2631789a68e5f 0x2c0e4a483a712a1) (w 0x2c164b583a712c5 0x12da58cc42f0db5 0x11fc4344b1f81ee 0x1cfe39f8792964b)) (q (w 0xc443c9c30b1285 0x166458883fa965b 0x2cee16d801a9667 0x9ca59ec2f1142e) (w 0xea44d34b3f8492 0x2c741334b41875e 0x2d0e3d783f8963b 0x1734019843d0781))) (q (q (w 0x2d1611780cb0b96 0x1b445a3c26f0499 0x128c16d84150d46 0x172c01f801b0782) (w 0x18c10a839b0b92 0x9341348648882b 0x2c442cc46d1887a 0x11f40388b329693)) (q (w 0x34c0f9892d10ce 0x1b3c13982b30552 0x10d421f86a3082a 0x24425182db082e) (w 0x8bc11a801b0782 0x17242e583a1007e 0x18c10a83c70736 0x166423e892c8123)))) (q (q (q (w 0x211439b87ed03e6 0xb6c35186bb0db6 0xe6c11b801b0946 0x10563168063042a) (w 0x2d1420a86d10b99 0x8541cd80910c4a 0x1a9c59686d300c6 0x12a404985e10bba)) (q (w 0xfe2048c52507be 0xc44049441588fa 0x99e3c082668da3 0x11f456d830b1609) (w 0x12c23c0c1f30a4a 0x2d2e36d8b33952e 0x210c25886830db5 0x1a2c5a54b4d8f8a))) (q (q (w 0xc2c4b14b4f8d0a 0x1e061ef878116a3 0x16f25a9c30b12ed 0x1eec2074b558d02) (w 0x2443c080928f77 0xd3c1a482728f03 0x2cea59ecb3d16af 0x2cee17b82f1045a)) (q (w 0x25c2537ca6f0dc1 0xc2c4584b598616 0x2d765ac8b5716b7 0x18ac34d8323034d) (w 0x9245ae8b3a834f 0xc8e03182150736 0x1b7a5aec2150499 0x21142578b5f8d06)))))))) (q (q (q (q (q (q (q (w 0x209239bc7370f8e 0x2d863f88825904e 0xfe25b1c5990cfe 0x18045b2c5991622) (w 0x2da623e83a716cf 0x149449681f3126a 0x3dc1ef83c70646 0x11f45b343238202)) (q (w 0x25244a88b0303e6 0x24436887810646 0xf7c04983c70a4a 0xe9c30083f88123) (w 0x27b438b89ee8647 0x16040c285148da3 0xb2413947818d9a 0x2dae185897496cf))) (q (q (w 0x1eba5b6c47d15b5 0xa341784b6f944e 0x2dce185892696e3 0x2ce41394b758126) (w 0x1a8a59cc22705b6 0x2cb416d8b390c56 0x854353839b0036 0x2ce612485e100c6)) (q (w 0x2dd459c822d1659 0x24a59cc093099e 0x1b8c3514b77965a 0x149c5b446e385de) (w 0x2de64b188b112d6 0x2cec5bc803d0b99 0x25c413983510466 0x85418583c70736)))) (q (q (q (w 0xb6400d81f300c6 0x8541cd86e305b6 0x209c3d946e380c6 0x74c06481cc8f67) (w 0x2de607882de8193 0x178426786e31659 0x1a9c2ee824907be 0x11f4241886e87bf)) (q (w 0x24c59c83de899f 0x2dd42ee86a70d72 0x1b8e32085ca87bf 0x1a59cc6850dfd) (w 0x2daa392c7270e4a 0x246049809107be 0x164a1efc0ef0d45 0x2dac04947278a4e))) (q (q (w 0x2df62af818696f7 0x1d3a50ac62b1429 0x1494364474f8742 0x1d3c2574b7f8926) (w 0x9323a7c7c7108a 0x12ba59ec215167a 0x1a0c1f14b818742 0x1b8436f89c90c5a)) (q (w 0xf8e42287c715fa 0x2445c1c30b12cd 0x2cf44584b858126 0x2e1e4b880f70202) (w 0xcbc1a1848f1161 0x1f2439c88490dc2 0x32c3998b870962 0x13ec202830b12e2))))) (q (q (q (q (w 0x8541cd8249165a 0x12a42f085dd00c6 0x132239ccb730926 0x12c43e287410fa2) (w 0x149439c8b848f93 0x244049858b16f6 0x22c4167848e8e73 0x1d043f585930a4e)) (q (w 0x124c2af83250fa2 0x7cc185896712e2 0x2dcc12483c70736 0x1ae438b8b53165a) (w 0x177403182150d4e 0x157c40183248e83 0x2e16363870c96f7 0x22c25c3c4930649))) (q (q (w 0x4d44684b898a4e 0x2443a087389717 0xc2c04940918126 0x2cea39cc09112ca) (w 0x1d0610a8249164e 0x2ddc5638b7316b2 0x18c10a839b0e72 0xcc00d47398126)) (q (w 0x98435082db097a 0x2cec113828705e6 0x127c00d4b77958e 0x2b1c17986a3045a) (w 0x2cf42aa8b770942 0xfb4208841b083a 0x2cec0d384d909d6 0x17842ee86a70492)))) (q (q (q (w 0xe6c10a8063158e 0x128639c858b16ea 0x1c7a39cc3bf0b99 0xbc4563c69b0e2a) (w 0xc2c4b24b3d8d72 0x24c04884a116eb 0x9245ab848e8123 0x924497448f842a)) (q (w 0x2dde04f80d48943 0x132c5c6ca870b2d 0x24c42af8940971f 0x2e4e0c080f49723) (w 0x9cc5cac3750e29 0x1e4c0494b97942a 0x157c4bb40918122 0x24c18880909733))) (q (q (w 0x24e54985988123 0x24940988249028d 0x1a1411e89430606 0x78c1c088cf0dfe) (w 0x215c3c8859703aa 0x214c41c87f50fd6 0x2e1c3e887d50fb2 0x1c5c4ae847d0abe)) (q (w 0x2abc4a5895b129a 0x13bc35c83c70d62 0x13941f6846908ca 0x177435384f70736) (w 0x2332549c0630122 0x162c0ea81e30b12 0x2e7623e8b8e9737 0x249c5cfc141125a)))))) (q (q (q (q (q (w 0x162c1e38589119a 0x2e325d0cb9b0abe 0x25944b18b8708fa 0x149c4564b8d8abe) (w 0x233424981f916f6 0x2e845c68b9f125e 0x2e6e2af83c71736 0x7d41c0830310d5)) (q (w 0xb440dc85170b26 0xd4c17b82f1006e 0x73c5258149031e 0x2e860988215047a) (w 0x23340f18b9f1719 0x1fd43f587911742 0x35c3e887d910a6 0x4c40b4816b0996))) (q (q (w 0x106c1e3855f1736 0x9bc234845d08ca 0xfb45ae82b10552 0x18c1cd8215148a) (w 0x139438b84ef1282 0x1ae43a0893109ee 0x13dc27283ed083a 0x2a4c52285dd0d4e)) (q (w 0xe6c0488063042a 0x149c0f68b6882d3 0x123c5a288c713da 0x10742f083c7127e) (w 0x2a4c031839b07da 0x13bc4e184f71362 0x2442ee84e502d2 0x1fd440485c282d3)))) (q (q (q (w 0x1e4604080d08e83 0x249a549c4e50121 0x29340684b9b860a 0x22c443581470112) (w 0x78c0f681f511a2 0xc144b38b8d03aa 0x117423283c7042a 0x18c1cd83ed08d2)) (q (w 0x24412484ef0dea 0x5a45cd8a9302d2 0x25dc1828168949b 0x1a9c52686b90e2e) (w 0x293604884f70bba 0x5a45c6c30512e9 0x2a2c0d24169949a 0xffa526c4930a4e))) (q (q (w 0x18bc36d4b9f80ce 0x2e8e18289669743 0x2442af8ba589ca 0x2ea627b83ec974f) (w 0xf1c5d381871749 0x25920c3c1690122 0x2442778ba5860a 0x1a8a0c3c187174f)) (q (w 0x2425d5c32b0652 0x2a1c2c84bad89ee 0x2ec61828976975f 0x4c45d9c06702e1) (w 0x15840f186c8976b 0x61e0c38bb0976f 0x14941e38493176d 0x2b425d1cba302d2))))) (q (q (q (q (w 0x1494358859908fa 0x2ee63588ad09763 0xf043c8c09b0f21 0x117423489c91642) (w 0x11f41f683230822 0x22ec4398bb907e2 0x2ec40ea81ed03ea 0xf8c42387af0fda)) (q (w 0xe6c1e389cf067a 0x149425486d300c6 0x2ec6190835687c7 0x3540dc81b3050e) (w 0x5c416e83de9773 0xaa40668273142a 0x8545a340cd842a 0x6d40c088cc85bb))) (q (q (w 0x35c04482dd06ae 0x6c5dc809f019a 0x1b4c10a8b010f22 0x22445640cd85c2) (w 0xaa41448b9685bb 0x229c16e80d701a2 0x75410a80cd05bb 0x1b3c5ca435783da)) (q (w 0x2d1e042801a87bf 0x21aa5cac1710302 0x15441ab8b97860a 0x106c232845d08d2) (w 0xfc41f6841d0822 0x1b4c2c580630736 0x2f21abc1f50952 0x13dc43740bd8566)))) (q (q (q (w 0x72a159c1f50122 0x1e4400d8a4b0302 0x1e46232845d08d2 0x2eb41f688d7116e) (w 0xe6c10a83570566 0x61c5d185e300c6 0x5a435385e10122 0x1e42159c1ed03aa)) (q (w 0x11f452643578736 0x7fc10188d7114e 0xc1423e89628f23 0xe6c0664a4b949a) (w 0x11a422e841d00c6 0x15443c88a4b05ba 0x106c232845d08d2 0x2eb41f6841d0822))) (q (q (w 0x178c031839b042a 0xf8c25486d30b16 0x178404881871746 0xacc0b486a70bba) (w 0xb76162838c819b 0x2e5a22ec30512c5 0x14943f985990906 0xc14162886a8aa3)) (q (w 0x155c38a835b071a 0x213436f86bb0d92 0x3342a887f50f3a 0x178c1e3833d0566) (w 0x61c1f184930a4a 0x17742f0809102d2 0x163c26440cd8d4e 0x2c045ca41878606))))))) (q (q (q (q (q (q (w 0x214c3e887348567 0x2ea21f1c5910fd6 0x1546031839b08d2 0x235a066c0cd174d) (w 0x1394066458f88fa 0x1aec3a740cd8122 0x1fb42ab88470e2a 0x120c0fa859916fe)) (q (w 0x24923a7c4930a4a 0xfb23c8c0cd0492 0x21a41abc4f706ae 0x7b40fa88cf115e) (w 0xe6c10a81d503c6 0x8541ab4a4b80c6 0x63a1abc0630736 0xf7c0e881cf0292))) (q (q (w 0x2ea420d846508d2 0x7fc031839b06ae 0xd5c3a7886886af 0x15844678b7d12ba) (w 0x13bc4a58a4b16fe 0xaca1abc94d078e 0x4c44578ab103f2 0x1f441c684c90686)) (q (w 0x1fac3fa88530f3a 0xb1424185990fe6 0x98414780ce8567 0x21a40ff82c90112) (w 0x9cc12685510566 0x233c1ab83df06b6 0x292c5bf85570ac2 0x8545be895d0f22)))) (q (q (q (w 0x1784031839b078e 0x5a429289570bc6 0x244277894b0926 0x2a4c4a686a70bba) (w 0xb6c5a340cd819a 0x26e2147c2f304c2 0x1fd45a2884d15fa 0x11f42cc87f3049a)) (q (w 0x7b4296832f0bc2 0x26842508b571172 0xfb420e81690da6 0x18c549839b09ee) (w 0x2442778215019a 0xac459e42b38bba 0xd5e10a8b3b049a 0x2722250c6d3158d))) (q (q (w 0x16622a8cad11442 0x5c40ea81f90b1e 0x1cd426485610262 0x1f4c3f685510926) (w 0x1aec36f8845108e 0x129c3518031046e 0x13dc27786b10036 0x2914179821b0a4a)) (q (w 0xf0459082388aa3 0x128417985510016 0x9bc158824906b2 0x13bc2f083c704d2) (w 0xd5c159832f0836 0xfb420e841108ca 0x8545228a9309ee 0x162c36980cd0122))))) (q (q (q (q (w 0xe6c03185dd0bc6 0xa3a11cc1690d4e 0xc7c139828d050e 0x9340d3871f0e2a) (w 0x107423283570472 0x33452284f707da 0xe6c35382151526 0x162c2f185dd00c6)) (q (w 0x111c0b486d30122 0x33618389688123 0x2d4c0b4c4f51149 0x12ba0d3c09113c6) (w 0xe9c11cc6e1152e 0x275c146c62f049b 0x271c5a285330926 0x13dc53288bd065e))) (q (q (w 0x123c4db8b3b09ca 0x225c4a784ef148a 0x8544b4830b060a 0x1774031839b0d62) (w 0x1c5c4f089dd0bc2 0x111c0d3871b0122 0x69c38d80911266 0x214c40041a7888e)) (q (w 0x15bc1b586fe851f 0xd5e39986dc8567 0x1752223caf10cf1 0x1286264848f8d0e) (w 0xbba2a8c1011161 0xa2c376869b050a 0x2ee05d81ce8b1f 0x12c22eec64d0df5)))) (q (q (q (w 0x5dc56045e18a66 0xa3c428417782ea 0x1d3e55a867c8bc7 0x17aa3c8c83910ad) (w 0x1fce35386070b5e 0x9ca422c09f0371 0x2aa420048518cbe 0x292e57d8804948b)) (q (w 0x12ca549c5c30dba 0x12c2563c3a71502 0x173a578ca1d14da 0x2ccc36f4afd8742) (w 0x1af4599c5331603 0x2cf653e84c89677 0x40459d4b458bb6 0x2dfe423880e968f))) (q (q (w 0x199a5cac21b05ed 0x2dbc1fe4b9788ce 0x195c32c8ac09747 0x2e9e34385d88cb3) (w 0x208a5d4ca2d07f9 0xf343e44bad9072 0x15bc50d47c98926 0x2ee657585be9437)) (q (w 0x1a243fa88150bb1 0x1a042ea47d98fb2 0x13243ec81869777 0x1f6641c8804830f) (w 0x1bb2402cad30b79 0x1e444084bbd8c5a 0x204e41388128f23 0x12ca3e3cb7f0f8d)))))) (q (q (q (q (q (w 0x2dfe1f884931606 0x12ba5dfc62f0db9 0x18bc5494bc194da 0x1d043e64a93874e) (w 0x1f3641388068e83 0x1ec2403c11d05ed 0x1a6c17847b1975a 0x145c07b86ef104f)) (q (w 0x170a5d6c4af0966 0xbc410d869b177a 0x2bec41b4bbd85ee 0x20de35e86b30dbe) (w 0x20ca57dcba70991 0x29ac3594ba79456 0x1acc5d384c694d7 0x60c1964bc38926))) (q (q (w 0x2f165858a1c865b 0x17025e3ca6b1431 0xc417b4bc98742 0x192c2f2402f805e) (w 0x2f3607b8b949797 0x2ba63598ae90961 0x1f425e7c64d1375 0x13242e0828f851e)) (q (w 0x2f462d583cd074e 0x5042b78bc51435 0x4742f088c49437 0x15c2f54bc581ee) (w 0x17bc34b870c97a7 0x1a7c1774bd58d56 0x10025ecc5cb17af 0x1a7c1794bdb8902)))) (q (q (q (w 0x31e063800697bb 0x7425efc3cd0bb5 0x14cc36f4be18166 0x2f96137835897c7) (w 0x6f25f3c23705e5 0x1db425984af032e 0x1f5442988390f8a 0x124c1d384c70fa2)) (q (w 0x19f43d883fe8edb 0x175a3e8c4810c9a 0x12942f047d58b56 0x2dc41794be98926) (w 0x2fae41a86b296e3 0x2e005800902b9 0x1c520aec32f1729 0x1e843cf4b958c96))) (q (q (w 0x2fb6240867e8f3f 0x2fbe1e685ab0bb1 0xb2a5f8cb0b098d 0xf345a242cb850a) (w 0x124c5a34bf38c9a 0x56c0088156968f 0x44004812c82af 0x204641c881082b7)) (q (w 0x2bc241cc3c71795 0x29bc1c64af18926 0x1af45494a6f8c5e 0x1dbe3d0876e9797) (w 0x12ba57fcaff1431 0x1af415947418e82 0x25d41a188b097eb 0x26c41a188b697ef))))) (q (q (q (q (w 0x103c26087a497f3 0xdd438744c18762 0x1c4a5fdca1504e6 0x27b2388c7110d1e) (w 0x28e2389c9b1074e 0x16c05e4a3988da 0xb7e10b82de817b 0xfaa332c6270cc9)) (q (w 0xe6c1f743eb8736 0x16c61cf85b087df 0x129a1f6c39b07d9 0xe641e244a7873a) (w 0xf061cc83c0878b 0x93a1e1c3990785 0x189c333424f842a 0x191e31286468ccf))) (q (q (w 0x8ea324c6250c91 0xca45bc423b8426 0x2e5e3138b9696f3 0x90a31ec61d0c79) (w 0x83c1224243841e 0xece1c883b2848b 0xf5a1d8c3910761 0xe4c1ed43d78726)) (q (w 0xf661c983d887b7 0x196a111c20d0445 0x18842d6465b8c3e 0x89610682248b5b) (w 0x2fba57ac07f15e9 0xd442c74bef8bee 0x2c8e3128b228b1f 0x2a525e5c6011795)))) (q (q (q (w 0x18045494a958ad6 0x2fce2fd8bf29527 0x1f4232cc61f0cb1 0x1cc400347d18bf6) (w 0x1e39480068e63 0x103a072c75301c9 0x1ee420747298f6e 0x1ede3de840e8ea7)) (q (w 0x103a3dcc7bf081d 0x1f0c22d440f8f82 0x1ef63ee850688b7 0x141a3dfc7e10a0d) (w 0x1fec2d645078fbe 0x1f0e3ff85ac8f83 0x16b23eec7f90b59 0x20b434645ad8ffa))) (q (q (w 0x1a36417868c8fbf 0x116a3b5c8530ed5 0x211c3de445b90a6 0x1f7e42387de8f7b) (w 0x1da23dfc7f50f7d 0x1e843a847698f42 0x3963d080e48ea3 0x1a394c83f0e51)) (q (w 0x21043a940079082 0x1e8642087dc8ea7 0x1d5a3a3c8310e8d 0x20c43b947579062) (w 0x1dee418877a8ee7 0x1ea23d2c8310f49 0x20c43e047a99062 0x1ede40d87b68f83))))))))) (q (q (q (q (q (q (q (q (w 0x1cc23b1c7e90ec5 0x1fa43dc47318fd2 0x1dde3ca87768f73 0x1dfa3b2c7950ec9) (w 0x1e543a4477f8f2a 0x1d663ca87588e93 0x1dc23a5c7950e95 0x106400d47718f2a)) (q (w 0xe761ce801a8833 0x6a1ccc3990035 0x264c00d479591ea 0xe3e1c7801a8fbb) (w 0x6a1cdc39b0035 0x104c00d439f873e 0x107e20f801a8827 0x6a3f0c92b0035))) (q (q (w 0x25ec00d47e99316 0x1fe64bf801a8feb 0x6a3fdc99b0035 0x260c00d47fd933e) (w 0x206e4b0801a8fff 0x6a416c98f0035 0x261c00d482f911e 0x20fe4a3801a9063)) (q (w 0x6a420c86d0035 0x64211401b916a 0x211e47c84228033 0x108a007c00f0845) (w 0x245c4234015802a 0x16c610c85b08847 0x1e52423c21716f1 0x24543ee420b8416)))) (q (q (q (w 0xe3e47b838e8f2b 0x1f0a10cc219073d 0x8442d6439f8422 0x1e8610887a08b5b) (w 0x1f823e0c2110f81 0x24343f447c391d6 0x1f8647e87f48fbb 0x1fea3f4c9010ff1)) (q (w 0x248c3fe47f5923e 0x1fee48287fe8ff3 0x20b23fec8f31035 0x221441747ff9222) (w 0x20b648488309037 0x2102417c8ef107d 0x22ac00d483190ca 0x32e30980ca8037))) (q (q (w 0x2f4241fc14114e5 0x18b42e748418bee 0x265a432c6e110a7 0x27f400780150032) (w 0x15cc2bc801490db 0x22ae14a86ee911f 0xd6417848b58c8e 0x23be34d86cf16e2)) (q (w 0x23d611782db05e5 0x23e6162862f17d9 0x23f618683131285 0x24064a483cd12a5) (w 0x2c5c38782b906f1 0xf3c39649118d8e 0x245626384cb0936 0x15a62b685690f71))))) (q (q (q (q (w 0x26ca48bc64d12a5 0x25da491c9ef074e 0xbca495c36b06ca 0x17fc4b54947845a) (w 0xcf41a188ae92c3 0x22d645a86ea915f 0x12d61d780950969 0x1bf24bdc7cd0b7d)) (q (w 0x1a5c35d85ef0c96 0x260e2c288e292ff 0x1b6a4c3c03b05dd 0x289c51885bf0d02) (w 0x125c24a8b289317 0x264e08084b6931f 0x2b6a4cdc47d0801 0x10024cfc5270202))) (q (q (w 0x86c2e04a739692 0x12bc07b868705ee 0xa443234b49896e 0x2a0c5138b4896f3) (w 0xbbc2208b7897a3 0x1a3c34a86ed0dde 0x1bbc1458aca96f3 0x1b1c3874acb8de6)) (q (w 0x2ff62ad8aec97db 0x2ffe23a847b081d 0xcb2600c69b0de1 0x155c385432d85b2) (w 0x54c07a4c038c96 0x45c0c082db0946 0x1ee440b863c81eb 0x128e53a859282a7)))) (q (q (q (w 0x18f628c855b17fa 0x146440bc55b0b25 0x301e3568bec980b 0x26742de862d1535) (w 0x30261c883971312 0x12c2605c4410c8d 0x1fac5418a471446 0x205a606c5930fda)) (q (w 0x10fc05548178a3a 0xdcc2b28700981f 0x304e22086ee9823 0x17523d8c7b10801) (w 0x305e2d58c158c9a 0x33a60cc62d0ced 0x166260dc0af013e 0xdbc37f4c1d88f6))) (q (q (w 0x307e31785bc86df 0xe441cb89891332 0x308e35e8bbe9843 0x309631785251315) (w 0x1b7a613c6230db5 0xce619c8c298d82 0x30ae14f82a10df9 0x30b61ca8391095d)) (q (w 0x2c9a617c6210b7d 0x30c610a8627056a 0x30a2613c61d184d 0x13c2ec4c33866a) (w 0x30de22b85d4986b 0x13461a4c3988a2 0x30ee2d585bc986b 0x30f6311861f0df5)))))) (q (q (q (q (q (w 0x30fe1b086c50dfd 0x2342620c4310b79 0x18b43754c438b0a 0x30be30e8c2e988b) (w 0x25da623cb550db9 0xfc1cc4c439886 0x6400a87dc9893 0x84c6244c4b801e)) (q (w 0x313610d85c29893 0x313e30e86210b79 0x1eea628c6c50df9 0x2c72629c3db0f52) (w 0x543fd4b1d8682 0x31564e78019001e 0x2c462cb8b110801 0x166262bc6970e29))) (q (q (w 0x12542574b139626 0x316e1d583fc98b3 0x1e0a62eca4b0b79 0x192c37d4c5f86e2) (w 0x128e2518a1898c3 0x1eea631c6970bcd 0x313a632c5630ab6 0x1c5c54d4c67944e)) (q (w 0x18b428b825298d3 0x31ae3638c690dde 0x1c52636c62f0cfd 0x14942c94c6f88ce) (w 0x31ce296859298e3 0x31d610b821305dd 0xf6a63bc69b05e5 0x14944ba43db8f4e)))) (q (q (q (w 0x2f44197873698f3 0x1494317825298f7 0x31fe51385bc98fb 0x12da640c6bf0db5) (w 0x18a42d84c83950a 0x321654284b08b63 0x261c1784c878b26 0x322615c8664930f)) (q (w 0x31a2645cc07162e 0x29d437d4c139826 0x2840dc4c8d8b26 0x324605980d4991f) (w 0x324e0948b5705e1 0x199a64aca751431 0x14945104c9788c2 0x30de1e58c369933))) (q (q (w 0x326e1d286390b79 0x1c5264ec7730445 0x260e1ad83651306 0x165a64fc43d0785) (w 0x1441eb4c399872 0x202456e84ae87af 0x18e41d68a1e9943 0x1752651ca311506)) (q (w 0x30e4652c44f0896 0x329e1e383f89873 0x25e2654c21b05e5 0x32ae1c9839107f2) (w 0x88a656c62d0dc1 0x2b9c359427f84fe 0x69c2f34ae78fde 0x69e35286f50bca))))) (q (q (q (q (w 0xfb2657c33d0db9 0x1356030846509aa 0x1642075c0eb0321 0x1584466419188fa) (w 0x2b5e08e8ad69963 0x7b43934cb38d2a 0x32d608e82f08e4f 0x32de32686bd14a5)) (q (w 0x32e642a8a31177d 0x18bc5df83850cf1 0x32f65cd89249977 0xd422181af0155) (w 0xd606880d70512 0x6be31786bd088d 0x24f2144c49315d1 0x17f43594443941a))) (q (q (w 0x17f62ab84c4888f 0x1c02574c8250ced 0x13d449e4cbf90b6 0x31ec5f54cc1941a) (w 0x1ec447c4beb874e 0xf343e847b18902 0x2f4e02a8bd28fa3 0x31ee3f58a2b098d)) (q (w 0xcf43178c5d0dc1 0x31ee63d859298bb 0x165a661c43d0c8d 0x32c44984cc595ce) (w 0x331e30286b29963 0x1814662c47d1989 0x332e03b87c29993 0x19fa666c5271819)))) (q (q (q (w 0x1d2c04c4ccf8906 0x1d2e2b08c7a8133 0x3346162848316c5 0x11f42b083cd171d) (w 0x193c1e585d499a7 0xdac2b28acc99ab 0x19f45b0859899af 0x336e241859899b3)) (q (w 0x32b266ec1411439 0x1a7c17b85cb065e 0x32b60908be7046e 0x52e0a4814b1961) (w 0x1662658c1131585 0x292c3704cdf95ce 0x283c60185d499c3 0x13545ea4ce3879a))) (q (q (w 0x2f561e385e489ab 0xec2672cbdd0b99 0x1b82673c7250f46 0x13dc22146438c86) (w 0x33ae0f58cda99d3 0x114c32a86c51581 0x291c26287010dfe 0x2f045074ced9456)) (q (w 0x3dc5d94bc1874e 0xe9c23e84b30802 0x4c449b8607126a 0x2c245878a1d141e) (w 0x1bfc42a88571506 0x1b1c35c89410be2 0x2ece249868f0d76 0x181c49a83a704a5))))))) (q (q (q (q (q (q (w 0x24dc35386b90be2 0x1fb43f58a2b141e 0x18b428b81910926 0x249a677c6ed0dde) (w 0x1b1c5d9894106ce 0x13bc498892f19de 0x24b4660893309ca 0x1d025d9c44319d2)) (q (w 0x18b428b8935074e 0x1bb437785f10b8a 0x1a5434d821b0d72 0xc1449282f105ee) (w 0x24c44978493124e 0x283449e84e509de 0x33a44968bb302da 0xe9c12988208b8b))) (q (q (w 0x190423e89350cee 0x145c2f8864b04e6 0x1c2c316837506ee 0x1c3c46686ef0d72) (w 0x158436386a518d2 0x13bc4988b91125e 0x155c475893b09ca 0x330449985c50886)) (q (w 0x29322e2cce9125a 0x204433474183da 0x28360ea81f502e2 0x2ece2f280910bcd) (w 0x4745068ccb02e1 0x7b40fa88ad10ce 0x20e449b4a0d83aa 0x291c50787350e02)))) (q (q (q (w 0x28342cb87eb1456 0xd9c249869f05b6 0x22b45068ccc9073 0xbc407b811d0226) (w 0x24b466089331072 0xc14492836719d2 0x19342f389369073 0xc0c380823d0c96)) (q (w 0xb4434f873f10b6 0x131c17887db0956 0x249441c813102ce 0x11f4249830506ce) (w 0x33044998ce9125a 0x19342558cbe9073 0x20e44934cbf941e 0x24c449789411722))) (q (q (w 0x13bc38b86b70d6a 0x24cc2e2844309ca 0x15842cb45c59982 0xbf449346b583c6) (w 0xf342fd84c90bb2 0x28cc49a85af126e 0x1fac5418a2b101a 0x149c0f685990fda)) (q (w 0x2e6c4928353115a 0x24b423e85c50b52 0x20e6660893319d2 0x2334665c3770e1d) (w 0x158436386a50e2e 0x333625f85571722 0x17ac4a083c7170d 0x181c5d9865f056a))))) (q (q (q (q (w 0x333450789370d4e 0x166459387eb1456 0x149c0d281ed124a 0x32f20d2c8eb1276) (w 0x694677c8ad06a6 0x12fc25484f90b8a 0x24cc674892d08fa 0x33ba0d2c8391982)) (q (w 0x24d451988398a4e 0x24b42e28a83034a 0x696660893319d2 0x1fb42e288390b21) (w 0x33a4496847d034a 0x22b20d2ccc11266 0x2c9c16789250e82 0x24ec23e81a5199a))) (q (q (w 0x1714496893311d6 0x330467484a909f2 0x13bc22141a5897e 0x6960d285c5925e) (w 0x6960d284930b89 0x69449884e50885 0x17162d785ca834b 0x2df241cc60317d5)) (q (w 0x1a9449b8941079a 0x1d642074beb8d4e 0x164408786bf08e2 0x12c436f83a30752) (w 0x28c439b87eb01b6 0xe1c0f68a0d1506 0x283c36487d31456 0x124c0af89391252)))) (q (q (q (w 0x24cc277892f0a4a 0xf340d2893f1982 0x13944988ce9125a 0x2d5a666c2e10886) (w 0x60417881cd06ee 0x22b40898cef85b6 0x24ec0ea81ed141a 0xc463b4a0d91d6)) (q (w 0x2dc15d87c30e2a 0x2c4a018c37703a2 0x219c49a847f0bee 0x1f0c1398077046a) (w 0xbc417b802f05b2 0x19c677803116ae 0x24ec08e81f902e2 0x50c396402f91d6))) (q (q (w 0xea426480fd0f76 0x1cdc51585e10746 0x124c3f687eb1506 0x22b41a1873b079a) (w 0x15644668a0d005e 0x33342ab85610aba 0x149449c892911d2 0xf345be894117d6)) (q (w 0x13944988ce9125a 0x69449f8cc11266 0xbe22184ef125e 0x61c3a4824100e5) (w 0x15640fa8381081e 0x16442cc83ff0aba 0xe8c1d4847d0bf6 0x2a0c3d987eb095e)))))) (q (q (q (q (q (w 0x13243e987d71456 0x24e4494802f0262 0xf34292849302be 0x13944988ce9125a) (w 0x69449f8cc11266 0x249c22184ef125e 0x5c2017c937197a 0x1722018c11b0102)) (q (w 0x18b41c0c6070b5e 0x28cc37083a1126a 0x1d265418a310e6e 0x2d7405982a9019d) (w 0x24d43008c6c926f 0x26c49b83c70fe6 0x52c0a684c90f86 0x22b4433813102d6))) (q (q (w 0x7b40fa838b141a 0x1fb4410859903aa 0x233429284930fa6 0xbc5c8847d0ac2) (w 0x24c4277892f0aae 0x33a449681a5127e 0x110c2728b9b124a 0x9ca0a5ccc11266)) (q (w 0x2b0416c82350536 0xe8c07b82f105ee 0x30cc1978341126a 0x1d2451984af0962) (w 0x24940a58a831462 0x24ec2ae85591736 0x23ac49c892911d2 0x24c42498ce9125a)))) (q (q (q (w 0x13bc497852509ca 0x24fc66089330886 0x25020a5c02f034a 0x28645d982730cbe) (w 0x28cc49a8607046a 0x2a0c523869f05b2 0x1fb43f582f105ee 0xe1c4568593023a)) (q (w 0x24ec197837d0686 0x2fac292849311d6 0x139449884ef125e 0x33a449681a5127e) (w 0x52c0178cc11266 0x1fb40c8437d8886 0x124c1be838b8e92 0x24c4277892f0a4a))) (q (q (w 0x69449f844309ca 0x33044998ce9125a 0xe2a1bec14b005e 0x52c1be8925067a) (w 0x24bc2498525005e 0x110c27284ef1262 0x33a449681a5127e 0x264a017ccc11266)) (q (w 0xa642c9414b874e 0x181c2d78bb2834b 0x181c35c42998d4e 0x4dc063437d8d4e) (w 0x1eec20789150266 0xf2454a845a8717 0x110e5238a2b0ca6 0x307a22dca7d0ba9))))) (q (q (q (q (w 0x2ad433b47498b56 0x22b63528bec90cf 0x17dc466c3a715a9 0x1c43e848eb8b56) (w 0x28ac40684a08fa3 0x24b617c86fc8943 0xffa497c2af0e21 0x201425949358f5a)) (q (w 0x2fca49cc3a7126f 0x49c5f349938926 0x2a56162867c941b 0xbe0178b73110d) (w 0x16fa443c3a7096d 0x31ea55ac5ab0be6 0x146c2ac8b5d8932 0x13f428084b096e7))) (q (q (w 0x2e4609c84c88a03 0x16625cdc5af0d45 0xc2c4464be783ce 0x2234185895e97d7) (w 0x30b265ec4e517e7 0x149c25b4c2d8a4a 0x17c420a4cc18202 0x33363d983910726)) (q (w 0x13dc4bc87d70d72 0x267466588d299d3 0x33a426483250282 0x1bbc14a832104e6) (w 0x264447b83930dd6 0x142c2878513072a 0x25f43e58c2c8a17 0x143e35c84ef199a)))) (q (q (q (w 0x142c4cc84f712f2 0x32f44c0830b111a 0x1844656450b92be 0x18bc4a289791312) (w 0x1664370810b08fa 0xe3c0f683430342 0x234c0c281891166 0x1fb442684c90282)) (q (w 0x2a0c56e87691456 0x30b429287cf0f8a 0x6260b983950726 0x2624289c64b0531) (w 0x26341918701195b 0x332e65f87b310b6 0x157c1b387d70956 0x1c5c4ce847d064a))) (q (q (w 0x25e428581891332 0xe4c27a84f7130a 0x13bc4be8981072a 0x257c65e830b111a) (w 0x149c0f68b7a8313 0x33a618289448a17 0x33be1ca83931721 0x33bc678c4f51119)) (q (w 0x33ce1c98b87130a 0x2faa393c55f0e4d 0x1c9c67ac98509ea 0x22cc6798a2b0fd6) (w 0x33c44c24cf3830a 0x1dbc0de81e303b6 0x5042b784cd0fb6 0xe541c98cf311a6)))))))) (q (q (q (q (q (q (q (w 0x2faa0b9c36702e6 0x33c64be84cd89de 0x624352899d02e6 0x5ce4af8cbd1302) (w 0x62638882bb03a1 0x31ea0f0c1e1145d 0x5040ecc56103b2 0x33de186899499e7)) (q (w 0xbda0b9c95f02e6 0xc344af4cf9845e 0x33f62bb899c99f7 0x33fe1ca83930991) (w 0x1d2a680c2690155 0x604459474b8282 0x261c4a24d0391a6 0x34160c78321060a))) (q (q (w 0x34146748353130d 0x261e4af8173071e 0x24a2682c71d15ed 0xca40c78353142e) (w 0xe3c0b98987108e 0x3a41788ce88653 0x2a1466040f181e2 0x341e0ea81b8930f)) (q (w 0x340e0f181ed1a05 0x5c22f1c5e30b79 0x2dea684c1ff0112 0x2622685c3950726) (w 0x24a43e586131466 0x1a9438b86b9199a 0x340c2938d0b133a 0x13dc4c2897d12f2)))) (q (q (q (w 0x22cc1ca84f509de 0x1c5c4564ccd8302 0x6341a98ce8915b 0x26020c6c321199a) (w 0x2fac078818d09ca 0x26540b9895f0652 0x13bc44640f199f6 0x33ec2778994831b)) (q (w 0x333630b89288653 0xca64af832917d5 0x2a0c3f681f30e75 0x1384616888d12f2) (w 0x2654674c52509ca 0x3c44cc898519f6 0x2612681c32912fa 0x340c4c04ce999d2))) (q (q (w 0x342e27089789a07 0x2e6a686c1e30b25 0x1c0c0748847094e 0xa6428781710196) (w 0x24a40ea80670b5e 0x18042cc83fb1312 0x26442fd898d08fa 0x12fc29281730722)) (q (w 0x2a0c3f687cb0f66 0x26743528cff0262 0x13dc4bc8393170e 0x33bc4468cfb132a) (w 0x261461687c51456 0xca44be80f11332 0x1752074c95f1a06 0x11f465541738c96))))) (q (q (q (q (w 0x223427b897901d2 0x1f2c51587b319de 0x25f46818c2d0f8a 0x26544af89850652) (w 0x3a6078899919f6 0x3c619583270e1d 0x193451e87910ba9 0x24a2194c3970726)) (q (w 0x13d44ca432b8c1a 0xff2074c0e919f6 0x2faa0b2c4b302ca 0x2632074c95f01d2) (w 0x29e2681c5fb07ba 0x26044be8cef020a 0xe441ca84dd09ce 0x344666689789a1f))) (q (q (w 0x1ae2689c6131251 0x344c68ac71b0d4a 0x13640b2897c9a27 0x308440487b515ba) (w 0x24a4309861712f2 0x17c41c883950726 0x345e272888c82cb 0xe4c20a416582ca)) (q (w 0x13744c24d198722 0xd9c5664d1b9a32 0x347438b899c9a3b 0x25144598353175a) (w 0xe5425981050202 0x345c42c87cb0722 0x305c67e89849a2f 0x345c3d988131a32)))) (q (q (q (w 0x26242f883930aae 0x33f630b89790c26 0xd544078a271811 0x192c139818f0baa) (w 0x322c38582b90836 0x1c5c3638c0701e2 0x264447b8393133a 0x3c64c686a9072e)) (q (w 0x305c40a87b51a35 0x26244bc8cfd01e2 0x263449486130c2e 0x59426c897d0656) (w 0x444af83930be2 0x1aa435c40f181d2 0x261468c8d0a82cb 0x59440a87b50e3a))) (q (q (w 0x13844bc85fb0baa 0xd561cb83930c9a 0x1aa41aa8adf1339 0x266426e8ce886ab) (w 0xd5626c897d06aa 0xd52194c3670651 0x1804685435581e2 0x24a247bc5af1312)) (q (w 0x30262f58c078496 0x17aa645c24b0bd5 0x301c1f486a911ee 0x86c5ee894491ef) (w 0x12cc2e080f7020a 0x34643d78a83144e 0x13844be888d12f2 0xe441ca84d909ca)))))) (q (q (q (q (q (w 0x16bc4c28989072e 0xf042e64c0789ba 0x301c6044ce9965e 0xd544c683e911ee) (w 0x3c635480e901e2 0x16f41aaca290ced 0x28a6616897c91ef 0x40445983531759)) (q (w 0xe5468789450966 0x1f4c54189990722 0x261427a888d19de 0xe5408284b2980f) (w 0xcac35c4c098722 0x2dbc610432b8d4e 0xe4c4c4860107f2 0x13342534d0b8722))) (q (q (w 0xa643818b9b0a22 0x4438b847d1a16 0x32b2266c32b0d4e 0xd9c1fc87010c02) (w 0x12ac3d9885b08fa 0x26742af83250fae 0xe4c1708847099a 0x3c44c08391072a)) (q (w 0x295a266c95f01d2 0x19c4c489290496 0xfee1fc83fb0c02 0xc943eb87b308fa) (w 0x295e1c883950726 0x165c4be81f30319 0x28ac54187eb185a 0xe541c984c50fa6)))) (q (q (q (w 0xe441c983fa995b 0x2e440c6897c87f7 0x1eb45418a2b185a 0x266423e83fb0f5e) (w 0x251452b899d0e2e 0x26041ca8393099a 0x3a4078832b0d6e 0x13dc5f540e992be)) (q (w 0x33d44af80e912f2 0x17ec19440e992be 0x1c744ce89990d7a 0x19344ce418d8e36) (w 0x17ec61085d51a26 0x13c44bc83970726 0x1f4c3eb8813144e 0x1b4c27a888d19de))) (q (q (w 0x25f44bc818d180e 0x26344c284e709e2 0x1c2c644870e831b 0x632195c6a50653) (w 0x257c078898101d2 0x2b240d482f0831b 0x185c35c868f0d2a 0x2514459892906a6)) (q (w 0x30b46048cc11332 0x25f45c887d31506 0xe4c27b84eb111a 0x3c44c08391072a) (w 0x1ae20d4c18d12be 0x143c4cc43fb8be2 0x1eb44068ce30d8e 0x1a9423e83fb07f2))))) (q (q (q (q (w 0x33bc192888d133a 0xe5c1c883950726 0x1ecc2fd8d1887f7 0x6a44bc83fb0fae) (w 0x26344af80f11302 0x2a7a0d4c18d01d2 0x17ec20a43fb8abe 0xe4c5c887d70f66)) (q (w 0x25f2266c391072a 0x2664616850f89de 0xc944ce48b38e2e 0x1eb45418a2b1166) (w 0x17ec23e83f90f5e 0xe541c984cd111a 0xd9c38044cd8722 0x25162af8d1c9167))) (q (q (w 0x33bc52bc4f71119 0x25f461687c51456 0x1c5c4cc8beb89d6 0xc945858944980f) (w 0x13344bc8c07133a 0x6340d483950726 0x3c44c080e9131a 0x1ec12f40e992be)) (q (w 0x257c0748cf681e3 0x6361f284d681d3 0x19220d4c2d30fbd 0x16bc2e642d3852e) (w 0x15cc366851487cb 0x117c2308710899b 0x2c2e35e882a928b 0x301e16284810cf9)))) (q (q (q (w 0x2fca604c2950c91 0x2fce67d899509ea 0x26744c685fb1829 0xe5c1c986a50d4e) (w 0x2fcc68c8984982b 0x322668887b30be2 0x2c5c67e84d912f9 0x305c2ea899d0c96)) (q (w 0x1eb4513880d1842 0xe4c3548cab0f5e 0x25e423e85f1072e 0x26245f98985199a) (w 0x24a4306898d0c26 0x1b1c6714cc192be 0x1a94513880d1842 0x32ac4ce87af0f5a))) (q (q (w 0x26346608981064a 0x11f4494860d0c26 0x32243eb8ccd12f2 0xe5c1ca83930be2) (w 0x1ae2494cbf3130a 0x3056494880d182a 0x30543d68d031955 0x2fcc4c2897908fa)) (q (w 0x216c4594c159252 0x157c4af8cef0956 0x26743268bf3130a 0x1ae4353898d0d4a) (w 0x295e60a8a571252 0x24a452b81651301 0x12ac23e8cca82cb 0x13144bc897d0fae))))))) (q (q (q (q (q (w 0xe541c984f709de 0xd9c185888d0abe 0x24a64af8bf3130a 0x25e454184eb1451) (w 0x32b4262847d0fa6 0x2fcc4c283950726 0x24a44ce87171332 0x2fac4af497d82ca)) (q (w 0x1c5c4cc8bf3130a 0x28a60b28929133a 0x26340e687090531 0xfe42cc85fb03aa) (w 0x1f2c54187b30fda 0xe4c2928c2d1a16 0x1c5c4cc80e90722 0x155c0b28929133a))) (q (q (w 0x11f44be856111a6 0x2fcc4c28a2912f2 0x33fc44681310a1e 0x33c2074c95f19de) (w 0x3a43e98a83185a 0x24a44ce87171332 0x5945f9898512be 0x1b9c01e82f681d3)) (q (w 0x17342e58b2f0782 0x1c020b2c22f09b2 0x32f44c0450f94ee 0x31fc3e940e981d2) (w 0x257c0748cf6911b 0x171611785c481d3 0x12ba469c24b04b9 0x17fc35944a5894a)))) (q (q (q (w 0x180e30186b29253 0x169a4afc11311e9 0x25e628b855708de 0x25f62de85171889) (w 0x5c24c6c2e50fbd 0x15dc3854999840a 0x267625d85cc8aef 0x5400780190fd1)) (q (w 0xdd41964a29937e 0x44c09087e8865b 0xfa40578aa094af 0x44408d87e89543) (w 0x2fce157866697d7 0x305611782d905dd 0x1792610c3d3170d 0xdc45604c2d8d56))) (q (q (w 0xa8c1214c4586da 0x323263fc5d50bb2 0x3352644c5250d7a 0xc443224cab8bf6) (w 0x2c1e0f98b06995b 0x32f607f810d018d 0x206a660c5250e6d 0x227c00780150032)) (q (w 0x3336193818e9997 0xa5466ac31f04e5 0x962677c6ef0dd6 0x72a016c037005a) (w 0x22c27c4ccd999a 0x11b4332408b82e2 0x7fc0b846658576 0x218c04488e899e3))))) (q (q (q (q (w 0x23d41054cf5858a 0x2102105c07b010a 0x185c47448418926 0x33ee1a1878c99ef) (w 0x2cf42ec4cfd8a5a 0x33fe23e8b12967b 0x84410783cd0bb1 0x251e09589469a07)) (q (w 0x834685c3a70b81 0x1d9c2634d0f8422 0x344618688f08ecf 0xbca689cd0f11fd) (w 0x344448c4d178d42 0x23c268cc4f51a23 0x34764418d1b8616 0x13bc47f4d199a32))) (q (q (w 0x11f440a87b50646 0x242c4878bef079a 0x185c309860d11f6 0x240c68c8907041e) (w 0x347e68d888309ca 0x1f5c40985fb1a05 0x23ec2af83cd0e6a 0x13dc490890f11fe)) (q (w 0x1ae435286a709de 0x220c27289031a3e 0x347e68c89071a36 0x1662690c2350dc5) (w 0x347c4744d2383aa 0x349618689189a3f 0x2f6268fc8f11a3e 0x2a825ecc22f0c2a)))) (q (q (q (w 0x1c5c6924aa180f2 0x240a693cd1f11e2 0x1c04694c55f09ca 0x19342eb881310b2) (w 0xc3418589191106 0x83e108820f06ce 0xc2c3808d291105 0x2afa694c36710b2)) (q (w 0x19f448582bf19ea 0x23ec47f847d1a1e 0x23a430684f709de 0x241c478830b1106) (w 0x34a43e688251a32 0x2afe4788d19120e 0x13dc47d84ef1a25 0x242c478830b1106))) (q (q (w 0x241c55f864b0532 0x2b5c4544cf59a32 0x1a7c47f89030e4e 0x18345d984ef09ca) (w 0x2a44185888311d2 0x2afc3258cf51012 0x346448388f10d4e 0x2484107890f1a4a)) (w 0x346448388f11a4e 0x41f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14499438098204019703812),(5,117658348609669),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(22,792726454290980997),(23,168),(24,5903665252851260727429),(26,66800826099900788803485832),(69,5030592243528567605032049909596305),(72,1121523314164293729),(73,1445708812874547232),(76,15089778950056423038980),(93,67103020796438582157107354),(94,113260906021007),(99,15089733908562725355524),(100,67102393548584484380786833),(101,623997044066210344282984095880),(102,123151745196057),(114,130869245464505973024653331),(116,67),(117,981886983952621719),(120,8560081976655523029127),(122,968373436358566035),(163,76774980683611986398986382),(165,102762421323924269040902169),(169,2515288693821595319438654726225964),(171,117658348617879),(173,954848893111279751),(174,99515734925349),(178,42706581430784412000935803343661867177),(180,1144051209650290712),(185,13208945174268498165830),(187,17613853160286055090968586459025743899),(191,1270082716897075218),(195,2109625640725028670359478737354774),(196,633902377326325282232486584470),(198,74357129229057803783684231),(200,1585320401457348681),(210,38387896215219308503482400),(211,9408961004756541432034),(212,15385134050509878386741),(215,38388006954236044078727216),(219,3121495),(236,29319845718422569682706454),(240,1585320401456848913),(261,69217681655484662707986467),(263,139100368470051),(268,124804368744580),(273,1315079681447600132),(274,1315106069726666756),(276,13134568226422340083780),(281,99517413433477),(284,37782916774054983438467132),(285,1026919682631049348),(289,1324087980348203014),(290,1324114368627269638),(294,309517654545131344502293340220),(295,126455515504774),(296,83571407052824),(297,126034501659974905484714052),(307,14610298719827390726178),(319,1315111018065862660),(324,4464580490782332067860),(326,37782658519637951504785468),(327,2924887),(332,1121527164602982497),(345,1720444884831887391),(357,97318457376933),(359,9335106447525364908189),(361,138554371571853),(366,1441185969645813777),(367,102266662445202),(398,1720444885033402462),(401,12101519022650443767878),(402,12618144956902162448454),(404,77380661420849021262217422),(405,77380661420850670529659086),(406,77078245219249011094184093),(412,1711436584052023325),(422,1711437685778645084),(426,1607845547359404112),(427,14020552385461964210230),(439,14093884496543291498527),(445,99438133628453063641178180),(446,140754200355045),(448,1121526065091354820),(453,3813571724292565617873350145786860462323998724),(455,80273342496835),(460,887298196832829572),(461,896305396087570564),(462,950348591616016516),(463,1837524729771876418),(472,11953940561512800755716),(473,11953940565911115702276),(480,954875284611965060),(481,1026932878649892996),(482,1026937276964839556),(491,12027664488512367419431),(492,12027736546106405347334),(493,14462706768234515324934),(494,140754200363239),(495,9408947493956987871391),(497,29319919527919615061131334),(498,1044962122512498852),(501,1035945575865450695),(502,963883583378350214),(503,1035941177416278150),(509,14093884498192760496183),(513,103366241001619),(517,1049461872507076812),(519,15053020595190753755202),(521,923326993851793540),(522,12101532540045925859396),(524,932334193106534532),(527,986377388634980484),(529,119860593524899),(545,124826276771591383612514377),(547,206716307038281),(557,12654961887705280823366),(558,13422362677),(583,13208364209916567248966),(592,124825649627337670324174870),(593,38388006895683750760792096),(594,4464580490782197825604),(595,981902380739747986),(597,3514711),(602,16783369638942690720659733891573227525),(608,2150183033198643116711202311913476),(614,9408852908469007302810),(615,109960827248721),(616,1711437685778513980),(618,5192928279894472839715865408880791),(640,1531276106215890964),(642,3449173),(643,126941712488478997090025498),(645,38386973832974678278848541),(647,38387453493361538668937248),(649,1121523316177100897),(680,702608274738061333),(692,122407650373614628820762655),(699,77380661420849021799112919),(708,5152286701149998147341654684778638),(711,1153060604975915181),(726,1819510331262394434),(728,15436906723),(738,8707908164913420738729),(750,1720444884832018526),(752,12544348966810663755796),(753,14130692406402655993924),(766,1540353673946349638),(769,206716307021897),(798,4685909893919564873760),(801,37782916796576829731733536),(802,10200981528),(803,130307430383788),(804,138554371571884),(812,2576140873485644109582156943425570),(813,13503584176538181550126),(818,16040902799),(819,139654017433774),(838,1927607717301207090),(858,1585320400987488287),(868,29319919527919614859722784),(872,9482747975546707083364),(881,9335097462319832473764),(884,77682818922115706425475220),(898,1585320401323032593),(904,1153061708313116862),(905,9298185943824139460677),(914,14351864145614343290884),(915,12987079838376353505309),(916,14352044320389790793794),(917,117653515968537),(918,14647012050793696116740),(919,1896066026362781716),(920,14942159955973048942596),(921,125352715067446),(922,1540282755446382662),(923,15385147558010427047996),(924,8560320698775009263749),(925,1585320401322975264),(926,11400650838089163833364),(927,3547447),(928,3579060210201847570461),(931,3252489),(932,13134644787616139747396),(933,29319845718422571293343775),(935,1724939137402404912),(936,3547409),(937,14499618272979467206722),(939,3252501),(940,3350805),(941,5866771764703841648776),(942,3252503),(943,3350807),(945,3318043),(946,3350811),(947,115465033918161135642271766),(948,3547421),(949,3383583),(950,16783410208714565355257269412828520470),(951,3547423),(952,3350817),(953,3252517),(955,3350821),(957,3252519),(959,3350823),(960,9408830389920510238877),(961,14905446625006743552034),(962,15089914065743839068194),(963,3416373),(964,1026930674592751688),(966,37783433305411993916112928),(968,3137895),(969,12080021529),(970,80273342496875),(975,3547457),(976,1769970735361318978),(978,3252549),(980,3252551),(984,37782769240628192398680072),(985,3481929),(986,3514697),(987,14794766178158820032578),(988,14942340130748496445506),(989,14610298737421724516418),(990,126035018123768025208995866),(991,129661795582611912733114394),(992,1787985133870800962),(993,92368775725188),(995,2941269),(996,31133234447846165530722324),(998,3481957),(1000,38387195193896963441631249),(1002,13208364209916567396390),(1004,3449189),(1006,1026900988382969956),(1007,1878068121400131634),(1008,900800198816596040),(1012,954843394345042004),(1017,1121523316177813670),(1018,1134987379439861884),(1020,1143994578694602878),(1021,963850593599782998),(1022,80273342496822),(1023,1035908187637710950),(1025,1544788004811014176),(1026,12581165904211053658180),(1027,846776246755106969),(1030,3383655),(1032,3449191),(1033,3481959),(1035,12987079838376621506589),(1037,684627416702812184),(1042,3481969),(1043,138001327235220),(1045,1860053722890649650),(1046,1008886589873487968),(1047,810728206269186100),(1048,657604719426961424),(1051,4686036011203080978492),(1052,54708505568571483967103049),(1055,29319661219441793063763999),(1056,31133566489239492302766102),(1058,66497856833787026402869393),(1059,12081062043),(1064,77077839598069161934553250),(1065,1031448572636463213),(1074,940903649198873063455611125820),(1075,1724939137671037008),(1078,1117012568181407864),(1091,12544240884268099248148),(1094,12654952880505891864644),(1095,9408893443614701092999),(1109,9445872513899875238061),(1110,1148557009912316094),(1111,98966516506685),(1113,1720444884026638391),(1114,9445872513899271258316),(1125,711649014467035166),(1126,257522057164249056065953759252),(1129,8560329674634894049415),(1130,703187724824897537175839735820),(1141,31133566480230643780583444),(1143,9408974522698825957524),(1146,1031423831812767891),(1147,33249445004552116728627268),(1148,13577366645385034539025),(1150,1474681),(1152,8486403092793753395252),(1160,77380661434359819607163038),(1162,8052963392049551181626759792738308),(1163,1035926878865449012),(1169,9371972920119111884869),(1172,25233924197),(1173,17046167583),(1174,14093884496544365207591),(1175,9445881505702812721327),(1178,15200585535083281694728),(1179,267426484283635822124312592404),(1180,267426484283635822124312633364),(1186,1153061706366836926),(1187,959366238378991749),(1199,1031423831812808851),(1200,125352446599222),(1212,9445746363622755115089),(1213,15680218908594258329636),(1214,7221171720673890716718013046562884),(1215,945862059186049872645457961022),(1217,5172633493913296334410189438967863),(1219,13023838211936606199833),(1221,126035128867289459990429732),(1222,126035018141776923609833493),(1223,2150145892881844370974053398265860),(1225,38387195193903562189226006),(1227,1116972980930379896),(1228,8301741982433502462088),(1229,12101532540045925842952),(1230,8560320698775009263765),(1231,29319587432472643843104793),(1286,1031423832416821381),(1287,12618036868861838114889),(1288,12618036870511105556559),(1289,126451958226998),(1290,1148555905367113890),(1291,846776247090651269),(1292,1720444885033271358),(1293,4686035992510107934751),(1294,1540282755446382614),(1295,114860497212369227316109380),(1296,4612140932572992053284),(1297,1720444882952806462),(1298,69823140833611887920095368),(1299,3416421),(1300,981901280825409620),(1301,3383639),(1302,2810185),(1303,1585320401456857105),(1304,3416445),(1305,12544240884268099321929),(1306,37783433354953239219109968),(1307,37783433354953239219109920),(1308,131401304367238),(1309,1071984270166614182),(1310,1720444884832018494),(1311,1540282755446104086),(1312,1153061709319864540),(1313,1531274456680013844),(1314,12581147876616525348872),(1315,3383679),(1316,3137917),(1317,3121509),(1318,29319661241973535297241117),(1319,12617964806318856790047),(1320,3121521),(1321,37783433363966486458892368),(1322,1148557009912430812),(1323,7822234722908043788372),(1324,13208364209916567396422),(1325,1121512865716142152),(1326,84120693276744),(1327,65976335400984),(1328,136899466100808),(1329,1117016412914647112),(1330,84120693375048),(1331,1121479876542005272),(1332,65977140707352),(1333,25703686248),(1334,2810197),(1335,37782658519625305644466208),(1336,1153061709319733436),(1337,257520848017045989605989679112),(1338,3137889),(1339,1724931989905735712),(1340,1544781406935744532),(1341,29319919473862673959354400),(1342,2941271),(1343,10441334576763365851202),(1344,13134550210373355077668),(1345,3416405),(1346,2892117),(1347,2892119),(1348,1873550777474744352),(1349,1535780805421957152),(1350,1860038328989663302),(1351,1873612350461542432),(1352,3514721),(1353,37783433323421443348201508),(1354,1657385142991847441),(1355,3121493),(1356,4706086072895540145821421006397460),(1357,1153061709319864508),(1358,1720444884831944759),(1359,1720444885033271351),(1360,69823398943892288214016135),(1361,1148557008301686972),(1362,118476722705714804257079302),(1363,57429843203460139597349006),(1364,2793801),(1365,689132662241525788),(1366,135802303979668),(1367,810732053619867700),(1368,67101249760377172994998414),(1369,9335178522163913654413),(1370,1603340847884836900),(1371,3023207),(1372,689132662241542196),(1373,9150274193224595308596),(1374,1607844447579144240),(1376,2150158270771006118241827568320546),(1377,103366240927891),(1378,117110606307475),(1379,881516070503235676836121051156),(1380,9445872513898734067869),(1381,633901773306272447823716139170),(1382,1720444883556876350),(1383,110511187230806),(1384,84120693293128),(1385,2924885),(1386,257522057164249056065618214932),(1388,1026904286313685016),(1389,29319845709414273399390228),(1390,3514709),(1391,1148557009912512744),(1392,9297843613625530097688),(1393,725165861937872926),(1394,127554691555464),(1395,23690420328),(1396,1914090322020597840),(1397,2941285),(1398,1720444882952871998),(1399,114860497212360430753120276),(1400,3468402264857574031380),(1401,8560329678483520290951),(1402,1040442026653720711),(1403,9445872513899069612189),(1404,7822108621017824526366),(1405,886468435123296013548869959702),(1406,1062975421308764229),(1407,38388007008281438160666684),(1408,37783433282889047305846804),(1409,8412616116498780954676),(1410,1026930671908069430),(1411,86871619936289),(1412,3449175),(1413,15237582630762819764274),(1414,1724930340168548422),(1415,3449161),(1416,257520848090832965900827885576),(1417,257520848017045989606123896840),(1418,257520848090832965900962103304),(1419,9445881522749001547998),(1420,14020088513049064480837),(1421,13134635782615975370788),(1422,20771337532983821035635739933188079620),(1423,1531305793096949828),(1424,76170960756909156876255428),(1425,9298226493818341236872),(1426,6641476438213530296372),(1427,9335106447525834768546),(1428,2150158270771006118228631549427716),(1429,1711498158918287420),(1430,1474585),(1431,9335097462319832735908),(1432,1878069772278267964),(1433,37783433251362199170162708),(1434,98966247497752),(1435,37783433305410893599178784),(1436,1720444882952634419),(1437,38388006841633956014825492),(1438,257522661627167870579594543126),(1439,70730683680981960566825122),(1440,1026930671908069381),(1441,15348159487672958107716),(1442,272378244514514778272773226518),(1443,38388006850642804537008153),(1444,7221379674952900441184299689615428),(1445,37783433354950489835978772),(1446,15200680126069894455316),(1447,4612172457770383466516),(1448,13422362649),(1449,17046683673),(1450,13134635782615975370820),(1451,8633927506343123763357),(1452,1925145),(1453,10469212185),(1454,29319919527921814218211350),(1455,1711436584052219964),(1456,3023201),(1457,32644834489262066062721056),(1458,257520848017045989606124191776),(1459,70729023433484029572432017),(1460,30528956027997586176131104),(1461,16912449561),(1462,29319845709410425108693012),(1463,2924873),(1464,99517749108884),(1465,4612122917624860639254),(1466,14227767321),(1467,62870636653085369849487502),(1468,9445872512250003554485),(1469,38386973855493775927328800),(1470,4686035998007800537158),(1471,841868142126996347231526092820),(1472,1531332181376016466),(1473,14362001433),(1474,9445881522749001547966),(1475,12618144956902162473030),(1476,702614874425565238),(1477,711616573504430103),(1478,16912449589),(1479,29319919505397767626555414),(1480,12617964804669589348377),(1481,63475173286816934754680979),(1482,9408965512753543889007),(1483,139654017376430),(1484,1143967638042107958),(1485,9224480049372071608498),(1486,29319919505393919335858198),(1487,12101681162682389569606),(1488,1711436586065633372),(1489,13171443683126738976776),(1490,14227767349),(1491,3088727),(1492,12654934849062871531528),(1493,1108009767241474203),(1494,841876607301413200737071677508),(1495,1544788004811014224),(1496,1135011022027194523),(1497,75264709141079201391853665),(1498,720660062951104521),(1499,3579082729299630407711),(1500,13245248690864597516324),(1501,13208422760010325221446),(1502,7221171720671603667255883295662148),(1503,1711436586065633340),(1504,255046176938135870873455444041),(1505,4464580491881843695638),(1506,6896633338210592205112012689809490),(1507,4686036011203080994878),(1508,13134969046789176180772),(1509,38388006913693200192864292),(1510,103366240018453),(1511,1035944471051493460),(1512,1032498818955718821412696924228),(1513,9076843046387410083975),(1514,9076870068535266394183),(1515,124807187701924),(1516,8707894637619112747177),(1517,12101532526851450347528),(1518,124806717800596),(1519,108202919607636519171989542),(1520,67102393539577835217404049),(1521,14020088513048594579485),(1522,1135011021691650204),(1523,12986944727638283100185),(1524,37783396443445195127889940),(1525,7822126636516986896468),(1526,9445881522749001416894),(1527,13208332683068834390054),(1528,1724930340168548374),(1529,139654017433777),(1530,1720444885033213983),(1531,138548934582326),(1532,1135017067729715261),(1533,5192928282312435154891671529078943),(1534,1720444883154198590),(1535,15053020599039849799746),(1536,1139540462862303411),(1537,9445881521099733065823),(1538,12987079838376621940768),(1539,1657385142991790097),(1540,138554371571901),(1541,130307430523052),(1542,314466089898014508338383159316),(1543,887303695062114436),(1544,14093884489946423025695),(1545,77380661434362020442513596),(1546,1031427681311695017),(1547,13208440771110232694854),(1548,1657454962383061072),(1549,435807185773826451725500874887),(1550,1585320401323008032),(1551,13134644787616005505092),(1552,103367843513969610435764303),(1553,1711437685778587708),(1554,126035128849273411945013284),(1555,208915598762076),(1556,1711436584052031547),(1557,1720444884831576111),(1558,9408911461862038323398),(1559,1603340298196131876),(1560,1139542110049312935),(1561,208915598639163),(1562,13208337187768711176199),(1563,108202698242201286787850313),(1564,886471457437845056170932953120),(1565,13134568226422474448964),(1566,210015244607582),(1567,210015244501051),(1568,107598235323386772811522116),(1569,1004420922859765790),(1570,21103644591356310488466181658901839906),(1571,940942028867007175288410374204),(1572,108312969494662),(1573,8634103167071704154212),(1574,13134824933800324931652),(1575,1603340298196131908),(1576,1720444884026376251),(1577,2150187984959095415146879673450502),(1578,981902380337037398),(1579,9408947493957323702462),(1580,1531274456948449348),(1581,99135754586070623149162501),(1582,37782769240641937905057845),(1583,1000293939048353528887267131426),(1584,1720506457818873950),(1585,9261373541367982907558),(1586,119688342092277903713206338),(1587,1878059875465732164),(1588,1148557009912430780),(1589,69291202208573168483699321625981395012),(1590,13577366645385034596400),(1591,77078245480477032680317118),(1592,12987070831177568526368),(1593,12987070831177568092189),(1594,12617949347),(1595,138000857333908),(1596,1134960438653132854),(1597,29319919527919614859411478),(1598,126035128849273411945013316),(1599,886453928013460644046087569414),(1600,1711436585126035547),(1601,1589821251701473300),(1602,1589821251701587988),(1603,29319919527918515347783700),(1604,38388006954232195318456352),(1605,74357498236005667501842567),(1606,38387896273767753061204000),(1607,66498484090639526938181777),(1608,62870636662092569238446220),(1609,70730019575680607756501149),(1610,1589840495839526974),(1611,139654017458350),(1612,4612140935321771122724),(1613,107599010100150317097787465),(1614,1787957642321502212),(1615,1067478469435760772),(1616,1607835650211070020),(1617,15385147562958699274317),(1618,13208337187768711651407),(1619,12101960385859286540356),(1620,99517748903973),(1621,1612345298024783945),(1622,1245237),(1623,1711436586065690677),(1624,103366240968851),(1625,1139546507558756505),(1626,846776247694631065),(1627,38388006945228844958449744),(1628,1724947384947744828),(1629,114861530230045052840509541),(1630,123615801299355078483943430),(1631,38387195225429859696713790),(1632,15385147560759206117436),(1633,130307430326444),(1634,4464580493531580801056),(1635,25233924169),(1636,544988887534608416),(1637,981897982155882520),(1638,4503234731599910820776388678795406),(1639,13577290084191100600337),(1640,3984965147614997905425),(1641,31133418915280302805082134),(1642,8633936517940425097378),(1643,1720444883556900895),(1644,33249297399069380650074144),(1645,1585320401322639377),(1646,12617996332616766644255),(1647,4464580493531446640672),(1648,1607853793696514108),(1649,3992298939355397884763522994130084965454069833),(1650,8560320682280187363476),(1651,2028429149014349121198275170451460),(1652,626467786025566783427505848452),(1653,1585320401322614801),(1654,4605276764553147228974948024151162194055495714),(1655,633901773896631326170330546338),(1656,5866753748655930482824),(1657,29319845718422571293335581),(1659,136904835670051),(1660,1031427680908943508),(1661,37783433305411993915883549),(1662,4612235510914549547037),(1663,31435650392701960785756168),(1664,918830541721149572),(1665,13208337187767973388323),(1666,9335178538108174377117),(1667,8117414155483744403489),(1668,6235715653377287422097),(1669,107598235323386772274618404),(1670,1585320401457348639),(1672,2031651),(1674,140204444549345),(1675,116010624778388),(1677,286745),(1678,1245219),(1679,2097187),(1680,9335097462319832539309),(1681,1585355586030764112)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2714887,get4 s2714887 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2714887 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf04454c12105ed 0x172c2e68b2f0dce 0x180448585af045e 0x17c427b84ef11f6) (w 0x13dc47d49219a3e 0x23a4490890f0bf6 0xc3418589191106 0xf02107c20f11e2)) (q (w 0x24860198919887a 0x23c418584e51105 0x2b5e1858882957f 0x340a67ac8f109ea) (w 0x242c487862f1772 0x23ec47486130c1a 0x84410685f119ee 0x2afc481820f123a))) (q (q (w 0x23fc2778ad68423 0x33d448388f11932 0x836107891d041a 0x23ec56bc4f715ad) (w 0x3392106c8f1041a 0x12c425780f70742 0x218c04480ca9773 0x166448781f50b5e)) (q (w 0x13dc47d847d1a06 0x20343f6830b1106 0x124c5dc87c51506 0x240c47889130a4a) (w 0x83c48e8211157e 0x242c1178cf5120e 0x13bc68e420d841a 0x1bea106c20d11fe)))) (q (q (q (w 0x218e35e82118abe 0x1ae2106c20d11d1 0x2b5c47848ff8e3e 0x220c0b7820a9207) (w 0x242c68d85af0196 0x17ec30088e9121e 0x82e106820f1226 0x82e105890311f5)) (q (w 0x290a106c52d0b31 0x82c688420f8a4a 0x220e29281908417 0x2c8a474c47f0b31) (w 0x23ee2e585cd087a 0x119e2f3846707d9 0x82c476830511e1 0x20ac4218bbe8417))) (q (q (w 0x23c27c48ed8d7a 0x148c60e48f182e2 0x241e21485369207 0xf02485c3a10701) (w 0xe5c2d6403f807e 0x1f061cb87c08b5b 0x1e821cfc397073d 0x11141694397872e)) (q (w 0x1e860928a5685a7 0x2e6a487c6a71765 0x55455049138d4e 0x295e2f98c16923b) (w 0x23ba47cc60111f1 0x14bc65148ef8d8e 0x2afe3638c129543 0x12d20a9c61d02a5))))) (q (q (q (q (w 0x79c4cf44b58212 0x25fe347897e933f 0x110a3d8c6010f61 0x184c0b244438ad6) (w 0x2b5e38b8c6a82cb 0x17a62f486910bd9 0x32fa2f6c717157d 0x11cc2214abf8abe)) (q (w 0x1464291840e8887 0x2ece4c684b29737 0xc6c13386590f81 0x286437d8281054a) (w 0x1ef442d8c270db6 0x1f4c2558a310fbe 0xb5c09e80df143a 0xb5e105849301d2))) (q (q (w 0xa04152831b04cd 0x309c36d8a190df6 0x1f4c2558a3110b6 0x1c941e781430992) (w 0x82c07487550eae 0xa0418d8c5e8cb3 0x216c61386db1432 0x82c3e984ab1462)) (q (w 0x1b6c14082668f7b 0x20ac42a8843187a 0xbfc18d83710fbe 0x6543df4bb98416) (w 0x309c171840f021e 0x215442d8a310fbe 0xf341cf8bb90dfe 0x31c3de84c50792)))) (q (q (q (w 0x50c09c872d0e62 0x1966105865901d2 0x1ee4283819502f1 0x286437d831b0ca6) (w 0x28c442d8763184e 0x1f4c2558b090f7a 0x3a416b8659143a 0xea41d38a1b0926)) (q (w 0xe7c41541798746 0xf3409e82ff018e 0x13142638a19079e 0x82c0748a2b148e) (w 0x1b7c0bc84b0832b 0xea40ca88430f8a 0xe7a0bcc493074e 0xa0434687850c5e))) (q (q (w 0xf3417f831b06e2 0x286461e86db0dbe 0x291c42684c5098e 0x12bc3e28add1456) (w 0x5e6105849302f2 0xe9c140ca45095d 0x82c67342d78926 0x141e38c8b1686e3)) (q (w 0xf3424d81330991 0x9841548b668cb3 0x1a361178c1504ba 0x1ef623e862f0c85) (w 0x16ac3dfc3cd0ba9 0x2d9e4f48c4a948b 0x131a023c0470485 0xf4c5944bb98266)))))) (q (q (q (q (q (w 0x82c50e84c50266 0x1d4c3f385709653 0x1f9e1e684c88ae3 0x1a1c1d286310b79) (w 0x14bc58c84ae9827 0x2c7258cca311506 0x12c425786df0052 0x2c761058a311506)) (q (w 0x82c3928755021d 0x30761698040982f 0x312e2b2856113a9 0x312c46d855f11cd) (w 0x317e1f580649897 0x21ea635c65f0bd1 0x197c38a41eb83d6 0x32fe54384ca9947))) (q (q (w 0x2efa673c24704b1 0x289c518862f1636 0x5340a4882c9637 0x33866708ab499eb) (w 0x1aac2f7862710a1 0x16445438a1c90a3 0x50c60b4cf78a4a 0x19f2681c139027a)) (q (w 0x54a14ec29d0546 0xa8e33b867d04f2 0x1b7a53bca770bb9 0xddc05d4d0f8682) (w 0xadc1498cd48177 0x73455881b3036a 0x1d3e3a787009563 0x16fc21786331581)))) (q (q (q (w 0x1bea66ac20b0b82 0xf62688c6c30ace 0x15ac5604d138f56 0x12f268cc20b0ace) (w 0x10a42c9469d8d3a 0x82c0bb4d1b8b2e 0x1c96105872482ef 0x263a003c20b000d)) (q (w 0x82c063498f8416 0x1cb6105872c818f 0x1e0a398c20b0e61 0x82c3c247838416) (w 0x99e10582668f0b 0x2b0248ac20b1229 0x82c6764ac18416 0xe2e105838a99db))) (q (q (w 0x32f2622c20b1889 0x136c4e8420b8416 0x13bc44a4cbd9142 0x165a68eccbd09b2) (w 0x2e6c2ca4d1f8cde 0xb0c33786530f0a 0x27922cac2a10c3e 0xe32692c60d0c26)) (q (w 0x1e1c54887991a3e 0x159438081e30f16 0xe942de478786d6 0x34944d48ac10f17) (w 0x187c66b86530cd6 0x1bfc362868117fa 0x15941b587010542 0x347e30b860d0be2))))) (q (q (q (q (w 0x32b4693c08910d5 0x34a60178305058a 0x34ae4da84e51125 0xafc0178d2904c1) (w 0x1fb45138d1e9a53 0x34a43298ac11a36 0x1c0430f82a104ee 0x86c07486c517fa)) (q (w 0x78c017878705d2 0xdac2b286ff1672 0x297c23e8a7a84ef 0x78c2b283110626) (w 0xec268fc27706d6 0x2b0401587a5043a 0x346c259847d0f76 0x288c32a865314f6))) (q (q (w 0x1b145fe87010c3e 0x1e6454186ff01d2 0x347c1c6879d1522 0x78c3c382e904ee) (w 0x25cc1b585651672 0x1f92015c313060a 0x9de483821d8f6e 0x6f40df804b018d)) (q (w 0x3ee083819701f6 0x5f40de804b037d 0x241c07f820b0097 0x1ca43b287e301f6) (w 0x165c68d844f081e 0x1e5c3b5861f0b26 0x25ca07dc79d1522 0x5f61898107860a)))) (q (q (q (w 0x1cc40cbc77d0485 0x6f20dfc0dd186a 0x1cc206fc0dd01be 0x1e0c3b787630096) (w 0x4342ca82c30fee 0x187c0f1810b01fe 0x3a437f86c517fa 0x15941b587010542)) (q (w 0xec609f84c68097 0x113e3588d1d1a55 0x1cb400f80291621 0x37c52f844f0762) (w 0x1fdc3f5876f1456 0x19b4161859704ce 0x187c51181e30cde 0x3a435886ff0d8a))) (q (q (w 0x15941b587010542 0x3a407d838d0096 0x286438081e30622 0x159437f86c517fa) (w 0xae0be802b06d6 0x11f4025c4f712c5 0x2a4465685650b2e 0x78c015830510b6)) (q (w 0x26ba015c313020e 0x1d0a06fc61508fa 0x1a944bb40fb8e4a 0x1dec121417d8d72) (w 0x15ac380426784ce 0xec623e874e8543 0x321a2cac47d0cf9 0x2332336c5590a32))))))) (q (q (q (q (q (q (w 0x1a9c4fc466f8b56 0x54416474f8d4a 0x1d8e4ee8019001e 0x13c3ef82e3182d) (w 0xa40cc85b501ba 0x1b7c36d84c5143a 0x28c458484b1095e 0x218c42a88571506)) (q (w 0x124c07486bd1912 0x31c20741998abe 0x374027844b05c7 0x28742c88029075a) (w 0x2a4425884af098a 0x215c42d8a831612 0x16d62af849310aa 0x1d962a785411995))) (q (q (w 0x1dae23883c907f1 0x13023c3c1ed18e5 0x18e456047e388fa 0x2336043881a8c73) (w 0x241e3078af504be 0x179a639c69b0dd5 0x322634f86950c1e 0xa5e14b82950371)) (q (w 0x16f210ac215167d 0x113433b4b3f9746 0x20cc52386530df6 0x13125d1c83b104a) (w 0x2a92665c56b0792 0xfa42f54aa5800e 0x305a357c6af0496 0x15643dd4d1f81ba)))) (q (q (q (w 0xe8c1714d298aba 0x34b62928d0c9a57 0x105c2e4803f0b95 0xfb201fc6290c4a) (w 0x18c2f2405780ae 0x1ea41ec45c98bce 0x18ac3764d2f8f76 0x5040c34d318c4a)) (q (w 0x1af42af81789a67 0x34d635e8a3c82f3 0x255a0d7c64d035d 0x18dc5604957820a) (w 0x34e61e683f89a6f 0x1baa689c0c71a25 0x5c269dc6250c56 0x4f42634d3d8236))) (q (q (w 0x148429887ba9a7f 0x25c26a0c72d182e 0xfb24fec9fd061a 0x12f26a1c4dd09e2) (w 0x1ab42bb4bc99792 0x2b7a2bbc6270c56 0x2d6444f4adf8d4a 0x34ee69d8a0096b3)) (q (w 0x9720d7c5f3035d 0xd626a2c085045a 0x351e17782f3023a 0x2bea6a4c36712e1) (w 0x34ea57dc3d50286 0x1b6a69dc5170a4a 0x29126a5c6bf0a3e 0x28ca6a6c3230cd2))))) (q (q (q (q (w 0x150e2a189bf0926 0x2b026a7c69505dd 0x15f43854d518ca2 0x354e313862b0d4a) (w 0x1a94385855707c5 0x27cc1e68abf140a 0x243c69d849308fa 0x27744df89cf135a)) (q (w 0x13d427784e509ee 0x227c31386290c56 0x28144b883670616 0xc8a4b8c6b90d4a) (w 0xf3450789e9145a 0x124c4d6803f08fa 0x243c4f984f7137e 0x273c2af86290c4e))) (q (q (w 0x277438b8a0509ca 0x25c627789710e3a 0x1fac340880d0f7d 0x11f42fd859714ee) (w 0x2d62516c55f0c9a 0xe9c1bd497192e2 0x17ec4f483230c5e 0x26b401f847d079a)) (q (w 0x27cc27284f7139e 0x14943148627121e 0x25c450084ef137e 0xdee27a89dc807f) (w 0x86c130403f807e 0xfe01f8b588c4f 0x18a663f87310ef9 0x1bf24b8c7cd0b79)))) (q (q (q (w 0x32e632686bd1972 0xc8a6aac2f91a69 0x13944df89cf079a 0x27a430689f309de) (w 0xfc30b89ad0c26 0x16443f78b0f16b2 0x155c2cd89dd08fa 0x26b4306841d0656)) (q (w 0x1bac28b803f0c2e 0x16425acc62b0c4a 0x27726abc47d0abe 0x2a0c5488d570a86) (w 0x145c522880f102a 0x255c56d45438c9a 0xe9c1a9847d03e6 0x26fc2a989dd113e))) (q (q (w 0x273c26c84dd09ca 0x145c5ac8a050a86 0x105c3158d310dd6 0x27cc2f886250842) (w 0x26b430989e90c1a 0xe2a20bc03f0c2e 0x13644e78ce30932 0xe9c1d5864f137e)) (q (w 0x209464d85bd0cee 0x1fc45138a2b101a 0x7cc2cb87ed0fd6 0x17c44c8861b08fa) (w 0x27cc2d58617135a 0x27a420b8a010c5e 0xcac2ab86a50c26 0x107401f860d0c56)))))) (q (q (q (q (q (w 0xe9c4468a1c8717 0x273c47089bf026a 0x27742bb8d5309ce 0x185c4d685f10716) (w 0x280431789f30b56 0x155c30989e9082e 0xfc306862b0656 0x34ec2c8438b883a)) (q (w 0x18ac195855708fa 0x16f44048a91083a 0x227c27789bf074e 0x18bc30b89ad0716) (w 0x16ac20b8a010be2 0x184c4f4860d13e6 0xe2c44f837b007e 0x19e41bf8a3c86f7))) (q (q (w 0x28c440f8859177e 0x18bc407880d1026 0x178a1bfc6bd0c9a 0x35244df8d35074e) (w 0xdfc52289cf09b2 0x18bc1bd8a050c9a 0x26b42f884171402 0x184c4f485ab0c2e)) (q (w 0xdee01f860d13e6 0x16f41c5cb6f07f1 0x24ec35b837a882f 0x18c4560403f807e) (w 0x28ca20ec63306f7 0x150e36d8421952e 0x295a2bbcb0d0bb9 0x20443df45e386fe)))) (q (q (q (w 0x17742bb88570d0e 0xfba30dc3cd0c9a 0xe9c25943ef80ba 0x18ae29288388c4b) (w 0x9fe2e0827f0b79 0x195e2b186570df5 0xe9c41cc51f18b1 0xe946208598911b)) (q (w 0xd84628489f88ee 0x4cc09b80c691c3 0x24ee35e85dc8267 0xfe24abc2c11581) (w 0x19da4c8c44d08a2 0xd843c149ad8c5e 0x2eec51e49bf86d2 0x124c58c49cf8c9a))) (q (q (w 0x27a63bc824493bb 0x23c201fc03f13f9 0x1a042eb49f3823a 0x280632685dd13fb) (w 0x2b02502c0851a79 0x15642074b0d8ab2 0x2d660a1872c9633 0xf0257dc24115f5)) (q (w 0xe9c5e84c598066 0x2a061d38a8099c7 0x1d4a698c10d0e59 0x113433e4d3b8a42) (w 0x13c68f4d3d88ae 0x2f8e1a18be29a93 0x4cc06383d50991 0x356631a867e9aa7))))) (q (q (q (q (w 0x31061d68c41095d 0x14d63db87e50a69 0x164c22585190f75 0x124c2cb84c51a36) (w 0x103c44683d88fcb 0x1eae06383d98f56 0x1b726adc63b0db9 0xd9c37e46dd8d82)) (q (w 0x357e162867e9abb 0x15ac35e89dd081d 0xd046ad4d618ace 0x1b7619a86dc9ab7) (w 0x358e1d483c905c5 0x13043af80030289 0x146421680e91736 0x35963168c4c8007))) (q (q (w 0x424290853105c5 0x22c438c8af69acf 0x2f8257bc6c712d2 0x114c33b4be186ee) (w 0xe8c2074d698896 0xdbe362836e9ad7 0x1bfc22986c3081d 0x114c29a4d6d8e02)) (q (w 0x114e37f87010d86 0xe7a6b7c6410b9d 0x1921cfc0c70f56 0xc6c37f4d71815e) (w 0x1ee42d6431b8d8a 0x1eea6b9c3c9079a 0x12ba6bac52f0a3e 0x10bc3704d6b9ad6)))) (q (q (q (w 0x13140148d489aef 0x20cc5418a2b095e 0x124c3598bc3106a 0xf3c6b14d4981d2) (w 0x8044534d798746 0x35f609e84c89af7 0x141a6bfc0fd1acd 0x1002283c6ab0cbe)) (q (w 0xfc1394d81803e 0x32e01f80ca84e7 0x2d5a167c03f059d 0xfc5904b57807e) (w 0x2c9e01f8b269643 0x3a5fdc03f17f5 0xfc565400f807e 0x5601f80149597))) (q (q (w 0x223a00cc03f0031 0xfc649488f807e 0x33be01f8cee9927 0x2ac2346c03f0d19) (w 0xfc10a4ab1807e 0x8562148d80807f 0x16626c0c2d51055 0x31c0f6840f084e)) (q (w 0x109e01480e9182e 0x360e07480dd1549 0x34bc6b98b0b0ae1 0x305c26480e108a2) (w 0x2c2e51580e91b06 0x43a6c0c6c11b01 0x13043ac87e701ba 0x130601480e9081e)))))))) (q (q (q (q (q (q (q (w 0x2b026c2c1310fcd 0x28c46198d0f13ba 0x5760ae86e09b0f 0x35fc259498b9316) (w 0x362e0fc88d09b13 0x1bc422282970c8d 0x643fe4d8d8372 0x1b1c6c64d8f801e)) (q (w 0x28c44c54d8d86a6 0x262e31786b3106a 0x28ca6c8c0f70511 0x29b43f34d939506) (w 0x337c48187e294db 0x1acc41e8a910722 0x85c10982f28fc7 0xc2618487fc9b2b))) (q (q (w 0x33e45ee832f10c9 0x30dc2b84865845e 0x9ca281c6810a06 0xb644884d9786ee) (w 0x89c6054d998d2a 0x33e417b8a9b0dde 0x33340e84d9b8d8e 0x222a666c14d0172)) (q (w 0x222a082c943020a 0x367e1868d9d862e 0x10261acc3518fd 0xcf43704da18136) (w 0x3696186888a9b47 0x25aa6d3c0fd018d 0x3392432c97510ca 0x25da672c22f0c2a)))) (q (q (q (w 0x18cc33f4da9861a 0x262c4324dab8586 0x28c414480f7124e 0x20d454184af0742) (w 0x21ba432c4930d66 0xc34432498b8112 0x36b6186897490cb 0x182c1f2486590ca)) (q (w 0x219643288fc9b5f 0x285c478814d0ff9 0x43c1a98d8b01b6 0x3dc0af82e11162) (w 0x28944b64db191a2 0x21aa6d9c3c707aa 0x4c46848db58906 0x109c2378db30992))) (q (q (w 0x36c40f680fd19be 0x12a44688963011e 0x57c17086b1097e 0x20cc51580f70b16) (w 0xa41d0883d1522 0x124c5198289095e 0xc3435988351506 0xeb46948757005e)) (q (w 0x15846cf80e910ca 0x2a0c25785590aba 0x36c624986b3106a 0x1f8a6d9c3cf0991) (w 0x33e41a988b103da 0x36c4017830d12d6 0x3dc54184af0052 0x15643598289106a))))) (q (q (q (q (w 0x1f8e43284930aba 0x36c64b484f31609 0x36c26dbc4f3116d 0x367c2d987e3061a) (w 0x36ee2d585c09b73 0x12962498db90949 0x36646dcc37717d9 0x33e41798b270d2a)) (q (w 0x36446dec22f1b2a 0x249c4b4896b0e32 0x19940e84dbf92ee 0x9cc35583750e22) (w 0xddc0c44dc197f6 0x2f7437385ce8313 0x370e1178cf91b7a 0x1f8c252830d1b7d))) (q (q (w 0x191a252c8650aae 0x6e4378809f0142 0x1aac1bb8ca28fc7 0x5c00687fc90cb) (w 0x9cc05187fc9947 0x6e40da81830302 0xf7c6cb4ca39946 0x6246e043df8e2a)) (q (w 0x37060a18db29b7f 0x35ee5718d7b1179 0x217a252c4a511f9 0x218242fc1f903fe) (w 0x217e42f88a70406 0x22c2430c30d1b15 0x37164308d8b861a 0x36366c68cf9005d)))) (q (q (q (w 0x158407b8dc506a6 0x145c6cf8dad1b16 0x371625285270a4a 0x73c15680bd0059) (w 0x6ac04d83770176 0x8b450b804116ae 0x5343fa800d010a 0x4740fc88f10292)) (q (w 0x2ee472893f118e 0xd4c08e88611b19 0xe846cf80bb1b16 0x12fc2548dc50966) (w 0x145c2ab86b10926 0x149c29285610b16 0x129435988351506 0x6ae574883a8177))) (q (q (w 0x1ed42648bb507fd 0x1134419883d1456 0x15c44b186b308a2 0x25d408e852f09e6) (w 0x13f42498af71162 0x234410080e9094a 0x218605d8d9f12d2 0x1bac31681ab0d65)) (q (w 0x1b1c38c844d08ae 0x14cc29889750ae2 0x13f428b896910c2 0xc3407480bb094a) (w 0x11360c48b268357 0x2ec27ec30d12d1 0x25ac3998c4c90c3 0x1c52472ccf905ee)))))) (q (q (q (q (q (w 0x214406b8697056e 0x2d5c01f82c70cbe 0x5ac4728349069e 0x11bc24083f310d6) (w 0x474279896311e6 0xade35583c7040a 0x239667c8b0511c9 0x196c30589ad12d5)) (q (w 0x2d5c01f829b18d6 0xadc4728349069e 0xf1c08e84f311e6 0x4c426487e712da) (w 0x249c27989630926 0x20cc5158835144e 0xade359883b104a 0x1ff44af88f912d5))) (q (q (w 0x214044807b10d6 0x20ec41282b702e2 0x81427989630d66 0xade49388b1023a) (w 0x36ba472c62f0b85 0xc3415b49ad845e 0x14cc2978569103a 0x6ac43085570ada)) (q (w 0xade25280e91b3e 0x2104574c4f312c5 0x36f4179896b0436 0xaac4a24bb58e32) (w 0x91c21b8259002a 0x35fc56a44cd899a 0x36c410d813f0b56 0x36f41798bb512d6)))) (q (q (q (w 0x249c2b680e90926 0x1aac4b68d9915ee 0x145c551834b1222 0x1c642ab81bb094a) (w 0x169c03d84cc928b 0xbb40b687fd0316 0x1a4c4a281130242 0x1bac1a58b271222)) (q (w 0x2bdc38c8aa30326 0x249c47989750d8e 0x2ec25285170aae 0x21840d581bb1b3e) (w 0x33a05dc30d056e 0x6e40e282cf058e 0x33a0c5c09b0366 0xc344a141ab8166))) (q (q (w 0x328a05dc0bb038b 0x9ca15bc8f3059e 0x6d404f81838306 0x2ea252c2cf0372) (w 0x2ee18689770626 0xbdc34d822f0fc5 0x29a266c35305e2 0x89c3f186f1088a)) (q (w 0x33e40dc82f70d36 0xd4c08e8a17196a 0x21860868d828fc7 0x12c42c981ed1a91) (w 0x75447849458926 0x2a0c1898944976b 0x1acc41e8a91106a 0x80c6da8596928b))))) (q (q (q (q (w 0x1ac425f89f303aa 0x4c425489430b16 0x27ca626c9271162 0x2dc0324ca383f2) (w 0x5400d4d8b848e 0x313200dc00f0032 0x1acc41e8a91061a 0x57c4a285271786)) (q (w 0x28ba626c0bb1b3e 0xc4c6264d8d83ea 0x15462a8888a989b 0x1bba558c1811561) (w 0x49c40d4daf964e 0xdc26d8c87f022e 0x10bc35f8d630c5e 0x4241a186e10dbe))) (q (q (w 0x12c425780dd1a92 0x28c4541815f01d2 0x28ac262804f106a 0x2f0c24986b31066) (w 0x2b8c66e8968885f 0x12a449988bd13e6 0x349a499c6b1097e 0x100410281710902)) (q (w 0x249c27989631162 0x3dc2568d1f003e 0x14cc027815f01d2 0x182c2f249f38262) (w 0x2f745ab86ab0cbe 0xf341178cf912da 0x13cc4b18b051162 0x337649388f3078e)))) (q (q (q (w 0x12cc66e811d1161 0x27ce299849313e6 0x21443b895f1061 0x27ca418c07b0112) (w 0x2a0c0988933061a 0x131441e87b5106a 0x124c35988331456 0x71421785331786)) (q (w 0x2f7430585cc885f 0x2c141e6822f12da 0x1314499c3a112c6 0x20cc5418a2b095e) (w 0x13cc24986b3106a 0x237a4f9c9271b22 0x366a66ec8d71466 0x1c642be8201089a))) (q (q (w 0xc344f9444d9b2a 0x2ec6268d9f09fa 0x24cc6c441c5838a 0x2a0c51584c50792) (w 0x234441a8833027e 0x2bdc4b1844d0d66 0x3a424984f312ea 0x13f45e18131005e)) (q (w 0x2ec626842f038a 0x2e9c262444d9b3e 0xab403283c70d66 0x1ff403d824704b2) (w 0x25d455182ed164e 0x23cc22681130242 0x124c0178bc30262 0x10bc0e284fd0a2e))))))) (q (q (q (q (q (q (w 0xc3405d8c4d1b3e 0xf246bc8d888177 0x250a0e2c5210926 0x2a205dc30d0176) (w 0x2a6020863f0c82 0x2ea217c0151b1d 0x103a05dcda90626 0x301468d81330896)) (q (w 0x157c0b081030b2e 0x18b42df444d8726 0x29c34d8ab29267 0x6e417884cd044e) (w 0x2caa053ca1705ee 0x3a266c5cb065e 0x31c6b540a5814a 0x5340b849f39afe))) (q (q (w 0x5245584ab380f6 0x42407e89f29563 0x2bde31685c293e7 0x2cae123807b04b1) (w 0x9125d3c3a91a55 0x40c0634c058efe 0x151c0534c4d81f2 0x2f742664d1b86a6)) (q (w 0x195437e44cd85ee 0x12b46878d87137e 0x27743dc8a471462 0x2ba44b44d0f8d7a) (w 0xcbc2d9835695d3 0x1ff400e8a171616 0x23444588ab31562 0x35ec0af855711e6)))) (q (q (q (w 0x132457487e7079e 0x159c35e8a2b1462 0x43a1abc55f0ade 0xd5c06e81450002) (w 0x343c25785170a66 0xbc54188330926 0x27742b585670ade 0x35843af87590d7a)) (q (w 0x20d46cf815f01d2 0x1332000c0bb0d66 0x2c144b6822f0c16 0xd5e24983f10fce) (w 0x2ba2266c0850fc1 0x1204418435786ae 0x1d6603383a707fe 0x235c3f080171561))) (q (q (w 0x21403d87591b6e 0x130c47884f302e2 0x145c6bd83570262 0x414484b317d2) (w 0x124c25f84a90d7a 0x20d45188a830d62 0x20f43da88331456 0x15bc2af85570d66)) (q (w 0x66cf802f0176 0x13e44588d1b12e9 0x1ac425f84a907e2 0xff21abcd7b15d2) (w 0x28ac1e784c9008a 0x2ba441e87b51066 0x124c25683571afe 0x15ac2b7855f0d66))))) (q (q (q (q (w 0x367c074802f0176 0x1bdc15147598002 0x384264882b07e6 0x16b43aa810f01ba) (w 0xe9c3dc87290982 0x20944198a2b0746 0x3a42b585671076 0xa40008d9f02be)) (q (w 0x20d45418759095e 0x2ba424980bb0d66 0x66cf80bb0abe 0x2344684848110d5) (w 0x1324098804507fe 0x20cc51589f31af2 0x159c2b7883d0f6a 0x367c074802f0ad6))) (q (q (w 0x20d45418759095e 0x3f424980bb0d66 0x2ec2af8ae90002 0x36144b640019b3e) (w 0x1734042860b02e2 0x8bc4af8bdd0ffa 0x234458282011566 0xe8424983f112d2)) (q (w 0x124c00084b315d2 0x20cc51588351506 0x2ec2b7855f0d66 0x28f2000c02f1b3e) (w 0x962070c7bf0d02 0x972260cb270556 0x90a2d6c24b0c16 0x1a042ed8a3d06d2)))) (q (q (q (w 0x25b41e68c7f0c9a 0x8bc021807b0b5a 0x20341f88b050ffa 0x4840898833148e) (w 0x2a0c24980f70966 0x2ba437bc6b3106a 0x12cc21687b90efa 0x124c00080f70512)) (q (w 0x157c35988351506 0xbc05d856b0ace 0x1f82000cd9f01d2 0xc3400047559566) (w 0x1d746ba8b1c8003 0x1af45e3814506d2 0x291c61f883517ea 0x124c262804f0726))) (q (q (w 0x2f0c35988331456 0x4241ab47598176 0x13c1c9802f154a 0x2f0c06e8759098a) (w 0x20cc51584931996 0x40af80bb0d66 0x347c10a845286af 0x1b0c5d389f3095e)) (q (w 0x2a0c1ab82b306d6 0x20f43da8a47106a 0x1d64262804f0726 0x124c6658bc301ba) (w 0x2ec35988331456 0x13e210ac00102be 0x12fc25482150b16 0x1ff210ac3f10d62)))))) (q (q (q (q (q (w 0x8040b88ab3010a 0x4c455280db11a2 0x714229435782be 0xd5c5fa836b0276) (w 0x716027839312d2 0x7142c58bb50b2d 0x12cc21683a907e6 0x12fc25482150512)) (q (w 0x291c41a8a830d62 0x124c262883d1522 0x4c435988331456 0xbc05d80011786) (w 0x22c469d8778838b 0x20cc5158ccb0dee 0x12cc144842d023a 0x20d4541849301ee))) (q (q (w 0x13141c980bb0d66 0x1acc24988331456 0xd5e39388b0842b 0xbc00082150389) (w 0x51210acae9038b 0x112c3ae8d2f19ae 0x23c40ea85970fca 0x162c4a285230a32)) (q (w 0x12fc25480dd042a 0x291c41e8a910d62 0x131402783930262 0x1acc4198a2b0926) (w 0x57c05d80011786 0x1f5206ec1c5005e 0x2b341b486f90486 0xc07185ab0fbe)))) (q (q (q (w 0x1dec6978cd7028a 0x165c3f2844b0eba 0x162c28c88f103aa 0xa24259842d15d2) (w 0x1ac425f84a901ba 0x2a4440688351506 0xe4c0988a47107a 0x28ac24984c5009e)) (q (w 0x45e186b31066 0x714017815f0176 0x4741ab8ae88003 0x20f454881c50002) (w 0x66ce80bb0d66 0x289c54185ab1881 0x2ee11783e48007 0xc344a1830d0001))) (q (q (w 0x92412582b68003 0x42c6bd817081bb 0xc4c00040e381ee 0x51618a881a8003) (w 0x13120e2c6550cf1 0x1f8210ac3cd1752 0x25bc000424380f6 0x29f45f74001861a)) (q (w 0x119c2f542898fce 0x2e5c2f342b78c1a 0x228218ac60d0bd6 0x1f9a1abc8c50202) (w 0x254c4808a5914fa 0x184c68a436987e2 0xfce5b0867c87cb 0x112e46481011149))))) (q (q (q (q (w 0x114e4f687130b81 0x119e45e8101112d 0x131237bca7d14ad 0x12ac5488a1d089a) (w 0x78c63d444d8926 0x28cc54b8ba08df3 0x1c9c2938c848eb3 0xbb4260475d8926)) (q (w 0x1af41a18b328983 0xe9c03887b08ebf 0x19543298cd480e3 0x176a3bec6810d86) (w 0x176e3268d350f22 0x6c23c8c665039d 0x1c5c53840a38146 0x15e02b825e8fcb))) (q (q (w 0x251634085a91531 0x1f1c52b49dd8bb2 0x29c630683dc8f8f 0x177437d851312a5) (w 0x23e45288bbe8a27 0x27d237dc2c710f6 0x29f611e82490512 0xcbc5ab86fb04b2)) (q (w 0x265c1168a17010a 0x4c448d8149029a 0x2a9618588a09533 0x10842684ab19532) (w 0x2312574c3430a66 0x124c4d78ae91562 0x25cc50d88e30d7a 0x13cc5524ab18002)))) (q (q (q (w 0x2ac400089731617 0x5240a689969563 0x2cce2998758963b 0x2874255885b153d) (w 0x277a5d4c55f172f 0x25cc0988ba91562 0x19c3d84ab18002 0x474684817110f6)) (q (w 0x26bc1d38aa50f63 0x450d88e303fa 0x2ed600089731616 0x2ea409c8ca31141) (w 0x12fc2548bb513be 0x44b98a1b11c6 0x1c9c4ef4ab19562 0x26bc42684f31522))) (q (q (w 0x1d7c57486df06ae 0x2ac446283430a66 0x2ac635e80010926 0xa2411e86191a89) (w 0x285c5ab886513ea 0x246c54c8b1d0d76 0xa264d781310b66 0x2a66243848b10d9)) (q (w 0x124c2be82891549 0xa260008a0912e6 0x96447c808910f5 0x2a4c425821b104a) (w 0xf6237dcbbf0df6 0x1f9c12284510efe 0xc0c2648a1d1b82 0x202439f8a2b15ba))))))))) (q (q (q (q (q (q (q (q (w 0x1a042de880b1002 0x202e1d384930d0a 0x14bc4058a7d0df5 0x2d5c14d862f049a) (w 0x448d8493065e 0x19e41938b948df7 0xa6c1608273142a 0x202c32d8cba864f)) (q (w 0x155c2b4881d064e 0x6d42648a1d08a2 0x14bc51588211096 0x200451387cd0a2e) (w 0x210431788e51442 0x2ab417b821b044e 0x47410283650df6 0x124c144815711c6))) (q (q (w 0x12fc48d897301d2 0x26bc1d381311412 0x285419641b58002 0x197c631428984e6) (w 0x924355860f10ca 0x25cc58581b4864f 0x32d20dac0011562 0x5041b282db0df6)) (q (w 0x21403d88e3132e 0x47410281710f62 0x26bc55283a70002 0x3a40da8b0b0002) (w 0x23a20dac00112e6 0x12a427c432d83ea 0xabc0164451897e 0xe843888041056a)))) (q (q (q (w 0x141450e84af0aae 0x1b8442188491456 0x2d5c1bb87230c5e 0x2c741168a17065e) (w 0x246c249811d011e 0x4c44ef85250da6 0x1be22b4c001154a 0x15a447186f98ac2)) (q (w 0x44ef85250926 0x114400089730262 0x12a46518aa488a3 0x114400084bf12e6) (w 0x15a60a086f888a3 0x25cc249845111c6 0x6d400089df0a4a 0x6d60008ab11412))) (q (q (w 0x1cd2228c58b14d1 0x124c14646fb8a06 0x14cc1a18aa514c6 0x6d44b98001118a) (w 0x14cc3de428d8002 0x27d23d8c34303da 0xe842138a2507aa 0x178425783c701fa)) (q (w 0x28ac2828a910992 0x210c424884d08de 0x2dcc1a186e10c86 0x14cc2498c7b0aba) (w 0x23c0af862f03da 0xa344ef87b1135e 0x25cc0da8aa5118a 0x7fc04547b18002))))) (q (q (q (q (w 0x120c282887b178a 0x18bc37086431092 0x12fc25487b10262 0x277c0f685330926) (w 0x2a944628343051a 0x1ec60008973036a 0x7b43d8874b11c5 0x231429989730926)) (q (w 0x414689df036a 0xa363f18aa4836b 0x1d2e0ea8001140e 0x33c016848b0155) (w 0x2cc163824901ae 0xfa016cb2706a2 0x1b2c4bf82ef044e 0x195412246cb8d36))) (q (q (w 0x1a2434083030dfa 0x1b2c378862d0b7a 0x1eec1b3877b005a 0x26441e389f50ae2) (w 0x37042648a1d0fce 0x28ac52387b30f9a 0x1f3c3e287cb0e7e 0x246c24983a70966)) (q (w 0x1a2600089df0376 0x21ec450808914c6 0x14c429081e903ca 0x7543a588c50336) (w 0x145c00089df140e 0x281c0fe828c8337 0x12ca0fec51713be 0x110c5418dc113e6)))) (q (q (q (w 0x124c3cb87991456 0x18643138840851b 0x16cc48d802d13ea 0x21ec0448627935e) (w 0x1d2e10082bf058a 0xa361b3828d0719 0x22d437584370b4d 0x1ec636387190afa)) (q (w 0x2314197874b0519 0x301a3a5c9af074e 0x20940618ac1054e 0x1f143e587510886) (w 0xccc0cf84b30f9e 0xb14146819d067e 0x148429884930902 0xbdc1168b1c8187))) (q (q (w 0x1a220cfcd09033b 0x21ec0cf808901ee 0x26bc1d3874b0186 0x282446285210a62) (w 0x277c28b82010f62 0x277c27980010b66 0x66c0fe8aa50002 0x9820cdc001140e)) (q (w 0xb417682c70c32 0x167c0a341fd964e 0x51a344c2c71596 0x33c2ce848b1a02) (w 0x2bc0fe868901ae 0x1ec40898121132e 0x1f8c48d80891a12 0x265a0fec4f30402)))))) (q (q (q (q (q (w 0x44c09082ed19ce 0x30c504459d82e2 0x7f443d81e90f62 0x13cc46289af074e) (w 0x4e445082010fc6 0x3a428b819b0262 0x277c50385b312e6 0xb1c313419b8002)) (q (w 0x4841f8819f164e 0x2240fe8b1d08a2 0x1f8c0af85b31236 0x19541bd44518402) (w 0x19fc19f83330ace 0x20941c68a1d180e 0x1f2c3cf8a2b0886 0x28cc24087cf0f8a))) (q (q (w 0xd9c16281e90926 0x2314504887b06f7 0x3a43f187b108a2 0x298c10085b312e6) (w 0xd9c50444518002 0xcbc593838d0a0e 0x1c6454d46279236 0x18b4313837b1412)) (q (w 0x7a416284810cfe 0x1f2c41287cf0f3e 0x1f9c4fa8a1d0aae 0x124c51987c51456) (w 0xd40cf437b8002 0x2240168487016a 0x2314436837b10f6 0x11442a385390a8a)))) (q (q (q (w 0x25cc07487e713ea 0x1f1451582011236 0x124c0008a631466 0x11462a387e286f7) (w 0x44c0908ccd132d 0x27d436586f08c4f 0x1934197862d078e 0x301c1c6867f07f2)) (q (w 0xd9c0f482c50902 0x1ec40fe8a0910f6 0x11444628a6312e6 0x19c5ed41fd8402) (w 0x189c684817110f6 0x14e42a2886d0af6 0xdec098845103fa 0x1e7c52387b3104a))) (q (q (w 0x28cc3e787c50f96 0x124c1008a63074e 0x44ef8a070b66 0x44b98aa50336) (w 0x328c50b8b1c8337 0x11f454541fd86a6 0xd741c6437b9466 0x18cc318879f1582)) (q (w 0xb142cc8b630fee 0x102c13044518906 0x2c742448485045a 0x2cc16381d101ae) (w 0xa6c1bb845110f6 0x162c48d832f164e 0xb2406b440b811e 0xddc1ba846f04e6))))) (q (q (q (q (w 0x2bc3f681d10b32 0x12c44cb8b1d1506 0x67c07b81130242 0x1bc43168cd110f6) (w 0x23c363891b0816 0x11420cfc37b135e 0x1bc41978b270536 0x7fc43d8cd10c5a)) (q (w 0x67e363891b033e 0xa6c0ff845110f5 0x246c1978b270816 0x6760ce88f08817) (w 0x120c43d80af0069 0x2a0c3f6859908de 0x44c09084b1132e 0x12fc254819d01ee))) (q (q (w 0xf7a01ac58b0926 0x192c17b8aad044e 0x2094258867d01ee 0x16643f687f11506) (w 0x7fc43d8483058a 0x23c0cf840b006a 0x2824363837b135e 0x155c2af85590aba)) (q (w 0x149c48d849318f6 0x162c0fe88c503da 0xf7e00084a9097e 0x2dec3f680031ad9) (w 0x1c9c31e855f0b6a 0x7b4293849306ce 0x11462c0886c8817 0x2a0c5138c411ad9)))) (q (q (q (w 0x4243f68681018e 0x157c2da8b7b0dfe 0xd9c3ae87270c7a 0x12160f685270926) (w 0x7440e48581031d 0x23c42ce8113055a 0xd7453d418f86ee 0x1cc439687831a52)) (q (w 0x334425a86330c62 0x7fc43d8483058a 0x2c9c1a5829b031e 0x26bc047891b065e) (w 0x231429381ed06f6 0x12a425f858b03fa 0x67a0c7c0010926 0x1fb42c985570aba))) (q (q (w 0x3dc258866d1506 0x26bc047819d006a 0x231429381ed06f6 0x12a425f858b03fa) (w 0x362a01ac0010926 0x1b241398997078e 0x89c11682d905b6 0x1cb417b82f11a52)) (q (w 0x2f4425883af01ee 0x166431887ed1506 0x7fc43d848319a2 0x26bc047818f006a) (w 0x50c2428a0906f6 0x7b41ef8131027a 0x12a40fe88c50a4e 0x448d8493097e))))))) (q (q (q (q (q (q (w 0x3a40cd8aa50b16 0xd60008a0712e6 0x1c04161845902ed 0x216c1c681c1037a) (w 0x1f6c255879f0ede 0x63e0eb856f143a 0x27d40b68ca91081 0x141c6cc85a714ca)) (q (w 0x1c644b988e30282 0x1db4532419b93be 0x22d421b819b0aae 0x1b1c38c819b8dd6) (w 0x145c298818f1412 0xd940a085b301d2 0xa6c19789df12e6 0x23140eb891b164e))) (q (q (w 0x1f4a0cec8e306a6 0x28741d6863104a6 0x66a0cfc56f031e 0x25cc47181410b66) (w 0x66e4ef87190d8e 0x7062498a6d1465 0x15e428389f514ca 0x66c29c854510da)) (q (w 0x75c0ce819f1412 0x2c9c1a9829b118a 0x50448d80e9065e 0x25cc47189df06ca) (w 0xcfc0c7419b8002 0x19546208ac10a6a 0x1c0434084ff0ca6 0x289c42d82b306de)))) (q (q (q (w 0x28743e984ab1506 0x145c5518a090ade 0x44ef8a070926 0x1c0410d877c833b) (w 0x216c17b82b306de 0x1f4c25580f7144e 0x67e2b78a1d15e2 0x191c2bc826d1221)) (q (w 0x2de429c854510da 0x282438c8aa31536 0x16cc074819d033e 0x238c1b28141140e) (w 0x67600089df12e6 0x281c0ce819b1549 0x66e0008973006a 0xd4c08e8203014d))) (q (q (w 0x120c43d8aa5033b 0x149c3f588c50d6a 0x287463d8a2b0a2e 0x5040cd856103c6) (w 0x25cc249803511c6 0x2e6a01ac001140e 0x194c32a8303180a 0x66e3808b39159a)) (q (w 0xc0a01ac1b50069 0x35cc12287df0f1e 0x67e6e084c90fce 0x1f7c42d8d350f81) (w 0x1dec0cf87d30956 0x15ac5cb419f8d7a 0x124c1b3819f1aea 0x9620cfc51f0a5e))))) (q (q (q (q (w 0x1c5404282b5055e 0x6d65598377132e 0xf1c4fa824910a1 0x246c2498a4f0fce) (w 0x20c41638258855b 0xace4f5822f10f6 0x8f415981df05b9 0x1e7c39f83650606)) (q (w 0xab615683df8fb6 0xab4471857d0369 0xa6c0cf82ad9412 0xd3c34a82d10d36) (w 0x2f741978b570692 0x4744d782f705e6 0x246c4af820509e6 0x14cc46289eb045e))) (q (q (w 0x277c4b980e9154a 0xe5c4f4419f8002 0x20ac1818dc10fce 0x213c421873f1456) (w 0xab435e836709a2 0xa6c34a82d10d36 0xd3c4d782f317ba 0x13cc08e8b570692)) (q (w 0x8bc48d8493040a 0xab619789eb12be 0x37041cbc56713e5 0x28ac22181950a0a) (w 0x424421884914c6 0x124c35e875f09a2 0x984305824e832b 0xd64042828704b2)))) (q (q (q (w 0x1a5416c8997036a 0x8bc17988ef1566 0x1ec2d6445992be 0x4843e4899713ea) (w 0x298c2be845901ee 0x11664af822f0402 0x1cdc25ac7d30fcd 0x182c1d089af13ea)) (q (w 0xa542e585cf0c2a 0xbcc5ee82d906b2 0xcbc369822f0926 0xb04219817689ff) (w 0x68c0d086e10586 0x1e7c3b4884d071a 0x2bc43e78add0ada 0x75c27f80f7178a))) (q (q (w 0x282422c88e306ca 0xcbc15688c5032a 0x1b4c4b980e90926 0x2f644d7417793d6) (w 0x1b844fa862d0f92 0xd0c03d884d0b5a 0x2f14462899715ba 0x33e407b811d0242)) (q (w 0x8bc249895f02ee 0x25cc0cf8aa513d6 0x265a0bbc00113be 0x6565598171010a) (w 0x140c5d3842b07f1 0x1a0435f87bf08ae 0xd0c1e686df0dc2 0x16b44fa83cd098a)))))) (q (q (q (q (q (w 0x28ac40687b3109a 0x2b74299875f00f6 0x23144cb87c50f96 0x3dc08e8121178a) (w 0x804531895f032a 0x4f40a188e31142 0x5dc09881410272 0x25cc074849313be)) (q (w 0x5de00089eb045e 0x13e443683b519c9 0x7e40da85870b02 0x246c17b8b5712be) (w 0x474179869b0d2a 0x13fc17b419f845e 0xafc1c641b5845e 0x37c560826106c6))) (q (q (w 0xce437084330506 0x1fb442688d50b32 0x2b7403d879f0ed2 0x2f144cb87cf1506) (w 0x15740da80f70242 0xd0c0f68b7318f6 0x12a44af819f118a 0x238c2c5822f097e)) (q (w 0x2a9424985250df2 0x1cda0cfcba91412 0x16642e787ed0742 0x21ec1ac8483052a) (w 0xbcc5ee8d0905b2 0x1494369822f05ee 0x5fc2ae8a7e836b 0x1e1c36f86e10866)))) (q (q (q (w 0x1fb442688d50342 0x1f3c5418add0ed2 0x6d407b8bc50cda 0x328c462834303da) (w 0x4e409e88e31142 0x14940cf81310282 0x124c25481770b16 0x27ac25f897301d2)) (q (w 0x27ca0bbc001006a 0x1e460d417f9b82 0x110c1e48934833f 0xbdc08e8aa48343) (w 0x264c4fa41b586a6 0x21ec159802d047a 0x298c100891b164e 0xe8405485ce805b))) (q (q (w 0xb406081e90186 0x298c0ca8b1d010a 0x257c0da88c50402 0x27ac1178bdd05ee) (w 0x63c47140a98002 0xcbc593829b0152 0x14c41b3891b05ee 0x27ac11781b5118a)) (q (w 0x19345dd40a98002 0x204c42d89ce8183 0x1f9c1e687d70956 0x1ec2d689f514c6) (w 0x124c0548121132e 0x27ac4af8a07045e 0x12c2054c3670002 0x2a0c50e8dc1072e))))) (q (q (q (q (w 0x1e5c3cc8a2b0886 0xb40f482c5071a 0x298c0ca8b1d010a 0x6d446284930402) (w 0xbdc197836712be 0x2872016c9eb045e 0xb4471856f07be 0xbcc1978b2705a2)) (q (w 0x27ac117891b05ee 0x298c3f389f4805b 0x1f1403d8a2b0b5a 0x3dc09084b1132e) (w 0x8bc24980a9005a 0x44f5895f140e 0x151431f8c72805b 0x36f42bc857310da))) (q (q (w 0x2a638c822f05e6 0x223c12c84c1125d 0x1bac593863f048e 0x1c64363822f1546) (w 0x145c3e48a648187 0x1ec2d689f50186 0x2a407b8121132e 0x25cc074802d1412)) (q (w 0x162c503822f1236 0x2a9400089eb12be 0x201a016c00112e6 0x37c54540a986a6) (w 0x1b9c1d085cb095e 0xbdc5ee8dbd1b86 0x8bc05488c50a4e 0x305432082728187)))) (q (q (q (w 0x362c4d78b2717b2 0x13244fa83c7079a 0x1f1403d8a2b0b5a 0x4842588997163a) (w 0x8bc48d849301ee 0x30c504418f92be 0x7b463d85570abe 0x149c0ec88e3031e)) (q (w 0x8bc24980a9118a 0x30c0008aa48187 0x27ac4b9802d13be 0x742016c001140e) (w 0x362c26083eb08ca 0x30e5938247016e 0x2dc12c82ab03a1 0x19042cf8273048e))) (q (q (w 0x21b20c7c6f10dde 0x14e42a2859b0c4e 0x3054177869b031e 0x265c03d85ad0186) (w 0x13cc10081950242 0x8bc054895f1236 0x173c5418b808187 0x33442cc862d0fda)) (q (w 0x2f74684887b0906 0x2a446281ed0a4e 0x1b8c139418f845e 0x2c9c2d48c15032b) (w 0x97411e82470bb2 0x16644fa84c301be 0x20343f685ad0b26 0x265c3e28a8300f6)))))))) (q (q (q (q (q (w 0x63c07b81210962 0x257c48d849303da 0x4c406189df0a4e 0x8bc05488c5097e) (w 0x4e447188a10002 0x5dc503802d0282 0x44b9803513d6 0xd630788d2805b)) (q (w 0x2c9c60a8bd70329 0x30e12e82610552 0x37e117808f0c2a 0x36e20bbc13d174d) (w 0xbdc1798b270d2a 0x6560a487fc831f 0x25c20dac4210dbd 0x28cc3ac87cb0d02))) (q (q (w 0xa0e29981d98c5e 0x35fa156c2db0999 0x28cc2598dc10542 0x204c54184ab10b2) (w 0x193452b880f102a 0xb2159c367079a 0x18ec31c439789ea 0x93414d86bf0d82)) (q (w 0xbdc1978b57036a 0x2d545d043df823a 0x1f3442685b30e66 0x149451987cb15ba) (w 0x25d44b18b0512d2 0xfae1cb85b30926 0x183451587e713b1 0x1c7c5df86b91086)))) (q (q (q (w 0x20b404281710262 0x149457188dd1566 0xbdc1978493036a 0x47417982db0d2a) (w 0x1b7c5248a9e8843 0x10844d285250abe 0x1bd408e82f7065e 0x5e2210ca1b0d7a)) (q (w 0xcbc54941798a4a 0x2374559882d0806 0x1af408e817915c6 0x10ce116821b1436) (w 0xcbc43781f50f19 0x4c43f084031a12 0x14942af8ba91566 0x10cc46b89a503f2))) (q (q (w 0x1af450d8421045a 0xb408e83eb072e 0x183432f81a68843 0x20ac52786fa8867) (w 0x115e4008a2b101a 0x27642d583cd0b7a 0x18bc126852f0866 0x11661d3849313c6)) (q (w 0x33041ef87af0ed5 0x124c1d384590a4a 0xbdc5ab832f17ba 0x47417982d11b2a) (w 0x192c1bb871487bf 0x19e446b85570983 0x340c16186f9143a 0x31042df80271582))))) (q (q (q (q (w 0x209450886bf0962 0x20ac6c085050fb2 0x210c424884b1456 0x1e244d486e10b56) (w 0x26cc4d284330a4a 0xb4434d829b07be 0xbcc1978b570d2a 0x3a424982f717ba)) (q (w 0x4746ca81930b66 0x10cc4ec43df805a 0xb6441582730b56 0xcbc17882d10d3e) (w 0x97a266cd951526 0x18341248089058e 0x116447c85b110ea 0x4746ca85b316ae))) (q (q (w 0xb6422c827289ff 0x1b6427f82f10d3e 0x289c41084cd0d0a 0x278c51088e51002) (w 0xe9c08e8d950926 0x158446b44599932 0x10cc50e8b570512 0xebc4d485a91a06)) (q (w 0x1f642578ab50b7e 0x2e845a588490a0a 0x1f4c29281930926 0x7e455944cd984a) (w 0xb6c2b087e111ae 0xcbc68182f1143a 0x12c425786e1075e 0x20243e68add1096)))) (q (q (q (w 0x1f4c26686810b7e 0x26942928789184a 0x89c11684591366 0x365421083df0436) (w 0x3a42498193023a 0xfac1cb85b3005a 0x5e459988bc87bf 0x5c2210c6bd0926)) (q (w 0xab61798ab3055a 0x4f422cc1430909 0x108445b89a51752 0xa0c45e442181d2) (w 0x124c0ec4283874e 0xa0c0ecc3a70a4a 0x262c13042838926 0x9cc52982870906))) (q (q (w 0x183448784330c96 0x210c41585ab1352 0x31a266c32f0dc2 0x13fe508840f15f6) (w 0x19e413a847512ad 0x10cc32582730cee 0x13fc4d4860d121e 0xeb426686bf0d82)) (q (w 0x1784257810901fa 0x28ac4068505104a 0x1b8442188491096 0xbcc19782d105b2) (w 0x124c6ca82f717ba 0x9d62d987890a4e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,126034354081518715711144013),(3,1769950938648330244),(5,117658348609669),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,981897982155915292),(21,572010483016966175),(22,614072969614363113974894600244),(23,168),(24,5903665252851260727429),(26,8523301078498653831303),(31,1040433780048076967),(35,1324087980348203017),(37,136899465904182),(43,574468863360725217921069293734),(56,4612140928723895656465),(69,5030592243528567605032049909596305),(72,1121523314164293729),(73,1445708812874547232),(76,15089778950056423038980),(81,56825896815999337094086789),(82,981897979001675909),(83,626464157735272239870382416020),(84,1139510222534189209),(93,8560329707622390735017),(94,113260906021007),(96,13208440781555660283974),(97,626467786025364097802358243464),(99,1842008532686258180),(100,67102393548584484380786833),(101,76171514145718916993065096),(102,123151745196057),(110,42041521148061108579830053115740192822),(111,76473007604734096521314457),(112,7748766872050519959116362096910398),(113,378854991757508693059210297365),(114,130869245464505973024653331),(116,67),(117,981886983952621719),(120,8560081976655523029127),(122,968373436358566035),(125,1193490186344906756),(130,810731501515096085),(131,16643981365),(153,15089828501747556081668),(162,5608467797629438206005),(163,76774980683611986398986382),(165,102762421323924269040902169),(169,307042076661112988414421516332),(171,117658348617879),(173,954848893111279751),(174,114854631251345926030852133),(178,5213205741062439599101694346436777),(180,1144051209650290712),(185,13208945174268498165830),(187,144294679154210597713161860815333953298438),(188,38388006895679902000422967),(190,1153058409374793782),(191,31243388768926479236748423293689065651700307828757),(193,6420241645857945133211),(195,2109625640725028670359478737354774),(196,77380661294709194334920854),(197,2821343744180241810753128682455294829202047109),(198,74357129229057803783684231),(199,5192928284427612432706420604133524),(200,1585320401457348681),(202,5866753749204746666038),(203,1819483939358957574),(204,2576175537922770207514964557209624),(205,34896808379662136053107295384403026028093086285830),(206,76472675473262179326828689),(207,435807186105872349752217182343),(208,38387232087388961232199688),(210,38387896215219308503482400),(211,9408961004756541432034),(212,15385134050509878386741),(213,53199193144132843315757192),(215,4686036001307274756144),(218,309521885785499995704404811836),(219,3121495),(223,487301631484059928958990654722889727778820),(224,31133566511758590756855830),(226,13577375654783513657391),(236,37782769240641387813838921),(240,1585320401456848913),(245,9150233644883486449693),(254,344406965935648711051530360587447088390264),(261,15089819494550180372486),(262,12987070831176628568093),(263,12544348973408069525524),(264,14093884496544365551703),(266,257522661479593917990119702536),(268,124804368744580),(270,12876304794493026664514),(273,1315079681447600132),(274,1315106069726666756),(276,13134568226422340083780),(281,99517413433477),(284,37782916774054983438467132),(285,1026919682631049348),(289,60452526669359389095264328),(290,1324114368627269638),(294,309517654545131344502293340220),(295,126455515504774),(296,83571407052824),(297,126034501659974905484714052),(307,32038674285319895036256262),(313,102266259734690),(314,7040620484350708272309920983945744585183757888767494708333330913431052317),(315,20605184100368234344513846969725632540),(319,881501563393400308432514744324),(320,257519336601526065335468851208),(321,554644290318969782012431999049),(324,631406246227570903356657623197),(326,11601851308325673206445833669988459877190582140957),(327,2924887),(331,8744747577974843482260),(332,1121527164602982497),(334,1657381842846081063),(336,14093884489945752133694),(337,61147003097275227364555517762478899266),(342,33234371429234462915678903722073817160),(345,1416241616946128231924046798413863550240350237),(347,5050929127632399317604550258770054),(357,97318457376933),(359,1139514621251829917),(361,16913375373),(363,257522056942897136030431387656),(366,1441185969645813777),(367,102266662445202),(369,262470492037476332790507159556),(388,657599221734514741),(394,628948804666082730350394810534),(397,1720444882952626235),(398,1720444885033402462),(401,12101519022650443767878),(402,12618144956902162448454),(403,77077544396104293640642719),(404,77380661420849021262217422),(405,77380661420850670529659086),(406,1585320401322975249),(412,1711436584052023325),(422,1711437685778645084),(426,1607845547359404112),(427,9150287705672744869909),(436,38218955984923233087388565466427850774),(439,1720444882952609823),(440,247610980104290664207699984388),(445,30528956027997586780135456),(446,140754200355045),(447,13245334270802591015013),(448,1121526065091354820),(453,13171443686975231017028),(455,80273342496835),(459,4563990346198608212891023721537588),(460,887298196832829572),(461,896305396087570564),(462,950348591616016516),(463,31058303734153268415367839008515005775213108445188),(472,314470019275885660304069607472),(473,11953940565911115702276),(480,954875284611965060),(481,1026932878649892996),(482,1026937276964839556),(491,12027664488512367419431),(492,4549814825290597219311190835733957231352758278),(493,14462706768234515324934),(494,140754200363239),(495,23020881108874090800909748790583655154998284296244),(497,29319919527919615061131334),(498,1148554809546907817),(501,2810166150985606777302702351713751309306216500),(502,963883583378350214),(503,1035941177416278159),(505,1589831148581290032),(509,14093884498192760496183),(513,103366241001619),(517,4549524901557023527407818060414191365108719645),(519,15053020595190753755202),(521,923326993851793540),(522,12101532540045925859396),(523,267426484283635819374929559620),(524,932334193106534532),(526,269902968825080357342314709038),(527,986377388634980484),(528,304926234625425858882488357291647461662775),(529,119860593524899),(531,3925075450783719804247219470193143746631188486),(535,119860593524790),(537,9408961000907847622825),(545,1860056470931497033),(547,206716307038281),(549,9371648634557662142485),(550,8701468188776658409987367395074069),(551,136894969708568),(552,77078171589909150117912696),(553,7221161809595945476750652371279908),(555,17928175013345074439986825609962315428675404987020497480245298),(556,1416241617112281756156566641793184340902076434),(557,12654961887705280823366),(558,13422362677),(563,8264843990133075779605),(578,1416241617112281756156566641793184340902035462),(583,13208364209916567248966),(592,124825649627337670324174870),(593,38388006895683750760792096),(594,5131994375935408803559223275454609),(595,981902380739747986),(597,3514711),(602,15348154987922225438742),(608,77078245480477030532505711),(615,109960827248721),(616,1711437685778513980),(618,5192928279894472839715865408880791),(638,15033376864),(639,267918644895784199447479418080907264428498130846236676),(640,1531276106215890964),(642,3449173),(645,38386973832974678278848541),(647,38387453493361538668937248),(649,7748497031952146794153034841309236),(673,309521886043794948981476966473),(680,702645110458204181),(692,3579082729299630284831),(696,2555846082366163931527589801771038),(699,38387896242240905932324934),(708,5152286701149998147341654684778638),(711,1153060604975915181),(714,13577299091390355546160),(726,8523427179288220205191),(728,15436906723),(730,63639366426696328461942222926344003650),(738,8707908164913420738729),(740,9076870068535266394247),(749,38388006927213894478315558),(750,1720444884832018526),(752,12544348966810663755796),(753,4686036001857165107270),(756,1071984270166769830),(758,1148557009912176828),(766,1540353673946349638),(769,206716307021897),(781,38387896246749453831823433),(786,12544240880419607224340),(788,59485062437019034444379789088444694532),(789,54708505568571484302647369),(798,4685909893919564873760),(801,37782916796576829731733536),(802,10200981528),(803,130307430383788),(804,138554371571884),(811,14093884496543895789647),(812,12618036865012607426579),(813,13503584176538181550126),(818,16040902799),(819,139654017433774),(822,29319808824936074953621524),(823,257522661737839327822798422036),(838,574473396168380401240396406920),(846,1022438075987951764),(855,8560329705974398263431),(858,1585320400987488287),(868,29319919527919614859722784),(872,9482747975546707083364),(878,208915598770235),(884,77682818922115706425475220),(891,1544804498089484358),(892,3579082729299630088214),(898,1585320401323032593),(904,1153061708313116862),(905,9298185943824139460677),(914,1751936540138848260),(915,12987079838376353505309),(916,14352044320389790793794),(917,117653515968537),(918,1787965337157812228),(919,1896066026362781716),(920,1823994134176776196),(921,125352715067446),(922,1540282755446382662),(923,15385147558010427047996),(924,8560320698775009263749),(925,1585320401322975264),(926,11400650838089163833364),(927,3547447),(928,3579060210201847570461),(931,3252489),(932,13134644787616139747396),(935,136905774579814),(936,3547409),(937,14499618272979467206722),(938,4056900392826512081655089433968712),(939,3252501),(941,5866771764703841648776),(942,4685909891720541347860),(943,4686035991410394767380),(945,1008926177124515936),(946,9335047910074916995096),(947,115465033918161135642271766),(948,3547421),(949,99135754568063921825587268),(951,3547423),(952,3350817),(953,3252517),(955,3350821),(957,3252519),(959,3350823),(960,9408830389920510238877),(961,1819512527466643500),(962,1842030525603495980),(963,1585335794821480477),(964,1026930674592751688),(965,107598382910851810973032521),(966,37783433305411993916112928),(968,72241804224151581202047130),(969,12080021529),(970,80273342496875),(975,3547457),(976,815235655193903188),(978,3252549),(980,3252551),(981,31058303734153268455932658215818346623107611017220),(985,3481929),(986,3514697),(987,14794766178158820032578),(988,14942340130748496445506),(989,14610298737421724516418),(990,37782658542159797328248864),(991,108202919607636519910301769),(993,92368775725188),(995,1535797298834743366),(996,31133234447846165530722324),(998,3481957),(1000,38387195193896963441631249),(1002,13208364209916567396390),(1004,3449189),(1006,1026900988382969956),(1007,1878068121400131634),(1008,900800198816596040),(1009,76472675473262179528188057),(1010,1148557009912299708),(1011,12618036865013211799574),(1012,954843394345042004),(1017,1121523316177813670),(1018,1134987379439861884),(1020,1143994578694602878),(1021,963850593599782998),(1022,80273342496822),(1023,1035908187637710950),(1025,1544788004811014176),(1026,12581165904211053658180),(1030,3383655),(1032,3449191),(1033,3481959),(1035,12987079838376621506589),(1037,684627416702812184),(1042,3481969),(1043,138001327235220),(1045,1860053722890649650),(1046,1008886589873487968),(1047,810728206269186100),(1048,6678482547141717557264),(1051,4686036011203080978492),(1052,1531292598890307652),(1055,29319661219441793063763999),(1056,31133566489239492302766102),(1058,66497856833787026402869393),(1059,12081062043),(1064,631419243840446821342454792354),(1065,1031448572636463213),(1071,725163654659670032),(1072,210466129132569437224426446854),(1073,14093884498193632993367),(1074,9408965504507206557855),(1075,1724939137671037008),(1089,12987070831177568526409),(1091,12544240884268099248148),(1094,12544348975607361216585),(1103,7221409360123449572328093277298720),(1108,846776246755074181),(1109,9445872513899875238061),(1110,1148557009912316094),(1111,98966516506685),(1113,1720444884026638391),(1114,9445872513899271258316),(1125,711649014467035166),(1126,60754758119759446761586712),(1129,8560329674634894049415),(1136,210015244632123),(1138,13134644787616005259300),(1141,31133566480230643780583444),(1142,38388006913700347622424626),(1143,1148555905836744852),(1146,1031423831812767891),(1147,33249445004552116728627268),(1148,1657393389127671825),(1149,76170886956420410062962824),(1150,1474681),(1151,9372081033456257925344),(1152,8486403092793753395252),(1153,1585320400853245984),(1155,571989053166296435671879008280),(1157,1121526065091354693),(1159,9187550532977523703905),(1160,77380661434359819607163038),(1161,9224493560170953719986),(1162,983027757818548728225922727940),(1163,1035926878865449012),(1164,1067469673342738564),(1166,8523364128893101547655),(1168,1067469673342738569),(1169,9371972920119111884869),(1172,25233924197),(1173,17046167583),(1174,14093884496544365207591),(1177,13135149190774271000612),(1179,267426484283635822124312592404),(1180,267426484283635822124312633364),(1181,1720444885033345118),(1186,574473395282684445635600097300),(1187,959366238378991749),(1195,262470492037476332793191866412),(1199,1031423831812808851),(1200,125352446599222),(1212,9445746363622755115089),(1213,15680218908594258329636),(1214,7221171720673890716718013046562884),(1217,5172633493913296334410189438967863),(1219,13023838211936606199833),(1222,126035018141776923609833493),(1223,262468981064678267941168398340),(1224,12101532538946816909380),(1225,38387195193903562189226006),(1227,1116972980930379896),(1228,8301741982433502462088),(1229,12101532540045925842952),(1230,8560320698775009263765),(1231,3579051200253008257049),(1238,1040457421158785193),(1247,1819524075560099884),(1262,3992149210625962177263649011359464007357743124),(1273,462801633109047799366691617327194348625926),(1278,13208422760010325221414),(1280,115465624213968196417077286),(1282,6235720159176139391109),(1286,1031423832416821381),(1287,12618036868861838114889),(1288,12618036870511105556559),(1289,126451958226998),(1290,1148555905367113890),(1291,846776247090651269),(1292,1720444885033271358),(1293,4686035992510107934751),(1294,1540282755446382614),(1295,114860497212369227316109380),(1296,4612140932572992053284),(1297,1720444882952806462),(1298,69823140833611887920095368),(1299,3416421),(1300,981901280825409620),(1301,3383639),(1302,4685936918815998287904),(1303,1585320401456857105),(1304,3416445),(1305,12544240884268099321929),(1306,37783433354953239219109968),(1307,37783433354953239219109920),(1308,131401304367238),(1309,1071984270166614182),(1310,1720444884832018494),(1311,1540282755446104086),(1312,1153061709319864540),(1313,1531274456680013844),(1314,108202919607636520111628361),(1315,3383679),(1316,3137917),(1317,3121509),(1318,29319661241973535297241117),(1319,12617964806318856790047),(1320,3121521),(1321,37783433363966486458892368),(1322,1148557009912430812),(1323,1612358492500041798),(1324,13208364209916567396422),(1325,1121512865716142152),(1326,84120693276744),(1327,65976335400984),(1328,136899466100808),(1330,84120693375048),(1331,1121479876542005272),(1332,65977140707352),(1333,25703686248),(1335,37782658519625305644466208),(1336,140754200354985),(1337,257520848017045989605989679112),(1338,3137889),(1339,38387896242242555669512224),(1340,1544781406935744532),(1341,29319919473862673959354400),(1344,107598235323379625314820132),(1345,3416405),(1346,2892117),(1347,2892119),(1348,1873550777474744352),(1350,1860038328989663302),(1351,1873612350461542432),(1352,3514721),(1353,37783433323421443348201508),(1354,1657385142991847441),(1355,3121493),(1356,9150598490336890331256),(1358,1720444884831944759),(1359,1720444885033271351),(1360,1878069770868924493),(1362,136349643374647),(1363,57429843203460139597349006),(1364,2793801),(1365,689132662241525788),(1366,135802303979668),(1367,810732053619867700),(1369,6235720160275651002503),(1370,1603340847884836900),(1371,3023207),(1372,689132662241542196),(1373,9150274193224595308596),(1374,1607844447579144240),(1375,38387195238940658578825278),(1376,262470492037476332793191841836),(1377,103366240927891),(1378,117110606307475),(1379,881516070503235676836121051156),(1380,9445872513898734067869),(1382,1720444883556876350),(1383,110511187230806),(1384,84120693293128),(1385,2924885),(1386,257522057164249056065618214932),(1387,8458396230616527526634116325482564),(1388,1026904286313685016),(1389,29319845709414273399390228),(1390,3514709),(1391,140204713124072),(1392,9297843613625530097688),(1393,725165861937872926),(1394,127554691555464),(1395,23690420328),(1396,38388006913693200796950557),(1397,2941285),(1398,1720444882952871998),(1399,114860497212360430753120276),(1401,8560329678483520290951),(1402,1040442026653720711),(1403,13135149190774270754852),(1404,7822108621017824526366),(1405,108211478896886720403791879),(1406,1062975421308764229),(1407,38388007008281438160666684),(1408,37783433282889047305846804),(1409,8412616116498780954676),(1410,1026930671908069430),(1411,86871619936289),(1412,3449175),(1414,17614238573116594006839822205619388460),(1415,3449161),(1416,257520848090832965900827885576),(1417,257520848017045989606123896840),(1418,257520848090832965900962103304),(1419,9445881522749001547998),(1420,1010191112170186332089059213378),(1421,15385147564608570490916),(1422,9150301217023463555192),(1423,1531305793096949828),(1424,9298203974172413624516),(1425,9298226493818341236872),(1426,6641476438213530296372),(1427,1139514621721690274),(1428,31240779577655527425639675988981227375052806209540),(1429,6494042136800291659911),(1430,1474585),(1431,9335097462319832735908),(1432,1878069772278267964),(1434,98966247497752),(1435,37783433305410893599178784),(1437,38388006841633956014825492),(1438,257522661627167870579594543126),(1439,267426484283635815526437519368),(1440,1026930671908069381),(1441,15348159487672958107716),(1442,272378244514514778272773226518),(1443,38388006850642804537008153),(1444,7221379674952900441184299689615428),(1445,37783433354950489835978772),(1446,15200680126069894455316),(1447,4612172457770383466516),(1448,13422362649),(1449,17046683673),(1451,851279847053607069),(1452,119989097627488584571437060),(1453,10469212185),(1454,29319919527921814218211350),(1455,1711436584052219964),(1456,3023201),(1457,32644834489262066062721056),(1458,257520848017045989606124191776),(1459,1026940575633997924),(1460,30528956027997586176131104),(1461,16912449561),(1462,29319845709410425108693012),(1463,2924873),(1464,99517749108884),(1466,14227767321),(1467,62870636653085369849487502),(1468,9445872512250003554485),(1469,38386973855493775927328800),(1470,4686035998007800537158),(1471,841868142126996347231526092820),(1473,14362001433),(1474,9445881522749001547966),(1475,12618144956902162473030),(1476,702614874425565238),(1477,711616573504430103),(1478,16912449589),(1479,29319919505397767626555414),(1480,12617964804669589348377),(1481,63475173286816934754680979),(1484,1143967638042107958),(1485,123314344747336099095494722),(1486,29319919505393919335858198),(1487,12101681162682389569606),(1488,1711436586065633372),(1489,13909417055807135875151),(1490,14227767349),(1491,2150158272886700121074969509773318),(1492,38388006895679902000275478),(1493,1108009767241474203),(1494,841876607301413200737071677508),(1495,1544788004811014224),(1496,1135011022027194523),(1497,8458606640825314068308624958464037),(1499,3579082729299630407711),(1500,12617996332616565071891),(1501,13208422760010325221446),(1502,7221171720671603667255883295662148),(1503,1711436586065633340),(1504,255046176938135870873455444041),(1506,6896633338210592205112012689809490),(1507,4686036011203080994878),(1508,7221082576900328431826064871538724),(1509,38388006913693200192864292),(1510,103366240018453),(1511,1035944471051493460),(1513,9076843046387410083975),(1514,9076870068535266394183),(1515,124807187701924),(1517,12101532526851450347528),(1518,124806717800596),(1519,108202919607636519171989542),(1520,77077212143019243320033425),(1521,1711436586065502237),(1522,1135011021691650204),(1523,12986944727638283100185),(1525,7822126636516986896468),(1526,9445881522749001416894),(1527,13208332683068834390054),(1528,1724930340168548374),(1529,139654017433777),(1531,138548934582326),(1532,1135017067729715261),(1533,633902378211913112409670434975),(1534,1720444883154198590),(1535,15053020599039849799746),(1536,1139540462862303411),(1537,9445881521099733065823),(1539,1657385142991790097),(1540,138554371571901),(1541,130307430523052),(1542,314466089898014508338383159316),(1543,887303695062114436),(1544,14093884489946423025695),(1545,13134550210373355151433),(1546,1031427681311695017),(1547,163423802254450952530827460612),(1548,1657454962383061072),(1550,76171071275208273185276037),(1551,13134644787616005505092),(1552,103367843513969610435764303),(1553,1711437685778587708),(1554,126035128849273411945013284),(1555,208915598762076),(1556,1711436584052031547),(1557,1720444884831576111),(1558,9408911461862038323398),(1559,1603340298196131876),(1560,1139542110049312935),(1561,208915598639163),(1562,886453928013460644046087569431),(1563,108202698242201286787850313),(1564,886471457437845056170932953120),(1565,13134568226422474448964),(1566,210015244607582),(1568,881516070503235683983752314957),(1569,1004420922859765790),(1570,2576128490155799620174094440783916),(1571,940942028867007175288410374204),(1572,108312969494662),(1573,1144031963700273247),(1574,15089819494548301324294),(1575,1603340298196131908),(1576,1720444884026376251),(1577,2150187984959095415146879673450502),(1578,981902380337037398),(1579,9408947493957323702462),(1580,954875284611965065),(1581,99135754586070623149162501),(1582,37782769240641937905057845),(1583,4665484109443757495728421985124487),(1584,1720506457818873950),(1586,119688342092277903713206338),(1587,1878059875465732164),(1588,1148557009912430780),(1589,9408884439712303276198),(1590,13577366645385034596400),(1591,77078245480477032680317118),(1592,12987070831177568526368),(1593,1153060608667254963),(1594,12617949347),(1595,138000857333908),(1596,1134960438653132854),(1597,29319919527919614859411478),(1598,126035128849273411945013316),(1599,886453928013460644046087569414),(1600,1711436585126035547),(1601,1589821251701473300),(1603,29319919527918515347783700),(1604,8781690621112601616550),(1605,74357498236005667501842567),(1606,38387896273767753061204000),(1607,66498484090639526938181777),(1608,62870636662092569238446220),(1609,7859128224801036189853),(1610,1589840495839526974),(1611,139654017458350),(1612,4612140935321771122724),(1613,107599010100150317097787465),(1614,1787957642321502212),(1615,1067478469435760772),(1616,1607835650211070020),(1618,13208337187768711651407),(1619,12101960385859286540356),(1621,1612345298024783945),(1622,1245237),(1623,1711436586065690677),(1624,103366240968851),(1625,1139546507558756505),(1626,846776247694631065),(1627,38388006945228844958449744),(1628,4686036001307274756156),(1630,1117009813630009368),(1631,1589822351347335190),(1632,15385147560759206117436),(1633,130307430326444),(1634,4464580493531580801056),(1635,25233924169),(1636,544988887534608416),(1638,4503234736435614099234905578946695),(1639,13577290084191100600337),(1640,3984965147614997905425),(1641,31133418915280302805082134),(1642,484579704875981214396874133141171615416356),(1644,33249297399069380650074144),(1645,1585320401322639377),(1646,841868142865185869602547712030),(1647,4464580493531446640672),(1648,37782916823603376103587876),(1649,1032498818955718821412696924233),(1650,8449514117048363720852),(1652,626467786025566783427505848452),(1653,1585320401322614801),(1654,562167573797991605099480959979389916266540),(1655,77380587633858430155210914),(1656,5866753748655930482824),(1657,29319845718422571293335581),(1658,8264857501485405077600),(1659,37782510954693660796125206),(1660,1031427680908943508),(1661,37783433305411993915883549),(1662,4612235510914549547037),(1663,31435650392701960785756168),(1665,215421516141055859897210675204),(1666,9335178538108174377117),(1667,8117414155483744403489),(1668,6235715653377287422097),(1669,107598235323386772274618404),(1670,1585320401457348639),(1672,1720444884026613847),(1673,252563344724350999821138575364),(1674,140204444549345),(1675,116010624778388),(1676,2576128491667288936085707345477676),(1678,117106042126360),(1680,9335097462319832539309),(1681,1585355586030764112),(1682,1121524411662123108),(1684,119687567288493311217205314),(1686,12987070831177568526367),(1687,2150187984958800258232302042628102),(1688,119989023840511190087385094),(1689,2109625640725028670359478737354783),(1690,1720444885033345086),(1691,2535571103424878000936832075251758),(1692,99135754595085519656919108),(1694,1657381843852976176),(1695,12617996332616565317651),(1696,144295177574126863061208438789530416365572),(1697,1121520016099434630),(1698,8560104494653659881605),(1699,76169189639766458592690329),(1701,1711436585126027349),(1702,59489605711627347496351491513511387206),(1703,135802303979684),(1704,2251609940426824538008949281472556),(1705,8296352310013454361379438493581316),(1706,14093884498193162887207),(1707,12987079838376689066057),(1708,13577366645383625285680),(1709,1711436586065633325),(1710,1720444884832075831),(1711,1657384043480219665),(1714,13135149224309576998980),(1715,2150165700526935801809428260470790),(1716,1657384043480211527),(1719,9335083949869669654692),(1720,59847953106111429574983815),(1722,119688268305299409180672066),(1723,14020088496555383365692),(1724,2150158273491421285300415744196626),(1726,12617964804669589348371),(1728,15237573608719084118071),(1729,16321605477540953281576964),(1733,59848285192545700758487175),(1734,193520556818449),(1737,15385039471619370270793),(1738,12148039828),(1739,9408699767386824523935),(1743,1245305),(1744,59243416400319521383055493),(1745,1711436585126035509),(1746,10201538584),(1747,123615801299341883471872004),(1748,17046683769),(1749,1657381844255637549),(1750,16912449657),(1751,77380587633858429484122274),(1752,6678405983748827086872),(1753,12617964804669790404615),(1757,13134550211474074664996),(1759,633902377326244210292368334998),(1760,12617964804669790674951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2714887 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2134266cbf90dc1 0x22dc07b85e115ba 0xb0c1608b0c8a07 0xc6618c878708ea) (w 0x192c1398a530cf2 0x16a4306890f0866 0x2ad42df83ad1352 0x212428287d9095e)) (q (w 0x1fb429384931742 0x1332283cc251042 0x1a042df87cd1096 0x9d410d82270a0e) (w 0x149c3c485031b2a 0xa0c4d988b7134a 0x3a424983df0842 0xfac1cb85b3005a))) (q (q (w 0x21403d87f484eb 0x2afc30689f68507 0x1a541b3871f0d72 0x1bd408e89e105e6) (w 0x85400f8d0287bf 0x85624988410cde 0x1086306871f07b9 0xf7c10d821513ee)) (q (w 0x3a424986f50abe 0x27842d987131362 0x9c68142158326 0x28ac25985c10fce) (w 0x1ebc3d68a83144e 0x124c2d583cd07f2 0x2f742198b5687bf 0xb6465a44cd85ee)))) (q (q (q (w 0xe2a281cb5704e6 0x16a46358453078e 0x89c28184330492 0x27dc30684cd0436) (w 0x854505847d07be 0x247c0748193023a 0x27842d987131362 0xe2e2938d56842b)) (q (w 0x114e29381ed06f5 0x26c44f08215118e 0x124c1cb83eb04ea 0x18b411c4215805a) (w 0x17342e585250742 0x13d45ee832f12d2 0x25ac309822f19f2 0x237a11cc11d0926))) (q (q (w 0x32a13ac7dd0292 0x2acc5ee882d010a 0x2b8c46e822f12be 0xab21cbc11d13ae) (w 0x235c098822f03f2 0xe5c0bc8ba9134e 0x1922156c11d1436 0x17342e58397887a)) (q (w 0x275c283c61307d7 0x14d66608b428a63 0x21dc2ab81f50d91 0xabc15582c70e2a) (w 0x1c3435b82608a73 0x21412c82b50562 0xf3429c8b2b0fba 0x124c4f784cd13ca))))) (q (q (q (q (w 0x1a5416d85250d36 0x365417b8b5705e6 0xd3c2988507023a 0x133608e82f717ba) (w 0x20c4283c1f51625 0x14e412f853180ce 0x9246358697078e 0x11f469289e50866)) (q (w 0x1be413a45398d4a 0x158446f42758262 0x15160ea81f90d92 0x1be42b6cab311bd) (w 0x5c213ac13104ea 0xf342a282750a62 0x149423e811d0a72 0x8b428189ef13ae))) (q (q (w 0x124c2668227045e 0xfaa13ac11d1b2a 0x8bc67c8bdd069e 0xab413a89a70c26) (w 0xb408e823909ea 0xa541cb4239842a 0x2f742e685cb04eb 0xab6117861319f2)) (q (w 0x25b411e83cd13b9 0x1ec40685ad04ba 0x4842f087fd0f8a 0x257c29982ad01ee) (w 0x25ac4588613045e 0x17821cbc49312c6 0x15745418a2b02fe 0x1b243f687eb0ab2)))) (q (q (q (w 0x5fe29984930b32 0x178436f86bf13e5 0xf241e78a831462 0x7b42cc817f0fda) (w 0x14cc27a89d708fa 0xab419789a7117e 0x172a1f5c49305ee 0x7b439d44cd9232)) (q (w 0x14cc2f08a830fda 0x124c4d388bf13ae 0xf342d485d88a63 0x20344ec823d0196) (w 0x1ec3e285ad04ba 0x269445e882d0bc2 0x34229cc6130926 0x17441e08c0f086a))) (q (q (w 0xa1c37082cd0c5a 0x864123805b065e 0x32c130825d17ae 0x484089816f02da) (w 0x12c456e884d0c26 0x13d429885390a4a 0xfac07b81130242 0xe5c07484930952)) (q (w 0xfae01682150472 0x27cc2ac86bf19f5 0x1fb41e483cf1506 0x7b423e859902fe) (w 0x14cc27a853113ae 0xfac11789a7117e 0x3a42498239072e 0xbda0bfc215005a)))))) (q (q (q (q (q (w 0x32a11cc11d16ae 0x1f1440685d90b52 0x13d44f085270962 0x1fd42d689f7079a) (w 0x231c15680f70242 0x97411e82a90472 0x8bc4af828304c2 0x247c4d889ed0c26)) (q (w 0xb4249821502fe 0x28b20bfc02d09ee 0x22c44b6896903da 0xe9c159421592c6) (w 0x124c4d288bd13b2 0xace22988c08507 0xacc1e686f7141d 0x2b321cbc55f0926))) (q (q (w 0x7b41b3863d0b6a 0xe5c45b89a90a4e 0x3a410a82830abe 0x22c42298968842b) (w 0x2a34400428392c6 0x18b419585bd0aae 0x1c5c45a86eb0822 0x1cd42ab818e872f)) (q (w 0x1f140a08a2b11ba 0xe5c28b8a330382 0xe9c2d583cd0e2e 0x124c4d289d913c6) (w 0xfae179869b1b2a 0x145c29383971191 0x19a42de44358926 0x14e6522853187f2)))) (q (q (q (w 0x1f2c40687b30f9a 0xf3421a8a330f8a 0x124c1d382b30b56 0x36540c78910886b) (w 0xbcc34a82f70696 0x192c2418a94831f 0xddc6848b8510de 0x5043f888d7104a)) (q (w 0x155c63d85930262 0x149c0f68717031e 0xfac21a88b71366 0x124c30682150506) (w 0xbdc6ca8b270152 0xbcc34a84f50d36 0x97403d82b68a8b 0x10d44d945738492))) (q (q (w 0x1c5c2b9821507d6 0x13d42a286b90506 0xbcc59386950d36 0x12fc6ca82f717ba) (w 0x12ca1f5c0a90926 0x2c142a2c3cd0f8e 0x15e6249896312da 0x15ee2d583cd0a71)) (q (w 0x106410c8bf30bc9 0x98412e824b0736 0x854306816f15ca 0x1bd409081130152) (w 0x167435382148b3b 0xacc4ec459d8152 0x1ecc3e6857b0567 0x12cc3e287cb101a))))) (q (q (q (q (w 0x33322bdc493074e 0x158419588d70836 0x2a0c3f685930aae 0x1c5c36384b102da) (w 0x26cc3f0852703da 0x124c2bd88b7134a 0x92c3fc457b81ee 0x1ae40b7871704ba)) (q (w 0x44c054857b0c1a 0x10d44f1457b8242 0x1a3c35286a71366 0xfac27a859d0af6) (w 0x15640bb43eb8152 0x283c50887e707f2 0x5de2498dc1079a 0x5dc692857313c9))) (q (q (w 0x1fac3f78a2b161e 0x149c0f6847d0b32 0x2c9c34a84f513ae 0x12fc17b8bdd05e6) (w 0x2a445f890d134e 0x349446989e4886b 0x28ac58781768ae7 0x7b42cc87eb0fde)) (q (w 0x13d44eb852708fa 0x1ec2b980a9117e 0x10d408981210fba 0x3a41f589a712d6) (w 0x17045b7832287d7 0x3c221ac5ab079a 0x179c15b80f1855e 0x140c65a82490d3e)))) (q (q (q (w 0x1834141857b86a6 0x25a423e843512da 0x124c25f8963160a 0x2b4c5d6428389ea) (w 0x18cc2e14435977a 0x1fac2918a2719da 0x28bc1bd863d0fda 0x97c163887903ea)) (q (w 0x124c2af83670d6e 0x91c03d83a701d2 0xdec38b89f886f7 0x32d416d87ff086a) (w 0x276415983530a06 0x89c10d82130926 0x3502159c3a7045a 0xff45198991003e))) (q (q (w 0x28ac3da8add0e6a 0x4f40a188011012 0xf3433788410b82 0xdee1d384930b56) (w 0x57c01680e90566 0x3352159c21b02fe 0x2c2436286c31422 0x215442b87df144e)) (q (w 0x32d4380829b05a2 0x19341b383530a06 0x3a424982150abe 0x16ac113821b0426) (w 0x17b43238c68842b 0x167665085c08a07 0x1d424182c50189 0x1d343a2886f015a))))))) (q (q (q (q (q (q (w 0x1cb400387511a12 0xf4c3fb8131027a 0x1b2463d859307aa 0x235c1bb88ad0aae) (w 0x7b42ce83af19e6 0x2c9c45b829b0a4e 0x8544d9850306a6 0xa0c0af80e90926)) (q (w 0xfac109821b044e 0x26a42d584f5134a 0x89c14184f50566 0x5fc1f582130436) (w 0x84c2bd40ad805a 0x359a10ac60d044e 0x200451584431b82 0x16a406d8ad50b82))) (q (q (w 0x124c25f82b7105a 0x7a443a42b3874e 0x97c15f82c7051a 0x183429082b300f6) (w 0x192c2f3428d874e 0x16a452382b38dfa 0x28cc2ce87c50d02 0xd2c593803f051a)) (q (w 0x86c1098493065e 0x22f41d3822d044e 0x278c1b384bf042a 0x13d430686b90e2e) (w 0x1486157825e851b 0xfc41680f11475 0xbc416c82db04e6 0x8b41138213051a)))) (q (q (q (w 0x28ca078c60d09ea 0x149c393828d950a 0x33b44108daa8af7 0x329a2cfc801144e) (w 0x16a467685eb0f5a 0x167c2e185c10c66 0x124c291851906ce 0x169e23e855f074e)) (q (w 0x16b65198a851aad 0x23222d3c4930b4e 0xfc2d345d988a6 0xd2e113821b0696) (w 0xabc33080570bd5 0xb644878273007e 0x17641a582f10d3e 0x89c109849301e2))) (q (q (w 0x85430686b90e2e 0x3f422c40f1897e 0x7b43ae855f18f6 0x22dc4d289b30a4e) (w 0x1ae438b821501e2 0x13d414180ad0c1a 0x84c0748493097e 0x5fc1f582270436)) (q (w 0x6fc5f740ad805a 0x17040848801101a 0x22c42d5866f1082 0xe9c074849312da) (w 0x13d42bd89d881e3 0x3c41bd874f1182 0x86c0af80e90926 0xa6c1a9802d0d4e))))) (q (q (q (q (w 0x84c0bf8aad164e 0x3f41ea80c681e3 0x1d7420586c90212 0x29842af852703da) (w 0x258c4d489b3116e 0x1a9c556835301e2 0x3a424980ad0d4a 0x2b6016817f07d6)) (q (w 0x27e4460838b13b1 0xd9c12582b281e3 0x3182159c9e3105a 0xacc2ec890f0abe) (w 0x291c3f680f10c1a 0x1a042d487c51506 0xe9c3378ad50966 0x1d744d240f18926))) (q (q (w 0x3c4159c9b3116e 0x3c627a82830a06 0x1d3c460875d13b1 0xacc35384930cde) (w 0xbb427a80f10d4a 0x2b407b811d0226 0x8b4113821b0426 0x2b6016817f07d6)) (q (w 0x28b41b981d50ad9 0x27944f787dd157e 0x32d410a850305b6 0x8b411384bf06a6) (w 0x3c627a89d7134e 0xa0e6ab8a870649 0x2c9c2ab83771159 0x27bc0f685030d92)))) (q (q (q (w 0x27cc25b42b38506 0x18f409e8a83174e 0xd9c0f68c7b0fda 0x1ae4368855f1aae) (w 0xf241e683cf1a4a 0x149c67988df0566 0x3c2159c6d30926 0x275c15988bf023a)) (q (w 0x89c109849309ea 0x142c4eb40f1934e 0x2ab41a988bf09ea 0xf3435289ef0926) (w 0x2de2159c6a713ca 0x149c141434b8e3a 0xbb445f834b13ae 0x27941e682b3023a))) (q (q (w 0x3c435286a713de 0xfac05689a712d6 0x5fc01680e90926 0x2f7437385ca815b) (w 0x2b9406142b385ee 0x2cbc1e040c3845e 0x1ec10c8ce885db 0x8bc4af80c3010a)) (q (w 0xb425480ad0c26 0x2b601684f702fe 0x25b20bfc0850485 0x25b41e689750bc6) (w 0xc2c44d424392c6 0x1af45c888a28697 0x203c40a87df0956 0x26c21b9c5ab14ae)))))) (q (q (q (q (q (w 0x16ac1b983cd11da 0xbcc19782d10696 0xe9c2a2437385ee 0xc2c448438b8926) (w 0x102e1a5838b07d7 0x90e24983730485 0x90c07b840b0af1 0xd9c69a4243815a)) (q (w 0xf345c884ab10b6 0x25ac4f689e51132 0x2b42498243134e 0x924163825a8487) (w 0xc5412587fc86e7 0xbdc5eb8a17022e 0x21ac458837316ae 0x258c445807115d2))) (q (q (w 0x183437a88f312ea 0xd9c1228302862b 0x9c1118d0304c6 0x103c25987770efe) (w 0x28ac22185051b82 0x14cc297851f0e7e 0x6d442788431092 0x124c35e8bcb177e)) (q (w 0xc2c45141b5874e 0xb441f581b508b3 0x6d617b82f3065e 0x843258bd507f9) (w 0x16a462282230dfa 0x14bc28f877304f6 0x2e846ba8bbf0b7a 0xe9c35e862f11ca)))) (q (q (q (w 0x1f34426844308b2 0x1f2c56e8a470f66 0x124c1d384b30f8a 0xb430680ad01d2) (w 0xc540da80f707d6 0x174c05680e90926 0x22620dac02d0486 0x9ee4b582438616)) (q (w 0x12ca0dac0ad036a 0x28ac56e87e702c6 0x16f459f88011012 0x1ccc4b685ab079a) (w 0x25dc4458d150c1a 0x124c4ba8963160a 0x16f4297845682c7 0x16ac1e6862f049a))) (q (q (w 0xbcc19782d10696 0xe9c2c5849305ee 0x1f343a4834a862b 0xc5407b84b30f96) (w 0x14e218ac3a70926 0x1f5c51387b31026 0x16ac1e687e70fa6 0xc5445189f70272)) (q (w 0x3a41f58493074e 0xc2c452431582c6 0x142e3068d1508af 0x6d413d8163062a) (w 0x105a0dac0ad005a 0x13ea18ac47d0c5e 0x2b425f84a9036a 0x1f343178c46836b))))) (q (q (q (q (w 0x12cc56e884d0f96 0x27da29cc493074e 0xe2e29c8a0b0716 0xe2c4b1840b1365) (w 0xcbc35386a5015a 0x1a5417980f71a9e 0x2b413d802d036a 0x313409b8db2836b)) (q (w 0x110c56e840f0966 0x147c40088091456 0x1ccc51085c30a5e 0x124c4ba888b02c6) (w 0x226a0b1c3a701d2 0x30ac0e2438b86f6 0x33b468c8a471042 0x2004513852f0a3e))) (q (q (w 0x28841b383350682 0x124c3178bcb11ca 0x102e07486bd074e 0x12cc62683c907b1) (w 0x28ac56e8dc11722 0x288440088090a5e 0xe2c09c884111ca 0x102c28583a70926)) (q (w 0x1164056802d01d2 0x86c056802d02c6 0xfac4b14163836a 0x9ec0568163036b) (w 0x12fc25484fb015a 0xd4c21a4163815a 0x35321c5c0f70aa2 0x1f143e5880d0f66)))) (q (q (q (w 0xe2c1ecc9370966 0x29c44b685ab079a 0x13ec1d384930e3a 0xd2a1c5c4bf0952) (w 0x359a205c71d14e2 0x21645198dc10542 0x20544098a830956 0xd9c3268a57101e)) (q (w 0xa8607e83cd0926 0x22941cb859b031d 0xd4c34d887f0542 0x124c07b843505e6) (w 0x16ac38e8a71074e 0xf64074840b079a 0xe9c249837b0436 0x2b420583cd0b56))) (q (q (w 0xbca150c0e9005a 0x16f407b862d18e6 0x145c5418a270966 0x21040e087d30436) (w 0xf3415081391722 0x124c38e840b0b56 0x13ec1d380ad005a 0xb425f84a90716)) (q (w 0x209a0b1c163015a 0x22dc150cd0506a6 0x6d21bdc0f70202 0x22fa0b1c0ad02c6) (w 0xa8607b81010542 0x58e056816304f5 0x2ec06589210b95 0xe2e11786130b5e)))))))) (q (q (q (q (q (q (q (w 0x17342e5803d1231 0x204c42c8d34807b 0x226c32687bf06ce 0xe5e44588a3114a) (w 0x2e9a1ecc30b12d9 0x12ac02184b30cb2 0x203c40a87fd1506 0x15ac2b38a0d022e)) (q (w 0x193430d88b10f7e 0x25d44bb86bd1676 0xc2c07b80e90926 0xcbc0da839707b2) (w 0xf434f85a917ae 0x8bc30983e5055a 0xbca0dac4a90716 0xab63488695007a))) (q (q (w 0x1ae427d871d0369 0x58c309822f055a 0x2b401684bf0952 0x6d601684f102c7) (w 0xe2e1ea8241030d 0x291c41582ff1431 0x243c2d48ba11086 0x1af42af84931136)) (q (w 0x193429281990c96 0x58c30b8ba90332 0x149444c888b005a 0x6d405688971146) (w 0x19e418c887e8333 0x192c5ab827314a6 0x1a042d4890f0866 0x1f6425785bf075a)))) (q (q (q (w 0x1fb441088490a0a 0x86c1978c250dc2 0x124c17982f116e2 0xbfe3178525110a) (w 0xa1c57a88cd04c1 0x10cc139822705ee 0xbfc34f82d905b6 0xd217fc8850c2e)) (q (w 0xd0c6d8803580fe 0x21342df86e10436 0x1a043e58add0f9a 0xbfc07b8b4b0962) (w 0xbfe31785250926 0x155c5ab84c10cf1 0x287443f82c31102 0x4f407e82230df2))) (q (q (w 0x1eec21383af0ee6 0x1afc2578c41156a 0x20945488a1115f6 0x203441585050fb2) (w 0x2124425884d1456 0x1a6c19786e11086 0x124c17982f705a2 0x16ac3178525110a)) (q (w 0xa6c139422381ee 0xd041788ac105b2 0x2e8437086bf065e 0xeb45088d811096) (w 0x16743e988010f9a 0x86c1138c25156a 0x221424980f70446 0x1a9431785251116))))) (q (q (q (q (w 0x58c17f889b0b56 0x88e05680e9005a 0x1be41a1876102f5 0x4f407286e10f6e) (w 0xebc27f884d1422 0x2b74515880d075a 0x24dc35f86c10f9e 0x2d2c2588b4d169e)) (q (w 0xbfc44d85ab0446 0x14940cc88a50c5e 0x58c07484931146 0x222c0da8897005a) (w 0x96a072c0ad1132 0x243c5938c31055e 0x31ea0bdcbdd05ee 0x3f40f684850286))) (q (q (w 0x6662af84930a4e 0x9cc01f82af120d 0x1a7c16c82db121e 0x66443f835305e2) (w 0x185c07b817b044e 0xf145124223910a 0xabc5f98c970822 0x92c57a83e10bd2)) (q (w 0x36c456142ff80fe 0xd4c50b82ff1036 0x88c3ae831990fe 0x1bd444c86170952) (w 0x1b0c25685b48447 0x215451387df0b82 0xbc410d82d1159a 0x66443f835305ee)))) (q (q (q (w 0x16ac2af849301ee 0x4f427f419986ce 0x12cc50e8519075e 0xc58488110962) (w 0x2b3442a88571506 0x226424983670332 0xe111889b0abe 0x3940018adf1149)) (q (w 0x2b4074888b112e 0x6d401681630c2e 0xb6411382728007 0x2d5c072c2f105ee) (w 0x67e164819e8333 0x2c62111c30b12d1 0x28446a98c711206 0x30944b687d30fda))) (q (q (w 0x98412f821b0492 0x3e40818199058e 0x3a424980f70aa2 0xd0464e439791e6) (w 0x240c37083af1a52 0x213449b85bf18e2 0x2b7434087cd0fda 0x12c45a587cb1506)) (q (w 0x3344435808d072e 0x25ac292873303e6 0x185c074849312ea 0x58c0da80030446) (w 0xc185802d015a 0x7760ee8c7a872f 0x1cc44b681971401 0x1ff414d804305fe)))))) (q (q (q (q (q (w 0xd4c50b84030332 0x185c07484a90aa2 0xc2c07b8d950dea 0x157c226885b102a) (w 0x3e607c81030446 0x285c20182ff1059 0x185c17f410386a6 0x1dfc1e38c7e832f)) (q (w 0xe842378b9b081a 0x1fac25985971872 0x1f5c5158a831026 0x26fc67643c58fa6) (w 0x12cc56a87c5043e 0x308459487b9075e 0x19b42af8523078a 0x321c2d581f30926))) (q (q (w 0x10c03f819712da 0xd4c50b84030ffa 0x12a44b5875d1162 0x1bd430b80e90926) (w 0x88c18581f30abe 0x185c56f8b5301f2 0x2b40da8003072e 0x32a001c02d02c6)) (q (w 0x33945ee80f98812 0x3e405d41b5845e 0x175a05dc6170b5e 0x34da1cbc651047e) (w 0x1fc06543c58c6a 0xcbc1a18bd71b62 0xf12205c8a3045e 0x284437086df0d7e)))) (q (q (q (w 0x2ec44d83970816 0x28ac4068d81109a 0x251425887c515ba 0x225c29281b501ee) (w 0x3a4249888b1146 0x102e278822f0c2e 0x8f437086690bad 0x234346825d065e)) (q (w 0x16644b6848310d6 0x20343f6884d0176 0x12c43e28a8315ba 0x23cc4ba8525128a) (w 0x88c0f980f70926 0x185c11784f1036a 0x58c056840b0616 0x225a05dc003005a))) (q (q (w 0x23d407b8db10eba 0xe620dac8a51036 0x102e6ca8ce511ea 0x109e3fe81171161) (w 0x2541b844358616 0x2a0c0d184b7012e 0x1fdc3f681370ed2 0x21ac2af872718f6)) (q (w 0x7cc074849312ee 0xbbc197830b0a4e 0x64c09680db05b6 0x102c07b84a9086a) (w 0x23427881b50446 0x30c56f807f010e 0xc2d9822f0176 0xb40b183f10c2e))))) (q (q (q (q (w 0x524417402d815a 0x256427a894e812b 0x11f40bb40978002 0x44ac860d12a6) (w 0x243c3258594815b 0x98415f82a9049e 0x2fbc4a940bb84ba 0x97405d823d0496)) (q (w 0x22459282d68177 0x86c05d412d80ce 0x203400089591932 0x1f2c3d980ad104a) (w 0x124c51987c51456 0x149409680e91286 0x307a056c02d1112 0x1f2c3e680ad0b52))) (q (q (w 0x222404b85251466 0x2c0c4a889490926 0xb43c94097805a 0x25e016895b012e) (w 0x165433b82c10789 0x254c2ac82990c96 0x1dac0bb85911866 0x1ecc41287ed109a)) (q (w 0x1f2c5418add1456 0x256424984af0f8a 0x2b623e85250002 0x7d4087800500e5) (w 0x1d5c1ff859903da 0x34a43d987eb0e8e 0x33dc3e487d71456 0x1629284930fce)))) (q (q (q (w 0x50c3968d2907c5 0x254c4808005027a 0x22ba002c5251292 0x166407b832f1a0e) (w 0x28c45488a430dc2 0x19dc41088291506 0x2c8431682d30882 0xa642d783810c96)) (q (w 0xe841d183a9000a 0x253c292847d015a 0x250c074888909ea 0x25c309894912b6) (w 0xc2c000802d12b2 0x12ba002c02d1286 0x45574097900a 0x1600283f1005a))) (q (q (w 0x14056cb2d1111 0x15840ee4005805a 0x16ac29883688177 0x252424989511606) (w 0x24b2087c90112a6 0x264c32687bf0d02 0x43c1f2895d0272 0x289c3d9881310b6)) (q (w 0x2e443e987d70956 0x240427a88890272 0x1c744a48a7112a6 0x144a1849309e2) (w 0x43e000802d12b2 0xd9c19183cf0335 0x1ecc42d8a3308fa 0x1f5c255873f1506))))))) (q (q (q (q (q (q (w 0x124c50e87db0fa6 0x25244a8894301d2 0xb4087894f0abe 0x2c440fa8868825b) (w 0x4de07b801f1a12 0x87c0b1c68119a9 0x33b454e826504c6 0x4dc5bf87c5148e)) (q (w 0x4c45818b9b018e 0x5044678143027a 0x11f428c859f025a 0x148c1b3855f1292) (w 0x25444a1810f129e 0x4b624980e9005a 0x4de22187ad0ed5 0x124c09b812d0b59))) (q (q (w 0x2544444810f129e 0x4b60168b031292 0xf7c3d785271b25 0x254c480847d0646) (w 0x4b44ae871714e2 0x3a424989491606 0x44ac80051286 0xb44a8810f129e)) (q (w 0x2224000895909ee 0x192c151412d805a 0x240429185190532 0x20943f583f91aae) (w 0x25643eb8a2b0f66 0x4dc23e85b30002 0xb1443441379292 0xd9c0a383b103fe)))) (q (q (q (w 0x192c333846b08da 0x1fcc14c88cf0492 0xf1c48081310282 0x25244a18b87143a) (w 0x25742af800112b2 0x254c48b87be82ef 0xe043258c188337 0x1a040cd81dd8532)) (q (w 0x209442d83a10a26 0x1f5c25581371026 0x3a44ae855f02ee 0x44ac847d0da6) (w 0x184c56f84f71292 0x44ac8889025a 0xb4087894f000a 0x43e4be84ae800b))) (q (q (w 0x160168b2d0009 0x2c82016c6630e29 0xab435c412d8782 0x114209bc613045e) (w 0x14242a941778b0e 0x25e1d380968337 0x21043e98a831765 0x16ac1d384930fce)) (q (w 0x12cc17285c0843f 0x98e5418a270fbe 0x9960028001020d 0x35a41e780ff073d) (w 0x209426484b30b7a 0x212c51585050fb2 0x87c11088431092 0x14bc1d38a93177e))))) (q (q (q (q (w 0x886249862f049a 0x13246b483cf0f55 0x28ac56e88210fce 0x4344008809144e) (w 0x1a0449b85bd01fe 0xe9c126852f0442 0x712110c62f0926 0x2e3400241c58582)) (q (w 0xb5e182896a849b 0xb960e886650e29 0x19221b4c3cf05c5 0x17342e5843d052e) (w 0xc444454371807a 0xec618284f5073f 0x1dec63f43cf800a 0xf3e1e7826487bf))) (q (q (w 0x28720cac14d0329 0x25a20dbc4d1036e 0x157c0db43e3860a 0xc1402541b78a4a) (w 0x1419e80e90442 0x1409882d70443 0x2184397444d84ca 0xac268804f1092)) (q (w 0x149419e849316fa 0x12162b08d0c88a3 0x12256c7af0645 0x7d466844c187c6) (w 0x3374684886e89ff 0x12c407b84ff09ee 0x18bc6d188490a0a 0x76429280050926)))) (q (q (q (w 0x1fb45188da28a13 0x14240a084850e66 0xb5c29280050442 0xf3c22684c1000a) (w 0x11440db422184ca 0x32b400241b7867a 0x42c3ae42218442 0x11362498bc085af)) (q (w 0x88600282211719 0xf8a228c1f91409 0x93a284c005079e 0x98412e850b8552) (w 0x8c418281948a27 0x14c6002814d0a26 0x14c429cc30511a1 0x104c5904531800a))) (q (q (w 0x14e40a681491892 0x14c42d788fb0462 0x884309816b15ca 0x124c29286f904ca) (w 0x191400281310a12 0x25da298c0050622 0xc4418281b7836e 0x1ecc5cf81708a73)) (q (w 0x1f9c3e487d701ee 0x21aa2a2c3cd0926 0x360c68480450a0e 0xf7a283c1bb01ee) (w 0x1b7c69480450d02 0x1ecc42684c507fe 0x1f2c56e8a2b101a 0x15142838a430f8a)))))) (q (q (q (q (q (w 0x1494074849303f2 0xea43a088b10622 0xcf41e685350746 0x2edc46843df800a) (w 0x149424983cd07be 0x604253891287bf 0x7e40e68847030a 0x1afc6bc8cc08a0f)) (q (w 0x1e3436487ed0276 0x15840f18d2d0df2 0x1c0c384850711a2 0xf7c4b682990e0e) (w 0x258c23e87411162 0xb8424984bf0952 0x13dc29280e9067a 0x1418280050a72))) (q (q (w 0x142418885310c8a 0x2e341108265000a 0x2ebc5074221800a 0x19a45a543df88fa) (w 0x149424986bd10c6 0x2a0c52387ed0b22 0x149424984b10f8a 0x283c340845a8a0f)) (q (w 0x157c22dc61b079a 0x157c28345098c9a 0x7c60f88cda8a0f 0xfee2688a4907f5) (w 0x14c64b98a1b11c5 0x117229ac3c70819 0x76600284c103b2 0x9940ec84f70c89)))) (q (q (q (w 0x184c35c41d9800a 0x6dc4b586a50a73 0x99411083e3060a 0xb8459681d9000a) (w 0x6de12683cf000a 0xada0ecc77b1a51 0x13c44b142218d4e 0xb8a15bc969049b)) (q (w 0x9ca171c3d507a6 0x333a1e7c2c9058e 0xb9c01543e3858a 0x99438e84c08a8b) (w 0x1c5c4bb44c1836e 0x6dc132855f0adb 0x15e600283050982 0x6546ab85170315))) (q (q (w 0x2240ff8d090096 0x23cc44588b111a2 0xb9c0158d8d10d6 0x3dc26081b704ca) (w 0x28ac3f580050216 0x21aa2bdc579143a 0x4c407b88d11a12 0x131451587eb1b1a)) (q (w 0x4142498861009e 0x15e426082e10a8a 0x62a2bdc57b000a 0x22447981950236) (w 0x11f40ee896c8317 0x13dc4b18b050a12 0x209426082651116 0x2a0c25983a10fae))))) (q (q (q (q (w 0x124c2bc8a1d0fa6 0x54c0e241dd8af6 0x11d40638785075e 0x207c259859717fe) (w 0x148c67687c50fd6 0x19b4606833b0662 0xac1b5813f0276 0x1b4c002849303c6)) (q (w 0xae2bc84c1036e 0x36c336804f174d 0x7d40d08b11162a 0x2acc43580670ffa) (w 0x15e42498d0902e2 0x13dc4b1847d08a2 0x1416b88b103f2 0x994098802b11a2))) (q (q (w 0xf9c5f9413b8982 0xa1411d82990fe6 0x1ff4125825f04ba 0x183409d811102de) (w 0x13dc4b1850912da 0x222c45888d108a2 0xb8424982d70056 0x6dc1328717000a)) (q (w 0x4c42bd80e90982 0x6dc38b897703ba 0xc44002830504ca 0x13d44b4402b800a) (w 0x4ee326845a8223 0xac09fca7112d9 0x222a0a9c50904ca 0x7164b181a189ee)))) (q (q (q (w 0x44444541dd8622 0x1413281118622 0x120a9c49302a6 0x54e0a9826503ba) (w 0x54a11dc1c504c9 0x43a0a9c005060a 0x1f4c35d8a83144e 0xe9c24987e7043e)) (q (w 0x1aec087421f8b56 0x43e5418a2704c6 0x2fbc52c8651037d 0x16ac10f810f101e) (w 0x4341e68493074e 0xc8c3348a58821b 0x24dc08787af101e 0x25ac08683a70b56))) (q (q (w 0x3a44bb86a50a72 0x43e09f83cd0926 0xac0db8265000a 0x10ba015c23b02a6) (w 0x1bba09fc5810b0e 0xc440154153859e 0x2d842cb402b800a 0xc1401541b78cee)) (q (w 0x2fc460841bf800a 0x51a10fc55f0282 0x51e330846b08da 0xae415d85890fe5) (w 0x25b211dc667056a 0xa342c8426387ba 0x8ee0a3823a851b 0x12ba167c391174d))))))))) (q (q (q (q (q (q (q (q (w 0xcc628b86e51216 0xba19dc93913cd 0x149c46243918a72 0x19543298162875f) (w 0x58e1b787010dfe 0x27aa03ec07d02e1 0xbfc4cb436f8c02 0x10be32f85e687bb)) (q (w 0x2802228c7ed0b21 0x1f8222dc80d148e 0x11ae00c800f002a 0x1aac139803f085d) (w 0x7960f288bc807f 0x2a9a217c50d094d 0xdd46cb41818302 0x8ee11d829886eb))) (q (q (w 0x192c326829912d9 0x14263278d508983 0x3ce0798511094d 0x2faa253c039181d) (w 0x1804609450d823e 0x15e61ca898e8a23 0xdfa2bdc0e9182d 0xe4c689437f8be6)) (q (w 0xa265ab82888b13 0x6622cdc2050fc5 0x15940f041999b2a 0x39663a80e483c3) (w 0x33322cec3931a5d 0x19740a3459f8022 0xf1630e83c4828f 0xb8a20ec61d0839)))) (q (q (q (w 0x50c1c542e38726 0x142630f85088717 0x186a2d3c4990cd9 0xd4c05345ad8bf6) (w 0x4ee2fd813a814f 0x33520c5c1fb0315 0xd4c20145b5985e 0x171c1488cc28b7f)) (q (w 0x1a6c37886a1097a 0x4a417b854d05e2 0x17dc52245c186a6 0x151e2a3859a8b87) (w 0x167a0cfc1fb033d 0x4d405d459b8836 0x4d6306817a8177 0x22da0bdc3651a65))) (q (q (w 0x26ac0df459f8eba 0x176656f89768b8f 0x171a2f1c4f71149 0x25722e3c5f10c2e) (w 0x250a30dcadf060a 0xc14313c1c50622 0x222427b89488c73 0x189e313830b0c72)) (q (w 0xbfa31cc5c70bb1 0x285c3fe807f0186 0x22c231dc3530b7e 0x2b7c254863b0eba) (w 0x21c21a840a8c83 0x25ac29380c300fe 0x25b400285f3190e 0xb84249864112de))))) (q (q (q (q (w 0x258c4b481f30abe 0x9362e3824d0c72 0x712205c5f30009 0x7160178627049a) (w 0x2b7c4d985e30616 0x6d2126c02f0b8e 0x226a043c07f010e 0x142f9875d0632)) (q (w 0xb84254889d1132 0x21a0dacadf09ee 0x2b7c0da80c3011e 0x26a2043c58b0b8e) (w 0x2a465982150be6 0x1425f859f134e 0x5fa0dac2e11356 0x22440da80c312be))) (q (q (w 0xc2c53485c7010e 0xbc31381c5049a 0x1874310833a810f 0x313c0df417f837e) (w 0x71630081be836b 0x17c40da424d9406 0x1f2c3e6824d15be 0xc6624983a70c4a)) (q (w 0x17c419dc9e7037d 0x1a9438b8adf0a72 0x21a21ac31912ee 0x10d218cc02f0632) (w 0x10d601780870c36 0x10d42f886130675 0x13ea18cc02f0632 0x17ec131433b8e3a)))) (q (q (q (w 0x12a40df84fb0e3a 0x25bc0af83f1097e 0x17c4309817e886b 0xc2c21a417f8926) (w 0x8ec468443582fe 0x363435a813110be 0x2a0c51587ed143a 0x157c37a84bf0f8a)) (q (w 0x1c0229cc96908fa 0x216c33d85970706 0x28ac25588250fd6 0xe045c3862d0fae) (w 0x14e425983a107ea 0x13042af847d12da 0x250c4b482d70bf6 0x12fc25484fb12d6))) (q (q (w 0xb5e30083f10926 0xb5c1c1c4f51115 0x25bc0df42d7886a 0x18040da42d785ae) (w 0xe9c31287cb0f9a 0xfc427d41b58926 0x12ce18289508957 0x8ea260c5730fb9)) (q (w 0x3634393813110be 0x216c5848a91143a 0x87c38088cf10ae 0x254c10fc2990c96) (w 0x12fc2af84b3060a 0x8ee1b386f50926 0x17ec11d8305129d 0xb5c25f84a90956)))))) (q (q (q (q (q (w 0xbc0438319036a 0x157c42a8c3c8477 0x18844aa89db0352 0x124c11d81bf0c46) (w 0xbc043831905ae 0x6a427a8b348353 0x21c18c843505ae 0x5bc19d41a9805e)) (q (w 0x30c11781370566 0x93612689ee8477 0x484089816f0981 0x279435380f1026a) (w 0x3c64c4890d13ce 0x6fc4b584ab0bf6 0x8ec0da89d713ce 0x5fc25484bf07e2))) (q (q (w 0x13d40da827a8567 0x5fc0d4823b0566 0x12a4017808707e2 0x41c4ac4087897e) (w 0x24f20d4c08702ff 0x19342c441b5810e 0x21c4b9427b8ca6 0xb5e0438aa50567)) (q (w 0xd4c50b840307b9 0x23143ae8a648633 0x17c42f989f50632 0x12a42d981b504ca) (w 0x21c50481a913f6 0x24f219dc2d707e2 0xb5c19d89eb01be 0xb5e04381a91236)))) (q (q (q (w 0x26b40618b2f18b1 0xbb219dc5af045e 0x30c2d789ad010a 0x17ec4f589f5045e) (w 0x228413285f10c02 0xb5c4d7830b005e 0x21c4fd84a90566 0x4e453442b38352)) (q (w 0x92c1f08d7085af 0x484241899710f6 0x2c9c07285990226 0x155c54183270fda) (w 0x149c4fa8c870962 0x27ac46285f303da 0x162c04780df03fa 0x4e416b88e31142))) (q (q (w 0x12a425f81310282 0x25cc4d7891b0926 0x6a415989fb04ca 0x10c2ce41fd810e) (w 0x4842648903132e 0x39451587ed0226 0x21943e28a83164e 0x7f60fe81b485af)) (q (w 0x89c34f82d9007d 0xbb61a980a9196a 0x238c2ab855d05ad 0x169c2b48c7b0962) (w 0x1b1c24981ed0a4e 0x17cc4fa82ed118a 0x22844d780df13d6 0x17c40fe89730616))))) (q (q (q (q (w 0xacc0da89fb04ca 0x29a4043891b0352 0x37e04389730616 0x17ec4f5833b13e9) (w 0x7f61f885f10c02 0x6a40da826501be 0x21e04389fb0952 0x2b0206fc1850399)) (q (w 0x7cc43f41a98d86 0xddc01641b583da 0x19740d3402d8b0e 0x2262159c5af0c0e) (w 0x42c45842a18542 0xc7c1bc42d79286 0xcee185888885db 0x21c0828379860a))) (q (q (w 0x43a21ac4f707bb 0x15b40be804b0be2 0x171c56f89b2821f 0xf74182810e82fb) (w 0x157c09d410f805e 0x12ce249826312d2 0xac4b5810d13e1 0x12c25985f10c26)) (q (w 0xbc53880e9010e 0x12e08783dd060a 0x882086c43512c5 0xcc40fc80dd1566) (w 0x16bc16b853911a2 0xf7407b8493097e 0x21c0858435005e 0x25b4086804b021e)))) (q (q (q (w 0x12c2a289688097 0x43c043860112d6 0x12e08685fb021a 0x157c23e88671879) (w 0xac30e861f13b6 0xbc086804b0057 0x2542025c305021e 0x17ec3008953043e)) (q (w 0x25742af894306ce 0x144a485f115be 0x10d4025894f12aa 0xbc1ee8493097e) (w 0x25aa025c3dd09ea 0xbdc4b6822f0816 0x15444b783530c76 0x21c07b84a912c6))) (q (q (w 0x12c2e38adf05c2 0x17cc4fc40dd805e 0x1fe411782ff13de 0x16fc0028a1705ee) (w 0x12a42258a0306a6 0x2b7c170808701ee 0x1c02086c02f0096 0x2dec523814304f6)) (q (w 0x7b429387eb18f6 0x21fc084810f8e4e 0xd9c24980db0b7e 0x206a10fc30b0abe) (w 0x8b410f822f032e 0x12a4185889b026a 0x2b7c04380f71b2a 0x65e017804b0b8e))))))) (q (q (q (q (q (q (w 0x27641a98cf90205 0x3dc254819708ce 0x12c56f810d010e 0x40e06e802f0b8e) (w 0x30c1dc807f0731 0x2272086cce511ea 0x90c2f980030616 0x36541708103021a)) (q (w 0x12c2e3808701ee 0x3741f580dd005e 0x37625484bf0956 0x22dc08480fd021d) (w 0x26a43538135042a 0x269c4b183670be6 0x5f411d80050abe 0x171c27b89a51356))) (q (q (w 0xb8424984a9097e 0x21c07b802f1b2a 0xaa081c0dd0096 0x8ec126896b0c02) (w 0x40c25484bf07e2 0xae017804b15be 0x230c35382150269 0x1804229800313e2)) (q (w 0x3654170849301e2 0x8ec015808701ee 0x40c25484bf07e2 0x2afc017804b01ba) (w 0x93401583670926 0x12a425f83f10476 0xbc0258adf0206 0x275c30080048007)))) (q (q (q (w 0x12fc11d800313b6 0xbc02582e10952 0x105a001c10307e2 0x279c23e83cd074e) (w 0x187431089db13e2 0x17c43068613037e 0xe01781030006 0x21c1bd84f514cd)) (q (w 0xc02584f10b16 0x226c08088c08057 0x6fc09c889c81bb 0x37415085f71082) (w 0x341417985510436 0x13d435c868f0d2a 0x12a409b808701ee 0xc38e8a7109e2))) (q (q (w 0x376015802f0096 0x170c1d38c67101d 0x6fc30f89f113ce 0x29c401580dd0be2) (w 0xc38e84f1026e 0xe017804b0952 0xc2c4b9402b82fe 0x1e1206ec8a10097)) (q (w 0xbc2078c2c30582 0xc64124865f1912 0x246c086819906a6 0x9ec45989728207) (w 0x31ec3f5804f148e 0x28242af872716f6 0x43e29381ed0926 0x115416280750189))))) (q (q (q (q (w 0x1d4443d874308ea 0x1fdc68487250b12 0x164c3648131009e 0x39203ac99518f6) (w 0x155c4328135964e 0x25cc67988e300ea 0x7b4293810f0d8e 0xd5c080810901fa)) (q (w 0x17cc4fa8103118a 0x26bc015810d13d6 0x21c07b84930952 0xbc13285f11236) (w 0x1d600189df13f6 0x12a403a81fd0055 0xc4fd802f04ca 0xbc2a380dc80eb))) (q (q (w 0x40e01580750006 0x231408081fd14d1 0x1d42c5802b0206 0xbc04384a904ca) (w 0x23f4001c00313f6 0x1d608e81988057 0xc000830d12c1 0x2560a68094810f)) (q (w 0xcc1e0808f1b3d 0x16bc4d68b2f0186 0xc00085f10952 0xbc043802b045e) (w 0x26a4047889a8207 0x17c406183170bf2 0x18140158087005e 0x284a015c0030002)))) (q (q (q (w 0x40c0154087861a 0x40e2fc89a88057 0x165a086c49f1725 0x145c39d410f87e6) (w 0x1b1c4558a40826f 0x5fe05a81d082fb 0x65e31f83bb0b9d 0x19da0fec2ab04e5)) (q (w 0xcfc3c1421588f2 0x18c410a421f8666 0x1eea10acd11081e 0x131c48a84990a22) (w 0x8ee596888a8443 0x15340a9424d86f2 0x5400c839882a7 0xa861df83bb0846))) (q (q (w 0xda2155c3a10d39 0xb5e20083ff074a 0xbfe1c983950989 0x2e2a18cc7a30765) (w 0x126426341398272 0xcfe24d8d3e8663 0xf9c2f7846d00c9 0xda647e895886af)) (q (w 0x2f221bcc62d15f9 0x40a1bdc4910d0e 0x14ac2cc41038c0a 0xc840e4439388ee) (w 0xf7615f80d6872b 0x4ee2d686830275 0x14da1f5c1250979 0x1dc0b8421d843a)))))) (q (q (q (q (q (w 0x193c1e98a5887e7 0x131c027859c8803 0xf24110440b898a 0x21a40c58d088443) (w 0x22c42a685c1119e 0x7b40fa83131556 0xac662830d03c6 0xc344b14423805e)) (q (w 0x258a211c4ed0846 0x4f45ac443589da 0x187430f86768897 0xfe401183b288ab) (w 0x76402343b387fe 0x16ac32883ff113e 0x11f41e685c317de 0x22c408f84a4808f))) (q (q (w 0x766479886b03fe 0x289c40687b5008d 0x1acc41a8833107a 0x25ac4b7886512da) (w 0x250c0928d95026a 0xc4c46886c701d2 0x108c2ab8561061a 0x157c4bb8ae7005e)) (q (w 0x2342023c30d0846 0x119e18684230ac2 0xefc1578b2b0ff9 0xddc34a86e90e2a) (w 0x257c09a82f3031e 0x23cc4a18ab9045e 0xac23383130d8e 0xc342118557005e)))) (q (q (q (w 0x108c1868b99008e 0x1c24d8d7c808f 0xffc01180730e8a 0x3a41e68afb07f2) (w 0x7640c58be0877f 0x22c42a688d110d6 0x155c01781ed03ea 0x11c0ea84230ac2)) (q (w 0x108c2af8977061a 0x367c1868435061a 0x62e3028962808f 0x258a0ecc30d12d5) (w 0x25844d68605076e 0xbc47e830d1426 0x12743c04047808e 0x11e02384fc876f))) (q (q (w 0x11a211c12b1035 0x11e186888b09d2 0x2ee2233c06f18b5 0x1964314449d8936) (w 0xc5c023449f879a 0x203452380e0808f 0x88426540e18c9a 0x28ac406849e8443)) (q (w 0x127e035806f0fd6 0x12963258557021d 0x1bfa0b1caed02c5 0x31f21b6c6c506da) (w 0x1152255c601074e 0x32bc4aa445588fa 0x13061d38c4e8967 0x281a29bc52d0f79))))) (q (q (q (q (w 0x259a001c0030a62 0x2e0c44a4531861a 0x151618689648a73 0x151e4a5802b1299) (w 0x15b6023802b0fd1 0x30ea2b9ca271875 0xac5144589874e 0xc3c40d459d98aa)) (q (w 0x1854017459f8ffa 0x96612c802e8b5b 0xeda03fc07f005d 0x17ec69c43b78a7e) (w 0x1bc436387208b8f 0xa3c50745e38de6 0x1ce2147c4930b12 0x25922fcc23717ba))) (q (q (w 0x29c230ac9670056 0x2aac178461b8e2e 0x1886170832f0686 0x1732313c55f0275) (w 0x1afc1e246298c0e 0xf345ce46398d82 0x128460184ca8c77 0xcc59144a19456)) (q (w 0x85c1358d468c83 0x1ff2135c2710426 0xac3d04271860a 0x4c10b82f304d6) (w 0x84e27289050426 0x22141098305105d 0x246c0068013002e 0x5c00680130ffa)))) (q (q (q (w 0x3418687fc8427 0x1f0a10bc0170026 0x183c017426b8c16 0x84e10b82128c1f) (w 0x85e65283cb07f1 0x34c231fc63f0b9d 0x2034655464781fe 0xc76535831c8cb3)) (q (w 0x5c3fe830b0425 0x1ff2006c013001a 0x12ac22840138616 0x164200bc47d0a4a) (w 0x18d450f465d9906 0xf5c2ea46618746 0x146c64043d78bae 0x198e340897a8bab))) (q (q (w 0x20ba183c3070ff9 0xc344cb43098612 0x147c36f46658ffa 0x4e009881a8cdb) (w 0x1982332c66509ca 0xad433346618a5e 0x2d9a333c5eb0bca 0x19be2f885ff1642)) (q (w 0x12c45a586630f95 0x13b40a289968cc7 0x106420f846b09d6 0x9920a2c00d0826) (w 0x1e5410c89970cde 0x16743f48c550732 0x1064209841f0cca 0xc1c40d4265801a)))))))) (q (q (q (q (q (w 0x1f0c235826509ee 0x1064209841f028a 0x13dc0094145801a 0x104c20c841f08d6) (w 0x13b42cf4265801a 0x19bc3ca80050fd2 0x15b410c8399028a 0x9944cb866518aa)) (q (w 0x104c20c841f08d6 0x1f0a0a2c7c3001a 0x18043ff8b67135a 0x10641cc841f0bf6) (w 0x9960a2800d0826 0x1fa4277830b1035 0x10643328c55000a 0xb843ca841f0826))) (q (q (w 0x1f0c3fe800d04ca 0x11f425584ac84cb 0x994138882e860f 0x11ae277824c84cb) (w 0x1642256c64d0f7d 0x1ffa2cec47d0ab2 0x1e941d983cd04d6 0x2d9c31a8d291642)) (q (w 0x8645d086db0b22 0x41cc838f0f2a 0x1ed441a8a310c0a 0x1fd4663883d1522) (w 0x10643328c550ada 0x265c006841f0826 0x9ae0a2847d04ca 0x14b400d850d0979)))) (q (q (q (w 0xe741cc826b0a2e 0x1fd430280010fd2 0x10643328c550ada 0x265c006841f0826) (w 0x6e009814504ca 0x1fa400d84e90ec5 0x199462a86050002 0x3420f84130832)) (q (w 0x4c0a28265132e 0x1b5c1c4867e8037 0x173c11a828884d7 0x18bc31c8b670536) (w 0x232c13586e10c5a 0x16642c8855d0ac2 0x13a43b1855508fa 0x9c44178125097a))) (q (q (w 0xe741cc838f0432 0x28c430280010fd2 0x209441e8a91106a 0x4c0a28cc71076) (w 0x1fd400d86bd0ff2 0x315413289970ada 0x107c20984190cca 0xfac184401b801a)) (q (w 0x1fa4009801b0a2e 0x9944cb86050002 0xe743328c55028a 0x107c1cc84190826) (w 0x2aa42e34013801a 0x103200dc493095e 0x1a0404b41458912 0x99636d80978d06))))) (q (q (q (q (w 0x266c6b4804918a5 0x148c28c847d0646 0x494178426b874e 0xc2608e899884e3) (w 0xe2603d80850ff5 0x2c021c7c3d10af1 0x1cf417486850d16 0xe662928a0a85d3)) (q (w 0x2a0c5138a81095d 0xece27789c4873b 0x1662206c07915e5 0x33a209c4770a52) (w 0x166220cc0d908c6 0x2e3a20fc7e7150e 0x1b82231c55d08e2 0x6e21a3c3470c6e))) (q (q (w 0x18a20d9c1b31762 0x11142e841b98b5e 0x1c7a244c0ab094e 0xaec05f44a78e0e) (w 0x21243ec8588817f 0x216042802e8577 0x295a04bc0970a85 0x1394056450d86fe)) (q (w 0x14664ad846b0a8e 0x1772291ca911011 0x1ea43a98c650d86 0xe8c25745438f4e) (w 0x28f462886831582 0x1fb43f58a83148e 0x33642cc82c30582 0x143c2b1863d0bf6)))) (w 0x2a3c47d0c9a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,9150296699128104280149),(2,6235476935654773530676),(3,1769950938648330244),(5,117658348609669),(6,163),(7,119860593524869),(9,9798992004),(10,119860593524871),(11,4612140935322375200841),(12,119860593524883),(13,31133234447846166000902212),(21,16979255381),(22,9408965512752537133215),(23,168),(24,5903665252851260727429),(26,1040442026183917703),(30,70126147164364328548991125),(31,631419546256495266526410383522),(35,139102516093015),(37,16643981337),(43,574468863360725217921069293734),(56,4612140928723895656465),(58,815247201408360601),(62,7416311777694326096007),(63,13490004103),(66,10268778629),(67,15436030057),(69,5030592243528567605032049909596305),(72,1121523314164293729),(73,1445708812874547232),(74,6641544022998964535348),(75,309517654655852345189689081929),(76,15089778950056423038980),(81,56825896815999337094086789),(82,981897979001675909),(83,76472675473262179528188052),(84,1139510222534189209),(86,12080840756),(93,3579082729299630088217),(94,113260906021007),(95,1076473571243581574),(96,13208440781555660283974),(97,9335097462316812542088),(99,1842008532686258180),(100,67102393548584484380786833),(101,76171514145718916993065096),(102,123151745196057),(110,16644243576),(111,67103463518288104782012566),(112,124826276816636176448954430),(113,378854991757508693059210297365),(114,846776247426293908),(116,67),(117,981886983952621719),(120,224857241894961),(121,117661972979867),(122,968373436358566035),(124,623997043881729379004184961193),(125,1193490186344906756),(129,126457259958377),(130,810731501515096085),(131,16643981365),(134,64381867651527906635710611),(135,33249297399070480161701920),(136,136895640551477),(150,623991905946996022877976330372),(153,15089828501747556081668),(154,9334867748498441519252),(155,1585388571379441696),(156,86867257270295),(157,572013783833829449),(159,1148540514217484342),(162,70125261608051102956265608),(163,8818584112557280452758),(165,102762421323924269040902169),(169,77380587633854580723564701),(171,117658348617879),(173,954848893111279751),(174,114854631251345926030852133),(177,520010609877134895316269239687404719472671),(178,5213205741062439599101694346436777),(180,1144051209650290712),(185,13208945174268498165830),(187,9408956492908697215096),(188,38388006895679902000422967),(189,257522661221316976361771155487),(190,1153061709319733421),(191,67103020796430335752716433),(192,57429843203459589640183950),(193,6420241645857945133211),(195,2109625640725028670359478737354774),(196,77380661294709194334920854),(197,109959283810358),(198,74357129229057803783684231),(199,77380661434346622715986068),(200,1585320401457348681),(202,716156463525953590),(203,9335083949870810767524),(204,815247201408360596),(205,8265145769249046364316),(206,76472675473262179326828689),(207,6383334645262242160775),(208,136902686982168),(210,38387896215219308503482400),(211,9408961004756541432034),(212,2576170584952838601561957374214188),(213,53199193144132843315757192),(215,4686036001307274756144),(217,623988277361513036796581281932),(218,85772108308513),(219,33249445004549917436936224),(220,1121523316177797284),(223,761166618121920597),(224,31133566511758590756855830),(226,6235476934005506089033),(236,15301812324),(238,136894029938741),(240,1585336894332592145),(242,1008892084880678937),(245,9150233644883486449693),(248,1585320401322582033),(254,860289795288826018),(261,15089819494550180372486),(262,12987070831176628568093),(263,12544348973408069525524),(264,14093884496544365551703),(265,1335320),(266,4549872033103966259350101494120514441735381058),(267,886464203882927368394676707396),(268,124804368744580),(270,2515281262251981731506388558430236),(271,1819512527667970077),(272,59157582658987022389330030969271533572),(273,15033171993),(274,1315106069726666756),(276,13134568226422340083780),(281,99517413433477),(284,6678505071188846551193),(285,12080840758),(289,125354526933047),(290,1324114368627269638),(294,1474712),(295,126455515504774),(296,83571407052824),(297,126034501659974905484714052),(300,96768164659336),(305,1153058409374597174),(306,940872212773717115899065573449),(307,32038674285319895036256262),(309,33618195127842923031292698438509003805775930925122),(312,959370086871089305),(313,102266259734690),(314,138554371514557),(315,20605184100368234344513846969725632540),(317,38387490274247046858850308),(319,881501563393400308432514744324),(320,257519336601526065335468851208),(321,38386973855493775927353414),(324,77075699505508196780597405),(326,250093207855174734044971270217),(327,267426484357436314166170918985),(331,8744747577974843482260),(332,1121527164602982497),(334,1657381842846081063),(336,1031444175731146949),(337,61147003097275227364555517762478899266),(341,1022438075987558469),(342,74659729681894429093699748),(345,1148554809681158351),(347,136895640698934),(349,115154169283444343027966025),(357,97318457376933),(359,262470492295739760873408970758),(361,16913375373),(363,29961965646353279914391515904291907012083186728964),(366,1441185969645813777),(367,102266662445202),(369,262474421489161483201370275844),(370,5172633493308243056721180897829014),(372,37782326446705681499455508),(374,105016045453470),(383,188022797295683),(387,4612140935321771122758),(388,8301850071023783952520),(394,309516445619338758067348619332),(396,14315123807345938309124),(397,1720444882952626235),(398,4686036011203483730014),(401,12101519022650443767878),(402,12618144956902162448454),(403,77077544396104293640642719),(404,77380661420849021262217422),(405,77380661420850670529659086),(406,1585320401322975249),(408,1540282755714834454),(412,1711436584052023325),(413,98966247497780),(415,1540282755446136851),(419,1711436584051908637),(421,126454038577207),(422,1711437685778645084),(426,1607845547359404112),(427,609136323133350497794323972231),(436,16644472884),(438,1720444882952609847),(439,1117018059967373385),(440,41875387953297747603042936128674201757),(441,8560329677933764706449),(442,1148522919883980959),(444,1031448570488528965),(445,881479806750249125659288428580),(446,140754200355045),(447,1616862093603823717),(448,1121526065091354820),(449,136904297594904),(452,7895967656007152246870),(453,31435871731117794429165575),(455,2150190459327906030924700880265220),(456,140754200477925),(457,12986944719391476154397),(458,57430950143215849929097358),(459,13208337187768711438383),(460,9372080965826292457557),(461,896305396087570564),(462,1032473428561973810413603160100),(463,10200989749),(471,9150287688079015387221),(472,16711950389),(473,1144051204818452564),(475,1148538315798208669),(479,487341180580491557492088282619629269090320),(480,954875284611965060),(481,1026932878649892996),(482,37782953658532082238308398),(487,837766848812695697),(491,7261909808262209505806627541467208),(492,15435874329),(493,14462706768234515324934),(494,7674566190327676338225),(495,31133418946815949248544841),(497,1657384043480358929),(498,1148554809546907817),(501,8117526774614708363417),(502,963883583378350214),(503,1035941177416278159),(505,5903647236803349586055),(509,38388006895682650913603639),(512,13208337187768913027151),(513,103366241001619),(517,56826647007791321735487001621160362056),(518,8560329678483520364679),(519,15053020595190753755202),(521,12987070831176427577376),(522,12101532540045925859396),(523,267426484283635819374929559620),(524,7637744768020833730696),(526,32946955232168386186657838),(527,2089328377352247371384348601483286),(528,9372081033455251226793),(529,64381978300462753186365464),(531,6678392464703473762332),(535,1004420378876600466),(537,9408961000907847622825),(538,117108256604214),(545,1860056470931497033),(547,206716307038281),(549,14647106643980540108804),(550,31133566520768538924982345),(551,136894969708568),(552,1873550777609060432),(553,3726679198787932069917),(554,1657383493724545097),(555,139648178307127),(556,138548666662967),(557,15237582619218283315238),(558,13422362677),(561,29319661214948090383171606),(563,99135754586070623149301765),(565,16711852212),(578,1585320401323089951),(580,70126146921143557438939268),(583,13208364209916567248966),(590,1540282755445891091),(591,58654294939653462651035739978771669001),(592,68626588210679803741823939762308300822),(593,38388006895683750760792096),(594,72241545438258660578295840),(595,1157563658740170975),(597,15385147562959034818633),(598,108203546796935026035056713),(601,14020336212679850819691),(602,15348154987922225438742),(608,13134563722822712729673),(614,574473397570472579475550011524),(615,109960827248721),(616,1711437685778513980),(618,5192928279894472839715865408880791),(638,15033376864),(639,486445940870971409),(640,1531276106215890964),(641,9408979025202096079020),(642,3449173),(643,4686035998007800537108),(644,33551491928950896100589612),(645,126455716831366),(646,572025879065829446),(647,38387453493361538668937248),(648,1603336998251765833),(649,8560325171035266678918),(652,136901278269492),(656,8818588598565325815944),(657,2924897),(664,14362288214),(666,8560226109437798056007),(667,37782658542149351095140381),(668,14362542166),(673,7748690119767936687079829908586562),(674,14228070484),(675,21103644623548494497910622544781099040),(680,702645110458204181),(692,3579082729299630284831),(696,2555846082366163931527589801771038),(697,15385071003415039746116),(699,38387896242240905932324934),(700,32039670540121858879045636),(701,15717068780756244143063044),(708,107598382910852910686052425),(711,1153060604975915181),(714,13577299091390355546160),(717,67103020661321796974485639),(718,12986944727639021772873),(723,3579078225700204052500),(726,15638241481),(728,15436906723),(730,59152755433121046056936128967443071012),(735,139100368904339),(736,139102516584605),(737,13208364209366677250121),(738,8707908164913420738729),(739,12101528030949210136644),(740,9076870068535266394247),(746,1711436585126076507),(748,1139547610492682294),(749,38388006927213894478315558),(750,1720444884832018526),(752,12544348966810663755796),(753,9335169523762027266236),(756,1071984270166769830),(758,1148557009912176828),(764,8560320691626036068485),(766,1540353673946349638),(769,206716307021897),(775,15638257865),(778,139102583947318),(781,1148557009912389801),(784,6678523079537558454333),(786,12544240880419607224340),(787,572013784035156041),(789,54708505568571484302647369),(796,4612240021110173220910),(797,31133418946813199529541654),(799,9335083949870273822884),(800,76171071437359853291774085),(801,37782916796576829731733536),(802,10200981528),(803,14647097636781151133702),(804,138554371571884),(811,14093884496543895789647),(812,1860043277530161225),(813,13503584176538181550126),(814,29319919527918515213860884),(816,14021056788617746817097),(817,2535568626940742411793932958859284),(818,118207298977924),(819,76775866388575340004491462),(822,14020088513048997437500),(846,1022438075987951764),(855,8560329705974398263431),(858,1585320400987488287),(868,29319919527919614859722784),(878,208915598770235),(892,3579082729299630088214),(898,1585320401323032593),(904,1153061708313116862),(914,1751936540138848260),(916,14352044320389790793794),(917,117653515968537),(918,1787965337157812228),(920,1823994134176776196),(921,125352715067446),(922,1540282755446382662),(923,15385147558010427047996),(925,1585320401322975264),(928,3579060210201847570461),(936,3547409),(937,14499618272979467206722),(938,4056900392826512081655089433968712),(941,5866771764703841648776),(943,4686035991410394767380),(946,9335047910074916995096),(947,115465033918161135642271766),(948,3547421),(951,3547423),(952,3350817),(953,3252517),(957,3252519),(961,1819512527466643500),(962,1842030525603495980),(964,1026930674592751688),(965,107598382910851810973032521),(966,37783433305411993916112928),(968,72241804224151581202047130),(975,3547457),(985,3481929),(986,3514697),(988,14942340130748496445506),(989,14610298737421724516418),(990,37782658542159797328248864),(991,108202919607636519910301769),(996,31133234447846165530722324),(998,3481957),(1000,38387195193896963441631249),(1002,13208364209916567396390),(1004,3449189),(1010,1148557009912299708),(1011,12618036865013211799574),(1012,954843394345042004),(1021,963850593599782998),(1022,80273342496822),(1025,1544788004811014176),(1030,3383655),(1033,3481959),(1035,12987079838376621506589),(1042,3481969),(1045,1860053722890649650),(1046,1008886589873487968),(1051,4686036011203080978492),(1052,1531292598890307652),(1055,29319661219441793063763999),(1058,66497856833787026402869393),(1059,12081062043),(1064,631419243840446821342454792354),(1065,1031448572636463213),(1073,14093884498193632993367),(1074,9408965504507206557855),(1075,1724939137671037008),(1089,12987070831177568526409),(1091,12544240884268099248148),(1094,12544348975607361216585),(1108,846776246755074181),(1110,1148557009912316094),(1136,210015244632123),(1138,13134644787616005259300),(1141,31133566480230643780583444),(1143,1148555905836744852),(1147,33249445004552116728627268),(1148,1657393389127671825),(1151,9372081033456257925344),(1153,1585320400853245984),(1159,9187550532977523703905),(1160,77380661434359819607163038),(1166,8523364128893101547655),(1169,9371972920119111884869),(1172,25233924197),(1173,17046167583),(1177,13135149190774271000612),(1181,1720444885033345118),(1187,959366238378991749),(1195,262470492037476332793191866412),(1199,1031423831812808851),(1200,125352446599222),(1212,9445746363622755115089),(1217,5172633493913296334410189438967863),(1219,13023838211936606199833),(1222,126035018141776923609833493),(1227,1116972980930379896),(1229,12101532540045925842952),(1230,8560320698775009263765),(1231,3579051200253008257049),(1238,1040457421158785193),(1247,1819524075560099884),(1278,13208422760010325221414),(1287,12618036868861838114889),(1289,126451958226998),(1290,1148555905367113890),(1291,846776247090651269),(1292,1720444885033271358),(1293,4686035992510107934751),(1294,1540282755446382614),(1295,114860497212369227316109380),(1297,1720444882952806462),(1299,3416421),(1301,3383639),(1304,3416445),(1305,12544240884268099321929),(1306,37783433354953239219109968),(1307,37783433354953239219109920),(1308,131401304367238),(1309,1071984270166614182),(1310,1720444884832018494),(1311,1540282755446104086),(1315,3383679),(1316,3137917),(1317,3121509),(1318,29319661241973535297241117),(1319,12617964806318856790047),(1320,3121521),(1321,37783433363966486458892368),(1322,1148557009912430812),(1325,1121512865716142152),(1326,84120693276744),(1327,65976335400984),(1330,84120693375048),(1332,65977140707352),(1335,37782658519625305644466208),(1336,140754200354985),(1337,257520848017045989605989679112),(1338,3137889),(1339,38387896242242555669512224),(1340,1544781406935744532),(1341,29319919473862673959354400),(1345,3416405),(1348,1873550777474744352),(1351,1873612350461542432),(1352,3514721),(1353,37783433323421443348201508),(1355,3121493),(1356,9150598490336890331256),(1358,1720444884831944759),(1359,1720444885033271351),(1360,1878069770868924493),(1365,689132662241525788),(1366,135802303979668),(1369,6235720160275651002503),(1370,1603340847884836900),(1371,3023207),(1373,9150274193224595308596),(1374,1607844447579144240),(1376,262470492037476332793191841836),(1378,117110606307475),(1379,881516070503235676836121051156),(1380,9445872513898734067869),(1383,110511187230806),(1384,84120693293128),(1387,8458396230616527526634116325482564),(1388,1026904286313685016),(1389,29319845709414273399390228),(1390,3514709),(1391,140204713124072),(1392,9297843613625530097688),(1397,2941285),(1399,114860497212360430753120276),(1403,13135149190774270754852),(1404,7822108621017824526366),(1407,38388007008281438160666684),(1410,1026930671908069430),(1411,86871619936289),(1412,3449175),(1415,3449161),(1416,257520848090832965900827885576),(1417,257520848017045989606123896840),(1418,257520848090832965900962103304),(1419,9445881522749001547998),(1421,15385147564608570490916),(1422,9150301217023463555192),(1423,1531305793096949828),(1424,9298203974172413624516),(1425,9298226493818341236872),(1427,1139514621721690274),(1430,1474585),(1432,1878069772278267964),(1435,37783433305410893599178784),(1438,257522661627167870579594543126),(1440,1026930671908069381),(1442,272378244514514778272773226518),(1443,38388006850642804537008153),(1444,7221379674952900441184299689615428),(1445,37783433354950489835978772),(1446,15200680126069894455316),(1448,13422362649),(1449,17046683673),(1451,851279847053607069),(1453,10469212185),(1454,29319919527921814218211350),(1455,1711436584052219964),(1457,32644834489262066062721056),(1458,257520848017045989606124191776),(1460,30528956027997586176131104),(1461,16912449561),(1462,29319845709410425108693012),(1464,99517749108884),(1466,14227767321),(1467,62870636653085369849487502),(1473,14362001433),(1474,9445881522749001547966),(1475,12618144956902162473030),(1476,702614874425565238),(1478,16912449589),(1479,29319919505397767626555414),(1488,1711436586065633372),(1489,13909417055807135875151),(1490,14227767349),(1493,1108009767241474203),(1499,3579082729299630407711),(1501,13208422760010325221446),(1506,6896633338210592205112012689809490),(1507,4686036011203080994878),(1510,103366240018453),(1511,1035944471051493460),(1513,9076843046387410083975),(1515,124807187701924),(1517,12101532526851450347528),(1518,124806717800596),(1519,108202919607636519171989542),(1521,1711436586065502237),(1522,1135011021691650204),(1523,12986944727638283100185),(1526,9445881522749001416894),(1527,13208332683068834390054),(1531,138548934582326),(1532,1135017067729715261),(1533,633902378211913112409670434975),(1534,1720444883154198590),(1535,15053020599039849799746),(1536,1139540462862303411),(1539,1657385142991790097),(1540,138554371571901),(1541,130307430523052),(1546,1031427681311695017),(1550,76171071275208273185276037),(1553,1711437685778587708),(1554,126035128849273411945013284),(1555,208915598762076),(1556,1711436584052031547),(1558,9408911461862038323398),(1559,1603340298196131876),(1560,1139542110049312935),(1561,208915598639163),(1562,886453928013460644046087569431),(1563,108202698242201286787850313),(1565,13134568226422474448964),(1568,881516070503235683983752314957),(1569,1004420922859765790),(1571,940942028867007175288410374204),(1573,1144031963700273247),(1574,15089819494548301324294),(1576,1720444884026376251),(1579,9408947493957323702462),(1582,37782769240641937905057845),(1583,4665484109443757495728421985124487),(1589,9408884439712303276198),(1590,13577366645385034596400),(1591,77078245480477032680317118),(1592,12987070831177568526368),(1595,138000857333908),(1596,1134960438653132854),(1597,29319919527919614859411478),(1598,126035128849273411945013316),(1603,29319919527918515347783700),(1605,74357498236005667501842567),(1606,38387896273767753061204000),(1607,66498484090639526938181777),(1608,62870636662092569238446220),(1609,7859128224801036189853),(1610,1589840495839526974),(1612,4612140935321771122724),(1613,107599010100150317097787465),(1615,1067478469435760772),(1621,1612345298024783945),(1622,1245237),(1624,103366240968851),(1626,846776247694631065),(1627,38388006945228844958449744),(1628,4686036001307274756156),(1630,1117009813630009368),(1631,1589822351347335190),(1632,15385147560759206117436),(1636,544988887534608416),(1641,31133418915280302805082134),(1644,33249297399069380650074144),(1647,4464580493531446640672),(1648,37782916823603376103587876),(1649,1032498818955718821412696924233),(1653,1585320401322614801),(1654,562167573797991605099480959979389916266540),(1655,77380587633858430155210914),(1656,5866753748655930482824),(1658,8264857501485405077600),(1660,1031427680908943508),(1662,4612235510914549547037),(1663,31435650392701960785756168),(1665,215421516141055859897210675204),(1668,6235715653377287422097),(1669,107598235323386772274618404),(1674,140204444549345),(1675,116010624778388),(1678,117106042126360),(1680,9335097462319832539309),(1681,1585355586030764112),(1684,119687567288493311217205314),(1694,1657381843852976176),(1697,1121520016099434630),(1698,8560104494653659881605),(1701,1711436585126027349),(1706,14093884498193162887207),(1708,13577366645383625285680),(1709,1711436586065633325),(1710,1720444884832075831),(1711,1657384043480219665),(1714,13135149224309576998980),(1716,1657384043480211527),(1719,9335083949869669654692),(1722,119688268305299409180672066),(1723,14020088496555383365692),(1733,59848285192545700758487175),(1734,193520556818449),(1737,15385039471619370270793),(1743,1245305),(1744,59243416400319521383055493),(1745,1711436585126035509),(1746,10201538584),(1747,123615801299341883471872004),(1748,17046683769),(1750,16912449657),(1751,77380587633858429484122274),(1757,13134550211474074664996),(1759,633902377326244210292368334998),(1760,12617964804669790674951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2714887 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x254a2aac2c50fa1 0x19022b6c5fb14e2 0x8c42e585cd087a 0x15602a824e8b3f) (w 0x18a631785f31875 0x1cea31ec0f31755 0x321a320c4ab0fda 0x12337ca370d06)) (q (w 0xf5a2b6c9550ada 0x203452383d78a86 0xaee15d82648a87 0x1cb205fc46d017d) (w 0x337a035c06f00d6 0x182c017406f83da 0x19ee3c887148c17 0x1ba07dc0fb00e5))) (q (q (w 0x234017468588fa 0x14602882668d13 0x99e2b184710b21 0x2082345c089005d) (w 0x23e431785738ae6 0x2adc33b468d8bee 0x362c0c181ca8d1f 0x7ec0aa80af033e)) (q (w 0x33bc15c8b168307 0x1eea0cfc6c70e1e 0x28c4623406b80d6 0x15cc33c41cb944e) (w 0x301a15cc64d0be6 0x10fc1e045738c02 0x47444840398072 0x189221fc949116e)))) (q (q (q (w 0x2a0c1d3862f0452 0xa1c0fe4229944e 0x7b467e41fd863e 0x13143438c34863f) (w 0x1b0e4068a2b0996 0xfb61f6846518dd 0x8dc00783bd0c7d 0x18fe093804088cb)) (q (w 0x45e08b81270025 0x1b2e449802b1129 0x274211ac2351add 0x108a368c9c10056) (w 0x48c4cb44238232 0x100c3f44115822a 0x7e408e8a171566 0x1a5c367803e8247))) (q (q (w 0xfce0a683f2807f 0x8dc17882db0025 0x5cc38a46cf85ee 0x108a0b9c6bb0d02) (w 0xb840024423824a 0x17e609585f88daf 0x36fa256c5fb0959 0x17ec07046d9801a)) (q (w 0x118e1e4846281c3 0x9da1cec3a70739 0xbfc11042778852 0x85630082148443) (w 0x62a0b1cc2f02c5 0x367c00084f3061a 0xb4c14b81b285ff 0xb4e30e84b2852f))))) (q (q (q (q (w 0x1a5c50a82a90bcd 0x3c00944b38d56 0x26b411784cc8bcf 0x9a45f244cd8b5e) (w 0x58458484c68dc7 0x19342ee8c8d10ae 0xc1468141618abe 0x1fb454184af0052)) (q (w 0x124c6388c8718f6 0x1af45d046e58a4a 0x18241dc85cc8dd3 0x124c53c87e68773) (w 0x189624986248c13 0x13d4375cb6b1145 0x2a0c5138ac68de7 0x61429d85148def))) (q (q (w 0x14ee6d68a068a2b 0x512146c47d0519 0x61433d4145876a 0x50c59e43b58d9a) (w 0x8ac0d9467b87aa 0xa5c1c085cb0072 0x167c26640398b5e 0x27dc4f681b38b5e)) (q (w 0x17c44d885fb0c02 0x45c11380348457 0x116201ac1990512 0x27fc002822b09ee) (w 0x24fc5c685190952 0x281a115c9750a76 0xa5e4ba84ef061a 0x281a22cc1ff07e5)))) (q (q (q (w 0x8ac4e98dad09ca 0xb3a14bc2971386 0x12dc2588495092e 0xcbc10d8ce0859f) (w 0x125631782f105e6 0x1fac5138a4702c5 0x1efa0b1c1e10fda 0x2af464d41e18a12)) (q (w 0x2b229dc62f08f2 0x15940d246cd89ea 0x14da37dc36b03c6 0x121229bc1ed0686) (w 0x2cc2380c561197e 0x250a383c7ed0d06 0x253c28c894902f2 0x2534277894b0d9a))) (q (q (w 0xfd439a471389ca 0x1fac5418a2b095e 0xfd624985910fda 0x3ce07988470d45) (w 0x28e405e805d0bd5 0x3cc0e681d303fe 0x250c2b488cf012a 0x167c25387090e06)) (q (w 0x254c15985af0532 0x1adc30085fb12a2 0x2574492856d000a 0x252c29284930e26) (w 0x255427284ef129a 0x1464366894f0da6 0x2c5202ec0ad1292 0x2d9204ac4710792)))))) (q (q (q (q (q (w 0x1b2205ec4710796 0xcea079c5590932 0x1a944a1895d0e26 0x13dc056405d80ba) (w 0x17f438a405d80ba 0x2f9a056c6990922 0x1b1c39141d38a5a 0xcee23885968567)) (q (w 0x1b6a238cd09005d 0x10ae29485910856 0xfba02ec05d06d1 0x117c2cd436988d2) (w 0x35c0678439091a 0x28ca03bc0af00ee 0x46410c40cf8af2 0x8661f488508233))) (q (q (w 0xfbe5eb899d05ed 0x172060c0c10bb9 0x524009443991de 0x274c11589c288bf) (w 0x123629284b088d3 0x93a24cc6bd15fd 0x15d428a42b18562 0x22ec17f88b8894f)) (q (w 0x14562b28a188963 0x22e228cc2971145 0x2c8a2b6c5250a5a 0x10f401e86150812) (w 0x18340dc85cb0976 0x149408845758b5e 0x3dc25d896505d2 0x446a14111867a)))) (q (q (q (w 0xf9427a8667025e 0x2594174852512d2 0x16bc30686a701ee 0x13bc1cf412f80ba) (w 0x4445908411025e 0x16bc3068975067a 0x8bc02e803b0436 0x11ac30a403b8aea)) (q (w 0xee2ba822f0076 0x6e42e583bb0c91 0x34a088c6070b5e 0x305416587fd17a6) (w 0xfbc56280ab0412 0x1184236814704e6 0x199c15a8c310822 0x1a0c19283c70bd6))) (q (q (w 0x291c3b382110262 0xdac3f588d11456 0x25dc2af850f0b2e 0x7cc56f85c10bf2) (w 0x192c2c588f30d4e 0x348423e888b121e 0x13bc26c8967049a 0x8ea055c5af0c0e)) (q (w 0x258c055861509ca 0x16bc0b2892681a7 0x34c4b180ab0c2a 0x2ae30386a70d72) (w 0x34e27584e10c29 0x25a427384dd0c29 0x2cb2055c0d30156 0x181c2d7859f099a))))) (q (q (q (q (w 0x222c27384f10156 0x4be493896909ea 0x10ec3f68d230071 0x14941d083c11982) (w 0xe20a3c607099a 0x18b4220864303aa 0x22c40a383811642 0x11f402e8741067a)) (q (w 0x259c01d8963099a 0x25d429284e509ee 0x16bc055859f025e 0x133201cc9650c0e) (w 0x181c2d789ad01f2 0x51e27b839e81f3 0x3e402e8039073d 0x2ac30385af0b3e))) (q (q (w 0x162c055871e8073 0x13bc11d412f825e 0x442104c0390373 0x8bc07285cb052a) (w 0xec09784330412 0x136405586070b5e 0x259201cc37d0072 0xe4493403b8a4a)) (q (w 0x2ae118802e8073 0x3a06fc58101bd 0x1bcc4f0400f877a 0x4be01589c68223) (w 0xea104c60119fd 0x23440ab870109de 0x35140ca403b92ce 0x155c65f8c7082af)))) (q (q (q (w 0x177c275871512ca 0xfc1ba86a307da 0xb6c07780e716e2 0x55c445815903e6) (w 0x18426989670076 0x18343538091078e 0x18640184ca8077 0x9cc166863d0191)) (q (w 0x155c38a83270bbe 0xa1401f837500c2 0x1494202825f04ba 0xf1c006896509f6) (w 0x25a444581f312ce 0x9a401f886480c3 0x22c42ab81290332 0x258c23e8537171e))) (q (q (w 0x222c0f9806109d6 0x2441e3803912d6 0x25d401d860d0d4e 0xee4b3800d12d2) (w 0x1864b1830712c9 0xe44b584ef09ee 0x138426c80608193 0x184064803a80c3)) (q (w 0x25ac4b48975078e 0x13ac4b1403b8072 0x2e3c4b2847d0193 0x1c042b081e30a4a) (w 0x1844b3803b11a2 0x25ac4b48975078e 0x1a9c35c871f0072 0x924635403b8c1a))))))) (q (q (q (q (q (q (w 0xd405d88d081cf 0x13ec44584930a4a 0x2d5c6498cb512ca 0x2ee4b38969001a) (w 0x285c213869f1915 0x64c5ab81990176 0x83a077c0e7001a 0x14144b2888b0202)) (q (w 0x258c42484eb09ee 0x22c429685370dc2 0x18bc25f80ef17ee 0x25a44ba803912d6) (w 0x1902077c60d0d4e 0x2594445852503e6 0x138426c84e512c6 0xe44b580ef12ce))) (q (q (w 0x1c7c077c97512d2 0x183435386b90076 0x40654b82648077 0x258c0828601110e) (w 0x41631784e109ca 0x25e3178601012d 0x4144b3849303ba 0x7cc3de410580ba)) (q (w 0x13ac4458963067a 0x25ac082896509de 0x2592082c05d0072 0xec08285250372) (w 0x259a01dc96912ea 0x13bc2728965037e 0x152c34e410592de 0x1c5418a813f0742)))) (q (q (q (w 0x197c1bb803f0b52 0x4a40cc82690866 0x1844b384fb0272 0x222c59680ef078e) (w 0x180429b88b1020a 0x183400686a707e2 0x25d44b4803912d6 0x2a5c10740618076)) (q (w 0x2ec5fb85510dc2 0xb6c3648557064e 0x101412e822d0736 0x3bc1e3809107c2) (w 0x124c09c81f300ba 0x259c44585250622 0x13ac27084f712ca 0x1834006806112c6))) (q (q (w 0x25d401c896b0c5e 0x1a9c47f803b12d2 0x124c04b403b8c1a 0x46409a40618a4a) (w 0x1a7c048c249128e 0xafc20685e50bd2 0x19dc33f886b0c96 0x23843c240bb87c6)) (q (w 0x18cc160866b042a 0x1a7c125809081df 0x43c32585e50bd2 0x25bc07480bb01de) (w 0x291c25f86150c02 0x1fc441287eb0886 0x24623e855f0b2e 0x824079851100d5))))) (q (q (q (q (w 0x110c3f68a270506 0x165c3f58a2b093a 0x132a035c55f08fa 0xe9428e840f0266) (w 0xf1c23383f900d6 0x28ac2218b0f0122 0x157c2cb87eb0fde 0x2b7c2e089771162)) (q (w 0x1a9c25f824d0c2a 0x25bc074860d001a 0x11f401c896b0c02 0x1992035c88b03e6) (w 0x2462df8353142e 0x2084378862d04d5 0x202451385170f6a 0x86c07b8d0b15b6))) (q (q (w 0x1a7c2d48bd705e2 0xd4c04886af0d2e 0xe9c4cf88b10476 0x1ac4b384d912ca) (w 0x11f4082888b03e6 0xec06989630c02 0x3a430685d312d2 0xee01c896b12de)) (q (w 0xadc4b281c512cd 0xec2c584e709ba 0xe601c896b12de 0xee35f8559146d) (w 0x1e1201cc039005d 0x4040a5406b8682 0x22ea05dc62f0a66 0x1902069c8b90056)))) (q (q (q (w 0x13c13d40ef8a4a 0x157c5c38863143a 0x3ce1ce8450809f 0x115a080c31f1161) (w 0x27ba082c03909ee 0x280c36b86010366 0x26cc306802b0952 0x172082c9d5020a)) (q (w 0xe40828119860a 0xac107822a820b 0x4160828940826b 0x41209fc3050071) (w 0xc2c01c410589ca 0x41608288a50297 0x26b40b280330195 0x16bc35386b9099a))) (q (q (w 0x13bc22b40338c0e 0x41608289c50072 0x1720abc5590661 0x1a0436f4159827e) (w 0x6645ee843282cb 0xb1c02b41958252 0xfc12480e7005a 0x65409482270332)) (q (w 0xfe306800d0d4e 0xbc402bc69f0865 0x3e20d9c1290332 0x3e630685af0b3e) (w 0x6e643f81b50419 0x14dc43f8b570365 0x77600689ad1132 0x1b8418a85170555)))))) (q (q (q (q (q (w 0x6cc073832f078e 0x180443f8c930252 0x1a7c2d4862f0a6e 0x3414c81a71132) (w 0x18b42e241a78c1a 0x14b429b86e11132 0x664072887f065e 0x69c32f81dd0976)) (q (w 0x23e442e40e58c1a 0x2204117803f1132 0x2a440dc86b5032a 0x394425884d104a) (w 0x224423e813f00ba 0x224c2758893097e 0x1b4c2c58420807f 0x12bc014804e81cb))) (q (q (w 0x28ac5238505067e 0xfba027c8431092 0xfc0724195845e 0x139c44b84d9112a) (w 0x1e2c676403f9126 0x243c5fe8a230b52 0x192c3358a27148e 0x143c3f687eb0586)) (q (w 0x157c1b3859714f6 0x170438b81b5020a 0x11f4300803f0a32 0x225444e803901d2) (w 0x13ac448860d09b2 0x224c273889714e2 0x172c3738c0881cb 0x26b411781950776)))) (q (q (q (w 0x183407288990b5e 0x396126889314e2 0x19fc03382bf04bd 0x2c6c3d7882107fe) (w 0x2f741e386210436 0x10cc12480e70d3e 0x1c7c55588b90332 0x11f431786010a6e)) (q (w 0x13d44db86b90da6 0x26e430686a700ba 0x4fc44986b114be 0x4fc02e86d301f2) (w 0x664277803e8333 0x2ff410d85b4807f 0x289c52385a917ae 0x194c3f687eb121e))) (q (q (w 0x143c2cb864b0caa 0x180443f81b50666 0xd9c2af889908fa 0x41444b81950b82) (w 0x1c5c273832f049a 0x39445188951122 0x13bc26c84eb14e2 0xfc306803901d2)) (q (w 0xfdc1d582d681cb 0x180420e83250b7a 0xcfc5fe836d1446 0x291c58789b90b52) (w 0xa644878a271456 0x194c3f687eb0fde 0x143c2cb864b0caa 0xd9c23e89bd01d2))))) (q (q (q (q (w 0x48a0cac55f0072 0x2364069811906a6 0x113c0ca81e303da 0x13944d08105136e) (w 0x270c27b861b09ea 0xe401f80e51126 0x1494027403f8c1a 0x5e42af85070926)) (q (w 0x1ac43008a68809f 0x3964ed803f037e 0x3944eb80f90231 0x271c01f84a90072) (w 0x71444c40e58da6 0x3e4534889d112a 0x12a4358815909ea 0x39607286d3007e))) (q (q (w 0xac36584f5138d 0xfc25480e50222 0x98416c83ce81cb 0x524009822d05e6) (w 0x2240ff8d0907e6 0x133c382886e8113 0x21da091c8d70112 0x25c19688df0112)) (q (w 0x2a4410780f70246 0x1494424884d0a0a 0x24c1c641238926 0x1d41b188bf03da) (w 0x155c2ae88650c72 0x19c43c483f511be 0x6fc35d862f0ce6 0x48c61386df0dc2)))) (q (q (q (w 0x3a41fd810501f2 0x15a436982130952 0xfc29280390926 0x39427b813f00ba) (w 0x15c65a40938c1a 0x3e404b88bf00ea 0x12a401c8179020a 0xfc24985250da6)) (q (w 0x285c201875480af 0x10fc46b8bf903f2 0x24c197834300ae 0xe42b4813f00ba) (w 0x39429286d309ee 0x8e202bc03f0926 0x86c45d887306e6 0x180464c853709fe))) (q (q (w 0x12a407c89c90c5e 0x1ac456885250da6 0xfc02b81590c1a 0x338a02bc0e50426) (w 0x257c1c440938c02 0x149c06940c38186 0x19c1c48a730b7e 0x33a091c02b0952)) (q (w 0x194c03680491506 0x336453987ed0c62 0x11f41968b6916c6 0xb140fa83a70c02) (w 0x9242908a3a819f 0x34c1a98075196a 0x7d409180cf0a4e 0x180423e89cd0952)))))))) (q (q (q (q (q (q (q (w 0xac06189c9074e 0x149c0ce80d280eb 0x3ca091c4a90a2e 0x47410d80891896) (w 0x2724300847d0152 0x226091802b0186 0x125c00f804901f5 0x114c5b48a7315b6)) (q (w 0x22406981ed01f7 0xe9c03a88730246 0x12a406189c90c02 0x41408c802b08fa) (w 0x11a4015861b15a2 0xe407486b100ae 0x84c01f84a90c1a 0xe1c372405781ca))) (q (q (w 0x1494074855f07f6 0x7d41e7885c80eb 0xf1c20286c904be 0x92419380e70aae) (w 0x183427d803504de 0x14942b488810426 0x64c03a81050926 0x1b2c45180390b16)) (q (w 0x2254072803f0952 0xd601c811900ae 0xbec1d085350991 0x217453784af011a) (w 0x120c33a8a2b0a0a 0x190c421884908de 0x3e444c862f0dc2 0xd0c182805d09f6)))) (q (q (q (w 0x149401a887f036a 0x225445181bf0926 0x162c02b889d0d96 0x12a4306803901ca) (w 0x25c4484035807e 0x12a427080331132 0x137444b803f0a4a 0x2b6202bc03509ca)) (q (w 0x139427084a90066 0x16f2044c03f006a 0x1b6c42487d90c02 0x15c34186870112) (w 0x12a40198899074e 0xfc29284e11122 0xd427284dd112e 0x12400383da80af))) (q (q (w 0x2b6c24b8563003e 0x114c5b481a514e6 0x2474048887f036a 0x3a42e986fb1102) (w 0x180423e83a7097e 0x33c42e803906ce 0x15c4518adf020a 0x224425480331132)) (q (w 0x137444b889d09c2 0xd430684e5007e 0x22041f48182803f 0x155c2b280670122) (w 0x114c146828110fe 0x33c42e801f0d06 0x4141d3889d0426 0x137444b847d15be))))) (q (q (q (q (w 0x226402b88a30c02 0x224401f84a90066 0xd430684e509c2 0x18b41aa8d0a803f) (w 0x2f5c32586f10436 0x1abc2f486970b52 0xd4c04883e90496 0x7c28b852710fe)) (q (w 0x15c451847d0c02 0x224401988971132 0x183427284e109ba 0x46401a803f0952) (w 0x292c374401f8072 0x7e00f802e8067 0x72a01ac12f136d 0x25a01cc62f074e))) (q (q (w 0x21243ec85bd0d0e 0x1265a4805c807f 0x13e292804f0dd1 0x309202bc2f100b9) (w 0x14943178a3102ba 0x23638b819e8113 0x2460598377039d 0x2440d8809f0511)) (q (w 0x30e1a18b46813f 0x6600c80150bcd 0xfe317803f0dd1 0x1ebc2398d6907f1) (w 0x194c28740e59042 0x7e0a5801e81cf 0x8a4472832f1799 0x18041d38a270072)))) (q (q (q (w 0xe9c300803e8073 0x146c35f8a34807f 0x14745ae40f98ab2 0x180405d41058ab2) (w 0x15042a780188177 0x14f42a480188233 0x4fe3948318825f 0x25b20a5c72b1129)) (q (w 0x31720acc01f060a 0x150a0aec5ab0be6 0x2e84529884308f6 0x16ac326862f0be6) (w 0x7c4b641798d7a 0x163434783d68307 0x24ec32b81790a52 0x18bc35e85f30b56))) (q (q (w 0x124c0b0850682f3 0x5e20b0c6bd0a4a 0x292437441798c9a 0x161c0bf417982f2) (w 0x6561e686c282ff 0x172094c12900b9 0x157419d4199892a 0x47608e805c833b)) (q (w 0x67e23d86350c85 0x1e320d3c2db00b9 0x2bba0d8c6bf0a36 0x68a0d9c7cf109e) (w 0x68e29981b30ed2 0x1720dcc34f00b9 0xb8416f41bf844e 0x72e177805c838b)))))) (q (q (q (q (q (w 0x1720e7c2f300b9 0x49402e41dd8466 0x82617a805c824b 0x172106c2f700b9) (w 0x49c02e420f942e 0x44e089805c824f 0x172090c12100b9 0x8b402e412b8256)) (q (w 0x84e175805c8423 0x17210ac2d900b9 0x8bc02e42278692 0x8b611b805c8453) (w 0x172117c35300b9 0x2b2402e423186a2 0x32e065805c8467 0x17211bcb5700b9))) (q (q (w 0x2c9c02e423b8b1e 0x9965e2805c849b 0x172135cbd700b9 0x3d402e426f97ba) (w 0x9ee618805c81eb 0x172140ccf900b9 0x2ab402e428392be 0xa36315805c850b)) (q (w 0x172144c28900b9 0x29c02e42958806 0x8e611c805c814f 0x17214cc2ad00b9) (w 0x2a402e418f831e 0xaae2e0805c8153 0x172156c5bf00b9 0x188402e427184e2)))) (q (q (q (w 0xb5e6d7805c8597 0x17216cc30900b9 0x2b1402e42db87d6 0xb4e17082d285bf) (w 0x172170c63f00b9 0x108c02e42eb88ca 0x45e08b805c85df 0x172178c6cf00b9)) (q (w 0x31dc02e4235846a 0xbd668b805c85e7 0x17217bc8a900b9 0x32c402e430787de) (w 0x24e049805c8613 0x172091c12300b9 0x27c02e40898112 0xe601c805c813f))) (q (q (w 0x1764e0801f1375 0xe4e880031411 0x368218cc5af0771 0x152c00c411b8236) (w 0xacc38843258a7e 0xa22159c6ab0e2a 0x1732193c237108a 0xcd4035433184de)) (q (w 0x27c048823680d7 0x27e294819e8123 0x27aa0cfc683063d 0xcc31441d983b2) (w 0xce4bb896b12ea 0x8aa199c0470c29 0x1a540e7422b8056 0xcee25888c4866b))))) (q (q (q (q (w 0x3aa19fc56f0275 0x3ae5d584d7029e 0x291c51e8c510351 0xb04161847308f2) (w 0x162415c88f71002 0x19342fb85ab074e 0xb0627a89d08353 0xaee2fd862f0575)) (q (w 0x7241c6836511b5 0x22ec190879f03da 0x5b408e82730366 0xcbc14381fd01ee) (w 0x9ac13782bf048e 0x98412e805f00b6 0x8a41c485130196 0xaec4e486130506))) (q (q (w 0x7c4e589050a4a 0x271c27b89a30da6 0x57c22789d10582 0x151a065c30513a2) (w 0x9c2bc41b386ce 0x221c655851107a2 0x16ac2298b69073a 0x275456f86131392)) (q (w 0x2a0c513880d0366 0x7b42cc87ed0fd6 0x17ec23e8981139a 0xfca0e4c01f1396) (w 0x6cc4398c4b03aa 0x27244ea80cf01e6 0x86c0df82290a06 0x8bc08e820f0ff6)))) (q (q (q (w 0x72445d82ad0152 0x2734568847d0bf6 0x274400f89cb1302 0x58a067c2c1138e) (w 0x17cc1b388db1896 0x29c4e489d503f2 0x47410d82290fca 0x22ec43980a9045e)) (q (w 0x33c28b85270246 0x272c16089c71302 0x274c18289d1003e 0x27440af844f0196) (w 0x33e29282ba8197 0x259a091c82111f1 0x33c0bc40cb8196 0x32c49841638a4a))) (q (q (w 0x8bc08e80568197 0x4360d3810c82f3 0x25d20d9c5310195 0xba0e4c8b1068a) (w 0x1a4462b420f8452 0x1b7c3348bba8453 0x123c26242838dc2 0x193c1e98a2b101a)) (q (w 0x11f428742c18aba 0x236352808c8587 0x192190c4730ced 0x1d411540658172) (w 0x2e658f820880eb 0x82656b85171511 0x2db21a0c0f715b5 0x279a1a4c52703da))))))) (q (q (q (q (q (q (w 0x1b2a1a7c9ab0982 0x139c185835189ea 0xd5618686d086a7 0x11c450436386a6) (w 0xd4c1b184e9112a 0xc344e843538616 0x1de0ff807686c7 0xba1b5c2f50979)) (q (w 0xbde17b82118422 0xdce3768c0b0ddd 0x203452389fd1479 0x1ac452f437d8c9a) (w 0xe1e35f866c8703 0x25921c4c5f70b11 0x149402e439b98f2 0xe7e2e9801f140e))) (q (q (w 0x1721dccb8912c9 0xebe2e9801f075e 0xef64e2802b13a9 0xf065418a31143d) (w 0x25a44b282ff12cd 0x104420d8552879f 0x52e065814a87af 0x155c52a862d036d)) (q (w 0x1c34456812f0c96 0xf6e0658538825f 0x219c37e43e18d62 0xfae2408d5e87cb) (w 0xba130c261005d 0x1ec01741bf837e 0xfb6309802e80f7 0x15a125c24b005d)))) (q (q (q (w 0xd1c3c143ef8d3e 0x3f451887310672 0x44c0d381ce8673 0x29e08e80a687e7) (w 0xfd64e28bcf0b29 0xfde1d3847f15b5 0x12628287d90091 0x18e2124c249005d)) (q (w 0x190c34087eb0cb2 0x2bda1fdcb370b32 0x145c36386f1144e 0x165c07982970fda) (w 0xe9c1b7847d002e 0xa04106821b13d6 0x161447181e3005e 0x4246d340178aae))) (q (q (w 0x1ebc5138dba81e7 0xf1c1f4832313ea 0x86c35083a709ae 0x83402b89eb06de) (w 0x11f401781510502 0x2b444ef89c1002e 0x32c35684df09b6 0x5461a38508802f)) (q (w 0x15a03ec14d00f9 0xc4e042818d36 0xd1e313805c8647 0xe25f82ff0005) (w 0xba1f4c617005d 0x14f400a425d84ba 0xb0c50440158a92 0x17ec30289f48587))))) (q (q (q (q (w 0x23740ed88968807 0x78c45341db960e 0x79444b440583da 0xbfc43841e5836a) (w 0x1d7a206c87310f6 0xd44e382970926 0x7cc43a4411936e 0x7d444b441b90ba)) (q (w 0xccc4b341ef83de 0x15fc2c180188667 0x108e18b89728843 0xbc4358203014d) (w 0x8bc2f1862d07c6 0x7bc20d40a78b16 0xf8e50d822a83df 0xb4a200c5f30801))) (q (q (w 0x80c01842d38c46 0x206040811a8063 0xcaa08dcb470455 0x17dc147432b803e) (w 0x13e027822a851f 0xb2a061c0c30455 0x90433d42cb867a 0x106e300853a8483)) (q (w 0xaca04ac55d0129 0x99455d42b3803e 0xed62c083b484cb 0x2b218ac6010629) (w 0x146c01d40ad8d26 0x2460fd80908077 0x255a0fdc1fb064d 0x1b544c6427984f2)))) (q (q (q (w 0x142d581c10712 0xfc42d9834f005e 0x1f4c5138dbb0c12 0x8ac2fb84930fce) (w 0xb240174005874e 0xb1e163802e8383 0xba047c08f005d 0x1e401740838106)) (q (w 0x91e123802e80f3 0xba12bc257005d 0x96c017425584aa 0xbe12f802e84b7) (w 0x342a12fc20f0b99 0xb262d58bef15d6 0x2740e0808301b1 0xddc32f82b2813b))) (q (q (w 0x71c0dc80a28567 0x28e09381c306ea 0x774179802d0511 0x20540604127824e) (w 0xda407540c190b6 0x7440e686970d32 0x1ab42c280df05ca 0x368a06fc1f9029e)) (q (w 0x193c19040eb8a4a 0x71e1638c908387 0x14e06c805301a9 0x3562d7860b0b95) (w 0x224a0e6c07b0025 0x117a0eec8a3008e 0x83c0e74321829a 0x47420888bc864f)))))) (q (q (q (q (q (w 0x142c12e434f81ee 0x33d4055836984c2 0x12fc0054411829a 0x25a418283268017) (w 0xc1410740ed81da 0x4c02f896904ba 0xfb4208800b01da 0x5ac0b3800513ae)) (q (w 0x269400f89d90262 0xcc2005c4ef136e 0x19c0b783fd0742 0x17ec0bd823d04ba) (w 0x1ecc1f68305041e 0x293c00287d713ae 0x27644d283cd0282 0x13bc4db8493003e))) (q (q (w 0x59e3bc8c3481db 0x5be46e80ed12d1 0x172c12f843d0259 0x14cc15d89d707da) (w 0x1a7c0e28239117a 0x269400f89d91212 0x441368269136e 0xa1c18281ca8023)) (q (w 0x18a2096c3ed04c2 0x275c1d38bef15d6 0x93c03d8011025a 0x269400f89d9047a) (w 0x26dc11584bf006a 0x464b4826909de 0x2f8c19e80290af5 0x18e41c388390a02)))) (q (q (q (w 0xfac69e85710ca2 0x198439a8dc1180e 0x2a0c5188a2b1052 0xffc3d787ad0f6a) (w 0x21d406d82c50902 0x19c03d868b105a 0xf340af89db130a 0x17ec0b781bb0926)) (q (w 0x8ac00f89d9134a 0x1a32014c4ef136e 0x7044eb8875074e 0xa412e825907da) (w 0x276437a89690022 0x26dc11589a5003e 0x2f8c45e401189de 0xc1407082391086))) (q (q (w 0x2764484896906ce 0x1af413489a5003e 0x26dc115801113c6 0x17ec2ed401189de) (w 0x9cc12380128053 0xd3c0e78215034e 0x13bc25f83051212 0xe5206dc01112d2)) (q (w 0x8540e781cb02da 0x386123805b04e6 0xc1407083f31059 0x25a406d89e306ea) (w 0x440b7800b1212 0x147c28685708023 0xe420d828f01ca 0x16ac1d3862f012e))))) (q (q (q (q (w 0x17c41f682bf13ae 0x4c03d825d04b2 0xf344ed898507e6 0x8ac00f89d9134a) (w 0x6ec27789b70926 0x25a4182801102de 0x28cc21485708023 0x1af435f83f9042e)) (q (w 0x20ac3da8add0e6a 0x20241808a2b101a 0xe9c68582c91002 0x275c2d585f7000a) (w 0x276c4c28305041e 0x7c4ec89a5079a 0x13bc4db822b0926 0x4410d816f0376))) (q (q (w 0x20340b3401192d2 0x2004026800701da 0x342c16480ff01c6 0x16ac2fb800511d6) (w 0x86c10880ab13ae 0x27644d283cd130a 0x13bc4db8493003e 0x44042801d0016)) (q (w 0x147c23985708017 0x25c14784170a5e 0x276c4c2850d0c5e 0x16ac1158493079a) (w 0xfb44eb83a70bee 0x2c4b480ed06d2 0x26dc0088009010a 0x7c4ec89a509de)))) (q (q (q (w 0x13f44ef400b89ee 0xfcc00940118016 0x13603d808504ae 0x225a06dc5b90dc1) (w 0x38e00880e18446 0x258c1dc86851161 0x21400940ed92d2 0xa4413040ff80f6)) (q (w 0x24c4b5412d8516 0x2a4053820f0a2e 0x20ec0768825045e 0x25944b68447106a) (w 0x40c358896912c6 0x1ac439180938626 0x59e22a89aa814f 0x271a053c0a71b3d))) (q (q (w 0x53c0c4416f8022 0x83c4688c430472 0x25ac07681d503c6 0xe6c067847d19be) (w 0x1bd44b1896512da 0xa5c0538103001a 0x24e4b483130126 0x29e4b2800112cd)) (q (w 0x103a049c1030126 0x24c6cf40f181e2 0x5ee0df82388127 0x367a049c30d0125) (w 0xbfc29881bb89be 0x2c400c40938126 0x14e02980d70142 0x14c24584870031))))))))) (q (q (q (q (q (q (q (q (w 0x2c63438caa80a7 0xf12049c0930a89 0x5ec14440d79956 0x7160368bda82f7) (w 0x24c10bc4e31b3d 0x222a049c0010a62 0x1a7c05c424f89be 0x18b42e885cb0742)) (q (w 0x21e04380928173 0x2a0c5188b5f0919 0xc341e740938a4a 0x21e043854484af) (w 0x18e12e806306d1 0x29a145c32f0171 0x5bc44b42918316 0x2ae05583188577))) (q (q (w 0x6fc12a82190025 0x2a417b83ef042a 0x8bc08e8179055a 0x340c5808701da) (w 0x1b9c10642198626 0x9cc32f85c88603 0xfbc10a81bf0026 0x5e415680a905ee)) (q (w 0x3b4355822f023a 0x3414b818b0432 0x85c6cf8313010e 0x258c146896a81db) (w 0x3024106421992d2 0x172c2e6803d087a 0xa362d7860b041e 0xc4c04386d30432)))) (q (q (q (w 0x72a076c21701da 0xc340764217842a 0x18b41d083c081db 0x14c210cc5cb04be) (w 0xa4218cc0ed0456 0x23c0964327861a 0x173421e8d9f0c92 0x1b4c2d7820f0b96)) (q (w 0x2584053434f8c1e 0xc64193830d069e 0x21e0768313010e 0x21c17f85310376) (w 0x22c405d896a810f 0xaf205dc88b12c6 0x9241bb80b3058e 0x21c2a240ed8cbe))) (q (q (w 0xaf61018c8e810f 0x2a0c41c83791a95 0x9ac01e43199462 0xbc608b82f0864f) (w 0x5fc36c85810031 0x16040c2809082ff 0x61619b8c288123 0x63219bc4db010d)) (q (w 0xcdc6cf415582aa 0xdd40e08b76831b 0x1c3c38580b508c2 0x4a05ac00d0652) (w 0xaf203cc0790106 0x10c0094083823e 0x6344bb411f859e 0x25cc272888a857b))))) (q (q (q (q (w 0x158c07342cf8622 0xb3e18282ce81cf 0x2242194c68910b9 0x4a19bc89b0bf6) (w 0x37a018c4590062 0x26c00940df86ee 0x1e4103841900a6 0x364050801880a7)) (q (w 0x1e41038a9900a6 0x26e16381aa80a7 0x224a050c64d07c9 0x14406040d995c2) (w 0xe644e2405188b6 0x18cc14f80508183 0x143c3f58a910d8a 0x165c53b81b7021e))) (q (q (w 0x9ca028c5f30c9a 0x3411b41ab801a 0x8de006824c836f 0x2142126c00d17f5) (w 0x341444273801a 0x8e600682388513 0xb5a0a9c00d02a5 0x341ba429f801a)) (q (w 0x7f600681fc85af 0x7ea1a7c00d0965 0x3404641fb801a 0x5ee006817a811b) (w 0x28a093c00d024d 0x3404840a3801a 0x195c53a8266801b 0xdd664a88828123)))) (q (q (q (w 0x1f54470829d0f09 0x20345238825081e 0x1f143e585630ab6 0x193423e88870cba) (w 0x161405a4379874e 0x1c5c0f28b0703de 0x754354801f0d8e 0xe6615f8b62870f)) (q (w 0x2821e0c6a90721 0x188c4b78a0306ce 0x18044f240a18c3a 0x15413043e58bf6) (w 0x10b447b405584b6 0x87610e82770862 0x96e1e9856b0aed 0xafc162805310f5))) (q (q (w 0x9de125801280a7 0x1a2c03b811502e1 0x3fe07f8170822b 0x19c34581eb1625) (w 0x164438383de83d7 0x70416b43fd88fa 0x7fc057807703a2 0x14b40cf86c880ef)) (q (w 0xd7c28440af83da 0xfac60382dd0c6e 0x14b459b419f83be 0x33415d41c1868a) (w 0x1fac09b808c819b 0x1a9431d84a10aae 0x17ec1e686c70e2e 0xc142778614826f)))))) (q (q (q (q (q (w 0x7466568107059e 0x19f20a5c2cf0295 0x18d413c88250a12 0x190c3f886c10c6e) (w 0x15740f685990382 0x17ec29683fd0ab2 0x25b44ba81c908fa 0x3a40a5830512de)) (q (w 0x7060e88107003e 0x14b4589849f03a5 0xc1445841c983ce 0x33422e81c103a3) (w 0x13bc45241c1859e 0x297a0efc9c503a7 0x222a0f3c22b07e2 0xff64b2835f886a))) (q (q (w 0x7040a5831103cd 0x9413e809883cf 0xba4241847b17fe 0x42c52685a70346) (w 0x2e92012c52d068a 0x25ba04cc10709d6 0x3a404c8025060a 0x7b40a581e70382)) (q (w 0x9616780cd03a2 0x2f7a04cc0cb1129 0x19344068a471aaa 0x42e1a98614819b) (w 0x9408383050705 0x13bc44d40258622 0x68e00f83110297 0x2362a6808d03a5)))) (q (q (q (w 0x189c31d81c18aae 0x2e1416b88d083a3 0x18b440f86770c96 0x1c5c52a84a102fa) (w 0x78c0ef86a50d8e 0x189c23e830503a2 0x5f62a683cd0bf6 0x11140e384ef03dd)) (q (w 0xedc2c38019086e 0x54c2a68a5503aa 0x76a00cc6c70e2e 0x1a00cc01909de) (w 0x1de42e3849b0046 0x28ac0ca8b0f141e 0x165c02287eb0fde 0x11f42fd83cd162a))) (q (q (w 0x23400c81de800f 0x5f418281c1000e 0x8ac52f80e90c4e 0x41c01283e10346) (w 0x6616783110576 0xc4400c84ef1145 0x207c33f4019820e 0xf841158ba4811b)) (q (w 0x6600c8107059e 0x2dd400c84e7020d 0xb3c08383e10456 0x54c273835082a7) (w 0x41c16780190de6 0x1e003863a8033 0x54e1698a5102cd 0x17ec2008ab70385))))) (q (q (q (q (w 0x41c277864482cf 0xb9c0b2417d8622 0x191c3e982411462 0xf3422587c90992) (w 0x56408341658926 0x213431b80ea82b3 0x4d41748add044a 0x7820cac525067a)) (q (w 0x1b7c0c286370d02 0x1f5c518881301d6 0xe8c2fd833d0fa6 0xf7c2ac847d0036) (w 0x30d20c2c5250926 0x28c440686df0d02 0x1141ff87af0f5a 0x65410581850fce))) (q (q (w 0x103c3b9877b02ca 0xea42ac855d1a52 0x149400d83df0746 0x11f40a98ba50926) (w 0x3a419e85fb079a 0xaec00c817d08ba 0x56416783110132 0x5f40678ba4808b)) (q (w 0x368422f41538032 0x86c46b817108b2 0x4d455a848501ee 0x1f64548868b0406) (w 0x21341d0886f0a0a 0x3ac0ae84ff1092 0x54c4d088910a4a 0x564022862f0be6)))) (q (q (q (w 0xaec00c817d004a 0x6616783110132 0x640838305028d 0x105a00cc1070762) (w 0xe9c147809712f2 0x17ec249862f0b56 0x15640d84025879a 0x3ae28d859c808b)) (q (w 0x19dc33c846f07b9 0x19e423980f0820f 0xaf44b341478cee 0x27e40c689ca82a7) (w 0x271c0c689e282b3 0x596199897482bb 0xfe20bec64b17bd 0x61623b85291aee))) (q (q (w 0x26ca0cac0870779 0x27120c6c9a3031a 0x2ffc6ac41a3810e 0x8ac0ee41b1881e) (w 0x6618980188383 0x136c14b80470365 0x182c1248a3a8387 0xd9c28789f50c96)) (q (w 0x74623e855f0c4e 0xabc2e5804d04b1 0x2fb438a86e704f6 0x8c410782d702ee) (w 0x27d20e9c019046e 0x18ec11e83c704e6 0x5042b0883f171e 0x74450481d311c6))))))) (q (q (q (q (q (q (w 0x85416881ed08fa 0x2a446282370462 0x277a0e8c019041e 0x13bc4b981d109d2) (w 0x9bc179819714ba 0x83c0e7820d066a 0x32c00c81250952 0x32e14b84db0386)) (q (w 0x12fc68e81979b3e 0x229431383808387 0xfb42738adf0576 0x74600f889b0952) (w 0xe420e9c3ed0bb1 0x32c06e41dd8e2e 0x32c37540dd832e 0x70c0e883e0832f))) (q (q (w 0x70e0cb80dd0196 0x7944b6855f000d 0x7c5a8830b01c6 0xc2c0e941d181d2) (w 0x136427583e103a2 0x65c27382ab0196 0x32e00c81c301ba 0x228206ec1b31129)) (q (w 0x9ac2e54197861a 0x43600c810c8387 0x182c06a82750b99 0x6410780cb0da6) (w 0x26bc31389f483a3 0x6cc0b781d1061a 0x136c274826f041a 0x6409284ed041e)))) (q (q (q (w 0x1acc066883283a7 0x79e6cf88a083c3 0xc9416d41d383a6 0xedc11c802d0542) (w 0x49417982f5066a 0x78c66942038032 0x5f2112c1410417 0x1fac11e870b101a)) (q (w 0xa1c2cc82590aae 0x7b429681eb015e 0x238c10188c506b2 0x100c23e83cd044a) (w 0xc344d78a0913ea 0x5bc10a872303a2 0xbcc106833504de 0x136c27481b3039e))) (q (q (w 0x1b4c09284ed041e 0x79c00c81d30196 0x136c445417d8616 0x614011813e8367) (w 0x3ac1e683ff0b8e 0x62c4b6847d0582 0x5bc197896f03a2 0x494274820d04de)) (q (w 0x83c06584a90b66 0x20d4518883307e2 0x6441e8a910f6a 0x3741af80e91116) (w 0x62c35940238366 0x5f41af83f10046 0x5f44b94023862e 0xeec60440238046))))) (q (q (q (q (w 0x1b4c198826f0b96 0x4a409fc0190196 0xfb410784ef03ca 0x7220b7c0190046) (w 0x11f4458825f0b52 0x4fc09484bb0bf6 0x13645c180dc82fb 0xe620c5c023030b)) (q (w 0x174429680550c5a 0xcdc23e887f0dc6 0x224409f81290976 0x13ac00f80cb0da6) (w 0x83c183816f09de 0x642c5802307da 0x258c1e6817c80ab 0xc1c02a830b12da))) (q (q (w 0x3a410783ed09d6 0x8c00f818b0196 0x139c07140558032 0x8e02a80230316) (w 0x26ba02ac28b0699 0xda2065c963061a 0x54a09fc013010a 0x85c0d54153861a)) (q (w 0x97411d8247046e 0x5be00c807b04c2 0xbdc12e8249046d 0x5bc009813f010a) (w 0xa8a0b7c01907e6 0x7b440b839308fa 0x22c44b182670c9a 0x209418683b912da)))) (q (q (q (w 0x1acc41e883b1522 0x54c07480230b66 0x96411e837c82fb 0x33642cc82bf0fd6) (w 0xd9c23e852703da 0x282446289af0c9a 0x5f44fa89c112e6 0x5bc2f8860b009a)) (q (w 0x8c28c80a909c6 0x162c39080dd041e 0x154268417d8032 0x20941fa81530032) (w 0x20d441d8a831462 0x8c2b681030d66 0xd0c0f68b3680ab 0x282446286bd08fa))) (q (q (w 0x8e42b680cb00aa 0x98412e82bf048e 0x83c1f9813f00f6 0x6401186d3051a) (w 0x20dc186839a80ab 0x1a0461b40cb8da6 0x1b7c3708191078a 0x6340ac83191866)) (q (w 0xcbc06589c50182 0x8e4137820d0536 0x1b4c0748023023a 0x20cc40688351462) (w 0x64359883d1522 0x20dc1868bf68197 0x32c2b681530da6 0x9e42ca40cb8046)))))) (q (q (q (q (q (w 0x156c51888251866 0x28f41ba885510b2 0x32dc31a80910c9a 0x14941b386bd08fa) (w 0x25cc50489af13ea 0x17c406589c113f6 0x5f4369828d00aa 0x138c10780e90046)) (q (w 0xfea02ac01901ba 0x37c19788e303c6 0x47411c820d0536 0x644fa89af08fa) (w 0x20341cb80d68123 0x1fac34086bf0d82 0x7b43218599166e 0x100c04888c50686))) (q (q (w 0x1464146852513ea 0x27044d7847d041e 0x24600c8023010e 0x91c5b182370171) (w 0x1ec130825d057e 0x2a0c10783f3027e 0x2e600c85990fda 0x160c2bf826f05d5)) (q (w 0xac400987150242 0x192c15f8259048e 0x83c1f986770cfe 0x32e00c86c70d5a) (w 0x16a42c1857f05d5 0xac42eb80130e2a 0x96411e8247056a 0x1ab410782bf0cd6)))) (q (q (q (w 0x260a06bc0190d8e 0x35c66c838d0c96 0xfcc19782370196 0x1fdc3cf86c70d5a) (w 0x1fc441287eb101a 0x1344b989f50b32 0x231429381ed0172 0x8c4e0820f0152)) (q (w 0x18b406540d78032 0xe8411a85cf0356 0x83410a80f7096e 0x13406b81cb04d6) (w 0x1fb454184030172 0x7b42cc87f1104a 0x83c05488c50a4e 0x6423e80231382))) (q (q (w 0xf4180816e8173 0x2e42d7860b01aa 0x21c4b989af0122 0x3a401184e300aa) (w 0x79c00c80dd041e 0x484089811e807b 0x40202ac01901ee 0x2462af830d0d7a)) (q (w 0x2e6011822b0a89 0x284c11c824904b9 0x29c04885ad011e 0x8c05c830d0522) (w 0x36a400c820f097e 0x369401e8023010e 0x1d40f684a28123 0x8ac292855f06ce))))) (q (q (q (q (w 0x2ae05582768173 0x984143812d0385 0x5fa065c019041e 0xb5c16681ff028a) (w 0x4fc031814d0196 0x98412e82a90156 0x83c1f985ad011e 0x15a447184f90032)) (q (w 0x282411585250926 0x1c8c4e089730172 0x162c01184bf0da2 0xf601e80911142) (w 0xf4031c15f1b3d 0x25cc185803c8123 0x6410c403d8122 0x1dc2ab80ae8123))) (q (q (w 0x64113821680ef 0x356193820c8157 0x17431384e51369 0x77206bc6b10046) (w 0x268406b89c50d4a 0x224c28c802309ee 0x35c52d40df8046 0x1dc45c40d78046)) (q (w 0x2364154817b059a 0x2be413080cb04ba 0x2403d83cd044a 0x13941f9813f0132) (w 0x7c2c5820f07da 0x268406f86b100ba 0x8c01e889309ee 0x224c06b89c50032)))) (q (q (q (w 0x35203bc03d0046 0xd0206ac0190046 0x21fc13783a10a4e 0x1b9c11785cb0ba2) (w 0xe44448847d01aa 0x146410783ed09ca 0x1ac411580990d52 0x8ac04c84e10032)) (q (w 0x35e01e86b100ee 0x1c7c05c83c10131 0x37e358858b0dea 0xafc162832904c1) (w 0x102408b83308203 0x1fe00c820f00fe 0x32c12e82a90511 0x64107807f04c2))) (q (q (w 0x102409683588207 0x9bc19882150b96 0x6410781cf041a 0x1a24675885c823f) (w 0x56c04983690fda 0x21fc1a1811f01ee 0x13dc45288810206 0x1b4c00f8023041e)) (q (w 0x6401e86110a4a 0x26424985690207 0x37c29286b109c2 0xf403b80d70da6) (w 0x24c54780d081bf 0x8540e780f702da 0x8e40d582cd0912 0x32c12e82a900b6)))))))) (q (q (q (q (q (q (w 0x4fc004807b04c2 0x83c292801f07e6 0x2600c803d07da 0x24404980f704dd) (w 0x24623e85990fda 0x35419780091122 0x149401e820f07da 0x35c06f80098032)) (q (w 0x1d408140d180ee 0x1ac427080990456 0x78c0f68077007a 0x139401e407581a2) (w 0x83c1f680d480ef 0xe5420240d58032 0x16c02f82390356 0x32c12e81fd0552))) (q (q (w 0xfcc09f807b04c2 0x7c10783ed01aa 0x16e00c803d03aa 0x8b40408127001d) (w 0x3600c811d001a 0x3400983210301 0x6e40db82d70166 0x6408e845905e2)) (q (w 0x1d402d80d0801b 0x3d403c8260801f 0x3540db84fb058e 0x64011820f07da) (w 0x3c0ed81b503de 0xf42c580d100ea 0x15405885e0801f 0x13dc01e405581ee)))) (q (q (q (w 0x222a02dc00f1116 0x8aa02fc00f00ee 0x1ac402f80990012 0x16c0118965007a) (w 0x344354009801e 0x240f681f51162 0x2edc4bb88d10d4a 0x124c1e686270736)) (q (w 0x258c02f80990c2a 0x2594445896d00b6 0x1ac400f8023001e 0xaa40d54009807a) (w 0x1fc13080cb04ba 0x3600c820f0156 0x32007c22b07c1 0xc2c004405b8c22))) (q (q (w 0x7c4344886a80bf 0x24c0ad87ed06d2 0x16c2a88bf7023e 0x138430a800f0736) (w 0x259400f815f041e 0x1844004802300be 0x261a02dc019007a 0xee42e8873b0742)) (q (w 0x7cc11786e71162 0x17c4b189650012 0x83c14c86b901aa 0xf41f6802300b6) (w 0xe6c04840758032 0x354197807512ea 0x7cc01e820f07da 0x258c004802312ca))))) (q (q (q (q (w 0x2600c805f00b6 0x72a01ec30d1381 0x6402b405b8032 0x17e00c820c80af) (w 0x44a03ac0190251 0x6409040778032 0x1fe00c812a80f3 0x84a040c019034d)) (q (w 0x6410a40918032 0x2ae00c822e8127 0x8ca058c0191575 0x640db40b38032) (w 0x34600c82368197 0x9ba06bc01904c9 0x6407a40df8032 0x40e00c843881eb))) (q (q (w 0x15ea089c0190509 0x6414a411f8032 0x4a600c82388243 0x63a095c0190531) (w 0x64054412d8032 0x51600c82ac8153 0xaaa0acc019053d 0x6416c415b8032)) (q (w 0x5f600c827082df 0xb7a0bfc01905b5 0x6417041818032 0x63600c827e8317) (w 0x6620c7c01905dd 0x6417941918032 0x69e00c82f48333 0x472044c0190111)))) (q (q (q (w 0x64092411d8032 0x45e00c8116824b 0x7ea01cc0190071 0x640bc41b38032) (w 0x6de00c833482f3 0x1220dcc019041d 0x6418440498032 0x72600c83ee8387)) (q (w 0x8420e5c0190501 0x6400b41cf8032 0x6fe00c81be802f 0x1320e8c01907e5) (w 0x6417b404d8032 0x5ee00c817a83a7 0x49a0eac01906d5 0x6405141278032))) (q (q (w 0x6600c828c8147 0x24272830d13bd 0x76e1858009112e 0x240ed830f0575) (w 0x22f4006812a83bb 0x1bd438f80c30d72 0x6e40118009136e 0x271c0ee89df07da)) (q (w 0x76c00480350576 0xd60dd800d8046 0x1374061c4df1141 0xd6185800d006a) (w 0x6ee44884f5135d 0x22820edc111140d 0x3c36841dd89e6 0x7744d741eb88d2)))))) (q (q (q (q (q (w 0x6ea0f7c30b061a 0x7bc35884f10616 0x7844dd41bb801a 0xe320f0c4031382) (w 0x7dc253832f00a6 0x69c0cc805f0676 0x35c1b38be3180e 0x6e400488a103a2)) (q (w 0x193437a832307c6 0x103c3b8881f0f2e 0x33442187c50cc2 0x3a409d85670806) (w 0x27d435e849304b6 0x640f082ff13f6 0x6ec1aa846907e2 0x3401a83630046))) (q (q (w 0xc2c44940538616 0x4ee18580dc819b 0x215c17e8b090fcd 0xf341b38d5d0052) (w 0xc2c35e889b0c9a 0x11a4066813b0926 0x4ac27a83910e3a 0x6e4029801f07da)) (q (w 0x3401a81bb07e2 0x68c4e0400d8046 0xd60ae89de8053 0x14e04382ff13c5) (w 0x214a066c02306e1 0x15437083a101be 0x20345418a310e6e 0x15629987970f32)))) (q (q (q (w 0xd41b1830d0185 0x30e1858009001a 0x96209dc00914d1 0x10340aec68b058e) (w 0xc644128661033e 0x8f43cf8a831462 0x61c3ed87d30fae 0x3a40a08365149e)) (q (w 0x277c25f822b0926 0x644fa83cd0806 0x4a4015813b07e2 0x47402f832f01be) (w 0xa406180531142 0x6e40118009001a 0xc840428258833f 0x1c5417282b5055e))) (q (q (w 0x67c471857d06ee 0x8140948199036e 0x28244ef81b9023a 0x4ec1f880191142) (w 0x30c015800900a6 0x4a6011800d0052 0x1f4c084823f0671 0x293c3e4838b030e)) (q (w 0xf34249814106ca 0xb720c3c22b0a66 0xa0c1df419f83d2 0x28ac40687b3109a) (w 0xf343e287cb15ba 0x173c60e83208347 0x12bc06f81710742 0x103434581a301ae))))) (q (q (q (q (w 0x8ac24984bf0372 0xfc400c89f50806 0x228410080230056 0x28c418c81508347) (w 0x1f9c32587d30452 0xbe417d83a3168a 0x67c00d835b06ba 0x238c2be81a30902)) (q (w 0x14cc1a18055030e 0x27d41e681290676 0x4ec1f880190806 0x12fc0dc80e91142) (w 0x277c015822b0926 0x30c0298a0913f6 0x3401180090052 0x139444b40198616))) (q (q (w 0x34540b4405389ba 0xfb400480530576 0x3600c800d0616 0x660e381ad01bd) (w 0x4644b80110069 0x14e45080871149 0x24006824f12d1 0x25a426e842280ab)) (q (w 0x15600680550012 0x32c066801910d5 0xcfc45888d10aaa 0x16844bb85a30236) (w 0x345435c832f0b4a 0x354095888b12c6 0x6e427a84f107da 0x25944b3861512d2)))) (w 0xf3c4b9801f12da 0x34004802300aa 0x11a40ca81ea8013 0x1b))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,9372063005857702142037),(2,3800484190580992712726),(3,255044968012293730548287193120),(4,229),(5,1121519462786007127),(6,963886876946563157),(7,136903559970901),(8,1117015861346697240),(9,9798992004),(10,1139532216055480455),(11,631424380373024951038085365846),(13,31133234447846166000902212),(15,2040039),(18,5192853979914150984184088106803273),(20,136353669955668),(21,16979255381),(22,9408965512752537133215),(23,127555161342088),(24,48060594296453870786855057),(25,76776087731419448271732790),(26,1117015861346697302),(28,1878069770868924489),(29,4612172460519565484064),(30,136353669611575),(31,4686036000207159337033),(34,4612122917624860868640),(35,139102516093015),(36,127246378958641328187678788),(37,16643981337),(38,15637618825),(39,4685927911616743645239),(40,2576128494085657178740016376365088),(41,1117009266022006808),(43,12617924756),(45,12617924772),(46,116556286443604),(47,12617810068),(48,4612140935321905438793),(49,991257),(50,62569216823395208158838919),(53,1842040974185308206),(55,4464580493531446640669),(56,4612140928723895656465),(58,14295474325),(59,10268876947),(60,10268876933),(61,10268778631),(62,7416311780993062305927),(63,14295408773),(64,1466515),(65,66498779315121293119135889),(66,10268778629),(67,17114497145),(68,126035977494078044295143509),(69,5030592243528567605032049909596305),(70,1855542427084521520),(71,13490135177),(72,12685041813),(73,1532083),(74,31435650370187261385113608),(75,4612140932572992127049),(76,117655797940248),(77,6457081089159628685448),(78,936843840987472005),(79,563003284903133216),(80,1143973136204357712),(81,9408699752542410825861),(82,981897979001675909),(83,963886876610854966),(84,139099228053657),(85,16980091037),(86,103372566488501108851007558),(87,4612122919274128392221),(88,1116976830227611732),(89,1153060609606779037),(90,42540468498610616175978530617127313553),(92,572010484829167671),(93,68916151118308459921711158),(94,257522661590296898781246423072),(95,131402243891334),(96,9372081013107238641757),(99,1842008532686258180),(100,136903492436022),(101,12685000861),(103,4612149944720854523977),(104,16980091054),(105,1139528367697264668),(107,102767844941436704781172818),(108,9298113859840010592280),(109,114852565022341691370676284),(110,14362001432),(112,15033630816),(113,15033172055),(114,15348177515266009800772),(115,4685909887871848267808),(116,67),(117,12987070831177367216201),(118,1148544910317838481),(119,4612140935321771122720),(120,32039854985043497655418929),(121,15089819494548569759750),(122,118208171581587),(124,4612172460519565484112),(125,9500886962328240976271158104839259130415598993424),(127,720660063086346386),(128,8560194563896487845912),(129,140204578144404),(130,3579078225696647258134),(131,911172231297019834789773803624),(133,139103322161364),(134,7859029134062751219859),(135,33249297399070480161701920),(136,138555176222816),(137,16577429652),(138,2765597333013310735911064427611011156974641272),(139,10537312390),(140,139103053660317),(142,10537345173),(143,1033125766064871882756),(144,12617752723),(145,1873566171241455633),(146,14295441557),(147,77078097730852168477679749),(150,9445881522747390328980),(151,23386869886714558095496628964998789108768266911776),(153,15089828501747556081668),(154,1531277205459083284),(155,5172640921850487097712495837839382),(156,86867257270295),(159,8560325168285749493894),(162,16979828883),(163,61146719138589620694511819106269282362),(165,1121522765347471384),(169,8456708182),(170,74357129229057803783757959),(171,1540284404982276118),(172,1153060609606779054),(173,16980287645),(174,788221205262049425),(176,38388006922706997457100825),(177,2576175536713918192893777442152514),(178,117656066662454),(179,3984960646214058631241),(183,1013396238090027144),(185,7261734061884462672133291944763462),(187,9408956492908697215096),(188,139100167577753),(189,1148513573162688665),(190,117110606282905),(191,990909030104334489),(192,14295728275),(193,16710942774),(194,16711852118),(196,77380661294709194334920854),(197,7231862353554092130437),(198,107605171312670936087953412),(199,117107988676632),(200,6567707491711840985180),(203,136349642842136),(204,16845668500),(205,8265145769249046364316),(206,12986944724889437282336),(207,1441185969645789201),(208,136902686982168),(210,38387896215219308503482400),(212,2576133446752582489957832929591358),(213,12483674284),(215,4686036001307274756144),(216,67798092021281903525734695039381553200),(217,77077138351538798964408465),(218,85772108308513),(219,16577233044),(223,1417381),(224,684615321202122776),(225,12617719955),(226,12101532526851450347525),(228,15235252372),(229,16845865108),(230,84122438541444),(231,1351813),(232,11007107219),(233,12617719941),(234,990909029164548244),(236,16644866148),(237,138546787582048),(238,1117016416135872536),(239,1144051203006169112),(242,123155772538913),(243,16644243480),(260,2843689419944682687095633147452236643613311008),(261,3800466176181677580310),(270,1382795944164724412541563557158144259798876188),(271,1819512527667970077),(272,7221384601927126756510013545693188),(273,15033171993),(274,3800466176181677776927),(276,1148548762098712766),(277,8322211925),(288,31435871780660140451487751),(289,125354526933047),(290,1324114368627269638),(291,11745419399),(292,15503581351),(293,15503515783),(294,77380661402821424854696095),(296,83571407052824),(297,126034501659974905484714052),(298,15637733541),(299,117661972242528),(302,127554490237064),(304,127555161325704),(305,1153058409374597174),(327,32644797613789417134792777),(334,1657381842846081063),(345,9408879932265995821215),(347,136895640698934),(348,4685959440113609506864),(349,123159664394264),(352,15237479035876695269455),(353,5152346093858843145334888935702560),(355,11879702673),(356,257522661737848336671320621092),(357,801724854700769341),(363,140200551743647),(369,262474421489161483201370275844),(374,105016045453470),(394,37782658546666145734770756),(397,1720444882952626235),(398,4686036011203483730014),(399,563017030140936221),(400,87421443301508),(402,121510330744989),(405,9445881521099935301838),(406,1585320401322975249),(413,9150598488138068492316),(419,64077754453055355923103817),(420,3579051196404717559828),(421,126454038577207),(423,77078282337941882249027756),(424,9335174021313669529624),(427,609136323133350497794323972231),(436,1044961568394117254),(438,1720444882952609847),(439,1117018059967373385),(441,9445872513899270996140),(444,11601851327384144534587939490251636573908203044884),(445,881479806750249125659288428580),(447,1616862093603823717),(451,631425893781122038725442543649),(452,13134568225872584286281),(455,2150190459327906030924700880265220),(459,13208337187768711438383),(461,1135023660840230966),(462,126034354072506568654004260),(463,9298199461219823001693),(471,8523350610944776216669),(473,1144051204818452564),(474,631423777459938906581929025693),(476,954848889419833398),(479,487341180580491557492088282619629269090320),(481,1026932878649892996),(491,1008927826794635420),(492,15435874329),(493,14362280022),(495,31133418946815949248544841),(496,16711860310),(498,126459138875465),(500,16712016073),(501,1657384043480162321),(507,250093207781356225952315768849),(510,46184320647192),(512,1612345298226176079),(517,56826647007791321735487001621160362056),(518,9150598488138068394000),(519,15053020595190753755202),(521,12987070831176427577376),(522,12101532540045925859396),(526,32946955232168386186657838),(527,2089328377352247371384348601483286),(528,140202699579596),(533,114860939934234693262360653),(535,1004420378876600466),(549,14647106643980540108804),(550,31133566520768538924982345),(551,136894969708568),(553,3726679198787932069917),(556,716156463324733575),(561,3579060206902842753046),(564,138552828133500),(568,716156463458975889),(588,4686036004055584063548),(594,72241545438258660578295840),(597,15385147562959034818633),(598,13208440770560141221961),(602,15348154987922225438742),(618,5192928279894472839715865408880791),(639,486445940870971409),(641,9408979025202096079020),(642,3449173),(646,572025879065829446),(648,1603336998251765833),(650,14093884498192760291359),(652,16912449560),(657,2924897),(664,14362288214),(667,563005485268672541),(674,14228070484),(692,3579082729299630284831),(696,2555846082366163931527589801771038),(697,1657385142790463505),(700,32039670540121858879045636),(714,13577299091390355546160),(728,15436906723),(730,59152755433121046056936128967443071012),(737,13208364209366677250121),(739,12101528030949210136644),(746,1711436585126076507),(753,9335169523762027266236),(756,1071984270166769830),(758,1148557009912176828),(769,206716307021897),(775,15638257865),(786,12544240881519320178708),(787,572013784035156041),(797,31133418946813199529541654),(801,37782916796576829731733536),(813,13503584176538181550126),(816,14021056788617746817097),(817,2535568626940742411793932958859284),(823,309517654397566402960363356180),(836,13490069641),(837,10268844169),(838,4612149944719243771921),(858,1585320400987488287),(872,1139547059529613432),(878,208915598770235),(884,1711437685778587740),(889,138555177050236),(891,126034354072502719557697556),(892,3579082729299630088214),(914,1751936540138848260),(918,1787965337157812228),(920,1823994134176776196),(921,125352715067446),(936,3547409),(937,14499618272979467206722),(941,5866771764703841648776),(946,9335047910074916995096),(951,3547423),(957,3252519),(964,1026930674592751688),(975,3547457),(988,14942340130748496445506),(990,37782658542159797328248864),(996,31133234447846165530722324),(998,3481957),(1004,3449189),(1011,12618036865013211799574),(1030,3383655),(1033,3481959),(1042,3481969),(1055,29319661219441793063763999),(1074,9408965504507206557855),(1094,12544348975607361216585),(1136,210015244632123),(1147,33249445004552116728627268),(1148,1657393389127671825),(1153,1585320400853245984),(1160,77380661434359819607163038),(1169,9371972920119111884869),(1172,25233924197),(1173,17046167583),(1177,13135149190774271000612),(1200,125352446599222),(1229,12101532540045925842952),(1231,3579051200253008257049),(1247,1819524075560099884),(1294,1540282755446382614),(1299,3416421),(1301,3383639),(1304,3416445),(1305,12544240884268099321929),(1310,1720444884832018494),(1311,1540282755446104086),(1315,3383679),(1319,12617964806318856790047),(1326,84120693276744),(1327,65976335400984),(1330,84120693375048),(1337,257520848017045989605989679112),(1338,3137889),(1341,29319919473862673959354400),(1345,3416405),(1348,1873550777474744352),(1352,3514721),(1353,37783433323421443348201508),(1358,1720444884831944759),(1359,1720444885033271351),(1360,1878069770868924493),(1376,262470492037476332793191841836),(1383,110511187230806),(1384,84120693293128),(1390,3514709),(1391,140204713124072),(1404,7822108621017824526366),(1410,1026930671908069430),(1415,3449161),(1416,257520848090832965900827885576),(1421,15385147564608570490916),(1422,9150301217023463555192),(1440,1026930671908069381),(1445,37783433354950489835978772),(1446,15200680126069894455316),(1448,13422362649),(1449,17046683673),(1453,10469212185),(1460,30528956027997586176131104),(1461,16912449561),(1466,14227767321),(1489,13909417055807135875151),(1507,4686036011203080994878),(1527,13208332683068834390054),(1532,1135017067729715261),(1534,1720444883154198590),(1536,1139540462862303411),(1553,1711437685778587708),(1558,9408911461862038323398),(1568,881516070503235683983752314957),(1574,15089819494548301324294),(1583,4665484109443757495728421985124487),(1590,13577366645385034596400),(1598,126035128849273411945013316),(1613,107599010100150317097787465),(1615,1067478469435760772),(1628,4686036001307274756156),(1630,1117009813630009368),(1632,15385147560759206117436),(1636,544988887534608416),(1656,5866753748655930482824),(1663,31435650392701960785756168),(1678,117106042126360),(1684,119687567288493311217205314),(1709,1711436586065633325),(1714,13135149224309576998980),(1722,119688268305299409180672066),(1734,193520556818449),(1737,15385039471619370270793),(1743,1245305),(1748,17046683769),(1760,12617964804669790674951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2714887 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x6637a892b0a29 0x12a011c5451381 0x7340b8404b80c6 0x3d408e81f9039e) (w 0x274202ac14f0152 0x136c6cf40638a62 0x25cc1858d1c8187 0x8e03180230186)) (q (w 0x2ac10d89331801 0x145c1dc80a902f2 0x1bfc2c985190d02 0x78c49585650032) (w 0x20d4513896b0dea 0x20f45488833148e 0x22c200cc0090d66 0x146402a83b900de))) (q (q (w 0x2c144b18c7d08fa 0x6441a88d109c6 0x25ac4b489611252 0x8c2548d9f061a) (w 0x1dd40c640198012 0x6618b801880df 0x164c3f686831b25 0x3d401840c3834a)) (q (w 0x7d4471887b029e 0x72c0df83728063 0x24055811d0152 0x33656888a08153) (w 0xc608e81e30061 0x149428c87210151 0x2a64ef88a10dea 0x53c07a81f901fd)))) (q (q (q (w 0x2a4061856511c6 0x8c08e80cd0062 0x277c4b9836713d6 0x2a600480191142) (w 0x1ba066c0190199 0xe7412987310b6e 0x42407e8069144e 0xcb41fb8a730fda)) (q (w 0xe9c0f6852708fe 0x1be678887a80d3 0x1a407b80d580ce 0x11f4300834914e6) (w 0x30c2b288e3029e 0x149c0f680cd074e 0x3a445080a9118a 0x8c4f5897306ce))) (q (q (w 0x8e004801913be 0x2a62cb8a7506d9 0x644b9830b0045 0x73c02f401980c6) (w 0x63c031c0130047 0x1fc01140c38302 0x45c03140238026 0x8e0c0802280c7)) (q (w 0x1fe1d6863104a5 0x33664d85230825 0x146206fc00912d5 0x58c44d40f58616) (w 0x7c227889d1132 0x3d607a830b0012 0x25944b68b050065 0x138407480f50736))))) (q (q (q (q (w 0x7c37a84d909ca 0xce00c83e10012 0x147c29780f10571 0xfc1d383cb06c2) (w 0x13844db89a50352 0x444317850d09b2 0x271c4c289db13b2 0x6400f803313ae)) (q (w 0x61400c40338012 0x25ac272824281eb 0x1bdc42a41118012 0x16c51e80f70436) (w 0x1bc460086bb0396 0x2ff407841178c02 0x208c42b859511c2 0x145c3b280490892))) (q (q (w 0x23dc3168631022e 0xe9c23e864d06ce 0x2274448888b0c02 0x16ac07480ab1126) (w 0x17cc2d5821c8093 0x18b408b411b8c9a 0x1b4c28b811b0352 0x13941858048822f)) (q (w 0xf8427080f50222 0xde208dc0190066 0x1ee462689bf022e 0x158c3188633081e) (w 0xe9c02888f70ab6 0x25942f9864d08fa 0x7cc08d896f12c6 0x64c08885ab0092)))) (q (q (q (w 0x18c272804301d2 0xf8427080ab028a 0xce07a80190066 0x7c019834b12d9) (w 0xce00c83e109ca 0x224400c84e507c1 0x10e00c83e109c2 0x2f40848631071d)) (q (w 0x149c1a488f716d2 0x224c43f83a708a6 0x11f405084e5036a 0x16ac2f9864d0086) (w 0xf8407a81110dea 0x226a021c0330032 0xf8400f804309ca 0x13845a840438032))) (q (q (w 0xe9c4cf8b5a8093 0x444024847d16ea 0x6407a804307c2 0x139407040338066) (w 0x6600c83e10066 0xce004830d13d5 0x258a021c0b91125 0x244b5896d089a)) (q (w 0x149400f855f0342 0x704450404992ca 0x2860b2897280a3 0x297a070c1bf00bd) (w 0x6428c80470456 0x16f41d280f081eb 0x2ff4340841d0cfe 0x289c5238825153a)))))) (q (q (q (q (q (w 0x19543f687eb0fe2 0xb0c07385970152 0x7b407a847d0c02 0x11c0ad89fb118a) (w 0x157c37a85190066 0xc2c00c836701d2 0x28400c822b007a 0xf0a054c019097e)) (q (w 0x21ec0bf808309da 0x36340e986a10a2e 0x2a4419782cb0dd2 0x216c24c88c51462) (w 0x2a7c1b3831f10aa 0x65c019862f061a 0x2425486bd0abe 0x20e05480190616))) (q (q (w 0xc6c2158d5b1581 0xa9430f8c230baa 0xc745188a471522 0x20cc41e8ba3178e) (w 0x157c49485ff106a 0x25cc31780e90d7a 0x20c054801901be 0xf402780328107)) (q (w 0x12fc2ff80a68067 0x20c01980df12e6 0x189c52f40338032 0x52c25486b10032) (w 0xf61858033003e 0xf40c186270191 0x297a01ec0190066 0x3c02e86270616)))) (q (q (q (w 0x6425f80330d62 0xb1c017404f807a 0x3c02789648107 0xf400c84bf0066) (w 0xd1c05c89a0809f 0xc2c02184f70172 0xf401986b10032 0x98c0b089648087)) (q (w 0x1240af84fb07d2 0xcc00c84bf0086 0x13c369871f007a 0x38c00c40338dea) (w 0x4840e640198066 0xce0e98b1d02de 0x6201ec10b0de5 0x10e06e81e709be))) (q (q (w 0x32e2024c4dd0031 0x226c12881af070a 0x3740248042809f 0x6426e804a8087) (w 0x10e021831707b6 0x95a024c21b02b9 0x10c25f858b09d2 0x2282053cd9f0032)) (q (w 0x29c27380a989d2 0x139c02540b98032 0x270205cc0190172 0x162c11581db06a2) (w 0x29c02184bf0032 0x924024840c8193 0xcbc06588f91526 0xe401989f51042))))) (q (q (q (q (w 0x13cc4d780030352 0x10c25f80190dea 0x22844fd86bd01d2 0x18bc4b983671382) (w 0x2e406480a713d6 0xfc4d740038012 0xc19d853303ba 0x12fc00c89eb1382)) (q (w 0x2e406480a70086 0x13d444c40038012 0x62019c0090032 0x324019804f09ea) (w 0xe00180b9003e 0xf400c40338096 0xada01ec043097e 0x25b42d5837f095a))) (q (q (w 0x642c5830b12d6 0xf400f80030086 0xe00480b90066 0x54a00cc00903b1) (w 0xf665e80338006 0x12a4008822514bd 0xc01e804711c6 0x12fc02880a109d2)) (q (w 0x317a01fc519007a 0x6ac05b8247005a 0x53403d8093037e 0x8c0be811300be) (w 0x98401b8b1c8047 0x7fc34581150136 0x13a415f82c510f6 0xde02384ed02b6)))) (q (q (q (w 0xe8428b80ad0979 0x170c2e385990c96 0x28ac4068b0f1522 0x11f43cb879b0f3a) (w 0x10740464043879a 0x2fbc2318105101a 0xe3417c82fb06ba 0xa6c1bb80370086)) (q (w 0x11f4011832f01a2 0x17cc27689af0c32 0x40c00888c503da 0x2c42748a0902b6) (w 0x12fc02880470142 0x174c254803f007a 0x2428c801901d2 0x8ac0a940238006))) (q (q (w 0xde00180230052 0x2ac0a2801700c5 0x15e200bc0031412 0x4241e887ed00fe) (w 0xd245b480bd0b32 0xe9c2f9852708a6 0x47400b403d88fa 0xd626f8034802f)) (q (w 0x5c46281d7007a 0x6447184e3135e 0x2b4201fc00313f6 0x4446281ed007a) (w 0x27ec01f84df00aa 0x14c006822b006e 0x6428c80230052 0x2282011c04b0006))))))) (q (q (q (q (q (q (w 0xa201bc033159e 0xdc4d78d1d019e 0xc01980190046 0xcc45089d1006a) (w 0x3c201bc04b0006 0x10040758c6d0dba 0x258c64d847d0c5e 0x2034548882509da)) (q (w 0x20f441d8a271462 0x4435988351066 0x8c2d580e909d2 0x642fa80010052) (w 0xc344b78d9f006e 0x13a400840018006 0x60258000807f 0xb41da80a50315))) (q (q (w 0x4fc0cc81b7080e 0xddc58e8149039e 0x7e40bd807d02e2 0x22840478a09023a) (w 0x73c1b440438006 0x126450814d163a 0x13e2ae83d3015d 0x3fa028c09d0499)) (q (w 0x14e0fc811d021a 0x14c0b586190091 0x2282024c0091142 0x1f6000805589da) (w 0x1f4c51880db1981 0x50c1ea82410992 0x1fe29284930b56 0x212428280f30269)))) (q (q (q (w 0x18bc04f86e1081e 0x13c0f6804500fe 0x238c02188c50686 0x8c07485250ad2) (w 0x25cc4fd85d30032 0x1f401484930002 0xfc45328003006e 0x26ba021c0011142)) (q (w 0x14dc4624045844a 0x8c02288e30092 0x26bc00c89730ba6 0xfc00080370086) (w 0x11600180011142 0x28cc0138533023d 0xb244078a830c4a 0x90409e82fd17de))) (q (q (w 0x1140148493000a 0x16ac02189af0bee 0x25cc01b80230032 0x602580030002) (w 0xff200cc0031b51 0x21c25483f1061a 0x135415940238032 0x14c1bb865f0492)) (q (w 0x3b40d9402782f6 0x15840f18cc88053 0x3b447c886a806f 0x209401b88d102f6) (w 0x180c274883b0022 0x25b444589631162 0x1464000830d12d6 0x640438033008e))))) (q (q (q (q (w 0x4600480030046 0xfc004853712d5 0x44186888b12c6 0xcc02385190046) (w 0x12c0018019010e 0xe7c2558a888023 0x27ac00b8031140e 0x138c4d7805d08fa)) (q (w 0x22844e8800113ea 0x1a407d40178012 0x5c46283af03da 0x11f468e805d074e) (w 0x26bc1b789eb01d2 0x274400089f509c6 0xd400480111142 0xc00889d11142))) (q (q (w 0x240c55087ec802f 0x5e02580168033 0x3c2011c01100a9 0x1b742638c6d0a22) (w 0x289c5188a2b104a 0x118c3f687eb0fe2 0x5042b081e30d6a 0xc623e862f01f2)) (q (w 0x1c8c018802711c5 0x27ec074815b140e 0x27d44b98a0913d6 0x5c2c588a10002) (w 0x4401189af06de 0x16d2013c0030012 0x1a1c4cd829d0042 0x131c0ba83ab107e)))) (q (q (q (w 0x20940de8221147e 0x1dbc5138a2b161e 0x1fb43f587ef0fe2 0x1ad423181050fee) (w 0x11f40a083650ac2 0x71406a402183da 0x34422c80c28063 0x5dc27f886510f6)) (q (w 0x27ac212852b0c62 0x49400089f51412 0xce00480031142 0x17c3788a271ac9) (w 0x21941fc80d10f5e 0x1ba01ac5570986 0xd4588806700da 0x4c450489eb0756))) (q (q (w 0xdea01ac0090006 0x131420a83eb0b76 0x289c5158b0f104a 0x1fac3f787f100e6) (w 0x6741e480950fda 0x1cb43a1840f1a52 0x147401a8725018e 0x11f400089f50a2e)) (q (w 0x84471803303da 0x14dc50380e913f6 0x2284092810313d6 0xdbc01388c51412) (w 0x4f40a18023135e 0x2400b801112e6 0xc453940358006 0x1fbc58789eb0756)))))) (q (q (q (q (q (w 0xc6004847d0b32 0x178c12580650029 0x13fc197862d0186 0x162c0338073033e) (w 0x314153821e806f 0xfe162819f0ae6 0x52021c12508e1 0xdc06185e307ce)) (q (w 0x13fc01f832f0c5a 0x1d0c021887b033e 0x209401887250e62 0x1fdc3f8879f0ea2) (w 0x4f417d80350b32 0x44fa81310286 0x7b423e88a1024a 0x844718537140e))) (q (q (w 0x162c1b78027118a 0x25cc00b8023135e 0x4407489fb13d6 0x327c0bf40318012) (w 0x74c0be86f10d42 0xb1408740358012 0xacc32d887b0aae 0x27d4504829b01da)) (q (w 0xde001858b0002 0x92c03d83570029 0x30c0e48035163a 0x206401b80d103a6) (w 0xc423181050ea6 0x281c01088e30066 0x231408181ed0a6e 0x26bc1b7847d004e)))) (q (q (q (w 0x27ec07481250046 0x44fa86ab13d6 0x228400b89731412 0x5600180090022) (w 0x542c584bf09f1 0xd3c3864023802e 0x197c1248377005e 0x2c72013c6ab04d2)) (q (w 0x7fc045855700a2 0x141443d840b01ae 0x11bc23a84831456 0x1b8432188431092) (w 0x7b41a180190076 0x18bc013817b118a 0xfc4307808f0e46 0x14942b488e30046))) (q (q (w 0x17400686d10926 0x27ac4fd88a1002a 0x282400089f50d56 0x442c58973097e) (w 0x12c0048003002e 0x5405489de802b 0x277a011c04b0022 0x9e008801503ba)) (q (w 0x8a40e4824905d9 0x2fa017cc2d0bd2 0xc6325810700b2 0x17c0e482550bdd) (w 0xc0c16a81468067 0x32c14d82450cb6 0x155c018802f0066 0xd945278a1d078e))))) (q (q (q (q (w 0xa40b788e30262 0x474102887b0d16 0x370447c877b1032 0x20846ba8753118a) (w 0x14bc299878f0fa6 0xe407285170a3e 0x1aac4fd80e9012e 0x277c4b98a0913ea)) (q (w 0x18bc4508493002a 0xdbc00b84bf001a 0x27ac01389af074e 0x4008802300ba) (w 0x602580090006 0x262008c11d0eb5 0x5600086b109ca 0x77a00bc003114a))) (q (q (w 0x3042b440238006 0x5bc00889e311ce 0xc249802b0952 0x16f427b8922804f) (w 0xd0c37088490fb2 0x18bc01388c90a66 0x22944bb8023001e 0x7c4fc85f30b56)) (q (w 0x5c25f89ef0002 0x2011c0090006 0x9e00188a50766 0x9c00284f71365) (w 0x7c4fc80230262 0x5c45289ef0002 0x1a32002c0030012 0x13bc4e2800d1246)))) (q (q (q (w 0x1a2c047887d1366 0x229400b84bf000a 0x400f89f913de 0x2002c0090006) (w 0x4445c400d889e 0x2974112853711b2 0x25944dd84691372 0x1ac400f84ef15be)) (q (w 0x2427a800b097e 0x18ec17d8a7a802f 0x17c096832f0aae 0x1c32011c2c508fa) (w 0x6fc16b870f094a 0x7fc43882c50046 0x7b423e86a502e2 0x14dc23487170d8e))) (q (q (w 0x89446c80111172 0x13d4005801f1376 0x427784bf1372 0x66c19540238012) (w 0x1b1c37785ed07ae 0x10bc0c440278e2e 0x9c04880d10d46 0x1c5c011807702da)) (q (w 0x22e429b84690d8e 0x268411288d90022 0x13bc4b289bb1372 0x2c00b85f107d2) (w 0x7c2d8800d097e 0x400284f50d4a 0x13bc00040178012 0x7b4225841e8047)))))))) (q (q (q (q (q (q (w 0x2d041d188bf1a52 0x11f446f801b0022 0x27944d3856907be 0x124c07489e712d6) (w 0x9e004822b0a4a 0x3dc42485050269 0x7fc5fc81710dc2 0x13fc46b886f0022)) (q (w 0x258c3c485690be6 0x149401584931352 0x9c03080090456 0x5c00a800b0456) (w 0x427b84f5003e 0x7b42ab863a8017 0x2ac0698717025a 0x49c0524011897e))) (q (q (w 0x62c05181f9076a 0xc5429b83a11172 0x74c0e780110a32 0x82c46c8af900f2) (w 0x26e44d085ab079a 0x7c00689bb136e 0x1435284f709ea 0x2c09880230002)) (q (w 0x1394000400d8012 0x22dc07e82e28023 0x1f6405a81351882 0x132442485570a0a) (w 0x1f4c3708a1d02ae 0xcbc1b481990d6e 0x74c0e781ff0112 0x534437801d00f2)))) (q (q (q (w 0x16ac2f984ff0642 0x26a44d5878911ae 0x1a9427b86f9134e 0x4098801f0a4a) (w 0x5ca00ac0090926 0xcbc14986df05ae 0x73c0208a311026 0x1f5c07b855703a6)) (q (w 0xf7c19083a10fa6 0x6c1e687e70f92 0xf9423e89e511be 0x149437c801500c2) (w 0x26415d800f0926 0x2c098800d0022 0x1a9427a86b1003e 0x2e0048001000a))) (q (q (w 0x21c42fb8b1b0245 0x244dd89b91342 0x269c0c889a8801b 0x7d467f40118012) (w 0xf944f28877079a 0x34292801100c2 0xaec28c832f0436 0x1dc0e181d10132)) (q (w 0x13942778adf0102 0x1ec345804d0026 0x13dc0058067010a 0x14358801f09ea) (w 0x140a005c0090002 0x4ba006c00901c2 0x1b1c3528377005a 0x12e400640118e2e))))) (q (q (q (q (w 0x3600880d102b2 0x347423e80211102 0x1c5c44b887f03ca 0x1ac427386c702b6) (w 0x7c44d85f3113a 0x427588911132 0xb419240118012 0x24c0d584bd002b)) (q (w 0x17c02b81bf0d42 0x75200bc6a50396 0xefa00ac199002a 0x1f4c407882111f2) (w 0x5410d8b1b0f5e 0xe8400b832f0196 0x220429b831510fe 0x16ac2278225079a))) (q (q (w 0x226400f889b0be6 0x3a444580110a32 0x13ac448889708fa 0x1400586a51126) (w 0x21fa00dc0090002 0x225c00d80750a6e 0x4428c84eb1122 0x14074888b1126)) (q (w 0x2400588990002 0x2c000889309ce 0x2ac10480b28023 0x11f41c3803d10fe) (w 0x1c5c4488897074e 0x146427084dd0d8e 0x226c2f9889d001e 0x2444c8001003e)))) (q (q (q (w 0x4c12380828037 0x2040df81cf0356 0xa1c0d540138126 0xda412e8261048e) (w 0x644049801300be 0x1ac3704013803e 0x213408083970362 0x203416086bf104a)) (q (w 0x2d2c3e58add0436 0x3dc09a8663169a 0x13fc42e86890026 0x225c04c80d90926) (w 0x1ac427884e107d2 0x16ac44e888b01d2 0x12a400f889b0be6 0x4400d862f0da6))) (q (q (w 0x2c44c8001000a 0x293c2b8401d8012 0x223433083cd051e 0x2b7442580990802) (w 0x1f3426e8a2b101a 0xe2444b88011012 0x18bc00e8891019e 0x226444e80110036)) (q (w 0x14005888b1136 0x3a400086b1003e 0x2d4c002c0090006 0x2d44002400b8006) (w 0x6e00084eb0023 0xf6200ecb6b0009 0x7cc00f8139026e 0x1c5c26c83e1001a)))))) (q (q (q (q (w 0x7cc23e801d0d8e 0x7c002800b07ca 0x36004801b0002 0x136427380e3138d) (w 0x12006c001001a 0x2dd2006c00d16ea 0x1200dc0050036 0x124425a401d8616)) (q (w 0x145c10d84bd1636 0xcbc06587bd002a 0xe841d58133002e 0x158418a840f11a2) (w 0x1c1e6803b02ce 0x33403a84d912ce 0x14dc2d585f31162 0x25bc4b5896d0e66))) (q (q (w 0x3a400f81f3003a 0x400586a5000a 0x1e004801b001a 0x1400384e70445) (w 0x1e0028b750002 0x244402d86a102a9 0x46413681bf0842 0x2cc28185ed00c6)) (q (w 0x1b1c35480ab028a 0x3600480010e2e 0x1c00784e10021 0x3445840118002) (w 0x25ac4b68975007a 0x44005801d12de 0x1c000801f001e 0x2e004800503e6)))) (q (q (q (w 0x1b8433c865100d5 0x209442680f1081e 0x1f2c56e855d0d82 0x3dc09a866f1696) (w 0x124c01d86890026 0xfa427f896710d6 0x1ccc00c85f309c2 0x25bc4b5896d12c6)) (q (w 0x7cc074801f003a 0x2c0038525000a 0x25aa006c0090002 0x2c006830b01de) (w 0x24003800503e6 0x3c26e82228017 0x2c00380050002 0x400e82b6801b))) (q (q (w 0x81c012400f8016 0x137438d886b12ce 0x25b44b480bb00e2 0xfc400e896b12ee) (w 0x1c005800d001e 0x400f800502be 0x30012 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h20 h28 h32 h44 h56 h58 h59 h64 h91 h96 h108 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2714887 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3775,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z810,Z4159,Z810,Z810⟩,(R Z1844 u44 44),(R u56 Z2659 56)⟩,⟨⟨Z178,Z3919,Z178,Z178⟩,(R u21 Z1085 21),(R u56 Z2030 56),(R u57 Z2923 57)⟩,⟨⟨Z472,Z3996,Z472,Z472⟩,Z1355,(R u37 Z2287 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z645,Z4083,Z645,Z645⟩,(R u32 (R u28 Z1612 28) 32),Z2424,Z3521⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3827,(R u1 Z38 1),(R u1 Z38 1)⟩,Z903,(R u101 Z1901 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z288,Z3937,Z288,Z288⟩,(R u21 Z1133 21),(R u121 Z2102 121),(R u121 Z2944 121)⟩,⟨⟨Z499,Z4015,Z499,Z499⟩,(R u85 Z1481 85),Z2336,(R (R Z3315 u96 96) u120 120)⟩,⟨⟨Z694,Z4103,Z694,Z694⟩,Z1712,(R u108 Z2473 108),Z3620⟩⟩,⟨⟨⟨Z87,Z3868,Z87,Z87⟩,Z956,(R u101 Z1939 101),Z2797⟩,⟨⟨Z353,Z3954,Z353,Z353⟩,(R u56 (R u32 Z1191 32) 56),Z2183,(R u57 Z3112 57)⟩,⟨⟨Z531,(R Z4033 u20 20),Z531,Z531⟩,(R u32 Z1515 32),Z2365,Z3341⟩,⟨⟨Z749,Z4121,Z749,Z749⟩,Z1760,(R Z2565 u58 58),Z3670⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3897,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1041 u92 92),(R u101 Z1987 101),Z2851⟩,⟨⟨(R u1 Z414 1),Z3976,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1288,(R u108 Z2257 108),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z566,(R Z4052 u91 91),Z566,Z566⟩,(R u32 Z1557 32),Z2389,Z3446⟩,⟨⟨Z786,Z4139,Z786,Z786⟩,Z1801,Z2636,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3782,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z829 u96 96),Z4166,(R Z829 u96 96),(R Z829 u96 96)⟩,(R u108 Z1859 108),Z2676⟩,⟨⟨Z184,Z3923,Z184,Z184⟩,(R u85 Z1105 85),Z2050,(R u57 Z2927 57)⟩,⟨⟨Z477,Z4000,Z477,Z477⟩,(R u28 Z1398 28),(R u101 Z2304 101),Z3246⟩,⟨⟨Z657,Z4087,Z657,Z657⟩,(R u32 Z1620 32),Z2429,Z3566⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3831,(R u1 Z44 1),(R u1 Z44 1)⟩,Z921,(R u37 Z1907 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z297 u69 69),Z3941,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1156 85),Z2117,(R u121 Z3028 121)⟩,⟨⟨Z504,(R Z4020 u20 20),Z504,Z504⟩,(R u85 Z1490 85),Z2343,Z3319⟩,⟨⟨Z704,Z4107,Z704,Z704⟩,Z1727,Z2488,Z3645⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3876,(R u1 Z92 1),(R u1 Z92 1)⟩,Z969,Z1958,(R Z2803 u120 120)⟩,⟨⟨Z387,Z3960,Z387,Z387⟩,Z1220,(R (R Z2194 u44 44) u59 59),(R u121 Z3137 121)⟩,⟨⟨Z539,Z4038,Z539,Z539⟩,Z1532,Z2372,Z3359⟩,⟨⟨Z771,Z4125,Z771,Z771⟩,Z1770,(R Z2588 u122 122),Z3710⟩⟩,⟨⟨⟨Z148,Z3901,Z148,Z148⟩,(R u85 Z1060 85),(R u101 Z1997 101),(R u56 Z2862 56)⟩,⟨⟨(R u65 Z437 65),(R Z3981 u20 20),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1313 u58 58),(R u108 Z2262 108),Z3200⟩,⟨⟨(R u108 Z598 108),(R Z4056 u91 91),(R u108 Z598 108),(R u108 Z598 108)⟩,(R u32 Z1562 32),Z2395,Z3458⟩,⟨⟨(R u32 Z791 32),Z4143,(R u32 Z791 32),(R u32 Z791 32)⟩,Z1811,Z2643,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3787,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R u1 Z849 1) 21),(R u101 Z1889 101),Z2687⟩,⟨⟨Z191,Z3928,Z191,Z191⟩,(R u85 Z1109 85),Z2064,(R u121 Z2936 121)⟩,⟨⟨Z486,Z4004,Z486,Z486⟩,(R u32 (R u28 Z1406 28) 32),(R u101 Z2320 101),Z3261⟩,⟨⟨(R Z670 u69 69),Z4092,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2456 u44 44) u64 64),Z3578⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,Z925,(R u37 Z1913 37),(R u56 Z2765 56)⟩,⟨⟨Z333,(R Z3945 u91 91),Z333,Z333⟩,(R u85 Z1166 85),(R (R Z2140 u44 44) u58 58),Z3052⟩,⟨⟨Z512,(R Z4024 u20 20),Z512,Z512⟩,(R u32 Z1501 32),Z2347,Z3325⟩,⟨⟨Z718,Z4112,Z718,Z718⟩,Z1735,Z2537,Z3654⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1016,(R u37 Z1969 37),(R u56 Z2813 56)⟩,⟨⟨Z401,(R Z3965 u91 91),Z401,Z401⟩,Z1235,(R u108 Z2201 108),Z3155⟩,⟨⟨Z547,Z4042,Z547,Z547⟩,Z1544,Z2376,Z3399⟩,⟨⟨Z775,Z4130,Z775,Z775⟩,Z1775,(R Z2593 u122 122),Z3716⟩⟩,⟨⟨⟨Z159,Z3907,Z159,Z159⟩,(R u85 Z1069 85),Z2016,(R u56 Z2871 56)⟩,⟨⟨(R u65 Z449 65),(R Z3985 u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1337 u92 92) u122 122),(R u108 Z2266 108),(R Z3209 u122 122)⟩,⟨⟨(R Z612 u92 92),(R Z4060 u91 91),(R Z612 u92 92),(R Z612 u92 92)⟩,Z1571,Z2406,Z3475⟩,⟨⟨Z795,Z4148,Z795,Z795⟩,Z1818,Z2647,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3820,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 (R u65 Z875 65) 85),(R u101 Z1894 101),(R Z2694 u120 120)⟩,⟨⟨(R Z270 u5 5),Z3932,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1128,(R u57 Z2076 57),(R u121 Z2940 121)⟩,⟨⟨Z495,Z4011,Z495,Z495⟩,Z1447,Z2330,Z3293⟩,⟨⟨Z683,Z4099,Z683,Z683⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2461 u44 44) u64 64),Z3615⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,Z932,(R u101 Z1935 101),Z2770⟩,⟨⟨Z344,Z3950,Z344,Z344⟩,(R u85 Z1170 85),(R u108 Z2156 108),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z522,(R Z4028 u20 20),Z522,Z522⟩,Z1510,Z2358,Z3333⟩,⟨⟨Z723,Z4116,Z723,Z723⟩,Z1754,Z2553,Z3663⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3884,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1036 u92 92),(R u37 Z1974 37),Z2824⟩,⟨⟨Z405,Z3970,Z405,Z405⟩,(R u121 Z1268 121),(R u108 Z2252 108),Z3168⟩,⟨⟨(R Z562 u91 91),Z4047,(R Z562 u91 91),(R Z562 u91 91)⟩,(R Z1550 u96 96),Z2383,Z3420⟩,⟨⟨Z781,Z4134,Z781,Z781⟩,Z1788,(R Z2618 u59 59),Z3722⟩⟩,⟨⟨⟨Z173,Z3911,Z173,Z173⟩,(R u21 Z1080 21),(R u56 Z2023 56),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z463,Z3992,Z463,Z463⟩,(R u28 Z1346 28),(R u108 Z2270 108),Z3226⟩,⟨⟨(R Z639 u5 5),Z4079,(R Z639 u5 5),(R Z639 u5 5)⟩,(R (R Z1600 u91 91) u96 96),Z2416,Z3500⟩,⟨⟨Z804,Z4153,Z804,Z804⟩,(R Z1839 u44 44),(R u56 Z2652 56),Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z814,Z4160,Z814,Z814⟩,(R u108 Z1846 108),Z2661⟩,⟨⟨Z179,Z3920,Z179,Z179⟩,(R u21 Z1086 21),(R u56 Z2031 56),(R u57 Z2924 57)⟩,⟨⟨Z474,Z3997,Z474,Z474⟩,(R Z1367 u59 59),(R u37 Z2290 37),Z3239⟩,⟨⟨Z647,Z4084,Z647,Z647⟩,(R u32 Z1614 32),Z2425,Z3524⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3828,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z904 u20 20),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z290,Z3938,Z290,Z290⟩,(R u21 Z1142 21),(R u121 Z2106 121),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z500,Z4016,Z500,Z500⟩,(R u85 Z1482 85),Z2340,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z697,Z4104,Z697,Z697⟩,Z1723,(R u108 Z2478 108),Z3632⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,(R Z957 u20 20),(R u101 Z1940 101),Z2798⟩,⟨⟨Z377,Z3955,Z377,Z377⟩,(R u56 (R u32 Z1197 32) 56),Z2188,(R u57 Z3117 57)⟩,⟨⟨Z532,(R Z4034 u91 91),Z532,Z532⟩,(R u32 Z1516 32),Z2367,Z3351⟩,⟨⟨Z756,Z4122,Z756,Z756⟩,Z1761,(R Z2567 u58 58),Z3680⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3898,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1044 21),(R u101 Z1988 101),Z2852⟩,⟨⟨(R u1 Z420 1),Z3978,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1294,(R u108 Z2258 108),Z3188⟩,⟨⟨Z567,(R Z4053 u91 91),Z567,Z567⟩,(R u32 Z1558 32),Z2390,Z3447⟩,⟨⟨(R u32 Z787 32),Z4140,(R u32 Z787 32),(R u32 Z787 32)⟩,Z1808,Z2639,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3783,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z830,Z4167,Z830,Z830⟩,(R u108 Z1861 108),Z2677⟩,⟨⟨Z185,(R Z3924 u91 91),Z185,Z185⟩,(R u85 Z1106 85),Z2052,(R u57 Z2928 57)⟩,⟨⟨Z478,Z4001,Z478,Z478⟩,(R u32 (R u28 Z1400 28) 32),(R u101 Z2311 101),Z3258⟩,⟨⟨(R Z665 u69 69),Z4088,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u32 (R u28 Z1623 28) 32),Z2435,Z3569⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,Z922,(R u37 Z1908 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z298 u69 69),Z3942,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1157 85),Z2122,(R u121 Z3036 121)⟩,⟨⟨Z505,(R Z4021 u20 20),Z505,Z505⟩,(R u85 Z1493 85),Z2344,Z3320⟩,⟨⟨Z705,Z4108,Z705,Z705⟩,Z1728,(R u57 Z2490 57),Z3651⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3877,(R u1 Z99 1),(R u1 Z99 1)⟩,Z972,(R u37 Z1959 37),Z2806⟩,⟨⟨Z389,Z3962,Z389,Z389⟩,(R (R Z1230 u96 96) u120 120),(R (R Z2195 u44 44) u59 59),(R u121 Z3138 121)⟩,⟨⟨Z542,Z4039,Z542,Z542⟩,Z1533,Z2373,Z3380⟩,⟨⟨Z772,Z4126,Z772,Z772⟩,Z1771,(R Z2589 u122 122),Z3712⟩⟩,⟨⟨⟨Z150,(R Z3902 u91 91),Z150,Z150⟩,(R u85 Z1061 85),(R u101 Z1998 101),(R u56 Z2863 56)⟩,⟨⟨(R u65 Z443 65),(R Z3982 u20 20),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1320,(R u108 Z2263 108),(R Z3205 u122 122)⟩,⟨⟨(R u108 Z600 108),(R Z4057 u91 91),(R u108 Z600 108),(R u108 Z600 108)⟩,(R u32 Z1563 32),Z2399,Z3460⟩,⟨⟨Z792,Z4145,Z792,Z792⟩,Z1812,Z2644,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3789,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R u65 Z862 65) 85),(R u101 Z1890 101),Z2688⟩,⟨⟨Z247,Z3929,Z247,Z247⟩,(R u85 Z1110 85),(R u57 Z2067 57),(R u121 Z2937 121)⟩,⟨⟨Z488,Z4006,Z488,Z488⟩,(R u32 (R u28 Z1407 28) 32),(R u101 Z2322 101),Z3262⟩,⟨⟨Z671,Z4093,Z671,Z671⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2458 u44 44) u64 64),Z3579⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,Z926,(R u37 Z1915 37),(R u56 Z2766 56)⟩,⟨⟨Z334,Z3947,Z334,Z334⟩,(R u85 Z1167 85),(R (R Z2141 u44 44) u58 58),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z516,(R Z4025 u20 20),Z516,Z516⟩,(R u32 Z1503 32),Z2348,Z3327⟩,⟨⟨Z719,Z4113,Z719,Z719⟩,Z1737,Z2541,Z3656⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1018,(R u37 Z1970 37),(R u56 Z2814 56)⟩,⟨⟨Z402,Z3967,Z402,Z402⟩,(R u57 Z1239 57),(R u108 Z2205 108),Z3158⟩,⟨⟨Z551,Z4043,Z551,Z551⟩,Z1545,Z2377,Z3410⟩,⟨⟨Z776,Z4131,Z776,Z776⟩,Z1782,Z2594,Z3718⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3908,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u85 (R Z1075 u69 69) 85),(R u56 Z2017 56),(R u56 Z2872 56)⟩,⟨⟨(R u65 Z450 65),(R Z3986 u91 91),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1338 u92 92) u122 122),(R u108 Z2267 108),(R Z3210 u122 122)⟩,⟨⟨Z618,(R Z4062 u91 91),Z618,Z618⟩,Z1572,Z2411,Z3491⟩,⟨⟨(R u32 Z796 32),Z4149,(R u32 Z796 32),(R u32 Z796 32)⟩,Z1819,(R u56 Z2648 56),Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3823,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z883,(R u101 Z1895 101),Z2700⟩,⟨⟨Z284,Z3933,Z284,Z284⟩,Z1129,(R u57 Z2080 57),(R u121 Z2941 121)⟩,⟨⟨Z496,Z4012,Z496,Z496⟩,(R u21 Z1449 21),Z2332,Z3296⟩,⟨⟨Z684,Z4100,Z684,Z684⟩,(R u101 (R u65 Z1698 65) 101),(R u108 Z2462 108),Z3616⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R u65 Z69 65),(R u65 Z69 65)⟩,Z934,(R u101 Z1936 101),Z2771⟩,⟨⟨Z346,Z3951,Z346,Z346⟩,(R u85 Z1171 85),(R u108 Z2158 108),Z3105⟩,⟨⟨Z525,(R Z4029 u20 20),Z525,Z525⟩,(R u32 Z1511 32),Z2359,Z3335⟩,⟨⟨Z724,Z4117,Z724,Z724⟩,Z1755,Z2560,Z3665⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1037 u92 92),Z1983,Z2832⟩,⟨⟨Z406,Z3971,Z406,Z406⟩,(R u121 Z1271 121),(R u108 Z2253 108),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z563 u91 91),Z4048,(R Z563 u91 91),(R Z563 u91 91)⟩,Z1553,Z2385,Z3424⟩,⟨⟨(R u32 Z783 32),Z4135,(R u32 Z783 32),(R u32 Z783 32)⟩,Z1791,(R Z2619 u59 59),Z3724⟩⟩,⟨⟨⟨Z175,Z3915,Z175,Z175⟩,(R u21 Z1081 21),(R u56 Z2025 56),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z465,Z3993,Z465,Z465⟩,(R u28 Z1347 28),(R u108 Z2271 108),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z642 u5 5),Z4080,(R Z642 u5 5),(R Z642 u5 5)⟩,(R (R Z1601 u91 91) u96 96),Z2417,Z3501⟩,⟨⟨Z805,Z4156,Z805,Z805⟩,(R Z1840 u44 44),(R u56 Z2653 56),Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3778,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z816,Z4161,Z816,Z816⟩,(R u108 Z1853 108),(R u56 Z2664 56)⟩,⟨⟨Z181,Z3921,Z181,Z181⟩,(R u85 Z1103 85),Z2044,(R u57 Z2925 57)⟩,⟨⟨Z475,Z3998,Z475,Z475⟩,(R u32 (R u28 Z1395 28) 32),(R u37 Z2296 37),Z3241⟩,⟨⟨Z648,Z4085,Z648,Z648⟩,(R u32 (R u28 Z1617 28) 32),Z2427,Z3525⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z906 u20 20),Z1905,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z291,Z3939,Z291,Z291⟩,(R u21 Z1144 21),(R u121 Z2109 121),(R u121 Z3026 121)⟩,⟨⟨Z501,(R Z4017 u20 20),Z501,Z501⟩,(R u85 Z1484 85),Z2341,Z3317⟩,⟨⟨Z698,Z4105,Z698,Z698⟩,Z1724,(R u108 Z2480 108),Z3635⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z959 u20 20),(R u101 Z1941 101),Z2799⟩,⟨⟨Z378,Z3958,Z378,Z378⟩,(R u56 (R u32 Z1202 32) 56),(R (R Z2191 u44 44) u59 59),(R u57 Z3118 57)⟩,⟨⟨Z533,Z4036,Z533,Z533⟩,Z1519,Z2369,Z3352⟩,⟨⟨Z761,Z4123,Z761,Z761⟩,Z1763,Z2580,Z3707⟩⟩,⟨⟨⟨Z139,Z3899,Z139,Z139⟩,(R u21 Z1046 21),(R u101 Z1995 101),(R Z2855 u120 120)⟩,⟨⟨Z429,Z3979,Z429,Z429⟩,Z1296,(R u108 Z2259 108),Z3198⟩,⟨⟨(R u28 Z579 28),(R Z4054 u91 91),(R u28 Z579 28),(R u28 Z579 28)⟩,(R u32 Z1559 32),Z2392,Z3449⟩,⟨⟨(R u32 Z789 32),Z4141,(R u32 Z789 32),(R u32 Z789 32)⟩,Z1809,Z2641,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R u1 Z836 1) 21),Z1867,Z2682⟩,⟨⟨Z186,Z3926,Z186,Z186⟩,(R u85 Z1107 85),(R Z2058 u120 120),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z479,Z4002,Z479,Z479⟩,(R u32 (R u28 Z1401 28) 32),(R u101 Z2313 101),Z3259⟩,⟨⟨(R Z668 u69 69),Z4089,(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R u32 Z1630 32) u64 64),Z2437,Z3572⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3835,(R u65 Z62 65),(R u65 Z62 65)⟩,Z923,(R u37 Z1910 37),Z2753⟩,⟨⟨(R Z326 u5 5),(R Z3943 u20 20),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1158 85),Z2135,(R u121 Z3037 121)⟩,⟨⟨Z507,(R Z4022 u20 20),Z507,Z507⟩,Z1496,Z2345,Z3321⟩,⟨⟨Z714,Z4109,Z714,Z714⟩,Z1729,Z2511,Z3652⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z983 u91 91),(R u37 Z1960 37),(R u56 Z2811 56)⟩,⟨⟨Z391,(R Z3963 u20 20),Z391,Z391⟩,(R (R Z1232 u96 96) u120 120),(R Z2196 u59 59),(R u121 Z3143 121)⟩,⟨⟨Z543,Z4040,Z543,Z543⟩,Z1536,Z2374,Z3385⟩,⟨⟨Z773,Z4127,Z773,Z773⟩,Z1773,(R Z2591 u122 122),Z3713⟩⟩,⟨⟨⟨Z154,Z3905,Z154,Z154⟩,(R u85 Z1062 85),(R u101 Z2000 101),(R u56 Z2866 56)⟩,⟨⟨(R u65 Z446 65),Z3983,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1331,(R u108 Z2264 108),(R Z3206 u122 122)⟩,⟨⟨(R u108 Z604 108),(R Z4058 u91 91),(R u108 Z604 108),(R u108 Z604 108)⟩,Z1566,Z2400,Z3463⟩,⟨⟨(R u32 Z793 32),Z4146,(R u32 Z793 32),(R u32 Z793 32)⟩,Z1813,Z2645,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3791,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R u65 Z868 65) 85),(R u101 Z1891 101),Z2689⟩,⟨⟨Z258,Z3930,Z258,Z258⟩,(R u85 Z1111 85),(R u57 Z2070 57),(R u121 Z2938 121)⟩,⟨⟨Z489,Z4007,Z489,Z489⟩,(R u28 Z1410 28),Z2325,Z3263⟩,⟨⟨Z677,Z4097,Z677,Z677⟩,(R u37 (R u1 Z1677 1) 37),(R Z2459 u64 64),Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,Z927,(R u101 Z1932 101),(R u56 Z2767 56)⟩,⟨⟨Z335,Z3948,Z335,Z335⟩,(R u85 Z1168 85),(R Z2142 u58 58),(R u108 Z3084 108)⟩,⟨⟨Z519,(R Z4026 u20 20),Z519,Z519⟩,(R u32 Z1504 32),Z2353,Z3328⟩,⟨⟨Z720,Z4114,Z720,Z720⟩,Z1750,Z2547,Z3658⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1019,(R u37 Z1971 37),(R u56 Z2815 56)⟩,⟨⟨Z403,Z3968,Z403,Z403⟩,(R u57 Z1248 57),Z2214,Z3166⟩,⟨⟨Z556,Z4044,Z556,Z556⟩,Z1546,Z2379,Z3412⟩,⟨⟨Z777,Z4132,Z777,Z777⟩,Z1785,(R Z2615 u59 59),Z3719⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3909,(R Z165 u20 20),(R Z165 u20 20)⟩,Z1076,(R u56 Z2019 56),(R u56 Z2878 56)⟩,⟨⟨Z455,Z3990,Z455,Z455⟩,(R Z1339 u122 122),(R u108 Z2268 108),Z3211⟩,⟨⟨Z621,(R Z4063 u91 91),Z621,Z621⟩,Z1595,Z2412,Z3495⟩,⟨⟨(R u32 Z797 32),Z4151,(R u32 Z797 32),(R u32 Z797 32)⟩,Z1821,Z2649,Z3763⟩⟩⟩,⟨⟨⟨⟨Z35,Z3824,Z35,Z35⟩,Z901,(R u101 Z1896 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z285,Z3934,Z285,Z285⟩,(R u21 Z1130 21),(R u121 Z2096 121),(R u121 Z2942 121)⟩,⟨⟨Z497,Z4013,Z497,Z497⟩,(R u21 Z1467 21),Z2333,Z3302⟩,⟨⟨Z690,Z4101,Z690,Z690⟩,(R u101 (R u65 Z1703 65) 101),(R u108 Z2466 108),Z3618⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,Z936,(R u101 Z1937 101),Z2778⟩,⟨⟨(R Z349 u69 69),Z3952,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1180,(R Z2168 u122 122),(R u57 Z3106 57)⟩,⟨⟨Z528,(R Z4031 u20 20),Z528,Z528⟩,(R u32 Z1513 32),Z2361,Z3337⟩,⟨⟨Z747,Z4118,Z747,Z747⟩,Z1757,(R Z2562 u58 58),Z3666⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3895,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1039 u92 92),(R u101 Z1985 101),Z2849⟩,⟨⟨(R u1 Z408 1),Z3972,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1280 121),(R u108 Z2255 108),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z564 u91 91),Z4049,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u32 Z1554 32),Z2387,Z3425⟩,⟨⟨Z784,Z4136,Z784,Z784⟩,Z1797,Z2630,Z3735⟩⟩,⟨⟨⟨Z176,Z3917,Z176,Z176⟩,(R u21 Z1082 21),(R u56 Z2028 56),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z466,Z3994,Z466,Z466⟩,(R u28 Z1349 28),(R u37 Z2278 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z643 u5 5),Z4081,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u32 (R u28 Z1607 28) 32),Z2418,Z3505⟩,⟨⟨Z807,Z4157,Z807,Z807⟩,(R Z1842 u44 44),Z2655,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3780,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z818,Z4165,Z818,Z818⟩,(R u108 Z1858 108),Z2675⟩,⟨⟨Z183,(R Z3922 u20 20),Z183,Z183⟩,(R u85 Z1104 85),Z2046,(R u57 Z2926 57)⟩,⟨⟨Z476,Z3999,Z476,Z476⟩,(R u28 Z1397 28),Z2299,Z3245⟩,⟨⟨Z651,Z4086,Z651,Z651⟩,(R u32 (R u28 Z1618 28) 32),Z2428,Z3564⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,Z920,(R u37 Z1906 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z296 u69 69),Z3940,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1145 21),Z2112,(R u121 Z3027 121)⟩,⟨⟨Z502,(R (R Z4018 u20 20) u91 91),Z502,Z502⟩,(R u85 Z1487 85),Z2342,Z3318⟩,⟨⟨Z700,Z4106,Z700,Z700⟩,Z1726,Z2485,Z3644⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,Z968,Z1957,(R Z2802 u120 120)⟩,⟨⟨Z379,Z3959,Z379,Z379⟩,Z1214,(R (R Z2193 u44 44) u59 59),(R u121 Z3132 121)⟩,⟨⟨Z534,Z4037,Z534,Z534⟩,Z1520,Z2371,Z3353⟩,⟨⟨Z762,Z4124,Z762,Z762⟩,Z1765,Z2586,Z3708⟩⟩,⟨⟨⟨Z141,(R Z3900 u20 20),Z141,Z141⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1996 101),(R Z2856 u120 120)⟩,⟨⟨(R u65 Z434 65),Z3980,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u28 Z1300 28),(R u108 Z2261 108),Z3199⟩,⟨⟨(R u108 Z595 108),(R Z4055 u91 91),(R u108 Z595 108),(R u108 Z595 108)⟩,(R u32 Z1560 32),Z2394,Z3454⟩,⟨⟨Z790,Z4142,Z790,Z790⟩,Z1810,Z2642,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3786,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R u1 Z842 1) 21),(R u37 (R Z1888 u5 5) 37),Z2683⟩,⟨⟨Z187,Z3927,Z187,Z187⟩,(R u85 Z1108 85),(R Z2062 u120 120),(R u121 Z2935 121)⟩,⟨⟨Z480,Z4003,Z480,Z480⟩,(R u28 Z1404 28),(R u101 Z2317 101),Z3260⟩,⟨⟨(R Z669 u69 69),Z4090,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1659,Z2439,Z3574⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3840,(R u65 Z63 65),(R u65 Z63 65)⟩,Z924,(R u37 Z1911 37),(R u56 Z2764 56)⟩,⟨⟨Z331,Z3944,Z331,Z331⟩,(R u85 Z1159 85),(R (R Z2138 u44 44) u58 58),(R u121 Z3039 121)⟩,⟨⟨Z509,(R Z4023 u20 20),Z509,Z509⟩,Z1500,Z2346,Z3322⟩,⟨⟨Z715,Z4111,Z715,Z715⟩,Z1732,(R u121 Z2516 121),Z3653⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z988 u91 91),(R u37 Z1961 37),(R u56 Z2812 56)⟩,⟨⟨Z400,Z3964,Z400,Z400⟩,(R (R Z1233 u96 96) u120 120),(R u108 Z2198 108),(R u121 Z3144 121)⟩,⟨⟨Z545,Z4041,Z545,Z545⟩,Z1543,Z2375,Z3395⟩,⟨⟨Z774,Z4128,Z774,Z774⟩,Z1774,(R Z2592 u122 122),Z3715⟩⟩,⟨⟨⟨Z156,Z3906,Z156,Z156⟩,(R u85 Z1066 85),Z2011,(R u56 Z2869 56)⟩,⟨⟨(R u65 Z447 65),Z3984,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1336 u92 92) u122 122),(R u108 Z2265 108),(R Z3207 u122 122)⟩,⟨⟨(R u108 Z606 108),(R Z4059 u91 91),(R u108 Z606 108),(R u108 Z606 108)⟩,Z1569,Z2401,Z3467⟩,⟨⟨(R u32 Z794 32),Z4147,(R u32 Z794 32),(R u32 Z794 32)⟩,Z1814,Z2646,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3816,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R u65 Z873 65) 85),(R u101 Z1892 101),Z2693⟩,⟨⟨Z262,Z3931,Z262,Z262⟩,(R u85 Z1112 85),(R u57 Z2074 57),(R u121 Z2939 121)⟩,⟨⟨Z491,Z4008,Z491,Z491⟩,(R u32 (R u28 Z1413 28) 32),Z2329,Z3291⟩,⟨⟨Z678,Z4098,Z678,Z678⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2460 u44 44) u64 64),Z3614⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,Z929,(R u101 Z1934 101),(R u56 Z2768 56)⟩,⟨⟨Z343,Z3949,Z343,Z343⟩,(R u85 Z1169 85),(R (R Z2143 u44 44) u58 58),(R u108 Z3095 108)⟩,⟨⟨Z521,(R Z4027 u20 20),Z521,Z521⟩,Z1507,Z2354,Z3331⟩,⟨⟨Z721,Z4115,Z721,Z721⟩,Z1752,Z2548,Z3661⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3883,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1031,(R u37 Z1972 37),Z2823⟩,⟨⟨Z404,Z3969,Z404,Z404⟩,(R u57 Z1251 57),Z2222,Z3167⟩,⟨⟨(R Z561 u91 91),Z4045,(R Z561 u91 91),(R Z561 u91 91)⟩,(R Z1548 u96 96),Z2382,Z3415⟩,⟨⟨(R u32 Z780 32),Z4133,(R u32 Z780 32),(R u32 Z780 32)⟩,Z1787,(R Z2616 u59 59),Z3721⟩⟩,⟨⟨⟨Z172,Z3910,Z172,Z172⟩,(R u21 Z1077 21),Z2022,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z459,Z3991,Z459,Z459⟩,(R (R Z1340 u92 92) u122 122),(R u108 Z2269 108),Z3225⟩,⟨⟨Z622,(R Z4064 u91 91),Z622,Z622⟩,Z1599,Z2414,Z3496⟩,⟨⟨Z799,Z4152,Z799,Z799⟩,Z1822,Z2650,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3826,(R u1 Z37 1),(R u1 Z37 1)⟩,Z902,(R u101 Z1898 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z287,Z3935,Z287,Z287⟩,(R u21 Z1131 21),(R u121 Z2100 121),(R u121 Z2943 121)⟩,⟨⟨Z498,Z4014,Z498,Z498⟩,(R u85 Z1475 85),Z2335,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z691,Z4102,Z691,Z691⟩,(R u101 (R u65 Z1704 65) 101),(R u108 Z2467 108),Z3619⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,Z954,(R u101 Z1938 101),Z2796⟩,⟨⟨(R Z352 u69 69),Z3953,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1182,Z2170,(R u57 Z3111 57)⟩,⟨⟨Z530,(R Z4032 u20 20),Z530,Z530⟩,(R u32 Z1514 32),Z2362,Z3339⟩,⟨⟨Z748,Z4119,Z748,Z748⟩,Z1758,(R Z2563 u58 58),Z3668⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3896,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1040 u92 92),(R u101 Z1986 101),Z2850⟩,⟨⟨(R u1 Z411 1),Z3973,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1282 u91 91),(R u108 Z2256 108),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z565,(R Z4051 u91 91),Z565,Z565⟩,(R u32 Z1556 32),Z2388,Z3430⟩,⟨⟨(R u32 Z785 32),Z4138,(R u32 Z785 32),(R u32 Z785 32)⟩,Z1799,Z2632,Z3737⟩⟩,⟨⟨⟨Z177,Z3918,Z177,Z177⟩,(R u21 Z1083 21),Z2029,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z469,Z3995,Z469,Z469⟩,Z1353,(R u37 Z2284 37),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z644 u5 5),Z4082,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u32 Z1608 32),Z2420,Z3506⟩,⟨⟨Z808,Z4158,Z808,Z808⟩,(R Z1843 u44 44),(R u56 Z2658 56),Z3774⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
